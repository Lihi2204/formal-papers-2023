module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
import PaperLib.Analysis.Gabor.ShortTimeFourier

/-!
# Bargmann Transform Symmetries and Gabor Phase Retrieval Reductions

This module establishes the Bargmann transform symmetry identifications (`S^*`, `S_-`, `S^*_-`
corresponding to `L²(ℝ, ℝ)`, `L²_e(ℝ)`, `L²_e(ℝ, ℝ)`), the `±1` phase ambiguity characterization
on `realL2`, and the reductions from Gabor phase retrieval uniqueness sets to Fock phase
retrieval uniqueness sets for `arXiv:2308.00385` (`main.tex:190-192`, `1296-1311`), under standard
Lean axioms.

## Main results

- `bargmannTransformPi_mem_symConj_iff`, `bargmannTransformPi_mem_symEven_iff`,
  `bargmannTransformPi_mem_symEvenConj_iff`: symmetry characterization of `B_π f`.
- `bargmannTransformPi_image_realL2`, `bargmannTransformPi_image_evenL2`,
  `bargmannTransformPi_image_evenRealL2`: image characterizations of `B_π` on `realL2`, `evenL2`,
  and `evenRealL2`.
- `lpPhaseEquiv_realL2_iff`: global phase equivalence on `realL2` reduces to `f = ±h`.
- `norm_gaborTransform_eq_iff_norm_bargmannTransformPi_eq`,
  `lpPhaseEquiv_iff_bargmannTransformPi_phaseEquiv`: pointwise modulus and global phase
  correspondence between `gaborTransform` and `Gabor.bargmannTransformPi`.
- `isGaborPhaseRetrievalSet_univ_of_fock`, `isGaborPhaseRetrievalSet_realL2_of_fock_symConj`,
  `isGaborPhaseRetrievalSet_evenRealL2_of_fock_symEvenConj`: Gabor-to-Fock uniqueness reductions.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 1 (`main.tex:190-192`): `lpPhaseEquiv_realL2_iff`,
  `isGaborPhaseRetrievalSet_univ_of_fock`.
- Section 6.3 (`main.tex:1296-1311`): `bargmannTransformPi_mem_symConj_iff`,
  `bargmannTransformPi_mem_symEven_iff`, `bargmannTransformPi_mem_symEvenConj_iff`,
  `bargmannTransformPi_image_realL2`, `bargmannTransformPi_image_evenL2`,
  `bargmannTransformPi_image_evenRealL2`, `isGaborPhaseRetrievalSet_realL2_of_fock_symConj`,
  `isGaborPhaseRetrievalSet_evenRealL2_of_fock_symEvenConj`.

-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Bargmann Transform Symmetry Identifications -/

private lemma memLp_conj_coeFn (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ starRingEnd ℂ ((f : ℝ → ℂ) t)) 2 (volume : Measure ℝ) := by
  refine (Lp.memLp f).norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable) ?_
  exact ae_of_all _ fun t ↦ by simp

private lemma bargmannTransformPi_conj_coeFn (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Gabor.bargmannTransformPi
        ((memLp_conj_coeFn f).toLp (fun t : ℝ ↦ starRingEnd ℂ ((f : ℝ → ℂ) t))) z =
      starRingEnd ℂ (Gabor.bargmannTransformPi f (starRingEnd ℂ z)) := by
  rw [Gabor.bargmannTransformPi_apply, Gabor.bargmannTransformPi_apply, map_mul,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_conj_coeFn f).coeFn_toLp] with t ht
  rw [ht]
  simp only [map_mul, ← Complex.exp_conj, map_sub, map_div₀, map_pow,
    map_ofNat, Complex.conj_ofReal, Complex.conj_conj]

private lemma memLp_neg_coeFn (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ (f : ℝ → ℂ) (-t)) 2 (volume : Measure ℝ) :=
  (Lp.memLp f).comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma bargmannTransformPi_neg_coeFn (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Gabor.bargmannTransformPi ((memLp_neg_coeFn f).toLp (fun t : ℝ ↦ (f : ℝ → ℂ) (-t))) z =
      Gabor.bargmannTransformPi f (-z) := by
  rw [Gabor.bargmannTransformPi_apply, Gabor.bargmannTransformPi_apply]
  congr 1
  have hcoe :
      (∫ t : ℝ, ((memLp_neg_coeFn f).toLp (fun s : ℝ ↦ (f : ℝ → ℂ) (-s)) : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2)) =
        ∫ t : ℝ, (f : ℝ → ℂ) (-t) *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_neg_coeFn f).coeFn_toLp] with t ht
    rw [ht]
  rw [hcoe]
  have hneg := integral_neg_eq_self
    (fun t : ℝ ↦ (f : ℝ → ℂ) t *
      Complex.exp (2 * Real.pi * (t : ℂ) * (-z) - Real.pi * (t : ℂ) ^ 2 -
        (Real.pi / 2 : ℂ) * (-z) ^ 2)) volume
  refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans hneg
  have hexp :
      2 * (Real.pi : ℂ) * (t : ℂ) * z - (Real.pi : ℂ) * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2 =
        2 * (Real.pi : ℂ) * ((-t : ℝ) : ℂ) * (-z) - (Real.pi : ℂ) * ((-t : ℝ) : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * (-z) ^ 2 := by
    push_cast
    ring
  rw [hexp]

/-- `B_π f ∈ symConj` if and only if `f ∈ realL2`. -/
theorem bargmannTransformPi_mem_symConj_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Gabor.bargmannTransformPi f : ℂ → ℂ) ∈ symConj ↔ f ∈ realL2 := by
  rw [mem_symConj_iff, mem_realL2_iff]
  constructor
  · rintro ⟨_, hsym⟩
    let fConj : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_conj_coeFn f).toLp (fun t : ℝ ↦ starRingEnd ℂ ((f : ℝ → ℂ) t))
    have hB : Gabor.bargmannTransformPi fConj = Gabor.bargmannTransformPi f :=
      RKHS.ext fun z ↦ by rw [bargmannTransformPi_conj_coeFn, hsym z]
    have hf_eq : fConj = f := Gabor.bargmannTransformPi.injective hB
    have hae : (fConj : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) := by
      rw [hf_eq]
    filter_upwards [hae, (memLp_conj_coeFn f).coeFn_toLp] with t ht1 ht2
    rw [ht1] at ht2
    exact Complex.conj_eq_iff_im.mp ht2.symm
  · intro hf
    refine ⟨Gabor.differentiable_bargmannTransformPi f, fun z ↦ ?_⟩
    rw [Gabor.conj_bargmannTransformPi_apply hf (starRingEnd ℂ z), Complex.conj_conj]

/-- `B_π f ∈ symEven` if and only if `f ∈ evenL2`. -/
theorem bargmannTransformPi_mem_symEven_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Gabor.bargmannTransformPi f : ℂ → ℂ) ∈ symEven ↔ f ∈ evenL2 := by
  rw [mem_symEven_iff, mem_evenL2_iff]
  let fNeg : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_neg_coeFn f).toLp (fun t : ℝ ↦ (f : ℝ → ℂ) (-t))
  constructor
  · rintro ⟨_, heven⟩
    have hB : Gabor.bargmannTransformPi fNeg = Gabor.bargmannTransformPi f :=
      RKHS.ext fun z ↦ by rw [bargmannTransformPi_neg_coeFn, heven z]
    have hf_eq : fNeg = f := Gabor.bargmannTransformPi.injective hB
    have hae : (fNeg : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) := by
      rw [hf_eq]
    filter_upwards [hae, (memLp_neg_coeFn f).coeFn_toLp] with t ht1 ht2
    rw [ht1] at ht2
    exact ht2.symm
  · intro heven
    refine ⟨Gabor.differentiable_bargmannTransformPi f, fun z ↦ ?_⟩
    have hae : (fNeg : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) := by
      filter_upwards [heven, (memLp_neg_coeFn f).coeFn_toLp] with t ht1 ht2
      exact ht2.trans ht1
    have hf_eq : fNeg = f := Lp.ext hae
    have hB := congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      (Gabor.bargmannTransformPi g : ℂ → ℂ) z) hf_eq
    exact (bargmannTransformPi_neg_coeFn f z).symm.trans hB

/-- `B_π f ∈ symEvenConj` if and only if `f ∈ evenRealL2`. -/
theorem bargmannTransformPi_mem_symEvenConj_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Gabor.bargmannTransformPi f : ℂ → ℂ) ∈ symEvenConj ↔ f ∈ evenRealL2 := by
  rw [mem_symEvenConj_iff, mem_evenRealL2_iff]
  have h1 := bargmannTransformPi_mem_symEven_iff f
  have h2 := bargmannTransformPi_mem_symConj_iff f
  rw [mem_symEven_iff, mem_evenL2_iff] at h1
  rw [mem_symConj_iff, mem_realL2_iff] at h2
  constructor
  · rintro ⟨hd, heven, hconj⟩
    exact ⟨(h1.mp ⟨hd, heven⟩), (h2.mp ⟨hd, hconj⟩)⟩
  · rintro ⟨heven, hreal⟩
    have hd := Gabor.differentiable_bargmannTransformPi f
    exact ⟨hd, (h1.mpr heven).2, (h2.mpr hreal).2⟩

/-- Image characterization `B_π(L²(ℝ, ℝ)) = F_π(ℂ) ∩ S^*`. -/
theorem bargmannTransformPi_image_realL2 :
    (Gabor.bargmannTransformPi '' realL2 : Set (Complex.BargmannFockSpace Real.pi)) =
      {F : Complex.BargmannFockSpace Real.pi | (F : ℂ → ℂ) ∈ symConj} := by
  ext F
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (bargmannTransformPi_mem_symConj_iff f).mpr hf
  · intro hF
    rw [Set.mem_ofPred_eq] at hF
    refine ⟨Gabor.bargmannTransformPi.symm F, ?_, Gabor.bargmannTransformPi.apply_symm_apply F⟩
    rw [← bargmannTransformPi_mem_symConj_iff, Gabor.bargmannTransformPi.apply_symm_apply]
    exact hF

/-- Image characterization `B_π(L²_e(ℝ)) = F_π(ℂ) ∩ S_-`. -/
theorem bargmannTransformPi_image_evenL2 :
    (Gabor.bargmannTransformPi '' evenL2 : Set (Complex.BargmannFockSpace Real.pi)) =
      {F : Complex.BargmannFockSpace Real.pi | (F : ℂ → ℂ) ∈ symEven} := by
  ext F
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (bargmannTransformPi_mem_symEven_iff f).mpr hf
  · intro hF
    rw [Set.mem_ofPred_eq] at hF
    refine ⟨Gabor.bargmannTransformPi.symm F, ?_, Gabor.bargmannTransformPi.apply_symm_apply F⟩
    rw [← bargmannTransformPi_mem_symEven_iff, Gabor.bargmannTransformPi.apply_symm_apply]
    exact hF

/-- Image characterization `B_π(L²_e(ℝ, ℝ)) = F_π(ℂ) ∩ S^*_-`. -/
theorem bargmannTransformPi_image_evenRealL2 :
    (Gabor.bargmannTransformPi '' evenRealL2 : Set (Complex.BargmannFockSpace Real.pi)) =
      {F : Complex.BargmannFockSpace Real.pi | (F : ℂ → ℂ) ∈ symEvenConj} := by
  ext F
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (bargmannTransformPi_mem_symEvenConj_iff f).mpr hf
  · intro hF
    rw [Set.mem_ofPred_eq] at hF
    refine ⟨Gabor.bargmannTransformPi.symm F, ?_, Gabor.bargmannTransformPi.apply_symm_apply F⟩
    rw [← bargmannTransformPi_mem_symEvenConj_iff, Gabor.bargmannTransformPi.apply_symm_apply]
    exact hF

/-! ### 2. Real Phase Equivalence and Gabor-to-Fock Reductions -/

/-- For real-valued `f, h ∈ realL2`, global phase equivalence `f ~ h` reduces to `f = ±h`. -/
theorem lpPhaseEquiv_realL2_iff {f h : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : f ∈ realL2) (hh : h ∈ realL2) :
    Gabor.LpPhaseEquiv f h ↔ f = h ∨ f = -h := by
  rw [Gabor.lpPhaseEquiv_iff]
  constructor
  · rintro ⟨θ, hf_eq⟩
    by_cases hh0 : h = 0
    · left
      simp [hf_eq, hh0]
    · set c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hfm : ∀ᵐ t : ℝ, ((f : ℝ → ℂ) t).im = 0 := mem_realL2_iff.mp hf
      have hhm : ∀ᵐ t : ℝ, ((h : ℝ → ℂ) t).im = 0 := mem_realL2_iff.mp hh
      have hsmul : (f : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ c * (h : ℝ → ℂ) t := by
        rw [hf_eq]
        exact Lp.coeFn_smul c h
      have hae : ∀ᵐ t : ℝ,
          ((f : ℝ → ℂ) t).im = 0 ∧
            ((h : ℝ → ℂ) t).im = 0 ∧
            (f : ℝ → ℂ) t = c * (h : ℝ → ℂ) t :=
        hfm.and (hhm.and hsmul)
      have hex : ∃ t : ℝ,
          ((f : ℝ → ℂ) t).im = 0 ∧
            ((h : ℝ → ℂ) t).im = 0 ∧
            (f : ℝ → ℂ) t = c * (h : ℝ → ℂ) t ∧
            (h : ℝ → ℂ) t ≠ 0 := by
        by_contra hnone
        refine hh0 (Lp.ext ?_)
        filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht h0
        rw [h0]
        by_contra hne
        exact hnone ⟨t, ht.1, ht.2.1, ht.2.2, hne⟩
      obtain ⟨t, hfim, hhim, heq, hne⟩ := hex
      have hre_ne : ((h : ℝ → ℂ) t).re ≠ 0 := fun hre ↦ hne (Complex.ext hre hhim)
      have him_mul : (c * (h : ℝ → ℂ) t).im = 0 := by
        rw [← heq]
        exact hfim
      rw [Complex.mul_im, hhim, mul_zero, zero_add] at him_mul
      have hcim : c.im = 0 := (mul_eq_zero.mp him_mul).resolve_right hre_ne
      have hnorm : ‖c‖ = 1 := by
        simpa only [c, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I θ
      have hsq : c.re ^ 2 = 1 := by
        have hnsq : Complex.normSq c = 1 := by
          rw [← Complex.sq_norm, hnorm, one_pow]
        rw [Complex.normSq_apply, hcim, mul_zero, add_zero, ← sq] at hnsq
        exact hnsq
      rcases sq_eq_one_iff.mp hsq with hre1 | hre1
      · left
        have hc1 : c = 1 := Complex.ext hre1 hcim
        rw [hf_eq, hc1, one_smul]
      · right
        have hc1 : c = -1 := Complex.ext hre1 (by simp [hcim])
        rw [hf_eq, hc1, neg_one_smul]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · refine ⟨Real.pi, ?_⟩
      rw [mul_comm Complex.I, Complex.exp_pi_mul_I, neg_one_smul]

/-- Pointwise modulus equality for `gaborTransform` at `u` is equivalent to modulus equality for
`Gabor.bargmannTransformPi` at `starRingEnd ℂ u`. -/
theorem norm_gaborTransform_eq_iff_norm_bargmannTransformPi_eq
    (f h : Lp ℂ 2 (volume : Measure ℝ)) (u : ℂ) :
    ‖gaborTransform f u.re u.im‖ = ‖gaborTransform h u.re u.im‖ ↔
      ‖Gabor.bargmannTransformPi f (starRingEnd ℂ u)‖ =
        ‖Gabor.bargmannTransformPi h (starRingEnd ℂ u)‖ := by
  have hf := congrArg norm (gaborTransform_mul_bargmannEta f (starRingEnd ℂ u))
  have hh := congrArg norm (gaborTransform_mul_bargmannEta h (starRingEnd ℂ u))
  simp only [Complex.conj_re, Complex.conj_im, neg_neg, norm_mul] at hf hh
  have heta : ‖Gabor.bargmannEta (starRingEnd ℂ u)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gabor.bargmannEta_ne_zero (starRingEnd ℂ u))
  have hc : ‖(((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  constructor
  · intro heq
    have hmul : ‖gaborTransform f u.re u.im‖ * ‖Gabor.bargmannEta (starRingEnd ℂ u)‖ =
        ‖gaborTransform h u.re u.im‖ * ‖Gabor.bargmannEta (starRingEnd ℂ u)‖ := by
      rw [heq]
    rw [hf, hh] at hmul
    exact mul_left_cancel₀ hc hmul
  · intro heq
    have hmul : ‖(((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹‖ *
          ‖Gabor.bargmannTransformPi f (starRingEnd ℂ u)‖ =
        ‖(((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹‖ *
          ‖Gabor.bargmannTransformPi h (starRingEnd ℂ u)‖ := by
      rw [heq]
    rw [← hf, ← hh] at hmul
    exact mul_right_cancel₀ heta hmul

/-- `LpPhaseEquiv f h` is equivalent to `PhaseEquiv` of their `π`-scaled Bargmann transforms. -/
theorem lpPhaseEquiv_iff_bargmannTransformPi_phaseEquiv
    (f h : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.LpPhaseEquiv f h ↔
      Gabor.PhaseEquiv (Gabor.bargmannTransformPi f : ℂ → ℂ)
        (Gabor.bargmannTransformPi h : ℂ → ℂ) := by
  rw [Gabor.lpPhaseEquiv_iff, Gabor.phaseEquiv_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨θ, fun z ↦ ?_⟩
    rw [map_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, Gabor.bargmannTransformPi.injective (RKHS.ext fun z ↦ ?_)⟩
    rw [map_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hθ z]

private lemma isGaborPhaseRetrievalSet_of_fock
    {X : Set (Lp ℂ 2 (volume : Measure ℝ))} {S : Set (ℂ → ℂ)} {U : Set ℂ}
    (hmap : ∀ f ∈ X, (Gabor.bargmannTransformPi f : ℂ → ℂ) ∈ S)
    (hU : ∀ F H : Complex.BargmannFockSpace Real.pi,
      (F : ℂ → ℂ) ∈ S → (H : ℂ → ℂ) ∈ S →
      (∀ v ∈ starRingEnd ℂ '' U, ‖F v‖ = ‖H v‖) →
      Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ)) :
    IsGaborPhaseRetrievalSet X U := by
  rw [isGaborPhaseRetrievalSet_iff]
  intro f hf h hh heq
  rw [lpPhaseEquiv_iff_bargmannTransformPi_phaseEquiv]
  refine hU (Gabor.bargmannTransformPi f) (Gabor.bargmannTransformPi h) (hmap f hf)
    (hmap h hh) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (norm_gaborTransform_eq_iff_norm_bargmannTransformPi_eq f h u).mp (heq u hu)

/-- A Fock phase retrieval set `(starRingEnd ℂ '' U)` for `α = π` yields a Gabor phase retrieval
set `U` on `L²(ℝ, ℂ)`. -/
theorem isGaborPhaseRetrievalSet_univ_of_fock {U : Set ℂ}
    (hU : IsFockPhaseRetrievalSet Real.pi (starRingEnd ℂ '' U)) :
    IsGaborPhaseRetrievalSet Set.univ U := by
  rw [isFockPhaseRetrievalSet_iff] at hU
  exact isGaborPhaseRetrievalSet_of_fock (S := Set.univ) (fun _ _ ↦ Set.mem_univ _)
    (fun F H _ _ hFH ↦ hU F H hFH)

/-- A phase retrieval uniqueness set `(starRingEnd ℂ '' U)` for `BargmannFockSpace Real.pi ∩ S^*`
yields a Gabor phase retrieval set `U` on `realL2`. -/
theorem isGaborPhaseRetrievalSet_realL2_of_fock_symConj {U : Set ℂ}
    (hU : ∀ F H : Complex.BargmannFockSpace Real.pi,
      (F : ℂ → ℂ) ∈ symConj → (H : ℂ → ℂ) ∈ symConj →
      (∀ v ∈ starRingEnd ℂ '' U, ‖F v‖ = ‖H v‖) →
      Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ)) :
    IsGaborPhaseRetrievalSet realL2 U :=
  isGaborPhaseRetrievalSet_of_fock
    (fun f hf ↦ (bargmannTransformPi_mem_symConj_iff f).mpr hf) hU

/-- A phase retrieval uniqueness set `(starRingEnd ℂ '' U)` for
`BargmannFockSpace Real.pi ∩ S^*_-` yields a Gabor phase retrieval set `U` on `evenRealL2`. -/
theorem isGaborPhaseRetrievalSet_evenRealL2_of_fock_symEvenConj {U : Set ℂ}
    (hU : ∀ F H : Complex.BargmannFockSpace Real.pi,
      (F : ℂ → ℂ) ∈ symEvenConj → (H : ℂ → ℂ) ∈ symEvenConj →
      (∀ v ∈ starRingEnd ℂ '' U, ‖F v‖ = ‖H v‖) →
      Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ)) :
    IsGaborPhaseRetrievalSet evenRealL2 U :=
  isGaborPhaseRetrievalSet_of_fock
    (fun f hf ↦ (bargmannTransformPi_mem_symEvenConj_iff f).mpr hf) hU

end Papers.arxiv_2308_00385
