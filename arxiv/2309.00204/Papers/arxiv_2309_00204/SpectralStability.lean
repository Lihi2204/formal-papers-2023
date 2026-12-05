module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v1),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00204.EnergyIntegral
public import Papers.arxiv_2309_00204.GreenResolvent

/-!
# Spectral Stability of the Receding Shock-Fronted Travelling Wave

This module assembles the main spectral stability theorem (Theorem 2.1),
Remarks 1--2, the full spectral decomposition of the linearised operator `L(ū)` on
`L²((-∞, 0); ℂ)`, and a joint non-vacuity verification at the running parameter values
`(a, b) = (1/5, 2/5)` for all `k > 0`, from Section 2.4.2 of Miller, Tam, Marangell,
Wechselberger, and Bradshaw-Hajek, *Analytic shock-fronted solutions to a reaction--diffusion
equation with negative diffusivity* (`arXiv:2309.00204v1`). All results are proved under standard
Lean axioms.

## Main declarations

* `twLinOp_spectrum_eq`: exact decomposition
  `σ(L(ū)) = closure B ∪ (Ω ∩ σ_p(L(ū)))`.
* `twLinOp_spectrally_stable`: main spectral stability theorem (`th:stability`): under the standing
  shock-domain hypotheses and `(1/2) D(ū)_{zz} + R'(ū) < 0` on `[0, u_l] ∪ [u_r, 1]`, every
  `λ ∈ σ(L(ū))` satisfies `Re(λ) < 0`.
* `zero_notMem_spectrum_twLinOp`, `zero_notMem_pointSpectrum_twLinOp`: absence of `λ = 0` from the
  spectrum and point spectrum on `L²₀((-∞, 0))` under the stability hypotheses (Remark 2).
* `twLinOp_spectrally_stable_oneFifth_twoFifths`: joint non-vacuity witness at
  `(a, b) = (1/5, 2/5)` and arbitrary `k > 0` (Figure 8), showing all hypotheses of
  `twLinOp_spectrally_stable` hold, `σ(L(ū))` is nonempty, and every `λ ∈ σ(L(ū))` has
  `Re(λ) < 0`.

## Source correspondence

* `ShockFrontedSolutions_R1.tex` (`arXiv:2309.00204v1`):
  - Section 2.4.2 (`subsubsection:TWS_Stability`): Theorem (`th:stability`), Remarks 1--2, and
    Figure 8 (`figure:allConditions`).

## Formalization Notes

None in this module (see `LinearisedOperator.lean` and `GreenResolvent.lean` for proof-step notes
in Section 2.4.2).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2309_00204

/-- Exact spectral decomposition of the linearised travelling-wave operator `twLinOp`:
`σ(L(ū)) = closure B ∪ (Ω ∩ σ_p(L(ū)))`. -/
theorem twLinOp_spectrum_eq {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    (twLinOp a b k hab hul hur hk).spectrum =
      closure (leftRegion a b k) ∪
        (omegaRegion a b k ∩ (twLinOp a b k hab hul hur hk).pointSpectrum) := by
  ext lam
  constructor
  · intro hlam
    by_cases hB : lam ∈ closure (leftRegion a b k)
    · exact Or.inl hB
    · have hΩ : lam ∈ omegaRegion a b k := by
        rwa [← compl_closure_leftRegion_eq_omegaRegion]
      have hmem : lam ∈ omegaRegion a b k ∩ (twLinOp a b k hab hul hur hk).spectrum := ⟨hΩ, hlam⟩
      rw [omegaRegion_inter_spectrum_eq_pointSpectrum hab hul hur hk] at hmem
      exact Or.inr hmem
  · rintro (hB | ⟨_, hp⟩)
    · exact closure_leftRegion_subset_spectrum hab hul hur hk hB
    · exact (twLinOp a b k hab hul hur hk).pointSpectrum_subset_spectrum hp

/-- **Spectral stability of the receding shock-fronted travelling wave**: under the shock-domain
bounds `a < b`, `0 < u_l`, `u_r < 1`, `0 < k`, and the pointwise stability inequality
`(1/2) D(ū)_{zz} + R'(ū) < 0` on `[0, u_l] ∪ [u_r, 1]`, every spectral value
`λ ∈ σ(L(ū))` lies strictly in the open left half-plane (`Re(λ) < 0`). -/
theorem twLinOp_spectrally_stable {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k)
    (hstab : ∀ u ∈ Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv a b k u + quadRDeriv a b k u < 0) :
    ∀ lam ∈ (twLinOp a b k hab hul hur hk).spectrum, lam.re < 0 := by
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hR1 : quadRDeriv a b k 1 < 0 := quadRDeriv_one_neg_of_stability_cond hur hstab
  intro lam hlam
  rw [twLinOp_spectrum_eq hab hul hur hk] at hlam
  rcases hlam with hB | ⟨hΩ, hp⟩
  · exact closure_leftRegion_re_neg hab hb1 hR1 hB
  · exact eigenvalue_omegaRegion_re_neg hab hul hur hk hstab hΩ hp

/-- Under the hypotheses of `twLinOp_spectrally_stable`, `0` does not lie in the spectrum of
`twLinOp`. -/
theorem zero_notMem_spectrum_twLinOp {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k)
    (hstab : ∀ u ∈ Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv a b k u + quadRDeriv a b k u < 0) :
    (0 : ℂ) ∉ (twLinOp a b k hab hul hur hk).spectrum := by
  intro h0
  have hlt := twLinOp_spectrally_stable hab hul hur hk hstab 0 h0
  simp only [Complex.zero_re, lt_self_iff_false] at hlt

/-- Under the hypotheses of `twLinOp_spectrally_stable`, `0` is not an eigenvalue of `twLinOp`
on `L²₀((-∞, 0))`. -/
theorem zero_notMem_pointSpectrum_twLinOp {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k)
    (hstab : ∀ u ∈ Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv a b k u + quadRDeriv a b k u < 0) :
    (0 : ℂ) ∉ (twLinOp a b k hab hul hur hk).pointSpectrum :=
  fun h0 ↦ zero_notMem_spectrum_twLinOp hab hul hur hk hstab
    ((twLinOp a b k hab hul hur hk).pointSpectrum_subset_spectrum h0)

/-- Joint non-vacuity witness at the running parameter values `(a, b) = (1/5, 2/5)` and arbitrary
`k > 0`: all hypotheses of `twLinOp_spectrally_stable` hold, the spectrum is nonempty (containing
`R'(1) - 1`), and every `λ ∈ σ(L(ū))` satisfies `Re(λ) < 0`. -/
theorem twLinOp_spectrally_stable_oneFifth_twoFifths {k : ℝ} (hk : 0 < k) :
    let hab : (1 / 5 : ℝ) < 2 / 5 := by norm_num
    let T := twLinOp (1 / 5) (2 / 5) k hab shockLeft_oneFifth_twoFifths_pos
      shockRight_oneFifth_twoFifths_lt_one hk
    T.spectrum.Nonempty ∧ ∀ lam ∈ T.spectrum, lam.re < 0 := by
  intro hab T
  refine ⟨⟨((quadRDeriv (1 / 5) (2 / 5) k 1 - 1 : ℝ) : ℂ), ?_⟩,
    twLinOp_spectrally_stable hab shockLeft_oneFifth_twoFifths_pos
      shockRight_oneFifth_twoFifths_lt_one hk (stability_cond_oneFifth_twoFifths hk)⟩
  apply closure_leftRegion_subset_spectrum hab shockLeft_oneFifth_twoFifths_pos
    shockRight_oneFifth_twoFifths_lt_one hk
  apply subset_closure
  rw [leftRegion_def, mem_ofPred_eq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, sub_lt_self_iff, zero_lt_one]

end Papers.arxiv_2309_00204
