module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, David Ruhe, Patrick Forré,
   "On the Effectiveness of Hybrid Mutual Information Estimation", arXiv:2306.00608 (v1),
   https://arxiv.org/abs/2306.00608v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00608.Defs

import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Variational, Donsker–Varadhan, and Iterative Hybrid Mutual Information Bounds

Formalization of Sections 2–3 (`eq:mi_def`, `eq:mi_lbound`, Eqs. 3–10, Section 3.1 discriminative
specialization, Section 3.3 iterative gap-minimization equivalences) and Appendices C.1 and C.3 of
Federici, Ruhe, and Forré (`arXiv:2306.00608v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_00608.mutualInfo_eq_variationalMILowerBound_add_klDiv`: exact decomposition
  $I(P) = I_q(P, Q) + \mathrm{KL}(P \Vert Q)$ (Eq. 2 and Appendix C.1).
* `Papers.arxiv_2306_00608.variationalMILowerBound_le_toReal_mutualInfo` and
  `Papers.arxiv_2306_00608.variationalMILowerBound_eq_toReal_mutualInfo_iff`: variational lower
  bound $I_q(P, Q) \le I(P)$ with equality if and only if $Q = P$ (Eq. 2).
* `Papers.arxiv_2306_00608.criticPartition_eq_criticPartition_sub_llr`,
  `Papers.arxiv_2306_00608.criticTilt_eq_criticTilt_sub_llr`,
  `Papers.arxiv_2306_00608.criticPartition_llr_add`,
  `Papers.arxiv_2306_00608.criticTilt_llr_add`: importance-sampling change of reference and
  energy reparameterization $F = \log r + f$ (Eqs. 3–6).
* `Papers.arxiv_2306_00608.variationalMILowerBound_criticTilt_eq_add_unnormKL`: general hybrid
  decomposition $I_q(P, Q) = I_r(P, R) + \mathrm{KL}_f(P \Vert R)$ for $Q = R.\mathrm{tilted}\,f$
  (Eq. 7).
* `Papers.arxiv_2306_00608.toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt`,
  `Papers.arxiv_2306_00608.unnormKL_le_toReal_klDiv`, and
  `Papers.arxiv_2306_00608.unnormKL_optimal_critic`: Donsker–Varadhan representation
  $\mathrm{KL}_f(P \Vert R) \le \mathrm{KL}(P \Vert R)$ and optimal critic tightness for
  $f^*_k = \log(dP/dR) + k$ (Eqs. 8–9).
* `Papers.arxiv_2306_00608.variationalMILowerBound_criticTilt_const`,
  `Papers.arxiv_2306_00608.le_sSup_variationalMILowerBound_criticTilt`,
  `Papers.arxiv_2306_00608.sSup_generative_le_sSup_hybrid`: constant-critic specialization and
  hybrid supremum improvement over generative families (Eq. 10 and Appendix C.3).
* `Papers.arxiv_2306_00608.variationalMILowerBound_criticTilt_prod_marginals`: discriminative
  specialization at $R = P_X \otimes P_Y$ (Table 1 and Section 3.1).
* `Papers.arxiv_2306_00608.isMaxOn_variationalMILowerBound_iff_isMinOn_klDiv`,
  `Papers.arxiv_2306_00608.isMaxOn_unnormKL_iff_isMaxOn_variationalMILowerBound`,
  `Papers.arxiv_2306_00608.isMaxOn_unnormKL_iff_isMinOn_klDiv`: two-step iterative
  variational-gap minimization equivalences (Section 3.3, Eq. 14 / `eq:energy_objective`).

## Source correspondence

* `sections/introduction.tex` (`eq:mi_def`, `eq:mi_lbound`, `tab:approaches`) and
  `appendix/proofs.tex` (`app:ir_kl_composition`): `toReal_mutualInfo_eq_integral_llr`,
  `mutualInfo_eq_variationalMILowerBound_add_klDiv`,
  `variationalMILowerBound_le_toReal_mutualInfo`,
  `variationalMILowerBound_eq_toReal_mutualInfo_iff`.
* `sections/mutual_information.tex` (Eqs. 3–10, Section 3.1, Section 3.3) and
  `appendix/proofs.tex` (Section C.3): all remaining declarations in this module.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_00608

section VariationalGapAndLowerBound

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Expression of the real-valued mutual information `(mutualInfo P).toReal` as the expectation of
the log-likelihood ratio $\log(dP / d(P_X \otimes P_Y))$ under $P$ whenever
$P \ll P_X \otimes P_Y$. -/
theorem toReal_mutualInfo_eq_integral_llr (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hac : P ≪ P.fst.prod P.snd) :
    (mutualInfo P).toReal = ∫ z, llr P (P.fst.prod P.snd) z ∂P := by
  rw [mutualInfo_def, toReal_klDiv_of_measure_eq hac (by simp)]

/-- **Variational gap decomposition**: for probability measures $P, Q$ on $\alpha \times \beta$
with $P \ll Q \ll P_X \otimes P_Y$ and $P$-integrable log-likelihood ratios, the mutual
information decomposes into the variational lower bound plus the variational gap
$\mathrm{KL}(P \Vert Q)$:
`(mutualInfo P).toReal = variationalMILowerBound P Q + (klDiv P Q).toReal`. -/
theorem mutualInfo_eq_variationalMILowerBound_add_klDiv (P Q : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQ : Q ≪ P.fst.prod P.snd)
    (hintPQ : Integrable (llr P Q) P) (hintQ : Integrable (llr Q (P.fst.prod P.snd)) P) :
    (mutualInfo P).toReal = variationalMILowerBound P Q + (klDiv P Q).toReal := by
  have hP : P ≪ P.fst.prod P.snd := hPQ.trans hQ
  have hchain : llr P Q + llr Q (P.fst.prod P.snd) =ᵐ[P] llr P (P.fst.prod P.snd) :=
    TauCeti.llr_add_llr hPQ hP
  rw [toReal_mutualInfo_eq_integral_llr P hP, variationalMILowerBound_def,
    toReal_klDiv_of_measure_eq hPQ (by simp), ← integral_congr_ae hchain, Pi.add_def,
    integral_add hintPQ hintQ, add_comm]

/-- **Variational mutual information lower bound**: whenever $\mathrm{KL}(P \Vert Q) < \infty$,
$Q \ll P_X \otimes P_Y$, and $\log(dQ / d(P_X \otimes P_Y))$ is $P$-integrable,
`variationalMILowerBound P Q ≤ (mutualInfo P).toReal`. -/
theorem variationalMILowerBound_le_toReal_mutualInfo (P Q : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv P Q ≠ ∞) (hQ : Q ≪ P.fst.prod P.snd)
    (hintQ : Integrable (llr Q (P.fst.prod P.snd)) P) :
    variationalMILowerBound P Q ≤ (mutualInfo P).toReal := by
  obtain ⟨hPQ, hintPQ⟩ := klDiv_ne_top_iff.mp hkl
  rw [mutualInfo_eq_variationalMILowerBound_add_klDiv P Q hPQ hQ hintPQ hintQ]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **Tightness of the variational lower bound**: assuming $\mathrm{KL}(P \Vert Q) < \infty$,
$Q \ll P_X \otimes P_Y$, and $P$-integrability of $\log(dQ / d(P_X \otimes P_Y))$, equality
`variationalMILowerBound P Q = (mutualInfo P).toReal` holds if and only if $Q = P$. -/
theorem variationalMILowerBound_eq_toReal_mutualInfo_iff (P Q : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv P Q ≠ ∞) (hQ : Q ≪ P.fst.prod P.snd)
    (hintQ : Integrable (llr Q (P.fst.prod P.snd)) P) :
    variationalMILowerBound P Q = (mutualInfo P).toReal ↔ Q = P := by
  obtain ⟨hPQ, hintPQ⟩ := klDiv_ne_top_iff.mp hkl
  rw [mutualInfo_eq_variationalMILowerBound_add_klDiv P Q hPQ hQ hintPQ hintQ, eq_comm,
    add_eq_left, ENNReal.toReal_eq_zero_iff, or_iff_left hkl, klDiv_eq_zero_iff, eq_comm]

end VariationalGapAndLowerBound

section GeneralBoundAndDonskerVaradhan

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private lemma llr_tilted_prod_ae {P R : Measure (α × β)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : α × β → ℝ}
    (hPR : P ≪ R) (hR : R ≪ P.fst.prod P.snd)
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) :
    llr (R.tilted f) (P.fst.prod P.snd) =ᵐ[P]
      fun z ↦ f z - Real.log (∫ w, Real.exp (f w) ∂R) + llr R (P.fst.prod P.snd) z := by
  have : IsProbabilityMeasure (R.tilted f) := isProbabilityMeasure_tilted hexpR
  have hQR : R.tilted f ≪ R := tilted_absolutelyContinuous R f
  have hPQ : P ≪ R.tilted f := hPR.trans (absolutelyContinuous_tilted hexpR)
  have hchain : llr (R.tilted f) R + llr R (P.fst.prod P.snd) =ᵐ[P]
      llr (R.tilted f) (P.fst.prod P.snd) :=
    hPQ.ae_eq (TauCeti.llr_add_llr hQR (hQR.trans hR))
  have hleft : llr (R.tilted f) R =ᵐ[P] fun z ↦ f z - Real.log (∫ w, Real.exp (f w) ∂R) :=
    hPR.ae_eq (log_rnDeriv_tilted_left_self hexpR)
  filter_upwards [hchain, hleft] with z hcz hlz
  rw [← hcz, Pi.add_apply, hlz]

/-- Integrability of $\log(d(\mathrm{criticTilt}\,R\,f) / d(P_X \otimes P_Y))$ under $P$ when $f$
is $P$-integrable and $e^f$ is $R$-integrable. -/
theorem integrable_llr_criticTilt_prod {P R : Measure (α × β)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : α × β → ℝ}
    (hPR : P ≪ R) (hR : R ≪ P.fst.prod P.snd) (hfP : Integrable f P)
    (hintR : Integrable (llr R (P.fst.prod P.snd)) P)
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) :
    Integrable (llr (criticTilt R f) (P.fst.prod P.snd)) P := by
  rw [criticTilt_def]
  exact (integrable_congr (llr_tilted_prod_ae hPR hR hexpR)).mpr
    ((hfP.sub (integrable_const _)).add hintR)

/-- **General hybrid variational decomposition**: for $Q = \mathrm{criticTilt}\,R\,f$,
`variationalMILowerBound P (criticTilt R f) = variationalMILowerBound P R + unnormKL P R f`. -/
theorem variationalMILowerBound_criticTilt_eq_add_unnormKL (P R : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : α × β → ℝ}
    (hPR : P ≪ R) (hR : R ≪ P.fst.prod P.snd) (hfP : Integrable f P)
    (hintR : Integrable (llr R (P.fst.prod P.snd)) P)
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) :
    variationalMILowerBound P (criticTilt R f) =
      variationalMILowerBound P R + unnormKL P R f := by
  have hadd : ∫ z, (f z - Real.log (∫ w, Real.exp (f w) ∂R) + llr R (P.fst.prod P.snd) z) ∂P =
      ∫ z, (f z - Real.log (∫ w, Real.exp (f w) ∂R)) ∂P +
        ∫ z, llr R (P.fst.prod P.snd) z ∂P :=
    integral_add (hfP.sub (integrable_const _)) hintR
  rw [variationalMILowerBound_def, variationalMILowerBound_def, unnormKL_def, criticTilt_def,
    criticPartition_def, integral_congr_ae (llr_tilted_prod_ae hPR hR hexpR), hadd,
    integral_sub hfP (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **Donsker–Varadhan gap identity**: for probability measures $P, R$ with $P \ll R$,
$P$-integrable $f$ and $\log(dP/dR)$, and $R$-integrable $e^f$,
`(klDiv P R).toReal = unnormKL P R f + (klDiv P (criticTilt R f)).toReal`. -/
theorem toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt (P R : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : γ → ℝ}
    (hPR : P ≪ R) (hfP : Integrable f P)
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) (hintPR : Integrable (llr P R) P) :
    (klDiv P R).toReal = unnormKL P R f + (klDiv P (criticTilt R f)).toReal := by
  have : IsProbabilityMeasure (R.tilted f) := isProbabilityMeasure_tilted hexpR
  have hPQ : P ≪ R.tilted f := hPR.trans (absolutelyContinuous_tilted hexpR)
  have hintPQ : Integrable (llr P (R.tilted f)) P :=
    integrable_llr_tilted_right hPR hfP hintPR hexpR
  have hid := integral_llr_tilted_right hPR hfP hexpR hintPR
  rw [toReal_klDiv_of_measure_eq hPR (by simp), unnormKL_def, criticTilt_def,
    criticPartition_def, toReal_klDiv_of_measure_eq hPQ (by simp), hid]
  ring

/-- **Donsker–Varadhan lower bound**: under the integrability assumptions of
`toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt`,
`unnormKL P R f ≤ (klDiv P R).toReal`. -/
theorem unnormKL_le_toReal_klDiv (P R : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : γ → ℝ}
    (hPR : P ≪ R) (hfP : Integrable f P)
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) (hintPR : Integrable (llr P R) P) :
    unnormKL P R f ≤ (klDiv P R).toReal := by
  rw [toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt P R hPR hfP hexpR hintPR]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **Donsker–Varadhan equality characterization**: equality `unnormKL P R f = (klDiv P R).toReal`
holds if and only if `criticTilt R f = P`. -/
theorem unnormKL_eq_toReal_klDiv_iff (P R : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : γ → ℝ}
    (hPR : P ≪ R) (hfP : Integrable f P)
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) (hintPR : Integrable (llr P R) P) :
    unnormKL P R f = (klDiv P R).toReal ↔ criticTilt R f = P := by
  have : IsProbabilityMeasure (criticTilt R f) := isProbabilityMeasure_criticTilt hexpR
  have hPQ : P ≪ criticTilt R f := hPR.trans (absolutelyContinuous_criticTilt hexpR)
  have hintPQ : Integrable (llr P (criticTilt R f)) P := by
    rw [criticTilt_def]
    exact integrable_llr_tilted_right hPR hfP hintPR hexpR
  have hne : klDiv P (criticTilt R f) ≠ ∞ := klDiv_ne_top hPQ hintPQ
  rw [toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt P R hPR hfP hexpR hintPR, eq_comm,
    add_eq_left, ENNReal.toReal_eq_zero_iff, or_iff_left hne, klDiv_eq_zero_iff, eq_comm]

/-- Shifting the log-likelihood ratio `llr P R` by an additive constant $k$ tilts a mutually
absolutely continuous proposal $R$ back to $P$. -/
theorem criticTilt_llr_add_const (P R : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hPR : P ≪ R) (hRP : R ≪ P) (k : ℝ) :
    criticTilt R (fun z ↦ llr P R z + k) = P := by
  rw [criticTilt_add_const, criticTilt_def]
  have hae : (fun z ↦ Real.exp (llr P R z)) =ᵐ[R] fun z ↦ (P.rnDeriv R z).toReal :=
    exp_llr_of_ac' P R hRP
  have hZ : ∫ z, Real.exp (llr P R z) ∂R = 1 := by
    rw [integral_congr_ae hae, Measure.integral_toReal_rnDeriv hPR, probReal_univ]
  ext s hs
  rw [tilted_apply' R (llr P R) hs, hZ, ← Measure.setLIntegral_rnDeriv hPR s]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae, Measure.rnDeriv_lt_top P R] with z hz htop
  rw [div_one, hz, ENNReal.ofReal_toReal htop.ne]

/-- **Optimal critic tightness**: for $f^*_k(z) = \mathrm{llr}\,P\,R\,z + k$ with mutually
absolutely continuous probability measures $P \ll R$ and $R \ll P$,
`criticTilt R (fun z ↦ llr P R z + k) = P` and
`unnormKL P R (fun z ↦ llr P R z + k) = (klDiv P R).toReal`. -/
theorem unnormKL_optimal_critic (P R : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hPR : P ≪ R) (hRP : R ≪ P) (hintPR : Integrable (llr P R) P) (k : ℝ) :
    criticTilt R (fun z ↦ llr P R z + k) = P ∧
      unnormKL P R (fun z ↦ llr P R z + k) = (klDiv P R).toReal := by
  have htilt : criticTilt R (fun z ↦ llr P R z + k) = P :=
    criticTilt_llr_add_const P R hPR hRP k
  refine ⟨htilt, ?_⟩
  have hae : (fun z ↦ Real.exp (llr P R z)) =ᵐ[R] fun z ↦ (P.rnDeriv R z).toReal :=
    exp_llr_of_ac' P R hRP
  have hexpR : Integrable (fun z ↦ Real.exp (llr P R z)) R :=
    (integrable_congr hae).mpr (Measure.integrable_toReal_rnDeriv)
  rw [unnormKL_add_const hintPR hexpR k, unnormKL_def, criticPartition_def,
    integral_congr_ae hae, Measure.integral_toReal_rnDeriv hPR, probReal_univ, Real.log_one,
    sub_zero, toReal_klDiv_of_measure_eq hPR (by simp)]

/-- **Constant critic specialization**: when $f(z) = k$ is constant, the critic-tilted variational
lower bound reduces to the generative proposal bound `variationalMILowerBound P R`. -/
theorem variationalMILowerBound_criticTilt_const (P R : Measure (α × β))
    [IsProbabilityMeasure R] (k : ℝ) :
    variationalMILowerBound P (criticTilt R (fun _ ↦ k)) = variationalMILowerBound P R := by
  rw [criticTilt_const]

private lemma variationalMILowerBound_criticTilt_le_of_any (P R : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hPR : P ≪ R) (hR : R ≪ P.fst.prod P.snd)
    (hintPR : Integrable (llr P R) P) (hintR : Integrable (llr R (P.fst.prod P.snd)) P)
    (f : α × β → ℝ) :
    variationalMILowerBound P (criticTilt R f) ≤ (mutualInfo P).toReal := by
  by_cases hexpR : Integrable (fun z ↦ Real.exp (f z)) R
  · by_cases hfP : Integrable f P
    · have : IsProbabilityMeasure (criticTilt R f) := isProbabilityMeasure_criticTilt hexpR
      have hPQ : P ≪ criticTilt R f := hPR.trans (absolutelyContinuous_criticTilt hexpR)
      have hintPQ : Integrable (llr P (criticTilt R f)) P := by
        rw [criticTilt_def]
        exact integrable_llr_tilted_right hPR hfP hintPR hexpR
      have hkl : klDiv P (criticTilt R f) ≠ ∞ := klDiv_ne_top hPQ hintPQ
      have hQ : criticTilt R f ≪ P.fst.prod P.snd :=
        (criticTilt_absolutelyContinuous R f).trans hR
      have hintQ : Integrable (llr (criticTilt R f) (P.fst.prod P.snd)) P :=
        integrable_llr_criticTilt_prod hPR hR hfP hintR hexpR
      exact variationalMILowerBound_le_toReal_mutualInfo P (criticTilt R f) hkl hQ hintQ
    · have hae : llr (R.tilted f) (P.fst.prod P.snd) =ᵐ[P]
          fun z ↦ (f z - Real.log (∫ w, Real.exp (f w) ∂R)) + llr R (P.fst.prod P.snd) z :=
        llr_tilted_prod_ae hPR hR hexpR
      have hnot : ¬ Integrable (llr (criticTilt R f) (P.fst.prod P.snd)) P := by
        intro hintQ
        rw [criticTilt_def, integrable_congr hae] at hintQ
        have hsub : Integrable (fun z ↦ f z - Real.log (∫ w, Real.exp (f w) ∂R)) P :=
          (integrable_add_iff_integrable_left' hintR).mp hintQ
        exact hfP ((hsub.add (integrable_const _)).congr (ae_of_all _ fun z ↦ sub_add_cancel _ _))
      rw [variationalMILowerBound_def, integral_undef hnot]
      exact ENNReal.toReal_nonneg
  · rw [variationalMILowerBound_def, criticTilt_def, tilted_of_not_integrable hexpR]
    have hzero : (0 : Measure (α × β)).rnDeriv (P.fst.prod P.snd) =ᵐ[P] 0 :=
      (hPR.trans hR).ae_eq (Measure.rnDeriv_zero _)
    have hllr0 : llr (0 : Measure (α × β)) (P.fst.prod P.snd) =ᵐ[P] 0 := by
      filter_upwards [hzero] with z hz
      simp [llr_def, hz]
    rw [integral_congr_ae hllr0]
    simp only [Pi.zero_apply, integral_zero]
    exact ENNReal.toReal_nonneg

/-- **Upper boundedness of critic-tilted variational bounds**: for any family of critics
$\mathcal{F}$, the image of $\mathcal{F}$ under $f \mapsto I_q(P, R.\mathrm{tilted}\,f)$ is
bounded above by `(mutualInfo P).toReal`. -/
theorem bddAbove_variationalMILowerBound_criticTilt (P R : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hPR : P ≪ R) (hR : R ≪ P.fst.prod P.snd)
    (hintPR : Integrable (llr P R) P) (hintR : Integrable (llr R (P.fst.prod P.snd)) P)
    (F : Set ((α × β) → ℝ)) :
    BddAbove ((fun f ↦ variationalMILowerBound P (criticTilt R f)) '' F) := by
  refine ⟨(mutualInfo P).toReal, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  exact variationalMILowerBound_criticTilt_le_of_any P R hPR hR hintPR hintR f

/-- **Critic-family improvement over a fixed proposal**: if $\mathcal{F}$ contains a constant
critic $f(z) = k$, then
`variationalMILowerBound P R ≤ sSup ((fun f ↦ variationalMILowerBound P (criticTilt R f)) '' F)`.
-/
theorem le_sSup_variationalMILowerBound_criticTilt (P R : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hPR : P ≪ R) (hR : R ≪ P.fst.prod P.snd)
    (hintPR : Integrable (llr P R) P) (hintR : Integrable (llr R (P.fst.prod P.snd)) P)
    {F : Set ((α × β) → ℝ)} {k : ℝ} (hk : (fun _ : α × β ↦ k) ∈ F) :
    variationalMILowerBound P R ≤
      sSup ((fun f ↦ variationalMILowerBound P (criticTilt R f)) '' F) := by
  calc variationalMILowerBound P R
      = variationalMILowerBound P (criticTilt R (fun _ ↦ k)) :=
          (variationalMILowerBound_criticTilt_const P R k).symm
    _ ≤ sSup ((fun f ↦ variationalMILowerBound P (criticTilt R f)) '' F) :=
          le_csSup (bddAbove_variationalMILowerBound_criticTilt P R hPR hR hintPR hintR F)
            ⟨fun _ ↦ k, hk, rfl⟩

/-- **Hybrid family dominates generative family (Appendix C.3)**: if $\mathcal{F}$ contains a
constant critic and $\mathcal{R}$ is a nonempty family of regular proposals, then
$$\sup_{r \in \mathcal{R}} I_r(P, r) \le
  \sup_{(r, f) \in \mathcal{R} \times \mathcal{F}} I_q(P, r.\mathrm{tilted}\,f).$$ -/
theorem sSup_generative_le_sSup_hybrid (P : Measure (α × β)) [IsProbabilityMeasure P]
    {ℛ : Set (Measure (α × β))} (hℛ_ne : ℛ.Nonempty)
    (hℛ_prob : ∀ R ∈ ℛ, IsProbabilityMeasure R)
    (hℛ_reg : ∀ R ∈ ℛ, P ≪ R ∧ R ≪ P.fst.prod P.snd ∧
      Integrable (llr P R) P ∧ Integrable (llr R (P.fst.prod P.snd)) P)
    {F : Set ((α × β) → ℝ)} {k : ℝ} (hk : (fun _ : α × β ↦ k) ∈ F) :
    sSup ((fun R ↦ variationalMILowerBound P R) '' ℛ) ≤
      sSup ((fun p : Measure (α × β) × ((α × β) → ℝ) ↦
        variationalMILowerBound P (criticTilt p.1 p.2)) '' (ℛ ×ˢ F)) := by
  have hbdd : BddAbove ((fun p : Measure (α × β) × ((α × β) → ℝ) ↦
      variationalMILowerBound P (criticTilt p.1 p.2)) '' (ℛ ×ˢ F)) := by
    refine ⟨(mutualInfo P).toReal, ?_⟩
    rintro _ ⟨⟨R, f⟩, ⟨hR_mem, _⟩, rfl⟩
    have : IsProbabilityMeasure R := hℛ_prob R hR_mem
    obtain ⟨hPR, hR, hintPR, hintR⟩ := hℛ_reg R hR_mem
    exact variationalMILowerBound_criticTilt_le_of_any P R hPR hR hintPR hintR f
  refine csSup_le (hℛ_ne.image _) ?_
  rintro _ ⟨R, hR_mem, rfl⟩
  have : IsProbabilityMeasure R := hℛ_prob R hR_mem
  calc variationalMILowerBound P R
      = variationalMILowerBound P (criticTilt R (fun _ ↦ k)) :=
          (variationalMILowerBound_criticTilt_const P R k).symm
    _ ≤ sSup ((fun p : Measure (α × β) × ((α × β) → ℝ) ↦
          variationalMILowerBound P (criticTilt p.1 p.2)) '' (ℛ ×ˢ F)) :=
          le_csSup hbdd ⟨(R, fun _ ↦ k), ⟨hR_mem, hk⟩, rfl⟩

end GeneralBoundAndDonskerVaradhan

section EnergyReparameterization

variable {γ : Type*} [MeasurableSpace γ]

/-- **Exponential normalization on a $\sigma$-finite base measure (Eq. 3)**: whenever
$e^F \in L^1(\lambda)$ for a nonzero base measure $\lambda$, `criticTilt lam F` is a
probability measure. -/
theorem isProbabilityMeasure_criticTilt_of_sigmaFinite (lam : Measure γ) [NeZero lam]
    {F : γ → ℝ} (hF : Integrable (fun z ↦ Real.exp (F z)) lam) :
    IsProbabilityMeasure (criticTilt lam F) := by
  rw [criticTilt_def]
  exact isProbabilityMeasure_tilted hF

/-- **Importance-sampling normalization identity (Eqs. 4–5)**: for a $\sigma$-finite base measure
$\lambda$ and a mutually absolutely continuous probability proposal $R$ ($R \ll \lambda$ and
$\lambda \ll R$), the partition function of a negative energy $F$ under $\lambda$ equals the
importance-weighted partition function of $F - \log(dR/d\lambda)$ under $R$. -/
theorem criticPartition_eq_criticPartition_sub_llr (lam R : Measure γ)
    [SigmaFinite lam] [IsProbabilityMeasure R]
    (hRlam : R ≪ lam) (hlamR : lam ≪ R) (F : γ → ℝ) :
    criticPartition lam F = criticPartition R (fun z ↦ F z - llr R lam z) := by
  rw [criticPartition_def, criticPartition_def, ← integral_toReal_rnDeriv_mul hlamR]
  refine integral_congr_ae ?_
  filter_upwards [exp_neg_llr hRlam] with z hz
  rw [← hz, sub_eq_add_neg, Real.exp_add, mul_comm]

/-- **Importance-sampling critic-tilt identity (Eqs. 4–6)**: tilting a $\sigma$-finite base
measure $\lambda$ by negative energy $F$ produces the same probability measure as tilting a
mutually absolutely continuous proposal $R$ by $F - \log(dR/d\lambda)$. -/
theorem criticTilt_eq_criticTilt_sub_llr (lam R : Measure γ)
    [SigmaFinite lam] [IsProbabilityMeasure R]
    (hRlam : R ≪ lam) (hlamR : lam ≪ R) (F : γ → ℝ) :
    criticTilt lam F = criticTilt R (fun z ↦ F z - llr R lam z) := by
  rw [criticTilt_def, criticTilt_def]
  by_cases hF : AEMeasurable F lam
  · have hZ : ∫ z, Real.exp (F z) ∂lam = ∫ z, Real.exp (F z - llr R lam z) ∂R := by
      simpa only [criticPartition_def] using
        criticPartition_eq_criticPartition_sub_llr lam R hRlam hlamR F
    have hZ_nonneg : 0 ≤ ∫ z, Real.exp (F z) ∂lam :=
      integral_nonneg fun z ↦ (Real.exp_pos (F z)).le
    ext s hs
    rw [tilted_apply' _ _ hs, tilted_apply' _ _ hs, hZ]
    have hg_meas : AEMeasurable
        (fun z ↦ ENNReal.ofReal (Real.exp (F z) / ∫ w, Real.exp (F w - llr R lam w) ∂R)) R := by
      have hFR : AEMeasurable F R := hF.mono_ac hRlam
      exact ((measurable_exp.comp_aemeasurable hFR).div_const _).ennreal_ofReal
    rw [← setLIntegral_rnDeriv_mul hlamR hg_meas hs]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [exp_neg_llr hRlam, Measure.rnDeriv_lt_top lam R] with z hz htop _
    have hrn_eq : lam.rnDeriv R z = ENNReal.ofReal (Real.exp (-llr R lam z)) := by
      rw [hz, ENNReal.ofReal_toReal htop.ne]
    rw [hrn_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← hZ, mul_div_assoc',
      ← Real.exp_add, neg_add_eq_sub]
  · have hnotR : ¬ AEMeasurable (fun z ↦ F z - llr R lam z) R := by
      intro hsub
      apply hF
      have heq : (fun z ↦ F z - llr R lam z) + llr R lam = F := by
        ext z
        exact sub_add_cancel (F z) (llr R lam z)
      have hFR : AEMeasurable F R := heq ▸ hsub.add (measurable_llr R lam).aemeasurable
      exact hFR.mono_ac hlamR
    rw [tilted_of_not_aemeasurable hF, tilted_of_not_aemeasurable hnotR]

/-- **Energy reparameterization partition identity (Eq. 6)**: setting
$F(z) = \log(dR/d\lambda)(z) + f(z)$ recovers $Z_F(\lambda) = Z_f(R)$. -/
theorem criticPartition_llr_add (lam R : Measure γ)
    [SigmaFinite lam] [IsProbabilityMeasure R]
    (hRlam : R ≪ lam) (hlamR : lam ≪ R) (f : γ → ℝ) :
    criticPartition lam (fun z ↦ llr R lam z + f z) = criticPartition R f := by
  have hsub : (fun z ↦ (llr R lam z + f z) - llr R lam z) = f := by
    ext z
    ring
  rw [criticPartition_eq_criticPartition_sub_llr lam R hRlam hlamR, hsub]

/-- **Energy reparameterization distribution identity (Eq. 6)**: setting
$F(z) = \log(dR/d\lambda)(z) + f(z)$ recovers `criticTilt lam F = criticTilt R f`. -/
theorem criticTilt_llr_add (lam R : Measure γ)
    [SigmaFinite lam] [IsProbabilityMeasure R]
    (hRlam : R ≪ lam) (hlamR : lam ≪ R) (f : γ → ℝ) :
    criticTilt lam (fun z ↦ llr R lam z + f z) = criticTilt R f := by
  have hsub : (fun z ↦ (llr R lam z + f z) - llr R lam z) = f := by
    ext z
    ring
  rw [criticTilt_eq_criticTilt_sub_llr lam R hRlam hlamR, hsub]

end EnergyReparameterization

section DiscriminativeSpecialization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Discriminative specialization (Table 1 and Section 3.1, line 68)**: choosing the product of
marginals $R = P_X \otimes P_Y$ as proposal causes $I_r$ to vanish, reducing the tilted variational
bound to `unnormKL P (P.fst.prod P.snd) f`. -/
theorem variationalMILowerBound_criticTilt_prod_marginals (P : Measure (α × β))
    [IsProbabilityMeasure P] {f : α × β → ℝ}
    (hac : P ≪ P.fst.prod P.snd) (hfP : Integrable f P)
    (hexp : Integrable (fun z ↦ Real.exp (f z)) (P.fst.prod P.snd)) :
    variationalMILowerBound P (criticTilt (P.fst.prod P.snd) f) =
      unnormKL P (P.fst.prod P.snd) f := by
  have hint_self : Integrable (llr (P.fst.prod P.snd) (P.fst.prod P.snd)) P :=
    (integrable_congr (hac.ae_eq (llr_self (P.fst.prod P.snd)))).mpr (integrable_zero _ _ P)
  rw [variationalMILowerBound_criticTilt_eq_add_unnormKL P (P.fst.prod P.snd) hac
    Measure.AbsolutelyContinuous.rfl hfP hint_self hexp,
    variationalMILowerBound_prod_marginals P hac, zero_add]

/-- **Discriminative variational gap identity (Section 3.1)**: at $R = P_X \otimes P_Y$,
the mutual information splits into the unnormalized KL objective plus the KL gap
$\mathrm{KL}(P \Vert (P_X \otimes P_Y).\mathrm{tilted}\,f)$. -/
theorem toReal_mutualInfo_eq_unnormKL_add_klDiv_prod_marginals (P : Measure (α × β))
    [IsProbabilityMeasure P] {f : α × β → ℝ}
    (hac : P ≪ P.fst.prod P.snd) (hfP : Integrable f P)
    (hexp : Integrable (fun z ↦ Real.exp (f z)) (P.fst.prod P.snd))
    (hintP : Integrable (llr P (P.fst.prod P.snd)) P) :
    (mutualInfo P).toReal =
      unnormKL P (P.fst.prod P.snd) f +
        (klDiv P (criticTilt (P.fst.prod P.snd) f)).toReal := by
  rw [mutualInfo_def]
  exact toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt P (P.fst.prod P.snd) hac hfP hexp hintP

end DiscriminativeSpecialization

section IterativeGapMinimization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Proposal monotonicity (Section 3.3, Step 1)**: between two regular proposals $R_1, R_2$,
increasing `variationalMILowerBound P R` is equivalent to decreasing the variational gap
`(klDiv P R).toReal`. -/
theorem variationalMILowerBound_le_iff_klDiv_ge (P R₁ R₂ : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂]
    (hPR₁ : P ≪ R₁) (hR₁ : R₁ ≪ P.fst.prod P.snd)
    (hintPR₁ : Integrable (llr P R₁) P) (hintR₁ : Integrable (llr R₁ (P.fst.prod P.snd)) P)
    (hPR₂ : P ≪ R₂) (hR₂ : R₂ ≪ P.fst.prod P.snd)
    (hintPR₂ : Integrable (llr P R₂) P) (hintR₂ : Integrable (llr R₂ (P.fst.prod P.snd)) P) :
    variationalMILowerBound P R₁ ≤ variationalMILowerBound P R₂ ↔
      (klDiv P R₂).toReal ≤ (klDiv P R₁).toReal := by
  have h1 := mutualInfo_eq_variationalMILowerBound_add_klDiv P R₁ hPR₁ hR₁ hintPR₁ hintR₁
  have h2 := mutualInfo_eq_variationalMILowerBound_add_klDiv P R₂ hPR₂ hR₂ hintPR₂ hintR₂
  constructor <;> intro h <;> linarith

/-- **Step 1 argmax–argmin equivalence (Section 3.3)**: over a family $\mathcal{R}$ of regular
proposals, maximizing $I_r(P, R)$ is equivalent to minimizing the variational gap
$\mathrm{KL}(P \Vert R)$. -/
theorem isMaxOn_variationalMILowerBound_iff_isMinOn_klDiv (P : Measure (α × β))
    [IsProbabilityMeasure P] {ℛ : Set (Measure (α × β))}
    (hℛ_prob : ∀ R ∈ ℛ, IsProbabilityMeasure R)
    (hℛ_reg : ∀ R ∈ ℛ, P ≪ R ∧ R ≪ P.fst.prod P.snd ∧
      Integrable (llr P R) P ∧ Integrable (llr R (P.fst.prod P.snd)) P)
    {rHat : Measure (α × β)} (hrHat : rHat ∈ ℛ) :
    IsMaxOn (fun R ↦ variationalMILowerBound P R) ℛ rHat ↔
      IsMinOn (fun R ↦ (klDiv P R).toReal) ℛ rHat := by
  have : IsProbabilityMeasure rHat := hℛ_prob rHat hrHat
  obtain ⟨hPRhat, hRhat, hintPRhat, hintRhat⟩ := hℛ_reg rHat hrHat
  constructor
  · intro hmax R hR_mem
    have : IsProbabilityMeasure R := hℛ_prob R hR_mem
    obtain ⟨hPR, hR, hintPR, hintR⟩ := hℛ_reg R hR_mem
    exact (variationalMILowerBound_le_iff_klDiv_ge P R rHat hPR hR hintPR hintR
      hPRhat hRhat hintPRhat hintRhat).mp (hmax hR_mem)
  · intro hmin R hR_mem
    have : IsProbabilityMeasure R := hℛ_prob R hR_mem
    obtain ⟨hPR, hR, hintPR, hintR⟩ := hℛ_reg R hR_mem
    exact (variationalMILowerBound_le_iff_klDiv_ge P R rHat hPR hR hintPR hintR
      hPRhat hRhat hintPRhat hintRhat).mpr (hmin hR_mem)

/-- **Critic monotonicity (Section 3.3, Step 2, `eq:energy_objective`)**: for a fixed regular
proposal $\hat r$, increasing `unnormKL P rHat f` is equivalent both to increasing the tilted
variational lower bound `variationalMILowerBound P (criticTilt rHat f)` and to decreasing the
residual KL gap `(klDiv P (criticTilt rHat f)).toReal`. -/
theorem unnormKL_le_iff_klDiv_criticTilt_ge (P rHat : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure rHat]
    (hPR : P ≪ rHat) (hintPR : Integrable (llr P rHat) P)
    {f₁ f₂ : α × β → ℝ}
    (hf₁ : Integrable f₁ P) (hexp₁ : Integrable (fun z ↦ Real.exp (f₁ z)) rHat)
    (hf₂ : Integrable f₂ P) (hexp₂ : Integrable (fun z ↦ Real.exp (f₂ z)) rHat) :
    unnormKL P rHat f₁ ≤ unnormKL P rHat f₂ ↔
      (klDiv P (criticTilt rHat f₂)).toReal ≤ (klDiv P (criticTilt rHat f₁)).toReal := by
  have h1 := toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt P rHat hPR hf₁ hexp₁ hintPR
  have h2 := toReal_klDiv_eq_unnormKL_add_klDiv_criticTilt P rHat hPR hf₂ hexp₂ hintPR
  constructor <;> intro h <;> linarith

/-- **Step 2 argmax equivalence (`eq:energy_objective`)**: for a fixed regular proposal $\hat r$,
maximizing `unnormKL P rHat f` over $f \in \mathcal{F}$ is equivalent to maximizing the hybrid
variational bound `variationalMILowerBound P (criticTilt rHat f)`. -/
theorem isMaxOn_unnormKL_iff_isMaxOn_variationalMILowerBound (P rHat : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure rHat]
    (hPR : P ≪ rHat) (hR : rHat ≪ P.fst.prod P.snd)
    (hintR : Integrable (llr rHat (P.fst.prod P.snd)) P)
    {F : Set ((α × β) → ℝ)}
    (hF_reg : ∀ f ∈ F, Integrable f P ∧ Integrable (fun z ↦ Real.exp (f z)) rHat)
    {fHat : α × β → ℝ} (hfHat : fHat ∈ F) :
    IsMaxOn (fun f ↦ unnormKL P rHat f) F fHat ↔
      IsMaxOn (fun f ↦ variationalMILowerBound P (criticTilt rHat f)) F fHat := by
  obtain ⟨hfHatP, hexpHat⟩ := hF_reg fHat hfHat
  have hhat := variationalMILowerBound_criticTilt_eq_add_unnormKL P rHat hPR hR hfHatP hintR hexpHat
  constructor
  · intro hmax f hf_mem
    obtain ⟨hfP, hexp⟩ := hF_reg f hf_mem
    have hf := variationalMILowerBound_criticTilt_eq_add_unnormKL P rHat hPR hR hfP hintR hexp
    change variationalMILowerBound P (criticTilt rHat f) ≤
      variationalMILowerBound P (criticTilt rHat fHat)
    rw [hf, hhat]
    have hle : unnormKL P rHat f ≤ unnormKL P rHat fHat := hmax hf_mem
    exact add_le_add_right hle _
  · intro hmax f hf_mem
    obtain ⟨hfP, hexp⟩ := hF_reg f hf_mem
    have hf := variationalMILowerBound_criticTilt_eq_add_unnormKL P rHat hPR hR hfP hintR hexp
    have hle : variationalMILowerBound P rHat + unnormKL P rHat f ≤
        variationalMILowerBound P rHat + unnormKL P rHat fHat := by
      rw [← hf, ← hhat]
      exact hmax hf_mem
    exact le_of_add_le_add_left hle

/-- **Step 2 argmax–argmin equivalence (`eq:energy_objective`)**: for a fixed regular proposal
$\hat r$, maximizing `unnormKL P rHat f` over $f \in \mathcal{F}$ is equivalent to minimizing the
residual variational gap $\mathrm{KL}(P \Vert \hat r.\mathrm{tilted}\,f)$. -/
theorem isMaxOn_unnormKL_iff_isMinOn_klDiv (P rHat : Measure (α × β))
    [IsProbabilityMeasure P] [IsProbabilityMeasure rHat]
    (hPR : P ≪ rHat) (hintPR : Integrable (llr P rHat) P)
    {F : Set ((α × β) → ℝ)}
    (hF_reg : ∀ f ∈ F, Integrable f P ∧ Integrable (fun z ↦ Real.exp (f z)) rHat)
    {fHat : α × β → ℝ} (hfHat : fHat ∈ F) :
    IsMaxOn (fun f ↦ unnormKL P rHat f) F fHat ↔
      IsMinOn (fun f ↦ (klDiv P (criticTilt rHat f)).toReal) F fHat := by
  obtain ⟨hfHatP, hexpHat⟩ := hF_reg fHat hfHat
  constructor
  · intro hmax f hf_mem
    obtain ⟨hfP, hexp⟩ := hF_reg f hf_mem
    exact (unnormKL_le_iff_klDiv_criticTilt_ge P rHat hPR hintPR hfP hexp hfHatP hexpHat).mp
      (hmax hf_mem)
  · intro hmin f hf_mem
    obtain ⟨hfP, hexp⟩ := hF_reg f hf_mem
    exact (unnormKL_le_iff_klDiv_criticTilt_ge P rHat hPR hintPR hfP hexp hfHatP hexpHat).mpr
      (hmin hf_mem)

end IterativeGapMinimization

end Papers.arxiv_2306_00608
