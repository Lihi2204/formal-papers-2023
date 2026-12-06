module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12453.DualBasisExamples
public import Papers.arxiv_2312_12453.SignedHypergeometric

/-!
# Concrete Dual Multinomial and Signed Hypergeometric Examples

Formalizes the concrete Section 8 dual multinomial example (`DaggerSec`) and Appendix A Example
`SgnHypergeomEx` (`ExampleAppendix`) of Bart Jacobs and Dario Stein, *Overdrawing Urns using
Categories of Signed Probabilities* (`arXiv:2312.12453`, EPTCS 397, 2023, pp. 172–189), under
standard Lean axioms.

## Main declarations

* Section 8 `dmn[2]` example:
  `Papers.arxiv_2312_12453.omegaExample3`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_00`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_01`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_11`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_02`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_12`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_22`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_apply`,
  `Papers.arxiv_2312_12453.dualMultinomialDst_omegaExample3_00_neg`.
* Appendix A `SgnHypergeomEx` (`K = 2` and `K = 3` on `urn111`):
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_2_eq_hypergeometric`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_2_apply`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_3_eq_hypergeometric`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_3_eq_single`,
  `Papers.arxiv_2312_12453.hypergeometricDstK_urn111_3_eq_single`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_3_apply`.
* Appendix A `SgnHypergeomEx` (`K = 4` on `urn111`, exact overdrawing weights on `M[4](Fin 3)`):
  `Papers.arxiv_2312_12453.mlt34_400`..`Papers.arxiv_2312_12453.mlt34_004`,
  `Papers.arxiv_2312_12453.mlt34EquivFin15`, `Papers.arxiv_2312_12453.card_mlt34`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_4_400`..`004`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_4_apply`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_urn111_4_310_neg`,
  `Papers.arxiv_2312_12453.erratum_urn111_typo_ne`.

## Source correspondence

From `act_main.tex` (`arXiv:2312.12453`):
* Section 8 (`\label{DaggerSec}`, display at L2037–2047):
  `omegaExample3`, `dualMultinomialDst_omegaExample3_{00,01,11,02,12,22}`,
  `dualMultinomialDst_omegaExample3_apply`, `dualMultinomialDst_omegaExample3_00_neg`.
* Appendix A, Example (`\label{SgnHypergeomEx}`, L2293–2379):
  `K = 2` (`signedHypergeometricDst_urn111_2_*`), `K = 3` (`signedHypergeometricDst_urn111_3_*`),
  and `K = 4` (`mlt34_*`, `mlt34EquivFin15`, `signedHypergeometricDst_urn111_4_*`,
  `signedHypergeometricDst_urn111_4_310_neg`).

## Formalization Notes

* In `act_main.tex` at L2315 (`Example \ref{SgnHypergeomEx}`), the
  paper prints `1\bigket{1\ket{0} + 1\ket{1} + 2\ket{1}} = 1\bigket{\upsilon}` for
  `\upsilon = 1\ket{0} + 1\ket{1} + 1\ket{2}`. The term `2\ket{1}` is a typographical print error
  for `1\ket{2}` (total multiset size `4 ≠ 3`, disproved in `erratum_urn111_typo_ne`). Formalized
  as `SignedDist.single urn111` (`urn111 = 1|0⟩ + 1|1⟩ + 1|2⟩`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_12453

open Convexity Finset MeasureTheory MvPolynomial ProbabilityTheory
open Convexity.StdSimplex
  (toSignedDist_apply toSignedDist_injective toSignedDist_join
    toSignedDist_map toSignedDist_single)
open scoped BigOperators Nat

/-! ### Private `Fin 3` multiset and simplex-integration helpers -/

private def vec3 (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

private def mkMlt3 {K : ℕ} (a b c : ℕ) (h : a + b + c = K) : MltK (Fin 3) K :=
  ⟨Finsupp.equivFunOnFinite.symm (vec3 a b c), by
    rw [mltSize_eq_sum_fintype, Fin.sum_univ_three]
    simpa [vec3] using h⟩

private lemma mkMlt3_apply {K : ℕ} (a b c : ℕ) (h : a + b + c = K) (x : Fin 3) :
    (mkMlt3 a b c h).1 x = vec3 a b c x := by
  simp [mkMlt3]

private lemma mlt3_eq_iff {K : ℕ} (u v : MltK (Fin 3) K) :
    u = v ↔ u.1 0 = v.1 0 ∧ u.1 1 = v.1 1 ∧ u.1 2 = v.1 2 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1, h2⟩ ↦ Subtype.ext (Finsupp.ext fun x ↦ ?_)⟩
  fin_cases x <;> assumption

private lemma mltFact_fin3 (m : Fin 3 →₀ ℕ) :
    mltFact m = (m 0)! * (m 1)! * (m 2)! := by
  rw [mltFact_eq_prod_fintype, Fin.prod_univ_three]

private lemma mltCoeff_fin3 {K : ℕ} (m : MltK (Fin 3) K) :
    mltCoeff m.1 = K ! / ((m.1 0)! * (m.1 1)! * (m.1 2)!) := by
  rw [mltCoeff_def, m.2, mltFact_fin3]

/-! ### Section 8 `dmn[2]` concrete example (`act_main.tex:2037–2047`) -/

section DualMultinomialExample

/-- The discrete distribution `1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩ ∈ D(Fin 3)` from Section 8
(`DaggerSec`, `act_main.tex:2039`). -/
def omegaExample3 : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 6, 1 / 3]
  nonneg := fun i ↦ by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- Explicit weight vector of `omegaExample3`. -/
theorem omegaExample3_weights_eq :
    omegaExample3.weights = Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 6, 1 / 3] := by
  rfl

@[simp]
theorem omegaExample3_weights_zero : omegaExample3.weights 0 = 1 / 2 := by
  rw [omegaExample3_weights_eq]; simp

@[simp]
theorem omegaExample3_weights_one : omegaExample3.weights 1 = 1 / 6 := by
  rw [omegaExample3_weights_eq]; simp

@[simp]
theorem omegaExample3_weights_two : omegaExample3.weights 2 = 1 / 3 := by
  rw [omegaExample3_weights_eq]; simp

private lemma dualMultinomialDst_3_2_coeff :
    ((2 ! : ℝ) / ((2 + 3 - 1)! : ℝ)) = 1 / 12 := by
  norm_num

/-- Exact weight of `dmn[2](1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩)` on `2|0⟩`: `-1/4`. -/
theorem dualMultinomialDst_omegaExample3_00 :
    dualMultinomialDst 3 2 omegaExample3 mlt32_00 = -1 / 4 := by
  rw [dualMultinomialDst_apply, dualMultinomialDst_3_2_coeff, eval_dualMultinomialPoly_mlt32_00]
  simp only [omegaExample3_weights_zero, omegaExample3_weights_one, omegaExample3_weights_two]
  norm_num

/-- Exact weight of `dmn[2](1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩)` on `1|0⟩ + 1|1⟩`: `1/6`. -/
theorem dualMultinomialDst_omegaExample3_01 :
    dualMultinomialDst 3 2 omegaExample3 mlt32_01 = 1 / 6 := by
  rw [dualMultinomialDst_apply, dualMultinomialDst_3_2_coeff, eval_dualMultinomialPoly_mlt32_01]
  simp only [omegaExample3_weights_zero, omegaExample3_weights_one, omegaExample3_weights_two]
  norm_num

/-- Exact weight of `dmn[2](1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩)` on `2|1⟩`: `-1/4`. -/
theorem dualMultinomialDst_omegaExample3_11 :
    dualMultinomialDst 3 2 omegaExample3 mlt32_11 = -1 / 4 := by
  rw [dualMultinomialDst_apply, dualMultinomialDst_3_2_coeff, eval_dualMultinomialPoly_mlt32_11]
  simp only [omegaExample3_weights_zero, omegaExample3_weights_one, omegaExample3_weights_two]
  norm_num

/-- Exact weight of `dmn[2](1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩)` on `1|0⟩ + 1|2⟩`: `11/6`. -/
theorem dualMultinomialDst_omegaExample3_02 :
    dualMultinomialDst 3 2 omegaExample3 mlt32_02 = 11 / 6 := by
  rw [dualMultinomialDst_apply, dualMultinomialDst_3_2_coeff, eval_dualMultinomialPoly_mlt32_02]
  simp only [omegaExample3_weights_zero, omegaExample3_weights_one, omegaExample3_weights_two]
  norm_num

/-- Exact weight of `dmn[2](1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩)` on `1|1⟩ + 1|2⟩`: `1/6`. -/
theorem dualMultinomialDst_omegaExample3_12 :
    dualMultinomialDst 3 2 omegaExample3 mlt32_12 = 1 / 6 := by
  rw [dualMultinomialDst_apply, dualMultinomialDst_3_2_coeff, eval_dualMultinomialPoly_mlt32_12]
  simp only [omegaExample3_weights_zero, omegaExample3_weights_one, omegaExample3_weights_two]
  norm_num

/-- Exact weight of `dmn[2](1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩)` on `2|2⟩`: `-2/3`. -/
theorem dualMultinomialDst_omegaExample3_22 :
    dualMultinomialDst 3 2 omegaExample3 mlt32_22 = -2 / 3 := by
  rw [dualMultinomialDst_apply, dualMultinomialDst_3_2_coeff, eval_dualMultinomialPoly_mlt32_22]
  simp only [omegaExample3_weights_zero, omegaExample3_weights_one, omegaExample3_weights_two]
  norm_num

private lemma fin6_forall (P : Fin 6 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i, P i := fun i ↦ by
  fin_cases i <;> assumption

/-- Complete weight characterization of `dmn[2](1/2 |0⟩ + 1/6 |1⟩ + 1/3 |2⟩)` across all six
multisets in `M[2](Fin 3)` (`act_main.tex:2038–2047`). -/
theorem dualMultinomialDst_omegaExample3_apply (m : MltK (Fin 3) 2) :
    dualMultinomialDst 3 2 omegaExample3 m =
      if m = mlt32_00 then -1 / 4
      else if m = mlt32_01 then 1 / 6
      else if m = mlt32_11 then -1 / 4
      else if m = mlt32_02 then 11 / 6
      else if m = mlt32_12 then 1 / 6
      else -2 / 3 := by
  obtain ⟨i, rfl⟩ := mlt32EquivFin6.surjective m
  simp only [mlt3_eq_iff]
  revert i
  apply fin6_forall
  · rw [mlt32EquivFin6_zero, dualMultinomialDst_omegaExample3_00]; simp
  · rw [mlt32EquivFin6_one, dualMultinomialDst_omegaExample3_01]; simp
  · rw [mlt32EquivFin6_two, dualMultinomialDst_omegaExample3_11]; simp
  · rw [mlt32EquivFin6_three, dualMultinomialDst_omegaExample3_02]; simp
  · rw [mlt32EquivFin6_four, dualMultinomialDst_omegaExample3_12]; simp
  · rw [mlt32EquivFin6_five, dualMultinomialDst_omegaExample3_22]; simp

/-- Negative-probability witness for `dmn[2](omegaExample3)` on `2|0⟩`. -/
theorem dualMultinomialDst_omegaExample3_00_neg :
    dualMultinomialDst 3 2 omegaExample3 mlt32_00 < 0 := by
  rw [dualMultinomialDst_omegaExample3_00]; norm_num

/-- Negative-probability witness for `dmn[2](omegaExample3)` on `2|1⟩`. -/
theorem dualMultinomialDst_omegaExample3_11_neg :
    dualMultinomialDst 3 2 omegaExample3 mlt32_11 < 0 := by
  rw [dualMultinomialDst_omegaExample3_11]; norm_num

/-- Negative-probability witness for `dmn[2](omegaExample3)` on `2|2⟩`. -/
theorem dualMultinomialDst_omegaExample3_22_neg :
    dualMultinomialDst 3 2 omegaExample3 mlt32_22 < 0 := by
  rw [dualMultinomialDst_omegaExample3_22]; norm_num

/-- Existential negative-probability witness for `dmn[2](omegaExample3)`. -/
theorem exists_neg_dualMultinomialDst_omegaExample3 :
    ∃ m : MltK (Fin 3) 2, dualMultinomialDst 3 2 omegaExample3 m < 0 :=
  ⟨mlt32_00, dualMultinomialDst_omegaExample3_00_neg⟩

end DualMultinomialExample

/-! ### Appendix A `SgnHypergeomEx`: `K = 2` and `K = 3` (`act_main.tex:2293–2318`) -/

section SgnHypergeomExSmallK

/-- Drawing two balls from `urn111` stays within the ordinary hypergeometric distribution
(`SgnHypergeomEx`, `act_main.tex:2296–2307`). -/
theorem signedHypergeometricDst_urn111_2_eq_hypergeometric :
    signedHypergeometricDst 3 2 urn111 = (hypergeometricDstK 2 (by decide) urn111).toSignedDist :=
  signedHypergeometricDst_eq_hypergeometricDstK 3 2 (by decide) urn111

private lemma mlt32_le_urn111_iff (m : MltK (Fin 3) 2) :
    m.1 ≤ urn111.1 ↔ m = mlt32_01 ∨ m = mlt32_02 ∨ m = mlt32_12 := by
  obtain ⟨i, rfl⟩ := mlt32EquivFin6.surjective m
  rw [Finsupp.le_def]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
    urn111_apply, mlt3_eq_iff]
  fin_cases i <;> simp

private lemma mltChoose_urn111_mlt32 {m : MltK (Fin 3) 2} (hm : m.1 ≤ urn111.1) :
    mltChoose urn111.1 m.1 = 1 := by
  rw [mltChoose_eq_prod_fintype hm, Fin.prod_univ_three]
  have h0 : m.1 0 ≤ 1 := by simpa using hm 0
  have h1 : m.1 1 ≤ 1 := by simpa using hm 1
  have h2 : m.1 2 ≤ 1 := by simpa using hm 2
  interval_cases h0v : m.1 0 <;> interval_cases h1v : m.1 1 <;>
    interval_cases h2v : m.1 2 <;> simp

/-- Complete weight formula for `shg[2](1|0⟩ + 1|1⟩ + 1|2⟩) = hg[2](1|0⟩ + 1|1⟩ + 1|2⟩)`
(`SgnHypergeomEx`, `act_main.tex:2301–2307`). -/
theorem signedHypergeometricDst_urn111_2_apply (m : MltK (Fin 3) 2) :
    signedHypergeometricDst 3 2 urn111 m =
      if m = mlt32_01 ∨ m = mlt32_02 ∨ m = mlt32_12 then 1 / 3 else 0 := by
  classical
  rw [signedHypergeometricDst_urn111_2_eq_hypergeometric, toSignedDist_apply,
    hypergeometricDstK_weights_apply]
  by_cases hm : m.1 ≤ urn111.1
  · have hiff := (mlt32_le_urn111_iff m).mp hm
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hm hnot),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hiff hnot),
      mltChoose_urn111_mlt32 hm]
    norm_num
  · have hnot : ¬ (m = mlt32_01 ∨ m = mlt32_02 ∨ m = mlt32_12) := by
      rwa [← mlt32_le_urn111_iff]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- Weight of `shg[2](urn111)` on `2|0⟩`: `0`. -/
theorem signedHypergeometricDst_urn111_2_00 :
    signedHypergeometricDst 3 2 urn111 mlt32_00 = 0 := by
  rw [signedHypergeometricDst_urn111_2_apply]; simp [mlt3_eq_iff]

/-- Weight of `shg[2](urn111)` on `1|0⟩ + 1|1⟩`: `1/3`. -/
theorem signedHypergeometricDst_urn111_2_01 :
    signedHypergeometricDst 3 2 urn111 mlt32_01 = 1 / 3 := by
  rw [signedHypergeometricDst_urn111_2_apply]; simp

/-- Weight of `shg[2](urn111)` on `2|1⟩`: `0`. -/
theorem signedHypergeometricDst_urn111_2_11 :
    signedHypergeometricDst 3 2 urn111 mlt32_11 = 0 := by
  rw [signedHypergeometricDst_urn111_2_apply]; simp [mlt3_eq_iff]

/-- Weight of `shg[2](urn111)` on `1|0⟩ + 1|2⟩`: `1/3`. -/
theorem signedHypergeometricDst_urn111_2_02 :
    signedHypergeometricDst 3 2 urn111 mlt32_02 = 1 / 3 := by
  rw [signedHypergeometricDst_urn111_2_apply]; simp

/-- Weight of `shg[2](urn111)` on `1|1⟩ + 1|2⟩`: `1/3`. -/
theorem signedHypergeometricDst_urn111_2_12 :
    signedHypergeometricDst 3 2 urn111 mlt32_12 = 1 / 3 := by
  rw [signedHypergeometricDst_urn111_2_apply]; simp

/-- Weight of `shg[2](urn111)` on `2|2⟩`: `0`. -/
theorem signedHypergeometricDst_urn111_2_22 :
    signedHypergeometricDst 3 2 urn111 mlt32_22 = 0 := by
  rw [signedHypergeometricDst_urn111_2_apply]; simp [mlt3_eq_iff]

/-- Drawing three balls from `urn111` equals the ordinary hypergeometric distribution
`hg[3](urn111)` (`SgnHypergeomEx`, `act_main.tex:2310–2318`; source print typo `2|1⟩` at L2315
for `1|2⟩` in `urn111 = 1|0⟩ + 1|1⟩ + 1|2⟩`). -/
theorem signedHypergeometricDst_urn111_3_eq_hypergeometric :
    signedHypergeometricDst 3 3 urn111 = (hypergeometricDstK 3 le_rfl urn111).toSignedDist :=
  signedHypergeometricDst_eq_hypergeometricDstK 3 3 le_rfl urn111

/-- Drawing three balls from `urn111` yields the Dirac point mass `1|urn111⟩`
(`SgnHypergeomEx`, `act_main.tex:2310–2318`; noting the L2315 print typo `2|1⟩` for `1|2⟩`). -/
theorem signedHypergeometricDst_urn111_3_eq_single :
    signedHypergeometricDst 3 3 urn111 = SignedDist.single urn111 :=
  signedHypergeometricDst_self 3 urn111

/-- Ordinary hypergeometric distribution `hg[3](urn111)` equals `1|urn111⟩`
(`SgnHypergeomEx`, `act_main.tex:2313–2318`). -/
theorem hypergeometricDstK_urn111_3_eq_single :
    (hypergeometricDstK 3 le_rfl urn111).toSignedDist = SignedDist.single urn111 :=
  signedHypergeometricDst_urn111_3_eq_hypergeometric.symm.trans
    signedHypergeometricDst_urn111_3_eq_single

/-- Ordinary hypergeometric distribution `hg[3](urn111)` on `StdSimplex` equals
`StdSimplex.single urn111`. -/
theorem hypergeometricDstK_urn111_3_eq_stdSimplex_single :
    hypergeometricDstK 3 le_rfl urn111 = StdSimplex.single urn111 :=
  toSignedDist_injective
    (hypergeometricDstK_urn111_3_eq_single.trans (toSignedDist_single _).symm)

/-- Weight characterization for `shg[3](urn111)` on every `m : MltK (Fin 3) 3`. -/
theorem signedHypergeometricDst_urn111_3_apply (m : MltK (Fin 3) 3) :
    signedHypergeometricDst 3 3 urn111 m = if m = urn111 then 1 else 0 := by
  classical
  rw [signedHypergeometricDst_urn111_3_eq_single, SignedDist.single_apply]
  simp only [eq_comm]

/-- Weight of `shg[3](urn111)` on `urn111`: `1`. -/
theorem signedHypergeometricDst_urn111_3_self :
    signedHypergeometricDst 3 3 urn111 urn111 = 1 := by
  rw [signedHypergeometricDst_urn111_3_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Weight of `shg[3](urn111)` on any `m ≠ urn111`: `0`. -/
theorem signedHypergeometricDst_urn111_3_of_ne {m : MltK (Fin 3) 3} (hm : m ≠ urn111) :
    signedHypergeometricDst 3 3 urn111 m = 0 := by
  rw [signedHypergeometricDst_urn111_3_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hm

end SgnHypergeomExSmallK

/-! ### Appendix A `SgnHypergeomEx`: overdrawing `K = 4` balls (`act_main.tex:2320–2379`) -/

section SgnHypergeomExFour

/-- The multiset `4|0⟩ ∈ M[4](Fin 3)`. -/
def mlt34_400 : MltK (Fin 3) 4 := mkMlt3 4 0 0 rfl
/-- The multiset `3|0⟩ + 1|1⟩ ∈ M[4](Fin 3)`. -/
def mlt34_310 : MltK (Fin 3) 4 := mkMlt3 3 1 0 rfl
/-- The multiset `2|0⟩ + 2|1⟩ ∈ M[4](Fin 3)`. -/
def mlt34_220 : MltK (Fin 3) 4 := mkMlt3 2 2 0 rfl
/-- The multiset `1|0⟩ + 3|1⟩ ∈ M[4](Fin 3)`. -/
def mlt34_130 : MltK (Fin 3) 4 := mkMlt3 1 3 0 rfl
/-- The multiset `4|1⟩ ∈ M[4](Fin 3)`. -/
def mlt34_040 : MltK (Fin 3) 4 := mkMlt3 0 4 0 rfl
/-- The multiset `3|0⟩ + 1|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_301 : MltK (Fin 3) 4 := mkMlt3 3 0 1 rfl
/-- The multiset `2|0⟩ + 1|1⟩ + 1|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_211 : MltK (Fin 3) 4 := mkMlt3 2 1 1 rfl
/-- The multiset `1|0⟩ + 2|1⟩ + 1|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_121 : MltK (Fin 3) 4 := mkMlt3 1 2 1 rfl
/-- The multiset `3|1⟩ + 1|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_031 : MltK (Fin 3) 4 := mkMlt3 0 3 1 rfl
/-- The multiset `2|0⟩ + 2|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_202 : MltK (Fin 3) 4 := mkMlt3 2 0 2 rfl
/-- The multiset `1|0⟩ + 1|1⟩ + 2|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_112 : MltK (Fin 3) 4 := mkMlt3 1 1 2 rfl
/-- The multiset `2|1⟩ + 2|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_022 : MltK (Fin 3) 4 := mkMlt3 0 2 2 rfl
/-- The multiset `1|0⟩ + 3|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_103 : MltK (Fin 3) 4 := mkMlt3 1 0 3 rfl
/-- The multiset `1|1⟩ + 3|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_013 : MltK (Fin 3) 4 := mkMlt3 0 1 3 rfl
/-- The multiset `4|2⟩ ∈ M[4](Fin 3)`. -/
def mlt34_004 : MltK (Fin 3) 4 := mkMlt3 0 0 4 rfl

@[simp] theorem mlt34_400_apply_zero : mlt34_400.1 0 = 4 := mkMlt3_apply 4 0 0 rfl 0
@[simp] theorem mlt34_400_apply_one : mlt34_400.1 1 = 0 := mkMlt3_apply 4 0 0 rfl 1
@[simp] theorem mlt34_400_apply_two : mlt34_400.1 2 = 0 := mkMlt3_apply 4 0 0 rfl 2
@[simp] theorem mlt34_310_apply_zero : mlt34_310.1 0 = 3 := mkMlt3_apply 3 1 0 rfl 0
@[simp] theorem mlt34_310_apply_one : mlt34_310.1 1 = 1 := mkMlt3_apply 3 1 0 rfl 1
@[simp] theorem mlt34_310_apply_two : mlt34_310.1 2 = 0 := mkMlt3_apply 3 1 0 rfl 2
@[simp] theorem mlt34_220_apply_zero : mlt34_220.1 0 = 2 := mkMlt3_apply 2 2 0 rfl 0
@[simp] theorem mlt34_220_apply_one : mlt34_220.1 1 = 2 := mkMlt3_apply 2 2 0 rfl 1
@[simp] theorem mlt34_220_apply_two : mlt34_220.1 2 = 0 := mkMlt3_apply 2 2 0 rfl 2
@[simp] theorem mlt34_130_apply_zero : mlt34_130.1 0 = 1 := mkMlt3_apply 1 3 0 rfl 0
@[simp] theorem mlt34_130_apply_one : mlt34_130.1 1 = 3 := mkMlt3_apply 1 3 0 rfl 1
@[simp] theorem mlt34_130_apply_two : mlt34_130.1 2 = 0 := mkMlt3_apply 1 3 0 rfl 2
@[simp] theorem mlt34_040_apply_zero : mlt34_040.1 0 = 0 := mkMlt3_apply 0 4 0 rfl 0
@[simp] theorem mlt34_040_apply_one : mlt34_040.1 1 = 4 := mkMlt3_apply 0 4 0 rfl 1
@[simp] theorem mlt34_040_apply_two : mlt34_040.1 2 = 0 := mkMlt3_apply 0 4 0 rfl 2
@[simp] theorem mlt34_301_apply_zero : mlt34_301.1 0 = 3 := mkMlt3_apply 3 0 1 rfl 0
@[simp] theorem mlt34_301_apply_one : mlt34_301.1 1 = 0 := mkMlt3_apply 3 0 1 rfl 1
@[simp] theorem mlt34_301_apply_two : mlt34_301.1 2 = 1 := mkMlt3_apply 3 0 1 rfl 2
@[simp] theorem mlt34_211_apply_zero : mlt34_211.1 0 = 2 := mkMlt3_apply 2 1 1 rfl 0
@[simp] theorem mlt34_211_apply_one : mlt34_211.1 1 = 1 := mkMlt3_apply 2 1 1 rfl 1
@[simp] theorem mlt34_211_apply_two : mlt34_211.1 2 = 1 := mkMlt3_apply 2 1 1 rfl 2
@[simp] theorem mlt34_121_apply_zero : mlt34_121.1 0 = 1 := mkMlt3_apply 1 2 1 rfl 0
@[simp] theorem mlt34_121_apply_one : mlt34_121.1 1 = 2 := mkMlt3_apply 1 2 1 rfl 1
@[simp] theorem mlt34_121_apply_two : mlt34_121.1 2 = 1 := mkMlt3_apply 1 2 1 rfl 2
@[simp] theorem mlt34_031_apply_zero : mlt34_031.1 0 = 0 := mkMlt3_apply 0 3 1 rfl 0
@[simp] theorem mlt34_031_apply_one : mlt34_031.1 1 = 3 := mkMlt3_apply 0 3 1 rfl 1
@[simp] theorem mlt34_031_apply_two : mlt34_031.1 2 = 1 := mkMlt3_apply 0 3 1 rfl 2
@[simp] theorem mlt34_202_apply_zero : mlt34_202.1 0 = 2 := mkMlt3_apply 2 0 2 rfl 0
@[simp] theorem mlt34_202_apply_one : mlt34_202.1 1 = 0 := mkMlt3_apply 2 0 2 rfl 1
@[simp] theorem mlt34_202_apply_two : mlt34_202.1 2 = 2 := mkMlt3_apply 2 0 2 rfl 2
@[simp] theorem mlt34_112_apply_zero : mlt34_112.1 0 = 1 := mkMlt3_apply 1 1 2 rfl 0
@[simp] theorem mlt34_112_apply_one : mlt34_112.1 1 = 1 := mkMlt3_apply 1 1 2 rfl 1
@[simp] theorem mlt34_112_apply_two : mlt34_112.1 2 = 2 := mkMlt3_apply 1 1 2 rfl 2
@[simp] theorem mlt34_022_apply_zero : mlt34_022.1 0 = 0 := mkMlt3_apply 0 2 2 rfl 0
@[simp] theorem mlt34_022_apply_one : mlt34_022.1 1 = 2 := mkMlt3_apply 0 2 2 rfl 1
@[simp] theorem mlt34_022_apply_two : mlt34_022.1 2 = 2 := mkMlt3_apply 0 2 2 rfl 2
@[simp] theorem mlt34_103_apply_zero : mlt34_103.1 0 = 1 := mkMlt3_apply 1 0 3 rfl 0
@[simp] theorem mlt34_103_apply_one : mlt34_103.1 1 = 0 := mkMlt3_apply 1 0 3 rfl 1
@[simp] theorem mlt34_103_apply_two : mlt34_103.1 2 = 3 := mkMlt3_apply 1 0 3 rfl 2
@[simp] theorem mlt34_013_apply_zero : mlt34_013.1 0 = 0 := mkMlt3_apply 0 1 3 rfl 0
@[simp] theorem mlt34_013_apply_one : mlt34_013.1 1 = 1 := mkMlt3_apply 0 1 3 rfl 1
@[simp] theorem mlt34_013_apply_two : mlt34_013.1 2 = 3 := mkMlt3_apply 0 1 3 rfl 2
@[simp] theorem mlt34_004_apply_zero : mlt34_004.1 0 = 0 := mkMlt3_apply 0 0 4 rfl 0
@[simp] theorem mlt34_004_apply_one : mlt34_004.1 1 = 0 := mkMlt3_apply 0 0 4 rfl 1
@[simp] theorem mlt34_004_apply_two : mlt34_004.1 2 = 4 := mkMlt3_apply 0 0 4 rfl 2

private def mlt34OfFin15 : Fin 15 → MltK (Fin 3) 4
  | 0 => mlt34_400 | 1 => mlt34_310 | 2 => mlt34_220 | 3 => mlt34_130 | 4 => mlt34_040
  | 5 => mlt34_301 | 6 => mlt34_211 | 7 => mlt34_121 | 8 => mlt34_031 | 9 => mlt34_202
  | 10 => mlt34_112 | 11 => mlt34_022 | 12 => mlt34_103 | 13 => mlt34_013 | 14 => mlt34_004

private def mlt34ToFin15 (m : MltK (Fin 3) 4) : Fin 15 :=
  match m.1 0, m.1 1 with
  | 4, 0 => 0 | 3, 1 => 1 | 2, 2 => 2 | 1, 3 => 3 | 0, 4 => 4
  | 3, 0 => 5 | 2, 1 => 6 | 1, 2 => 7 | 0, 3 => 8 | 2, 0 => 9
  | 1, 1 => 10 | 0, 2 => 11 | 1, 0 => 12 | 0, 1 => 13 | _, _ => 14

private lemma mlt34_ext {m₁ m₂ : MltK (Fin 3) 4}
    (h0 : m₁.1 0 = m₂.1 0) (h1 : m₁.1 1 = m₂.1 1) : m₁ = m₂ := by
  have hm1 : m₁.1 0 + m₁.1 1 + m₁.1 2 = 4 := by
    have h := m₁.2; rw [mltSize_eq_sum_fintype, Fin.sum_univ_three] at h; exact h
  have hm2 : m₂.1 0 + m₂.1 1 + m₂.1 2 = 4 := by
    have h := m₂.2; rw [mltSize_eq_sum_fintype, Fin.sum_univ_three] at h; exact h
  apply Subtype.ext
  ext x
  fin_cases x
  · exact h0
  · exact h1
  · change m₁.1 2 = m₂.1 2; omega

/-- Explicit enumeration of the 15 multisets in `M[4](Fin 3)` in the exact display order of
`SgnHypergeomEx` (`act_main.tex:2326–2346`). -/
def mlt34EquivFin15 : Fin 15 ≃ MltK (Fin 3) 4 where
  toFun := mlt34OfFin15
  invFun := mlt34ToFin15
  left_inv i := by
    fin_cases i <;> simp [mlt34OfFin15, mlt34ToFin15]
  right_inv m := by
    have hm : m.1 0 + m.1 1 + m.1 2 = 4 := by
      have h := m.2; rw [mltSize_eq_sum_fintype, Fin.sum_univ_three] at h; exact h
    dsimp only [mlt34ToFin15]
    match h0 : m.1 0, h1 : m.1 1 with
    | 4, 0 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 3, 1 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 2, 2 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 1, 3 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 0, 4 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 3, 0 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 2, 1 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 1, 2 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 0, 3 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 2, 0 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 1, 1 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 0, 2 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 1, 0 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 0, 1 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | 0, 0 => exact mlt34_ext (by simp [mlt34OfFin15, h0]) (by simp [mlt34OfFin15, h1])
    | a + 5, _ | _, b + 5 | 4, b + 1 | 3, b + 2 | 2, b + 3 | 1, b + 4 => omega

/-- Cardinality `|M[4](Fin 3)| = 15`. -/
theorem card_mlt34 : Fintype.card (MltK (Fin 3) 4) = 15 := by
  simpa using Fintype.card_congr mlt34EquivFin15.symm

private def urn111Exp : Fin 10 → Fin 3 → ℕ
  | 0 => vec3 3 0 0 | 1 => vec3 0 3 0 | 2 => vec3 0 0 3 | 3 => vec3 2 1 0
  | 4 => vec3 1 2 0 | 5 => vec3 2 0 1 | 6 => vec3 1 0 2 | 7 => vec3 0 2 1
  | 8 => vec3 0 1 2 | 9 => vec3 1 1 1

private def urn111PolyCoeff : Fin 10 → ℤ
  | 0 | 1 | 2 => 100
  | 3 | 4 | 5 | 6 | 7 | 8 => -540
  | 9 => 4800

private lemma urn111Exp_sum (j : Fin 10) :
    urn111Exp j 0 + urn111Exp j 1 + urn111Exp j 2 = 3 := by
  fin_cases j <;> rfl

private lemma sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private lemma eval_dualMultinomialPoly_urn111_sum (r : Fin 3 → ℝ) :
    dualDirichletDensity 3 urn111 r =
      ∑ j : Fin 10,
        (urn111PolyCoeff j : ℝ) *
          (r 0 ^ urn111Exp j 0 * r 1 ^ urn111Exp j 1 * r 2 ^ urn111Exp j 2) := by
  rw [dualDirichletDensity_apply, eval_dualMultinomialPoly_urn111, sum_fin10]
  simp only [urn111PolyCoeff, urn111Exp, vec3, Int.cast_ofNat, Int.cast_neg]
  ring

private lemma simplexIntegral_monomial_fin3 (a b c : ℕ) :
    simplexIntegral (Fin 3) (fun r ↦ r 0 ^ a * r 1 ^ b * r 2 ^ c) =
      ((a ! * b ! * c ! : ℕ) : ℝ) / (((a + b + c + 2)! : ℕ) : ℝ) := by
  have hprod : (fun r : Fin 3 → ℝ ↦ r 0 ^ a * r 1 ^ b * r 2 ^ c) =
      fun r ↦ ∏ i : Fin 3, r i ^ (![a, b, c] i) := by
    ext r; rw [Fin.prod_univ_three]; simp
  have hv0 : ![a, b, c] 0 = a := rfl
  have hv1 : ![a, b, c] 1 = b := rfl
  have hv2 : ![a, b, c] 2 = c := rfl
  rw [hprod, simplexIntegral_pow, Fintype.card_fin, Fin.sum_univ_three, Fin.prod_univ_three,
    hv0, hv1, hv2]
  have hsum : a + b + c + 3 - 1 = a + b + c + 2 := by omega
  rw [hsum]; push_cast; ring

private def urn111Hyp4Num (a b c : ℕ) : ℤ :=
  ((4! / (a ! * b ! * c !) : ℕ) : ℤ) *
    ∑ j : Fin 10,
      urn111PolyCoeff j *
        (((a + urn111Exp j 0)! * (b + urn111Exp j 1)! * (c + urn111Exp j 2)! : ℕ) : ℤ)

private lemma signedHypergeometricDst_urn111_4_formula (m : MltK (Fin 3) 4) :
    signedHypergeometricDst 3 4 urn111 m =
      (urn111Hyp4Num (m.1 0) (m.1 1) (m.1 2) : ℝ) / 362880 := by
  have hm_sum : m.1 0 + m.1 1 + m.1 2 = 4 := by
    have h := m.2; rw [mltSize_eq_sum_fintype, Fin.sum_univ_three] at h; exact h
  have hexpand :
      (fun r : Fin 3 → ℝ ↦
        MvPolynomial.eval r (multinomialVec m).1.1 * dualDirichletDensity 3 urn111 r) =
      fun r ↦ (mltCoeff m.1 : ℝ) * ∑ j : Fin 10,
        (urn111PolyCoeff j : ℝ) *
          (r 0 ^ (m.1 0 + urn111Exp j 0) * r 1 ^ (m.1 1 + urn111Exp j 1) *
            r 2 ^ (m.1 2 + urn111Exp j 2)) := by
    ext r
    rw [eval_multinomialVec, Fin.prod_univ_three, eval_dualMultinomialPoly_urn111_sum,
      mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pow_add]; ring
  rw [signedHypergeometricDst_apply, hexpand, simplexIntegral_def, integral_const_mul,
    integral_finsetSum Finset.univ (f := fun j (p : EuclideanSpace ℝ (Fin 3)) ↦
      (urn111PolyCoeff j : ℝ) *
        (p 0 ^ (m.1 0 + urn111Exp j 0) * p 1 ^ (m.1 1 + urn111Exp j 1) *
          p 2 ^ (m.1 2 + urn111Exp j 2)))
      (fun j _ ↦ integrable_of_continuous_simplexRefMeasure (g := fun r : Fin 3 → ℝ ↦
        (urn111PolyCoeff j : ℝ) *
          (r 0 ^ (m.1 0 + urn111Exp j 0) * r 1 ^ (m.1 1 + urn111Exp j 1) *
            r 2 ^ (m.1 2 + urn111Exp j 2))) (by fun_prop))]
  have hterm : ∀ j : Fin 10,
      (∫ p : EuclideanSpace ℝ (Fin 3),
        (urn111PolyCoeff j : ℝ) *
          (p 0 ^ (m.1 0 + urn111Exp j 0) * p 1 ^ (m.1 1 + urn111Exp j 1) *
            p 2 ^ (m.1 2 + urn111Exp j 2)) ∂simplexRefMeasure (Fin 3)) =
        (urn111PolyCoeff j : ℝ) *
          (((m.1 0 + urn111Exp j 0)! * (m.1 1 + urn111Exp j 1)! *
            (m.1 2 + urn111Exp j 2)! : ℕ) : ℝ) / 362880 := fun j ↦ by
    rw [integral_const_mul,
      ← simplexIntegral_def (f := fun r : Fin 3 → ℝ ↦
        r 0 ^ (m.1 0 + urn111Exp j 0) * r 1 ^ (m.1 1 + urn111Exp j 1) *
          r 2 ^ (m.1 2 + urn111Exp j 2)),
      simplexIntegral_monomial_fin3]
    have hdeg : (m.1 0 + urn111Exp j 0) + (m.1 1 + urn111Exp j 1) +
        (m.1 2 + urn111Exp j 2) + 2 = 9 := by
      have hj := urn111Exp_sum j; omega
    have h9 : ((9! : ℕ) : ℝ) = 362880 := by norm_num
    rw [hdeg, h9]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, mltCoeff_fin3]
  simp only [urn111Hyp4Num, Nat.cast_mul, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Weight of `shg[4](urn111)` on `4|0⟩`: `7/126` (`1/18`). -/
theorem signedHypergeometricDst_urn111_4_400 :
    signedHypergeometricDst 3 4 urn111 mlt34_400 = 7 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 4 0 0 = 20160 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `3|0⟩ + 1|1⟩`: `-14/126` (`-1/9`). -/
theorem signedHypergeometricDst_urn111_4_310 :
    signedHypergeometricDst 3 4 urn111 mlt34_310 = -14 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 3 1 0 = -40320 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `2|0⟩ + 2|1⟩`: `-21/126` (`-1/6`). -/
theorem signedHypergeometricDst_urn111_4_220 :
    signedHypergeometricDst 3 4 urn111 mlt34_220 = -21 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 2 2 0 = -60480 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `1|0⟩ + 3|1⟩`: `-14/126` (`-1/9`). -/
theorem signedHypergeometricDst_urn111_4_130 :
    signedHypergeometricDst 3 4 urn111 mlt34_130 = -14 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 1 3 0 = -40320 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `4|1⟩`: `7/126` (`1/18`). -/
theorem signedHypergeometricDst_urn111_4_040 :
    signedHypergeometricDst 3 4 urn111 mlt34_040 = 7 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 0 4 0 = 20160 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `3|0⟩ + 1|2⟩`: `-14/126` (`-1/9`). -/
theorem signedHypergeometricDst_urn111_4_301 :
    signedHypergeometricDst 3 4 urn111 mlt34_301 = -14 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 3 0 1 = -40320 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `2|0⟩ + 1|1⟩ + 1|2⟩`: `84/126` (`2/3`). -/
theorem signedHypergeometricDst_urn111_4_211 :
    signedHypergeometricDst 3 4 urn111 mlt34_211 = 84 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 2 1 1 = 241920 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `1|0⟩ + 2|1⟩ + 1|2⟩`: `84/126` (`2/3`). -/
theorem signedHypergeometricDst_urn111_4_121 :
    signedHypergeometricDst 3 4 urn111 mlt34_121 = 84 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 1 2 1 = 241920 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `3|1⟩ + 1|2⟩`: `-14/126` (`-1/9`). -/
theorem signedHypergeometricDst_urn111_4_031 :
    signedHypergeometricDst 3 4 urn111 mlt34_031 = -14 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 0 3 1 = -40320 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `2|0⟩ + 2|2⟩`: `-21/126` (`-1/6`). -/
theorem signedHypergeometricDst_urn111_4_202 :
    signedHypergeometricDst 3 4 urn111 mlt34_202 = -21 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 2 0 2 = -60480 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `1|0⟩ + 1|1⟩ + 2|2⟩`: `84/126` (`2/3`). -/
theorem signedHypergeometricDst_urn111_4_112 :
    signedHypergeometricDst 3 4 urn111 mlt34_112 = 84 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 1 1 2 = 241920 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `2|1⟩ + 2|2⟩`: `-21/126` (`-1/6`). -/
theorem signedHypergeometricDst_urn111_4_022 :
    signedHypergeometricDst 3 4 urn111 mlt34_022 = -21 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 0 2 2 = -60480 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `1|0⟩ + 3|2⟩`: `-14/126` (`-1/9`). -/
theorem signedHypergeometricDst_urn111_4_103 :
    signedHypergeometricDst 3 4 urn111 mlt34_103 = -14 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 1 0 3 = -40320 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `1|1⟩ + 3|2⟩`: `-14/126` (`-1/9`). -/
theorem signedHypergeometricDst_urn111_4_013 :
    signedHypergeometricDst 3 4 urn111 mlt34_013 = -14 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 0 1 3 = -40320 := by decide
  simp [h]; norm_num

/-- Weight of `shg[4](urn111)` on `4|2⟩`: `7/126` (`1/18`). -/
theorem signedHypergeometricDst_urn111_4_004 :
    signedHypergeometricDst 3 4 urn111 mlt34_004 = 7 / 126 := by
  rw [signedHypergeometricDst_urn111_4_formula]
  have h : urn111Hyp4Num 0 0 4 = 20160 := by decide
  simp [h]; norm_num

/-- Complete weight characterization of `shg[4](1|0⟩ + 1|1⟩ + 1|2⟩)` across all 15 multisets
in `M[4](Fin 3)` (`SgnHypergeomEx`, `act_main.tex:2322–2347`). -/
theorem signedHypergeometricDst_urn111_4_apply (m : MltK (Fin 3) 4) :
    signedHypergeometricDst 3 4 urn111 m =
      if m = mlt34_400 ∨ m = mlt34_040 ∨ m = mlt34_004 then 7 / 126
      else if m = mlt34_220 ∨ m = mlt34_202 ∨ m = mlt34_022 then -21 / 126
      else if m = mlt34_211 ∨ m = mlt34_121 ∨ m = mlt34_112 then 84 / 126
      else -14 / 126 := by
  obtain ⟨i, rfl⟩ := mlt34EquivFin15.surjective m
  simp only [mlt3_eq_iff]
  fin_cases i <;>
    simp [mlt34EquivFin15, mlt34OfFin15,
      signedHypergeometricDst_urn111_4_400, signedHypergeometricDst_urn111_4_310,
      signedHypergeometricDst_urn111_4_220, signedHypergeometricDst_urn111_4_130,
      signedHypergeometricDst_urn111_4_040, signedHypergeometricDst_urn111_4_301,
      signedHypergeometricDst_urn111_4_211, signedHypergeometricDst_urn111_4_121,
      signedHypergeometricDst_urn111_4_031, signedHypergeometricDst_urn111_4_202,
      signedHypergeometricDst_urn111_4_112, signedHypergeometricDst_urn111_4_022,
      signedHypergeometricDst_urn111_4_103, signedHypergeometricDst_urn111_4_013,
      signedHypergeometricDst_urn111_4_004]

/-- Negative-probability witness for `shg[4](urn111)` on `3|0⟩ + 1|1⟩` (`-14/126 < 0`). -/
theorem signedHypergeometricDst_urn111_4_310_neg :
    signedHypergeometricDst 3 4 urn111 mlt34_310 < 0 := by
  rw [signedHypergeometricDst_urn111_4_310]; norm_num

/-- Negative-probability witness for `shg[4](urn111)` on `2|0⟩ + 2|1⟩` (`-21/126 < 0`). -/
theorem signedHypergeometricDst_urn111_4_220_neg :
    signedHypergeometricDst 3 4 urn111 mlt34_220 < 0 := by
  rw [signedHypergeometricDst_urn111_4_220]; norm_num

/-- Existential negative-probability witness for `shg[4](urn111)` (`SgnHypergeomEx`). -/
theorem exists_neg_signedHypergeometricDst_urn111_4 :
    ∃ m : MltK (Fin 3) 4, signedHypergeometricDst 3 4 urn111 m < 0 :=
  ⟨mlt34_310, signedHypergeometricDst_urn111_4_310_neg⟩

/-- **Erratum check (`act_main.tex:2315`)**: `Example \ref{SgnHypergeomEx}` prints the middle term
`1|1|0⟩ + 1|1⟩ + 2|1⟩⟩ = 1|υ⟩` for `υ = 1|0⟩ + 1|1⟩ + 1|2⟩`. Literally, `1|0⟩ + 1|1⟩ + 2|1⟩`
equals `1|0⟩ + 3|1⟩`, has size `4 ≠ 3`, and differs from `urn111` (and `SignedDist.single`). -/
theorem erratum_urn111_typo_ne :
    let printedUrn : Fin 3 →₀ ℕ :=
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 2
    printedUrn ≠ urn111.1 ∧
      mltSize printedUrn = 4 ∧
      (SignedDist.single printedUrn : Sgn (Fin 3 →₀ ℕ)) ≠ SignedDist.single urn111.1 := by
  intro printedUrn
  have hne : printedUrn ≠ urn111.1 := by
    intro h
    have hc := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) h
    simp [printedUrn, urn111_apply] at hc
  refine ⟨hne, by simp [printedUrn, mltSize_add], fun h ↦ ?_⟩
  classical
  have hval := congrArg (fun σ : Sgn (Fin 3 →₀ ℕ) ↦ σ urn111.1) h
  simp only [SignedDist.single_apply] at hval
  exact hne (by simpa using hval)

end SgnHypergeomExFour

end Papers.arxiv_2312_12453
