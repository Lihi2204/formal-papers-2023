module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Shan, Dancheng Lu, "Regularity of
   powers of path ideals of line graphs", arXiv:2305.00670, https://arxiv.org/abs/2305.00670,
   DOI: https://doi.org/10.1080/00927872.2024.2367170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_00670.Defs
public import Papers.arxiv_2305_00670.LinePathIdeal
public import Papers.arxiv_2305_00670.GammaAndSplitting
public import Papers.arxiv_2305_00670.BaseCaseAndPowerColon
public import Papers.arxiv_2305_00670.LinearQuotientsAndResolution
public import Papers.arxiv_2305_00670.LinearRegimeBettiAndPd

/-!
# Joint Intended-Domain Witnesses over `ℚ`

Constructs concrete joint intended-domain non-vacuity witnesses over `ℚ` for powers of path
ideals of line graphs in both parameter regimes of Jiawen Shan and Dancheng Lu, *Regularity of
powers of path ideals of line graphs* (`arXiv:2305.00670v1`,
`main.tex`; published version DOI `10.1080/00927872.2024.2367170`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `witness_pathGraph_five_three_pow_two_rat`: `((SimpleGraph.pathGraph 5).pathIdeal ℚ 3) ^ 2`
  (`n = 5, t = 3, s = 2`, in the linear-resolution regime `2 ≤ t ≤ n ≤ 2 * t`).
* `witness_pathGraph_seven_two_pow_three_rat`: `((SimpleGraph.pathGraph 7).pathIdeal ℚ 2) ^ 3`
  (`n = 7, t = 2, s = 3`, in the non-linear-quotients regime `2 * t + 1 ≤ n`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

section IntendedDomainWitnesses

/-- Joint intended-domain witness over `ℚ` in the linear-resolution regime `2 ≤ t ≤ n ≤ 2 * t`
(`n = 5, t = 3, s = 2`, `I = ((SimpleGraph.pathGraph 5).pathIdeal ℚ 3) ^ 2` in
`MvPolynomial (Fin 5) ℚ`): `I` is a nonzero proper ideal generated in single degree `6` by
`(2 + 5 - 3).choose 2 = 6` minimal monomials, has linear quotients, a `6`-linear resolution, and
is quasi-linear, with total Betti numbers `(6, 6, 1, 0)`, quotient projective dimension
`3 = min (5 - 3 + 1) (2 + 1)`, and quotient regularity
`5 = 3 * 2 - 1 = pathIdealGamma 5 3 + 3 * (2 - 1)`. -/
theorem witness_pathGraph_five_three_pow_two_rat :
    let I : Ideal (MvPolynomial (Fin 5) ℚ) := ((SimpleGraph.pathGraph 5).pathIdeal ℚ 3) ^ 2
    let hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 5) ℚ) :=
      (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 5) 3).pow 2
    I ≠ ⊥ ∧ I ≠ ⊤ ∧
      MvPolynomial.IsGeneratedInSingleDegree I 6 ∧
      (MvPolynomial.minimalMonomialFinset I).card = 6 ∧
      MvPolynomial.HasLinearQuotients I ∧
      TauCeti.IsLinearResolution (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 6 ∧
      MvPolynomial.IsQuasiLinear I ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 0 = 6 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 1 = 6 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 2 = 1 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 3 = 0 ∧
      TauCeti.polyPd (TauCeti.quotientIdealObj (Fin 5) ℚ I hI) = 3 ∧
      pathIdealGamma 5 3 = 2 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ I hI) = 5 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ I hI) =
        ((pathIdealGamma 5 3 + 3 * ((2 : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  intro I hI
  have ht1 : 1 ≤ (3 : ℕ) := by decide
  have ht : (3 : ℕ) ≤ 5 := by decide
  have hn : (5 : ℕ) ≤ 2 * 3 := by decide
  have hIbot : I ≠ ⊥ := pathIdeal_pathGraph_pow_ne_bot ℚ ht1 ht 2
  have hItop : I ≠ ⊤ := pathIdeal_pow_ne_top ℚ (SimpleGraph.pathGraph 5) 3 (by decide)
  have hgen : MvPolynomial.IsGeneratedInSingleDegree I 6 :=
    isGeneratedInSingleDegree_pathIdeal_pathGraph_pow ℚ ht1 ht 2
  have hcard : (MvPolynomial.minimalMonomialFinset I).card = 6 := by
    rw [card_minimalMonomialFinset_pathIdeal_pathGraph_pow ℚ ht1 ht 2]
    decide
  have hlq : MvPolynomial.HasLinearQuotients I :=
    hasLinearQuotients_pathIdeal_pathGraph_pow ℚ ht1 ht hn 2
  have hlin : TauCeti.IsLinearResolution (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 6 :=
    isLinearResolution_pathIdeal_pathGraph_pow ℚ ht1 ht hn 2
  have hql : MvPolynomial.IsQuasiLinear I :=
    TauCeti.isQuasiLinear_of_isLinearResolution hgen hlin
  have hb0 : TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 0 = 6 := by
    obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow ℚ ht1 ht hn 2 0
    rw [h1, h2]
    decide
  have hb1 : TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 1 = 6 := by
    obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow ℚ ht1 ht hn 2 1
    rw [h1, h2]
    decide
  have hb2 : TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 2 = 1 := by
    obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow ℚ ht1 ht hn 2 2
    rw [h1, h2]
    decide
  have hb3 : TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 5) ℚ I hI) 3 = 0 := by
    obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow ℚ ht1 ht hn 2 3
    rw [h1, h2]
    decide
  have hpd : TauCeti.polyPd (TauCeti.quotientIdealObj (Fin 5) ℚ I hI) = 3 := by
    simpa using polyPd_quotient_pathIdeal_pathGraph_pow ℚ ht1 ht hn (by decide : 1 ≤ 2)
  have hgamma : pathIdealGamma 5 3 = 2 := by decide
  have hreg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 5) ℚ I hI) = 5 := by
    simpa using
      polyReg_quotient_pathIdeal_pathGraph_pow_of_le_two_mul ℚ ht1 ht hn (by decide : 1 ≤ 2)
  refine ⟨hIbot, hItop, hgen, hcard, hlq, hlin, hql, hb0, hb1, hb2, hb3, hpd, hgamma, hreg, ?_⟩
  rw [hreg, hgamma]
  rfl

/-- Joint intended-domain witness over `ℚ` in the regime `2 * t + 1 ≤ n` (`n = 7, t = 2, s = 3`,
`I = ((SimpleGraph.pathGraph 7).pathIdeal ℚ 2) ^ 3` in `MvPolynomial (Fin 7) ℚ`): `I` is a nonzero
proper ideal generated in single degree `6` by `(3 + 7 - 2).choose 3 = 56` minimal monomials that is
neither quasi-linear, nor `6`-linearly resolved, nor an ideal with linear quotients, with base
regularity `pathIdealGamma 7 2 = 2` and power-regularity target
`pathIdealGamma 7 2 + 2 * (3 - 1) = 6`. -/
theorem witness_pathGraph_seven_two_pow_three_rat :
    let I : Ideal (MvPolynomial (Fin 7) ℚ) := ((SimpleGraph.pathGraph 7).pathIdeal ℚ 2) ^ 3
    let hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 7) ℚ) :=
      (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 7) 2).pow 3
    I ≠ ⊥ ∧ I ≠ ⊤ ∧
      MvPolynomial.IsGeneratedInSingleDegree I 6 ∧
      (MvPolynomial.minimalMonomialFinset I).card = 56 ∧
      ¬ MvPolynomial.IsQuasiLinear I ∧
      ¬ TauCeti.IsLinearResolution (TauCeti.ofIdealObj (Fin 7) ℚ I hI) 6 ∧
      ¬ MvPolynomial.HasLinearQuotients I ∧
      pathIdealGamma 7 2 = 2 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ
        ((SimpleGraph.pathGraph 7).pathIdeal ℚ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 7) 2)) = 2 ∧
      pathIdealGamma 7 2 + 2 * ((3 : ℤ) - 1) = 6 := by
  intro I hI
  have ht1 : 1 ≤ (2 : ℕ) := by decide
  have ht : (2 : ℕ) ≤ 7 := by decide
  have hIbot : I ≠ ⊥ := pathIdeal_pathGraph_pow_ne_bot ℚ ht1 ht 3
  have hItop : I ≠ ⊤ := pathIdeal_pow_ne_top ℚ (SimpleGraph.pathGraph 7) 2 (by decide)
  have hgen : MvPolynomial.IsGeneratedInSingleDegree I 6 :=
    isGeneratedInSingleDegree_pathIdeal_pathGraph_pow ℚ ht1 ht 3
  have hcard : (MvPolynomial.minimalMonomialFinset I).card = 56 := by
    rw [card_minimalMonomialFinset_pathIdeal_pathGraph_pow ℚ ht1 ht 3]
    decide
  have hnql : ¬ MvPolynomial.IsQuasiLinear I :=
    not_isQuasiLinear_pathIdeal_pathGraph_pow_of_lt ℚ
      (by decide : 2 ≤ 2) (by decide : 2 * 2 < 7) (by decide : 1 ≤ 3)
  have hnlin : ¬ TauCeti.IsLinearResolution (TauCeti.ofIdealObj (Fin 7) ℚ I hI) 6 :=
    fun hlin ↦ hnql (TauCeti.isQuasiLinear_of_isLinearResolution hgen hlin)
  have hnlq : ¬ MvPolynomial.HasLinearQuotients I :=
    fun hlq ↦ hnql (TauCeti.isQuasiLinear_of_hasLinearQuotients hgen hlq)
  have hreg_base : TauCeti.polyReg
      (TauCeti.quotientIdealObj (Fin 7) ℚ ((SimpleGraph.pathGraph 7).pathIdeal ℚ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 7) 2)) = 2 := by
    rw [polyReg_quotient_pathIdeal_pathGraph ℚ (by decide : 1 ≤ 2)]
    rfl
  exact ⟨hIbot, hItop, hgen, hcard, hnql, hnlin, hnlq, by decide, hreg_base, by decide⟩

end IntendedDomainWitnesses

end Papers.arxiv_2305_00670

end
