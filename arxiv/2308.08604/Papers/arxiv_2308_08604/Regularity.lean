module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Basic
public import Papers.arxiv_2308_08604.MPrimaryIdeals

/-!
# Castelnuovo–Mumford Regularity and the $v$-Number

Comparison between the $v$-number and the Castelnuovo–Mumford regularity of $\mathfrak{m}$-primary
monomial ideals in the standard-graded polynomial ring $R = K[x_1, \dots, x_t]$ over a field $K$,
from Section 4 (lines 1100–1117) of Biswas and Mandal (`arXiv:2308.08604v1`):

- homogeneity of monomial ideals with respect to `TauCeti.mvPolynomialIntegerGrade K t` and
  finite-dimensionality of quotients $R / I$ by $\mathfrak{m}$-primary monomial ideals;
- Theorem 4.19 (`vNumber_le_castelnuovoMumfordReg` and
  `exists_castelnuovoMumfordReg_eq_coe_of_isMPrimary`): $v(I) \le \mathrm{reg}(R / I)$ for
  every $\mathfrak{m}$-primary monomial ideal $I$;
- Proposition 4.20 (`castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one`,
  `not_exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_fin_one`,
  `not_exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq_fin_one`, `regVNumberGapIdeal`,
  `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq`,
  `exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq`, and
  `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_iff`): in $t = 1$ variable every
  $\mathfrak{m}$-primary monomial ideal satisfies $\mathrm{reg}(R / I) = v(I)$, whereas for every
  $t \ge 2$ and $n \ge 1$ there exists an $\mathfrak{m}$-primary monomial ideal $I \subset R$ such
  that $\mathrm{reg}(R / I) - v(I) = n$.

## Main declarations

- `isHomogeneous_of_isMonomialIdeal`, `IsMPrimaryMonomialIdeal.isHomogeneous`: standard
  `ℤ`-homogeneity of monomial and $\mathfrak{m}$-primary monomial ideals.
- `finite_quotient_of_isMPrimary`, `finite_quotientObj_of_isMPrimary`: finite $K$-dimension of
  `MvPolynomial (Fin t) K ⧸ I` and `Ideal.quotientObj I hI_hom` for $\mathfrak{m}$-primary
  monomial ideals `I`.
- `vNumber_le_castelnuovoMumfordReg`, `exists_castelnuovoMumfordReg_eq_coe_of_isMPrimary`:
  Theorem 4.19 (`v(I) ≤ reg(R/I)`).
- `castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_of_le_one`,
  `castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one`,
  `isMPrimaryMonomialIdeal_span_X_pow_fin_one`,
  `not_exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_fin_one`,
  `not_exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq_fin_one`: one-variable identity
  `reg(R/I) = v(I)`, non-vacuity witness, and `t = 1` disproofs for positive gaps `n > 0`.
- `regVNumberGapIdeal`, `isMPrimaryMonomialIdeal_regVNumberGapIdeal`,
  `vNumber_regVNumberGapIdeal`, `castelnuovoMumfordReg_regVNumberGapIdeal`,
  `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq`,
  `exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq`,
  `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_iff`: Proposition 4.20 realizing
  arbitrary positive integer differences `reg(R/I) - v(I) = n` iff `2 ≤ t`.

## Source correspondence

- `main.tex` Theorem 4.19 (lines 1101–1107):
  `vNumber_le_castelnuovoMumfordReg`, `exists_castelnuovoMumfordReg_eq_coe_of_isMPrimary`.
- `main.tex` Proposition 4.20 (lines 1110–1117):
  `castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one`,
  `not_exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_fin_one`,
  `not_exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq_fin_one`,
  `regVNumberGapIdeal`, `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq`,
  `exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq`,
  `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_iff`.

## Formalization Notes

- **Section 4, Proposition 4.20 (`main.tex` lines 268, 1110–1117)**: Section 1 sets
  $S = K[x_1, \dots, x_t]$ without restricting $t \ge 2$, and Proposition 4.20 states without a
  variable-count hypothesis that for every positive integer $n$ there exists an
  $\mathfrak{m}$-primary monomial ideal $I \subset S$ with $\mathrm{reg}(S / I) - v(I) = n$ (while
  the proof on line 1116 uses two distinct variables $x_1, x_2$). For $t = 1$ ($S = K[x_1]$, and
  likewise $t = 0$), every $\mathfrak{m}$-primary monomial ideal satisfies
  $\mathrm{reg}(S / I) = v(I)$ (`castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one`), so no
  such ideal exists for any $n > 0$
  (`not_exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_fin_one`); positive gaps
  $\mathrm{reg}(S / I) - v(I) = n$ are realized if and only if $t \ge 2$
  (`exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq`,
  `exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_iff`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2308_08604

universe u

attribute [local instance] TauCeti.mvPolynomialIntegerGradedAlgebra

/-! ### 1. Homogeneity and finite-dimensional quotients of $\mathfrak{m}$-primary monomial ideals -/

section HomogeneityAndFiniteQuotient

/-- Every monomial ideal in `MvPolynomial (Fin t) K` is homogeneous with respect to the standard
`ℤ`-grading `TauCeti.mvPolynomialIntegerGrade K t`. -/
theorem isHomogeneous_of_isMonomialIdeal {K : Type*} [CommRing K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t) := by
  rw [hI.eq_span_monomial]
  refine Ideal.homogeneous_span (TauCeti.mvPolynomialIntegerGrade K t) _ ?_
  rintro _ ⟨m, _, rfl⟩
  refine ⟨(expDeg m : ℤ), ?_⟩
  rw [TauCeti.mvPolynomialIntegerGrade_natCast]
  exact monomial_one_mem_homogeneousSubmodule m

/-- Every $\mathfrak{m}$-primary monomial ideal in `MvPolynomial (Fin t) K` is homogeneous with
respect to `TauCeti.mvPolynomialIntegerGrade K t`. -/
theorem IsMPrimaryMonomialIdeal.isHomogeneous {K : Type*} [CommRing K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I) :
    I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t) :=
  isHomogeneous_of_isMonomialIdeal hI.1

/-- For any $\mathfrak{m}$-primary monomial ideal `I` in `MvPolynomial (Fin t) K`, every variable
`X i` has a positive pure power `X i ^ a i ∈ I`. -/
theorem exists_purePowers_of_isMPrimary {K : Type*} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I) :
    ∃ a : Fin t → ℕ, (∀ i : Fin t, 0 < a i) ∧
      ∀ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) K) ^ a i ∈ I := by
  have hex : ∀ i : Fin t, ∃ k : ℕ, 0 < k ∧
      (MvPolynomial.X i : MvPolynomial (Fin t) K) ^ k ∈ I := by
    intro i
    have hv_rad : (MvPolynomial.X i : MvPolynomial (Fin t) K) ∈ I.radical := by
      rw [hI.2.2]
      exact Ideal.subset_span (Set.mem_range_self i)
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hv_rad
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero] at hk
      exact absurd (Ideal.eq_top_of_isUnit_mem I hk isUnit_one) hI.ne_top
    · exact ⟨k, hk_pos, hk⟩
  choose a ha_pos ha_mem using hex
  exact ⟨a, ha_pos, ha_mem⟩

/-- The quotient `MvPolynomial (Fin t) K ⧸ I` by an $\mathfrak{m}$-primary monomial ideal `I` is
finite-dimensional over `K`, spanned by the residue classes of monomials `X^α` with
`∀ i, α i < a i`. -/
theorem finite_quotient_of_isMPrimary {K : Type*} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I) :
    Module.Finite K (MvPolynomial (Fin t) K ⧸ I) := by
  classical
  obtain ⟨a, _, ha_mem⟩ := exists_purePowers_of_isMPrimary hI
  let box : Finset (Fin t →₀ ℕ) :=
    (Fintype.piFinset fun i : Fin t ↦ Finset.range (a i)).image Finsupp.equivFunOnFinite.symm
  let φ : (box →₀ K) →ₗ[K] (MvPolynomial (Fin t) K ⧸ I) :=
    Finsupp.linearCombination K fun α : box ↦
      Ideal.Quotient.mk I (MvPolynomial.monomial α.1 (1 : K))
  refine Module.Finite.of_surjective φ fun y ↦ ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective I y
  have hterm : ∀ α : Fin t →₀ ℕ,
      ∃ c : box →₀ K, φ c = f.coeff α • Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) := by
    intro α
    by_cases hlt : ∀ i : Fin t, α i < a i
    · have hmem_box : α ∈ box := by
        refine Finset.mem_image.mpr ⟨fun i : Fin t ↦ α i, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_range.mpr (hlt i)
        · ext i
          simp
      refine ⟨Finsupp.single ⟨α, hmem_box⟩ (f.coeff α), ?_⟩
      simp [φ]
    · push Not at hlt
      obtain ⟨i, hle⟩ := hlt
      have hsingle_le : Finsupp.single i (a i) ≤ α := Finsupp.single_le_iff.mpr hle
      have hpow_mem : MvPolynomial.monomial (Finsupp.single i (a i)) (1 : K) ∈ I := by
        rw [← MvPolynomial.X_pow_eq_monomial]
        exact ha_mem i
      have hα_mem : MvPolynomial.monomial α (1 : K) ∈ I :=
        MvPolynomial.monomial_one_mem_of_le hsingle_le hpow_mem
      have hzero : Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hα_mem
      refine ⟨0, ?_⟩
      simp [hzero]
  choose c hc using hterm
  refine ⟨∑ α ∈ f.support, c α, ?_⟩
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  change ∑ x ∈ f.support, φ (c x) =
    Ideal.Quotient.mk I (∑ v ∈ f.support, MvPolynomial.monomial v (f.coeff v))
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hc α]
  have hsmul : MvPolynomial.monomial α (f.coeff α) =
      f.coeff α • MvPolynomial.monomial α (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul]
  exact (map_smul (Ideal.Quotient.mkₐ K I) _ _).symm

/-- The graded quotient object `Ideal.quotientObj I hI_hom` for an $\mathfrak{m}$-primary monomial
ideal `I` is finite-dimensional over `K`. -/
theorem finite_quotientObj_of_isMPrimary {K : Type u} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)) :
    Module.Finite K (Ideal.quotientObj I hI_hom) :=
  finite_quotient_of_isMPrimary hI

end HomogeneityAndFiniteQuotient

/-! ### 2. Castelnuovo–Mumford regularity of $\mathfrak{m}$-primary monomial quotients
(Theorem 4.19) -/

section RegularityUpperAndLowerBounds

private lemma weight_one_eq_expDeg_fin {t : ℕ} (α : Fin t →₀ ℕ) :
    (Finsupp.weight 1) α = expDeg α := by
  simp [Finsupp.weight, Finsupp.linearCombination, expDeg_def, Finsupp.sum]

/-- If a monic monomial `X^α` does not belong to a homogeneous ideal `I`, then the degree-`expDeg α`
piece of `Ideal.quotientObj I hI_hom` is nonzero. -/
theorem quotientObj_piece_ne_bot_of_monomial_notMem {K : Type u} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)}
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t))
    {α : Fin t →₀ ℕ} (hα : MvPolynomial.monomial α (1 : K) ∉ I) :
    (Ideal.quotientObj I hI_hom).grading.piece (expDeg α : ℤ) ≠ ⊥ := by
  intro hbot
  have hmem_grade : MvPolynomial.monomial α (1 : K) ∈
      TauCeti.mvPolynomialIntegerGrade K t (expDeg α : ℤ) := by
    rw [TauCeti.mvPolynomialIntegerGrade_natCast]
    exact monomial_one_mem_homogeneousSubmodule α
  have hmem_piece : Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) ∈
      (Ideal.quotientObj I hI_hom).grading.piece (expDeg α : ℤ) :=
    (Ideal.mem_quotientObj_piece_iff I hI_hom).mpr ⟨_, hmem_grade, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem_piece
  exact hα (Ideal.Quotient.eq_zero_iff_mem.mp hmem_piece)

/-- If the degree-`d` piece of `Ideal.quotientObj I hI_hom` is nonzero for a monomial ideal `I`,
then `0 ≤ d` and there exists a monic monomial `X^α ∉ I` of degree `d`. -/
theorem exists_monomial_notMem_of_quotientObj_piece_ne_bot {K : Type u} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t))
    {d : ℤ} (hd : (Ideal.quotientObj I hI_hom).grading.piece d ≠ ⊥) :
    0 ≤ d ∧ ∃ α : Fin t →₀ ℕ, (expDeg α : ℤ) = d ∧ MvPolynomial.monomial α (1 : K) ∉ I := by
  have _ := hI
  have hex_y : ∃ y ∈ (Ideal.quotientObj I hI_hom).grading.piece d, y ≠ 0 := by
    by_contra! hall
    exact hd ((Submodule.eq_bot_iff _).mpr fun y hy ↦ (Submodule.mem_bot K).mpr (hall y hy))
  obtain ⟨y, hy_piece, hy_ne⟩ := hex_y
  obtain ⟨f, hf_grade, rfl⟩ := (Ideal.mem_quotientObj_piece_iff I hI_hom).mp hy_piece
  have hf_notI : f ∉ I := fun hfI ↦ hy_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hfI)
  have hd_nonneg : 0 ≤ d := by
    by_contra! hlt
    rw [TauCeti.mvPolynomialIntegerGrade_of_neg K t hlt, Submodule.mem_bot] at hf_grade
    subst hf_grade
    exact hf_notI I.zero_mem
  refine ⟨hd_nonneg, ?_⟩
  lift d to ℕ using hd_nonneg
  rw [TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hf_grade
  have hex_supp : ∃ α ∈ f.support, MvPolynomial.monomial α (f.coeff α) ∉ I := by
    by_contra! hall
    apply hf_notI
    rw [MvPolynomial.as_sum f]
    exact I.sum_mem hall
  obtain ⟨α, hα_supp, hα_coeff_notI⟩ := hex_supp
  have hα_notI : MvPolynomial.monomial α (1 : K) ∉ I := by
    intro hα_mem
    apply hα_coeff_notI
    have heq : MvPolynomial.monomial α (f.coeff α) =
        MvPolynomial.C (f.coeff α) * MvPolynomial.monomial α (1 : K) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [heq]
    exact I.mul_mem_left _ hα_mem
  have hdeg : expDeg α = d := by
    rw [← weight_one_eq_expDeg_fin]
    exact hf_grade (MvPolynomial.mem_support_iff.mp hα_supp)
  exact ⟨α, congrArg Nat.cast hdeg, hα_notI⟩

/-- If every monic monomial of degree strictly greater than `m` lies in the $\mathfrak{m}$-primary
monomial ideal `I`, then `reg(R/I) ≤ m`. -/
theorem castelnuovoMumfordReg_quotientObj_le_of_monomial_mem {K : Type u} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)) {m : ℕ}
    (hm : ∀ α : Fin t →₀ ℕ, m < expDeg α → MvPolynomial.monomial α (1 : K) ∈ I) :
    TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) ≤
      (((m : ℕ) : ℤ) : WithBot ℤ) := by
  have : Module.Finite K (Ideal.quotientObj I hI_hom) := finite_quotientObj_of_isMPrimary hI hI_hom
  rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite, WithTop.coe_le_coe]
  refine Finset.sup_le fun d hd ↦ ?_
  have hd_ne : (Ideal.quotientObj I hI_hom).grading.piece d ≠ ⊥ :=
    (Ideal.quotientObj I hI_hom).grading.finite_piece_ne_bot.mem_toFinset.mp hd
  obtain ⟨_, α, hdeg, hα_notI⟩ :=
    exists_monomial_notMem_of_quotientObj_piece_ne_bot hI.1 hI_hom hd_ne
  have hα_le : expDeg α ≤ m := by
    by_contra! hgt
    exact hα_notI (hm α hgt)
  rw [WithBot.coe_le_coe, ← hdeg]
  exact Int.ofNat_le.mpr hα_le

/-- Upper bound by Castelnuovo–Mumford regularity: for every $\mathfrak{m}$-primary monomial ideal
`I ⊂ MvPolynomial (Fin t) K`, `v(I) ≤ reg(R/I)`. -/
theorem vNumber_le_castelnuovoMumfordReg {K : Type u} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)) :
    (((vNumber I : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) := by
  have : Module.Finite K (Ideal.quotientObj I hI_hom) := finite_quotientObj_of_isMPrimary hI hI_hom
  obtain ⟨P, hP_ass, b, hb_deg, hb_col⟩ := exists_monomial_colon_eq_of_vNumber hI.1 hI.ne_top
  have hb_notI : MvPolynomial.monomial b (1 : K) ∉ I := by
    intro hbI
    apply hP_ass.1.ne_top
    rw [← hb_col, eq_top_iff]
    intro r _
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact I.mul_mem_left r hbI
  have hpiece_ne : (Ideal.quotientObj I hI_hom).grading.piece (expDeg b : ℤ) ≠ ⊥ :=
    quotientObj_piece_ne_bot_of_monomial_notMem hI_hom hb_notI
  have hmem_fin : (expDeg b : ℤ) ∈
      (Ideal.quotientObj I hI_hom).grading.finite_piece_ne_bot.toFinset :=
    (Ideal.quotientObj I hI_hom).grading.finite_piece_ne_bot.mem_toFinset.mpr hpiece_ne
  rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite, WithTop.coe_le_coe, ← hb_deg]
  exact Finset.le_sup (f := fun d : ℤ ↦ (d : WithBot ℤ)) hmem_fin

/-- Integer-valued regularity bound: for any $\mathfrak{m}$-primary monomial ideal `I`,
`reg(R/I) = WithTop.some (r : WithBot ℤ)` for a nonnegative integer `r : ℤ` satisfying
`v(I) ≤ r.toNat`. -/
theorem exists_castelnuovoMumfordReg_eq_coe_of_isMPrimary {K : Type u} [Field K] {t : ℕ}
    {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)) :
    ∃ r : ℤ,
      TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
        WithTop.some (r : WithBot ℤ) ∧
      0 ≤ r ∧ vNumber I ≤ r.toNat := by
  have : Module.Finite K (Ideal.quotientObj I hI_hom) := finite_quotientObj_of_isMPrimary hI hI_hom
  have h0_notI : MvPolynomial.monomial (0 : Fin t →₀ ℕ) (1 : K) ∉ I := by
    intro h1
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
  have h0_piece : (Ideal.quotientObj I hI_hom).grading.piece 0 ≠ ⊥ := by
    simpa using quotientObj_piece_ne_bot_of_monomial_notMem hI_hom h0_notI
  set S : Finset ℤ := (Ideal.quotientObj I hI_hom).grading.finite_piece_ne_bot.toFinset
  have h0_mem : (0 : ℤ) ∈ S :=
    (Ideal.quotientObj I hI_hom).grading.finite_piece_ne_bot.mem_toFinset.mpr h0_piece
  obtain ⟨r, hr_mem, hr_sup⟩ :=
    Finset.exists_mem_eq_sup S ⟨0, h0_mem⟩ (fun d : ℤ ↦ (d : WithBot ℤ))
  have hreg_eq : TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
      WithTop.some (r : WithBot ℤ) := by
    rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite]
    exact congrArg WithTop.some hr_sup
  have h0_le_r : 0 ≤ r := by
    have hle := Finset.le_sup (f := fun d : ℤ ↦ (d : WithBot ℤ)) h0_mem
    rw [hr_sup, WithBot.coe_le_coe] at hle
    exact hle
  have hv_le : (((vNumber I : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      WithTop.some (r : WithBot ℤ) :=
    hreg_eq ▸ vNumber_le_castelnuovoMumfordReg hI hI_hom
  rw [WithTop.coe_le_coe, WithBot.coe_le_coe] at hv_le
  exact ⟨r, hreg_eq, h0_le_r, by omega⟩

end RegularityUpperAndLowerBounds

/-! ### 3. Arbitrarily large difference $\mathrm{reg}(R / I) - v(I) = n$ (Proposition 4.20) -/

section ArbitraryDifference

/-- First coordinate index `0 : Fin t` when `2 ≤ t`. -/
def gapIdxZero {t : ℕ} (ht : 2 ≤ t) : Fin t := ⟨0, by omega⟩

/-- Second coordinate index `1 : Fin t` when `2 ≤ t`. -/
def gapIdxOne {t : ℕ} (ht : 2 ≤ t) : Fin t := ⟨1, by omega⟩

private lemma gapIdxZero_ne_gapIdxOne {t : ℕ} (ht : 2 ≤ t) :
    gapIdxZero ht ≠ gapIdxOne ht := by
  intro h
  have := congrArg Fin.val h
  simp [gapIdxZero, gapIdxOne] at this

/-- Generating exponent vectors for the witness ideal (`2 ≤ t`, `n : ℕ`), with pure powers
`x_0^{n+2}`, `x_1^{n+2}`, `x_i^1` (`i ≥ 2`) and mixed generator `x_0^{n+1} x_1`. -/
noncomputable def regVNumberGapExponents (t n : ℕ) : Set (Fin t →₀ ℕ) :=
  if ht : 2 ≤ t then
    {Finsupp.single (gapIdxZero ht) (n + 2),
      Finsupp.single (gapIdxOne ht) (n + 2),
      Finsupp.single (gapIdxZero ht) (n + 1) + Finsupp.single (gapIdxOne ht) 1} ∪
      {α : Fin t →₀ ℕ | ∃ i : Fin t, 2 ≤ i.val ∧ α = Finsupp.single i 1}
  else
    ∅

/-- Witness $\mathfrak{m}$-primary monomial ideal with pure powers `x_0^{n+2}`, `x_1^{n+2}`,
`x_i^1` (`i ≥ 2`) and mixed generator `x_0^{n+1} x_1`. -/
noncomputable def regVNumberGapIdeal (K : Type*) [CommSemiring K] (t n : ℕ) :
    Ideal (MvPolynomial (Fin t) K) :=
  Ideal.span ((fun α : Fin t →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
    regVNumberGapExponents t n)

/-- Definitional formula for `regVNumberGapIdeal`. -/
lemma regVNumberGapIdeal_def (K : Type*) [CommSemiring K] (t n : ℕ) :
    regVNumberGapIdeal K t n =
      Ideal.span ((fun α : Fin t →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        regVNumberGapExponents t n) := rfl

/-- `regVNumberGapIdeal K t n` is a monomial ideal. -/
theorem isMonomialIdeal_regVNumberGapIdeal (K : Type*) [CommSemiring K] (t n : ℕ) :
    MvPolynomial.IsMonomialIdeal (regVNumberGapIdeal K t n) :=
  MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma mixed_single_le_iff {t : ℕ} (ht : 2 ≤ t) (n : ℕ) (α : Fin t →₀ ℕ) :
    Finsupp.single (gapIdxZero ht) (n + 1) + Finsupp.single (gapIdxOne ht) 1 ≤ α ↔
      n + 1 ≤ α (gapIdxZero ht) ∧ 1 ≤ α (gapIdxOne ht) := by
  have hne := gapIdxZero_ne_gapIdxOne ht
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · have h0 := hle (gapIdxZero ht)
      simp only [Finsupp.add_apply, Finsupp.single_apply, hne.symm, ↓reduceIte, add_zero] at h0
      exact h0
    · have h1 := hle (gapIdxOne ht)
      simp only [Finsupp.add_apply, Finsupp.single_apply, hne, ↓reduceIte, zero_add] at h1
      exact h1
  · rintro ⟨h0, h1⟩ j
    simp only [Finsupp.add_apply]
    by_cases hj0 : j = gapIdxZero ht
    · subst hj0
      simp only [Finsupp.single_apply, hne.symm, ↓reduceIte, add_zero]
      exact h0
    · by_cases hj1 : j = gapIdxOne ht
      · subst hj1
        simp only [Finsupp.single_apply, hne, ↓reduceIte, zero_add]
        exact h1
      · simp [Ne.symm hj0, Ne.symm hj1]

/-- Monomial membership characterization for `regVNumberGapIdeal K t n` when `2 ≤ t`. -/
theorem mem_regVNumberGapIdeal_monomial_iff {K : Type*} [Field K] {t : ℕ} (ht : 2 ≤ t) (n : ℕ)
    (α : Fin t →₀ ℕ) :
    MvPolynomial.monomial α (1 : K) ∈ regVNumberGapIdeal K t n ↔
      n + 2 ≤ α (gapIdxZero ht) ∨ n + 2 ≤ α (gapIdxOne ht) ∨
        (∃ i : Fin t, 2 ≤ i.val ∧ 1 ≤ α i) ∨
        (n + 1 ≤ α (gapIdxZero ht) ∧ 1 ≤ α (gapIdxOne ht)) := by
  classical
  rw [regVNumberGapIdeal_def, MvPolynomial.mem_ideal_span_monomial_image]
  have hsupp : (MvPolynomial.monomial α (1 : K)).support = {α} := by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, regVNumberGapExponents]
  split_ifs
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨β, (rfl | rfl | rfl) | ⟨i, hi, rfl⟩, hle⟩
    · left
      exact Finsupp.single_le_iff.mp hle
    · right; left
      exact Finsupp.single_le_iff.mp hle
    · right; right; right
      exact (mixed_single_le_iff ht n α).mp hle
    · right; right; left
      exact ⟨i, hi, Finsupp.single_le_iff.mp hle⟩
  · rintro (h0 | h1 | ⟨i, hi, hle⟩ | hmix)
    · exact ⟨Finsupp.single (gapIdxZero ht) (n + 2), Or.inl (Or.inl rfl),
        Finsupp.single_le_iff.mpr h0⟩
    · exact ⟨Finsupp.single (gapIdxOne ht) (n + 2), Or.inl (Or.inr (Or.inl rfl)),
        Finsupp.single_le_iff.mpr h1⟩
    · exact ⟨Finsupp.single i 1, Or.inr ⟨i, hi, rfl⟩, Finsupp.single_le_iff.mpr hle⟩
    · exact ⟨Finsupp.single (gapIdxZero ht) (n + 1) + Finsupp.single (gapIdxOne ht) 1,
        Or.inl (Or.inr (Or.inr rfl)), (mixed_single_le_iff ht n α).mpr hmix⟩

/-- For `2 ≤ t`, `regVNumberGapIdeal K t n` is an $\mathfrak{m}$-primary monomial ideal. -/
theorem isMPrimaryMonomialIdeal_regVNumberGapIdeal {K : Type*} [Field K] {t : ℕ} (ht : 2 ≤ t)
    (n : ℕ) :
    IsMPrimaryMonomialIdeal (regVNumberGapIdeal K t n) := by
  have : Nonempty (Fin t) := ⟨gapIdxZero ht⟩
  rw [isMPrimaryMonomialIdeal_iff_purePowers]
  refine ⟨isMonomialIdeal_regVNumberGapIdeal K t n, ?_, fun i ↦ ?_⟩
  · intro htop
    have h1 : MvPolynomial.monomial (0 : Fin t →₀ ℕ) (1 : K) ∈ regVNumberGapIdeal K t n :=
      htop ▸ Submodule.mem_top
    rw [mem_regVNumberGapIdeal_monomial_iff ht n] at h1
    rcases h1 with h | h | ⟨_, _, h⟩ | ⟨h, _⟩ <;> simp at h
  · by_cases hi0 : i = gapIdxZero ht
    · refine ⟨n + 2, by omega, ?_⟩
      rw [MvPolynomial.X_pow_eq_monomial, mem_regVNumberGapIdeal_monomial_iff ht n]
      left
      simp [hi0]
    · by_cases hi1 : i = gapIdxOne ht
      · refine ⟨n + 2, by omega, ?_⟩
        rw [MvPolynomial.X_pow_eq_monomial, mem_regVNumberGapIdeal_monomial_iff ht n]
        right; left
        simp [hi1]
      · refine ⟨1, by omega, ?_⟩
        rw [MvPolynomial.X_pow_eq_monomial, mem_regVNumberGapIdeal_monomial_iff ht n]
        right; right; left
        have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hi1' : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
        exact ⟨i, by omega, by simp⟩

/-- The $v$-number of `regVNumberGapIdeal K t n` (`2 ≤ t`) is `n + 1`. -/
theorem vNumber_regVNumberGapIdeal {K : Type*} [Field K] {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    vNumber (regVNumberGapIdeal K t n) = n + 1 := by
  let I := regVNumberGapIdeal K t n
  have hIm : IsMPrimaryMonomialIdeal I := isMPrimaryMonomialIdeal_regVNumberGapIdeal ht n
  have hne01 := gapIdxZero_ne_gapIdxOne ht
  rw [vNumber_eq_sInf_monomial hIm.1]
  simp only [hIm.associatedPrimes_eq, Set.mem_singleton_iff, exists_eq_left]
  let b₀ : Fin t →₀ ℕ := Finsupp.single (gapIdxZero ht) (n + 1)
  have hb₀_deg : expDeg b₀ = n + 1 := by simp [b₀]
  have hb₀_col : I.colon ({MvPolynomial.monomial b₀ (1 : K)} : Set (MvPolynomial (Fin t) K)) =
      MvPolynomial.idealOfVars (Fin t) K := by
    have hle : MvPolynomial.idealOfVars (Fin t) K ≤
        I.colon ({MvPolynomial.monomial b₀ (1 : K)} : Set (MvPolynomial (Fin t) K)) := by
      rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, mem_regVNumberGapIdeal_monomial_iff ht n]
      by_cases hj0 : j = gapIdxZero ht
      · subst hj0
        left
        simp [b₀]
        omega
      · by_cases hj1 : j = gapIdxOne ht
        · subst hj1
          right; right; right
          simp [b₀, hne01, hne01.symm]
        · right; right; left
          refine ⟨j, ?_, ?_⟩
          · have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            omega
          · simp
    have hne_top :
        I.colon ({MvPolynomial.monomial b₀ (1 : K)} : Set (MvPolynomial (Fin t) K)) ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin t) K) ∈
          I.colon ({MvPolynomial.monomial b₀ (1 : K)} : Set (MvPolynomial (Fin t) K)) :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul,
        mem_regVNumberGapIdeal_monomial_iff ht n] at h1
      rcases h1 with h0 | h1 | ⟨i, hi, hle⟩ | ⟨_, h1⟩
      · simp [b₀] at h0
      · simp [b₀, hne01] at h1
      · have hi0 : i ≠ gapIdxZero ht := fun h ↦ by simp [h, gapIdxZero] at hi
        simp [b₀, hi0.symm] at hle
      · simp [b₀, hne01] at h1
    exact ((isMaximal_idealOfVars (Fin t) K).eq_of_le hne_top hle).symm
  apply le_antisymm
  · exact Nat.sInf_le ⟨b₀, hb₀_deg, hb₀_col⟩
  · refine le_csInf ⟨n + 1, b₀, hb₀_deg, hb₀_col⟩ ?_
    rintro k ⟨b, rfl, hcol⟩
    have hb_notI : MvPolynomial.monomial b (1 : K) ∉ I := by
      intro hbI
      apply (isMaximal_idealOfVars (Fin t) K).ne_top
      rw [← hcol, eq_top_iff]
      intro r _
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact I.mul_mem_left r hbI
    rw [mem_regVNumberGapIdeal_monomial_iff ht n] at hb_notI
    push Not at hb_notI
    obtain ⟨hb0, hb1, hbi, _⟩ := hb_notI
    have hXi₀ : (MvPolynomial.X (gapIdxZero ht) : MvPolynomial (Fin t) K) ∈
        I.colon ({MvPolynomial.monomial b (1 : K)} : Set (MvPolynomial (Fin t) K)) := by
      rw [hcol, MvPolynomial.idealOfVars]
      exact Ideal.subset_span (Set.mem_range_self _)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, add_comm,
      mem_regVNumberGapIdeal_monomial_iff ht n] at hXi₀
    have hsum_le : b (gapIdxZero ht) + b (gapIdxOne ht) ≤ expDeg b := by
      rw [expDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have hpair : b (gapIdxZero ht) + b (gapIdxOne ht) =
          ∑ i ∈ ({gapIdxZero ht, gapIdxOne ht} : Finset (Fin t)), b i := by
        rw [Finset.sum_pair hne01]
      rw [hpair]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rcases hXi₀ with h0 | h1 | ⟨i, hi, hle⟩ | ⟨h0, h1⟩
    · simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h0
      omega
    · simp only [Finsupp.add_apply, Finsupp.single_apply, hne01, ↓reduceIte, add_zero] at h1
      omega
    · have hi0 : i ≠ gapIdxZero ht := fun h ↦ by simp [h, gapIdxZero] at hi
      simp only [Finsupp.add_apply, Finsupp.single_apply, hi0.symm, ↓reduceIte, add_zero] at hle
      have := hbi i hi
      omega
    · simp only [Finsupp.add_apply, Finsupp.single_apply, hne01, ↓reduceIte, add_zero] at h0 h1
      omega

/-- The Castelnuovo–Mumford regularity of `R / regVNumberGapIdeal K t n` (`2 ≤ t`) is
`2 * n + 1`. -/
theorem castelnuovoMumfordReg_regVNumberGapIdeal {K : Type u} [Field K] {t : ℕ} (ht : 2 ≤ t)
    (n : ℕ)
    (hI_hom : (regVNumberGapIdeal K t n).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)) :
    TauCeti.castelnuovoMumfordReg (Ideal.quotientObj (regVNumberGapIdeal K t n) hI_hom) =
      (((2 * n + 1 : ℕ) : ℤ) : WithBot ℤ) := by
  let I := regVNumberGapIdeal K t n
  have hIm : IsMPrimaryMonomialIdeal I := isMPrimaryMonomialIdeal_regVNumberGapIdeal ht n
  have : Module.Finite K (Ideal.quotientObj I hI_hom) := finite_quotientObj_of_isMPrimary hIm hI_hom
  have hne01 := gapIdxZero_ne_gapIdxOne ht
  apply le_antisymm
  · refine castelnuovoMumfordReg_quotientObj_le_of_monomial_mem hIm hI_hom fun α hdeg ↦ ?_
    by_contra hnotI
    rw [mem_regVNumberGapIdeal_monomial_iff ht n] at hnotI
    push Not at hnotI
    obtain ⟨hα0, hα1, hαi, hmix⟩ := hnotI
    have hsum_eq : expDeg α = α (gapIdxZero ht) + α (gapIdxOne ht) := by
      rw [expDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have hsupp : ∀ i ∈ (Finset.univ : Finset (Fin t)),
          i ∉ ({gapIdxZero ht, gapIdxOne ht} : Finset (Fin t)) → α i = 0 := by
        intro i _ hnot_pair
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_pair
        have hi0 : i.val ≠ 0 := fun h ↦ hnot_pair.1 (Fin.ext h)
        have hi1 : i.val ≠ 1 := fun h ↦ hnot_pair.2 (Fin.ext h)
        exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (hαi i (by omega)))
      rw [← Finset.sum_subset
        (Finset.subset_univ ({gapIdxZero ht, gapIdxOne ht} : Finset (Fin t))) hsupp,
        Finset.sum_pair hne01]
    by_cases hcase : n + 1 ≤ α (gapIdxZero ht)
    · have h1_zero : α (gapIdxOne ht) = 0 := by
        have := hmix hcase
        omega
      omega
    · omega
  · let α_max : Fin t →₀ ℕ :=
      Finsupp.single (gapIdxZero ht) n + Finsupp.single (gapIdxOne ht) (n + 1)
    have hα_deg : expDeg α_max = 2 * n + 1 := by
      simp only [α_max, expDeg_add, expDeg_single]
      omega
    have hα_notI : MvPolynomial.monomial α_max (1 : K) ∉ I := by
      rw [mem_regVNumberGapIdeal_monomial_iff ht n]
      push Not
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [α_max, Finsupp.add_apply, Finsupp.single_apply, hne01.symm, ↓reduceIte,
          add_zero]
        omega
      · simp only [α_max, Finsupp.add_apply, Finsupp.single_apply, hne01, ↓reduceIte, zero_add]
        omega
      · intro i hi
        have hi0 : i ≠ gapIdxZero ht := fun h ↦ by simp [h, gapIdxZero] at hi
        have hi1 : i ≠ gapIdxOne ht := fun h ↦ by simp [h, gapIdxOne] at hi
        simp [α_max, hi0.symm, hi1.symm]
      · intro h0
        simp only [α_max, Finsupp.add_apply, Finsupp.single_apply, hne01.symm, ↓reduceIte,
          add_zero] at h0
        omega
    have hpiece_ne : (Ideal.quotientObj I hI_hom).grading.piece (expDeg α_max : ℤ) ≠ ⊥ :=
      quotientObj_piece_ne_bot_of_monomial_notMem hI_hom hα_notI
    have hmem_fin : (expDeg α_max : ℤ) ∈
        (Ideal.quotientObj I hI_hom).grading.finite_piece_ne_bot.toFinset :=
      (Ideal.quotientObj I hI_hom).grading.finite_piece_ne_bot.mem_toFinset.mpr hpiece_ne
    rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite, WithTop.coe_le_coe]
    have hle := Finset.le_sup (f := fun d : ℤ ↦ (d : WithBot ℤ)) hmem_fin
    rw [hα_deg] at hle
    exact hle

/-- Realization of arbitrary positive regularity–$v$-number gaps: for every `t ≥ 2` and `n ≥ 1`,
there exists an $\mathfrak{m}$-primary monomial ideal `I` in `MvPolynomial (Fin t) K` such that
`reg(R/I) = v(I) + n`. -/
theorem exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq {K : Type u} [Field K] {t : ℕ}
    (ht : 2 ≤ t) {n : ℕ} (hn : 0 < n) :
    ∃ (I : Ideal (MvPolynomial (Fin t) K))
      (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)),
      IsMPrimaryMonomialIdeal I ∧
        TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
          (((vNumber I + n : ℕ) : ℤ) : WithBot ℤ) := by
  have _ := hn
  let I := regVNumberGapIdeal K t n
  have hIm : IsMPrimaryMonomialIdeal I := isMPrimaryMonomialIdeal_regVNumberGapIdeal ht n
  refine ⟨I, hIm.isHomogeneous, hIm, ?_⟩
  rw [castelnuovoMumfordReg_regVNumberGapIdeal ht n hIm.isHomogeneous,
    vNumber_regVNumberGapIdeal ht n]
  congr 2
  omega

/-- Integer-difference realization of regularity–$v$-number gaps: for every `t ≥ 2` and `n ≥ 1`,
there exists an $\mathfrak{m}$-primary monomial ideal `I` in `MvPolynomial (Fin t) K` and `r : ℤ`
such that `reg(R/I) = WithTop.some (r : WithBot ℤ)` and `r - (v(I) : ℤ) = (n : ℤ)`. -/
theorem exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq {K : Type u} [Field K] {t : ℕ}
    (ht : 2 ≤ t) {n : ℕ} (hn : 0 < n) :
    ∃ (I : Ideal (MvPolynomial (Fin t) K))
      (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)) (r : ℤ),
      IsMPrimaryMonomialIdeal I ∧
        TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
          WithTop.some (r : WithBot ℤ) ∧
        r - (vNumber I : ℤ) = (n : ℤ) := by
  obtain ⟨I, hI_hom, hIm, hreg⟩ :=
    exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq (K := K) ht hn
  refine ⟨I, hI_hom, ((vNumber I + n : ℕ) : ℤ), hIm, hreg, ?_⟩
  push_cast
  ring

/-- For `t ≤ 1`, every $\mathfrak{m}$-primary monomial ideal `I` in `MvPolynomial (Fin t) K`
satisfies `reg(R/I) = v(I)`. -/
theorem castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_of_le_one {K : Type u} [Field K] {t : ℕ}
    (ht : t ≤ 1) {I : Ideal (MvPolynomial (Fin t) K)} (hI : IsMPrimaryMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)) :
    TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
      (((vNumber I : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  refine le_antisymm
    (castelnuovoMumfordReg_quotientObj_le_of_monomial_mem hI hI_hom fun α hdeg ↦ ?_)
    (vNumber_le_castelnuovoMumfordReg hI hI_hom)
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · have hα0 : α = 0 := Subsingleton.elim α 0
    subst hα0
    simp at hdeg
  · obtain ⟨P, hP_ass, β, hβ_deg, hβ_col⟩ := exists_monomial_colon_eq_of_vNumber hI.1 hI.ne_top
    have hP_eq : P = MvPolynomial.idealOfVars (Fin 1) K :=
      Set.mem_singleton_iff.mp (hI.associatedPrimes_eq ▸ hP_ass)
    have hX0 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ∈
        I.colon ({MvPolynomial.monomial β (1 : K)} : Set (MvPolynomial (Fin 1) K)) := by
      rw [hβ_col, hP_eq, MvPolynomial.idealOfVars]
      exact Ideal.subset_span (Set.mem_range_self 0)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul] at hX0
    have hexp : ∀ γ : Fin 1 →₀ ℕ, expDeg γ = γ 0 := fun γ ↦ by
      rw [expDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
    rw [hexp] at hβ_deg hdeg
    have hle : Finsupp.single (0 : Fin 1) 1 + β ≤ α := by
      intro i
      rw [Fin.eq_zero i]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    exact MvPolynomial.monomial_one_mem_of_le hle hX0

/-- In one variable (`t = 1`), every $\mathfrak{m}$-primary monomial ideal `I` in
`MvPolynomial (Fin 1) K` satisfies `reg(R/I) = v(I)`. -/
theorem castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one {K : Type u} [Field K]
    {I : Ideal (MvPolynomial (Fin 1) K)} (hI : IsMPrimaryMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K 1)) :
    TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
      (((vNumber I : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) :=
  castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_of_le_one le_rfl hI hI_hom

/-- Explicit one-variable $\mathfrak{m}$-primary monomial ideal witness: for every `a > 0`,
`I = ⟨x_0^a⟩` in `MvPolynomial (Fin 1) K` is $\mathfrak{m}$-primary with `v(I) = a - 1` and
`reg(R/I) = a - 1`. -/
theorem isMPrimaryMonomialIdeal_span_X_pow_fin_one (K : Type u) [Field K] {a : ℕ} (ha : 0 < a) :
    let I : Ideal (MvPolynomial (Fin 1) K) :=
      Ideal.span {(MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ a}
    ∃ hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K 1),
      IsMPrimaryMonomialIdeal I ∧
        vNumber I = a - 1 ∧
        TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
          (((a - 1 : ℕ) : ℤ) : WithBot ℤ) := by
  dsimp only
  set I : Ideal (MvPolynomial (Fin 1) K) :=
    Ideal.span {(MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ a}
  have hspan_mon : I = Ideal.span
      ((fun α : Fin 1 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' {Finsupp.single 0 a}) := by
    dsimp only [I]
    congr 1
    ext p
    simp [MvPolynomial.X_pow_eq_monomial]
  have hI_mon : MvPolynomial.IsMonomialIdeal I := by
    rw [hspan_mon]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : MvPolynomial.monomial (0 : Fin 1 →₀ ℕ) (1 : K) ∈ I := htop ▸ Submodule.mem_top
    rw [hspan_mon, MvPolynomial.mem_ideal_span_monomial_image] at h1
    obtain ⟨α, hα_mem, hα_le⟩ := h1 0 (by simp)
    rw [Set.mem_singleton_iff] at hα_mem
    subst hα_mem
    have hle0 := hα_le 0
    simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hle0
    omega
  have hI_mprim : IsMPrimaryMonomialIdeal I := by
    rw [isMPrimaryMonomialIdeal_iff_purePowers]
    refine ⟨hI_mon, hI_ne_top, fun v ↦ ⟨a, ha, ?_⟩⟩
    rw [Fin.eq_zero v]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hv_le : vNumber I ≤ a - 1 := by
    have h := vNumber_le_sum_purePowers_sub_card hI_mprim (fun _ : Fin 1 ↦ ha) (fun v ↦ by
      rw [Fin.eq_zero v]
      exact Ideal.subset_span (Set.mem_singleton _))
    simpa using h
  have hmin_ge : a ≤ minGenDegree I := by
    obtain ⟨γ, hγ_deg, hγ_mem⟩ := exists_monomial_mem_of_minGenDegree hI_mon hI_mprim.ne_bot
    rw [← hγ_deg]
    rw [hspan_mon, MvPolynomial.mem_ideal_span_monomial_image] at hγ_mem
    obtain ⟨α, hα_mem, hα_le⟩ := hγ_mem γ (by simp)
    rw [Set.mem_singleton_iff] at hα_mem
    subst hα_mem
    exact (by simp : a = expDeg (Finsupp.single (0 : Fin 1) a)).trans_le
      (expDeg_le_expDeg_of_le hα_le)
  have hv_ge : a - 1 ≤ vNumber I := by
    have hlow := minGenDegree_sub_one_le_vNumber hI_mon hI_mprim.ne_bot hI_ne_top
    omega
  have hv_eq : vNumber I = a - 1 := le_antisymm hv_le hv_ge
  refine ⟨hI_mprim.isHomogeneous, hI_mprim, hv_eq, ?_⟩
  rw [castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one hI_mprim hI_mprim.isHomogeneous,
    hv_eq]

/-- In one variable (`t = 1`), for every `n > 0` there is no $\mathfrak{m}$-primary monomial ideal
`I` in `MvPolynomial (Fin 1) K` satisfying `reg(R/I) = v(I) + n`. -/
theorem not_exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_fin_one
    (K : Type u) [Field K] {n : ℕ} (hn : 0 < n) :
    ¬ ∃ (I : Ideal (MvPolynomial (Fin 1) K))
      (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K 1)),
      IsMPrimaryMonomialIdeal I ∧
        TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
          (((vNumber I + n : ℕ) : ℤ) : WithBot ℤ) := by
  rintro ⟨I, hI_hom, hI, hreg⟩
  rw [castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one hI hI_hom] at hreg
  have heq_z : (vNumber I : ℤ) = ((vNumber I + n : ℕ) : ℤ) :=
    WithBot.coe_injective (WithTop.coe_injective hreg)
  omega

/-- In one variable (`t = 1`), for every `n > 0` there is no $\mathfrak{m}$-primary monomial ideal
`I` in `MvPolynomial (Fin 1) K` and integer `r` with `reg(R/I) = r` and `r - v(I) = n`. -/
theorem not_exists_mPrimary_castelnuovoMumfordReg_int_sub_vNumber_eq_fin_one
    (K : Type u) [Field K] {n : ℕ} (hn : 0 < n) :
    ¬ ∃ (I : Ideal (MvPolynomial (Fin 1) K))
      (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K 1)) (r : ℤ),
      IsMPrimaryMonomialIdeal I ∧
        TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
          WithTop.some (r : WithBot ℤ) ∧
        r - (vNumber I : ℤ) = (n : ℤ) := by
  rintro ⟨I, hI_hom, r, hI, hreg, hsub⟩
  rw [castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_fin_one hI hI_hom] at hreg
  have hr : (vNumber I : ℤ) = r := WithBot.coe_injective (WithTop.coe_injective hreg)
  omega

/-- Sharp variable-count characterization of positive regularity–$v$-number gaps: for any `t : ℕ`
and `n > 0`, `MvPolynomial (Fin t) K` admits an $\mathfrak{m}$-primary monomial ideal `I` with
`reg(R/I) = v(I) + n` if and only if `2 ≤ t`. -/
theorem exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq_iff
    (K : Type u) [Field K] (t : ℕ) {n : ℕ} (hn : 0 < n) :
    (∃ (I : Ideal (MvPolynomial (Fin t) K))
      (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K t)),
      IsMPrimaryMonomialIdeal I ∧
        TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI_hom) =
          (((vNumber I + n : ℕ) : ℤ) : WithBot ℤ)) ↔ 2 ≤ t := by
  constructor
  · rintro ⟨I, hI_hom, hI, hreg⟩
    by_contra! hlt
    have ht : t ≤ 1 := by omega
    rw [castelnuovoMumfordReg_eq_vNumber_of_isMPrimary_of_le_one ht hI hI_hom] at hreg
    have heq_z : (vNumber I : ℤ) = ((vNumber I + n : ℕ) : ℤ) :=
      WithBot.coe_injective (WithTop.coe_injective hreg)
    omega
  · intro ht
    exact exists_mPrimary_castelnuovoMumfordReg_sub_vNumber_eq (K := K) ht hn

end ArbitraryDifference

end Papers.arxiv_2308_08604
