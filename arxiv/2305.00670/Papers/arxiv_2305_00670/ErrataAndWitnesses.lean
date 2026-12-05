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
public import Papers.arxiv_2305_00670.SuffixIdealColons
public import Papers.arxiv_2305_00670.PowersRegularity

/-!
# Statement Discrepancies, Hypothesis Sharpness, and Boundary Witnesses

For Jiawen Shan and Dancheng Lu, *Regularity of powers of path ideals of line graphs*
(`arXiv:2305.00670v1`, `main.tex`; published version DOI
`10.1080/00927872.2024.2367170`), this module establishes under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), strictly inside `namespace Papers.«arxiv-2305.00670»`:

1. **First-generator decomposition and `i = 0` discrepancy for Herzog–Hibi Betti sums**:
   proves that the initial colon variable set `S 0` of any nonempty linear-quotients sequence
   `(f, S)` is empty (`hasLinearQuotientsSeq_empty_zero`), derives the exact first-generator
   decomposition of `TauCeti.totalBetti`
   (`totalBetti_ofIdealObj_split_first_of_hasLinearQuotientsSeq`), shows that omitting the initial
   generator preserves `totalBetti` for `1 ≤ i` (`totalBetti_ofIdealObj_eq_tail_sum_of_pos`) while
   undercounting `totalBetti` at `i = 0` by `1` (`totalBetti_ofIdealObj_zero_ne_tail_sum`), and
   evaluates the resulting `i = 0` discrepancy on `(SimpleGraph.pathGraph 3).pathIdeal ℚ 2`
   (`counterexample_betti_zero_pathGraph_three_two_rat`).
2. **Non-principal monomial colon counterexample**:
   constructs `I = (X 0 ^ 2)`, `J = (X 1 ^ 2)`, and `M = (X 0, X 1)` in `MvPolynomial (Fin 2) ℚ`
   showing `(I ⊔ J).colon M ≠ I.colon M ⊔ J.colon M` (`exists_isMonomialIdeal_sup_colon_ne`).
3. **Sharpness, boundary checks, and inductive-step witness in Section 3**:
   proves sharpness of properness `I₁ ≠ ⊤` in `TauCeti.polyReg_quotientIdealObj_disjointMul`
   (`witness_hoaTam_disjointMul_top_sharp_rat`), verifies the `p = 0` and `d = 0` Euclidean
   division cases for base-case path-ideal regularity
   (`witness_baseCase_zero_quotient_or_rem_rat`), and checks the `n = 7, t = 2, s = 2` inductive
   regularity step on `R / A_4` and `(R / B_4)[-2]` (`witness_pathIdealGamma_seven_two_step`).

## Main declarations

* `hasLinearQuotientsSeq_empty_zero`,
  `totalBetti_ofIdealObj_split_first_of_hasLinearQuotientsSeq`,
  `totalBetti_ofIdealObj_eq_tail_sum_of_pos`, `totalBetti_ofIdealObj_zero_ne_tail_sum`,
  `counterexample_betti_zero_pathGraph_three_two_rat`.
* `exists_isMonomialIdeal_sup_colon_ne`.
* `witness_hoaTam_disjointMul_top_sharp_rat`, `witness_baseCase_zero_quotient_or_rem_rat`,
  `witness_pathIdealGamma_seven_two_step`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### 1. First-Generator Split and `i = 0` Sharpness for Herzog–Hibi Betti Sums -/

section FirstGeneratorSplit

/-- Over a nontrivial commutative semiring `R`, the initial colon variable set `S 0` of any
nonempty linear-quotients sequence `f : Fin (p + 1) → V →₀ ℕ` is empty. -/
theorem hasLinearQuotientsSeq_empty_zero {V R : Type*} [CommSemiring R] [Nontrivial R]
    {p : ℕ} {I : Ideal (MvPolynomial V R)} {f : Fin (p + 1) → V →₀ ℕ}
    {S : Fin (p + 1) → Finset V} (hlq : MvPolynomial.HasLinearQuotientsSeq I f S) :
    S 0 = ∅ := by
  have hcol := hlq.2.2.2 0
  rw [show {MvPolynomial.monomial (f i) (1 : R) | (i : Fin (p + 1)) (_ : i < 0)} = ∅ by
    ext x; simp, Ideal.span_empty] at hcol
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have hxv : MvPolynomial.X v ∈ (⊥ : Ideal (MvPolynomial V R)).colon
      ({MvPolynomial.monomial (f 0) (1 : R)} : Set (MvPolynomial V R)) := by
    rw [hcol, MvPolynomial.coordVarIdeal_def]
    exact Ideal.subset_span (Set.mem_image_of_mem _ hv)
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul] at hxv
  have hc := congrArg (fun g : MvPolynomial V R ↦ g.coeff (Finsupp.single v 1 + f 0)) hxv
  classical
  simp at hc

universe u

/-- For a monomial ideal `I` generated in single degree `d` by a nonempty linear-quotients sequence
`f : Fin (p + 1) → V →₀ ℕ` with colon variable sets `S`, separating the initial generator `f 0`
(`S 0 = ∅`) decomposes `TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) i` into
`(if i = 0 then 1 else 0)` plus the tail sum `∑ j : Fin p, (S j.succ).card.choose i`. -/
theorem totalBetti_ofIdealObj_split_first_of_hasLinearQuotientsSeq {V k : Type u} [Field k]
    [Finite V] {p d : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin (p + 1) → V →₀ ℕ}
    {S : Fin (p + 1) → Finset V} (hlq : MvPolynomial.HasLinearQuotientsSeq I f S)
    (hdeg : ∀ j : Fin (p + 1), (f j).degree = d)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) (i : ℕ) :
    TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) i =
      (if i = 0 then 1 else 0) + ∑ j : Fin p, (S j.succ).card.choose i := by
  rw [(TauCeti.herzog_hibi_linearQuotients hlq hdeg hI).2.2 i, Fin.sum_univ_succ,
    hasLinearQuotientsSeq_empty_zero hlq, Finset.card_empty]
  cases i <;> simp

/-- In positive homological degrees `1 ≤ i`, the initial generator `f 0` contributes `0` to
`TauCeti.totalBetti`, so `TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) i` equals the tail sum
`∑ j : Fin p, (S j.succ).card.choose i`. -/
theorem totalBetti_ofIdealObj_eq_tail_sum_of_pos {V k : Type u} [Field k] [Finite V] {p d : ℕ}
    {I : Ideal (MvPolynomial V k)} {f : Fin (p + 1) → V →₀ ℕ} {S : Fin (p + 1) → Finset V}
    (hlq : MvPolynomial.HasLinearQuotientsSeq I f S)
    (hdeg : ∀ j : Fin (p + 1), (f j).degree = d)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) {i : ℕ} (hi : 1 ≤ i) :
    TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) i =
      ∑ j : Fin p, (S j.succ).card.choose i := by
  rw [totalBetti_ofIdealObj_split_first_of_hasLinearQuotientsSeq hlq hdeg hI i]
  have hi0 : i ≠ 0 := by omega
  simp [hi0]

/-- At homological degree `i = 0`, any monomial ideal `I` generated in single degree `d` by a
nonempty linear-quotients sequence of length `p + 1` satisfies
`TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) 0 = p + 1`, whereas the tail sum omitting `f 0`
evaluates to `p` and therefore differs from `TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) 0`.
-/
theorem totalBetti_ofIdealObj_zero_ne_tail_sum {V k : Type u} [Field k] [Finite V] {p d : ℕ}
    {I : Ideal (MvPolynomial V k)} {f : Fin (p + 1) → V →₀ ℕ} {S : Fin (p + 1) → Finset V}
    (hlq : MvPolynomial.HasLinearQuotientsSeq I f S)
    (hdeg : ∀ j : Fin (p + 1), (f j).degree = d)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) 0 = p + 1 ∧
      (∑ j : Fin p, (S j.succ).card.choose 0) = p ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) 0 ≠
        ∑ j : Fin p, (S j.succ).card.choose 0 := by
  have htail : (∑ j : Fin p, (S j.succ).card.choose 0) = p := by simp
  have htot : TauCeti.totalBetti (TauCeti.ofIdealObj V k I hI) 0 = p + 1 := by
    rw [totalBetti_ofIdealObj_split_first_of_hasLinearQuotientsSeq hlq hdeg hI 0, htail]
    simp [Nat.add_comm]
  exact ⟨htot, htail, by omega⟩

end FirstGeneratorSplit

/-! ### 2. Concrete Intended-Domain Counterexample at `i = 0` on `pathGraph 3` over `ℚ` -/

section BettiZeroCounterexample

private lemma colon_span_monomial_lt_eq_coordVarIdeal {q n : ℕ}
    (f : Fin q → Fin n →₀ ℕ) (S : Fin q → Finset (Fin n)) (j : Fin q)
    (hsub : ∀ v ∈ S j, ∃ i : Fin q, i < j ∧
      ∀ w : Fin n, f i w ≤ (if w = v then 1 else 0) + f j w)
    (hsup : ∀ i : Fin q, i < j → ∃ v ∈ S j, f j v < f i v) :
    (Ideal.span {MvPolynomial.monomial (f i) (1 : ℚ) | (i : Fin q) (_ : i < j)}).colon
        ({MvPolynomial.monomial (f j) (1 : ℚ)} : Set (MvPolynomial (Fin n) ℚ)) =
      MvPolynomial.coordVarIdeal ℚ (S j : Set (Fin n)) := by
  have hset : {MvPolynomial.monomial (f i) (1 : ℚ) | (i : Fin q) (_ : i < j)} =
      (fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
        (f '' {i : Fin q | i < j}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, exists_prop, exists_exists_and_eq_and]
  rw [hset]
  have hImon : MvPolynomial.IsMonomialIdeal
      (Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
        (f '' {i : Fin q | i < j}))) :=
    MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hLmon := hImon.isMonomialIdeal_colon_singleton_monomial (f j)
  refine (hLmon.ext_iff (MvPolynomial.isMonomialIdeal_coordVarIdeal ℚ _)).mpr fun β ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.mem_coordVarIdeal_iff]
  have hs1 : (MvPolynomial.monomial (β + f j) (1 : ℚ)).support = {β + f j} := by
    classical
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  have hsβ : (MvPolynomial.monomial β (1 : ℚ)).support = {β} := by
    classical
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  simp only [hs1, hsβ, Finset.mem_singleton, forall_eq, Set.mem_image, Set.mem_ofPred_eq,
    Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨i, hij, rfl⟩, hle⟩
    obtain ⟨v, hvS, hlt⟩ := hsup i hij
    have hw := hle v
    rw [Finsupp.add_apply] at hw
    exact ⟨v, hvS, by omega⟩
  · rintro ⟨v, hvS, hβv⟩
    obtain ⟨i, hij, hiw⟩ := hsub v hvS
    refine ⟨f i, ⟨i, hij, rfl⟩, fun w ↦ ?_⟩
    have hw := hiw w
    rw [Finsupp.add_apply]
    by_cases hwv : w = v
    · subst hwv
      simp only [↓reduceIte] at hw
      omega
    · simp only [hwv, ↓reduceIte, zero_add] at hw
      omega

/-- On `(SimpleGraph.pathGraph 3).pathIdeal ℚ 2` (`n = 3, t = 2, s = 1`, satisfying
`2 ≤ t ≤ n ≤ 2 * t`), the segment-monomial ordering `f = SimpleGraph.pathSegmentExp (2 ≤ 3)` has
linear quotients with `S = ![∅, {0}]`, zeroth total Betti number `totalBetti = 2` (matching the
full `0 ≤ k ≤ n - t` binomial sum), while both the tail sum omitting `f 0` and the
`1 ≤ k ≤ n - t` binomial sum evaluate to `1 ≠ 2`. -/
theorem counterexample_betti_zero_pathGraph_three_two_rat :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) := (SimpleGraph.pathGraph 3).pathIdeal ℚ 2
    let hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 3) ℚ) :=
      isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 3) 2
    let f : Fin 2 → Fin 3 →₀ ℕ := SimpleGraph.pathSegmentExp (by decide : 2 ≤ 3)
    let S : Fin 2 → Finset (Fin 3) := ![∅, {0}]
    I ≠ ⊥ ∧ I ≠ ⊤ ∧
      MvPolynomial.HasLinearQuotientsSeq I f S ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 3) ℚ I hI) 0 = 2 ∧
      (∑ j : Fin 1, (S j.succ).card.choose 0) = 1 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 3) ℚ I hI) 0 ≠
        ∑ j : Fin 1, (S j.succ).card.choose 0 ∧
      (∑ k ∈ Finset.Icc 1 (3 - 2), (3 - 2).choose k * (1 : ℕ).choose k * k.choose 0) = 1 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 3) ℚ I hI) 0 ≠
        ∑ k ∈ Finset.Icc 1 (3 - 2), (3 - 2).choose k * (1 : ℕ).choose k * k.choose 0 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 3) ℚ I hI) 0 =
        ∑ k ∈ Finset.Icc 0 (3 - 2), (3 - 2).choose k * (1 : ℕ).choose k * k.choose 0 := by
  intro I hI f S
  have ht : (2 : ℕ) ≤ 3 := by decide
  have hIbot : I ≠ ⊥ := fun hb ↦
    SimpleGraph.pathSegmentMonomial_ne_zero ℚ ht 0
      ((Submodule.eq_bot_iff _).mp hb _
        (SimpleGraph.pathSegmentMonomial_mem_pathIdeal ℚ (by decide) ht 0))
  have hItop : I ≠ ⊤ := SimpleGraph.pathIdeal_ne_top ℚ (SimpleGraph.pathGraph 3) 2
  have hspan : I = Ideal.span (Set.range fun j : Fin 2 ↦ MvPolynomial.monomial (f j) (1 : ℚ)) := by
    dsimp only [I, f]
    rw [SimpleGraph.pathIdeal_pathGraph_eq_span ℚ (by decide : 1 ≤ 2) ht]
    congr 1
    ext p
    simp [SimpleGraph.pathSegmentMonomial_eq_monomial]
  have hdeg : ∀ j : Fin 2, (f j).degree = 2 := fun j ↦ SimpleGraph.pathSegmentExp_degree ht j
  have hcol : ∀ j : Fin 2,
      (Ideal.span {MvPolynomial.monomial (f i) (1 : ℚ) | (i : Fin 2) (_ : i < j)}).colon
          ({MvPolynomial.monomial (f j) (1 : ℚ)} : Set (MvPolynomial (Fin 3) ℚ)) =
        MvPolynomial.coordVarIdeal ℚ (S j : Set (Fin 3)) := fun j ↦ by
    refine colon_span_monomial_lt_eq_coordVarIdeal f S j ?_ ?_
    · intro v hv
      fin_cases j
      · simp [S] at hv
      · have hv0 : v = 0 := by simpa [S] using hv
        subst hv0
        refine ⟨0, by decide, fun w ↦ ?_⟩
        simp only [f, SimpleGraph.pathSegmentExp_apply]
        fin_cases w <;> decide
    · intro i hij
      fin_cases j
      · exact False.elim (Nat.not_lt_zero i.1 hij)
      · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hij)
        subst hi0
        refine ⟨0, by simp [S], ?_⟩
        simp only [f, SimpleGraph.pathSegmentExp_apply]
        decide
  have hseq : MvPolynomial.HasLinearQuotientsSeq I f S :=
    MvPolynomial.hasLinearQuotientsSeq_of_monomialList f S hspan hdeg hcol
  obtain ⟨htot0, htail0, hne_tail⟩ :=
    totalBetti_ofIdealObj_zero_ne_tail_sum hseq hdeg hI
  have hIcc1 :
      (∑ k ∈ Finset.Icc 1 (3 - 2), (3 - 2).choose k * (1 : ℕ).choose k * k.choose 0) = 1 := by
    decide
  have hIcc0 :
      (∑ k ∈ Finset.Icc 0 (3 - 2), (3 - 2).choose k * (1 : ℕ).choose k * k.choose 0) = 2 := by
    decide
  exact ⟨hIbot, hItop, hseq, htot0, htail0, hne_tail, hIcc1, by omega, htot0.trans hIcc0.symm⟩

end BettiZeroCounterexample

/-! ### 3. Non-Principal Monomial Colon Distributivity Counterexample -/

section NonPrincipalColonCounterexample

/-- Concrete counterexample in `MvPolynomial (Fin 2) ℚ` showing that colon distributivity
`(I ⊔ J).colon M = I.colon M ⊔ J.colon M` fails when `M` is a non-principal monomial ideal: for
`I = (X 0 ^ 2)`, `J = (X 1 ^ 2)`, and `M = (X 0, X 1)`, the monomial `X 0 * X 1` belongs to
`(I ⊔ J).colon M` but not to `I.colon M ⊔ J.colon M`. -/
theorem exists_isMonomialIdeal_sup_colon_ne :
    ∃ I J M : Ideal (MvPolynomial (Fin 2) ℚ),
      MvPolynomial.IsMonomialIdeal I ∧ MvPolynomial.IsMonomialIdeal J ∧
        MvPolynomial.IsMonomialIdeal M ∧
        (I ⊔ J).colon (M : Set (MvPolynomial (Fin 2) ℚ)) ≠
          I.colon (M : Set (MvPolynomial (Fin 2) ℚ)) ⊔
            J.colon (M : Set (MvPolynomial (Fin 2) ℚ)) := by
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let v0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) '' {e0})
  let J : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) '' {e1})
  let M : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) '' {v0, v1})
  have hI : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hJ : MvPolynomial.IsMonomialIdeal J := MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hM : MvPolynomial.IsMonomialIdeal M := MvPolynomial.isMonomialIdeal_span_monomial_image _
  refine ⟨I, J, M, hI, hJ, hM, fun heq ↦ ?_⟩
  let u : MvPolynomial (Fin 2) ℚ := MvPolynomial.monomial (v0 + v1) 1
  have hu_lhs : u ∈ (I ⊔ J).colon (M : Set (MvPolynomial (Fin 2) ℚ)) := by
    rw [show (I ⊔ J).colon (M : Set (MvPolynomial (Fin 2) ℚ)) =
        (I ⊔ J).colon
          ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) '' {v0, v1}) from
      Ideal.colon_span, Submodule.mem_colon]
    rintro _ ⟨α, rfl | rfl, rfl⟩
    · rw [smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul]
      apply Ideal.mem_sup_left
      refine MvPolynomial.monomial_one_mem_of_le ?_ (Ideal.subset_span ⟨e0, rfl, rfl⟩)
      intro i
      fin_cases i <;> simp [e0, v0, v1]
    · rw [smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul]
      apply Ideal.mem_sup_right
      refine MvPolynomial.monomial_one_mem_of_le ?_ (Ideal.subset_span ⟨e1, rfl, rfl⟩)
      intro i
      fin_cases i <;> simp [e1, v0, v1]
  have hI_col : I.colon (M : Set (MvPolynomial (Fin 2) ℚ)) ≤ I := fun f hf ↦ by
    have hmul : MvPolynomial.monomial v1 (1 : ℚ) * f ∈ I := by
      rw [mul_comm]
      simpa [smul_eq_mul] using Submodule.mem_colon.mp hf (MvPolynomial.monomial v1 1)
        (Ideal.subset_span ⟨v1, Or.inr rfl, rfl⟩)
    rw [MvPolynomial.mem_ideal_span_monomial_image] at hmul ⊢
    intro β hβ
    have hsupp : v1 + β ∈ (MvPolynomial.monomial v1 (1 : ℚ) * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hβ
    obtain ⟨_, rfl, hle⟩ := hmul _ hsupp
    refine ⟨e0, rfl, fun i ↦ ?_⟩
    have hi := hle i
    fin_cases i
    · simpa [e0, v1] using hi
    · simp [e0]
  have hJ_col : J.colon (M : Set (MvPolynomial (Fin 2) ℚ)) ≤ J := fun f hf ↦ by
    have hmul : MvPolynomial.monomial v0 (1 : ℚ) * f ∈ J := by
      rw [mul_comm]
      simpa [smul_eq_mul] using Submodule.mem_colon.mp hf (MvPolynomial.monomial v0 1)
        (Ideal.subset_span ⟨v0, Or.inl rfl, rfl⟩)
    rw [MvPolynomial.mem_ideal_span_monomial_image] at hmul ⊢
    intro β hβ
    have hsupp : v0 + β ∈ (MvPolynomial.monomial v0 (1 : ℚ) * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hβ
    obtain ⟨_, rfl, hle⟩ := hmul _ hsupp
    refine ⟨e1, rfl, fun i ↦ ?_⟩
    have hi := hle i
    fin_cases i
    · simp [e1]
    · simpa [e1, v0] using hi
  have hu_sup : u ∈ I ⊔ J := by
    have hle_sup : I.colon (M : Set (MvPolynomial (Fin 2) ℚ)) ⊔
        J.colon (M : Set (MvPolynomial (Fin 2) ℚ)) ≤ I ⊔ J := sup_le_sup hI_col hJ_col
    exact hle_sup (heq ▸ hu_lhs)
  have hsupp_u : v0 + v1 ∈ u.support := by
    classical
    dsimp [u]
    rw [MvPolynomial.support_monomial, ite_eq_right (one_ne_zero : (1 : ℚ) ≠ 0)]
    exact Finset.mem_singleton_self _
  rcases (hI.monomial_mem_sup_iff hJ).mp hu_sup with huI | huJ
  · obtain ⟨_, rfl, hle⟩ :=
      (MvPolynomial.mem_ideal_span_monomial_image.mp huI) (v0 + v1) hsupp_u
    have h0 := hle 0
    simp [e0, v0, v1] at h0
  · obtain ⟨_, rfl, hle⟩ :=
      (MvPolynomial.mem_ideal_span_monomial_image.mp huJ) (v0 + v1) hsupp_u
    have h1 := hle 1
    simp [e1, v0, v1] at h1

end NonPrincipalColonCounterexample

/-! ### 4. Sharpness and Boundary Checks for Section 3 Preliminaries -/

section SectionThreeBoundaryChecks

/-- Sharpness of properness (`I₁ ≠ ⊤`) in `TauCeti.polyReg_quotientIdealObj_disjointMul`: for the
nonzero homogeneous ideals `I₁ = ⊤` and `I₂ = Ideal.span {X 0}` in `MvPolynomial (Fin 1) ℚ`,
`polyReg (A / I₁) = ⊥`, whereas the extended product `J = I₁_ext * I₂_ext` is a proper ideal with
finite regularity `polyReg (S / J) = 0 ≠ polyReg (A / I₁) + polyReg (B / I₂) + 1`. -/
theorem witness_hoaTam_disjointMul_top_sharp_rat :
    let I₁ : Ideal (MvPolynomial (Fin 1) ℚ) := ⊤
    let I₂ : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {MvPolynomial.X (0 : Fin 1)}
    let hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 1) ℚ) :=
      fun _ _ _ ↦ Submodule.mem_top
    let hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 1) ℚ) :=
      TauCeti.isHomogeneous_span_X0
    let J : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) :=
      Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ *
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
    let hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 1 ⊕ Fin 1) ℚ) :=
      (TauCeti.isHomogeneous_map_rename Sum.inl hI₁).mul
        (TauCeti.isHomogeneous_map_rename Sum.inr hI₂)
    I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ J ≠ ⊤ ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1) ℚ I₁ hI₁) = ⊥ ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1) ℚ I₂ hI₂) = 0 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ) = 0 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ) ≠
        TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1) ℚ I₁ hI₁) +
          TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1) ℚ I₂ hI₂) + 1 := by
  intro I₁ I₂ hI₁ hI₂ J hJ
  have hI₁bot : I₁ ≠ ⊥ := top_ne_bot
  have hI₂bot : I₂ ≠ ⊥ := fun hb ↦
    MvPolynomial.X_ne_zero (0 : Fin 1)
      ((Submodule.eq_bot_iff _).mp hb _ (Ideal.mem_span_singleton_self _))
  have hsub₁ : Subsingleton (TauCeti.quotientIdealObj (Fin 1) ℚ I₁ hI₁) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  have hreg1 : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1) ℚ I₁ hI₁) = ⊥ :=
    (TauCeti.polyReg_eq_bot_iff _).mpr hsub₁
  have hreg2 : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1) ℚ I₂ hI₂) = 0 :=
    TauCeti.witness_finOne_rat_span_X0.2.2.2.1
  have hJeq : J = Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂ := by
    dsimp only [J, I₁]
    rw [Ideal.map_top, ← Ideal.one_eq_top, one_mul]
  have hregJ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ) = 0 := by
    have hiso : TauCeti.quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ ≅
        TauCeti.quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ
          (Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂) :=
      CategoryTheory.eqToIso (by congr 1)
    rw [TauCeti.polyReg_of_iso hiso,
      polyReg_quotientIdealObj_rename_of_injective Sum.inr_injective I₂ hI₂, hreg2]
  have hJtop : J ≠ ⊤ := fun htop ↦ by
    have hsubJ : Subsingleton (TauCeti.quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    have hbotJ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ) = ⊥ :=
      (TauCeti.polyReg_eq_bot_iff _).mpr hsubJ
    rw [hregJ] at hbotJ
    exact WithBot.coe_ne_bot hbotJ
  refine ⟨hI₁bot, hI₂bot, hJtop, hreg1, hreg2, hregJ, ?_⟩
  rw [hregJ, hreg1, hreg2]
  decide

/-- Whenever `n ≤ t + 1`, no positive integers `1 ≤ p` and `1 ≤ d` satisfy `n = p * (t + 1) + d`,
whereas allowing `p, d : ℕ` (`0 ≤ p`, `0 ≤ d ≤ t`) covers both `n < t` (`n = 2, t = 3`,
`2 = 0 * 4 + 2`) and `(t + 1) ∣ n` (`n = 3, t = 2`, `3 = 1 * 3 + 0`) with
`polyReg (ℚ[x_0, ..., x_{n-1}] / I_t(L_n)) = pathIdealGamma n t`. -/
theorem witness_baseCase_zero_quotient_or_rem_rat :
    (∀ {n t : ℕ}, n ≤ t + 1 → ¬ ∃ p d : ℕ, 1 ≤ p ∧ 1 ≤ d ∧ n = p * (t + 1) + d) ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 2) ℚ
        ((SimpleGraph.pathGraph 2).pathIdeal ℚ 3)
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 2) 3)) = 0 ∧
      pathIdealGamma 2 3 = 0 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 3) ℚ
        ((SimpleGraph.pathGraph 3).pathIdeal ℚ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph 3) 2)) = 1 ∧
      pathIdealGamma 3 2 = 1 := by
  refine ⟨fun {n t} hle ⟨p, d, hp, hd, hn⟩ ↦ ?_, ?_, by decide, ?_, by decide⟩
  · have hge : t + 2 ≤ p * (t + 1) + d := by
      have hmul : 1 * (t + 1) ≤ p * (t + 1) := Nat.mul_le_mul_right (t + 1) hp
      omega
    omega
  · rw [polyReg_quotient_pathIdeal_pathGraph_of_eq_add ℚ (p := 0) (d := 2)
      (by decide : 1 ≤ 3) (by decide : 2 ≤ 3) rfl]
    decide
  · rw [polyReg_quotient_pathIdeal_pathGraph_of_eq_add ℚ (p := 1) (d := 0)
      (by decide : 1 ≤ 2) (by decide : 0 ≤ 2) rfl]
    decide

/-- At `n = 7, t = 2, s = 2` (`2 * t + 1 ≤ n`, `j = n - t - 1 = 4`), `pathIdealGamma 7 2 = 2` and
`pathIdealGamma 2 2 = 1`, while the inductive step evaluates `polyReg ((R / B_4).shiftObj 2) = 4`
and `polyReg (R / A_4) = 4`; substituting `pathIdealGamma 2 2` (i.e. `Γ(s, t)`) gives `3`,
violating both `polyReg ((R / B_4).shiftObj 2) ≤ Γ(s, t) + t * (s - 1)` and
`Γ(s, t) + t * (s - 1) = polyReg (R / A_4)`. -/
theorem witness_pathIdealGamma_seven_two_step :
    let hn : 2 ≤ 7 := by decide
    let u₁ : MvPolynomial (Fin 7) ℚ := SimpleGraph.pathSegmentMonomial ℚ hn ⟨1, by decide⟩
    have hu₁ : u₁ ∈ TauCeti.mvPolynomialGrade (Fin 7) ℚ 2 := by
      rw [show u₁ = MvPolynomial.monomial
          (SimpleGraph.pathSegmentExp hn ⟨1, by decide⟩) (1 : ℚ) from
          SimpleGraph.pathSegmentMonomial_eq_monomial ℚ hn ⟨1, by decide⟩]
      simpa [SimpleGraph.pathSegmentExp_degree] using
        TauCeti.monomial_mem_mvPolynomialGrade (Fin 7) ℚ
          (SimpleGraph.pathSegmentExp hn ⟨1, by decide⟩) (1 : ℚ)
    let A₃ := pathIdealAddSuffix ℚ hn 2 2
    let hA₃ := isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix ℚ hn 2 2
    let B₄ := A₃.colon {u₁}
    let hB₄ := hA₃.colon_singleton ⟨2, hu₁⟩
    let A₄ := pathIdealAddSuffix ℚ hn 2 1
    let hA₄ := isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix ℚ hn 2 1
    pathIdealGamma 7 2 = 2 ∧
      pathIdealGamma 2 2 = 1 ∧
      TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin 7) ℚ B₄ hB₄).shiftObj 2) = 4 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ A₄ hA₄) = 4 ∧
      TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin 7) ℚ B₄ hB₄).shiftObj 2) ≠
        ((pathIdealGamma 2 2 + 2 * ((2 : ℤ) - 1) : ℤ) : WithBot ℤ) ∧
      ¬ (TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin 7) ℚ B₄ hB₄).shiftObj 2) ≤
        ((pathIdealGamma 2 2 + 2 * ((2 : ℤ) - 1) : ℤ) : WithBot ℤ)) ∧
      ((pathIdealGamma 2 2 + 2 * ((2 : ℤ) - 1) : ℤ) : WithBot ℤ) ≠
        TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ A₄ hA₄) := by
  intro hn u₁ hu₁ A₃ hA₃ B₄ hB₄ A₄ hA₄
  let fPre : Fin (1 + 2) → Fin 7 := fun i ↦ ⟨i.1, by omega⟩
  let gSuf : Fin (7 - (1 + 2 + 1)) → Fin 7 := fun j ↦ ⟨1 + 2 + 1 + j.1, by omega⟩
  have hfPre : Function.Injective fPre := fun a b hab ↦
    Fin.ext (by simpa [fPre] using congrArg Fin.val hab)
  have hgSuf : Function.Injective gSuf := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [gSuf] at this; omega)
  let I₁ : Ideal (MvPolynomial (Fin 7) ℚ) :=
    Ideal.map (MvPolynomial.rename fPre).toRingHom
      ((SimpleGraph.pathGraph (1 + 2)).pathIdeal ℚ 2) ^ (2 - 1)
  let I₂ : Ideal (MvPolynomial (Fin 7) ℚ) :=
    Ideal.map (MvPolynomial.rename gSuf).toRingHom
      ((SimpleGraph.pathGraph (7 - (1 + 2 + 1))).pathIdeal ℚ 2)
  let vm : Fin 7 := ⟨1 + 2, by omega⟩
  let I₃ : Ideal (MvPolynomial (Fin 7) ℚ) := Ideal.span {MvPolynomial.X vm}
  have hI₁_mon : MvPolynomial.IsMonomialIdeal I₁ :=
    (isMonomialIdeal_map_rename
      (SimpleGraph.isMonomialIdeal_pathIdeal ℚ (SimpleGraph.pathGraph (1 + 2)) 2) fPre).pow
      (2 - 1)
  have hI₂_mon : MvPolynomial.IsMonomialIdeal I₂ :=
    isMonomialIdeal_map_rename
      (SimpleGraph.isMonomialIdeal_pathIdeal ℚ (SimpleGraph.pathGraph (7 - (1 + 2 + 1))) 2) gSuf
  have hI₃_mon : MvPolynomial.IsMonomialIdeal I₃ := by
    have h : I₃ = Ideal.span ((fun α : Fin 7 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
        {Finsupp.single vm 1}) := by
      dsimp [I₃]; congr 1; simp [MvPolynomial.X]
    exact h ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hsupp₁ : monomialIdealSupport I₁ ⊆ {w : Fin 7 | w.1 < 1 + 2} := by
    refine (monomialIdealSupport_pow_subset
      (isMonomialIdeal_map_rename
        (SimpleGraph.isMonomialIdeal_pathIdeal ℚ (SimpleGraph.pathGraph (1 + 2)) 2) fPre)
      (2 - 1)).trans ?_
    refine (monomialIdealSupport_map_rename_subset
      (SimpleGraph.isMonomialIdeal_pathIdeal ℚ (SimpleGraph.pathGraph (1 + 2)) 2) fPre).trans ?_
    rintro _ ⟨i, rfl⟩; exact i.2
  have hsupp₂ : monomialIdealSupport I₂ ⊆ {w : Fin 7 | 1 + 2 + 1 ≤ w.1} := by
    refine (monomialIdealSupport_map_rename_subset
      (SimpleGraph.isMonomialIdeal_pathIdeal ℚ (SimpleGraph.pathGraph (7 - (1 + 2 + 1))) 2)
      gSuf).trans ?_
    rintro _ ⟨j, rfl⟩; dsimp [gSuf]; omega
  have hsupp₃ : monomialIdealSupport I₃ ⊆ {vm} :=
    monomialIdealSupport_span_X_subset (V := Fin 7) (R := ℚ) vm
  have hdisj₁₂ : Disjoint (monomialIdealSupport I₁) (monomialIdealSupport I₂) := by
    rw [Set.disjoint_left]; intro w hw₁ hw₂
    have h₁ : w.1 < 1 + 2 := hsupp₁ hw₁
    have h₂ : 1 + 2 + 1 ≤ w.1 := hsupp₂ hw₂
    omega
  have hdisj₁₂₃ : Disjoint (monomialIdealSupport (I₁ ⊔ I₂)) (monomialIdealSupport I₃) := by
    rw [Set.disjoint_left]; intro w hw₁₂ hw₃
    have h₃ : w = vm := hsupp₃ hw₃
    subst h₃
    rcases monomialIdealSupport_sup_subset hI₁_mon hI₂_mon hw₁₂ with hw₁ | hw₂
    · have h₁ : vm.1 < 1 + 2 := hsupp₁ hw₁; dsimp [vm] at h₁; omega
    · have h₂ : 1 + 2 + 1 ≤ vm.1 := hsupp₂ hw₂; dsimp [vm] at h₂; omega
  have hcongr : ∀ {I J : Ideal (MvPolynomial (Fin 7) ℚ)}
      (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 7) ℚ))
      (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 7) ℚ)), I = J →
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ I hI) =
        TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ J hJ) := by
    intro I J hI hJ hij
    subst hij
    rfl
  have hg7 : pathIdealGamma 7 2 = 2 := by decide
  have hg2 : pathIdealGamma 2 2 = 1 := by decide
  have hg3 : pathIdealGamma (1 + 2) 2 = 1 := by decide
  have hgammaSuf : pathIdealGamma (7 - (1 + 2 + 1)) 2 = 1 := by decide
  have hI₁_eq : I₁ = Ideal.map (MvPolynomial.rename fPre).toRingHom
      ((SimpleGraph.pathGraph (1 + 2)).pathIdeal ℚ 2) := by
    dsimp [I₁]; exact pow_one _
  have hreg₁ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ I₁
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 7) ℚ hI₁_mon)) = (1 : ℤ) := by
    rw [hcongr _ (TauCeti.isHomogeneous_map_rename fPre
          (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph (1 + 2)) 2)) hI₁_eq,
      polyReg_quotientIdealObj_rename_of_injective hfPre
        ((SimpleGraph.pathGraph (1 + 2)).pathIdeal ℚ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ (SimpleGraph.pathGraph (1 + 2)) 2),
      polyReg_quotient_pathIdeal_pathGraph ℚ (by decide : 1 ≤ 2), hg3]
  have hreg₂ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ I₂
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 7) ℚ hI₂_mon)) = (1 : ℤ) := by
    rw [hcongr _ (TauCeti.isHomogeneous_map_rename gSuf
          (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ
            (SimpleGraph.pathGraph (7 - (1 + 2 + 1))) 2)) rfl,
      polyReg_quotientIdealObj_rename_of_injective hgSuf
        ((SimpleGraph.pathGraph (7 - (1 + 2 + 1))).pathIdeal ℚ 2)
        (isHomogeneous_mvPolynomialGrade_pathIdeal ℚ
          (SimpleGraph.pathGraph (7 - (1 + 2 + 1))) 2),
      polyReg_quotient_pathIdeal_pathGraph ℚ (by decide : 1 ≤ 2), hgammaSuf]
  have hreg₃ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ I₃
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 7) ℚ hI₃_mon)) = (0 : ℤ) := by
    let hI₃_hom : I₃.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 7) ℚ) :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 7) ℚ hI₃_mon
    have hXv : (MvPolynomial.X vm : MvPolynomial (Fin 7) ℚ) ∈
        TauCeti.mvPolynomialGrade (Fin 7) ℚ 1 :=
      TauCeti.X_mem_mvPolynomialGrade_one (Fin 7) ℚ vm
    have hX0 : (MvPolynomial.X vm : MvPolynomial (Fin 7) ℚ) ≠ 0 :=
      MvPolynomial.X_ne_zero vm
    have hI₃_bot : I₃ ≠ ⊥ := fun hb ↦
      hX0 ((Submodule.eq_bot_iff _).mp hb _ (Ideal.mem_span_singleton_self _))
    have hI₃_top : I₃ ≠ ⊤ := fun htop ↦ by
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp
        (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 7) ℚ) ∈ I₃)
      have hc := congrArg MvPolynomial.constantCoeff hg
      simp at hc
    have hadd := TauCeti.polyReg_quotientIdealObj_add_one hI₃_hom hI₃_bot hI₃_top
    rw [TauCeti.polyReg_ofIdealObj_span_singleton hXv hX0 hI₃_hom] at hadd
    cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ I₃ hI₃_hom) with
    | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
    | coe c =>
        rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
        exact WithBot.coe_eq_coe.mpr (by omega)
  have hB₄_eq : B₄ = I₁ ⊔ I₂ ⊔ I₃ :=
    colon_pathIdealAddSuffix_succ ℚ (n := 7) (t := 2) (s := 2) (m := 1)
      (by decide) hn (by decide) (by decide)
  have hregB₄_base : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ B₄ hB₄) = (2 : ℤ) := by
    rw [hcongr _ (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 7) ℚ
          ((hI₁_mon.sup hI₂_mon).sup hI₃_mon)) hB₄_eq,
      polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport (hI₁_mon.sup hI₂_mon)
        hI₃_mon hdisj₁₂₃,
      polyReg_quotientIdealObj_sup_of_disjoint_monomialIdealSupport hI₁_mon hI₂_mon hdisj₁₂,
      hreg₁, hreg₂, hreg₃]
    norm_num
  have : Module.Finite (MvPolynomial (Fin 7) ℚ)
      ((TauCeti.quotientIdealObj (Fin 7) ℚ B₄ hB₄).shiftObj 2) :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin 7) ℚ) (MvPolynomial (Fin 7) ℚ ⧸ B₄))
  have hregB₄ : TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin 7) ℚ B₄ hB₄).shiftObj 2) = 4 := by
    rw [TauCeti.polyReg_shiftObj, hregB₄_base]
    norm_num
  have hregA₄ : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 7) ℚ A₄ hA₄) = 4 := by
    rw [polyReg_quotient_pathIdealAddSuffix ℚ (by decide) hn (by decide) (by decide), hg7]
    norm_num
  have hrhs3 : ((pathIdealGamma 2 2 + 2 * ((2 : ℤ) - 1) : ℤ) : WithBot ℤ) = (3 : ℤ) := by
    rw [hg2]; norm_num
  refine ⟨hg7, hg2, hregB₄, hregA₄, ?_, ?_, ?_⟩
  · rw [hregB₄, hrhs3]; decide
  · rw [hregB₄, hrhs3]; decide
  · rw [hregA₄, hrhs3]; decide

end SectionThreeBoundaryChecks

end Papers.arxiv_2305_00670

end
