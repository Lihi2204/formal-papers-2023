module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12386.GeneralizedQuasiShuffleAssoc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Counterexamples and Worked Examples for Generalized Quasi-Shuffle Products

Formalization of the Section 3.1 counterexamples (documented in `README.md`,
`## Formalization Notes`) and worked Examples 3.12 and 3.13 from Masataka Satoh,
*Generalized quasi-shuffle products* (`arXiv:2303.12386v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsPaperDecomposable`, `isPaperDecomposable_iff`, `IsPaperAssocEq`, `IsPaperTailCancel`,
  `PaperLemmaL1Condition`: verbatim Section 3.1 predicates from `main.tex` (lines 581–584,
  687–693, and 921–931) and range-membership characterization of decomposability.
- `diaErratum2`, `diaErratum2_comm`, `diaErratum2_paperDecomposable`,
  `diaErratum2_head_mul_tail_ne`: Discrepancy 1 counterexample (`0 ⋄ 0 = 0·1 + 0·2` on
  `Fin 3`, `ℚ`) refuting `main.tex:587` ($F(\alpha \diamond \beta) R(\alpha \diamond \beta) =
  \alpha \diamond \beta$ for decomposable $\diamond$).
- `diaErratumNonComm`, `diaErratumNonComm_factorizable`, `diaErratumNonComm_paperDecomposable`,
  `diaErratumNonComm_paperAssocEq`, `diaErratumNonComm_paperTailCancel`,
  `diaErratumNonComm_not_assoc`: Discrepancy 2 counterexample showing Theorem 3.10
  (`main.tex:935-939`) fails for non-commutative $\diamond$ without right-side symmetry of the
  $l \ge 2$ cancellation identity.
- `diaErratumConst`, `diaErratumConst_comm`, `diaErratumConst_paperDecomposable`,
  `diaErratumConst_head_mul_tail`, `diaErratumConst_paperAssocEq`,
  `diaErratumConst_paperTailCancel`, `diaErratumConst_not_assoc`: Discrepancy 3
  counterexample (`a ⋄ a = 1` on `Bool`, `ℚ`) showing Theorems 3.10 and 3.11 fail when
  nonzero length-$0$ constants are allowed.
- `diaErratumL2Const`, `diaErratumL2Const_comm`, `diaErratumL2Const_paperDecomposable`,
  `diaErratumL2Const_paperLemmaL1`, `diaErratumL2Const_not_propP1`,
  `diaErratumL2Const_not_paperAssocEq`: Discrepancy 4 counterexample (`a ⋄ a = 1`,
  `a ⋄ b = -ab`, `b ⋄ b = -bb` on `Bool`, `ℚ`) showing Proposition 3.6 (`main.tex:762-768`) and
  Lemma 3.8 (`main.tex:811-827`) fail when nonzero length-$0$ constants are allowed.
- `not_paperHeadMulTail_of_paperDecomposable`,
  `not_genQuasiShuffle_assoc_of_paperAssoc_nonComm`,
  `not_genQuasiShuffle_assoc_of_paperAssoc_comm`,
  `not_paperPropP1_of_paperDecomposable`,
  `not_paperLemmaL2_of_paperDecomposable`: negated-universal disproof theorems under all standing
  hypotheses (`[CommRing R] [Algebra ℚ R]`) for Discrepancies 1–4.
- `diaEx3_lemmaL1Condition`, `diaEx3_not_iterTail_general_x`, `not_paperLemmaL1_general_x`:
  Discrepancy 5 counterexample (`diaEx3 ℚ` with $x = 2 \cdot \mathbf{1}$) showing Lemma 3.5(i)
  (`main.tex:681-685`) fails for general $x \in \mathcal{R}\langle L \rangle$ when $x$ remains
  inside $F(\cdots)$ (whereas `genQuasiShuffle_iterTail_word_iff` holds for basis words $w \in L^*$,
  and `genQuasiShuffle_iterTail_iff` holds for all $x \in \mathcal{R}\langle L \rangle$).
- `diaEx4_lemmaL1Condition`, `diaEx4_zero_one_tailOp_ne_pow`, `not_propP2_without_pos_diaLen`:
  Discrepancy 6 counterexample (`diaEx4 ℚ 0` at $(0, 1)$, where $0 \diamond 1 = 0$) showing
  Proposition 3.7 (`main.tex:791-796`) requires the $1 \le l(\alpha, \beta)$ guard for the
  exponent $k - 1$.
- `diaEx3`, `diaEx3_genQuasiShuffle_assoc`, `diaEx3_identities`: Example 3.12 on `Bool` over
  any `CommRing R`.
- `diaEx4`, `diaEx4_genQuasiShuffle_assoc`, `diaEx4_identities`, `diaEx4_assoc_examples`:
  Example 3.13 (integral shuffle product on `Fin 3` over any `CommRing R`).
- `diaMultiHeadLen2`, `diaMultiHeadLen2_comm`, `diaMultiHeadLen2_factorizable`,
  `diaMultiHeadLen2_assoc`, `diaMultiHeadLen2_genQuasiShuffle_assoc`: concrete non-monomial
  length-$2$ single-tail example (`a ⋄ a = ab + bb`, `a ⋄ b = -ab`, `b ⋄ b = -bb`) demonstrating
  sharpness of `IsFactorizableDia`.
- `diaNonCommAssoc`, `diaNonCommAssoc_factorizable`, `diaNonCommAssoc_not_comm`,
  `diaNonCommAssoc_assoc`, `diaNonCommAssoc_genQuasiShuffle_assoc`: concrete non-commutative
  associative witness (`L = Bool`, `R = ℚ`) lifting the right-zero semigroup $x \diamond_0 y = y$.
- `nonvacuity_repaired_genQuasiShuffle_assoc`: standing-hypothesis non-vacuity witness over
  `R = ℚ` (`[CommRing ℚ]`, `[Algebra ℚ ℚ]`) and `L = Bool` (`Fintype.card Bool = 2`) for both
  commutative (`diaEx3 ℚ`) and non-commutative (`diaNonCommAssoc`) associative generalized
  quasi-shuffle products.

## Source correspondence

- Section 3.1 decomposability & associativity predicates (`main.tex:581-587`, `687-693`,
  `921-931`): `IsPaperDecomposable`, `isPaperDecomposable_iff`, `IsPaperAssocEq`,
  `IsPaperTailCancel`, `PaperLemmaL1Condition`.
- Example 3.12 (`main.tex:1017-1062`): `diaEx3`, `diaEx3_assoc`,
  `diaEx3_genQuasiShuffle_assoc`, `diaEx3_identities`.
- Example 3.13 (`main.tex:1065-1101`): `diaEx4`, `diaEx4_assoc`,
  `diaEx4_genQuasiShuffle_assoc`, `diaEx4_identities`, `diaEx4_assoc_examples`.
-/

public section

namespace Papers.arxiv_2303_12386

/-! ### Section 1: Verbatim Section 3.1 Predicates and Source Counterexamples -/

section SourceCounterexamples

/-- Word length of a homogeneous-length element $x \in \mathcal{R}\langle L \rangle$: the maximum
word length in its support ($0$ if $x = 0$ or $x = c \cdot \mathbf{1}$). -/
noncomputable def supportMaxLen {R : Type*} [CommRing R] {L : Type*}
    (x : WordAlgebra R L) : ℕ := by
  classical
  exact x.coeff.support.sup fun w => w.toList.length

/-- Verbatim decomposability predicate: there exists a word $w$ such that whenever
$R(\alpha \diamond \beta) \notin \mathcal{R}L$, $w = R(\alpha \diamond \beta)$. -/
@[expose] def IsPaperDecomposable {R : Type*} [CommRing R] {L : Type*}
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) : Prop :=
  ∃ w : FreeMonoid L, ∀ a b : L,
    (∃ u ∈ (tailOp (diaSingle dia a b)).coeff.support, u.toList.length ≠ 1) →
    wordSingle w = tailOp (diaSingle dia a b)

/-- Verbatim three-letter associativity equation
$(F(\alpha \diamond \beta) \diamond \gamma) R(\alpha \diamond \beta) =
(\alpha \diamond F(\beta \diamond \gamma)) R(\beta \diamond \gamma)$. -/
@[expose] def IsPaperAssocEq {R : Type*} [CommRing R] {L : Type*}
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) : Prop :=
  ∀ a b c : L,
    diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c) *
      tailOp (diaSingle dia a b) =
    diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)) *
      tailOp (diaSingle dia b c)

/-- Verbatim one-sided $l(\alpha, \beta) \ge 2$ tail-cancellation condition using `supportMaxLen`
(applies also when $a \diamond b$ contains length-$0$ constants). -/
@[expose] def IsPaperTailCancel {R : Type*} [CommRing R] {L : Type*}
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) : Prop :=
  ∀ a b c : L, 2 ≤ supportMaxLen (diaSingle dia a b) →
    have : Nonempty L := ⟨a⟩
    diaSingle dia c (headLetter (tailOp (diaSingle dia a b))) =
      -(letterSingle c * headOp R L (tailOp (diaSingle dia a b)))

/-- Verbatim iterated tail-cancellation condition $\gamma \diamond F(R^{k'}(\alpha \diamond \beta))
= -\gamma F(R^{k'}(\alpha \diamond \beta))$ using `supportMaxLen`. -/
@[expose] def PaperLemmaL1Condition {R : Type*} [CommRing R] {L : Type*}
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) : Prop :=
  ∀ (a b c : L) (k' : ℕ),
    2 ≤ supportMaxLen (diaSingle dia a b) → 1 ≤ k' → k' < supportMaxLen (diaSingle dia a b) →
    have : Nonempty L := ⟨a⟩
    diaSingle dia c (headLetter (iterTailOp k' (diaSingle dia a b))) =
      -(letterSingle c * headOp R L (iterTailOp k' (diaSingle dia a b)))

private lemma mem_support_single_add' {R : Type*} [CommRing R] {L : Type*}
    {w w' : FreeMonoid L} {r : R} {f : WordAlgebra R L}
    (hnot : w ∉ f.coeff.support) (hw' : w' ∈ f.coeff.support) :
    w' ∈ (MonoidAlgebra.single w r + f).coeff.support := by
  classical
  have hne : w' ≠ w := fun h => hnot (h ▸ hw')
  rw [Finsupp.mem_support_iff] at hw' ⊢
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Ne.symm hne, hw']

private lemma self_mem_support_single_add' {R : Type*} [CommRing R] {L : Type*}
    {w : FreeMonoid L} {r : R} {f : WordAlgebra R L}
    (hnot : w ∉ f.coeff.support) (hr0 : r ≠ 0) :
    w ∈ (MonoidAlgebra.single w r + f).coeff.support := by
  classical
  rw [Finsupp.mem_support_iff] at hnot ⊢; push Not at hnot
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hnot, hr0]

private lemma len_one_of_mem_support_lettersToWordAlgebra
    {R : Type*} [CommRing R] {L : Type*} (v : L →₀ R) :
    ∀ u ∈ (lettersToWordAlgebra R L v).coeff.support, u.toList.length = 1 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ =>
    intro u hu
    rw [map_add, MonoidAlgebra.coeff_add] at hu
    rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_add hu) with hu₁ | hu₂
    · exact ih₁ u hu₁
    · exact ih₂ u hu₂
  | single a r =>
    intro u hu
    rw [lettersToWordAlgebra_single] at hu
    have hu' := Finset.mem_of_subset Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu'
    subst hu'
    simp

private lemma lettersToWordAlgebra_wordToLetterVec_of_len_one
    {R : Type*} [CommRing R] {L : Type*} (y : WordAlgebra R L)
    (hy : ∀ u ∈ y.coeff.support, u.toList.length = 1) :
    lettersToWordAlgebra R L (wordToLetterVec R L y) = y := by
  induction y using MonoidAlgebra.induction with
  | zero => simp
  | single_add u r y' hu hr0 ih =>
    have hu_len : u.toList.length = 1 := hy u (self_mem_support_single_add' hu hr0)
    have hy'_len : ∀ u' ∈ y'.coeff.support, u'.toList.length = 1 :=
      fun u' hu' => hy u' (mem_support_single_add' hu hu')
    rw [map_add, map_add, ih hy'_len]
    congr 1
    cases hlist : u.toList with
    | nil => simp [hlist] at hu_len
    | cons a tl =>
      cases tl with
      | nil =>
        have hu_eq : u = FreeMonoid.of a := by ext; simp [hlist]
        rw [hu_eq, ← mul_one r, ← MonoidAlgebra.smul_single']
        change lettersToWordAlgebra R L (wordToLetterVec R L (r • letterSingle a)) =
          r • letterSingle a
        rw [map_smul, wordToLetterVec_letterSingle, map_smul, lettersToWordAlgebra_single]
      | cons _ _ => simp [hlist] at hu_len

private lemma tailOp_mem_range_lettersToWordAlgebra_iff
    {R : Type*} [CommRing R] {L : Type*} (x : WordAlgebra R L) :
    tailOp x ∈ Set.range (lettersToWordAlgebra R L) ↔
      ∀ u ∈ (tailOp x).coeff.support, u.toList.length = 1 :=
  ⟨fun ⟨v, hv⟩ => hv ▸ len_one_of_mem_support_lettersToWordAlgebra v,
    fun h => ⟨wordToLetterVec R L (tailOp x),
      lettersToWordAlgebra_wordToLetterVec_of_len_one (tailOp x) h⟩⟩

/-- Equivalence between `IsPaperDecomposable dia` and the literal condition that
$R(a \diamond b)$ takes a constant word value whenever $R(a \diamond b) \notin \mathcal{R}L$
(`main.tex`, line 582). -/
theorem isPaperDecomposable_iff {R : Type*} [CommRing R] {L : Type*}
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    IsPaperDecomposable dia ↔
      ∃ w : FreeMonoid L, ∀ a b : L,
        tailOp (diaSingle dia a b) ∉ Set.range (lettersToWordAlgebra R L) →
        wordSingle w = tailOp (diaSingle dia a b) := by
  refine exists_congr fun w => forall₂_congr fun a b => ?_
  have hnot : (∃ u ∈ (tailOp (diaSingle dia a b)).coeff.support, u.toList.length ≠ 1) ↔
      tailOp (diaSingle dia a b) ∉ Set.range (lettersToWordAlgebra R L) := by
    rw [tailOp_mem_range_lettersToWordAlgebra_iff]
    push Not
    rfl
  rw [hnot]

private lemma supportMaxLen_zero {R : Type*} [CommRing R] {L : Type*} :
    supportMaxLen (0 : WordAlgebra R L) = 0 := by
  classical simp [supportMaxLen]

private lemma supportMaxLen_single_of_ne_zero {R : Type*} [CommRing R] {L : Type*}
    (w : FreeMonoid L) {c : R} (hc : c ≠ 0) :
    supportMaxLen (MonoidAlgebra.single w c) = w.toList.length := by
  classical simp [supportMaxLen, Finsupp.support_single, hc]

/-! #### Discrepancy 1 (`main.tex:587` & proof of Theorem 3.10, `main.tex:992-995`) -/

/-- Source discrepancy 1 counterexample (`L = Fin 3`, `R = ℚ`): `0 ⋄ 0 = 0·1 + 0·2` and `0`
elsewhere. -/
noncomputable def diaErratum2 : (Fin 3 →₀ ℚ) →ₗ[ℚ] (Fin 3 →₀ ℚ) →ₗ[ℚ] WordAlgebra ℚ (Fin 3) :=
  mkBilinearDia fun x y => match x, y with
    | 0, 0 =>
        wordSingle (FreeMonoid.of 0 * FreeMonoid.of 1) +
          wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)
    | _, _ => 0

@[simp] theorem diaErratum2_apply (a b : Fin 3) :
    diaSingle diaErratum2 a b = match a, b with
      | 0, 0 =>
          wordSingle (FreeMonoid.of 0 * FreeMonoid.of 1) +
            wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)
      | _, _ => 0 := by fin_cases a <;> fin_cases b <;> simp [diaErratum2]

theorem diaErratum2_comm : IsCommDia diaErratum2 := by
  intro a b; fin_cases a <;> fin_cases b <;> simp

private lemma diaErratum2_tail_zero_zero :
    tailOp (diaSingle diaErratum2 0 0) =
      wordSingle (FreeMonoid.of 1) + wordSingle (FreeMonoid.of 2) := by
  classical
  have hneq : (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1) ≠
      FreeMonoid.of 0 * FreeMonoid.of 2 := by
    intro h0; have := congrArg FreeMonoid.toList h0; simp at this
  have hneq12 : (FreeMonoid.of (1 : Fin 3) : FreeMonoid (Fin 3)) ≠ FreeMonoid.of 2 := by
    intro h0; have := congrArg FreeMonoid.toList h0; simp at this
  have hsupp : (diaSingle diaErratum2 0 0).coeff.support =
      {FreeMonoid.of 0 * FreeMonoid.of 1, FreeMonoid.of 0 * FreeMonoid.of 2} := by
    ext w
    simp only [diaErratum2_apply, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
      Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw; by_cases h1 : FreeMonoid.of 0 * FreeMonoid.of 1 = w
      · exact Or.inl h1.symm
      · by_cases h2 : FreeMonoid.of 0 * FreeMonoid.of 2 = w
        · exact Or.inr h2.symm
        · simp [h1, h2] at hw
    · rintro (rfl | rfl) <;>
        simp [Finsupp.single_eq_of_ne hneq, Finsupp.single_eq_of_ne hneq.symm]
  rw [tailOp_eq_sum_image, hsupp, Finset.image_insert, Finset.image_singleton,
    tailWord_of_mul, tailWord_of_mul, Finset.sum_pair hneq12]

theorem diaErratum2_paperDecomposable : IsPaperDecomposable diaErratum2 := by
  classical
  refine ⟨1, fun a b ⟨u, hu, hlen⟩ => ?_⟩
  exfalso
  fin_cases a <;> fin_cases b
  · rw [Fin.zero_eta, diaErratum2_tail_zero_zero] at hu
    have hu' := Finset.mem_of_subset
      (Finsupp.support_add.trans (Finset.union_subset_union
        Finsupp.support_single_subset Finsupp.support_single_subset)) hu
    simp only [Finset.mem_union, Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl <;> exact hlen rfl
  all_goals simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu

theorem diaErratum2_head_mul_tail_ne :
    headOp ℚ (Fin 3) (diaSingle diaErratum2 0 0) * tailOp (diaSingle diaErratum2 0 0) ≠
      diaSingle diaErratum2 0 0 := by
  classical
  intro h
  have hev := congrArg (fun x => x.coeff (FreeMonoid.of 0 * FreeMonoid.of 1)) h
  rw [diaErratum2_tail_zero_zero, diaErratum2_apply] at hev
  simp only [map_add, headOp_single, headWord_of_mul, add_mul, mul_add,
    MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_single, Finsupp.add_apply] at hev
  have hneq1 : (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 2) ≠
      FreeMonoid.of 0 * FreeMonoid.of 1 := by
    intro h0; have := congrArg FreeMonoid.toList h0; simp at this
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hneq1.symm] at hev
  norm_num at hev

/-! #### Discrepancy 2 (Theorem 3.10, non-commutative asymmetry) -/

/-- Source discrepancy 2 counterexample (`L = Bool` with `a = true`, `b = false`, `R = ℚ`):
`a ⋄ b = -ab`, `b ⋄ b = -bb`, and `a ⋄ a = b ⋄ a = 0`. -/
noncomputable def diaErratumNonComm :
    (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ) →ₗ[ℚ] WordAlgebra ℚ Bool :=
  mkBilinearDia fun x y => match x, y with
    | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
    | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false)
    | _, _ => 0

@[simp] theorem diaErratumNonComm_apply (a b : Bool) :
    diaSingle diaErratumNonComm a b = match a, b with
      | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
      | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false)
      | _, _ => 0 := by cases a <;> cases b <;> simp [diaErratumNonComm]

theorem diaErratumNonComm_factorizable : IsFactorizableDia diaErratumNonComm := by
  intro a b; cases a <;> cases b
  · simp only [diaErratumNonComm_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ) (FreeMonoid.of false * FreeMonoid.of false) (by simp)
  · exact ⟨0, 1, by simp⟩
  · simp only [diaErratumNonComm_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ) (FreeMonoid.of true * FreeMonoid.of false) (by simp)
  · exact ⟨0, 1, by simp⟩

private lemma diaErratumNonComm_tail (a b : Bool) :
    tailOp (diaSingle diaErratumNonComm a b) = match a, b with
      | true, false => letterSingle false
      | false, false => letterSingle false
      | _, _ => 0 := by
  have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
  cases a <;> cases b
  · have hw : diaSingle diaErratumNonComm false false =
        MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of false) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [hw, tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
  · simp
  · have hw : diaSingle diaErratumNonComm true false =
        MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [hw, tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
  · simp

theorem diaErratumNonComm_paperDecomposable : IsPaperDecomposable diaErratumNonComm := by
  classical
  refine ⟨1, fun a b ⟨u, hu, hlen⟩ => ?_⟩
  exfalso
  rw [diaErratumNonComm_tail] at hu
  cases a <;> cases b
  · have hu' := Finset.mem_of_subset Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu'; subst hu'; exact hlen rfl
  · simp at hu
  · have hu' := Finset.mem_of_subset Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu'; subst hu'; exact hlen rfl
  · simp at hu

theorem diaErratumNonComm_paperAssocEq : IsPaperAssocEq diaErratumNonComm := by
  intro a b c
  have hhead : ∀ x y : Bool, headOp ℚ Bool (diaSingle diaErratumNonComm x y) = match x, y with
      | true, false => -letterSingle true
      | false, false => -letterSingle false
      | _, _ => 0 := by
    intro x y; cases x <;> cases y <;> simp
  rw [hhead, hhead, diaErratumNonComm_tail, diaErratumNonComm_tail]
  cases a <;> cases b <;> cases c <;>
    simp [diaLetter_neg_left, diaLetter_neg_right, mul_assoc, MonoidAlgebra.single_mul_single]

theorem diaErratumNonComm_paperTailCancel : IsPaperTailCancel diaErratumNonComm := by
  intro a b c h2
  have htail : tailOp (diaSingle diaErratumNonComm a b) = letterSingle false := by
    rw [diaErratumNonComm_tail]
    cases a <;> cases b
    · rfl
    · rw [diaErratumNonComm_apply, supportMaxLen_zero] at h2; omega
    · rfl
    · rw [diaErratumNonComm_apply, supportMaxLen_zero] at h2; omega
  dsimp only
  rw [htail, headLetter_letterSingle, headOp_single, headWord_of]
  cases c <;> simp [MonoidAlgebra.single_mul_single]

theorem diaErratumNonComm_not_assoc :
    genQuasiShuffle diaErratumNonComm
      (genQuasiShuffle diaErratumNonComm (letterSingle true) (letterSingle false))
      (letterSingle true) ≠
    genQuasiShuffle diaErratumNonComm (letterSingle true)
      (genQuasiShuffle diaErratumNonComm (letterSingle false) (letterSingle true)) := by
  classical
  intro h
  have hev :=
    congrArg (fun x => x.coeff (FreeMonoid.of true * FreeMonoid.of true * FreeMonoid.of false)) h
  have hab : genQuasiShuffle diaErratumNonComm (letterSingle true) (letterSingle false) =
      wordSingle (FreeMonoid.of false * FreeMonoid.of true) := by
    rw [genQuasiShuffle_letterSingle_letterSingle]
    simp [MonoidAlgebra.single_mul_single]
  have hba : genQuasiShuffle diaErratumNonComm (letterSingle false) (letterSingle true) =
      wordSingle (FreeMonoid.of false * FreeMonoid.of true) +
        wordSingle (FreeMonoid.of true * FreeMonoid.of false) := by
    rw [genQuasiShuffle_letterSingle_letterSingle]
    simp [MonoidAlgebra.single_mul_single]
  rw [hab, hba, map_add, genQuasiShuffle_word_letter, genQuasiShuffle_letter_word,
    genQuasiShuffle_letter_word, genQuasiShuffle_letterSingle_letterSingle,
    genQuasiShuffle_letterSingle_letterSingle] at hev
  simp only [diaErratumNonComm_apply, add_zero, mul_add, neg_mul,
    MonoidAlgebra.single_mul_single, one_mul, mul_assoc,
    MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single] at hev
  simp [FreeMonoid.ext_iff] at hev

/-! #### Discrepancy 3 (Theorems 3.10 & 3.11: nonzero length-0 constant terms) -/

/-- Source discrepancy 3 counterexample (`L = Bool`, `R = ℚ`): `true ⋄ true = 1` and `0`
elsewhere. -/
noncomputable def diaErratumConst :
    (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ) →ₗ[ℚ] WordAlgebra ℚ Bool :=
  mkBilinearDia fun x y => match x, y with
    | true, true => 1
    | _, _ => 0

@[simp] theorem diaErratumConst_apply (a b : Bool) :
    diaSingle diaErratumConst a b = match a, b with
      | true, true => 1
      | _, _ => 0 := by cases a <;> cases b <;> simp [diaErratumConst]

theorem diaErratumConst_comm : IsCommDia diaErratumConst := by
  intro a b; cases a <;> cases b <;> simp

theorem diaErratumConst_paperDecomposable : IsPaperDecomposable diaErratumConst := by
  refine ⟨1, fun a b ⟨u, hu, _⟩ => ?_⟩
  cases a <;> cases b
  · simp at hu
  · simp at hu
  · simp at hu
  · rw [diaErratumConst_apply, MonoidAlgebra.one_def, tailOp_single_of_ne_zero _ one_ne_zero,
      tailWord_one]

theorem diaErratumConst_head_mul_tail (a b : Bool) :
    headOp ℚ Bool (diaSingle diaErratumConst a b) * tailOp (diaSingle diaErratumConst a b) =
      diaSingle diaErratumConst a b := by
  cases a <;> cases b
  · simp
  · simp
  · simp
  · rw [diaErratumConst_apply, MonoidAlgebra.one_def, headOp_mul_tailOp_single]

theorem diaErratumConst_paperAssocEq : IsPaperAssocEq diaErratumConst := by
  intro a b c
  cases a <;> cases b <;> cases c <;> simp

theorem diaErratumConst_paperTailCancel : IsPaperTailCancel diaErratumConst := by
  intro a b _ h2
  exfalso
  cases a <;> cases b
  · rw [diaErratumConst_apply, supportMaxLen_zero] at h2; omega
  · rw [diaErratumConst_apply, supportMaxLen_zero] at h2; omega
  · rw [diaErratumConst_apply, supportMaxLen_zero] at h2; omega
  · have hw : diaSingle diaErratumConst true true = MonoidAlgebra.single 1 1 := by
      rw [diaErratumConst_apply, MonoidAlgebra.one_def]
    rw [hw, supportMaxLen_single_of_ne_zero _ one_ne_zero] at h2; simp at h2

theorem diaErratumConst_not_assoc :
    genQuasiShuffle diaErratumConst
      (genQuasiShuffle diaErratumConst (letterSingle true) (letterSingle true))
      (letterSingle false) ≠
    genQuasiShuffle diaErratumConst (letterSingle true)
      (genQuasiShuffle diaErratumConst (letterSingle true) (letterSingle false)) := by
  classical
  intro h
  have hev := congrArg (fun x => x.coeff (FreeMonoid.of false)) h
  rw [genQuasiShuffle_letterSingle_letterSingle, genQuasiShuffle_letterSingle_letterSingle,
    diaErratumConst_apply, diaErratumConst_apply, add_zero] at hev
  simp only [map_add, LinearMap.add_apply, genQuasiShuffle_one_left,
    genQuasiShuffle_word_letter, genQuasiShuffle_letter_word,
    genQuasiShuffle_letterSingle_letterSingle, diaErratumConst_apply, add_zero,
    mul_add, one_mul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single] at hev
  simp [FreeMonoid.ext_iff] at hev

/-! #### Discrepancy 4 (Proposition 3.6 & Lemma 3.8: nonzero length-0 constant terms) -/

/-- Source discrepancy 4 counterexample (`L = Bool`, `R = ℚ`): `true ⋄ true = 1`, `true ⋄ false =
false ⋄ true = -ab`, `false ⋄ false = -bb`. -/
noncomputable def diaErratumL2Const :
    (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ) →ₗ[ℚ] WordAlgebra ℚ Bool :=
  mkBilinearDia fun x y => match x, y with
    | true, true => 1
    | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
    | false, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
    | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false)

@[simp] theorem diaErratumL2Const_apply (a b : Bool) :
    diaSingle diaErratumL2Const a b = match a, b with
      | true, true => 1
      | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
      | false, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
      | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false) := by
  cases a <;> cases b <;> simp [diaErratumL2Const]

theorem diaErratumL2Const_comm : IsCommDia diaErratumL2Const := by
  intro a b; cases a <;> cases b <;> simp

private lemma diaErratumL2Const_tail (a b : Bool) :
    tailOp (diaSingle diaErratumL2Const a b) = match a, b with
      | true, true => 1
      | _, _ => letterSingle false := by
  have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
  cases a <;> cases b
  · have hw : diaSingle diaErratumL2Const false false =
        MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of false) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [hw, tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
  · have hw : diaSingle diaErratumL2Const false true =
        MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [hw, tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
  · have hw : diaSingle diaErratumL2Const true false =
        MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [hw, tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
  · rw [diaErratumL2Const_apply, MonoidAlgebra.one_def, tailOp_single_of_ne_zero _ one_ne_zero,
      tailWord_one, wordSingle_def]

theorem diaErratumL2Const_paperDecomposable : IsPaperDecomposable diaErratumL2Const := by
  classical
  refine ⟨1, fun a b ⟨u, hu, hlen⟩ => ?_⟩
  rw [diaErratumL2Const_tail] at hu ⊢
  cases a <;> cases b
  · exfalso; have hu' := Finset.mem_of_subset Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu'; subst hu'; exact hlen rfl
  · exfalso; have hu' := Finset.mem_of_subset Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu'; subst hu'; exact hlen rfl
  · exfalso; have hu' := Finset.mem_of_subset Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu'; subst hu'; exact hlen rfl
  · rfl

theorem diaErratumL2Const_head_mul_tail (a b : Bool) :
    headOp ℚ Bool (diaSingle diaErratumL2Const a b) *
      tailOp (diaSingle diaErratumL2Const a b) = diaSingle diaErratumL2Const a b := by
  cases a <;> cases b
  · simp only [diaErratumL2Const_apply, wordSingle_def, ← MonoidAlgebra.single_neg,
      headOp_mul_tailOp_single]
  · simp only [diaErratumL2Const_apply, wordSingle_def, ← MonoidAlgebra.single_neg,
      headOp_mul_tailOp_single]
  · simp only [diaErratumL2Const_apply, wordSingle_def, ← MonoidAlgebra.single_neg,
      headOp_mul_tailOp_single]
  · simp only [diaErratumL2Const_apply, MonoidAlgebra.one_def, headOp_mul_tailOp_single]

theorem diaErratumL2Const_len_true_false :
    supportMaxLen (diaSingle diaErratumL2Const true false) = 2 := by
  have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
  have hw : diaSingle diaErratumL2Const true false =
      MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) := by
    simp [MonoidAlgebra.single_neg]
  rw [hw, supportMaxLen_single_of_ne_zero _ hm1]; simp

theorem diaErratumL2Const_paperLemmaL1 : PaperLemmaL1Condition diaErratumL2Const := by
  intro a b c k' h2 hk1 hklt
  have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
  have hle2 : supportMaxLen (diaSingle diaErratumL2Const a b) = 2 := by
    cases a <;> cases b
    · have hw : diaSingle diaErratumL2Const false false =
          MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of false) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [hw, supportMaxLen_single_of_ne_zero _ hm1]; simp
    · have hw : diaSingle diaErratumL2Const false true =
          MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [hw, supportMaxLen_single_of_ne_zero _ hm1]; simp
    · exact diaErratumL2Const_len_true_false
    · exfalso
      have hw : diaSingle diaErratumL2Const true true = MonoidAlgebra.single 1 1 := by
        rw [diaErratumL2Const_apply, MonoidAlgebra.one_def]
      rw [hw, supportMaxLen_single_of_ne_zero _ one_ne_zero] at h2; simp at h2
  rw [hle2] at hklt
  have hk1' : k' = 1 := by omega
  subst hk1'
  have hit : iterTailOp 1 (diaSingle diaErratumL2Const a b) = letterSingle false := by
    rw [iterTailOp_succ_steps, iterTailOp_zero_steps, diaErratumL2Const_tail]
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · exfalso
      have hw : diaSingle diaErratumL2Const true true = MonoidAlgebra.single 1 1 := by
        rw [diaErratumL2Const_apply, MonoidAlgebra.one_def]
      rw [hw, supportMaxLen_single_of_ne_zero _ one_ne_zero] at h2; simp at h2
  dsimp only
  rw [hit, headLetter_letterSingle, headOp_single, headWord_of]
  cases c <;> simp [MonoidAlgebra.single_mul_single]

/-- `diaErratumL2Const` also refutes the literal conclusion
$\gamma_1 \diamond \gamma_2 \in \mathcal{R}L \lor F(R(\alpha \diamond \beta)) =
F(R(\gamma_1 \diamond \gamma_2))$ when length-$0$ constants are permitted: at
$(\alpha, \beta) = (\mathrm{true}, \mathrm{false})$ and
$(\gamma_1, \gamma_2) = (\mathrm{true}, \mathrm{true})$, we have
$a \diamond a = \mathbf{1} \notin \mathbb{Q}L$ and
$F(R(a \diamond b)) = b \neq \mathbf{1} = F(R(a \diamond a))$. -/
theorem diaErratumL2Const_not_propP1 :
    ¬ (diaSingle diaErratumL2Const true true ∈ Set.range (lettersToWordAlgebra ℚ Bool) ∨
        headOp ℚ Bool (tailOp (diaSingle diaErratumL2Const true false)) =
          headOp ℚ Bool (tailOp (diaSingle diaErratumL2Const true true))) := by
  rintro (⟨v, hv⟩ | heq)
  · have hcoeff : ∀ u : Bool →₀ ℚ, (lettersToWordAlgebra ℚ Bool u).coeff 1 = 0 := by
      intro u
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | single d r =>
        have hsingle : lettersToWordAlgebra ℚ Bool (Finsupp.single d r) =
            MonoidAlgebra.single (FreeMonoid.of d) r := lettersToWordAlgebra_single d r
        rw [hsingle, MonoidAlgebra.coeff_single]
        have hne : (1 : FreeMonoid Bool) ≠ FreeMonoid.of d := fun h => by
          have := congrArg FreeMonoid.toList h; simp at this
        exact Finsupp.single_eq_of_ne hne
    have hv1 := hcoeff v
    rw [hv, diaErratumL2Const_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hv1
    exact one_ne_zero hv1
  · rw [diaErratumL2Const_tail, diaErratumL2Const_tail, headOp_single, headWord_of, headOp_one]
      at heq
    have hcoeff := congrArg (fun x : WordAlgebra ℚ Bool => x.coeff 1) heq
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hcoeff
    have hne : (1 : FreeMonoid Bool) ≠ FreeMonoid.of false := fun h => by
      have := congrArg FreeMonoid.toList h; simp at this
    rw [Finsupp.single_eq_of_ne hne] at hcoeff
    exact zero_ne_one hcoeff

theorem diaErratumL2Const_not_paperAssocEq : ¬ IsPaperAssocEq diaErratumL2Const := by
  intro h
  have hspec := h true true false
  have hhead2 : headOp ℚ Bool (diaSingle diaErratumL2Const true false) = -letterSingle true := by
    simp
  have htail1 : tailOp (diaSingle diaErratumL2Const true true) = 1 := diaErratumL2Const_tail _ _
  have htail2 : tailOp (diaSingle diaErratumL2Const true false) = letterSingle false :=
    diaErratumL2Const_tail _ _
  rw [hhead2, htail1, htail2] at hspec
  simp only [diaErratumL2Const_apply, headOp_one, diaLetter_one_left, zero_mul,
    diaLetter_neg_right, diaLetter_letterSingle, neg_mul, one_mul] at hspec
  have hev := congrArg (fun x => x.coeff (FreeMonoid.of false)) hspec
  simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_neg, MonoidAlgebra.coeff_single] at hev
  norm_num at hev

/-- Negated-universal disproof under all standing hypotheses (`[CommRing R] [Algebra ℚ R]`):
commutativity and `IsPaperDecomposable` do not imply
$F(\alpha \diamond \beta) R(\alpha \diamond \beta) = \alpha \diamond \beta$. -/
theorem not_paperHeadMulTail_of_paperDecomposable :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Type)
        (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L),
        IsCommDia dia → IsPaperDecomposable dia →
        ∀ a b : L,
          headOp R L (diaSingle dia a b) * tailOp (diaSingle dia a b) = diaSingle dia a b := by
  intro h
  exact diaErratum2_head_mul_tail_ne
    (h ℚ (Fin 3) diaErratum2 diaErratum2_comm diaErratum2_paperDecomposable 0 0)

/-- Negated-universal disproof under all standing hypotheses (`[CommRing R] [Algebra ℚ R]`):
for non-commutative factorizable $\diamond$, `IsPaperDecomposable`, `IsPaperAssocEq`, and
one-sided `IsPaperTailCancel` do not imply associativity of `genQuasiShuffle dia`. -/
theorem not_genQuasiShuffle_assoc_of_paperAssoc_nonComm :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Type)
        (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L),
        IsFactorizableDia dia → IsPaperDecomposable dia →
        IsPaperAssocEq dia → IsPaperTailCancel dia →
        ∀ x y z : WordAlgebra R L,
          genQuasiShuffle dia (genQuasiShuffle dia x y) z =
            genQuasiShuffle dia x (genQuasiShuffle dia y z) := by
  intro h
  exact diaErratumNonComm_not_assoc
    (h ℚ Bool diaErratumNonComm diaErratumNonComm_factorizable
      diaErratumNonComm_paperDecomposable diaErratumNonComm_paperAssocEq
      diaErratumNonComm_paperTailCancel
      (letterSingle true) (letterSingle false) (letterSingle true))

/-- Negated-universal disproof under all standing hypotheses (`[CommRing R] [Algebra ℚ R]`):
for commutative $\diamond$ allowing nonzero length-$0$ constants, `IsPaperDecomposable`,
$F(\alpha \diamond \beta) R(\alpha \diamond \beta) = \alpha \diamond \beta$, `IsPaperAssocEq`, and
`IsPaperTailCancel` do not imply associativity of `genQuasiShuffle dia`. -/
theorem not_genQuasiShuffle_assoc_of_paperAssoc_comm :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Type)
        (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L),
        IsCommDia dia → IsPaperDecomposable dia →
        (∀ a b : L,
          headOp R L (diaSingle dia a b) * tailOp (diaSingle dia a b) = diaSingle dia a b) →
        IsPaperAssocEq dia → IsPaperTailCancel dia →
        ∀ x y z : WordAlgebra R L,
          genQuasiShuffle dia (genQuasiShuffle dia x y) z =
            genQuasiShuffle dia x (genQuasiShuffle dia y z) := by
  intro h
  exact diaErratumConst_not_assoc
    (h ℚ Bool diaErratumConst diaErratumConst_comm
      diaErratumConst_paperDecomposable diaErratumConst_head_mul_tail
      diaErratumConst_paperAssocEq diaErratumConst_paperTailCancel
      (letterSingle true) (letterSingle true) (letterSingle false))

/-- Negated-universal disproof under all standing hypotheses (`[CommRing R] [Algebra ℚ R]`):
when nonzero length-$0$ constants are allowed, `IsCommDia`, `IsPaperDecomposable`,
`PaperLemmaL1Condition`, and $\gamma_1, \gamma_2 \in L \setminus F(R(\alpha \diamond \beta))$
do not imply that either $\gamma_1 \diamond \gamma_2 \in \mathcal{R}L$ or
$F(R(\alpha \diamond \beta)) = F(R(\gamma_1 \diamond \gamma_2))$. -/
theorem not_paperPropP1_of_paperDecomposable :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Type)
        (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L),
        IsCommDia dia → IsPaperDecomposable dia → PaperLemmaL1Condition dia →
        ∀ a b g₁ g₂ : L,
          2 ≤ supportMaxLen (diaSingle dia a b) →
          letterSingle g₁ ≠ headOp R L (tailOp (diaSingle dia a b)) →
          letterSingle g₂ ≠ headOp R L (tailOp (diaSingle dia a b)) →
          diaSingle dia g₁ g₂ ∈ Set.range (lettersToWordAlgebra R L) ∨
            headOp R L (tailOp (diaSingle dia a b)) =
              headOp R L (tailOp (diaSingle dia g₁ g₂)) := by
  intro h
  have hne : letterSingle (R := ℚ) true ≠
      headOp ℚ Bool (tailOp (diaSingle diaErratumL2Const true false)) := by
    rw [diaErratumL2Const_tail, headOp_single, headWord_of]
    intro heq
    have hcoeff := congrArg (fun x : WordAlgebra ℚ Bool => x.coeff (FreeMonoid.of true)) heq
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
    have htf : (FreeMonoid.of true : FreeMonoid Bool) ≠ FreeMonoid.of false := fun h' => by
      have := congrArg FreeMonoid.toList h'; simp at this
    rw [Finsupp.single_eq_of_ne htf] at hcoeff
    exact one_ne_zero hcoeff
  exact diaErratumL2Const_not_propP1
    (h ℚ Bool diaErratumL2Const diaErratumL2Const_comm diaErratumL2Const_paperDecomposable
      diaErratumL2Const_paperLemmaL1 true false true true
      (by rw [diaErratumL2Const_len_true_false]) hne hne)

/-- Negated-universal disproof under all standing hypotheses (`[CommRing R] [Algebra ℚ R]`):
for finite alphabets with $|L| \le 2$ when nonzero length-$0$ constants are allowed,
`IsCommDia`, `IsPaperDecomposable`, and both branches of the length-based condition do not imply
`IsPaperAssocEq`. -/
theorem not_paperLemmaL2_of_paperDecomposable :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Type) [Fintype L],
        Fintype.card L ≤ 2 →
        ∀ (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L),
          IsCommDia dia → IsPaperDecomposable dia →
          ((∀ u v : L, supportMaxLen (diaSingle dia u v) ≤ 1) →
            ∀ a b c : L,
              headOp R L (diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c)) =
                headOp R L (diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)))) →
          ((∃ x y : L, 2 ≤ supportMaxLen (diaSingle dia x y)) → PaperLemmaL1Condition dia) →
          IsPaperAssocEq dia := by
  intro h
  exact diaErratumL2Const_not_paperAssocEq
    (h ℚ Bool (by decide) diaErratumL2Const diaErratumL2Const_comm
      diaErratumL2Const_paperDecomposable
      (fun hle => by
        have h1 := hle true false
        rw [diaErratumL2Const_len_true_false] at h1
        omega)
      (fun _ => diaErratumL2Const_paperLemmaL1))

end SourceCounterexamples

/-! ### Section 2: Worked Examples 3.12, 3.13, and Multi-Head Single-Tail Sharpness -/

section WorkedExamples

/-- Commutative associative generalized quasi-shuffle map on `L = Bool` (`a = true`, `b = false`)
over any `CommRing R`: `a ⋄ a = -abb`, `a ⋄ b = b ⋄ a = -ab`, `b ⋄ b = -bb`. -/
noncomputable def diaEx3 (R : Type*) [CommRing R] :
    (Bool →₀ R) →ₗ[R] (Bool →₀ R) →ₗ[R] WordAlgebra R Bool :=
  mkBilinearDia fun x y => match x, y with
    | true, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false)
    | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
    | false, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
    | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false)

@[simp] theorem diaEx3_apply (R : Type*) [CommRing R] (a b : Bool) :
    diaSingle (diaEx3 R) a b = match a, b with
      | true, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false)
      | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
      | false, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
      | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false) := by
  cases a <;> cases b <;> simp [diaEx3]

theorem diaEx3_comm (R : Type*) [CommRing R] : IsCommDia (diaEx3 R) := by
  intro a b; cases a <;> cases b <;> simp

theorem diaEx3_factorizable (R : Type*) [CommRing R] : IsFactorizableDia (diaEx3 R) := by
  intro a b; cases a <;> cases b
  · simp only [diaEx3_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of false * FreeMonoid.of false) (by simp)
  · simp only [diaEx3_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of true * FreeMonoid.of false) (by simp)
  · simp only [diaEx3_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of true * FreeMonoid.of false) (by simp)
  · simp only [diaEx3_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R)
      (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false) (by simp)

private lemma iterTail_len2_neg {R : Type*} [CommRing R] [Nontrivial R] {L : Type*} [Nonempty L]
    {x : WordAlgebra R L} {d e : L} {k' : ℕ}
    (hx : x = MonoidAlgebra.single (FreeMonoid.of d * FreeMonoid.of e) (-1))
    (hk1 : 1 ≤ k') (hk2 : k' < 2) :
    headLetter (iterTailOp k' x) = e ∧ headOp R L (iterTailOp k' x) = letterSingle e := by
  have hm1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hk1' : k' = 1 := by omega
  subst hk1'
  have hit : iterTailOp 1 x = letterSingle e := by
    rw [hx, iterTailOp_succ_single_of_ne_zero 0 _ hm1]; simp
  rw [hit]; exact ⟨headLetter_letterSingle e, by simp⟩

/-- Example 3.12 (`diaEx3 R`) satisfies `LemmaL1Condition`. -/
theorem diaEx3_lemmaL1Condition (R : Type*) [CommRing R] :
    LemmaL1Condition (diaEx3 R) (diaEx3_factorizable R) := by
  intro a b c k' h2 hk1 hklt
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  · have hm1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hd_is_false :
        headLetter (iterTailOp k' (diaSingle (diaEx3 R) a b)) = false ∧
        headOp R Bool (iterTailOp k' (diaSingle (diaEx3 R) a b)) = letterSingle false := by
      have hlen2 : ∀ d e : Bool,
          diaSingle (diaEx3 R) a b =
            MonoidAlgebra.single (FreeMonoid.of d * FreeMonoid.of e) (-1) →
          headLetter (iterTailOp k' (diaSingle (diaEx3 R) a b)) = e ∧
          headOp R Bool (iterTailOp k' (diaSingle (diaEx3 R) a b)) = letterSingle e := by
        intro d e hw
        have hlen : diaLen (diaEx3 R) (diaEx3_factorizable R) a b = 2 := by
          rw [diaLen_eq_of_single (diaEx3_factorizable R) hm1 hw (by simp)]; simp
        exact iterTail_len2_neg hw hk1 (by omega)
      cases a <;> cases b
      · exact hlen2 false false (by simp [MonoidAlgebra.single_neg])
      · exact hlen2 true false (by simp [MonoidAlgebra.single_neg])
      · exact hlen2 true false (by simp [MonoidAlgebra.single_neg])
      · have hw : diaSingle (diaEx3 R) true true =
            MonoidAlgebra.single
              (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false) (-1) := by
          simp [diaEx3_apply, MonoidAlgebra.single_neg]
        have hlen : diaLen (diaEx3 R) (diaEx3_factorizable R) true true = 3 := by
          rw [diaLen_eq_of_single (diaEx3_factorizable R) hm1 hw (by simp)]; simp
        rcases (by omega : k' = 1 ∨ k' = 2) with rfl | rfl
        · have hit : iterTailOp 1 (diaSingle (diaEx3 R) true true) =
              wordSingle (FreeMonoid.of false * FreeMonoid.of false) := by
            rw [hw, iterTailOp_succ_single_of_ne_zero 0 _ hm1]
            simp [mul_assoc, tailWord_of_mul]
          rw [hit]; exact ⟨headLetter_single_of_mul false _ one_ne_zero, by simp⟩
        · have hit : iterTailOp 2 (diaSingle (diaEx3 R) true true) = letterSingle false := by
            rw [hw, iterTailOp_succ_single_of_ne_zero 1 _ hm1]
            simp [Function.iterate_succ_apply', mul_assoc, tailWord_of_mul]
          rw [hit]; exact ⟨headLetter_letterSingle false, by simp⟩
    dsimp only
    rw [hd_is_false.1, hd_is_false.2]
    cases c <;> simp [MonoidAlgebra.single_mul_single]

theorem diaEx3_assoc (R : Type*) [CommRing R] :
    IsAssocDia (diaEx3 R) (diaEx3_factorizable R) := by
  cases subsingleton_or_nontrivial R
  · refine isAssocDia_of_comm (diaEx3 R) (diaEx3_comm R) (diaEx3_factorizable R)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)
  · have hm1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hl1 := diaEx3_lemmaL1Condition R
    refine isAssocDia_of_comm (diaEx3 R) (diaEx3_comm R) (diaEx3_factorizable R) ?_
      (fun a b c h2 => by
        simpa only [iterTailOp_succ_steps, iterTailOp_zero_steps] using
          hl1 a b c 1 h2 le_rfl (by omega))
    intro a b c
    exact diaSingle_assoc_of_card_le_two (by decide) (diaEx3 R) (diaEx3_comm R)
      (diaEx3_factorizable R) a b c ⟨fun hle1 => by
        exfalso; have hw : diaSingle (diaEx3 R) false false =
            MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of false) (-1) := by
          simp [diaEx3_apply, MonoidAlgebra.single_neg]
        have hlen := hle1 false false
        rw [diaLen_eq_of_single (diaEx3_factorizable R) hm1 hw (by simp)] at hlen; simp at hlen,
      fun _ => hl1⟩

theorem diaEx3_genQuasiShuffle_assoc (R : Type*) [CommRing R] (x y z : WordAlgebra R Bool) :
    genQuasiShuffle (diaEx3 R) (genQuasiShuffle (diaEx3 R) x y) z =
      genQuasiShuffle (diaEx3 R) x (genQuasiShuffle (diaEx3 R) y z) :=
  genQuasiShuffle_assoc (diaEx3 R) (diaEx3_factorizable R) (diaEx3_assoc R) x y z

theorem diaEx3_identities (R : Type*) [CommRing R] :
    let a := letterSingle (R := R) true
    let b := letterSingle (R := R) false
    let sh := genQuasiShuffle (diaEx3 R)
    sh (sh a b) b = wordSingle (FreeMonoid.of false * FreeMonoid.of false * FreeMonoid.of true) ∧
    sh a (sh b b) = wordSingle (FreeMonoid.of false * FreeMonoid.of false * FreeMonoid.of true) ∧
    sh (sh a a) b =
      (2 : R) • wordSingle (FreeMonoid.of false * FreeMonoid.of true * FreeMonoid.of true) -
        wordSingle (FreeMonoid.of false * FreeMonoid.of true *
          FreeMonoid.of false * FreeMonoid.of false) ∧
    sh a (sh a b) =
      (2 : R) • wordSingle (FreeMonoid.of false * FreeMonoid.of true * FreeMonoid.of true) -
        wordSingle (FreeMonoid.of false * FreeMonoid.of true *
          FreeMonoid.of false * FreeMonoid.of false) := by
  dsimp only
  have hab : genQuasiShuffle (diaEx3 R) (letterSingle true) (letterSingle false) =
      wordSingle (FreeMonoid.of false * FreeMonoid.of true) := by
    rw [genQuasiShuffle_letterSingle_letterSingle]; simp [MonoidAlgebra.single_mul_single]
  have hbb : genQuasiShuffle (diaEx3 R) (letterSingle false) (letterSingle false) =
      wordSingle (FreeMonoid.of false * FreeMonoid.of false) := by
    rw [genQuasiShuffle_letterSingle_letterSingle]; simp [MonoidAlgebra.single_mul_single]
  have haa : genQuasiShuffle (diaEx3 R) (letterSingle true) (letterSingle true) =
      (2 : R) • wordSingle (FreeMonoid.of true * FreeMonoid.of true) -
        wordSingle (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false) := by
    rw [genQuasiShuffle_letterSingle_letterSingle]
    simp [MonoidAlgebra.single_mul_single, two_smul]; abel
  have haab : genQuasiShuffle (diaEx3 R)
      (wordSingle (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false))
      (letterSingle false) =
      wordSingle (FreeMonoid.of false * FreeMonoid.of true *
        FreeMonoid.of false * FreeMonoid.of false) := by
    have h1 : wordSingle (R := R) (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false) =
        letterSingle true * (letterSingle false * letterSingle false) := by
      simp [MonoidAlgebra.single_mul_single, mul_assoc]
    have h1' :
        genQuasiShuffle (diaEx3 R) (letterSingle true * (letterSingle false * letterSingle false))
          (letterSingle false) =
        genQuasiShuffle (diaEx3 R) (letterSingle true * (letterSingle false * letterSingle false))
          (letterSingle false * 1) := by rw [mul_one]
    have h2 : genQuasiShuffle (diaEx3 R) (letterSingle false * letterSingle false)
        (letterSingle false) =
        genQuasiShuffle (diaEx3 R) (letterSingle false * letterSingle false)
          (letterSingle false * 1) := by rw [mul_one]
    rw [h1, h1', genQuasiShuffle_letterSingle_mul, genQuasiShuffle_one_right, mul_one, h2,
      genQuasiShuffle_letterSingle_mul, genQuasiShuffle_one_right, mul_one,
      genQuasiShuffle_letterSingle_letterSingle]
    simp [neg_mul, MonoidAlgebra.single_mul_single, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hab, genQuasiShuffle_word_letter, genQuasiShuffle_letterSingle_letterSingle]
    simp [neg_mul, MonoidAlgebra.single_mul_single, mul_assoc]
  · rw [hbb, genQuasiShuffle_letter_word, genQuasiShuffle_letterSingle_letterSingle]
    simp [neg_mul, MonoidAlgebra.single_mul_single, mul_assoc]
  · rw [haa, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      genQuasiShuffle_word_letter, genQuasiShuffle_letterSingle_letterSingle, haab]
    simp [neg_mul, MonoidAlgebra.single_mul_single, mul_assoc, two_smul, sub_eq_add_neg]
  · rw [hab, genQuasiShuffle_letter_word, genQuasiShuffle_letterSingle_letterSingle]
    simp [neg_mul, MonoidAlgebra.single_mul_single, mul_assoc, mul_add, two_smul, sub_eq_add_neg]

/-- Integral shuffle product map on `L = Fin 3` (`a = 0`, `b = 1`, `c = 2`) over any `CommRing R`
with parameter $\hbar \in R$. -/
noncomputable def diaEx4 {R : Type*} [CommRing R] (hbar : R) :
    (Fin 3 →₀ R) →ₗ[R] (Fin 3 →₀ R) →ₗ[R] WordAlgebra R (Fin 3) :=
  mkBilinearDia fun x y => match x, y with
    | 0, 0 => hbar • letterSingle 0
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -wordSingle (FreeMonoid.of 1 * FreeMonoid.of 2)
    | 0, 2 => -wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)
    | 2, 0 => -wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)
    | 1, 2 => -wordSingle (FreeMonoid.of 1 * FreeMonoid.of 2)
    | 2, 1 => -wordSingle (FreeMonoid.of 1 * FreeMonoid.of 2)
    | 2, 2 => -wordSingle (FreeMonoid.of 2 * FreeMonoid.of 2)

@[simp] theorem diaEx4_apply {R : Type*} [CommRing R] (hbar : R) (a b : Fin 3) :
    diaSingle (diaEx4 hbar) a b = match a, b with
      | 0, 0 => hbar • letterSingle 0
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -wordSingle (FreeMonoid.of 1 * FreeMonoid.of 2)
      | 0, 2 => -wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)
      | 2, 0 => -wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)
      | 1, 2 => -wordSingle (FreeMonoid.of 1 * FreeMonoid.of 2)
      | 2, 1 => -wordSingle (FreeMonoid.of 1 * FreeMonoid.of 2)
      | 2, 2 => -wordSingle (FreeMonoid.of 2 * FreeMonoid.of 2) := by
  fin_cases a <;> fin_cases b <;> simp [diaEx4]

theorem diaEx4_comm {R : Type*} [CommRing R] (hbar : R) : IsCommDia (diaEx4 hbar) := by
  intro a b; fin_cases a <;> fin_cases b <;> simp

theorem diaEx4_factorizable {R : Type*} [CommRing R] (hbar : R) :
    IsFactorizableDia (diaEx4 hbar) := by
  intro a b; fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, diaEx4_apply, MonoidAlgebra.smul_single', mul_one]
    exact exists_factor_of_single_pos hbar (FreeMonoid.of (0 : Fin 3)) (by simp)
  · exact ⟨0, 1, by simp [Fin.zero_eta, Fin.mk_one]⟩
  · simp only [Fin.zero_eta, Fin.reduceFinMk, diaEx4_apply, wordSingle_def,
      ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 2)
      (by simp)
  · exact ⟨0, 1, by simp [Fin.zero_eta, Fin.mk_one]⟩
  · simp only [Fin.mk_one, diaEx4_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of (1 : Fin 3) * FreeMonoid.of 2)
      (by simp)
  · simp only [Fin.mk_one, Fin.reduceFinMk, diaEx4_apply, wordSingle_def,
      ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of (1 : Fin 3) * FreeMonoid.of 2)
      (by simp)
  · simp only [Fin.zero_eta, Fin.reduceFinMk, diaEx4_apply, wordSingle_def,
      ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 2)
      (by simp)
  · simp only [Fin.mk_one, Fin.reduceFinMk, diaEx4_apply, wordSingle_def,
      ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of (1 : Fin 3) * FreeMonoid.of 2)
      (by simp)
  · simp only [Fin.reduceFinMk, diaEx4_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : R) (FreeMonoid.of (2 : Fin 3) * FreeMonoid.of 2)
      (by simp)

theorem diaEx4_assoc {R : Type*} [CommRing R] (hbar : R) :
    IsAssocDia (diaEx4 hbar) (diaEx4_factorizable hbar) := by
  cases subsingleton_or_nontrivial R
  · refine isAssocDia_of_comm (diaEx4 hbar) (diaEx4_comm hbar) (diaEx4_factorizable hbar)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)
  · refine isAssocDia_of_comm (diaEx4 hbar) (diaEx4_comm hbar) (diaEx4_factorizable hbar) ?_ ?_
    · intro a b c
      have hm1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hneg1 : ∀ w : FreeMonoid (Fin 3),
          -wordSingle (R := R) w = MonoidAlgebra.single w (-1) := fun w =>
        (MonoidAlgebra.single_neg w (1 : R)).symm
      have hlen1L : ∀ (d e : Fin 3) (r : R),
          diaLetter (diaEx4 hbar) (headOp R (Fin 3) (r • letterSingle d)) (letterSingle e) *
            tailOp (r • letterSingle d) = r • diaSingle (diaEx4 hbar) d e := by
        intro d e r; by_cases hr : r = 0
        · simp [hr]
        · have hr1 : r * 1 ≠ 0 := by simpa using hr
          have hhead : headOp R (Fin 3) (r • letterSingle d) = r • letterSingle d := by
            rw [MonoidAlgebra.smul_single', headOp_single, headWord_of]
          have htail : tailOp (r • letterSingle (R := R) d) = 1 := by
            rw [MonoidAlgebra.smul_single', tailOp_single_of_ne_zero _ hr1, tailWord_of]; rfl
          rw [hhead, htail, mul_one, diaLetter_smul_left, diaLetter_letterSingle]
      have hlen1R : ∀ (d e : Fin 3) (r : R),
          diaLetter (diaEx4 hbar) (letterSingle d) (headOp R (Fin 3) (r • letterSingle e)) *
            tailOp (r • letterSingle e) = r • diaSingle (diaEx4 hbar) d e := by
        intro d e r; by_cases hr : r = 0
        · simp [hr]
        · have hr1 : r * 1 ≠ 0 := by simpa using hr
          have hhead : headOp R (Fin 3) (r • letterSingle e) = r • letterSingle e := by
            rw [MonoidAlgebra.smul_single', headOp_single, headWord_of]
          have htail : tailOp (r • letterSingle (R := R) e) = 1 := by
            rw [MonoidAlgebra.smul_single', tailOp_single_of_ne_zero _ hr1, tailWord_of]; rfl
          rw [hhead, htail, mul_one, diaLetter_smul_right, diaLetter_letterSingle]
      have hlen2L : ∀ d e f : Fin 3,
          diaLetter (diaEx4 hbar)
            (headOp R (Fin 3) (-wordSingle (FreeMonoid.of d * FreeMonoid.of e)))
            (letterSingle f) * tailOp (-wordSingle (FreeMonoid.of d * FreeMonoid.of e)) =
          -(diaSingle (diaEx4 hbar) d f * letterSingle e) := by
        intro d e f
        rw [hneg1, headOp_single, headWord_of_mul, tailOp_single_of_ne_zero _ hm1,
          tailWord_of_mul, MonoidAlgebra.single_neg]
        change diaLetter (diaEx4 hbar) (-letterSingle d) (letterSingle f) *
          wordSingle (FreeMonoid.of e) = -(diaSingle (diaEx4 hbar) d f * letterSingle e)
        rw [diaLetter_neg_left, diaLetter_letterSingle, neg_mul]
      have hlen2R : ∀ d e f : Fin 3,
          diaLetter (diaEx4 hbar) (letterSingle d)
            (headOp R (Fin 3) (-wordSingle (FreeMonoid.of e * FreeMonoid.of f))) *
            tailOp (-wordSingle (FreeMonoid.of e * FreeMonoid.of f)) =
          -(diaSingle (diaEx4 hbar) d e * letterSingle f) := by
        intro d e f
        rw [hneg1, headOp_single, headWord_of_mul, tailOp_single_of_ne_zero _ hm1,
          tailWord_of_mul, MonoidAlgebra.single_neg]
        change diaLetter (diaEx4 hbar) (letterSingle d) (-letterSingle e) *
          wordSingle (FreeMonoid.of f) = -(diaSingle (diaEx4 hbar) d e * letterSingle f)
        rw [diaLetter_neg_right, diaLetter_letterSingle, neg_mul]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, diaEx4_apply,
          hlen1L, hlen1R, hlen2L, hlen2R, map_zero, diaLetter_zero_left, diaLetter_zero_right,
          tailOp_zero, zero_mul, mul_zero, one_mul, smul_zero, neg_zero, smul_neg,
          smul_mul_assoc, MonoidAlgebra.single_mul_single]
    · intro a b c h2
      dsimp only
      have hm1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hstep : ∀ (x y d : Fin 3),
          diaSingle (diaEx4 hbar) x y =
            MonoidAlgebra.single (FreeMonoid.of d * FreeMonoid.of 2) (-1) →
          tailOp (diaSingle (diaEx4 hbar) x y) = letterSingle 2 := by
        intro x y d hxy
        rw [hxy, tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
      have htail : tailOp (diaSingle (diaEx4 hbar) a b) = letterSingle 2 := by
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h2 ⊢
        · have hlen0 : diaLen (diaEx4 hbar) (diaEx4_factorizable hbar) 0 0 ≤ 1 := by
            by_cases hh : hbar = 0
            · rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable hbar) (by simp [hh])]; omega
            · have h00 : diaSingle (diaEx4 hbar) 0 0 =
                  MonoidAlgebra.single (FreeMonoid.of 0) hbar := by
                rw [diaEx4_apply, MonoidAlgebra.smul_single', mul_one]
              rw [diaLen_eq_of_single (diaEx4_factorizable hbar) hh h00 (by simp)]; simp
          omega
        · rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable hbar) (by simp)] at h2; omega
        · exact hstep 0 2 0 (by simp [MonoidAlgebra.single_neg])
        · rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable hbar) (by simp)] at h2; omega
        · exact hstep 1 1 1 (by simp [MonoidAlgebra.single_neg])
        · exact hstep 1 2 1 (by simp [MonoidAlgebra.single_neg])
        · exact hstep 2 0 0 (by simp [MonoidAlgebra.single_neg])
        · exact hstep 2 1 1 (by simp [MonoidAlgebra.single_neg])
        · exact hstep 2 2 2 (by simp [MonoidAlgebra.single_neg])
      rw [htail, headLetter_letterSingle, headOp_single, headWord_of]
      fin_cases c <;> simp [MonoidAlgebra.single_mul_single]

theorem diaEx4_genQuasiShuffle_assoc {R : Type*} [CommRing R] (hbar : R)
    (x y z : WordAlgebra R (Fin 3)) :
    genQuasiShuffle (diaEx4 hbar) (genQuasiShuffle (diaEx4 hbar) x y) z =
      genQuasiShuffle (diaEx4 hbar) x (genQuasiShuffle (diaEx4 hbar) y z) :=
  genQuasiShuffle_assoc (diaEx4 hbar) (diaEx4_factorizable hbar) (diaEx4_assoc hbar) x y z

theorem diaEx4_identities {R : Type*} [CommRing R] (hbar : R) :
    let a := letterSingle (R := R) (0 : Fin 3)
    let b := letterSingle (R := R) (1 : Fin 3)
    let c := letterSingle (R := R) (2 : Fin 3)
    let sh := genQuasiShuffle (diaEx4 hbar)
    sh (sh a b) c =
      wordSingle (FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1) +
        wordSingle (FreeMonoid.of 2 * FreeMonoid.of 1 * FreeMonoid.of 0) ∧
    sh a (sh b c) =
      wordSingle (FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1) +
        wordSingle (FreeMonoid.of 2 * FreeMonoid.of 1 * FreeMonoid.of 0) := by
  dsimp only
  have hab : genQuasiShuffle (diaEx4 hbar) (letterSingle 0) (letterSingle 1) =
      wordSingle (FreeMonoid.of 0 * FreeMonoid.of 1) +
        wordSingle (FreeMonoid.of 1 * FreeMonoid.of 0) := by
    rw [genQuasiShuffle_letterSingle_letterSingle]; simp [MonoidAlgebra.single_mul_single]
  have hbc : genQuasiShuffle (diaEx4 hbar) (letterSingle 1) (letterSingle 2) =
      wordSingle (FreeMonoid.of 2 * FreeMonoid.of 1) := by
    rw [genQuasiShuffle_letterSingle_letterSingle]; simp [MonoidAlgebra.single_mul_single]
  refine ⟨?_, ?_⟩
  · rw [hab, map_add, LinearMap.add_apply, genQuasiShuffle_word_letter, genQuasiShuffle_word_letter]
    simp only [genQuasiShuffle_letterSingle_letterSingle]
    simp [diaEx4_apply, neg_mul, MonoidAlgebra.single_mul_single, mul_assoc]
  · rw [hbc, genQuasiShuffle_letter_word]
    simp only [genQuasiShuffle_letterSingle_letterSingle]
    simp [diaEx4_apply, neg_mul, MonoidAlgebra.single_mul_single, mul_assoc, mul_add]

/-- Intermediate three-letter associativity equations from Example 3.13 (`main.tex:1080-1084`):
$(F(a \diamond c) \diamond b) R(a \diamond c) = 0 = (a \diamond F(c \diamond b)) R(c \diamond b)$
and $(F(a \diamond a) \diamond c) R(a \diamond a) = -\hbar ac =
(a \diamond F(a \diamond c)) R(a \diamond c)$. -/
theorem diaEx4_assoc_examples {R : Type*} [CommRing R] (hbar : R) :
    diaLetter (diaEx4 hbar) (headOp R (Fin 3) (diaSingle (diaEx4 hbar) 0 2)) (letterSingle 1) *
      tailOp (diaSingle (diaEx4 hbar) 0 2) = 0 ∧
    diaLetter (diaEx4 hbar) (letterSingle 0) (headOp R (Fin 3) (diaSingle (diaEx4 hbar) 2 1)) *
      tailOp (diaSingle (diaEx4 hbar) 2 1) = 0 ∧
    diaLetter (diaEx4 hbar) (headOp R (Fin 3) (diaSingle (diaEx4 hbar) 0 0)) (letterSingle 2) *
      tailOp (diaSingle (diaEx4 hbar) 0 0) =
      -(hbar • wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)) ∧
    diaLetter (diaEx4 hbar) (letterSingle 0) (headOp R (Fin 3) (diaSingle (diaEx4 hbar) 0 2)) *
      tailOp (diaSingle (diaEx4 hbar) 0 2) =
      -(hbar • wordSingle (FreeMonoid.of 0 * FreeMonoid.of 2)) := by
  cases subsingleton_or_nontrivial R
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext w <;> exact Subsingleton.elim _ _
  · have hm1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hneg1 : ∀ w : FreeMonoid (Fin 3),
        -wordSingle (R := R) w = MonoidAlgebra.single w (-1) := fun w =>
      (MonoidAlgebra.single_neg w (1 : R)).symm
    have hlen1L : ∀ (d e : Fin 3) (r : R),
        diaLetter (diaEx4 hbar) (headOp R (Fin 3) (r • letterSingle d)) (letterSingle e) *
          tailOp (r • letterSingle d) = r • diaSingle (diaEx4 hbar) d e := by
      intro d e r; by_cases hr : r = 0
      · simp [hr]
      · have hr1 : r * 1 ≠ 0 := by simpa using hr
        have hhead : headOp R (Fin 3) (r • letterSingle d) = r • letterSingle d := by
          rw [MonoidAlgebra.smul_single', headOp_single, headWord_of]
        have htail : tailOp (r • letterSingle (R := R) d) = 1 := by
          rw [MonoidAlgebra.smul_single', tailOp_single_of_ne_zero _ hr1, tailWord_of]; rfl
        rw [hhead, htail, mul_one, diaLetter_smul_left, diaLetter_letterSingle]
    have hlen2L : ∀ d e f : Fin 3,
        diaLetter (diaEx4 hbar)
          (headOp R (Fin 3) (-wordSingle (FreeMonoid.of d * FreeMonoid.of e)))
          (letterSingle f) * tailOp (-wordSingle (FreeMonoid.of d * FreeMonoid.of e)) =
        -(diaSingle (diaEx4 hbar) d f * letterSingle e) := by
      intro d e f
      rw [hneg1, headOp_single, headWord_of_mul, tailOp_single_of_ne_zero _ hm1,
        tailWord_of_mul, MonoidAlgebra.single_neg]
      change diaLetter (diaEx4 hbar) (-letterSingle d) (letterSingle f) *
        wordSingle (FreeMonoid.of e) = -(diaSingle (diaEx4 hbar) d f * letterSingle e)
      rw [diaLetter_neg_left, diaLetter_letterSingle, neg_mul]
    have hlen2R : ∀ d e f : Fin 3,
        diaLetter (diaEx4 hbar) (letterSingle d)
          (headOp R (Fin 3) (-wordSingle (FreeMonoid.of e * FreeMonoid.of f))) *
          tailOp (-wordSingle (FreeMonoid.of e * FreeMonoid.of f)) =
        -(diaSingle (diaEx4 hbar) d e * letterSingle f) := by
      intro d e f
      rw [hneg1, headOp_single, headWord_of_mul, tailOp_single_of_ne_zero _ hm1,
        tailWord_of_mul, MonoidAlgebra.single_neg]
      change diaLetter (diaEx4 hbar) (letterSingle d) (-letterSingle e) *
        wordSingle (FreeMonoid.of f) = -(diaSingle (diaEx4 hbar) d e * letterSingle f)
      rw [diaLetter_neg_right, diaLetter_letterSingle, neg_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [diaEx4_apply]; dsimp only
      rw [hlen2L 0 2 1, diaEx4_apply]; simp
    · rw [diaEx4_apply]; dsimp only
      rw [hlen2R 0 1 2, diaEx4_apply]; simp
    · rw [diaEx4_apply]; dsimp only
      rw [hlen1L 0 2 hbar, diaEx4_apply]; simp [smul_neg]
    · rw [diaEx4_apply]; dsimp only
      rw [hlen2R 0 0 2, diaEx4_apply]
      simp [MonoidAlgebra.single_mul_single]

/-- Non-monomial single-tail length-$2$ example on `L = Bool`, `R = ℚ`:
`a ⋄ a = ab + bb = (a + b)b`, `a ⋄ b = b ⋄ a = -ab`, `b ⋄ b = -bb`. -/
noncomputable def diaMultiHeadLen2 :
    (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ) →ₗ[ℚ] WordAlgebra ℚ Bool :=
  mkBilinearDia fun x y => match x, y with
    | true, true =>
        wordSingle (FreeMonoid.of true * FreeMonoid.of false) +
          wordSingle (FreeMonoid.of false * FreeMonoid.of false)
    | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
    | false, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
    | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false)

@[simp] theorem diaMultiHeadLen2_apply (a b : Bool) :
    diaSingle diaMultiHeadLen2 a b = match a, b with
      | true, true =>
          wordSingle (FreeMonoid.of true * FreeMonoid.of false) +
            wordSingle (FreeMonoid.of false * FreeMonoid.of false)
      | true, false => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
      | false, true => -wordSingle (FreeMonoid.of true * FreeMonoid.of false)
      | false, false => -wordSingle (FreeMonoid.of false * FreeMonoid.of false) := by
  cases a <;> cases b <;> simp [diaMultiHeadLen2]

theorem diaMultiHeadLen2_comm : IsCommDia diaMultiHeadLen2 := by
  intro a b; cases a <;> cases b <;> simp

theorem diaMultiHeadLen2_factorizable : IsFactorizableDia diaMultiHeadLen2 := by
  intro a b; cases a <;> cases b
  · simp only [diaMultiHeadLen2_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ) (FreeMonoid.of false * FreeMonoid.of false) (by simp)
  · simp only [diaMultiHeadLen2_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ) (FreeMonoid.of true * FreeMonoid.of false) (by simp)
  · simp only [diaMultiHeadLen2_apply, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ) (FreeMonoid.of true * FreeMonoid.of false) (by simp)
  · refine ⟨Finsupp.single true 1 + Finsupp.single false 1, FreeMonoid.of false, ?_⟩
    rw [diaMultiHeadLen2_apply, map_add, add_mul, lettersToWordAlgebra_single,
      lettersToWordAlgebra_single]
    simp [MonoidAlgebra.single_mul_single]

theorem diaMultiHeadLen2_assoc :
    IsAssocDia diaMultiHeadLen2 diaMultiHeadLen2_factorizable := by
  have hlen : ∀ a b : Bool, diaLen diaMultiHeadLen2 diaMultiHeadLen2_factorizable a b = 2 := by
    intro a b
    have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
    cases a <;> cases b
    · have hw : diaSingle diaMultiHeadLen2 false false =
          MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of false) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [diaLen_eq_of_single diaMultiHeadLen2_factorizable hm1 hw (by simp)]; simp
    · have hw : diaSingle diaMultiHeadLen2 false true =
          MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [diaLen_eq_of_single diaMultiHeadLen2_factorizable hm1 hw (by simp)]; simp
    · have hw : diaSingle diaMultiHeadLen2 true false =
          MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [diaLen_eq_of_single diaMultiHeadLen2_factorizable hm1 hw (by simp)]; simp
    · have hv : (Finsupp.single true (1 : ℚ) + Finsupp.single false 1) ≠ 0 := by
        intro h0
        have := congrArg (fun f : Bool →₀ ℚ => f true) h0
        simp at this
      have hw : diaSingle diaMultiHeadLen2 true true =
          lettersToWordAlgebra ℚ Bool (Finsupp.single true 1 + Finsupp.single false 1) *
            wordSingle (FreeMonoid.of false) := by
        rw [diaMultiHeadLen2_apply, map_add, add_mul, lettersToWordAlgebra_single,
          lettersToWordAlgebra_single]
        simp [MonoidAlgebra.single_mul_single]
      rw [diaLen_eq_of_factor diaMultiHeadLen2_factorizable hv hw]; simp
  have htail : ∀ a b : Bool,
      tailOp (diaSingle diaMultiHeadLen2 a b) = letterSingle false := by
    intro a b
    have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
    cases a <;> cases b
    · rw [show diaSingle diaMultiHeadLen2 false false =
        MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of false) (-1) by
          simp [MonoidAlgebra.single_neg], tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
    · rw [show diaSingle diaMultiHeadLen2 false true =
        MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) by
          simp [MonoidAlgebra.single_neg], tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
    · rw [show diaSingle diaMultiHeadLen2 true false =
        MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (-1) by
          simp [MonoidAlgebra.single_neg], tailOp_single_of_ne_zero _ hm1, tailWord_of_mul]
    · classical
      have hneq : (FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) ≠
          FreeMonoid.of false * FreeMonoid.of false := by
        intro h0; have := congrArg FreeMonoid.toList h0; simp at this
      have hsupp : (diaSingle diaMultiHeadLen2 true true).coeff.support =
          {FreeMonoid.of true * FreeMonoid.of false,
            FreeMonoid.of false * FreeMonoid.of false} := by
        ext w
        simp only [diaMultiHeadLen2_apply, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
          Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          by_cases h1 : FreeMonoid.of true * FreeMonoid.of false = w
          · exact Or.inl h1.symm
          · by_cases h2 : FreeMonoid.of false * FreeMonoid.of false = w
            · exact Or.inr h2.symm
            · simp [h1, h2] at hw
        · rintro (rfl | rfl) <;>
            simp [Finsupp.single_eq_of_ne hneq, Finsupp.single_eq_of_ne hneq.symm]
      rw [tailOp_eq_sum_image, hsupp, Finset.image_insert, Finset.image_singleton,
        tailWord_of_mul, tailWord_of_mul, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        Finset.sum_singleton]
  have hl1 : LemmaL1Condition diaMultiHeadLen2 diaMultiHeadLen2_factorizable := by
    intro a b c k' _ hk1 hklt
    rw [hlen] at hklt
    have hk' : k' = 1 := by omega
    subst hk'
    rw [iterTailOp_succ_steps, iterTailOp_zero_steps]
    dsimp only
    rw [htail, headLetter_letterSingle, headOp_single, headWord_of]
    cases c <;> simp [MonoidAlgebra.single_mul_single]
  refine isAssocDia_of_comm diaMultiHeadLen2 diaMultiHeadLen2_comm
    diaMultiHeadLen2_factorizable ?_
    (fun a b c h2 => by
      simpa only [iterTailOp_succ_steps, iterTailOp_zero_steps] using
        hl1 a b c 1 h2 le_rfl (by rw [hlen]; omega))
  intro a b c
  exact diaSingle_assoc_of_card_le_two (by decide) diaMultiHeadLen2 diaMultiHeadLen2_comm
    diaMultiHeadLen2_factorizable a b c
    ⟨fun hle1 => by have := hle1 true true; rw [hlen] at this; omega, fun _ => hl1⟩

theorem diaMultiHeadLen2_genQuasiShuffle_assoc (x y z : WordAlgebra ℚ Bool) :
    genQuasiShuffle diaMultiHeadLen2 (genQuasiShuffle diaMultiHeadLen2 x y) z =
      genQuasiShuffle diaMultiHeadLen2 x (genQuasiShuffle diaMultiHeadLen2 y z) :=
  genQuasiShuffle_assoc diaMultiHeadLen2 diaMultiHeadLen2_factorizable diaMultiHeadLen2_assoc x y z

/-- Non-commutative associative witness (`L = Bool`, `R = ℚ`) lifting the right-zero semigroup
$x \diamond_0 y = y$ via `liftClassicalDia`, demonstrating non-vacuity of non-commutative
`IsAssocDia` in Theorem 3.10. -/
noncomputable def diaNonCommAssoc :
    (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ) →ₗ[ℚ] WordAlgebra ℚ Bool :=
  liftClassicalDia
    (Finsupp.llift ((Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ)) ℚ ℚ Bool fun _ => LinearMap.id)

@[simp] theorem diaNonCommAssoc_apply (a b : Bool) :
    diaSingle diaNonCommAssoc a b = letterSingle b := by
  rw [diaNonCommAssoc, diaSingle_liftClassicalDia]
  simp

theorem diaNonCommAssoc_factorizable : IsFactorizableDia diaNonCommAssoc :=
  isFactorizableDia_liftClassicalDia _

theorem diaNonCommAssoc_not_comm : ¬ IsCommDia diaNonCommAssoc := by
  intro h
  have hev :=
    congrArg (fun x : WordAlgebra ℚ Bool => x.coeff (FreeMonoid.of false)) (h true false)
  simp only [diaNonCommAssoc_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hev
  have hne : (FreeMonoid.of false : FreeMonoid Bool) ≠ FreeMonoid.of true := fun h' => by
    have := congrArg FreeMonoid.toList h'
    simp at this
  rw [Finsupp.single_eq_of_ne hne] at hev
  exact one_ne_zero hev

theorem diaNonCommAssoc_assoc : IsAssocDia diaNonCommAssoc diaNonCommAssoc_factorizable := by
  refine isAssocDia_liftClassicalDia _ fun a b c => ?_
  simp

theorem diaNonCommAssoc_genQuasiShuffle_assoc (x y z : WordAlgebra ℚ Bool) :
    genQuasiShuffle diaNonCommAssoc (genQuasiShuffle diaNonCommAssoc x y) z =
      genQuasiShuffle diaNonCommAssoc x (genQuasiShuffle diaNonCommAssoc y z) :=
  genQuasiShuffle_assoc diaNonCommAssoc diaNonCommAssoc_factorizable diaNonCommAssoc_assoc x y z

/-- Standing-hypothesis non-vacuity witness: over `R = ℚ` (with `[CommRing ℚ]` and
`[Algebra ℚ ℚ]`) and the nontrivial alphabet `L = Bool` (`Fintype.card Bool = 2`), both the
commutative length-$3$ map `diaEx3 ℚ` and the non-commutative map `diaNonCommAssoc` satisfy
`IsFactorizableDia`, `IsAssocDia`, and associativity of `genQuasiShuffle`. -/
theorem nonvacuity_repaired_genQuasiShuffle_assoc :
    Nonempty (CommRing ℚ) ∧ Nonempty (Algebra ℚ ℚ) ∧ Fintype.card Bool = 2 ∧
    (∃ hfac : IsFactorizableDia (diaEx3 ℚ),
      IsCommDia (diaEx3 ℚ) ∧ IsAssocDia (diaEx3 ℚ) hfac ∧
      ∀ x y z : WordAlgebra ℚ Bool,
        genQuasiShuffle (diaEx3 ℚ) (genQuasiShuffle (diaEx3 ℚ) x y) z =
          genQuasiShuffle (diaEx3 ℚ) x (genQuasiShuffle (diaEx3 ℚ) y z)) ∧
    (∃ hfac : IsFactorizableDia diaNonCommAssoc,
      ¬ IsCommDia diaNonCommAssoc ∧ IsAssocDia diaNonCommAssoc hfac ∧
      ∀ x y z : WordAlgebra ℚ Bool,
        genQuasiShuffle diaNonCommAssoc (genQuasiShuffle diaNonCommAssoc x y) z =
          genQuasiShuffle diaNonCommAssoc x (genQuasiShuffle diaNonCommAssoc y z)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, by decide,
    ⟨diaEx3_factorizable ℚ, diaEx3_comm ℚ, diaEx3_assoc ℚ, diaEx3_genQuasiShuffle_assoc ℚ⟩,
    ⟨diaNonCommAssoc_factorizable, diaNonCommAssoc_not_comm, diaNonCommAssoc_assoc,
      diaNonCommAssoc_genQuasiShuffle_assoc⟩⟩

/-- Discrepancy 5 counterexample (`main.tex:681-685`): on `diaEx3 ℚ`, Lemma 3.5(i) with `x` inside
$F(\cdots)$ fails for general $x \in \mathbb{Q}\langle L \rangle$ ($x = 2 \cdot \mathbf{1}$,
$y = \mathbf{1}$, $k = 1 < 3$). -/
theorem diaEx3_not_iterTail_general_x :
    let x : WordAlgebra ℚ Bool := (2 : ℚ) • 1; let y : WordAlgebra ℚ Bool := 1
    1 ≤ (1 : ℕ) ∧ 1 < diaLen (diaEx3 ℚ) (diaEx3_factorizable ℚ) true true ∧
    genQuasiShuffle (diaEx3 ℚ) (iterTailOp 1 (diaSingle (diaEx3 ℚ) true true) * x) y ≠
      headOp ℚ Bool (iterTailOp 1 (diaSingle (diaEx3 ℚ) true true) * x) *
        genQuasiShuffle (diaEx3 ℚ) (iterTailOp 2 (diaSingle (diaEx3 ℚ) true true) * x) y := by
  have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
  have hw : diaSingle (diaEx3 ℚ) true true = MonoidAlgebra.single
      (FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.of false) (-1) := by
    simp [diaEx3_apply, MonoidAlgebra.single_neg]
  have hlen : diaLen (diaEx3 ℚ) (diaEx3_factorizable ℚ) true true = 3 := by
    rw [diaLen_eq_of_single (diaEx3_factorizable ℚ) hm1 hw (by simp)]; simp
  refine ⟨le_rfl, by omega, fun heq => ?_⟩
  rw [show iterTailOp 1 (diaSingle (diaEx3 ℚ) true true) =
        wordSingle (FreeMonoid.of false * FreeMonoid.of false) from by
      rw [hw, iterTailOp_succ_single_of_ne_zero 0 _ hm1]
      simp [mul_assoc, tailWord_of_mul],
    show iterTailOp 2 (diaSingle (diaEx3 ℚ) true true) = letterSingle false from by
      rw [hw, iterTailOp_succ_single_of_ne_zero 1 _ hm1]
      simp [Function.iterate_succ_apply', mul_assoc, tailWord_of_mul]] at heq
  rw [show genQuasiShuffle (diaEx3 ℚ)
        (wordSingle (FreeMonoid.of false * FreeMonoid.of false) * ((2 : ℚ) • 1)) 1 =
        (2 : ℚ) • wordSingle (FreeMonoid.of false * FreeMonoid.of false) from by
      rw [mul_smul_comm, mul_one, map_smul, LinearMap.smul_apply, genQuasiShuffle_one_right],
    show headOp ℚ Bool (wordSingle (FreeMonoid.of false * FreeMonoid.of false) * ((2 : ℚ) • 1)) *
        genQuasiShuffle (diaEx3 ℚ) (letterSingle false * ((2 : ℚ) • 1)) 1 =
        (4 : ℚ) • wordSingle (FreeMonoid.of false * FreeMonoid.of false) from by
      rw [mul_smul_comm, mul_one, map_smul, headOp_single, headWord_of_mul, mul_smul_comm, mul_one,
        map_smul, LinearMap.smul_apply, genQuasiShuffle_one_right, smul_mul_smul_comm,
        MonoidAlgebra.single_mul_single, one_mul]; norm_num] at heq
  have hc := congrArg (fun f : WordAlgebra ℚ Bool =>
    f.coeff (FreeMonoid.of false * FreeMonoid.of false)) heq
  simp only [MonoidAlgebra.coeff_smul, wordSingle_def, MonoidAlgebra.coeff_single] at hc
  norm_num at hc

/-- Negated-universal disproof under `[CommRing R] [Algebra ℚ R]`: the literal general-$x$ form of
Lemma 3.5(i) (`main.tex:681-685`) with $x$ inside $F(\cdots)$ fails for arbitrary
$x \in \mathcal{R}\langle L \rangle$ (`genQuasiShuffle_iterTail_word_iff` holds for basis words). -/
theorem not_paperLemmaL1_general_x :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Type)
        (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L),
        IsCommDia dia → ∀ (hfac : IsFactorizableDia dia), LemmaL1Condition dia hfac →
        ∀ (a b : L) (x y : WordAlgebra R L) (k : ℕ), 1 ≤ k → k < diaLen dia hfac a b →
          genQuasiShuffle dia (iterTailOp k (diaSingle dia a b) * x) y =
            headOp R L (iterTailOp k (diaSingle dia a b) * x) *
              genQuasiShuffle dia (iterTailOp (k + 1) (diaSingle dia a b) * x) y := by
  intro h; have hce := diaEx3_not_iterTail_general_x
  exact hce.2.2 (h ℚ Bool (diaEx3 ℚ) (diaEx3_comm ℚ) (diaEx3_factorizable ℚ)
    (diaEx3_lemmaL1Condition ℚ) true true ((2 : ℚ) • 1) 1 1 hce.1 hce.2.1)

/-- Example 3.13 (`diaEx4 hbar`) satisfies `LemmaL1Condition`. -/
theorem diaEx4_lemmaL1Condition {R : Type*} [CommRing R] (hbar : R) :
    LemmaL1Condition (diaEx4 hbar) (diaEx4_factorizable hbar) := by
  intro a b c k' h2 hk1 hklt
  have hlen_le : diaLen (diaEx4 hbar) (diaEx4_factorizable hbar) a b ≤ 2 := by
    cases subsingleton_or_nontrivial R
    · rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable hbar) (Subsingleton.elim _ _)]; omega
    · have hm1 : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hl2 : ∀ u v d e : Fin 3,
          diaSingle (diaEx4 hbar) u v = -wordSingle (FreeMonoid.of d * FreeMonoid.of e) →
          diaLen (diaEx4 hbar) (diaEx4_factorizable hbar) u v ≤ 2 := fun u v d e h => by
        rw [wordSingle_def, ← MonoidAlgebra.single_neg] at h
        rw [diaLen_eq_of_single (diaEx4_factorizable hbar) hm1 h (by simp)]; simp
      fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · by_cases hh : hbar = 0
        · rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable hbar) (by simp [hh])]; omega
        · have h0 : diaSingle (diaEx4 hbar) 0 0 = MonoidAlgebra.single (FreeMonoid.of 0) hbar := by
            rw [diaEx4_apply, MonoidAlgebra.smul_single', mul_one]
          rw [diaLen_eq_of_single (diaEx4_factorizable hbar) hh h0 (by simp)]; simp
      · rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable hbar) (by simp)]; omega
      · exact hl2 0 2 0 2 (by simp)
      · rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable hbar) (by simp)]; omega
      · exact hl2 1 1 1 2 (by simp)
      · exact hl2 1 2 1 2 (by simp)
      · exact hl2 2 0 0 2 (by simp)
      · exact hl2 2 1 1 2 (by simp)
      · exact hl2 2 2 2 2 (by simp)
  have hk1' : k' = 1 := by omega
  subst hk1'
  simpa only [iterTailOp_succ_steps, iterTailOp_zero_steps] using
    ((diaEx4_assoc hbar).2 a b c h2).1

/-- Discrepancy 6 counterexample (`main.tex:791-796`): on `diaEx4 (0 : ℚ)` at `(0, 1)`, where
$0 \diamond 1 = 0$ and $l(0, 1) = 0$, Proposition 3.7 fails without `1 ≤ diaLen`
because $R(0) = 0 \neq \mathbf{1} = F(R(0))^{0 - 1}$. -/
theorem diaEx4_zero_one_tailOp_ne_pow :
    tailOp (diaSingle (diaEx4 (0 : ℚ)) 0 1) ≠
      (headOp ℚ (Fin 3) (tailOp (diaSingle (diaEx4 (0 : ℚ)) 0 1))) ^
        (diaLen (diaEx4 (0 : ℚ)) (diaEx4_factorizable (0 : ℚ)) 0 1 - 1) := by
  rw [diaLen_eq_zero_of_eq_zero (diaEx4_factorizable (0 : ℚ)) (by simp)]; simp [diaEx4_apply]

/-- Negated-universal disproof under `[CommRing R] [Algebra ℚ R]`: Proposition 3.7
(`main.tex:791-796`) requires the explicit `1 ≤ diaLen` guard for `k - 1`. -/
theorem not_propP2_without_pos_diaLen :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℚ R] (L : Type)
        (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L),
        IsCommDia dia → ∀ (hfac : IsFactorizableDia dia), LemmaL1Condition dia hfac →
        ∀ a b : L, tailOp (diaSingle dia a b) =
          (headOp R L (tailOp (diaSingle dia a b))) ^ (diaLen dia hfac a b - 1) := fun h =>
  diaEx4_zero_one_tailOp_ne_pow (h ℚ (Fin 3) (diaEx4 (0 : ℚ)) (diaEx4_comm (0 : ℚ))
    (diaEx4_factorizable (0 : ℚ)) (diaEx4_lemmaL1Condition (0 : ℚ)) 0 1)

end WorkedExamples
end Papers.arxiv_2303_12386
