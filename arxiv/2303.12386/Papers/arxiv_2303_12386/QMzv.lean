module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $q$-Analogues of Multiple Zeta Values, $q$-Stuffle, and Multiple $q$-Polylogarithms

Formalization of Sections 2.2 and 2.3 of Masataka Satoh, *Generalized quasi-shuffle products*
(`arXiv:2303.12386v1`, lines 378–515), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `QLetter`, `QWord`, `QAlgebra`, `qGenA`, `qGenB`, `qGenE`, `IsQOneWord`, `IsQZeroWord`,
  `QHatOne`, `QHatZero`, `qOneIndexEquiv`, `IsAdmissibleQIndex`:
  two-letter algebra $\widehat{\mathfrak{H}} = \mathcal{C}\langle a, b \rangle$ over
  $\mathcal{C} = \mathbb{Q}[\hbar, \hbar^{-1}]$, generators $e_k = a^k b$, submodules
  $\widehat{\mathfrak{H}}^1 = \mathcal{C} + \widehat{\mathfrak{H}} b$ and
  $\widehat{\mathfrak{H}}^0 = \mathcal{C} + a\widehat{\mathfrak{H}} b$, and the index bijection
  $\mathbb{N}^* \simeq \{w \in \{a, b\}^* \mid w \in \widehat{\mathfrak{H}}^1\}$.
- `instAlgebraLaurentPolynomialPowerSeries`, `qInt`, `isUnit_qInt`, `qMzv`, `qZeta`:
  $\mathcal{C}$-algebra structure on $\mathbb{Q}[[q]]$ via $\hbar \mapsto 1 - q$, $q$-integers
  $[m]_q$, Schlesinger–Zudilin $q$-MZVs $\zeta_q(k_1, \dots, k_r)$, and $\mathcal{C}$-linear
  evaluation $\zeta_q : \widehat{\mathfrak{H}}^0 \to \mathbb{Q}[[q]]$.
- `indexQStuffle`, `qStuffle`, `qStuffle_comm`, `qStuffle_assoc`, `qStuffle_mem_qHatOne`,
  `qStuffle_mem_qHatZero`, `qZeta_qStuffle`:
  $q$-stuffle product $\ast_q$ with $e_k \diamond_q e_l = e_{k+l}$ and Proposition `qst:hom`
  ($\zeta_q(w)\zeta_q(u) = \zeta_q(w \ast_q u)$ on $\widehat{\mathfrak{H}}^0$).
- `qPolylog`, `qLi`, `qActionA`, `qActionB`, `qWordAction`, `qAction`,
  `qAction_qGenA_pow_qPolylog`, `qLi_eq_qAction_one`:
  extended multiple $q$-polylogarithms $\mathrm{Li}^q_{k_1, \dots, k_r}(z)$, action of
  $\widehat{\mathfrak{H}}^1$ on $\mathbb{Q}[[q, z]]$, Lemma on line 460
  ($a^{n-1} \mathrm{Li}^q_{1, k_2, \dots, k_r}(z) = \mathrm{Li}^q_{n, k_2, \dots, k_r}(z)$),
  and Proposition `ex11` ($\mathrm{Li}^q_w = w \cdot 1$ for $w \in \widehat{\mathfrak{H}}^1$).

## Source correspondence

Sections 2.2–2.3 (lines 378–515) of `main.tex`:
- Subsection `\label{chapter:qmzv}` (lines 384–407): `QAlgebra`, `QHatOne`, `QHatZero`,
  `qOneIndexEquiv`, `instAlgebraLaurentPolynomialPowerSeries`, `qMzv`, `qZeta`.
- Definition `\label{def:stuffle}` & Proposition `\label{qst:hom}` (lines 409–428):
  `qStuffle`, `qStuffle_comm`, `qStuffle_assoc`, `qStuffle_mem_qHatOne`, `qStuffle_mem_qHatZero`,
  `qZeta_qStuffle`.
- Subsection `\label{Multiple_q-poly}` (lines 434–515): `qPolylog`, `qLi`, `qActionA`, `qActionB`,
  `qAction`, Lemma on line 460 (`qAction_qGenA_pow_qPolylog`), and Proposition `\label{ex11}`
  (`qLi_eq_qAction_one`).

## Formalization notes

None in Sections 2.2 and 2.3 (lines 378–515).
-/

@[expose] public section

namespace Papers.arxiv_2303_12386

/-! ### Section 1: Algebra $\widehat{\mathfrak{H}} = \mathcal{C}\langle a, b \rangle$ -/

section WordSetup

/-- Two-letter alphabet $\{a, b\}$ for the non-commutative $q$-MZV word algebra. -/
inductive QLetter | a | b deriving DecidableEq, Repr

instance instFintypeQLetter : Fintype QLetter where
  elems := {.a, .b}
  complete := by rintro (_ | _) <;> simp

/-- Words in the two-letter alphabet $\{a, b\}$. -/
abbrev QWord := FreeMonoid QLetter

/-- Non-commutative word algebra $\widehat{\mathfrak{H}} = \mathcal{C}\langle a, b \rangle$
over $\mathcal{C} = \mathbb{Q}[\hbar, \hbar^{-1}]$. -/
abbrev QAlgebra := MonoidAlgebra (LaurentPolynomial ℚ) QWord

/-- The letter generator $a \in \widehat{\mathfrak{H}}$. -/
noncomputable def qGenA : QAlgebra := MonoidAlgebra.single (FreeMonoid.of .a) 1
/-- The letter generator $b \in \widehat{\mathfrak{H}}$. -/
noncomputable def qGenB : QAlgebra := MonoidAlgebra.single (FreeMonoid.of .b) 1
/-- The word generator $e_k = a^k b \in \widehat{\mathfrak{H}}$ for $k \ge 0$. -/
noncomputable def qGenE (k : ℕ) : QAlgebra := qGenA ^ k * qGenB

lemma qGenA_def : qGenA = MonoidAlgebra.single (FreeMonoid.of .a) 1 := rfl
lemma qGenB_def : qGenB = MonoidAlgebra.single (FreeMonoid.of .b) 1 := rfl
lemma qGenE_def (k : ℕ) : qGenE k = qGenA ^ k * qGenB := rfl
@[simp] lemma qGenE_zero : qGenE 0 = qGenB := by simp [qGenE_def]
lemma qGenE_succ (k : ℕ) : qGenE (k + 1) = qGenA * qGenE k := by
  rw [qGenE_def, pow_succ', mul_assoc, ← qGenE_def]

/-- A word $w \in \{a, b\}^*$ lies in $\widehat{\mathfrak{H}}^1$ iff $w = 1$ or ends with $b$. -/
def IsQOneWord (w : QWord) : Prop := w = 1 ∨ w.toList.getLast? = some .b
/-- A word $w \in \{a, b\}^*$ lies in $\widehat{\mathfrak{H}}^0$ iff $w = 1$ or starts with $a$
and ends with $b$. -/
def IsQZeroWord (w : QWord) : Prop :=
  w = 1 ∨ (w.toList.head? = some .a ∧ w.toList.getLast? = some .b)

@[simp, grind =] lemma isQOneWord_iff (w : QWord) :
    IsQOneWord w ↔ w = 1 ∨ w.toList.getLast? = some .b := Iff.rfl
@[simp, grind =] lemma isQZeroWord_iff (w : QWord) :
    IsQZeroWord w ↔ w = 1 ∨ (w.toList.head? = some .a ∧ w.toList.getLast? = some .b) := Iff.rfl

noncomputable instance instDecidablePredIsQOneWord : DecidablePred IsQOneWord :=
  fun _ ↦ Classical.dec _
noncomputable instance instDecidablePredIsQZeroWord : DecidablePred IsQZeroWord :=
  fun _ ↦ Classical.dec _

lemma isQZeroWord_imp_one {w : QWord} (hw : IsQZeroWord w) : IsQOneWord w :=
  hw.elim Or.inl fun h ↦ Or.inr h.2
lemma isQOneWord_one : IsQOneWord 1 := Or.inl rfl
lemma isQZeroWord_one : IsQZeroWord 1 := Or.inl rfl

/-- Submodule $\widehat{\mathfrak{H}}^1 = \mathcal{C} + \widehat{\mathfrak{H}} b$. -/
noncomputable def QHatOne : Submodule (LaurentPolynomial ℚ) QAlgebra :=
  MonoidAlgebra.supported (LaurentPolynomial ℚ) (LaurentPolynomial ℚ) {w : QWord | IsQOneWord w}
/-- Submodule $\widehat{\mathfrak{H}}^0 = \mathcal{C} + a\widehat{\mathfrak{H}} b$. -/
noncomputable def QHatZero : Submodule (LaurentPolynomial ℚ) QAlgebra :=
  MonoidAlgebra.supported (LaurentPolynomial ℚ) (LaurentPolynomial ℚ) {w : QWord | IsQZeroWord w}

lemma qHatOne_def : QHatOne =
    MonoidAlgebra.supported (LaurentPolynomial ℚ) (LaurentPolynomial ℚ)
      {w : QWord | IsQOneWord w} := rfl
lemma qHatZero_def : QHatZero =
    MonoidAlgebra.supported (LaurentPolynomial ℚ) (LaurentPolynomial ℚ)
      {w : QWord | IsQZeroWord w} := rfl

private lemma mem_qSupported_iff {S : Set QWord} {f : QAlgebra} :
    f ∈ MonoidAlgebra.supported (LaurentPolynomial ℚ) (LaurentPolynomial ℚ) S ↔
      ∀ w : QWord, f.coeff w ≠ 0 → w ∈ S := by
  rw [MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

@[simp, grind =] lemma mem_qHatOne_iff {f : QAlgebra} :
    f ∈ QHatOne ↔ ∀ w : QWord, f.coeff w ≠ 0 → IsQOneWord w := mem_qSupported_iff
@[simp, grind =] lemma mem_qHatZero_iff {f : QAlgebra} :
    f ∈ QHatZero ↔ ∀ w : QWord, f.coeff w ≠ 0 → IsQZeroWord w := mem_qSupported_iff

/-- Inclusion $\widehat{\mathfrak{H}}^0 \subseteq \widehat{\mathfrak{H}}^1$. -/
lemma qHatZero_le_qHatOne : QHatZero ≤ QHatOne :=
  fun _ hf ↦ mem_qHatOne_iff.mpr fun w hw ↦ isQZeroWord_imp_one (mem_qHatZero_iff.mp hf w hw)

private lemma single_mem_qSupported {S : Set QWord} {w : QWord} (hw : w ∈ S)
    (c : LaurentPolynomial ℚ) :
    MonoidAlgebra.single w c ∈
      MonoidAlgebra.supported (LaurentPolynomial ℚ) (LaurentPolynomial ℚ) S := by
  classical
  rw [MonoidAlgebra.mem_supported']; intro w' hnw'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hw) hnw'

lemma single_mem_qHatOne {w : QWord} (hw : IsQOneWord w) (c : LaurentPolynomial ℚ) :
    MonoidAlgebra.single w c ∈ QHatOne := single_mem_qSupported hw c
lemma single_mem_qHatZero {w : QWord} (hw : IsQZeroWord w) (c : LaurentPolynomial ℚ) :
    MonoidAlgebra.single w c ∈ QHatZero := single_mem_qSupported hw c
lemma one_mem_qHatOne : (1 : QAlgebra) ∈ QHatOne := single_mem_qHatOne isQOneWord_one 1
lemma one_mem_qHatZero : (1 : QAlgebra) ∈ QHatZero := single_mem_qHatZero isQZeroWord_one 1

/-- Convert $[k_1, \dots, k_r]$ into the word $a^{k_1} b \cdots a^{k_r} b \in \{a, b\}^*$. -/
def qWordOfIndex : List ℕ → QWord
  | [] => 1
  | k :: ks => FreeMonoid.of .a ^ k * FreeMonoid.of .b * qWordOfIndex ks

@[simp] lemma qWordOfIndex_nil : qWordOfIndex [] = 1 := rfl
@[simp] lemma qWordOfIndex_cons (k : ℕ) (ks : List ℕ) :
    qWordOfIndex (k :: ks) = FreeMonoid.of .a ^ k * FreeMonoid.of .b * qWordOfIndex ks := rfl

private lemma toList_of_a_pow (k : ℕ) :
    (FreeMonoid.of QLetter.a ^ k).toList = List.replicate k .a := by
  induction k with
  | zero => rfl
  | succ n ih => rw [pow_succ', FreeMonoid.toList_mul, ih, List.replicate_succ]; rfl

lemma isQOneWord_qWordOfIndex (ks : List ℕ) : IsQOneWord (qWordOfIndex ks) := by
  cases ks with
  | nil => exact isQOneWord_one
  | cons k rest =>
    induction rest generalizing k with
    | nil =>
      right; simp [qWordOfIndex_cons, FreeMonoid.toList_mul, toList_of_a_pow, List.getLast?_append]
    | cons k' rest' ih =>
      right
      have hne : (qWordOfIndex (k' :: rest')).toList ≠ [] := by
        simp [qWordOfIndex_cons, FreeMonoid.toList_mul]
      rw [qWordOfIndex_cons, FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hne]
      exact (ih k').resolve_left fun h ↦ hne (by simp [h])

/-- Auxiliary run-length decoder counting leading $a$'s before each $b$. -/
def qIndexOfListAux (acc : ℕ) : List QLetter → List ℕ
  | [] => []
  | .a :: xs => qIndexOfListAux (acc + 1) xs
  | .b :: xs => acc :: qIndexOfListAux 0 xs

private lemma qIndexOfListAux_replicate_a (k acc : ℕ) (xs : List QLetter) :
    qIndexOfListAux acc (List.replicate k .a ++ xs) = qIndexOfListAux (acc + k) xs := by
  induction k generalizing acc with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, qIndexOfListAux, ih]; ring_nf

private lemma qIndexOfListAux_qWordOfIndex (ks : List ℕ) (acc : ℕ) :
    qIndexOfListAux acc (qWordOfIndex ks).toList =
      match ks with | [] => [] | k :: rest => (acc + k) :: rest := by
  induction ks generalizing acc with
  | nil => rfl
  | cons k rest ih =>
    rw [qWordOfIndex_cons, mul_assoc, FreeMonoid.toList_mul, toList_of_a_pow,
      qIndexOfListAux_replicate_a, FreeMonoid.toList_mul]
    change qIndexOfListAux (acc + k) (.b :: (qWordOfIndex rest).toList) = _
    rw [qIndexOfListAux]; cases rest with | nil => rfl | cons k' rest' => simpa using ih 0

private lemma qWordOfIndex_qIndexOfListAux :
    ∀ (l : List QLetter) (acc : ℕ),
      (l = [] ∧ acc = 0) ∨ l.getLast? = some .b →
        qWordOfIndex (qIndexOfListAux acc l) = FreeMonoid.of .a ^ acc * FreeMonoid.ofList l
  | [], acc, h => by
    rcases h with ⟨_, rfl⟩ | h
    · rfl
    · simp at h
  | .a :: xs, acc, h => by
    have hxs : xs.getLast? = some .b := by
      rcases h with ⟨h1, _⟩ | h2
      · cases h1
      · cases xs with | nil => simp at h2 | cons y ys => simpa [List.getLast?_cons_cons] using h2
    rw [qIndexOfListAux, qWordOfIndex_qIndexOfListAux xs (acc + 1) (Or.inr hxs), pow_succ,
      FreeMonoid.ofList_cons, mul_assoc]
  | .b :: xs, acc, h => by
    cases xs with
    | nil => simp [qIndexOfListAux, qWordOfIndex_cons, qWordOfIndex_nil]
    | cons y ys =>
      have hxs : (y :: ys).getLast? = some .b := by
        rcases h with ⟨h1, _⟩ | h2
        · cases h1
        · simpa using h2
      rw [qIndexOfListAux, qWordOfIndex_cons,
        qWordOfIndex_qIndexOfListAux (y :: ys) 0 (Or.inr hxs), pow_zero, one_mul, mul_assoc]
      congr 1

/-- Exact bijection $\mathbb{N}^* \simeq \{w \in \{a, b\}^* \mid w \in \widehat{\mathfrak{H}}^1\}$
sending $[k_1, \dots, k_r] \mapsto a^{k_1} b \cdots a^{k_r} b$. -/
def qOneIndexEquiv : List ℕ ≃ {w : QWord // IsQOneWord w} where
  toFun ks := ⟨qWordOfIndex ks, isQOneWord_qWordOfIndex ks⟩
  invFun w := qIndexOfListAux 0 w.1.toList
  left_inv ks := by
    have h := qIndexOfListAux_qWordOfIndex ks 0
    cases ks with | nil => exact h | cons k rest => simpa using h
  right_inv w := by
    ext1; exact qWordOfIndex_qIndexOfListAux w.1.toList 0
      (w.2.elim (fun h1 ↦ Or.inl ⟨by simp [h1], rfl⟩) Or.inr)

@[simp, grind =] lemma qOneIndexEquiv_apply (ks : List ℕ) :
    (qOneIndexEquiv ks).1 = qWordOfIndex ks := rfl
@[simp] lemma qOneIndexEquiv_nil : (qOneIndexEquiv []).1 = 1 := rfl

lemma single_qOneIndex_cons (k : ℕ) (ks : List ℕ) :
    MonoidAlgebra.single (qOneIndexEquiv (k :: ks)).1 (1 : LaurentPolynomial ℚ) =
      qGenE k * MonoidAlgebra.single (qOneIndexEquiv ks).1 1 := by
  have hapow : qGenA ^ k = MonoidAlgebra.single (FreeMonoid.of .a ^ k) 1 := by
    rw [qGenA_def, MonoidAlgebra.single_pow, one_pow]
  rw [qOneIndexEquiv_apply, qWordOfIndex_cons, qGenE_def, qGenB_def, hapow,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul,
    qOneIndexEquiv_apply]

/-- An index list $[k_1, \dots, k_r]$ is admissible for $\widehat{\mathfrak{H}}^0$ iff it is empty
or $k_1 \ge 1$. -/
def IsAdmissibleQIndex (ks : List ℕ) : Prop := ks = [] ∨ ∃ k ≥ 1, ∃ rest, ks = k :: rest

@[simp] lemma isAdmissibleQIndex_nil : IsAdmissibleQIndex [] := Or.inl rfl
@[simp, grind =] lemma isAdmissibleQIndex_cons (k : ℕ) (ks : List ℕ) :
    IsAdmissibleQIndex (k :: ks) ↔ 1 ≤ k := by simp [IsAdmissibleQIndex]

lemma isQZeroWord_qOneIndexEquiv_iff (ks : List ℕ) :
    IsQZeroWord (qOneIndexEquiv ks).1 ↔ IsAdmissibleQIndex ks := by
  cases ks with
  | nil => simp [IsQZeroWord]
  | cons k rest =>
    rw [isAdmissibleQIndex_cons, isQZeroWord_iff, qOneIndexEquiv_apply]
    have hlast : (qWordOfIndex (k :: rest)).toList.getLast? = some .b :=
      (isQOneWord_qWordOfIndex (k :: rest)).resolve_left fun h ↦ by
        have := congrArg FreeMonoid.toList h
        simp [qWordOfIndex_cons, FreeMonoid.toList_mul] at this
    have hne1 : qWordOfIndex (k :: rest) ≠ 1 := fun h ↦ by
      have := congrArg FreeMonoid.toList h
      simp [qWordOfIndex_cons, FreeMonoid.toList_mul] at this
    simp only [hne1, false_or, hlast, and_true]
    cases k with
    | zero => simp [qWordOfIndex_cons, FreeMonoid.toList_mul]
    | succ m => simp [qWordOfIndex_cons, pow_succ', FreeMonoid.toList_mul]

end WordSetup

/-! ### Section 2: $\mathcal{C}$-Algebra $\mathbb{Q}[[q]]$, $q$-Integers, and $q$-MZVs -/

section QMZVDef

/-- The unit $1 - q \in \mathbb{Q}[[q]]$. -/
noncomputable def oneSubQUnit : (PowerSeries ℚ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff (φ := 1 - PowerSeries.X).mpr (by simp)).unit
@[simp] lemma oneSubQUnit_val : (oneSubQUnit : PowerSeries ℚ) = 1 - PowerSeries.X :=
  IsUnit.unit_spec _

/-- Evaluation ring homomorphism $\mathcal{C} = \mathbb{Q}[\hbar, \hbar^{-1}] \to \mathbb{Q}[[q]]$
sending $\hbar \mapsto 1 - q$. -/
noncomputable def qCoeffToPowerSeries : LaurentPolynomial ℚ →+* PowerSeries ℚ :=
  LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℚ)) oneSubQUnit

/-- $\mathcal{C}$-algebra structure on $\mathbb{Q}[[q]]$ with $\hbar$ acting as $1 - q$. -/
noncomputable scoped instance instAlgebraLaurentPolynomialPowerSeries :
    Algebra (LaurentPolynomial ℚ) (PowerSeries ℚ) := RingHom.toAlgebra qCoeffToPowerSeries

lemma algebraMap_laurent_T_one :
    algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) (LaurentPolynomial.T 1) =
      1 - PowerSeries.X := by simp [RingHom.algebraMap_toAlgebra, qCoeffToPowerSeries]
lemma algebraMap_laurent_T_neg_one :
    algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) (LaurentPolynomial.T (-1)) =
      (↑oneSubQUnit⁻¹ : PowerSeries ℚ) := by
  simp [RingHom.algebraMap_toAlgebra, qCoeffToPowerSeries]
lemma algebraMap_laurent_C (r : ℚ) :
    algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) (LaurentPolynomial.C r) = PowerSeries.C r := by
  simp [RingHom.algebraMap_toAlgebra, qCoeffToPowerSeries]

/-- The $q$-integer $[m]_q = \sum_{j=0}^{m-1} q^j \in \mathbb{Q}[[q]]$. -/
noncomputable def qInt (m : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range m, PowerSeries.X ^ j

lemma qInt_def (m : ℕ) : qInt m = ∑ j ∈ Finset.range m, PowerSeries.X ^ j := rfl
@[simp] lemma qInt_zero : qInt 0 = 0 := by simp [qInt_def]
@[simp] lemma qInt_one : qInt 1 = 1 := by simp [qInt_def]

/-- Identity $(1 - q)[m]_q = 1 - q^m$ in $\mathbb{Q}[[q]]$. -/
theorem one_sub_X_mul_qInt (m : ℕ) : (1 - PowerSeries.X) * qInt m = 1 - PowerSeries.X ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [qInt_def, Finset.sum_range_succ, ← qInt_def, mul_add, ih, pow_succ]; ring

/-- The constant term of $[m]_q$ is $1$ for every $m \ge 1$. -/
theorem constantCoeff_qInt {m : ℕ} (hm : 1 ≤ m) : PowerSeries.constantCoeff (qInt m) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [qInt_def, Finset.sum_range_succ', map_add, map_sum]
  have hzero : ∀ x ∈ Finset.range k,
      PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℚ) ^ (x + 1)) = 0 := fun x _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_X_pow]; simp
  have hX0 : (PowerSeries.X : PowerSeries ℚ) ^ 0 = 1 := pow_zero _
  rw [Finset.sum_eq_zero hzero, zero_add, hX0]; exact map_one _

/-- Every $q$-integer $[m]_q$ ($m \ge 1$) is a unit in $\mathbb{Q}[[q]]$. -/
theorem isUnit_qInt {m : ℕ} (hm : 1 ≤ m) : IsUnit (qInt m) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qInt hm]; exact isUnit_one)

@[simp] lemma qInt_mul_inv (n : ℕ) : qInt (n + 1) * (qInt (n + 1))⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_qInt (by omega)]; exact one_ne_zero)
@[simp] lemma inv_mul_qInt (n : ℕ) : (qInt (n + 1))⁻¹ * qInt (n + 1) = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_qInt (by omega)]; exact one_ne_zero)

/-- Single factor $q^{k(m+1)} [m+1]_q^{-k} \in \mathbb{Q}[[q]]$. -/
noncomputable def qSingleTerm (k m : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ (k * (m + 1)) * (qInt (m + 1))⁻¹ ^ k

lemma qSingleTerm_def (k m : ℕ) :
    qSingleTerm k m = PowerSeries.X ^ (k * (m + 1)) * (qInt (m + 1))⁻¹ ^ k := rfl
@[simp] lemma qSingleTerm_zero (m : ℕ) : qSingleTerm 0 m = 1 := by simp [qSingleTerm_def]
lemma qSingleTerm_add (a b m : ℕ) : qSingleTerm a m * qSingleTerm b m = qSingleTerm (a + b) m := by
  simp only [qSingleTerm_def, add_mul, pow_add]; ring

/-- Finset of strictly decreasing $r$-tuples in $\{0, \dots, B - 1\}$. -/
def strictAntiFinset : (r B : ℕ) → Finset (Fin r → ℕ)
  | 0, _ => {Fin.elim0}
  | r + 1, B => (Finset.range B).biUnion fun m0 ↦ (strictAntiFinset r m0).image (Fin.cons m0)

/-- Finite-range partial sum $\sum_{B \ge m_1 > \dots > m_r > 0} \prod_{j=1}^r
\frac{q^{k_j m_j}}{[m_j]_q^{k_j}} \in \mathbb{Q}[[q]]$. -/
noncomputable def qMzvBound (B : ℕ) (ks : List ℕ) : PowerSeries ℚ :=
  ∑ m ∈ strictAntiFinset ks.length B, ∏ j : Fin ks.length, qSingleTerm ks[j] (m j)

@[simp] lemma qMzvBound_nil (B : ℕ) : qMzvBound B [] = 1 := by simp [qMzvBound, strictAntiFinset]

lemma qMzvBound_cons (B k : ℕ) (ks : List ℕ) :
    qMzvBound B (k :: ks) = ∑ m0 ∈ Finset.range B, qSingleTerm k m0 * qMzvBound m0 ks := by
  simp only [qMzvBound, List.length_cons, strictAntiFinset]; rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m0 _ ↦ ?_
    rw [Finset.sum_image, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun m' _ ↦ by rw [Fin.prod_univ_succ]; simp
    · intro _ _ _ _ h; exact Fin.cons_right_injective (α := fun _ ↦ ℕ) m0 h
  · intro m0 _ m0' _ hne; refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
    exact hne (congrFun h2 0).symm

/-- Schlesinger–Zudilin $q$-multiple zeta value
$\zeta_q(k_1, \dots, k_r) = \sum_{m_1 > \dots > m_r > 0} \prod_{j=1}^r
\frac{q^{k_j m_j}}{[m_j]_q^{k_j}} \in \mathbb{Q}[[q]]$. -/
noncomputable def qMzv (ks : List ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun N ↦ PowerSeries.coeff N (qMzvBound (N + 1) ks)

@[simp] lemma coeff_qMzv (N : ℕ) (ks : List ℕ) :
    PowerSeries.coeff N (qMzv ks) = PowerSeries.coeff N (qMzvBound (N + 1) ks) :=
  PowerSeries.coeff_mk N _
@[simp] lemma qMzv_nil : qMzv [] = 1 := by ext N; rw [coeff_qMzv, qMzvBound_nil]

private lemma coeff_qMzvBound_succ_of_lt {n M : ℕ} (hnM : n < M) {ks : List ℕ}
    (hks : IsAdmissibleQIndex ks) :
    PowerSeries.coeff n (qMzvBound (M + 1) ks) = PowerSeries.coeff n (qMzvBound M ks) := by
  cases ks with
  | nil => simp
  | cons k rest =>
    rw [isAdmissibleQIndex_cons] at hks
    rw [qMzvBound_cons, Finset.sum_range_succ, ← qMzvBound_cons, map_add]
    have hlt : n < k * (M + 1) := by nlinarith
    have hzero : PowerSeries.coeff n (qSingleTerm k M * qMzvBound M rest) = 0 := by
      rw [qSingleTerm_def, mul_assoc, PowerSeries.coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hzero, add_zero]

lemma coeff_qMzv_eq_coeff_qMzvBound {n N : ℕ} (hnN : n ≤ N) {ks : List ℕ}
    (hks : IsAdmissibleQIndex ks) :
    PowerSeries.coeff n (qMzv ks) = PowerSeries.coeff n (qMzvBound (N + 1) ks) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
  induction d with
  | zero => simp
  | succ k ih =>
    have heq : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega
    rw [heq, coeff_qMzvBound_succ_of_lt (by omega) hks, ← ih (by omega)]

/-- Linear extension of a map on basis words `QWord → M` to `QAlgebra →ₗ[LaurentPolynomial ℚ] M`. -/
noncomputable def qLinearLift {M : Type*} [AddCommMonoid M]
    [Module (LaurentPolynomial ℚ) M] (f : QWord → M) :
    QAlgebra →ₗ[LaurentPolynomial ℚ] M where
  toFun x := (Finsupp.llift M (LaurentPolynomial ℚ) (LaurentPolynomial ℚ) QWord f) x.coeff
  map_add' x y := by rw [MonoidAlgebra.coeff_add, map_add]
  map_smul' r x := by rw [MonoidAlgebra.coeff_smul, map_smul]; rfl

@[simp] lemma qLinearLift_single {M : Type*} [AddCommMonoid M]
    [Module (LaurentPolynomial ℚ) M] (f : QWord → M) (w : QWord) (c : LaurentPolynomial ℚ) :
    qLinearLift f (MonoidAlgebra.single w c) = c • f w := by
  change (Finsupp.llift M (LaurentPolynomial ℚ) (LaurentPolynomial ℚ) QWord f)
    (Finsupp.single w c) = c • f w; simp

/-- Bilinear extension of `f : QWord → QWord → M` to `QAlgebra`. -/
noncomputable def qBilinearLift {M : Type*} [AddCommMonoid M]
    [Module (LaurentPolynomial ℚ) M] (f : QWord → QWord → M) :
    QAlgebra →ₗ[LaurentPolynomial ℚ] QAlgebra →ₗ[LaurentPolynomial ℚ] M :=
  qLinearLift fun u ↦ qLinearLift fun v ↦ f u v

@[simp] lemma qBilinearLift_single {M : Type*} [AddCommMonoid M]
    [Module (LaurentPolynomial ℚ) M] (f : QWord → QWord → M) (u v : QWord)
    (c d : LaurentPolynomial ℚ) :
    qBilinearLift f (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) = (c * d) • f u v := by
  simp [qBilinearLift, mul_smul]

private lemma single_eq_smul_one (w : QWord) (c : LaurentPolynomial ℚ) :
    MonoidAlgebra.single w c = c • MonoidAlgebra.single w 1 :=
  ((MonoidAlgebra.smul_single c w (1 : LaurentPolynomial ℚ)).trans
    (by rw [smul_eq_mul, mul_one])).symm

private lemma monoidAlgebra_ext_single {M : Type*} [AddCommMonoid M]
    [Module (LaurentPolynomial ℚ) M] (L₁ L₂ : QAlgebra →ₗ[LaurentPolynomial ℚ] M)
    (h : ∀ (w : QWord) (c : LaurentPolynomial ℚ),
      L₁ (MonoidAlgebra.single w c) = L₂ (MonoidAlgebra.single w c)) (f : QAlgebra) :
    L₁ f = L₂ f := by
  rw [← MonoidAlgebra.sum_coeff_single f]; simp only [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ h w (f.coeff w)

/-- The $\mathcal{C}$-linear map $\zeta_q : \widehat{\mathfrak{H}} \to \mathbb{Q}[[q]]$
extending $\zeta_q(e_{k_1}\cdots e_{k_r}) = \zeta_q(k_1, \dots, k_r)$ on $\widehat{\mathfrak{H}}^0$
and vanishing on non-$\widehat{\mathfrak{H}}^0$ words. -/
noncomputable def qZeta : QAlgebra →ₗ[LaurentPolynomial ℚ] PowerSeries ℚ :=
  qLinearLift fun w ↦
    if h : IsQZeroWord w then qMzv (qOneIndexEquiv.symm ⟨w, isQZeroWord_imp_one h⟩) else 0

lemma qZeta_def : qZeta = qLinearLift fun w ↦
    if h : IsQZeroWord w then qMzv (qOneIndexEquiv.symm ⟨w, isQZeroWord_imp_one h⟩) else 0 := rfl

lemma qZeta_single_of_isQZeroWord {w : QWord} (hw : IsQZeroWord w) (c : LaurentPolynomial ℚ) :
    qZeta (MonoidAlgebra.single w c) =
      c • qMzv (qOneIndexEquiv.symm ⟨w, isQZeroWord_imp_one hw⟩) := by
  rw [qZeta_def, qLinearLift_single]; split_ifs; rfl

lemma qZeta_single_of_not_isQZeroWord {w : QWord} (hw : ¬ IsQZeroWord w)
    (c : LaurentPolynomial ℚ) : qZeta (MonoidAlgebra.single w c) = 0 := by
  rw [qZeta_def, qLinearLift_single]; split_ifs; exact smul_zero c

@[simp] lemma qZeta_one : qZeta 1 = 1 := by
  change qZeta (MonoidAlgebra.single 1 1) = 1
  rw [qZeta_single_of_isQZeroWord isQZeroWord_one, one_smul]
  have h1 : (⟨(1 : QWord), isQZeroWord_imp_one isQZeroWord_one⟩ :
      {w : QWord // IsQOneWord w}) = qOneIndexEquiv [] := rfl
  rw [h1, Equiv.symm_apply_apply, qMzv_nil]

lemma qZeta_qOneIndex {ks : List ℕ} (hks : IsAdmissibleQIndex ks) :
    qZeta (MonoidAlgebra.single (qOneIndexEquiv ks).1 1) = qMzv ks := by
  have hw : IsQZeroWord (qOneIndexEquiv ks).1 := (isQZeroWord_qOneIndexEquiv_iff ks).mpr hks
  rw [qZeta_single_of_isQZeroWord hw, one_smul, Equiv.symm_apply_apply]

end QMZVDef

/-! ### Section 3: $q$-Stuffle Product $\ast_q$ and Proposition `qst:hom` -/

section QStuffle

/-- Index-level $q$-stuffle product with $e_k \diamond_q e_l = e_{k+l}$. -/
def indexQStuffle : List ℕ → List ℕ → List (List ℕ)
  | [], bs => [bs]
  | a :: as, [] => [a :: as]
  | a :: as, b :: bs =>
    (indexQStuffle as (b :: bs)).map (a :: ·) ++
      (indexQStuffle (a :: as) bs).map (b :: ·) ++
      (indexQStuffle as bs).map ((a + b) :: ·)

@[simp] lemma indexQStuffle_nil_left (bs : List ℕ) : indexQStuffle [] bs = [bs] := by
  simp [indexQStuffle]
@[simp] lemma indexQStuffle_nil_right (as : List ℕ) : indexQStuffle as [] = [as] := by
  cases as <;> simp [indexQStuffle]
@[simp] lemma indexQStuffle_cons_cons (a b : ℕ) (as bs : List ℕ) :
    indexQStuffle (a :: as) (b :: bs) =
      (indexQStuffle as (b :: bs)).map (a :: ·) ++
        (indexQStuffle (a :: as) bs).map (b :: ·) ++
        (indexQStuffle as bs).map ((a + b) :: ·) := by simp [indexQStuffle]

lemma indexQStuffle_comm_perm (as bs : List ℕ) :
    List.Perm (indexQStuffle as bs) (indexQStuffle bs as) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ihas =>
    induction bs with
    | nil => simp
    | cons b bs ihbs =>
      have h2 := (((ihas (b :: bs)).map (a :: ·)).append (ihbs.map (b :: ·))).append
        ((ihas bs).map ((a + b) :: ·))
      rw [← Multiset.coe_eq_coe] at h2 ⊢
      simp only [indexQStuffle_cons_cons, add_comm a b, ← Multiset.coe_add] at h2 ⊢
      rw [h2]; abel

private lemma multiset_flatMap_append_fn {α β : Type*} (l : List α) (f g : α → List β) :
    (l.flatMap (fun x ↦ f x ++ g x) : Multiset β) =
      (l.flatMap f : Multiset β) + (l.flatMap g : Multiset β) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, ← Multiset.coe_add, ih]; abel

lemma indexQStuffle_assoc_perm (as bs cs : List ℕ) :
    List.Perm ((indexQStuffle as bs).flatMap (indexQStuffle · cs))
      ((indexQStuffle bs cs).flatMap (indexQStuffle as ·)) := by
  have map_perm (c : ℕ) {L1 L2 : List (List ℕ)} (h : List.Perm L1 L2) :
      ((L1.map (c :: ·) : Multiset (List ℕ))) = (L2.map (c :: ·) : Multiset (List ℕ)) :=
    congrArg (Multiset.map (c :: ·)) (Multiset.coe_eq_coe.mpr h)
  induction as generalizing bs cs with
  | nil => simp
  | cons a as ihas =>
    induction bs generalizing cs with
    | nil => simp
    | cons b bs ihbs =>
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        have hc_lhs :
            (((indexQStuffle as (b :: bs)).flatMap (fun x ↦ indexQStuffle (a :: x) cs)).map
                (c :: ·) : Multiset (List ℕ)) +
              (((indexQStuffle (a :: as) bs).flatMap (fun x ↦ indexQStuffle (b :: x) cs)).map
                (c :: ·) : Multiset (List ℕ)) +
              (((indexQStuffle as bs).flatMap (fun x ↦ indexQStuffle ((a + b) :: x) cs)).map
                (c :: ·) : Multiset (List ℕ)) =
              (((indexQStuffle (a :: as) (b :: bs)).flatMap (indexQStuffle · cs)).map
                (c :: ·) : Multiset (List ℕ)) := by
          simp only [indexQStuffle_cons_cons, List.flatMap_append, List.flatMap_map,
            List.map_append, ← Multiset.coe_add]
        have ha_rhs :
            (((indexQStuffle (b :: bs) (c :: cs)).flatMap (indexQStuffle as ·)).map
                (a :: ·) : Multiset (List ℕ)) =
              (((indexQStuffle bs (c :: cs)).flatMap (fun x ↦ indexQStuffle as (b :: x))).map
                (a :: ·) : Multiset (List ℕ)) +
              (((indexQStuffle (b :: bs) cs).flatMap (fun x ↦ indexQStuffle as (c :: x))).map
                (a :: ·) : Multiset (List ℕ)) +
              (((indexQStuffle bs cs).flatMap (fun x ↦ indexQStuffle as ((b + c) :: x))).map
                (a :: ·) : Multiset (List ℕ)) := by
          simp only [indexQStuffle_cons_cons, List.flatMap_append, List.flatMap_map,
            List.map_append, ← Multiset.coe_add]
        rw [← Multiset.coe_eq_coe]
        simp only [indexQStuffle_cons_cons, List.flatMap_append, List.flatMap_map,
          multiset_flatMap_append_fn, ← List.map_flatMap, ← Multiset.coe_add, add_assoc]
        rw [map_perm a (ihas (b :: bs) (c :: cs)), map_perm b (ihbs (c :: cs)),
          map_perm (a + b) (ihas bs (c :: cs)), map_perm (a + c) (ihas (b :: bs) cs),
          map_perm (b + c) (ihbs cs), map_perm (a + (b + c)) (ihas bs cs)]
        rw [(map_perm c ihcs).symm, ← hc_lhs, ha_rhs]; abel

lemma isAdmissibleQIndex_of_mem_indexQStuffle {as bs cs : List ℕ}
    (has : IsAdmissibleQIndex as) (hbs : IsAdmissibleQIndex bs)
    (hcs : cs ∈ indexQStuffle as bs) : IsAdmissibleQIndex cs := by
  cases as with
  | nil => simp only [indexQStuffle_nil_left, List.mem_singleton] at hcs; rwa [hcs]
  | cons a as' =>
    cases bs with
    | nil => simp only [indexQStuffle_nil_right, List.mem_singleton] at hcs; rwa [hcs]
    | cons b bs' =>
      rw [isAdmissibleQIndex_cons] at has hbs
      simp only [indexQStuffle_cons_cons, List.mem_append, List.mem_map] at hcs
      rcases hcs with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
      · rw [isAdmissibleQIndex_cons]; exact has
      · rw [isAdmissibleQIndex_cons]; exact hbs
      · rw [isAdmissibleQIndex_cons]; omega

/-- The $\mathcal{C}$-bilinear $q$-stuffle product $\ast_q$ on $\widehat{\mathfrak{H}}$. -/
noncomputable def qStuffle :
    QAlgebra →ₗ[LaurentPolynomial ℚ] QAlgebra →ₗ[LaurentPolynomial ℚ] QAlgebra :=
  qBilinearLift fun u v ↦
    if hu : IsQOneWord u then
      if hv : IsQOneWord v then
        ((indexQStuffle (qOneIndexEquiv.symm ⟨u, hu⟩) (qOneIndexEquiv.symm ⟨v, hv⟩)).map
          fun cs ↦ MonoidAlgebra.single (qOneIndexEquiv cs).1 1).sum
      else 0
    else 0

lemma qStuffle_def : qStuffle = qBilinearLift fun u v ↦
    if hu : IsQOneWord u then
      if hv : IsQOneWord v then
        ((indexQStuffle (qOneIndexEquiv.symm ⟨u, hu⟩) (qOneIndexEquiv.symm ⟨v, hv⟩)).map
          fun cs ↦ MonoidAlgebra.single (qOneIndexEquiv cs).1 1).sum
      else 0
    else 0 := rfl

lemma qStuffle_single_oneWord {u v : QWord} (hu : IsQOneWord u) (hv : IsQOneWord v)
    (c d : LaurentPolynomial ℚ) :
    qStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((indexQStuffle (qOneIndexEquiv.symm ⟨u, hu⟩) (qOneIndexEquiv.symm ⟨v, hv⟩)).map
        fun cs ↦ MonoidAlgebra.single (qOneIndexEquiv cs).1 1).sum := by
  rw [qStuffle_def, qBilinearLift_single]; split_ifs; rfl

lemma qStuffle_single_not_oneWord {u v : QWord} (h : ¬ IsQOneWord u ∨ ¬ IsQOneWord v)
    (c d : LaurentPolynomial ℚ) :
    qStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) = 0 := by
  rw [qStuffle_def, qBilinearLift_single]
  split_ifs with hu hv
  · exact h.elim (fun h' ↦ absurd hu h') (fun h' ↦ absurd hv h')
  · exact smul_zero _
  · exact smul_zero _

private lemma qStuffle_left_single_not_oneWord {u : QWord} (hu : ¬ IsQOneWord u)
    (c : LaurentPolynomial ℚ) (g : QAlgebra) : qStuffle (MonoidAlgebra.single u c) g = 0 :=
  monoidAlgebra_ext_single (qStuffle (MonoidAlgebra.single u c)) 0
    (fun _ d ↦ qStuffle_single_not_oneWord (Or.inl hu) c d) g

private lemma qStuffle_right_single_not_oneWord (f : QAlgebra) {v : QWord}
    (hv : ¬ IsQOneWord v) (d : LaurentPolynomial ℚ) :
    qStuffle f (MonoidAlgebra.single v d) = 0 :=
  monoidAlgebra_ext_single (qStuffle.flip (MonoidAlgebra.single v d)) 0
    (fun _ c ↦ qStuffle_single_not_oneWord (Or.inr hv) c d) f

lemma qStuffle_one_left {f : QAlgebra} (hf : f ∈ QHatOne) : qStuffle 1 f = f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f]
  change qStuffle (MonoidAlgebra.single 1 1) (f.coeff.sum _) = _
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have h1 : IsQOneWord 1 := isQOneWord_one
  have hv1 : IsQOneWord v := mem_qHatOne_iff.mp hf v (Finsupp.mem_support_iff.mp hv)
  have heq : qOneIndexEquiv.symm ⟨(1 : QWord), h1⟩ = [] := qOneIndexEquiv.symm_apply_eq.mpr rfl
  rw [qStuffle_single_oneWord h1 hv1, one_mul, heq, indexQStuffle_nil_left,
    List.map_singleton, List.sum_singleton, Equiv.apply_symm_apply]
  dsimp only; rw [← single_eq_smul_one]

lemma qStuffle_one_right {f : QAlgebra} (hf : f ∈ QHatOne) : qStuffle f 1 = f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f]
  change qStuffle (f.coeff.sum _) (MonoidAlgebra.single 1 1) = _
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have h1 : IsQOneWord 1 := isQOneWord_one
  have hu1 : IsQOneWord u := mem_qHatOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have heq : qOneIndexEquiv.symm ⟨(1 : QWord), h1⟩ = [] := qOneIndexEquiv.symm_apply_eq.mpr rfl
  rw [qStuffle_single_oneWord hu1 h1, mul_one, heq, indexQStuffle_nil_right,
    List.map_singleton, List.sum_singleton, Equiv.apply_symm_apply]
  dsimp only; rw [← single_eq_smul_one]

/-- Defining $q$-stuffle recurrence
$e_k w \ast_q e_l v = e_k(w \ast_q e_l v) + e_l(e_k w \ast_q v) + e_{k+l}(w \ast_q v)$. -/
theorem qStuffle_qGenE_cons_cons (k l : ℕ) (as bs : List ℕ) :
    qStuffle (MonoidAlgebra.single (qOneIndexEquiv (k :: as)).1 1)
        (MonoidAlgebra.single (qOneIndexEquiv (l :: bs)).1 1) =
      qGenE k * qStuffle (MonoidAlgebra.single (qOneIndexEquiv as).1 1)
          (MonoidAlgebra.single (qOneIndexEquiv (l :: bs)).1 1) +
        qGenE l * qStuffle (MonoidAlgebra.single (qOneIndexEquiv (k :: as)).1 1)
          (MonoidAlgebra.single (qOneIndexEquiv bs).1 1) +
        qGenE (k + l) * qStuffle (MonoidAlgebra.single (qOneIndexEquiv as).1 1)
          (MonoidAlgebra.single (qOneIndexEquiv bs).1 1) := by
  have hmul (c : ℕ) (L : List (List ℕ)) :
      ((L.map (c :: ·)).map fun cs ↦
        MonoidAlgebra.single (qOneIndexEquiv cs).1 (1 : LaurentPolynomial ℚ)).sum =
        qGenE c * (L.map fun cs ↦
          MonoidAlgebra.single (qOneIndexEquiv cs).1 (1 : LaurentPolynomial ℚ)).sum := by
    induction L with
    | nil => simp
    | cons cs rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih, single_qOneIndex_cons]
  rw [qStuffle_single_oneWord (qOneIndexEquiv (k :: as)).2 (qOneIndexEquiv (l :: bs)).2,
    qStuffle_single_oneWord (qOneIndexEquiv as).2 (qOneIndexEquiv (l :: bs)).2,
    qStuffle_single_oneWord (qOneIndexEquiv (k :: as)).2 (qOneIndexEquiv bs).2,
    qStuffle_single_oneWord (qOneIndexEquiv as).2 (qOneIndexEquiv bs).2]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply, one_mul, one_smul,
    indexQStuffle_cons_cons, List.map_append, List.sum_append, hmul]

private lemma qStuffle_single_comm (u v : QWord) (c d : LaurentPolynomial ℚ) :
    qStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      qStuffle (MonoidAlgebra.single v d) (MonoidAlgebra.single u c) := by
  by_cases hu : IsQOneWord u
  · by_cases hv : IsQOneWord v
    · rw [qStuffle_single_oneWord hu hv, qStuffle_single_oneWord hv hu, mul_comm c d]
      exact congrArg ((d * c) • ·) ((indexQStuffle_comm_perm _ _).map fun cs ↦
        MonoidAlgebra.single (qOneIndexEquiv cs).1 (1 : LaurentPolynomial ℚ)).sum_eq
    · rw [qStuffle_single_not_oneWord (Or.inr hv), qStuffle_single_not_oneWord (Or.inl hv)]
  · rw [qStuffle_single_not_oneWord (Or.inl hu), qStuffle_single_not_oneWord (Or.inr hu)]

/-- Commutativity of the $q$-stuffle product $\ast_q$ on $\widehat{\mathfrak{H}}$. -/
theorem qStuffle_comm (f g : QAlgebra) : qStuffle f g = qStuffle g f :=
  monoidAlgebra_ext_single (qStuffle.flip g) (qStuffle g) (fun u c ↦
    monoidAlgebra_ext_single (qStuffle (MonoidAlgebra.single u c))
      (qStuffle.flip (MonoidAlgebra.single u c))
      (fun v d ↦ qStuffle_single_comm u v c d) g) f

private lemma qStuffle_single_assoc (u v w : QWord) (c d e : LaurentPolynomial ℚ) :
    qStuffle (qStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d))
        (MonoidAlgebra.single w e) =
      qStuffle (MonoidAlgebra.single u c)
        (qStuffle (MonoidAlgebra.single v d) (MonoidAlgebra.single w e)) := by
  by_cases hu : IsQOneWord u
  · by_cases hv : IsQOneWord v
    · by_cases hw : IsQOneWord w
      · have hmapL (L : List (List ℕ)) :
            qStuffle ((L.map fun cs ↦
                MonoidAlgebra.single (qOneIndexEquiv cs).1 (1 : LaurentPolynomial ℚ)).sum)
              (MonoidAlgebra.single w 1) =
              ((L.flatMap (indexQStuffle · (qOneIndexEquiv.symm ⟨w, hw⟩))).map fun ds ↦
                MonoidAlgebra.single (qOneIndexEquiv ds).1 (1 : LaurentPolynomial ℚ)).sum := by
          induction L with
          | nil => simp
          | cons cs rest ih =>
            simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih,
              List.flatMap_cons, List.map_append, List.sum_append]
            rw [qStuffle_single_oneWord (qOneIndexEquiv cs).2 hw, one_mul, one_smul,
              Subtype.coe_eta, Equiv.symm_apply_apply]
        have hmapR (L : List (List ℕ)) :
            qStuffle (MonoidAlgebra.single u 1) ((L.map fun cs ↦
                MonoidAlgebra.single (qOneIndexEquiv cs).1 (1 : LaurentPolynomial ℚ)).sum) =
              ((L.flatMap (indexQStuffle (qOneIndexEquiv.symm ⟨u, hu⟩) ·)).map fun ds ↦
                MonoidAlgebra.single (qOneIndexEquiv ds).1 (1 : LaurentPolynomial ℚ)).sum := by
          induction L with
          | nil => simp
          | cons cs rest ih =>
            simp only [List.map_cons, List.sum_cons, map_add, ih,
              List.flatMap_cons, List.map_append, List.sum_append]
            rw [qStuffle_single_oneWord hu (qOneIndexEquiv cs).2, one_mul, one_smul,
              Subtype.coe_eta, Equiv.symm_apply_apply]
        have hcoeff : c * d * e = d * e * c := by ring
        rw [qStuffle_single_oneWord hu hv, qStuffle_single_oneWord hv hw, map_smul,
          LinearMap.smul_apply, map_smul, single_eq_smul_one w e, map_smul,
          single_eq_smul_one u c, map_smul, LinearMap.smul_apply, hmapL, hmapR,
          smul_smul, smul_smul, hcoeff]
        exact congrArg ((d * e * c) • ·) ((indexQStuffle_assoc_perm _ _ _).map fun ds ↦
          MonoidAlgebra.single (qOneIndexEquiv ds).1 (1 : LaurentPolynomial ℚ)).sum_eq
      · rw [qStuffle_right_single_not_oneWord _ hw,
          qStuffle_single_not_oneWord (Or.inr hw), map_zero]
    · rw [qStuffle_single_not_oneWord (Or.inr hv), map_zero, LinearMap.zero_apply,
        qStuffle_single_not_oneWord (Or.inl hv), map_zero]
  · rw [qStuffle_single_not_oneWord (Or.inl hu), map_zero, LinearMap.zero_apply,
      qStuffle_left_single_not_oneWord hu]

/-- Associativity of the $q$-stuffle product $\ast_q$ on $\widehat{\mathfrak{H}}$. -/
theorem qStuffle_assoc (f g h : QAlgebra) :
    qStuffle (qStuffle f g) h = qStuffle f (qStuffle g h) := by
  have h2 (u v : QWord) (c d : LaurentPolynomial ℚ) :
      qStuffle (qStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d)) h =
        qStuffle (MonoidAlgebra.single u c) (qStuffle (MonoidAlgebra.single v d) h) :=
    monoidAlgebra_ext_single
      (qStuffle (qStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d)))
      ((qStuffle (MonoidAlgebra.single u c)).comp (qStuffle (MonoidAlgebra.single v d)))
      (fun w e ↦ qStuffle_single_assoc u v w c d e) h
  have h1 (u : QWord) (c : LaurentPolynomial ℚ) :
      qStuffle (qStuffle (MonoidAlgebra.single u c) g) h =
        qStuffle (MonoidAlgebra.single u c) (qStuffle g h) := by
    rw [← MonoidAlgebra.sum_coeff_single g]; simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun v _ ↦ h2 u v c (g.coeff v)
  rw [← MonoidAlgebra.sum_coeff_single f]; simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun u _ ↦ h1 u (f.coeff u)

private lemma list_sum_mem_qSubmodule {S : Submodule (LaurentPolynomial ℚ) QAlgebra} :
    ∀ (L : List QAlgebra), (∀ x ∈ L, x ∈ S) → L.sum ∈ S
  | [], _ => S.zero_mem
  | x :: xs, h =>
    S.add_mem (h x (by simp)) (list_sum_mem_qSubmodule xs fun y hy ↦ h y (by simp [hy]))

/-- Closure of $\widehat{\mathfrak{H}}^1$ under $\ast_q$. -/
theorem qStuffle_mem_qHatOne (f g : QAlgebra) : qStuffle f g ∈ QHatOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun u _ ↦ ?_
  by_cases hu : IsQOneWord u
  · by_cases hv : IsQOneWord v
    · rw [qStuffle_single_oneWord hu hv]
      refine Submodule.smul_mem _ _ (list_sum_mem_qSubmodule _ fun w hw ↦ ?_)
      rcases List.mem_map.mp hw with ⟨cs, _, rfl⟩
      exact single_mem_qHatOne (qOneIndexEquiv cs).2 _
    · rw [qStuffle_single_not_oneWord (Or.inr hv)]; exact Submodule.zero_mem _
  · rw [qStuffle_single_not_oneWord (Or.inl hu)]; exact Submodule.zero_mem _

/-- Closure of $\widehat{\mathfrak{H}}^0$ under $\ast_q$. -/
theorem qStuffle_mem_qHatZero {f g : QAlgebra} (hf : f ∈ QHatZero) (hg : g ∈ QHatZero) :
    qStuffle f g ∈ QHatZero := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v hv ↦ Submodule.sum_mem _ fun u hu ↦ ?_
  have hu0 : IsQZeroWord u := mem_qHatZero_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv0 : IsQZeroWord v := mem_qHatZero_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  rw [qStuffle_single_oneWord (isQZeroWord_imp_one hu0) (isQZeroWord_imp_one hv0)]
  refine Submodule.smul_mem _ _ (list_sum_mem_qSubmodule _ fun w hw ↦ ?_)
  rcases List.mem_map.mp hw with ⟨cs, hcs, rfl⟩
  refine single_mem_qHatZero ((isQZeroWord_qOneIndexEquiv_iff cs).mpr ?_) _
  exact isAdmissibleQIndex_of_mem_indexQStuffle
    ((isQZeroWord_qOneIndexEquiv_iff _).mp (by simpa using hu0))
    ((isQZeroWord_qOneIndexEquiv_iff _).mp (by simpa using hv0)) hcs

private lemma sum_range_mul_sum_range (f g : ℕ → PowerSeries ℚ) (B : ℕ) :
    (∑ m0 ∈ Finset.range B, f m0) * (∑ n0 ∈ Finset.range B, g n0) =
      (∑ m0 ∈ Finset.range B, f m0 * ∑ n0 ∈ Finset.range m0, g n0) +
        (∑ n0 ∈ Finset.range B, g n0 * ∑ m0 ∈ Finset.range n0, f m0) +
        ∑ m0 ∈ Finset.range B, f m0 * g m0 := by
  rw [Finset.sum_mul_sum]
  have hsplit (m0 n0 : ℕ) :
      f m0 * g n0 = (if n0 < m0 then f m0 * g n0 else 0) +
        (if m0 < n0 then f m0 * g n0 else 0) + (if m0 = n0 then f m0 * g n0 else 0) := by
    rcases lt_trichotomy m0 n0 with h | rfl | h
    · simp [h, Nat.not_lt_of_gt h, Nat.ne_of_lt h]
    · simp
    · simp [h, Nat.not_lt_of_gt h, Nat.ne_of_gt h]
  conv_lhs => arg 2; ext m0; arg 2; ext n0; rw [hsplit]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun m0 hm0 ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n0; have hm0B : m0 < B := Finset.mem_range.mp hm0
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h hm0B, h⟩⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n0 hn0 ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]; simp_rw [mul_comm (g n0)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m0; have hn0B : n0 < B := Finset.mem_range.mp hn0
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h hn0B, h⟩⟩
  · exact Finset.sum_congr rfl fun m0 hm0 ↦ by simp [hm0]

private lemma qMzvBound_mul_qMzvBound_aux :
    ∀ (n : ℕ) (as bs : List ℕ) (B : ℕ), as.length + bs.length ≤ n →
      qMzvBound B as * qMzvBound B bs = ((indexQStuffle as bs).map (qMzvBound B)).sum
  | 0, as, bs, B, hlen => by
    have has : as = [] := List.eq_nil_of_length_eq_zero (by omega); subst has; simp
  | n + 1, [], bs, B, _ => by simp
  | n + 1, a :: as, [], B, _ => by simp
  | n + 1, a :: as, b :: bs, B, hlen => by
    have hmap (c : ℕ) (L : List (List ℕ)) :
        ∑ m0 ∈ Finset.range B, qSingleTerm c m0 * (L.map (qMzvBound m0)).sum =
          ((L.map (c :: ·)).map (qMzvBound B)).sum := by
      induction L with
      | nil => simp
      | cons cs rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih,
          qMzvBound_cons]
    rw [qMzvBound_cons, qMzvBound_cons, sum_range_mul_sum_range]
    simp_rw [← qMzvBound_cons, mul_assoc (qSingleTerm _ _)]
    have h1 (m0 : ℕ) : qMzvBound m0 as * qMzvBound m0 (b :: bs) =
        ((indexQStuffle as (b :: bs)).map (qMzvBound m0)).sum :=
      qMzvBound_mul_qMzvBound_aux n as (b :: bs) m0 (by simp at hlen ⊢; omega)
    have h2 (n0 : ℕ) : qMzvBound n0 bs * qMzvBound n0 (a :: as) =
        ((indexQStuffle (a :: as) bs).map (qMzvBound n0)).sum := by
      rw [mul_comm]; exact qMzvBound_mul_qMzvBound_aux n (a :: as) bs n0 (by simp at hlen ⊢; omega)
    have h3 (m0 : ℕ) :
        qSingleTerm a m0 * (qMzvBound m0 as * (qSingleTerm b m0 * qMzvBound m0 bs)) =
          qSingleTerm (a + b) m0 * ((indexQStuffle as bs).map (qMzvBound m0)).sum := by
      have hmul : qSingleTerm a m0 * (qMzvBound m0 as * (qSingleTerm b m0 * qMzvBound m0 bs)) =
          (qSingleTerm a m0 * qSingleTerm b m0) * (qMzvBound m0 as * qMzvBound m0 bs) := by ring
      rw [hmul, qSingleTerm_add,
        qMzvBound_mul_qMzvBound_aux n as bs m0 (by simp at hlen ⊢; omega)]
    simp_rw [h1, h2, h3, hmap, indexQStuffle_cons_cons, List.map_append, List.sum_append]

private lemma qMzv_mul_qMzv {as bs : List ℕ}
    (has : IsAdmissibleQIndex as) (hbs : IsAdmissibleQIndex bs) :
    qMzv as * qMzv bs = ((indexQStuffle as bs).map qMzv).sum := by
  ext N
  have hsum_coeff (L : List (List ℕ)) (hL : ∀ cs ∈ L, IsAdmissibleQIndex cs) :
      PowerSeries.coeff N ((L.map qMzv).sum) =
        PowerSeries.coeff N ((L.map (qMzvBound (N + 1))).sum) := by
    induction L with
    | nil => simp
    | cons cs rest ih =>
      simp only [List.map_cons, List.sum_cons, map_add]
      rw [coeff_qMzv_eq_coeff_qMzvBound le_rfl (hL cs (by simp)),
        ih fun ds hds ↦ hL ds (List.mem_cons_of_mem cs hds)]
  have hmul_coeff :
      PowerSeries.coeff N (qMzv as * qMzv bs) =
        PowerSeries.coeff N (qMzvBound (N + 1) as * qMzvBound (N + 1) bs) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij' := Finset.mem_antidiagonal.mp hij
    rw [coeff_qMzv_eq_coeff_qMzvBound (N := N) (by omega) has,
      coeff_qMzv_eq_coeff_qMzvBound (N := N) (by omega) hbs]
  rw [hmul_coeff,
    qMzvBound_mul_qMzvBound_aux (as.length + bs.length) as bs (N + 1) le_rfl,
    hsum_coeff _ fun cs hcs ↦ isAdmissibleQIndex_of_mem_indexQStuffle has hbs hcs]

/-- Multiplicativity of $\zeta_q$ with respect to the $q$-stuffle product: for all
$w, u \in \widehat{\mathfrak{H}}^0$, $\zeta_q(w)\zeta_q(u) = \zeta_q(w \ast_q u)$. -/
theorem qZeta_qStuffle {w u : QAlgebra} (hw : w ∈ QHatZero) (hu : u ∈ QHatZero) :
    qZeta w * qZeta u = qZeta (qStuffle w u) := by
  have hsingle (a b : QWord) (ha : IsQZeroWord a) (hb : IsQZeroWord b)
      (c d : LaurentPolynomial ℚ) :
      qZeta (MonoidAlgebra.single a c) * qZeta (MonoidAlgebra.single b d) =
        qZeta (qStuffle (MonoidAlgebra.single a c) (MonoidAlgebra.single b d)) := by
    have ha1 : IsQOneWord a := isQZeroWord_imp_one ha
    have hb1 : IsQOneWord b := isQZeroWord_imp_one hb
    let as := qOneIndexEquiv.symm ⟨a, ha1⟩
    let bs := qOneIndexEquiv.symm ⟨b, hb1⟩
    have has : IsAdmissibleQIndex as :=
      (isQZeroWord_qOneIndexEquiv_iff as).mp (by simpa [as] using ha)
    have hbs : IsAdmissibleQIndex bs :=
      (isQZeroWord_qOneIndexEquiv_iff bs).mp (by simpa [bs] using hb)
    rw [qZeta_single_of_isQZeroWord ha, qZeta_single_of_isQZeroWord hb,
      qStuffle_single_oneWord ha1 hb1, map_smul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, qMzv_mul_qMzv has hbs]
    congr 1
    have hmap (L : List (List ℕ)) (hL : ∀ cs ∈ L, IsAdmissibleQIndex cs) :
        qZeta ((L.map fun cs ↦
          MonoidAlgebra.single (qOneIndexEquiv cs).1 (1 : LaurentPolynomial ℚ)).sum) =
          (L.map qMzv).sum := by
      induction L with
      | nil => simp
      | cons cs rest ih =>
        simp only [List.map_cons, List.sum_cons, map_add, qZeta_qOneIndex (hL cs (by simp)),
          ih fun ds hds ↦ hL ds (List.mem_cons_of_mem cs hds)]
    exact (hmap _ fun cs hcs ↦ isAdmissibleQIndex_of_mem_indexQStuffle has hbs hcs).symm
  have hleft (a : QWord) (ha : IsQZeroWord a) (c : LaurentPolynomial ℚ) :
      qZeta (MonoidAlgebra.single a c) * qZeta u =
        qZeta (qStuffle (MonoidAlgebra.single a c) u) := by
    rw [← MonoidAlgebra.sum_coeff_single u]; simp only [Finsupp.sum, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun b hb ↦
      hsingle a b ha (mem_qHatZero_iff.mp hu b (Finsupp.mem_support_iff.mp hb)) c (u.coeff b)
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, Finset.sum_mul, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a ha ↦
    hleft a (mem_qHatZero_iff.mp hw a (Finsupp.mem_support_iff.mp ha)) (w.coeff a)

end QStuffle

/-! ### Section 4: Multiple $q$-Polylogarithms $\mathrm{Li}^q$ and Action on $\mathbb{Q}[[q, z]]$ -/

section MultipleQPolylog

/-- Extended multiple $q$-polylogarithm
$\mathrm{Li}^q_{k_1, \dots, k_r}(z) = \sum_{m_1 > \dots > m_r > 0} z^{m_1}
\prod_{j=1}^r \frac{q^{k_j m_j}}{[m_j]_q^{k_j}} \in \mathbb{Q}[[q, z]]$,
with $\mathrm{Li}^q_{\mathbf{1}}(z) = 1$. -/
noncomputable def qPolylog : List ℕ → PowerSeries (PowerSeries ℚ)
  | [] => 1
  | k :: rest =>
    PowerSeries.mk fun m ↦ match m with | 0 => 0 | m0 + 1 => qSingleTerm k m0 * qMzvBound m0 rest

@[simp] lemma qPolylog_nil : qPolylog [] = 1 := rfl
@[simp] lemma qPolylog_cons_coeff_zero (k : ℕ) (rest : List ℕ) :
    PowerSeries.coeff 0 (qPolylog (k :: rest)) = 0 := by simp [qPolylog]
@[simp] lemma qPolylog_cons_coeff_succ (k m0 : ℕ) (rest : List ℕ) :
    PowerSeries.coeff (m0 + 1) (qPolylog (k :: rest)) =
      qSingleTerm k m0 * qMzvBound m0 rest := by simp [qPolylog]

/-- The $\mathcal{C}$-linear map $\mathrm{Li}^q : \widehat{\mathfrak{H}} \to \mathbb{Q}[[q, z]]$
sending $e_{k_1}\cdots e_{k_r} \mapsto \mathrm{Li}^q_{k_1,\dots,k_r}(z)$, $\mathbf{1} \mapsto 1$. -/
noncomputable def qLi : QAlgebra →ₗ[LaurentPolynomial ℚ] PowerSeries (PowerSeries ℚ) :=
  qLinearLift fun w ↦
    if h : IsQOneWord w then qPolylog (qOneIndexEquiv.symm ⟨w, h⟩) else 0

lemma qLi_def : qLi = qLinearLift fun w ↦
    if h : IsQOneWord w then qPolylog (qOneIndexEquiv.symm ⟨w, h⟩) else 0 := rfl

lemma qLi_single_oneWord {w : QWord} (hw : IsQOneWord w) (c : LaurentPolynomial ℚ) :
    qLi (MonoidAlgebra.single w c) = c • qPolylog (qOneIndexEquiv.symm ⟨w, hw⟩) := by
  rw [qLi_def, qLinearLift_single]; split_ifs; rfl

lemma qLi_single_not_oneWord {w : QWord} (hw : ¬ IsQOneWord w) (c : LaurentPolynomial ℚ) :
    qLi (MonoidAlgebra.single w c) = 0 := by
  rw [qLi_def, qLinearLift_single]; split_ifs; exact smul_zero c

@[simp] lemma qLi_one : qLi 1 = 1 := by
  change qLi (MonoidAlgebra.single 1 1) = 1
  rw [qLi_single_oneWord isQOneWord_one, one_smul]
  have h1 : (⟨(1 : QWord), isQOneWord_one⟩ : {w : QWord // IsQOneWord w}) = qOneIndexEquiv [] := rfl
  rw [h1, Equiv.symm_apply_apply, qPolylog_nil]

lemma qLi_qOneIndex (ks : List ℕ) :
    qLi (MonoidAlgebra.single (qOneIndexEquiv ks).1 1) = qPolylog ks := by
  rw [qLi_single_oneWord (qOneIndexEquiv ks).2, one_smul, Equiv.symm_apply_apply]

/-- Action of the letter $a$ on $\mathbb{Q}[[q, z]]$:
$(a \cdot g)_m = \frac{q^m}{[m]_q} g_m$ for $m \ge 1$ and $0$ at $m = 0$,
corresponding to $(1 - q) \sum_{j=1}^\infty g|_{z = q^j z}$ on $z\mathbb{Q}[[q, z]]$. -/
noncomputable def qActionA (g : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m ↦
    match m with
    | 0 => 0
    | m0 + 1 => (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) * PowerSeries.coeff (m0 + 1) g

@[simp] lemma qActionA_coeff_zero (g : PowerSeries (PowerSeries ℚ)) :
    PowerSeries.coeff 0 (qActionA g) = 0 := PowerSeries.coeff_mk 0 _
@[simp] lemma qActionA_coeff_succ (m0 : ℕ) (g : PowerSeries (PowerSeries ℚ)) :
    PowerSeries.coeff (m0 + 1) (qActionA g) =
      (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) * PowerSeries.coeff (m0 + 1) g :=
  PowerSeries.coeff_mk (m0 + 1) _

/-- Algebraic identity $(1 - q^m) \frac{q^m}{[m]_q} = (1 - q) q^m$ linking the geometric series
$(1 - q)\sum_{j=1}^\infty q^{jm}$ to `qActionA`. -/
theorem one_sub_X_pow_mul_qActionAFactor (m0 : ℕ) :
    (1 - PowerSeries.X ^ (m0 + 1)) * (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) =
      (1 - PowerSeries.X) * PowerSeries.X ^ (m0 + 1) := by
  rw [← one_sub_X_mul_qInt]
  calc
    ((1 - PowerSeries.X) * qInt (m0 + 1)) * (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹)
      = ((1 - PowerSeries.X) * PowerSeries.X ^ (m0 + 1)) *
          (qInt (m0 + 1) * (qInt (m0 + 1))⁻¹) := by ring
    _ = (1 - PowerSeries.X) * PowerSeries.X ^ (m0 + 1) := by rw [qInt_mul_inv, mul_one]

/-- The series $\frac{z}{1 - z} = \sum_{m \ge 1} z^m \in \mathbb{Q}[[q, z]]$. -/
noncomputable def qPosGeomZ : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else 1

/-- Identity $(1 - z) \cdot \mathrm{qPosGeomZ} = z$ in $\mathbb{Q}[[q, z]]$. -/
theorem one_sub_X_mul_qPosGeomZ :
    (1 - PowerSeries.X) * qPosGeomZ = PowerSeries.X := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
  cases m with
  | zero => simp [qPosGeomZ]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    cases k with
    | zero => simp [qPosGeomZ]
    | succ j => simp [qPosGeomZ]

/-- Action of the letter $b$ on $\mathbb{Q}[[q, z]]$:
$b \cdot g = \left(\sum_{m \ge 1} z^m\right) g = \frac{z}{1 - z} g$. -/
noncomputable def qActionB (g : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  qPosGeomZ * g

lemma qActionB_def (g : PowerSeries (PowerSeries ℚ)) : qActionB g = qPosGeomZ * g := rfl

@[simp] lemma qActionB_coeff_zero (g : PowerSeries (PowerSeries ℚ)) :
    PowerSeries.coeff 0 (qActionB g) = 0 := by
  rw [qActionB_def, PowerSeries.coeff_mul]; simp [qPosGeomZ]

@[simp] lemma qActionB_coeff_succ (m0 : ℕ) (g : PowerSeries (PowerSeries ℚ)) :
    PowerSeries.coeff (m0 + 1) (qActionB g) =
      ∑ j ∈ Finset.range (m0 + 1), PowerSeries.coeff j g := by
  rw [qActionB_def, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  dsimp only
  have hzero : PowerSeries.coeff 0 qPosGeomZ * PowerSeries.coeff (m0 + 1 - 0) g = 0 := by
    simp [qPosGeomZ]
  rw [hzero, add_zero]
  have hterm : ∑ j ∈ Finset.range (m0 + 1),
      PowerSeries.coeff (j + 1) qPosGeomZ * PowerSeries.coeff (m0 + 1 - (j + 1)) g =
      ∑ j ∈ Finset.range (m0 + 1), PowerSeries.coeff (m0 + 1 - 1 - j) g :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hidx : m0 + 1 - (j + 1) = m0 + 1 - 1 - j := by omega
      simp [qPosGeomZ, hidx]
  rw [hterm]; exact Finset.sum_range_reflect (fun j ↦ PowerSeries.coeff j g) (m0 + 1)

/-- $\mathcal{C}$-linear endomorphism corresponding to `qActionA`. -/
noncomputable def qActionALinear :
    PowerSeries (PowerSeries ℚ) →ₗ[LaurentPolynomial ℚ] PowerSeries (PowerSeries ℚ) where
  toFun := qActionA
  map_add' g h := by
    refine PowerSeries.ext fun m ↦ ?_
    cases m with
    | zero => simp only [map_add, qActionA_coeff_zero, add_zero]
    | succ m0 => simp only [qActionA_coeff_succ, map_add, mul_add]
  map_smul' c g := by
    refine PowerSeries.ext fun m ↦ ?_
    cases m with
    | zero => simp only [qActionA_coeff_zero, RingHom.id_apply, PowerSeries.coeff_smul, smul_zero]
    | succ m0 =>
      simp only [qActionA_coeff_succ, PowerSeries.coeff_smul, RingHom.id_apply]
      change _ * (algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) c * _) =
        algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) c * (_ * _)
      ring

/-- $\mathcal{C}$-linear endomorphism corresponding to `qActionB`. -/
noncomputable def qActionBLinear :
    PowerSeries (PowerSeries ℚ) →ₗ[LaurentPolynomial ℚ] PowerSeries (PowerSeries ℚ) where
  toFun := qActionB
  map_add' g h := by simp [qActionB_def, mul_add]
  map_smul' c g := by simp [qActionB_def, Algebra.mul_smul_comm]

/-- List-level action of words in $\{a, b\}^*$ on $\mathbb{Q}[[q, z]]$. -/
noncomputable def qListAction :
    List QLetter → PowerSeries (PowerSeries ℚ) →ₗ[LaurentPolynomial ℚ] PowerSeries (PowerSeries ℚ)
  | [] => LinearMap.id
  | .a :: xs => qActionALinear.comp (qListAction xs)
  | .b :: xs => qActionBLinear.comp (qListAction xs)

/-- Action of a word $w \in \{a, b\}^*$ on $\mathbb{Q}[[q, z]]$. -/
noncomputable def qWordAction (w : QWord) (g : PowerSeries (PowerSeries ℚ)) :
    PowerSeries (PowerSeries ℚ) := qListAction w.toList g

@[simp] lemma qWordAction_one (g : PowerSeries (PowerSeries ℚ)) : qWordAction 1 g = g := by
  simp [qWordAction, qListAction]
lemma qWordAction_of_a_mul (w : QWord) (g : PowerSeries (PowerSeries ℚ)) :
    qWordAction (FreeMonoid.of .a * w) g = qActionA (qWordAction w g) := by
  simp [qWordAction, qListAction, qActionALinear]
lemma qWordAction_of_b_mul (w : QWord) (g : PowerSeries (PowerSeries ℚ)) :
    qWordAction (FreeMonoid.of .b * w) g = qActionB (qWordAction w g) := by
  simp [qWordAction, qListAction, qActionBLinear]

lemma qWordAction_mul (u v : QWord) (g : PowerSeries (PowerSeries ℚ)) :
    qWordAction (u * v) g = qWordAction u (qWordAction v g) := by
  have hlist (l1 l2 : List QLetter) (x : PowerSeries (PowerSeries ℚ)) :
      qListAction (l1 ++ l2) x = qListAction l1 (qListAction l2 x) := by
    induction l1 with | nil => rfl | cons c cs ih => cases c <;> simp [qListAction, ih]
  simp only [qWordAction, FreeMonoid.toList_mul, hlist]

/-- The $\mathcal{C}$-linear action of $\widehat{\mathfrak{H}}$ on $\mathbb{Q}[[q, z]]$. -/
noncomputable def qAction :
    QAlgebra →ₗ[LaurentPolynomial ℚ]
      PowerSeries (PowerSeries ℚ) →ₗ[LaurentPolynomial ℚ] PowerSeries (PowerSeries ℚ) :=
  qLinearLift fun w ↦ qListAction w.toList

lemma qAction_def : qAction = qLinearLift fun w ↦ qListAction w.toList := rfl

lemma qAction_single (w : QWord) (c : LaurentPolynomial ℚ) (g : PowerSeries (PowerSeries ℚ)) :
    qAction (MonoidAlgebra.single w c) g = c • qWordAction w g := by
  rw [qAction_def, qLinearLift_single, LinearMap.smul_apply]; rfl

@[simp] lemma qAction_one (g : PowerSeries (PowerSeries ℚ)) : qAction 1 g = g := by
  change qAction (MonoidAlgebra.single 1 1) g = g
  rw [qAction_single, one_smul, qWordAction_one]

lemma qAction_mul (x y : QAlgebra) (g : PowerSeries (PowerSeries ℚ)) :
    qAction (x * y) g = qAction x (qAction y g) := by
  have hleft (u : QWord) (c : LaurentPolynomial ℚ) :
      qAction (MonoidAlgebra.single u c * y) g =
        qAction (MonoidAlgebra.single u c) (qAction y g) := by
    rw [← MonoidAlgebra.sum_coeff_single y]
    simp only [Finsupp.sum, Finset.mul_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, qAction_single, qAction_single, qAction_single]
    change (c * y.coeff v) • qWordAction (u * v) g =
      c • qListAction u.toList (y.coeff v • qWordAction v g)
    rw [map_smul, qWordAction_mul, smul_smul]; rfl
  rw [← MonoidAlgebra.sum_coeff_single x]
  simp only [Finsupp.sum, Finset.sum_mul, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun u _ ↦ hleft u (x.coeff u)

@[simp] lemma qAction_qGenA (g : PowerSeries (PowerSeries ℚ)) : qAction qGenA g = qActionA g := by
  rw [qGenA_def, qAction_single, one_smul, qWordAction]; simp [qListAction, qActionALinear]
@[simp] lemma qAction_qGenB (g : PowerSeries (PowerSeries ℚ)) : qAction qGenB g = qActionB g := by
  rw [qGenB_def, qAction_single, one_smul, qWordAction]; simp [qListAction, qActionBLinear]

lemma qAction_qGenA_pow (n : ℕ) (g : PowerSeries (PowerSeries ℚ)) :
    qAction (qGenA ^ n) g = qActionA^[n] g := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ', qAction_mul, qAction_qGenA, ih, Function.iterate_succ_apply']

/-- Action of $b$ prepends a $0$ index: $b \cdot \mathrm{Li}^q_{k_1, \dots, k_r}(z) =
\mathrm{Li}^q_{0, k_1, \dots, k_r}(z)$. -/
theorem qActionB_qPolylog (rest : List ℕ) : qActionB (qPolylog rest) = qPolylog (0 :: rest) := by
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero => simp
  | succ m0 =>
    rw [qActionB_coeff_succ, qPolylog_cons_coeff_succ, qSingleTerm_zero, one_mul]
    cases rest with
    | nil =>
      rw [qMzvBound_nil, qPolylog_nil, Finset.sum_range_succ']
      have hzero : ∀ j ∈ Finset.range m0,
          PowerSeries.coeff (j + 1) (1 : PowerSeries (PowerSeries ℚ)) = 0 := fun j _ ↦ by simp
      rw [Finset.sum_eq_zero hzero, zero_add]; simp
    | cons k rest' =>
      rw [qMzvBound_cons, Finset.sum_range_succ', qPolylog_cons_coeff_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ qPolylog_cons_coeff_succ k j rest'

/-- Action of $a$ increments the leading index:
$a \cdot \mathrm{Li}^q_{k_1, \dots, k_r}(z) = \mathrm{Li}^q_{k_1 + 1, \dots, k_r}(z)$. -/
theorem qActionA_qPolylog (k : ℕ) (rest : List ℕ) :
    qActionA (qPolylog (k :: rest)) = qPolylog ((k + 1) :: rest) := by
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero => simp
  | succ m0 =>
    rw [qActionA_coeff_succ, qPolylog_cons_coeff_succ, qPolylog_cons_coeff_succ, ← mul_assoc]
    congr 1
    have h1 : PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹ = qSingleTerm 1 m0 := by
      simp [qSingleTerm_def]
    rw [h1, qSingleTerm_add, add_comm 1 k]

private lemma qActionA_iterate_qPolylog (n k : ℕ) (rest : List ℕ) :
    qActionA^[n] (qPolylog (k :: rest)) = qPolylog ((k + n) :: rest) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, qActionA_qPolylog, ih]; ring_nf

/-- Left action of $a^{n-1}$ on $\mathrm{Li}^q_{1, k_2, \dots, k_r}(z)$: for all $n \ge 1$,
$a^{n-1} \mathrm{Li}^q_{1, k_2, \dots, k_r}(z) = \mathrm{Li}^q_{n, k_2, \dots, k_r}(z)$. -/
theorem qAction_qGenA_pow_qPolylog {n : ℕ} (hn : 1 ≤ n) (ks : List ℕ) :
    qAction (qGenA ^ (n - 1)) (qPolylog (1 :: ks)) = qPolylog (n :: ks) := by
  rw [qAction_qGenA_pow, qActionA_iterate_qPolylog, Nat.add_sub_of_le hn]

private lemma qAction_qOneIndex_one (ks : List ℕ) :
    qAction (MonoidAlgebra.single (qOneIndexEquiv ks).1 1) 1 = qPolylog ks := by
  induction ks with
  | nil => exact qAction_one 1
  | cons k rest ih =>
    rw [single_qOneIndex_cons, qAction_mul, ih, qGenE_def, qAction_mul, qAction_qGenB,
      qActionB_qPolylog, qAction_qGenA_pow, qActionA_iterate_qPolylog, zero_add]

/-- Action representation of extended multiple $q$-polylogarithms: for all
$w \in \widehat{\mathfrak{H}}^1$, $\mathrm{Li}^q_w = w \cdot 1$. -/
theorem qLi_eq_qAction_one {w : QAlgebra} (hw : w ∈ QHatOne) : qLi w = qAction w 1 := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single w]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu1 : IsQOneWord u := mem_qHatOne_iff.mp hw u (Finsupp.mem_support_iff.mp hu)
  rw [single_eq_smul_one u (w.coeff u), map_smul, map_smul, LinearMap.smul_apply]
  congr 1
  have hu_eq : u = (qOneIndexEquiv (qOneIndexEquiv.symm ⟨u, hu1⟩)).1 := by simp
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  rw [qLi_qOneIndex, qAction_qOneIndex_one]

end MultipleQPolylog

end Papers.arxiv_2303_12386
