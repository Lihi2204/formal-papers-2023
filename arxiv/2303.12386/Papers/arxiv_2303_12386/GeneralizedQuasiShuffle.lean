module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Quasi-Shuffle Products: Core Carriers, Classical Theory, and Duality

Formalization of Section 2.1 (abstract classical quasi-shuffle products, Definitions 2.1–2.2,
Theorems 2.3–2.4) and the core definitions, duality (Lemma 3.4), and commutativity of
Section 3.1 (generalized quasi-shuffle products) of Masataka Satoh, *Generalized quasi-shuffle
products* (`arXiv:2303.12386v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Structure theory (Lemmas 3.5 and 3.8, Propositions 3.6 and 3.7) and associativity
(Theorems 3.10 and 3.11) live in `Papers/arxiv_2303_12386/GeneralizedQuasiShuffleAssoc.lean`.

## Main declarations

- `WordAlgebra`, `wordAlgebraEquivFreeAlgebra`: $\mathcal{R}\langle L \rangle$ and `AlgEquiv`.
- `headOp`, `lastOp`, `tailOp`, `initOp`, `iterTailOp`: operators $F, \overline{F}, R,
  \overline{R}, R^k$.
- `genQuasiShuffle`, `revGenQuasiShuffle`: generalized quasi-shuffle $\hat{\shuffle}$ and dual
  $\overline{\shuffle}$.
- `genQuasiShuffle_eq_revGenQuasiShuffle`, `genQuasiShuffle_comm`: Lemma 3.4 and symmetry.
- `liftClassicalDia`, `quasiShuffle`, `revQuasiShuffle`, `quasiShuffle_eq_revQuasiShuffle`,
  `quasiShuffle_assoc`, `quasiShuffle_comm`, `quasiShuffleCommRing`, `quasiShuffleAlgebra`:
  Section 2.1 classical quasi-shuffle theory without monomiality restriction.

## Source correspondence

- Section 2.1 (Definitions 2.1–2.2, Theorems 2.3–2.4, `main.tex:243-268`):
  `liftClassicalDia`, `quasiShuffle`, `revQuasiShuffle`, `quasiShuffle_eq_revQuasiShuffle`,
  `quasiShuffle_assoc`, `quasiShuffle_comm`, `quasiShuffleCommRing`, `quasiShuffleAlgebra`.
- Section 3.1 (Definitions 3.2–3.3, Lemma 3.4, `main.tex:600-626`):
  `headOp`, `lastOp`, `tailOp`, `initOp`, `iterTailOp`, `genQuasiShuffle`, `revGenQuasiShuffle`,
  `genQuasiShuffle_eq_revGenQuasiShuffle`, `genQuasiShuffle_comm`.
-/

public section

namespace Papers.arxiv_2303_12386

section Carriers

/-- First-letter word map sending $\mathbf{1} \mapsto \mathbf{1}$ and $a u \mapsto a$. -/
def headWord {L : Type*} (w : FreeMonoid L) : FreeMonoid L :=
  match w.toList with | [] => 1 | a :: _ => FreeMonoid.of a
/-- Last-letter word map sending $\mathbf{1} \mapsto \mathbf{1}$ and $u a \mapsto a$. -/
def lastWord {L : Type*} (w : FreeMonoid L) : FreeMonoid L :=
  match w.toList.getLast? with | none => 1 | some a => FreeMonoid.of a
/-- Non-commutative word algebra $\mathcal{R}\langle L \rangle =
$\mathcal{R}[\mathrm{FreeMonoid}\,L]$. -/
abbrev WordAlgebra (R : Type*) [CommRing R] (L : Type*) :=
  MonoidAlgebra R (FreeMonoid L)
/-- Canonical isomorphism $\mathrm{FreeAlgebra}\,R\,L \simeq_R \mathcal{R}\langle L \rangle$. -/
noncomputable def wordAlgebraEquivFreeAlgebra (R : Type*) [CommRing R] (L : Type*) :
    FreeAlgebra R L ≃ₐ[R] WordAlgebra R L := FreeAlgebra.equivMonoidAlgebraFreeMonoid
/-- Canonical inclusion $\mathcal{R}L \hookrightarrow \mathcal{R}\langle L \rangle$. -/
noncomputable def lettersToWordAlgebra (R : Type*) [CommRing R] (L : Type*) :
    (L →₀ R) →ₗ[R] WordAlgebra R L :=
  Finsupp.llift (WordAlgebra R L) R R L fun a => MonoidAlgebra.single (FreeMonoid.of a) 1
/-- Projection $\mathcal{R}\langle L \rangle \to \mathcal{R}L$ extracting the degree-1 part. -/
noncomputable def wordToLetterVec (R : Type*) [CommRing R] (L : Type*) :
    WordAlgebra R L →ₗ[R] (L →₀ R) where
  toFun x := (Finsupp.llift (L →₀ R) R R (FreeMonoid L) fun w : FreeMonoid L =>
    match w.toList with | [a] => Finsupp.single a 1 | _ => 0) x.coeff
  map_add' x y := by rw [MonoidAlgebra.coeff_add, map_add]
  map_smul' r x := by rw [MonoidAlgebra.coeff_smul, map_smul]; rfl
/-- Head operator $F : \mathcal{R}\langle L \rangle \to \mathcal{R}L + \mathcal{R}\mathbf{1}$. -/
noncomputable def headOp (R : Type*) [CommRing R] (L : Type*) :
    WordAlgebra R L →ₗ[R] WordAlgebra R L where
  toFun x := (Finsupp.llift (WordAlgebra R L) R R (FreeMonoid L) fun w =>
    MonoidAlgebra.single (headWord w) 1) x.coeff
  map_add' x y := by rw [MonoidAlgebra.coeff_add, map_add]
  map_smul' r x := by rw [MonoidAlgebra.coeff_smul, map_smul]; rfl
/-- Last-letter operator $\overline{F}$. -/
noncomputable def lastOp (R : Type*) [CommRing R] (L : Type*) :
    WordAlgebra R L →ₗ[R] WordAlgebra R L where
  toFun x := (Finsupp.llift (WordAlgebra R L) R R (FreeMonoid L) fun w =>
    MonoidAlgebra.single (lastWord w) 1) x.coeff
  map_add' x y := by rw [MonoidAlgebra.coeff_add, map_add]
  map_smul' r x := by rw [MonoidAlgebra.coeff_smul, map_smul]; rfl

variable {R : Type*} [CommRing R] {L : Type*}

/-- Basis word element $1 \cdot w \in \mathcal{R}\langle L \rangle$. -/
noncomputable abbrev wordSingle (w : FreeMonoid L) : WordAlgebra R L :=
  MonoidAlgebra.single w 1
/-- Single-letter element $1 \cdot a \in \mathcal{R}\langle L \rangle$. -/
noncomputable abbrev letterSingle (a : L) : WordAlgebra R L :=
  MonoidAlgebra.single (FreeMonoid.of a) 1
/-- Definitional unfolding of `wordSingle`. -/
lemma wordSingle_def (w : FreeMonoid L) :
    wordSingle (R := R) w = MonoidAlgebra.single w 1 := rfl
/-- Definitional unfolding of `letterSingle`. -/
lemma letterSingle_def (a : L) :
    letterSingle (R := R) a = MonoidAlgebra.single (FreeMonoid.of a) 1 := rfl
/-- Evaluation $a \diamond b \in \mathcal{R}\langle L \rangle$ on letters $a, b \in L$. -/
noncomputable def diaSingle (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a b : L) :
    WordAlgebra R L := dia (Finsupp.single a 1) (Finsupp.single b 1)
/-- Bilinear extension of $f : L \to L \to \mathcal{R}\langle L \rangle$. -/
noncomputable def mkBilinearDia (f : L → L → WordAlgebra R L) :
    (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L :=
  Finsupp.llift ((L →₀ R) →ₗ[R] WordAlgebra R L) R R L fun a =>
    Finsupp.llift (WordAlgebra R L) R R L (f a)
@[simp] theorem diaSingle_mkBilinearDia (f : L → L → WordAlgebra R L) (a b : L) :
    diaSingle (mkBilinearDia f) a b = f a b := by simp [diaSingle, mkBilinearDia]
/-- Linear extension of a map on basis words `FreeMonoid L → M` to `WordAlgebra R L →ₗ[R] M`. -/
noncomputable def liftWordMap {M : Type*} [AddCommMonoid M] [Module R M]
    (f : FreeMonoid L → M) : WordAlgebra R L →ₗ[R] M where
  toFun x := (Finsupp.llift M R R (FreeMonoid L) f) x.coeff
  map_add' x y := by rw [MonoidAlgebra.coeff_add, map_add]
  map_smul' r x := by rw [MonoidAlgebra.coeff_smul, map_smul]; rfl
@[simp] theorem liftWordMap_single {M : Type*} [AddCommMonoid M] [Module R M]
    (f : FreeMonoid L → M) (w : FreeMonoid L) (c : R) :
    liftWordMap f (MonoidAlgebra.single w c) = c • f w := by
  change (Finsupp.llift M R R (FreeMonoid L) f) (Finsupp.single w c) = c • f w; simp
/-- Evaluation of $\diamond$ on degree-1 parts of $x, y \in \mathcal{R}\langle L \rangle$. -/
noncomputable def diaLetter (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (x y : WordAlgebra R L) : WordAlgebra R L :=
  dia (wordToLetterVec R L x) (wordToLetterVec R L y)
@[simp] theorem wordToLetterVec_one : wordToLetterVec R L 1 = 0 := by
  simp [wordToLetterVec, MonoidAlgebra.one_def]
@[simp] theorem wordToLetterVec_letterSingle (a : L) :
    wordToLetterVec R L (letterSingle a) = Finsupp.single a 1 := by simp [wordToLetterVec]
@[simp] theorem diaLetter_letterSingle {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (a b : L) : diaLetter dia (letterSingle a) (letterSingle b) = diaSingle dia a b := by
  simp [diaLetter, diaSingle]
@[simp] theorem diaLetter_smul_left {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (r : R) (x y : WordAlgebra R L) :
    diaLetter dia (r • x) y = r • diaLetter dia x y := by simp [diaLetter]
@[simp] theorem diaLetter_smul_right {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x : WordAlgebra R L) (r : R) (y : WordAlgebra R L) :
    diaLetter dia x (r • y) = r • diaLetter dia x y := by simp [diaLetter]
@[simp] theorem diaLetter_zero_left {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (y : WordAlgebra R L) : diaLetter dia 0 y = 0 := by simp [diaLetter]
@[simp] theorem diaLetter_zero_right {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x : WordAlgebra R L) : diaLetter dia x 0 = 0 := by simp [diaLetter]
@[simp] theorem diaLetter_one_left {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (y : WordAlgebra R L) : diaLetter dia 1 y = 0 := by simp [diaLetter]
@[simp] theorem diaLetter_one_right {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x : WordAlgebra R L) : diaLetter dia x 1 = 0 := by simp [diaLetter]

/-- Tail word map removing the first letter ($\mathbf{1} \mapsto \mathbf{1}$, $a u \mapsto u$). -/
def tailWord (w : FreeMonoid L) : FreeMonoid L :=
  match w.toList with | [] => 1 | _ :: tl => FreeMonoid.ofList tl
/-- Initial word map removing the last letter ($\mathbf{1} \mapsto \mathbf{1}$, $u a \mapsto u$). -/
def initWord (w : FreeMonoid L) : FreeMonoid L := FreeMonoid.ofList w.toList.dropLast

@[simp] theorem headWord_one : headWord (1 : FreeMonoid L) = 1 := by rfl
@[simp] theorem headWord_of_mul (a : L) (u : FreeMonoid L) :
    headWord (FreeMonoid.of a * u) = FreeMonoid.of a := by rfl
@[simp] theorem headWord_of (a : L) : headWord (FreeMonoid.of a) = FreeMonoid.of a := by rfl
@[simp] theorem lastWord_one : lastWord (1 : FreeMonoid L) = 1 := by rfl
@[simp] theorem lastWord_mul_of (u : FreeMonoid L) (a : L) :
    lastWord (u * FreeMonoid.of a) = FreeMonoid.of a := by simp [lastWord]
@[simp] theorem lastWord_of (a : L) : lastWord (FreeMonoid.of a) = FreeMonoid.of a := by rfl
@[simp] theorem tailWord_one : tailWord (1 : FreeMonoid L) = 1 := by rfl
@[simp] theorem tailWord_of_mul (a : L) (u : FreeMonoid L) :
    tailWord (FreeMonoid.of a * u) = u := by rfl
@[simp] theorem tailWord_of (a : L) : tailWord (FreeMonoid.of a) = 1 := by rfl
@[simp] theorem initWord_one : initWord (1 : FreeMonoid L) = 1 := by rfl
@[simp] theorem initWord_mul_of (u : FreeMonoid L) (a : L) :
    initWord (u * FreeMonoid.of a) = u := by simp [initWord]
@[simp] theorem initWord_of (a : L) : initWord (FreeMonoid.of a) = 1 := by rfl

theorem headWord_mul_tailWord (w : FreeMonoid L) : headWord w * tailWord w = w := by
  cases h : w.toList <;> ext <;> simp [headWord, tailWord, h]

theorem initWord_mul_lastWord (w : FreeMonoid L) : initWord w * lastWord w = w := by
  cases h : w.toList using List.reverseRecOn with
  | nil => ext; simp [initWord, lastWord, h]
  | append_singleton xs a =>
    have hw : w = FreeMonoid.ofList xs * FreeMonoid.of a := by ext; simp [h]
    rw [hw, initWord_mul_of, lastWord_mul_of]

/-- Tail operator $R : \mathcal{R}\langle L \rangle \to \mathcal{R}\langle L \rangle$
collecting distinct tail words with coefficients removed. -/
noncomputable def tailOp (x : WordAlgebra R L) : WordAlgebra R L := by
  classical exact ∑ t ∈ x.coeff.support.image tailWord, wordSingle t
/-- Initial operator $\overline{R}$ collecting distinct initial words. -/
noncomputable def initOp (x : WordAlgebra R L) : WordAlgebra R L := by
  classical exact ∑ t ∈ x.coeff.support.image initWord, wordSingle t
/-- $k$-fold iterated tail operator $R^k$. -/
noncomputable def iterTailOp (k : ℕ) (x : WordAlgebra R L) : WordAlgebra R L := tailOp^[k] x

/-- Extracts the head letter when `headOp x` is supported on a single letter. -/
noncomputable def headLetter [Nonempty L] (x : WordAlgebra R L) : L := by
  classical
  exact if h : ∃ a : L, FreeMonoid.of a ∈ (headOp R L x).coeff.support then
    Classical.choose h else Classical.arbitrary L

lemma diaSingle_def (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a b : L) :
    diaSingle dia a b = dia (Finsupp.single a 1) (Finsupp.single b 1) := by rfl
lemma diaSingle_flip (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a b : L) :
    diaSingle dia.flip a b = diaSingle dia b a := by rfl
lemma diaLetter_def (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (x y : WordAlgebra R L) :
    diaLetter dia x y = dia (wordToLetterVec R L x) (wordToLetterVec R L y) := by rfl
@[simp] theorem diaLetter_neg_left {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x y : WordAlgebra R L) : diaLetter dia (-x) y = -diaLetter dia x y := by simp [diaLetter]
@[simp] theorem diaLetter_neg_right {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x y : WordAlgebra R L) : diaLetter dia x (-y) = -diaLetter dia x y := by simp [diaLetter]
@[simp] theorem diaLetter_add_left {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x₁ x₂ y : WordAlgebra R L) :
    diaLetter dia (x₁ + x₂) y = diaLetter dia x₁ y + diaLetter dia x₂ y := by simp [diaLetter]
@[simp] theorem diaLetter_add_right {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x y₁ y₂ : WordAlgebra R L) :
    diaLetter dia x (y₁ + y₂) = diaLetter dia x y₁ + diaLetter dia x y₂ := by simp [diaLetter]
theorem tailOp_eq_sum_image [DecidableEq (FreeMonoid L)] (x : WordAlgebra R L) :
    tailOp x = ∑ t ∈ x.coeff.support.image tailWord, wordSingle t := by
  unfold tailOp
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t; simp
@[simp] theorem headOp_single (w : FreeMonoid L) (c : R) :
    headOp R L (MonoidAlgebra.single w c) = MonoidAlgebra.single (headWord w) c := by simp [headOp]
@[simp] theorem headOp_one : headOp R L (1 : WordAlgebra R L) = 1 := by simp [MonoidAlgebra.one_def]
@[simp] theorem lastOp_single (w : FreeMonoid L) (c : R) :
    lastOp R L (MonoidAlgebra.single w c) = MonoidAlgebra.single (lastWord w) c := by simp [lastOp]
@[simp] theorem lastOp_one : lastOp R L (1 : WordAlgebra R L) = 1 := by simp [MonoidAlgebra.one_def]
@[simp] theorem tailOp_zero : tailOp (0 : WordAlgebra R L) = 0 := by classical simp [tailOp]
theorem tailOp_single_of_ne_zero (w : FreeMonoid L) {c : R} (hc : c ≠ 0) :
    tailOp (MonoidAlgebra.single w c) = wordSingle (tailWord w) := by
  classical simp [tailOp, Finsupp.support_single, hc]
theorem initOp_single_of_ne_zero (w : FreeMonoid L) {c : R} (hc : c ≠ 0) :
    initOp (MonoidAlgebra.single w c) = wordSingle (initWord w) := by
  classical simp [initOp, Finsupp.support_single, hc]

theorem headOp_mul_tailOp_single (w : FreeMonoid L) (c : R) :
    headOp R L (MonoidAlgebra.single w c) * tailOp (MonoidAlgebra.single w c) =
      MonoidAlgebra.single w c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [headOp_single, tailOp_single_of_ne_zero w hc, MonoidAlgebra.single_mul_single,
      headWord_mul_tailWord, mul_one]

/-- Evaluation of `lettersToWordAlgebra` on a single letter vector. -/
@[simp] theorem lettersToWordAlgebra_single (a : L) (r : R) :
    lettersToWordAlgebra R L (Finsupp.single a r) = MonoidAlgebra.single (FreeMonoid.of a) r := by
  simp [lettersToWordAlgebra]

/-- Zero-step evaluation of the iterated tail operator $R^0 = \mathrm{id}$. -/
@[simp] theorem iterTailOp_zero_steps (x : WordAlgebra R L) : iterTailOp 0 x = x := by rfl

/-- Step recurrence $R^{k+1}(x) = R(R^k(x))$ for the iterated tail operator. -/
theorem iterTailOp_succ_steps (k : ℕ) (x : WordAlgebra R L) :
    iterTailOp (k + 1) x = tailOp (iterTailOp k x) :=
  Function.iterate_succ_apply' tailOp k x

@[simp] theorem iterTailOp_zero (k : ℕ) : iterTailOp k (0 : WordAlgebra R L) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterTailOp_succ_steps, ih, tailOp_zero]

theorem iterTailOp_succ_single_of_ne_zero (k : ℕ) (w : FreeMonoid L) {c : R} (hc : c ≠ 0) :
    iterTailOp (k + 1) (MonoidAlgebra.single w c) = wordSingle (tailWord^[k + 1] w) := by
  have h1 : (1 : R) ≠ 0 := fun h0 => hc (by simpa [h0] using (mul_one c).symm)
  induction k with
  | zero => simpa [iterTailOp_succ_steps] using tailOp_single_of_ne_zero w hc
  | succ k ih =>
    rw [iterTailOp_succ_steps, ih, tailOp_single_of_ne_zero _ h1,
      ← Function.iterate_succ_apply' tailWord]

theorem headLetter_single_of_mul [Nonempty L] (a : L) (u : FreeMonoid L) {c : R}
    (hc : c ≠ 0) : headLetter (MonoidAlgebra.single (FreeMonoid.of a * u) c) = a := by
  classical
  have hex : ∃ b : L, FreeMonoid.of b ∈
      (headOp R L (MonoidAlgebra.single (FreeMonoid.of a * u) c)).coeff.support :=
    ⟨a, by simp [Finsupp.support_single, hc]⟩
  simp only [headLetter, hex, ↓reduceDIte]
  have hmem : FreeMonoid.of (Classical.choose hex) ∈
      (Finsupp.single (FreeMonoid.of a) c).support := by
    simpa [headOp_single, headWord_of_mul] using Classical.choose_spec hex
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hmem
  by_cases heq : FreeMonoid.of a = FreeMonoid.of (Classical.choose hex)
  · exact (FreeMonoid.of_injective heq).symm
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (heq h))] at hmem
    exact False.elim (hmem rfl)

@[simp] theorem headLetter_wordSingle_of_mul [Nontrivial R] [Nonempty L] (a : L)
    (u : FreeMonoid L) :
    headLetter (wordSingle (R := R) (FreeMonoid.of a * u)) = a :=
  headLetter_single_of_mul a u (one_ne_zero (α := R))

@[simp] theorem headLetter_letterSingle [Nontrivial R] [Nonempty L] (a : L) :
    headLetter (letterSingle (R := R) a) = a := by
  simpa using headLetter_single_of_mul a 1 (one_ne_zero (α := R))

end Carriers

section Products

variable {R : Type*} [CommRing R] {L : Type*}

/-- List-level recursion defining the generalized quasi-shuffle product on basis words. -/
noncomputable def genQuasiShuffleList (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    List L → List L → WordAlgebra R L
  | [], ys => wordSingle (FreeMonoid.ofList ys)
  | x :: xs, [] => wordSingle (FreeMonoid.ofList (x :: xs))
  | a :: xs, b :: ys =>
      letterSingle a * genQuasiShuffleList dia xs (b :: ys) +
      letterSingle b * genQuasiShuffleList dia (a :: xs) ys +
      diaSingle dia a b * genQuasiShuffleList dia xs ys
@[simp] theorem genQuasiShuffleList_nil_left
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (ys : List L) :
    genQuasiShuffleList dia [] ys = wordSingle (FreeMonoid.ofList ys) := by rw [genQuasiShuffleList]
@[simp] theorem genQuasiShuffleList_cons_nil
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (x : L) (xs : List L) :
    genQuasiShuffleList dia (x :: xs) [] = wordSingle (FreeMonoid.ofList (x :: xs)) := by
  rw [genQuasiShuffleList]
@[simp] theorem genQuasiShuffleList_cons_cons
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a : L) (xs : List L) (b : L)
    (ys : List L) :
    genQuasiShuffleList dia (a :: xs) (b :: ys) =
      letterSingle a * genQuasiShuffleList dia xs (b :: ys) +
      letterSingle b * genQuasiShuffleList dia (a :: xs) ys +
      diaSingle dia a b * genQuasiShuffleList dia xs ys := by rw [genQuasiShuffleList]
/-- Basis-word generalized quasi-shuffle product. -/
noncomputable def genQuasiShuffleWord (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (u v : FreeMonoid L) : WordAlgebra R L := genQuasiShuffleList dia u.toList v.toList
theorem genQuasiShuffleWord_def (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (u v : FreeMonoid L) :
    genQuasiShuffleWord dia u v = genQuasiShuffleList dia u.toList v.toList := by rfl
/-- Generalized quasi-shuffle product $\hat{\shuffle}$ on $\mathcal{R}\langle L \rangle$. -/
noncomputable def genQuasiShuffle (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    WordAlgebra R L →ₗ[R] WordAlgebra R L →ₗ[R] WordAlgebra R L :=
  liftWordMap fun u => liftWordMap fun v => genQuasiShuffleWord dia u v
/-- Reversed-list recursion defining the dual product on basis words. -/
noncomputable def revGenQuasiShuffleAux (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    List L → List L → WordAlgebra R L
  | [], ys => wordSingle (FreeMonoid.ofList ys.reverse)
  | x :: xs, [] => wordSingle (FreeMonoid.ofList (x :: xs).reverse)
  | a :: xs, b :: ys =>
      revGenQuasiShuffleAux dia xs (b :: ys) * letterSingle a +
      revGenQuasiShuffleAux dia (a :: xs) ys * letterSingle b +
      revGenQuasiShuffleAux dia xs ys * diaSingle dia a b
/-- Basis-word generalized dual product. -/
noncomputable def revGenQuasiShuffleWord (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (u v : FreeMonoid L) : WordAlgebra R L :=
  revGenQuasiShuffleAux dia u.toList.reverse v.toList.reverse
/-- Generalized dual product $\overline{\shuffle}$ on $\mathcal{R}\langle L \rangle$. -/
noncomputable def revGenQuasiShuffle (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    WordAlgebra R L →ₗ[R] WordAlgebra R L →ₗ[R] WordAlgebra R L :=
  liftWordMap fun u => liftWordMap fun v => revGenQuasiShuffleWord dia u v
@[simp] theorem genQuasiShuffleWord_one_left
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (v : FreeMonoid L) :
    genQuasiShuffleWord dia 1 v = wordSingle v := by simp [genQuasiShuffleWord]
@[simp] theorem genQuasiShuffleWord_one_right
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (u : FreeMonoid L) :
    genQuasiShuffleWord dia u 1 = wordSingle u := by
  cases h : u.toList with
  | nil => simp [(by ext; simp [h] : u = 1)]
  | cons x xs =>
    have hu : u = FreeMonoid.ofList (x :: xs) := by ext; simp [h]
    simp [genQuasiShuffleWord, hu]
theorem genQuasiShuffleWord_of_mul
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a b : L) (u v : FreeMonoid L) :
    genQuasiShuffleWord dia (FreeMonoid.of a * u) (FreeMonoid.of b * v) =
      letterSingle a * genQuasiShuffleWord dia u (FreeMonoid.of b * v) +
      letterSingle b * genQuasiShuffleWord dia (FreeMonoid.of a * u) v +
      diaSingle dia a b * genQuasiShuffleWord dia u v := by
  simp [genQuasiShuffleWord]
@[simp] theorem revGenQuasiShuffleWord_one_left
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (v : FreeMonoid L) :
    revGenQuasiShuffleWord dia 1 v = wordSingle v := by
  simp [revGenQuasiShuffleWord, revGenQuasiShuffleAux]
@[simp] theorem revGenQuasiShuffleWord_one_right
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (u : FreeMonoid L) :
    revGenQuasiShuffleWord dia u 1 = wordSingle u := by
  cases h : u.toList.reverse with
  | nil => simp [(by ext; simp [List.reverse_eq_nil_iff.mp h] : u = 1)]
  | cons x xs =>
    have hu : u = FreeMonoid.ofList (x :: xs).reverse := by ext; simp [← h]
    simp [revGenQuasiShuffleWord, revGenQuasiShuffleAux, hu]
theorem revGenQuasiShuffleWord_mul_of
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (u v : FreeMonoid L) (a b : L) :
    revGenQuasiShuffleWord dia (u * FreeMonoid.of a) (v * FreeMonoid.of b) =
      revGenQuasiShuffleWord dia u (v * FreeMonoid.of b) * letterSingle a +
      revGenQuasiShuffleWord dia (u * FreeMonoid.of a) v * letterSingle b +
      revGenQuasiShuffleWord dia u v * diaSingle dia a b := by
  simp [revGenQuasiShuffleWord, revGenQuasiShuffleAux]

@[simp] theorem genQuasiShuffle_single_single (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (u v : FreeMonoid L) (r s : R) :
    genQuasiShuffle dia (MonoidAlgebra.single u r) (MonoidAlgebra.single v s) =
      (r * s) • genQuasiShuffleWord dia u v := by simp [genQuasiShuffle, mul_smul]
@[simp] theorem revGenQuasiShuffle_single_single
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (u v : FreeMonoid L) (r s : R) :
    revGenQuasiShuffle dia (MonoidAlgebra.single u r) (MonoidAlgebra.single v s) =
      (r * s) • revGenQuasiShuffleWord dia u v := by simp [revGenQuasiShuffle, mul_smul]

private lemma wordAlgebra_bilinear_eq
    {F G : WordAlgebra R L →ₗ[R] WordAlgebra R L →ₗ[R] WordAlgebra R L}
    (h : ∀ u v : FreeMonoid L, F (wordSingle u) (wordSingle v) = G (wordSingle u) (wordSingle v))
    (x y : WordAlgebra R L) : F x y = G x y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
  | single u r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hy₁ hy₂ => simp [hy₁, hy₂]
    | single v s =>
      rw [← mul_one r, ← MonoidAlgebra.smul_single', ← mul_one s, ← MonoidAlgebra.smul_single']
      simp only [map_smul, LinearMap.smul_apply, h u v]

private lemma wordAlgebra_linear_eq_id {F : WordAlgebra R L →ₗ[R] WordAlgebra R L}
    (h : ∀ w : FreeMonoid L, F (wordSingle w) = wordSingle w) (x : WordAlgebra R L) : F x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
  | single w r => rw [← mul_one r, ← MonoidAlgebra.smul_single', map_smul, h]

@[simp] theorem genQuasiShuffle_one_left (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (y : WordAlgebra R L) : genQuasiShuffle dia 1 y = y :=
  wordAlgebra_linear_eq_id (fun w => by simp [MonoidAlgebra.one_def]) y
@[simp] theorem genQuasiShuffle_one_right (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (x : WordAlgebra R L) : genQuasiShuffle dia x 1 = x :=
  wordAlgebra_linear_eq_id (F := (genQuasiShuffle dia).flip 1)
    (fun w => by simp [MonoidAlgebra.one_def]) x
@[simp] theorem revGenQuasiShuffle_one_left (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (y : WordAlgebra R L) : revGenQuasiShuffle dia 1 y = y :=
  wordAlgebra_linear_eq_id (fun w => by simp [MonoidAlgebra.one_def]) y
@[simp] theorem revGenQuasiShuffle_one_right (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (x : WordAlgebra R L) : revGenQuasiShuffle dia x 1 = x :=
  wordAlgebra_linear_eq_id (F := (revGenQuasiShuffle dia).flip 1)
    (fun w => by simp [MonoidAlgebra.one_def]) x

theorem genQuasiShuffle_letterSingle_mul
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a b : L) (x y : WordAlgebra R L) :
    genQuasiShuffle dia (letterSingle a * x) (letterSingle b * y) =
      letterSingle a * genQuasiShuffle dia x (letterSingle b * y) +
      letterSingle b * genQuasiShuffle dia (letterSingle a * x) y +
      diaSingle dia a b * genQuasiShuffle dia x y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => simp only [mul_add, map_add, LinearMap.add_apply, hx₁, hx₂]; abel
  | single u r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]; abel
    | single v s =>
      simp only [MonoidAlgebra.single_mul_single, one_mul, genQuasiShuffle_single_single,
        genQuasiShuffleWord_of_mul, smul_add, mul_smul_comm]

theorem genQuasiShuffle_letterSingle_letterSingle
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a b : L) :
    genQuasiShuffle dia (letterSingle a) (letterSingle b) =
      letterSingle a * letterSingle b + letterSingle b * letterSingle a + diaSingle dia a b := by
  have h := genQuasiShuffle_letterSingle_mul dia a b 1 1; simpa using h

theorem genQuasiShuffle_letter_word
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a b : L) (u : FreeMonoid L) :
    genQuasiShuffle dia (letterSingle a) (wordSingle (FreeMonoid.of b * u)) =
      letterSingle a * wordSingle (FreeMonoid.of b * u) +
      letterSingle b * genQuasiShuffle dia (letterSingle a) (wordSingle u) +
      diaSingle dia a b * wordSingle u := by
  have hbu : wordSingle (R := R) (FreeMonoid.of b * u) = letterSingle b * wordSingle u := by
    simp [MonoidAlgebra.single_mul_single]
  have h := genQuasiShuffle_letterSingle_mul dia a b 1 (wordSingle u)
  rw [mul_one, genQuasiShuffle_one_left, genQuasiShuffle_one_left] at h; rwa [hbu]

theorem genQuasiShuffle_word_letter
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a : L) (u : FreeMonoid L) (b : L) :
    genQuasiShuffle dia (wordSingle (FreeMonoid.of a * u)) (letterSingle b) =
      letterSingle a * genQuasiShuffle dia (wordSingle u) (letterSingle b) +
      letterSingle b * wordSingle (FreeMonoid.of a * u) +
      diaSingle dia a b * wordSingle u := by
  have hau : wordSingle (R := R) (FreeMonoid.of a * u) = letterSingle a * wordSingle u := by
    simp [MonoidAlgebra.single_mul_single]
  have h := genQuasiShuffle_letterSingle_mul dia a b (wordSingle u) 1
  rw [mul_one, genQuasiShuffle_one_right, genQuasiShuffle_one_right] at h; rwa [hau]

private lemma freeMonoid_cases_three (w : FreeMonoid L) :
    w = 1 ∨ (∃ a : L, w = FreeMonoid.of a) ∨
      (∃ (a b : L) (u : FreeMonoid L), w = FreeMonoid.of a * u * FreeMonoid.of b) := by
  cases h : w.toList with
  | nil => exact Or.inl (by ext; simp [h])
  | cons a tl =>
    induction tl using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨a, by ext; simp [h]⟩)
    | append_singleton ys b _ =>
      exact Or.inr (Or.inr ⟨a, b, FreeMonoid.ofList ys, by ext; simp [h]⟩)

private theorem genQuasiShuffleWord_flip
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    ∀ (n : ℕ) (u v : FreeMonoid L), u.toList.length + v.toList.length ≤ n →
      genQuasiShuffleWord dia.flip u v = genQuasiShuffleWord dia v u
  | 0, u, v, hn => by
    have hu : u = 1 := by ext; cases h : u.toList <;> simp_all
    have hv : v = 1 := by ext; cases h : v.toList <;> simp_all
    simp [hu, hv]
  | n + 1, u, v, hn => by
    cases hu : u.toList with
    | nil => simp [(by ext; simp [hu] : u = 1)]
    | cons a xs =>
      cases hv : v.toList with
      | nil => simp [(by ext; simp [hv] : v = 1)]
      | cons b ys =>
        have hu_eq : u = FreeMonoid.of a * FreeMonoid.ofList xs := by ext; simp [hu]
        have hv_eq : v = FreeMonoid.of b * FreeMonoid.ofList ys := by ext; simp [hv]
        rw [hu_eq, hv_eq, genQuasiShuffleWord_of_mul, genQuasiShuffleWord_of_mul,
          genQuasiShuffleWord_flip dia n _ _ (by simp [hu, hv] at hn ⊢; omega),
          genQuasiShuffleWord_flip dia n _ _ (by simp [hu, hv] at hn ⊢; omega),
          genQuasiShuffleWord_flip dia n _ _ (by simp [hu, hv] at hn ⊢; omega)]
        change letterSingle a * _ + letterSingle b * _ + diaSingle dia b a * _ = _; abel

private theorem revGenQuasiShuffleWord_flip
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    ∀ (n : ℕ) (u v : FreeMonoid L), u.toList.length + v.toList.length ≤ n →
      revGenQuasiShuffleWord dia.flip u v = revGenQuasiShuffleWord dia v u
  | 0, u, v, hn => by
    have hu : u = 1 := by ext; cases h : u.toList <;> simp_all
    have hv : v = 1 := by ext; cases h : v.toList <;> simp_all
    simp [hu, hv]
  | n + 1, u, v, hn => by
    cases hu : u.toList using List.reverseRecOn with
    | nil => simp [(by ext; simp [hu] : u = 1)]
    | append_singleton xs a _ =>
      cases hv : v.toList using List.reverseRecOn with
      | nil => simp [(by ext; simp [hv] : v = 1)]
      | append_singleton ys b _ =>
        have hu_eq : u = FreeMonoid.ofList xs * FreeMonoid.of a := by ext; simp [hu]
        have hv_eq : v = FreeMonoid.ofList ys * FreeMonoid.of b := by ext; simp [hv]
        rw [hu_eq, hv_eq, revGenQuasiShuffleWord_mul_of, revGenQuasiShuffleWord_mul_of,
          revGenQuasiShuffleWord_flip dia n _ _ (by simp [hu, hv] at hn ⊢; omega),
          revGenQuasiShuffleWord_flip dia n _ _ (by simp [hu, hv] at hn ⊢; omega),
          revGenQuasiShuffleWord_flip dia n _ _ (by simp [hu, hv] at hn ⊢; omega)]
        change _ * letterSingle a + _ * letterSingle b + _ * diaSingle dia b a = _; abel

private theorem genQuasiShuffleWord_eq_revGenQuasiShuffleWord
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) :
    ∀ (n : ℕ) (u v : FreeMonoid L), u.toList.length + v.toList.length ≤ n →
      genQuasiShuffleWord dia u v = revGenQuasiShuffleWord dia u v
  | 0, u, v, hn => by
    have hu : u = 1 := by ext; cases h : u.toList <;> simp_all
    have hv : v = 1 := by ext; cases h : v.toList <;> simp_all
    simp [hu, hv]
  | n + 1, u, v, hn => by
    have ih : ∀ {dia' : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L} (u' v' : FreeMonoid L),
        u'.toList.length + v'.toList.length < u.toList.length + v.toList.length →
        genQuasiShuffleWord dia' u' v' = revGenQuasiShuffleWord dia' u' v' :=
      fun u' v' hlt => genQuasiShuffleWord_eq_revGenQuasiShuffleWord _ n u' v' (by omega)
    have h13 : ∀ (dia' : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (a c d : L)
        (v' : FreeMonoid L),
        (FreeMonoid.of a : FreeMonoid L).toList.length +
            (FreeMonoid.of c * v' * FreeMonoid.of d).toList.length =
          u.toList.length + v.toList.length →
        genQuasiShuffleWord dia' (FreeMonoid.of a) (FreeMonoid.of c * v' * FreeMonoid.of d) =
          revGenQuasiShuffleWord dia' (FreeMonoid.of a)
            (FreeMonoid.of c * v' * FreeMonoid.of d) := by
      intro dia' a c d v' hlen
      have hv_eq : FreeMonoid.of c * v' * FreeMonoid.of d =
          FreeMonoid.of c * (v' * FreeMonoid.of d) := mul_assoc _ _ _
      calc genQuasiShuffleWord dia' (FreeMonoid.of a) (FreeMonoid.of c * v' * FreeMonoid.of d)
          = letterSingle a * wordSingle (FreeMonoid.of c * (v' * FreeMonoid.of d)) +
              letterSingle c *
                revGenQuasiShuffleWord dia' (FreeMonoid.of a) (v' * FreeMonoid.of d) +
              diaSingle dia' a c * wordSingle (v' * FreeMonoid.of d) := by
              conv_lhs => rw [← mul_one (FreeMonoid.of a), hv_eq, genQuasiShuffleWord_of_mul]
              simp only [mul_one, genQuasiShuffleWord_one_left]
              rw [ih (FreeMonoid.of a) (v' * FreeMonoid.of d) (by simp at hlen ⊢; omega)]
        _ = wordSingle (FreeMonoid.of c * v' * FreeMonoid.of d) * letterSingle a +
              genQuasiShuffleWord dia' (FreeMonoid.of a) (FreeMonoid.of c * v') *
                letterSingle d +
              wordSingle (FreeMonoid.of c * v') * diaSingle dia' a d := by
              conv_lhs =>
                rw [← one_mul (FreeMonoid.of a), revGenQuasiShuffleWord_mul_of]
              conv_rhs =>
                rw [← mul_one (FreeMonoid.of a), genQuasiShuffleWord_of_mul]
              have hcv :
                  wordSingle (R := R) (FreeMonoid.of c * v') = letterSingle c * wordSingle v' := by
                simp [MonoidAlgebra.single_mul_single]
              simp only [revGenQuasiShuffleWord_one_left, genQuasiShuffleWord_one_left,
                one_mul, mul_one, ih (FreeMonoid.of a) v' (by simp at hlen ⊢; omega),
                MonoidAlgebra.single_mul_single, mul_assoc, mul_add, add_mul]
              rw [hcv, mul_assoc]; abel
        _ = revGenQuasiShuffleWord dia' (FreeMonoid.of a)
              (FreeMonoid.of c * v' * FreeMonoid.of d) := by
              conv_rhs => rw [← one_mul (FreeMonoid.of a), revGenQuasiShuffleWord_mul_of]
              simp only [revGenQuasiShuffleWord_one_left, one_mul,
                ih (FreeMonoid.of a) (FreeMonoid.of c * v') (by simp at hlen ⊢; omega)]
    rcases freeMonoid_cases_three u with rfl | ⟨a, rfl⟩ | ⟨a, b, u', rfl⟩
    · simp
    · rcases freeMonoid_cases_three v with rfl | ⟨c, rfl⟩ | ⟨c, d, v', rfl⟩
      · simp
      · calc genQuasiShuffleWord dia (FreeMonoid.of a) (FreeMonoid.of c)
            = genQuasiShuffleWord dia (FreeMonoid.of a * 1) (FreeMonoid.of c * 1) := by simp
          _ = letterSingle c * letterSingle a + letterSingle a * letterSingle c +
                diaSingle dia a c := by
              rw [genQuasiShuffleWord_of_mul]
              simp only [genQuasiShuffleWord_one_left, genQuasiShuffleWord_one_right,
                ← MonoidAlgebra.one_def, mul_one]; abel
          _ = revGenQuasiShuffleWord dia (FreeMonoid.of a) (FreeMonoid.of c) := by
                conv_rhs => rw [← one_mul (FreeMonoid.of a), ← one_mul (FreeMonoid.of c),
                  revGenQuasiShuffleWord_mul_of]
                simp only [revGenQuasiShuffleWord_one_left, revGenQuasiShuffleWord_one_right,
                  one_mul, ← MonoidAlgebra.one_def]
      · exact h13 dia a c d v' rfl
    · rcases freeMonoid_cases_three v with rfl | ⟨c, rfl⟩ | ⟨c, d, v', rfl⟩
      · simp
      · have hlen_flip :
            (FreeMonoid.of c : FreeMonoid L).toList.length +
              (FreeMonoid.of a * u' * FreeMonoid.of b).toList.length ≤ n + 1 := by
          rw [Nat.add_comm]; exact hn
        rw [← genQuasiShuffleWord_flip dia (n + 1) _ _ hlen_flip,
          ← revGenQuasiShuffleWord_flip dia (n + 1) _ _ hlen_flip]
        exact h13 dia.flip c a b u' (by simp [Nat.add_comm])
      · have hu_eq : FreeMonoid.of a * u' * FreeMonoid.of b =
            FreeMonoid.of a * (u' * FreeMonoid.of b) := mul_assoc _ _ _
        have hv_eq : FreeMonoid.of c * v' * FreeMonoid.of d =
            FreeMonoid.of c * (v' * FreeMonoid.of d) := mul_assoc _ _ _
        have ih' : ∀ x y : FreeMonoid L, x.toList.length + y.toList.length <
            (FreeMonoid.of a * u' * FreeMonoid.of b).toList.length +
              (FreeMonoid.of c * v' * FreeMonoid.of d).toList.length →
            genQuasiShuffleWord dia x y = revGenQuasiShuffleWord dia x y :=
          fun x y hlt => ih x y (by simpa using hlt)
        calc genQuasiShuffleWord dia (FreeMonoid.of a * u' * FreeMonoid.of b)
              (FreeMonoid.of c * v' * FreeMonoid.of d)
            = letterSingle a * revGenQuasiShuffleWord dia (u' * FreeMonoid.of b)
                (FreeMonoid.of c * v' * FreeMonoid.of d) +
              letterSingle c * revGenQuasiShuffleWord dia (FreeMonoid.of a * u' * FreeMonoid.of b)
                (v' * FreeMonoid.of d) +
              diaSingle dia a c * revGenQuasiShuffleWord dia (u' * FreeMonoid.of b)
                (v' * FreeMonoid.of d) := by
              conv_lhs => rw [hu_eq, hv_eq, genQuasiShuffleWord_of_mul, ← hv_eq, ← hu_eq]
              rw [ih' (u' * FreeMonoid.of b) (FreeMonoid.of c * v' * FreeMonoid.of d) (by simp),
                ih' (FreeMonoid.of a * u' * FreeMonoid.of b) (v' * FreeMonoid.of d) (by simp),
                ih' (u' * FreeMonoid.of b) (v' * FreeMonoid.of d) (by simp; omega)]
          _ = genQuasiShuffleWord dia (FreeMonoid.of a * u')
                (FreeMonoid.of c * (v' * FreeMonoid.of d)) * letterSingle b +
              genQuasiShuffleWord dia (FreeMonoid.of a * (u' * FreeMonoid.of b))
                (FreeMonoid.of c * v') * letterSingle d +
              genQuasiShuffleWord dia (FreeMonoid.of a * u') (FreeMonoid.of c * v') *
                diaSingle dia b d := by
              rw [revGenQuasiShuffleWord_mul_of, revGenQuasiShuffleWord_mul_of,
                revGenQuasiShuffleWord_mul_of,
                ← ih' u' (FreeMonoid.of c * v' * FreeMonoid.of d) (by simp; omega),
                ← ih' (FreeMonoid.of a * u' * FreeMonoid.of b) v' (by simp; omega),
                ← ih' (u' * FreeMonoid.of b) (FreeMonoid.of c * v') (by simp; omega),
                ← ih' u' (FreeMonoid.of c * v') (by simp; omega),
                ← ih' (FreeMonoid.of a * u') (v' * FreeMonoid.of d) (by simp; omega),
                ← ih' (FreeMonoid.of a * u') v' (by simp; omega),
                ← ih' u' (v' * FreeMonoid.of d) (by simp; omega),
                ← ih' (u' * FreeMonoid.of b) v' (by simp; omega), ← ih' u' v' (by simp; omega)]
              simp only [genQuasiShuffleWord_of_mul, mul_assoc, mul_add, add_mul]; abel
          _ = revGenQuasiShuffleWord dia (FreeMonoid.of a * u' * FreeMonoid.of b)
                (FreeMonoid.of c * v' * FreeMonoid.of d) := by
              rw [← hu_eq, ← hv_eq, revGenQuasiShuffleWord_mul_of,
                ih' (FreeMonoid.of a * u') (FreeMonoid.of c * v' * FreeMonoid.of d) (by simp),
                ih' (FreeMonoid.of a * u' * FreeMonoid.of b) (FreeMonoid.of c * v') (by simp),
                ih' (FreeMonoid.of a * u') (FreeMonoid.of c * v') (by simp; omega)]

/-- The generalized quasi-shuffle product coincides with its dual $\overline{\shuffle}$. -/
theorem genQuasiShuffle_eq_revGenQuasiShuffle
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (x y : WordAlgebra R L) :
    genQuasiShuffle dia x y = revGenQuasiShuffle dia x y :=
  wordAlgebra_bilinear_eq
    (fun u v => by simpa using genQuasiShuffleWord_eq_revGenQuasiShuffleWord dia _ u v le_rfl) x y

/-- Commutativity of $\diamond$ on basis letters. -/
@[expose] def IsCommDia (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) : Prop :=
  ∀ a b : L, diaSingle dia a b = diaSingle dia b a

theorem genQuasiShuffle_flip
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (x y : WordAlgebra R L) :
    genQuasiShuffle dia.flip x y = genQuasiShuffle dia y x :=
  wordAlgebra_bilinear_eq (F := genQuasiShuffle dia.flip) (G := (genQuasiShuffle dia).flip)
    (fun u v => by simpa using genQuasiShuffleWord_flip dia _ u v le_rfl) x y

lemma dia_flip_eq_of_isCommDia
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (hcomm : IsCommDia dia) :
    dia.flip = dia := by
  have hsingle : ∀ (x y : L) (c d : R),
      dia (Finsupp.single x c) (Finsupp.single y d) = (c * d) • diaSingle dia x y := by
    intro x y c d
    rw [← mul_one c, ← mul_one d, ← smul_eq_mul, ← smul_eq_mul,
      ← Finsupp.smul_single, ← Finsupp.smul_single]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, diaSingle, smul_eq_mul, mul_one,
      mul_comm d c]
  refine LinearMap.ext fun u => ?_
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a r u' _ _ ihu =>
    refine LinearMap.ext fun v => ?_
    simp only [map_add, LinearMap.add_apply, ihu]; congr 1
    induction v using Finsupp.induction with
    | zero => simp
    | single_add b s v' _ _ ihv =>
      rw [LinearMap.flip_apply] at ihv ⊢
      simp only [map_add, LinearMap.add_apply, ihv, hsingle, hcomm b a, mul_comm s r]

/-- Commutativity of $\hat{\shuffle}$ when $\diamond$ is commutative. -/
theorem genQuasiShuffle_comm
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) (hcomm : IsCommDia dia)
    (x y : WordAlgebra R L) : genQuasiShuffle dia x y = genQuasiShuffle dia y x := by
  rw [← genQuasiShuffle_flip dia, dia_flip_eq_of_isCommDia dia hcomm]

end Products

section ClassicalQuasiShuffle

variable {R : Type*} [CommRing R] {L : Type*}

/-- Lift a classical letter-valued product $\diamond : \mathcal{R}L \times \mathcal{R}L \to
\mathcal{R}L$ to $\mathcal{R}L \times \mathcal{R}L \to \mathcal{R}\langle L \rangle$. -/
noncomputable def liftClassicalDia (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R)) :
    (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L :=
  (LinearMap.llcomp R (L →₀ R) (L →₀ R) (WordAlgebra R L) (lettersToWordAlgebra R L)).comp dia₀

/-- Classical quasi-shuffle product $\ast_\diamond$ on $\mathcal{R}\langle L \rangle$. -/
noncomputable def quasiShuffle (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R)) :
    WordAlgebra R L →ₗ[R] WordAlgebra R L →ₗ[R] WordAlgebra R L :=
  genQuasiShuffle (liftClassicalDia dia₀)

/-- Classical dual quasi-shuffle product $\overline{\ast_\diamond}$ on
$\mathcal{R}\langle L \rangle$. -/
noncomputable def revQuasiShuffle (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R)) :
    WordAlgebra R L →ₗ[R] WordAlgebra R L →ₗ[R] WordAlgebra R L :=
  revGenQuasiShuffle (liftClassicalDia dia₀)

/-- The classical quasi-shuffle product coincides with its dual $\overline{\ast_\diamond}$. -/
theorem quasiShuffle_eq_revQuasiShuffle (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (x y : WordAlgebra R L) : quasiShuffle dia₀ x y = revQuasiShuffle dia₀ x y :=
  genQuasiShuffle_eq_revGenQuasiShuffle (liftClassicalDia dia₀) x y

/-- Evaluation of `liftClassicalDia` on basis letters. -/
@[simp] theorem diaSingle_liftClassicalDia (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (a b : L) :
    diaSingle (liftClassicalDia dia₀) a b =
      lettersToWordAlgebra R L (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) := by rfl

private lemma quasiShuffle_letters_mul_left (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (v : L →₀ R) (c : L) (X W : WordAlgebra R L) :
    quasiShuffle dia₀ (lettersToWordAlgebra R L v * X) (letterSingle c * W) =
      lettersToWordAlgebra R L v * quasiShuffle dia₀ X (letterSingle c * W) +
      letterSingle c * quasiShuffle dia₀ (lettersToWordAlgebra R L v * X) W +
      lettersToWordAlgebra R L (dia₀ v (Finsupp.single c 1)) * quasiShuffle dia₀ X W := by
  induction v using Finsupp.induction with
  | zero => simp [quasiShuffle]
  | single_add a r v' _ _ ih =>
    have hsm : lettersToWordAlgebra R L (Finsupp.single a r) = r • letterSingle a := by
      rw [lettersToWordAlgebra_single, MonoidAlgebra.smul_single', mul_one]
    simp only [map_add, add_mul, LinearMap.add_apply, hsm, smul_mul_assoc,
      map_smul, LinearMap.smul_apply, ih]
    have h1 : quasiShuffle dia₀ (letterSingle a * X) (letterSingle c * W) =
        letterSingle a * quasiShuffle dia₀ X (letterSingle c * W) +
        letterSingle c * quasiShuffle dia₀ (letterSingle a * X) W +
        lettersToWordAlgebra R L (dia₀ (Finsupp.single a 1) (Finsupp.single c 1)) *
          quasiShuffle dia₀ X W := by
      simpa only [quasiShuffle, diaSingle_liftClassicalDia] using
        genQuasiShuffle_letterSingle_mul (liftClassicalDia dia₀) a c X W
    have hr : Finsupp.single a r = r • Finsupp.single a (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, hr, map_smul, LinearMap.smul_apply, map_smul]
    simp only [smul_add, mul_add, mul_smul_comm, smul_mul_assoc]; abel

private lemma quasiShuffle_letters_mul_right (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (a : L) (v : L →₀ R) (U Y : WordAlgebra R L) :
    quasiShuffle dia₀ (letterSingle a * U) (lettersToWordAlgebra R L v * Y) =
      letterSingle a * quasiShuffle dia₀ U (lettersToWordAlgebra R L v * Y) +
      lettersToWordAlgebra R L v * quasiShuffle dia₀ (letterSingle a * U) Y +
      lettersToWordAlgebra R L (dia₀ (Finsupp.single a 1) v) * quasiShuffle dia₀ U Y := by
  induction v using Finsupp.induction with
  | zero => simp [quasiShuffle]
  | single_add b r v' _ _ ih =>
    have hsm : lettersToWordAlgebra R L (Finsupp.single b r) = r • letterSingle b := by
      rw [lettersToWordAlgebra_single, MonoidAlgebra.smul_single', mul_one]
    simp only [map_add, add_mul, hsm, smul_mul_assoc, map_smul, ih]
    have h1 : quasiShuffle dia₀ (letterSingle a * U) (letterSingle b * Y) =
        letterSingle a * quasiShuffle dia₀ U (letterSingle b * Y) +
        letterSingle b * quasiShuffle dia₀ (letterSingle a * U) Y +
        lettersToWordAlgebra R L (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) *
          quasiShuffle dia₀ U Y := by
      simpa only [quasiShuffle, diaSingle_liftClassicalDia] using
        genQuasiShuffle_letterSingle_mul (liftClassicalDia dia₀) a b U Y
    have hr : Finsupp.single b r = r • Finsupp.single b (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, hr, map_smul, map_smul]
    simp only [smul_add, mul_add, mul_smul_comm, smul_mul_assoc]; abel

private lemma classical_mem_support_single_add {w w' : FreeMonoid L} {r : R} {f : WordAlgebra R L}
    (hnot : w ∉ f.coeff.support) (hw' : w' ∈ f.coeff.support) :
    w' ∈ (MonoidAlgebra.single w r + f).coeff.support := by
  classical
  have hne : w' ≠ w := fun h => hnot (h ▸ hw')
  rw [Finsupp.mem_support_iff] at hw' ⊢
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Ne.symm hne, hw']

private lemma classical_self_mem_support_single_add {w : FreeMonoid L} {r : R} {f : WordAlgebra R L}
    (hnot : w ∉ f.coeff.support) (hr0 : r ≠ 0) :
    w ∈ (MonoidAlgebra.single w r + f).coeff.support := by
  classical
  rw [Finsupp.mem_support_iff] at hnot ⊢; push Not at hnot
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hnot, hr0]

private theorem quasiShuffleWord_assoc_aux (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (hass : ∀ a b c : L,
      dia₀ (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
      dia₀ (Finsupp.single a 1) (dia₀ (Finsupp.single b 1) (Finsupp.single c 1))) :
    ∀ (n : ℕ) (u v w : FreeMonoid L),
      u.toList.length + v.toList.length + w.toList.length ≤ n →
      quasiShuffle dia₀ (quasiShuffle dia₀ (wordSingle u) (wordSingle v)) (wordSingle w) =
        quasiShuffle dia₀ (wordSingle u) (quasiShuffle dia₀ (wordSingle v) (wordSingle w))
  | 0, u, v, w, hn => by
    have hu : u = 1 := by ext; cases h : u.toList <;> simp_all
    simp [hu, quasiShuffle, ← MonoidAlgebra.one_def]
  | n + 1, u, v, w, hn => by
    have ih : ∀ (x y z : WordAlgebra R L),
        (∀ u' ∈ x.coeff.support, ∀ v' ∈ y.coeff.support, ∀ w' ∈ z.coeff.support,
          u'.toList.length + v'.toList.length + w'.toList.length <
            u.toList.length + v.toList.length + w.toList.length) →
        quasiShuffle dia₀ (quasiShuffle dia₀ x y) z =
          quasiShuffle dia₀ x (quasiShuffle dia₀ y z) := by
      intro x y z hlt
      induction x using MonoidAlgebra.induction generalizing y z with
      | zero => simp
      | single_add u' r' x' hr' hr0 ihx =>
        simp only [map_add, LinearMap.add_apply, ihx y z fun u'' hu'' v' hv' w' hw' =>
          hlt u'' (classical_mem_support_single_add hr' hu'') v' hv' w' hw']
        congr 1; induction y using MonoidAlgebra.induction generalizing z with
        | zero => simp
        | single_add v' s' y' hs' hs0 ihy =>
          simp only [map_add, LinearMap.add_apply, ihy z fun u'' hu'' v'' hv'' w' hw' =>
            hlt u'' hu'' v'' (classical_mem_support_single_add hs' hv'') w' hw']
          congr 1; induction z using MonoidAlgebra.induction with
          | zero => simp
          | single_add w' t' z' ht' ht0 ihz =>
            have hlt' := hlt u' (classical_self_mem_support_single_add hr' hr0)
              v' (classical_self_mem_support_single_add hs' hs0)
              w' (classical_self_mem_support_single_add ht' ht0)
            simp only [map_add, ihz fun u'' hu'' v'' hv'' w'' hw'' =>
              hlt u'' hu'' v'' hv'' w'' (classical_mem_support_single_add ht' hw'')]
            congr 1
            rw [(by ext; simp : MonoidAlgebra.single u' r' = r' • wordSingle u'),
              (by ext; simp : MonoidAlgebra.single v' s' = s' • wordSingle v'),
              (by ext; simp : MonoidAlgebra.single w' t' = t' • wordSingle w')]
            simp only [map_smul, LinearMap.smul_apply, smul_smul]
            congr 1; · ring
            · exact quasiShuffleWord_assoc_aux dia₀ hass n u' v' w' (by omega)
    cases hu : u.toList with
    | nil => simp [(by ext; simp [hu] : u = 1), quasiShuffle, ← MonoidAlgebra.one_def]
    | cons a xs =>
      cases hv : v.toList with
      | nil => simp [(by ext; simp [hv] : v = 1), quasiShuffle, ← MonoidAlgebra.one_def]
      | cons b ys =>
        cases hw : w.toList with
        | nil => simp [(by ext; simp [hw] : w = 1), quasiShuffle, ← MonoidAlgebra.one_def]
        | cons c zs =>
          have hu_eq : u = FreeMonoid.ofList (a :: xs) := by ext; simp [hu]
          have hv_eq : v = FreeMonoid.ofList (b :: ys) := by ext; simp [hv]
          have hw_eq : w = FreeMonoid.ofList (c :: zs) := by ext; simp [hw]
          have hsupp_len : ∀ (l : List L) (z' : FreeMonoid L),
              z' ∈ (wordSingle (R := R) (FreeMonoid.ofList l)).coeff.support →
              z'.toList.length = l.length := by
            classical
            intro l z' hz'
            simp only [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at hz'
            rw [Finsupp.single_apply] at hz'; split_ifs at hz' with h
            · subst h; simp
            · simp at hz'
          have ih3 : ∀ l₁ l₂ l₃ : List L,
              l₁.length + l₂.length + l₃.length <
                (a :: xs).length + (b :: ys).length + (c :: zs).length →
              quasiShuffle dia₀ (quasiShuffle dia₀ (wordSingle (FreeMonoid.ofList l₁))
                (wordSingle (FreeMonoid.ofList l₂))) (wordSingle (FreeMonoid.ofList l₃)) =
              quasiShuffle dia₀ (wordSingle (FreeMonoid.ofList l₁))
                (quasiShuffle dia₀ (wordSingle (FreeMonoid.ofList l₂))
                  (wordSingle (FreeMonoid.ofList l₃))) := fun l₁ l₂ l₃ hlen =>
            ih _ _ _ fun u' hu' v' hv' w' hw' => by
              rw [hsupp_len l₁ u' hu', hsupp_len l₂ v' hv', hsupp_len l₃ w' hw']
              simp [hu, hv, hw] at hlen ⊢; omega
          let U := wordSingle (R := R) (FreeMonoid.ofList xs)
          let V := wordSingle (R := R) (FreeMonoid.ofList ys)
          let W := wordSingle (R := R) (FreeMonoid.ofList zs)
          let AU := wordSingle (R := R) (FreeMonoid.ofList (a :: xs))
          let BV := wordSingle (R := R) (FreeMonoid.ofList (b :: ys))
          let CW := wordSingle (R := R) (FreeMonoid.ofList (c :: zs))
          have hAU : AU = letterSingle a * U := by simp [AU, U, MonoidAlgebra.single_mul_single]
          have hBV : BV = letterSingle b * V := by simp [BV, V, MonoidAlgebra.single_mul_single]
          have hCW : CW = letterSingle c * W := by simp [CW, W, MonoidAlgebra.single_mul_single]
          have hmul_step : ∀ (x₁ x₂ : L) (X Y : WordAlgebra R L),
              quasiShuffle dia₀ (letterSingle x₁ * X) (letterSingle x₂ * Y) =
                letterSingle x₁ * quasiShuffle dia₀ X (letterSingle x₂ * Y) +
                letterSingle x₂ * quasiShuffle dia₀ (letterSingle x₁ * X) Y +
                lettersToWordAlgebra R L (dia₀ (Finsupp.single x₁ 1) (Finsupp.single x₂ 1)) *
                  quasiShuffle dia₀ X Y := fun x₁ x₂ X Y => by
            simpa only [quasiShuffle, diaSingle_liftClassicalDia] using
              genQuasiShuffle_letterSingle_mul (liftClassicalDia dia₀) x₁ x₂ X Y
          have h_ab : quasiShuffle dia₀ AU BV =
              letterSingle a * quasiShuffle dia₀ U BV +
              letterSingle b * quasiShuffle dia₀ AU V +
              lettersToWordAlgebra R L (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) *
                quasiShuffle dia₀ U V := by
            rw [hAU, hBV, hmul_step, ← hAU, ← hBV]
          have h_bc : quasiShuffle dia₀ BV CW =
              letterSingle b * quasiShuffle dia₀ V CW +
              letterSingle c * quasiShuffle dia₀ BV W +
              lettersToWordAlgebra R L (dia₀ (Finsupp.single b 1) (Finsupp.single c 1)) *
                quasiShuffle dia₀ V W := by
            rw [hBV, hCW, hmul_step, ← hBV, ← hCW]
          have hL_exp : quasiShuffle dia₀ (quasiShuffle dia₀ AU BV) CW =
              quasiShuffle dia₀ (letterSingle a * quasiShuffle dia₀ U BV) (letterSingle c * W) +
              quasiShuffle dia₀ (letterSingle b * quasiShuffle dia₀ AU V) (letterSingle c * W) +
              quasiShuffle dia₀
                (lettersToWordAlgebra R L (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) *
                  quasiShuffle dia₀ U V) (letterSingle c * W) := by
            rw [h_ab, hCW]; simp only [map_add, LinearMap.add_apply]
          have hR_exp : quasiShuffle dia₀ AU (quasiShuffle dia₀ BV CW) =
              quasiShuffle dia₀ (letterSingle a * U) (letterSingle b * quasiShuffle dia₀ V CW) +
              quasiShuffle dia₀ (letterSingle a * U) (letterSingle c * quasiShuffle dia₀ BV W) +
              quasiShuffle dia₀ (letterSingle a * U)
                (lettersToWordAlgebra R L (dia₀ (Finsupp.single b 1) (Finsupp.single c 1)) *
                  quasiShuffle dia₀ V W) := by
            rw [h_bc, hAU]; simp only [map_add]
          rw [hu_eq, hv_eq, hw_eq]
          change quasiShuffle dia₀ (quasiShuffle dia₀ AU BV) CW =
            quasiShuffle dia₀ AU (quasiShuffle dia₀ BV CW)
          rw [hL_exp, hR_exp, hmul_step, hmul_step, quasiShuffle_letters_mul_left,
            hmul_step, hmul_step, quasiShuffle_letters_mul_right]
          simp only [← hCW, ← hAU]
          have h258 :
              letterSingle c * quasiShuffle dia₀ (letterSingle a * quasiShuffle dia₀ U BV) W +
              letterSingle c * quasiShuffle dia₀ (letterSingle b * quasiShuffle dia₀ AU V) W +
              letterSingle c * quasiShuffle dia₀
                (lettersToWordAlgebra R L (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) *
                  quasiShuffle dia₀ U V) W =
              letterSingle c * quasiShuffle dia₀ AU (quasiShuffle dia₀ BV W) := by
            simp only [← mul_add, ← map_add, ← LinearMap.add_apply, ← h_ab]
            exact congrArg (letterSingle c * ·) (ih3 (a :: xs) (b :: ys) zs (by simp))
          have hAssocAdd : ∀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ : WordAlgebra R L,
              (p₁ + p₂ + p₃) + (p₄ + p₅ + p₆) + (p₇ + p₈ + p₉) =
              (p₂ + p₅ + p₈) + p₁ + p₃ + p₄ + p₆ + p₇ + p₉ := fun _ _ _ _ _ _ _ _ _ => by abel
          rw [hAssocAdd, h258]; dsimp only [AU, BV, CW, U, V, W] at h_bc ⊢
          rw [ih3 xs (b :: ys) (c :: zs) (by simp), ih3 (a :: xs) ys (c :: zs) (by simp),
            ih3 xs ys (c :: zs) (by simp; omega), ih3 xs (b :: ys) zs (by simp; omega),
            ih3 (a :: xs) ys zs (by simp; omega), ih3 xs ys zs (by simp; omega),
            h_bc, map_add, map_add, mul_add, mul_add, hass a b c]
          abel

/-- Associativity of the classical quasi-shuffle product $\ast_\diamond$ for any associative
$\mathcal{R}$-bilinear product $\diamond : \mathcal{R}L \times \mathcal{R}L \to \mathcal{R}L$. -/
theorem quasiShuffle_assoc (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (hass : ∀ a b c : L,
      dia₀ (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
      dia₀ (Finsupp.single a 1) (dia₀ (Finsupp.single b 1) (Finsupp.single c 1)))
    (x y z : WordAlgebra R L) :
    quasiShuffle dia₀ (quasiShuffle dia₀ x y) z =
      quasiShuffle dia₀ x (quasiShuffle dia₀ y z) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
  | single u r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hy₁ hy₂ => simp [hy₁, hy₂]
    | single v s =>
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      | single w t =>
        rw [(by ext; simp : MonoidAlgebra.single u r = r • wordSingle u),
          (by ext; simp : MonoidAlgebra.single v s = s • wordSingle v),
          (by ext; simp : MonoidAlgebra.single w t = t • wordSingle w)]
        simp only [map_smul, LinearMap.smul_apply, smul_smul]
        congr 1; · ring
        · exact quasiShuffleWord_assoc_aux dia₀ hass _ u v w le_rfl

/-- Commutativity of the classical quasi-shuffle product $\ast_\diamond$. -/
theorem quasiShuffle_comm (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (hcomm : ∀ a b : L, dia₀ (Finsupp.single a 1) (Finsupp.single b 1) =
      dia₀ (Finsupp.single b 1) (Finsupp.single a 1))
    (x y : WordAlgebra R L) : quasiShuffle dia₀ x y = quasiShuffle dia₀ y x :=
  genQuasiShuffle_comm (liftClassicalDia dia₀)
    (fun a b => congrArg (lettersToWordAlgebra R L) (hcomm a b)) x y

/-- Commutative ring structure on $(\mathcal{R}\langle L \rangle, \ast_\diamond)$ for any
commutative associative $\diamond : \mathcal{R}L \times \mathcal{R}L \to \mathcal{R}L$. -/
@[instance_reducible] noncomputable def quasiShuffleCommRing
    (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (hcomm : ∀ a b : L, dia₀ (Finsupp.single a 1) (Finsupp.single b 1) =
      dia₀ (Finsupp.single b 1) (Finsupp.single a 1))
    (hass : ∀ a b c : L,
      dia₀ (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
      dia₀ (Finsupp.single a 1) (dia₀ (Finsupp.single b 1) (Finsupp.single c 1))) :
    CommRing (WordAlgebra R L) where
  toAddCommGroup := inferInstance; mul x y := quasiShuffle dia₀ x y; one := 1
  mul_assoc := quasiShuffle_assoc dia₀ hass
  one_mul := genQuasiShuffle_one_left (liftClassicalDia dia₀)
  mul_one := genQuasiShuffle_one_right (liftClassicalDia dia₀)
  left_distrib x y z := map_add (quasiShuffle dia₀ x) y z
  right_distrib x y z := by
    change quasiShuffle dia₀ (x + y) z = quasiShuffle dia₀ x z + quasiShuffle dia₀ y z; simp
  zero_mul x := by change quasiShuffle dia₀ 0 x = 0; simp
  mul_zero x := map_zero (quasiShuffle dia₀ x); mul_comm := quasiShuffle_comm dia₀ hcomm
  npow := @npowRec _ ⟨1⟩ ⟨fun x y => quasiShuffle dia₀ x y⟩
  npow_zero _ := rfl; npow_succ _ _ := rfl
  natCast n := (n : R) • (1 : WordAlgebra R L); natCast_zero := by simp
  natCast_succ n := by simp [add_smul]
  intCast n := (n : R) • (1 : WordAlgebra R L); intCast_ofNat n := by dsimp [Nat.cast]; simp
  intCast_negSucc n := by
    change (Int.negSucc n : R) • (1 : WordAlgebra R L) = -(((n + 1 : ℕ) : R) • 1)
    simp [Int.negSucc_eq, add_smul, neg_add_rev]

/-- Commutative $\mathcal{R}$-algebra structure on
$(\mathcal{R}\langle L \rangle, \ast_\diamond)$ for any commutative associative
$\diamond : \mathcal{R}L \times \mathcal{R}L \to \mathcal{R}L$. -/
@[instance_reducible] noncomputable def quasiShuffleAlgebra
    (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (hcomm : ∀ a b : L, dia₀ (Finsupp.single a 1) (Finsupp.single b 1) =
      dia₀ (Finsupp.single b 1) (Finsupp.single a 1))
    (hass : ∀ a b c : L,
      dia₀ (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
      dia₀ (Finsupp.single a 1) (dia₀ (Finsupp.single b 1) (Finsupp.single c 1))) :
    @Algebra R (WordAlgebra R L) _ (quasiShuffleCommRing dia₀ hcomm hass).toSemiring :=
  @Algebra.ofModule R (WordAlgebra R L) _ (quasiShuffleCommRing dia₀ hcomm hass).toSemiring
    inferInstance
    (fun r x y => by change quasiShuffle dia₀ (r • x) y = r • quasiShuffle dia₀ x y; simp)
    (fun r x y => by change quasiShuffle dia₀ x (r • y) = r • quasiShuffle dia₀ x y; simp)

end ClassicalQuasiShuffle

end Papers.arxiv_2303_12386
