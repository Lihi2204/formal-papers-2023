module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12386.QMzv
public import Papers.arxiv_2303_12386.GeneralizedQuasiShuffleAssoc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# $q$-Shuffle Product and Multiplicativity of $\mathrm{Li}^q$ and $\zeta_q$

Formalization of Section 3.2 (lines 1102–1196) and the Introduction
$q$-shuffle expansion of $\zeta_q(2)\zeta_q(3)$ (lines 208–212) of Masataka Satoh,
*Generalized quasi-shuffle products* (`arXiv:2303.12386v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `qShuffleDiaFun`, `qShuffleDia`, `qShuffle`:
  the $\mathcal{C}$-bilinear product $\diamond_q$ on $\mathcal{C}\{a, b\}$ and the induced
  generalized quasi-shuffle product $\shuffle_q$ on
  $\widehat{\mathfrak{H}} = \mathcal{C}\langle a, b \rangle$ (Definition 3.14).
- `qShuffleDia_comm`, `qShuffleDia_factorizable`, `qShuffleDia_assoc`,
  `qShuffle_comm`, `qShuffle_assoc`, `qShuffleCommRing`, `qShuffleAlgebra`:
  commutativity, single-tail factorizability, and associativity of $\diamond_q$, making
  $(\widehat{\mathfrak{H}}, \shuffle_q)$ a commutative $\mathcal{C}$-algebra.
- `qShuffle_mem_qHatOne`, `qShuffle_mem_qHatZero`:
  closure of the submodules $\widehat{\mathfrak{H}}^1$ and $\widehat{\mathfrak{H}}^0$ under
  $\shuffle_q$.
- `qAction_mul_of_letter`:
  Leibniz-type product identity $( \alpha f )(\beta g) = \alpha f (\beta g) +
  \beta (\alpha f) g + (\alpha \diamond_q \beta)(fg)$ on $z\mathbb{Q}[[q, z]]$
  (Proposition 3.15).
- `qLi_qShuffle`:
  multiplicativity $\mathrm{Li}^q(w \shuffle_q u) = \mathrm{Li}^q(w)\mathrm{Li}^q(u)$ for
  $w, u \in \widehat{\mathfrak{H}}^1$ (Theorem 3.16).
- `evalZOne`, `IsZVanishBelowDiag`, `qZeta_qShuffle`:
  specialization $z \mapsto 1$ on $\mathbb{Q}[[q]][[qz]]$ and Corollary 3.17
  ($\zeta_q(w)\zeta_q(u) = \zeta_q(w \shuffle_q u)$ for $w, u \in \widehat{\mathfrak{H}}^0$).
- `qShuffle_qGenE_two_three`, `qMzv_two_mul_three_qShuffle`:
  explicit expansion of $e_2 \shuffle_q e_3$ and $\zeta_q(2)\zeta_q(3)$ in the Introduction.

## Source correspondence

- Introduction (lines 208–212): `qShuffle_qGenE_two_three`, `qMzv_two_mul_three_qShuffle`.
- Definition 3.14 (lines 1106–1121): `qShuffleDiaFun`, `qShuffleDia`,
  `qShuffle`.
- Algebraic structure & subalgebras (lines 1123–1125): `qShuffleDia_comm`,
  `qShuffleDia_factorizable`, `qShuffleDia_assoc`, `qShuffle_comm`, `qShuffle_assoc`,
  `qShuffleCommRing`, `qShuffleAlgebra`, `qShuffle_mem_qHatOne`, `qShuffle_mem_qHatZero`.
- Proposition 3.15 (lines 1128–1134): `qAction_mul_of_letter`.
- Theorem 3.16 (lines 1167–1170): `qLi_qShuffle`.
- Corollary 3.17 (lines 1187–1193): `qZeta_qShuffle`.

## Formalization notes

None in Section 3.2 (lines 1102–1196) or Introduction lines 208–212.
-/

public section

namespace Papers.arxiv_2303_12386

open scoped Papers.arxiv_2303_12386

/-! ### Section 1: Definition and Algebraic Properties of $\diamond_q$ and $\shuffle_q$ -/

/-- Letter-pair product defining $\diamond_q$ on $\{a, b\}$. -/
noncomputable def qShuffleDiaFun : QLetter → QLetter → QAlgebra
  | .a, .a => (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • letterSingle QLetter.a
  | .a, .b => -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b)
  | .b, .a => -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b)
  | .b, .b => -wordSingle (FreeMonoid.of .b * FreeMonoid.of .b)

/-- The $\mathcal{C}$-bilinear product $\diamond_q : \mathcal{C}L \times \mathcal{C}L \to
\mathcal{C}\langle L \rangle$ for $L = \{a, b\}$. -/
noncomputable def qShuffleDia :
    (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ] QAlgebra :=
  mkBilinearDia qShuffleDiaFun

/-- The $q$-shuffle product $\shuffle_q$ on $\widehat{\mathfrak{H}}$. -/
noncomputable def qShuffle :
    QAlgebra →ₗ[LaurentPolynomial ℚ] QAlgebra →ₗ[LaurentPolynomial ℚ] QAlgebra :=
  genQuasiShuffle qShuffleDia

lemma qShuffleDia_def : qShuffleDia = mkBilinearDia qShuffleDiaFun := by rfl
lemma qShuffle_def : qShuffle = genQuasiShuffle qShuffleDia := by rfl

@[simp] lemma diaSingle_qShuffleDia_a_a :
    diaSingle qShuffleDia .a .a =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • letterSingle QLetter.a := by
  simp [qShuffleDia, qShuffleDiaFun]
@[simp] lemma diaSingle_qShuffleDia_a_b :
    diaSingle qShuffleDia .a .b = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b) := by
  simp [qShuffleDia, qShuffleDiaFun]
@[simp] lemma diaSingle_qShuffleDia_b_a :
    diaSingle qShuffleDia .b .a = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b) := by
  simp [qShuffleDia, qShuffleDiaFun]
@[simp] lemma diaSingle_qShuffleDia_b_b :
    diaSingle qShuffleDia .b .b = -wordSingle (FreeMonoid.of .b * FreeMonoid.of .b) := by
  simp [qShuffleDia, qShuffleDiaFun]

@[simp] lemma qShuffle_one_left (y : QAlgebra) : qShuffle 1 y = y :=
  genQuasiShuffle_one_left qShuffleDia y
@[simp] lemma qShuffle_one_right (x : QAlgebra) : qShuffle x 1 = x :=
  genQuasiShuffle_one_right qShuffleDia x

lemma qShuffle_letterSingle_mul (α β : QLetter) (x y : QAlgebra) :
    qShuffle (letterSingle α * x) (letterSingle β * y) =
      letterSingle α * qShuffle x (letterSingle β * y) +
        letterSingle β * qShuffle (letterSingle α * x) y +
        diaSingle qShuffleDia α β * qShuffle x y :=
  genQuasiShuffle_letterSingle_mul qShuffleDia α β x y

lemma qShuffle_letterSingle_letterSingle (α β : QLetter) :
    qShuffle (letterSingle α) (letterSingle β) =
      letterSingle α * letterSingle β + letterSingle β * letterSingle α +
        diaSingle qShuffleDia α β :=
  genQuasiShuffle_letterSingle_letterSingle qShuffleDia α β

lemma qShuffle_single_single (u v : QWord) (r s : LaurentPolynomial ℚ) :
    qShuffle (MonoidAlgebra.single u r) (MonoidAlgebra.single v s) =
      (r * s) • genQuasiShuffleWord qShuffleDia u v :=
  genQuasiShuffle_single_single qShuffleDia u v r s

/-- Commutativity of $\diamond_q$ on $\{a, b\}$. -/
theorem qShuffleDia_comm : IsCommDia qShuffleDia := by
  intro x y; cases x <;> cases y <;> simp

/-- Single-tail factorizability of $\diamond_q$. -/
theorem qShuffleDia_factorizable : IsFactorizableDia qShuffleDia := by
  intro x y
  cases x <;> cases y
  · rw [diaSingle_qShuffleDia_a_a, MonoidAlgebra.smul_single', mul_one]
    exact exists_factor_of_single_pos (LaurentPolynomial.T 1) (FreeMonoid.of QLetter.a) (by simp)
  · rw [diaSingle_qShuffleDia_a_b, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : LaurentPolynomial ℚ)
      (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b) (by simp)
  · rw [diaSingle_qShuffleDia_b_a, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : LaurentPolynomial ℚ)
      (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b) (by simp)
  · rw [diaSingle_qShuffleDia_b_b, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : LaurentPolynomial ℚ)
      (FreeMonoid.of QLetter.b * FreeMonoid.of QLetter.b) (by simp)

private lemma laurent_T_ne_zero (n : ℤ) : (LaurentPolynomial.T n : LaurentPolynomial ℚ) ≠ 0 := by
  intro h
  have h1 : (LaurentPolynomial.T n : LaurentPolynomial ℚ) * LaurentPolynomial.T (-n) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private lemma diaLen_qShuffleDia_a_a :
    diaLen qShuffleDia qShuffleDia_factorizable .a .a = 1 := by
  have h := diaLen_eq_of_single qShuffleDia_factorizable (laurent_T_ne_zero 1)
    (by rw [diaSingle_qShuffleDia_a_a, MonoidAlgebra.smul_single', mul_one] :
      diaSingle qShuffleDia .a .a =
        MonoidAlgebra.single (FreeMonoid.of QLetter.a) (LaurentPolynomial.T 1)) (by simp)
  simpa using h

private lemma diaLen_qShuffleDia_a_b :
    diaLen qShuffleDia qShuffleDia_factorizable .a .b = 2 := by
  have h := diaLen_eq_of_single qShuffleDia_factorizable (neg_ne_zero.mpr one_ne_zero)
    (by simp [MonoidAlgebra.single_neg] :
      diaSingle qShuffleDia .a .b =
        MonoidAlgebra.single (FreeMonoid.of QLetter.a * FreeMonoid.of .b) (-1)) (by simp)
  simpa using h

private lemma diaLen_qShuffleDia_b_a :
    diaLen qShuffleDia qShuffleDia_factorizable .b .a = 2 := by
  have h := diaLen_eq_of_single qShuffleDia_factorizable (neg_ne_zero.mpr one_ne_zero)
    (by simp [MonoidAlgebra.single_neg] :
      diaSingle qShuffleDia .b .a =
        MonoidAlgebra.single (FreeMonoid.of QLetter.a * FreeMonoid.of .b) (-1)) (by simp)
  simpa using h

private lemma diaLen_qShuffleDia_b_b :
    diaLen qShuffleDia qShuffleDia_factorizable .b .b = 2 := by
  have h := diaLen_eq_of_single qShuffleDia_factorizable (neg_ne_zero.mpr one_ne_zero)
    (by simp [MonoidAlgebra.single_neg] :
      diaSingle qShuffleDia .b .b =
        MonoidAlgebra.single (FreeMonoid.of QLetter.b * FreeMonoid.of .b) (-1)) (by simp)
  simpa using h

private lemma headOp_diaSingle_qShuffleDia (x y : QLetter) :
    headOp (LaurentPolynomial ℚ) QLetter (diaSingle qShuffleDia x y) =
      match x, y with
      | .a, .a => (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • letterSingle QLetter.a
      | .a, .b => (-1 : LaurentPolynomial ℚ) • letterSingle QLetter.a
      | .b, .a => (-1 : LaurentPolynomial ℚ) • letterSingle QLetter.a
      | .b, .b => (-1 : LaurentPolynomial ℚ) • letterSingle QLetter.b := by
  cases x <;> cases y <;> simp

private lemma tailOp_diaSingle_qShuffleDia (x y : QLetter) :
    tailOp (diaSingle qShuffleDia x y) =
      match x, y with
      | .a, .a => 1
      | .a, .b => letterSingle QLetter.b
      | .b, .a => letterSingle QLetter.b
      | .b, .b => letterSingle QLetter.b := by
  cases x <;> cases y
  · have h : diaSingle qShuffleDia .a .a =
        MonoidAlgebra.single (FreeMonoid.of QLetter.a) (LaurentPolynomial.T 1) := by
      rw [diaSingle_qShuffleDia_a_a, MonoidAlgebra.smul_single', mul_one]
    rw [h, tailOp_single_of_ne_zero _ (laurent_T_ne_zero 1), tailWord_of]
    rfl
  · have h : diaSingle qShuffleDia .a .b =
        MonoidAlgebra.single (FreeMonoid.of QLetter.a * FreeMonoid.of .b) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [h, tailOp_single_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), tailWord_of_mul]
  · have h : diaSingle qShuffleDia .b .a =
        MonoidAlgebra.single (FreeMonoid.of QLetter.a * FreeMonoid.of .b) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [h, tailOp_single_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), tailWord_of_mul]
  · have h : diaSingle qShuffleDia .b .b =
        MonoidAlgebra.single (FreeMonoid.of QLetter.b * FreeMonoid.of .b) (-1) := by
      simp [MonoidAlgebra.single_neg]
    rw [h, tailOp_single_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), tailWord_of_mul]

private lemma diaLetter_smul_letterSingle (r : LaurentPolynomial ℚ) (x y : QLetter) :
    diaLetter qShuffleDia (r • letterSingle x) (letterSingle y) =
      r • diaSingle qShuffleDia x y := by
  rw [diaLetter_smul_left, diaLetter_letterSingle]

private lemma diaLetter_letterSingle_smul (x y : QLetter) (r : LaurentPolynomial ℚ) :
    diaLetter qShuffleDia (letterSingle x) (r • letterSingle y) =
      r • diaSingle qShuffleDia x y := by
  rw [diaLetter_smul_right, diaLetter_letterSingle]

/-- Associativity condition for $\diamond_q$. -/
theorem qShuffleDia_assoc : IsAssocDia qShuffleDia qShuffleDia_factorizable := by
  let _ : Nonempty QLetter := ⟨.a⟩
  refine isAssocDia_of_comm qShuffleDia qShuffleDia_comm qShuffleDia_factorizable ?_ ?_
  · intro x y c
    rw [headOp_diaSingle_qShuffleDia, tailOp_diaSingle_qShuffleDia,
      headOp_diaSingle_qShuffleDia, tailOp_diaSingle_qShuffleDia]
    cases x <;> cases y <;> cases c <;> dsimp only
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul]
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul, diaSingle_qShuffleDia_a_b,
        diaSingle_qShuffleDia_a_a, mul_one, neg_one_smul, neg_mul, smul_neg, smul_mul_assoc,
        letterSingle_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul]
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul]
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul, diaSingle_qShuffleDia_a_a,
        diaSingle_qShuffleDia_b_a, mul_one, neg_one_smul, neg_mul, smul_neg, smul_mul_assoc,
        letterSingle_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul, diaSingle_qShuffleDia_a_b,
        diaSingle_qShuffleDia_b_a]
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul]
    · rw [diaLetter_smul_letterSingle, diaLetter_letterSingle_smul]
  · intro x y c hlen
    have htail : tailOp (diaSingle qShuffleDia x y) = letterSingle QLetter.b := by
      rw [tailOp_diaSingle_qShuffleDia]
      cases x <;> cases y
      · rw [diaLen_qShuffleDia_a_a] at hlen; omega
      · rfl
      · rfl
      · rfl
    dsimp only
    rw [htail, headLetter_letterSingle, headOp_single, headWord_of]
    cases c <;> simp [MonoidAlgebra.single_mul_single]

/-- Commutativity of the $q$-shuffle product $\shuffle_q$ on $\widehat{\mathfrak{H}}$. -/
theorem qShuffle_comm (x y : QAlgebra) : qShuffle x y = qShuffle y x :=
  genQuasiShuffle_comm qShuffleDia qShuffleDia_comm x y

/-- Associativity of the $q$-shuffle product $\shuffle_q$ on $\widehat{\mathfrak{H}}$. -/
theorem qShuffle_assoc (x y z : QAlgebra) :
    qShuffle (qShuffle x y) z = qShuffle x (qShuffle y z) :=
  genQuasiShuffle_assoc qShuffleDia qShuffleDia_factorizable qShuffleDia_assoc x y z

/-- Commutative ring structure on $\widehat{\mathfrak{H}}$ equipped with $\shuffle_q$. -/
@[instance_reducible] noncomputable def qShuffleCommRing : CommRing QAlgebra :=
  genQuasiShuffleCommRing qShuffleDia qShuffleDia_comm qShuffleDia_factorizable qShuffleDia_assoc

/-- Commutative $\mathcal{C}$-algebra structure on $\widehat{\mathfrak{H}}$ equipped with
$\shuffle_q$. -/
@[instance_reducible] noncomputable def qShuffleAlgebra :
    @Algebra (LaurentPolynomial ℚ) QAlgebra _ qShuffleCommRing.toSemiring :=
  genQuasiShuffleAlgebra qShuffleDia qShuffleDia_comm qShuffleDia_factorizable qShuffleDia_assoc

/-! ### Section 2: Closure of $\widehat{\mathfrak{H}}^1$ and $\widehat{\mathfrak{H}}^0$ -/

private lemma isQOneWord_tail {α : QLetter} {w' : QWord}
    (hw : IsQOneWord (FreeMonoid.of α * w')) : IsQOneWord w' := by
  by_cases hw' : w' = 1
  · exact Or.inl hw'
  · right
    have hne : w'.toList ≠ [] := by intro h; apply hw'; ext; simp [h]
    rcases hw with h1 | hlast
    · exfalso; have := congrArg FreeMonoid.toList h1; simp at this
    · simpa [FreeMonoid.toList_mul, List.getLast?_cons_of_ne_nil hne] using hlast

private lemma eq_b_of_isQOneWord_of {α : QLetter} (h : IsQOneWord (FreeMonoid.of α)) :
    α = .b := by
  rcases h with h1 | hlast
  · exfalso; have := congrArg FreeMonoid.toList h1; simp at this
  · cases α with
    | a => simp at hlast
    | b => rfl

private lemma isQOneWord_mul_of_ne_one {p z : QWord} (hz : z ≠ 1) (hz1 : IsQOneWord z) :
    p * z ≠ 1 ∧ IsQOneWord (p * z) := by
  have hzne : z.toList ≠ [] := by intro h; apply hz; ext; simp [h]
  have hzlast : z.toList.getLast? = some .b := hz1.resolve_left hz
  refine ⟨fun h1 ↦ ?_, Or.inr ?_⟩
  · have := congrArg FreeMonoid.toList h1
    simp [FreeMonoid.toList_mul, hzne] at this
  · rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hzne]
    exact hzlast

private lemma genQuasiShuffleWord_qShuffleDia_support_ends_b :
    ∀ (n : ℕ) (w u : QWord),
      w.toList.length + u.toList.length ≤ n →
      IsQOneWord w → IsQOneWord u → (w ≠ 1 ∨ u ≠ 1) →
      ∀ z ∈ (genQuasiShuffleWord qShuffleDia w u).coeff.support,
        z ≠ 1 ∧ z.toList.getLast? = some .b
  | 0, w, u, hn, _, _, hne => by
    exfalso
    rcases hne with hw | hu
    · have : w.toList ≠ [] := by intro h; apply hw; ext; simp [h]
      cases h : w.toList <;> simp_all
    · have : u.toList ≠ [] := by intro h; apply hu; ext; simp [h]
      cases h : u.toList <;> simp_all
  | n + 1, w, u, hn, hw1, hu1, hne => by
    classical
    cases hw : w.toList with
    | nil =>
      have hw_eq : w = 1 := by ext; simp [hw]
      subst hw_eq
      have hu_ne : u ≠ 1 := hne.resolve_left (not_not.mpr rfl)
      rw [genQuasiShuffleWord_one_left]
      intro z hz
      simp only [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at hz
      rw [Finsupp.single_apply] at hz
      split_ifs at hz with hzw
      · subst hzw; exact ⟨hu_ne, hu1.resolve_left hu_ne⟩
      · simp at hz
    | cons α xs =>
      cases hu : u.toList with
      | nil =>
        have hu_eq : u = 1 := by ext; simp [hu]
        subst hu_eq
        have hw_ne : w ≠ 1 := fun h1 ↦ by simp [h1] at hw
        rw [genQuasiShuffleWord_one_right]
        intro z hz
        simp only [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at hz
        rw [Finsupp.single_apply] at hz
        split_ifs at hz with hzw
        · subst hzw; exact ⟨hw_ne, hw1.resolve_left hw_ne⟩
        · simp at hz
      | cons β ys =>
        let w' := FreeMonoid.ofList xs
        let u' := FreeMonoid.ofList ys
        have hw_eq : w = FreeMonoid.of α * w' := by ext; simp [hw, w']
        have hu_eq : u = FreeMonoid.of β * u' := by ext; simp [hu, u']
        have hw'1 : IsQOneWord w' := isQOneWord_tail (hw_eq ▸ hw1)
        have hu'1 : IsQOneWord u' := isQOneWord_tail (hu_eq ▸ hu1)
        have hu_ne : FreeMonoid.of β * u' ≠ 1 := fun h1 ↦ by
          have := congrArg FreeMonoid.toList h1; simp at this
        have hw_ne : FreeMonoid.of α * w' ≠ 1 := fun h1 ↦ by
          have := congrArg FreeMonoid.toList h1; simp at this
        have hmul_prop : ∀ (p : QWord) (c : LaurentPolynomial ℚ) (f : QAlgebra),
            (∀ z' ∈ f.coeff.support, z' ≠ 1 ∧ z'.toList.getLast? = some .b) →
            ∀ z ∈ (MonoidAlgebra.single p c * f).coeff.support,
              z ≠ 1 ∧ z.toList.getLast? = some .b := by
          intro p c f hf z hz
          have hex : (MonoidAlgebra.single p c * f).coeff z ≠ 0 := Finsupp.mem_support_iff.mp hz
          rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, Finset.mul_sum] at hex
          have hsum_coeff : ∀ s : Finset QWord,
              (∑ i ∈ s, MonoidAlgebra.single p c * MonoidAlgebra.single i (f.coeff i)).coeff z =
                ∑ i ∈ s, (MonoidAlgebra.single p c *
                  MonoidAlgebra.single i (f.coeff i)).coeff z := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx,
                MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
          rw [hsum_coeff] at hex
          obtain ⟨z', hz'f, hz'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hex
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
            Finsupp.single_apply] at hz'ne
          split_ifs at hz'ne with hpz
          · subst hpz
            obtain ⟨hz'1, hz'b⟩ := hf z' hz'f
            have hm := isQOneWord_mul_of_ne_one (p := p) hz'1 (Or.inr hz'b)
            exact ⟨hm.1, hm.2.resolve_left hm.1⟩
          · exact absurd rfl hz'ne
        rw [hw_eq, hu_eq, genQuasiShuffleWord_of_mul]
        intro z hz
        have hz' := Finset.mem_union.mp (Finsupp.support_add hz)
        rcases hz' with hz12 | hz3
        · rcases Finset.mem_union.mp (Finsupp.support_add hz12) with hz1 | hz2
          · exact hmul_prop (FreeMonoid.of α) 1 _
              (genQuasiShuffleWord_qShuffleDia_support_ends_b n w' (FreeMonoid.of β * u')
                (by simp [hw, hu, w', u'] at hn ⊢; omega) hw'1 (hu_eq ▸ hu1)
                (Or.inr hu_ne)) z hz1
          · exact hmul_prop (FreeMonoid.of β) 1 _
              (genQuasiShuffleWord_qShuffleDia_support_ends_b n (FreeMonoid.of α * w') u'
                (by simp [hw, hu, w', u'] at hn ⊢; omega) (hw_eq ▸ hw1) hu'1
                (Or.inl hw_ne)) z hz2
        · by_cases hw'u' : w' ≠ 1 ∨ u' ≠ 1
          · have hih := genQuasiShuffleWord_qShuffleDia_support_ends_b n w' u'
              (by simp [hw, hu, w', u'] at hn ⊢; omega) hw'1 hu'1 hw'u'
            have hmem3 : z ∈ (diaSingle qShuffleDia α β *
                genQuasiShuffleWord qShuffleDia w' u').coeff.support := hz3
            cases α <;> cases β
            · rw [diaSingle_qShuffleDia_a_a, MonoidAlgebra.smul_single', mul_one] at hmem3
              exact hmul_prop (FreeMonoid.of QLetter.a) (LaurentPolynomial.T 1) _ hih z hmem3
            · rw [diaSingle_qShuffleDia_a_b, wordSingle_def, ← MonoidAlgebra.single_neg] at hmem3
              exact hmul_prop (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b) (-1) _ hih z hmem3
            · rw [diaSingle_qShuffleDia_b_a, wordSingle_def, ← MonoidAlgebra.single_neg] at hmem3
              exact hmul_prop (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b) (-1) _ hih z hmem3
            · rw [diaSingle_qShuffleDia_b_b, wordSingle_def, ← MonoidAlgebra.single_neg] at hmem3
              exact hmul_prop (FreeMonoid.of QLetter.b * FreeMonoid.of QLetter.b) (-1) _ hih z hmem3
          · push Not at hw'u'
            rcases hw'u' with ⟨hw'1_eq, hu'1_eq⟩
            have hαb : α = .b := eq_b_of_isQOneWord_of (by simpa [hw_eq, hw'1_eq] using hw1)
            have hβb : β = .b := eq_b_of_isQOneWord_of (by simpa [hu_eq, hu'1_eq] using hu1)
            subst hαb; subst hβb
            have hb2 : -wordSingle (R := LaurentPolynomial ℚ)
                  (FreeMonoid.of .b * FreeMonoid.of .b) *
                genQuasiShuffleWord qShuffleDia w' u' =
                MonoidAlgebra.single (FreeMonoid.of .b * FreeMonoid.of .b) (-1) := by
              rw [hw'1_eq, hu'1_eq, genQuasiShuffleWord_one_left, wordSingle_def,
                ← MonoidAlgebra.single_neg, MonoidAlgebra.single_mul_single, mul_one, mul_one]
            rw [diaSingle_qShuffleDia_b_b, hb2] at hz3
            have hzb := Finset.mem_singleton.mp
              (Finset.mem_of_subset Finsupp.support_single_subset hz3)
            subst hzb
            refine ⟨fun h1 ↦ ?_, by simp [FreeMonoid.toList_mul]⟩
            have := congrArg FreeMonoid.toList h1; simp at this

/-- Closure of $\widehat{\mathfrak{H}}^1$ under $\shuffle_q$. -/
theorem qShuffle_mem_qHatOne {w u : QAlgebra} (hw : w ∈ QHatOne) (hu : u ∈ QHatOne) :
    qShuffle w u ∈ QHatOne := by
  rw [← MonoidAlgebra.sum_coeff_single w, ← MonoidAlgebra.sum_coeff_single u]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun y hy ↦ Submodule.sum_mem _ fun x hx ↦ ?_
  have hx1 : IsQOneWord x := mem_qHatOne_iff.mp hw x (Finsupp.mem_support_iff.mp hx)
  have hy1 : IsQOneWord y := mem_qHatOne_iff.mp hu y (Finsupp.mem_support_iff.mp hy)
  rw [qShuffle_single_single]
  refine Submodule.smul_mem _ _ ?_
  by_cases hxy : x = 1 ∧ y = 1
  · rcases hxy with ⟨rfl, rfl⟩
    rw [genQuasiShuffleWord_one_left]
    exact one_mem_qHatOne
  · rw [not_and_or] at hxy
    rw [mem_qHatOne_iff]
    intro z hz
    exact Or.inr (genQuasiShuffleWord_qShuffleDia_support_ends_b _ x y le_rfl hx1 hy1 hxy z
      (Finsupp.mem_support_iff.mpr hz)).2

/-- Closure of $\widehat{\mathfrak{H}}^0$ under $\shuffle_q$. -/
theorem qShuffle_mem_qHatZero {w u : QAlgebra} (hw : w ∈ QHatZero) (hu : u ∈ QHatZero) :
    qShuffle w u ∈ QHatZero := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single w, ← MonoidAlgebra.sum_coeff_single u]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun y hy ↦ Submodule.sum_mem _ fun x hx ↦ ?_
  have hx0 : IsQZeroWord x := mem_qHatZero_iff.mp hw x (Finsupp.mem_support_iff.mp hx)
  have hy0 : IsQZeroWord y := mem_qHatZero_iff.mp hu y (Finsupp.mem_support_iff.mp hy)
  rw [qShuffle_single_single]
  refine Submodule.smul_mem _ _ ?_
  rcases hx0 with rfl | ⟨hxa, hxb⟩
  · rw [genQuasiShuffleWord_one_left]
    exact single_mem_qHatZero hy0 1
  · rcases hy0 with rfl | ⟨hya, hyb⟩
    · rw [genQuasiShuffleWord_one_right]
      exact single_mem_qHatZero (Or.inr ⟨hxa, hxb⟩) 1
    · cases hxl : x.toList with
      | nil => simp [hxl] at hxa
      | cons a0 xs =>
        cases hyl : y.toList with
        | nil => simp [hyl] at hya
        | cons b0 ys =>
          have ha0 : a0 = .a := by simpa [hxl] using hxa
          have hb0 : b0 = .a := by simpa [hyl] using hya
          subst ha0; subst hb0
          let x' := FreeMonoid.ofList xs
          let y' := FreeMonoid.ofList ys
          have hx_eq : x = FreeMonoid.of .a * x' := by ext; simp [hxl, x']
          have hy_eq : y = FreeMonoid.of .a * y' := by ext; simp [hyl, y']
          have hx'1 : IsQOneWord x' := isQOneWord_tail (hx_eq ▸ Or.inr hxb)
          have hy'1 : IsQOneWord y' := isQOneWord_tail (hy_eq ▸ Or.inr hyb)
          have hx'_ne : x' ≠ 1 := by
            intro h1; rw [hx_eq, h1, mul_one] at hxb; simp at hxb
          have hy'_ne : y' ≠ 1 := by
            intro h1; rw [hy_eq, h1, mul_one] at hyb; simp at hyb
          have hpre_a : ∀ (c : LaurentPolynomial ℚ) (f : QAlgebra),
              (∀ z' ∈ f.coeff.support, z' ≠ 1 ∧ z'.toList.getLast? = some .b) →
              MonoidAlgebra.single (FreeMonoid.of .a) c * f ∈ QHatZero := by
            intro c f hf
            rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, Finset.mul_sum]
            refine Submodule.sum_mem _ fun z' hz' ↦ ?_
            rw [MonoidAlgebra.single_mul_single]
            obtain ⟨hz'1, hz'b⟩ := hf z' hz'
            have hzne : z'.toList ≠ [] := by intro h; apply hz'1; ext; simp [h]
            refine single_mem_qHatZero (Or.inr ⟨by simp [FreeMonoid.toList_mul], ?_⟩) _
            rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hzne]
            exact hz'b
          rw [hx_eq, hy_eq, genQuasiShuffleWord_of_mul, diaSingle_qShuffleDia_a_a,
            MonoidAlgebra.smul_single', mul_one]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact hpre_a 1 _ (genQuasiShuffleWord_qShuffleDia_support_ends_b _ x'
              (FreeMonoid.of .a * y') le_rfl hx'1 (hy_eq ▸ Or.inr hyb) (Or.inl hx'_ne))
          · exact hpre_a 1 _ (genQuasiShuffleWord_qShuffleDia_support_ends_b _
              (FreeMonoid.of .a * x') y' le_rfl (hx_eq ▸ Or.inr hxb) hy'1 (Or.inr hy'_ne))
          · exact hpre_a (LaurentPolynomial.T 1) _
              (genQuasiShuffleWord_qShuffleDia_support_ends_b _ x' y' le_rfl hx'1 hy'1
                (Or.inl hx'_ne))

/-! ### Section 3: Product Identity on $z\mathbb{Q}[[q, z]]$ and $\mathrm{Li}^q$ Multiplicativity -/

section LiQHomomorphism

private theorem one_sub_X_mul_qInt_sum_identity (i j : ℕ) :
    (1 - PowerSeries.X) *
      (PowerSeries.X ^ j * qInt i + PowerSeries.X ^ i * qInt j +
        (1 - PowerSeries.X) * qInt i * qInt j) =
      (1 - PowerSeries.X) * qInt (i + j) := by
  calc
    (1 - PowerSeries.X) *
        (PowerSeries.X ^ j * qInt i + PowerSeries.X ^ i * qInt j +
          (1 - PowerSeries.X) * qInt i * qInt j)
      = PowerSeries.X ^ j * ((1 - PowerSeries.X) * qInt i) +
          PowerSeries.X ^ i * ((1 - PowerSeries.X) * qInt j) +
          ((1 - PowerSeries.X) * qInt i) * ((1 - PowerSeries.X) * qInt j) := by ring
    _ = PowerSeries.X ^ j * (1 - PowerSeries.X ^ i) +
          PowerSeries.X ^ i * (1 - PowerSeries.X ^ j) +
          (1 - PowerSeries.X ^ i) * (1 - PowerSeries.X ^ j) := by
          rw [one_sub_X_mul_qInt, one_sub_X_mul_qInt]
    _ = 1 - PowerSeries.X ^ (i + j) := by rw [pow_add]; ring
    _ = (1 - PowerSeries.X) * qInt (i + j) := (one_sub_X_mul_qInt (i + j)).symm

private theorem qInt_sum_identity (i j : ℕ) :
    PowerSeries.X ^ j * qInt i + PowerSeries.X ^ i * qInt j +
      (1 - PowerSeries.X) * qInt i * qInt j = qInt (i + j) := by
  have hu : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ)) := by
    rw [← oneSubQUnit_val]; exact oneSubQUnit.isUnit
  exact hu.mul_left_cancel (one_sub_X_mul_qInt_sum_identity i j)

private theorem qActionAFactor_mul_identity (m0 n0 : ℕ) :
    (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) *
      (PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹) =
    (PowerSeries.X ^ (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1 + (n0 + 1)))⁻¹) *
      ((PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹) +
        (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) + (1 - PowerSeries.X)) := by
  have h1 : qInt (m0 + 1) * (qInt (m0 + 1))⁻¹ = 1 := qInt_mul_inv m0
  have h2 : qInt (n0 + 1) * (qInt (n0 + 1))⁻¹ = 1 := qInt_mul_inv n0
  have h3 : qInt (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1 + (n0 + 1)))⁻¹ = 1 := by
    have heq : m0 + 1 + (n0 + 1) = (m0 + n0 + 1) + 1 := by omega
    rw [heq]; exact qInt_mul_inv (m0 + n0 + 1)
  have hq := congrArg (fun x : PowerSeries ℚ ↦
    PowerSeries.X ^ (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1))⁻¹ * (qInt (n0 + 1))⁻¹ *
      (qInt (m0 + 1 + (n0 + 1)))⁻¹ * x) (qInt_sum_identity (m0 + 1) (n0 + 1))
  calc
    (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) *
        (PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹)
      = (PowerSeries.X ^ (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1))⁻¹ * (qInt (n0 + 1))⁻¹ *
          (qInt (m0 + 1 + (n0 + 1)))⁻¹ * qInt (m0 + 1 + (n0 + 1))) := by
          rw [pow_add (PowerSeries.X) (m0 + 1) (n0 + 1)]
          calc
            PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹ *
                (PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹)
              = PowerSeries.X ^ (m0 + 1) * PowerSeries.X ^ (n0 + 1) * (qInt (m0 + 1))⁻¹ *
                  (qInt (n0 + 1))⁻¹ *
                  (qInt (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1 + (n0 + 1)))⁻¹) := by
                  rw [h3]; ring
            _ = _ := by ring
    _ = PowerSeries.X ^ (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1))⁻¹ * (qInt (n0 + 1))⁻¹ *
          (qInt (m0 + 1 + (n0 + 1)))⁻¹ *
          (PowerSeries.X ^ (n0 + 1) * qInt (m0 + 1) + PowerSeries.X ^ (m0 + 1) * qInt (n0 + 1) +
            (1 - PowerSeries.X) * qInt (m0 + 1) * qInt (n0 + 1)) := hq.symm
    _ = (PowerSeries.X ^ (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1 + (n0 + 1)))⁻¹) *
          ((PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹) * (qInt (m0 + 1) * (qInt (m0 + 1))⁻¹) +
            (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) * (qInt (n0 + 1) * (qInt (n0 + 1))⁻¹) +
            (1 - PowerSeries.X) * (qInt (m0 + 1) * (qInt (m0 + 1))⁻¹) *
              (qInt (n0 + 1) * (qInt (n0 + 1))⁻¹)) := by ring
    _ = (PowerSeries.X ^ (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1 + (n0 + 1)))⁻¹) *
          ((PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹) +
            (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) + (1 - PowerSeries.X)) := by
          rw [h1, h2]; ring

private theorem qActionA_mul_qActionA {f g : PowerSeries (PowerSeries ℚ)}
    (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
    qActionA f * qActionA g =
      qActionA (f * qActionA g) + qActionA (qActionA f * g) +
        ((LaurentPolynomial.T (R := ℚ) 1) • qActionA (f * g)) := by
  refine PowerSeries.ext fun N ↦ ?_
  cases N with
  | zero =>
    simp only [map_add, PowerSeries.coeff_smul, qActionA_coeff_zero, add_zero, smul_zero]
    simp [PowerSeries.coeff_mul]
  | succ n =>
    simp only [map_add, PowerSeries.coeff_smul, qActionA_coeff_succ, PowerSeries.coeff_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rcases p with ⟨i, j⟩
    cases i with
    | zero =>
      simp [hf]
    | succ m0 =>
      cases j with
      | zero =>
        simp [hg]
      | succ n0 =>
        have hmn : n + 1 = m0 + 1 + (n0 + 1) := hp'.symm
        simp only [qActionA_coeff_succ]
        change (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹ * PowerSeries.coeff (m0 + 1) f) *
            (PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹ * PowerSeries.coeff (n0 + 1) g) =
          PowerSeries.X ^ (n + 1) * (qInt (n + 1))⁻¹ *
              (PowerSeries.coeff (m0 + 1) f *
                (PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹ * PowerSeries.coeff (n0 + 1) g)) +
            PowerSeries.X ^ (n + 1) * (qInt (n + 1))⁻¹ *
              (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹ * PowerSeries.coeff (m0 + 1) f *
                PowerSeries.coeff (n0 + 1) g) +
            algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) (LaurentPolynomial.T 1) *
              (PowerSeries.X ^ (n + 1) * (qInt (n + 1))⁻¹ *
                (PowerSeries.coeff (m0 + 1) f * PowerSeries.coeff (n0 + 1) g))
        rw [algebraMap_laurent_T_one, hmn]
        calc
          (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹ * PowerSeries.coeff (m0 + 1) f) *
              (PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹ * PowerSeries.coeff (n0 + 1) g)
            = ((PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) *
                (PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹)) *
                (PowerSeries.coeff (m0 + 1) f * PowerSeries.coeff (n0 + 1) g) := by ring
          _ = (PowerSeries.X ^ (m0 + 1 + (n0 + 1)) * (qInt (m0 + 1 + (n0 + 1)))⁻¹) *
                ((PowerSeries.X ^ (n0 + 1) * (qInt (n0 + 1))⁻¹) +
                  (PowerSeries.X ^ (m0 + 1) * (qInt (m0 + 1))⁻¹) + (1 - PowerSeries.X)) *
                (PowerSeries.coeff (m0 + 1) f * PowerSeries.coeff (n0 + 1) g) := by
                rw [qActionAFactor_mul_identity m0 n0]
          _ = _ := by ring

private lemma qAction_letterSingle_a (h : PowerSeries (PowerSeries ℚ)) :
    qAction (letterSingle .a) h = qActionA h := by
  rw [letterSingle_def, ← qGenA_def]; exact qAction_qGenA h

private lemma qAction_letterSingle_b (h : PowerSeries (PowerSeries ℚ)) :
    qAction (letterSingle .b) h = qActionB h := by
  rw [letterSingle_def, ← qGenB_def]; exact qAction_qGenB h

private lemma qAction_mul_of_letter_aux {f g : PowerSeries (PowerSeries ℚ)}
    (α β : QLetter)
    (hα : α = .a → PowerSeries.coeff 0 f = 0)
    (hβ : β = .a → PowerSeries.coeff 0 g = 0) :
    qAction (letterSingle α) f * qAction (letterSingle β) g =
      qAction (letterSingle α) (f * qAction (letterSingle β) g) +
        qAction (letterSingle β) (qAction (letterSingle α) f * g) +
        qAction (diaSingle qShuffleDia α β) (f * g) := by
  have hab : qAction (diaSingle qShuffleDia .a .b) (f * g) = -qActionA (qActionB (f * g)) := by
    have hw : diaSingle qShuffleDia .a .b = -(letterSingle .a * letterSingle .b) := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hw, map_neg, LinearMap.neg_apply, qAction_mul, qAction_letterSingle_a,
      qAction_letterSingle_b]
  have hba : qAction (diaSingle qShuffleDia .b .a) (f * g) = -qActionA (qActionB (f * g)) := by
    have hw : diaSingle qShuffleDia .b .a = -(letterSingle .a * letterSingle .b) := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hw, map_neg, LinearMap.neg_apply, qAction_mul, qAction_letterSingle_a,
      qAction_letterSingle_b]
  have hbb : qAction (diaSingle qShuffleDia .b .b) (f * g) = -qActionB (qActionB (f * g)) := by
    have hw : diaSingle qShuffleDia .b .b = -(letterSingle .b * letterSingle .b) := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hw, map_neg, LinearMap.neg_apply, qAction_mul, qAction_letterSingle_b,
      qAction_letterSingle_b]
  cases α <;> cases β
  · simp only [qAction_letterSingle_a, diaSingle_qShuffleDia_a_a, map_smul, LinearMap.smul_apply]
    exact qActionA_mul_qActionA (hα rfl) (hβ rfl)
  · simp only [qAction_letterSingle_a, qAction_letterSingle_b, hab, qActionB_def]
    have h1 : f * (qPosGeomZ * g) = qPosGeomZ * (f * g) := by ring
    have h2 : qPosGeomZ * (qActionA f * g) = qActionA f * (qPosGeomZ * g) := by ring
    rw [h1, h2]; abel
  · simp only [qAction_letterSingle_a, qAction_letterSingle_b, hba, qActionB_def]
    have h1 : qPosGeomZ * f * g = qPosGeomZ * (f * g) := by ring
    have h2 : qPosGeomZ * (f * qActionA g) = qPosGeomZ * f * qActionA g := by ring
    rw [h1, h2]; abel
  · simp only [qAction_letterSingle_b, hbb, qActionB_def]
    ring

/-- Leibniz-type product rule for the $\widehat{\mathfrak{H}}$-action on $z\mathbb{Q}[[q, z]]$:
for all $f, g \in z\mathbb{Q}[[q, z]]$ and $\alpha, \beta \in \{a, b\}$,
$(\alpha f)(\beta g) = \alpha (f (\beta g)) + \beta ((\alpha f) g) +
(\alpha \diamond_q \beta)(fg)$. -/
theorem qAction_mul_of_letter {f g : PowerSeries (PowerSeries ℚ)}
    (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) (α β : QLetter) :
    qAction (letterSingle α) f * qAction (letterSingle β) g =
      qAction (letterSingle α) (f * qAction (letterSingle β) g) +
        qAction (letterSingle β) (qAction (letterSingle α) f * g) +
        qAction (diaSingle qShuffleDia α β) (f * g) :=
  qAction_mul_of_letter_aux α β (fun _ ↦ hf) (fun _ ↦ hg)

private lemma qAction_wordSingle_coeff_zero_of_ne_one {w : QWord} (hw : IsQOneWord w)
    (hne : w ≠ 1) : PowerSeries.coeff 0 (qAction (wordSingle w) 1) = 0 := by
  have hpre : ∀ (u : QWord) (h : PowerSeries (PowerSeries ℚ)),
      PowerSeries.coeff 0 h = 0 → PowerSeries.coeff 0 (qAction (wordSingle u) h) = 0 := by
    intro u
    cases hu : u.toList with
    | nil =>
      have hu1 : u = 1 := by ext; simp [hu]
      subst hu1; intro h hh
      change PowerSeries.coeff 0 (qAction 1 h) = 0
      simpa using hh
    | cons c cs =>
      induction cs generalizing c with
      | nil =>
        have huc : u = FreeMonoid.of c := by ext; simp [hu]
        subst huc; intro h _
        cases c <;> simp [qAction_letterSingle_a, qAction_letterSingle_b]
      | cons d ds ih =>
        have huc : u = FreeMonoid.of c * FreeMonoid.ofList (d :: ds) := by ext; simp [hu]
        subst huc; intro h hh
        have hsplit : wordSingle (R := LaurentPolynomial ℚ)
              (FreeMonoid.of c * FreeMonoid.ofList (d :: ds)) =
            letterSingle c * wordSingle (FreeMonoid.ofList (d :: ds)) := by
          simp [MonoidAlgebra.single_mul_single]
        rw [hsplit, qAction_mul]
        cases c <;> simp [qAction_letterSingle_a, qAction_letterSingle_b]
  have hlast : w.toList.getLast? = some .b := hw.resolve_left hne
  cases hwl : w.toList using List.reverseRecOn with
  | nil => simp [hwl] at hlast
  | append_singleton xs c =>
    have hc : c = .b := by
      rw [hwl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c []),
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast
    subst hc
    have hweq : w = FreeMonoid.ofList xs * FreeMonoid.of .b := by ext; simp [hwl]
    have hsplit : wordSingle (R := LaurentPolynomial ℚ) w =
        wordSingle (FreeMonoid.ofList xs) * letterSingle .b := by
      rw [hweq]; simp [MonoidAlgebra.single_mul_single]
    rw [hsplit, qAction_mul, qAction_letterSingle_b]
    exact hpre _ _ (qActionB_coeff_zero 1)

private theorem qAction_genQuasiShuffleWord_one :
    ∀ (n : ℕ) (w u : QWord),
      w.toList.length + u.toList.length ≤ n →
      IsQOneWord w → IsQOneWord u →
      qAction (genQuasiShuffleWord qShuffleDia w u) 1 =
        qAction (wordSingle w) 1 * qAction (wordSingle u) 1
  | 0, w, u, hn, _, _ => by
    have hw : w = 1 := by ext; cases h : w.toList <;> simp_all
    have hu : u = 1 := by ext; cases h : u.toList <;> simp_all
    subst hw; subst hu
    simp [← MonoidAlgebra.one_def]
  | n + 1, w, u, hn, hw1, hu1 => by
    cases hw : w.toList with
    | nil =>
      have hw_eq : w = 1 := by ext; simp [hw]
      subst hw_eq
      simp [← MonoidAlgebra.one_def]
    | cons α xs =>
      cases hu : u.toList with
      | nil =>
        have hu_eq : u = 1 := by ext; simp [hu]
        subst hu_eq
        simp [← MonoidAlgebra.one_def]
      | cons β ys =>
        let w' := FreeMonoid.ofList xs
        let u' := FreeMonoid.ofList ys
        have hw_eq : w = FreeMonoid.of α * w' := by ext; simp [hw, w']
        have hu_eq : u = FreeMonoid.of β * u' := by ext; simp [hu, u']
        have hw'1 : IsQOneWord w' := isQOneWord_tail (hw_eq ▸ hw1)
        have hu'1 : IsQOneWord u' := isQOneWord_tail (hu_eq ▸ hu1)
        have hws : wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.of α * w') =
            letterSingle α * wordSingle w' := by
          simp [MonoidAlgebra.single_mul_single]
        have hus : wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.of β * u') =
            letterSingle β * wordSingle u' := by
          simp [MonoidAlgebra.single_mul_single]
        have hα_zero : α = .a → PowerSeries.coeff 0 (qAction (wordSingle w') 1) = 0 := by
          intro hα
          subst hα
          refine qAction_wordSingle_coeff_zero_of_ne_one hw'1 fun hw'1_eq ↦ ?_
          have h1 : IsQOneWord (FreeMonoid.of QLetter.a) := by
            rw [hw_eq, hw'1_eq, mul_one] at hw1
            exact hw1
          exact absurd (eq_b_of_isQOneWord_of h1) (by decide)
        have hβ_zero : β = .a → PowerSeries.coeff 0 (qAction (wordSingle u') 1) = 0 := by
          intro hβ
          subst hβ
          refine qAction_wordSingle_coeff_zero_of_ne_one hu'1 fun hu'1_eq ↦ ?_
          have h1 : IsQOneWord (FreeMonoid.of QLetter.a) := by
            rw [hu_eq, hu'1_eq, mul_one] at hu1
            exact hu1
          exact absurd (eq_b_of_isQOneWord_of h1) (by decide)
        rw [hw_eq, hu_eq, genQuasiShuffleWord_of_mul, map_add, map_add,
          LinearMap.add_apply, LinearMap.add_apply,
          qAction_mul, qAction_mul, qAction_mul,
          qAction_genQuasiShuffleWord_one n w' (FreeMonoid.of β * u')
            (by simp [hw, hu, w', u'] at hn ⊢; omega) hw'1 (hu_eq ▸ hu1),
          qAction_genQuasiShuffleWord_one n (FreeMonoid.of α * w') u'
            (by simp [hw, hu, w', u'] at hn ⊢; omega) (hw_eq ▸ hw1) hu'1,
          qAction_genQuasiShuffleWord_one n w' u'
            (by simp [hw, hu, w', u'] at hn ⊢; omega) hw'1 hu'1,
          hws, hus, qAction_mul, qAction_mul]
        exact (qAction_mul_of_letter_aux α β hα_zero hβ_zero).symm

/-- Multiplicativity of $\mathrm{Li}^q : \widehat{\mathfrak{H}}^1 \to \mathbb{Q}[[q, z]]$ with
respect to $\shuffle_q$: $\mathrm{Li}^q(w \shuffle_q u) = \mathrm{Li}^q(w)\mathrm{Li}^q(u)$ for
all $w, u \in \widehat{\mathfrak{H}}^1$. -/
theorem qLi_qShuffle {w u : QAlgebra} (hw : w ∈ QHatOne) (hu : u ∈ QHatOne) :
    qLi (qShuffle w u) = qLi w * qLi u := by
  have hsingle (x y : QWord) (hx : IsQOneWord x) (hy : IsQOneWord y)
      (c d : LaurentPolynomial ℚ) :
      qLi (qShuffle (MonoidAlgebra.single x c) (MonoidAlgebra.single y d)) =
        qLi (MonoidAlgebra.single x c) * qLi (MonoidAlgebra.single y d) := by
    have hmem : genQuasiShuffleWord qShuffleDia x y ∈ QHatOne := by
      have h := qShuffle_mem_qHatOne (single_mem_qHatOne hx 1) (single_mem_qHatOne hy 1)
      simpa [qShuffle_single_single] using h
    have hc : MonoidAlgebra.single x c = c • wordSingle x := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hd : MonoidAlgebra.single y d = d • wordSingle y := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [qShuffle_single_single, map_smul,
      qLi_eq_qAction_one hmem,
      qLi_eq_qAction_one (single_mem_qHatOne hx c),
      qLi_eq_qAction_one (single_mem_qHatOne hy d),
      hc, hd,
      map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      qAction_genQuasiShuffleWord_one _ x y le_rfl hx hy]
  have hleft (x : QWord) (hx : IsQOneWord x) (c : LaurentPolynomial ℚ) :
      qLi (qShuffle (MonoidAlgebra.single x c) u) =
        qLi (MonoidAlgebra.single x c) * qLi u := by
    rw [← MonoidAlgebra.sum_coeff_single u]
    simp only [Finsupp.sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy ↦
      hsingle x y hx (mem_qHatOne_iff.mp hu y (Finsupp.mem_support_iff.mp hy)) c (u.coeff y)
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx ↦
    hleft x (mem_qHatOne_iff.mp hw x (Finsupp.mem_support_iff.mp hx)) (w.coeff x)

end LiQHomomorphism

/-! ### Section 4: Specialization $z \to 1$ and Multiplicativity of $\zeta_q$ under $\shuffle_q$ -/

section ZetaQShuffle

/-- Specialization $z \mapsto 1$ on series in $\mathbb{Q}[[q, z]]$:
$[q^n] f(q, 1) = \sum_{m=0}^n [q^n][z^m] f(q, z)$. -/
noncomputable def evalZOne (f : PowerSeries (PowerSeries ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff m f)

/-- Vanishing below the diagonal $[q^n][z^m] f = 0$ for $n < m$ ($f \in \mathbb{Q}[[q]][[qz]]$).
-/
@[expose] def IsZVanishBelowDiag (f : PowerSeries (PowerSeries ℚ)) : Prop :=
  ∀ m n : ℕ, n < m → PowerSeries.coeff n (PowerSeries.coeff m f) = 0

@[simp] lemma evalZOne_zero : evalZOne 0 = 0 := by
  ext n; simp [evalZOne]

@[simp] lemma evalZOne_one : evalZOne 1 = 1 := by
  ext n
  simp only [evalZOne, PowerSeries.coeff_mk, Finset.sum_range_succ']
  have hzero : ∀ m ∈ Finset.range n,
      PowerSeries.coeff n (PowerSeries.coeff (m + 1) (1 : PowerSeries (PowerSeries ℚ))) = 0 :=
    fun m _ ↦ by simp
  rw [Finset.sum_eq_zero hzero, zero_add]; simp

lemma evalZOne_add (f g : PowerSeries (PowerSeries ℚ)) :
    evalZOne (f + g) = evalZOne f + evalZOne g := by
  ext n; simp [evalZOne, Finset.sum_add_distrib]

lemma evalZOne_smul (c : LaurentPolynomial ℚ) {f : PowerSeries (PowerSeries ℚ)}
    (hf : IsZVanishBelowDiag f) :
    evalZOne (c • f) = c • evalZOne f := by
  ext n
  simp only [evalZOne, PowerSeries.coeff_mk, PowerSeries.coeff_smul]
  change ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff n (algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) c *
        PowerSeries.coeff m f) =
    PowerSeries.coeff n (algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) c *
      PowerSeries.mk fun k ↦
        ∑ m ∈ Finset.range (k + 1), PowerSeries.coeff k (PowerSeries.coeff m f))
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hm hnot
  rw [hf m p.2 (by omega), mul_zero]

private lemma isZVanishBelowDiag_zero : IsZVanishBelowDiag 0 := by
  intro m n _; simp

private lemma isZVanishBelowDiag_one : IsZVanishBelowDiag 1 := by
  intro m n hnm
  have hm0 : m ≠ 0 := by omega
  simp [hm0]

private lemma isZVanishBelowDiag_add {f g : PowerSeries (PowerSeries ℚ)}
    (hf : IsZVanishBelowDiag f) (hg : IsZVanishBelowDiag g) :
    IsZVanishBelowDiag (f + g) := by
  intro m n hnm
  simp [hf m n hnm, hg m n hnm]

private lemma isZVanishBelowDiag_smul (c : LaurentPolynomial ℚ)
    {f : PowerSeries (PowerSeries ℚ)} (hf : IsZVanishBelowDiag f) :
    IsZVanishBelowDiag (c • f) := by
  intro m n hnm
  simp only [PowerSeries.coeff_smul]
  change PowerSeries.coeff n (algebraMap (LaurentPolynomial ℚ) (PowerSeries ℚ) c *
    PowerSeries.coeff m f) = 0
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [hf m p.2 (by omega), mul_zero]

private lemma evalZOne_mul {f g : PowerSeries (PowerSeries ℚ)}
    (hf : IsZVanishBelowDiag f) (hg : IsZVanishBelowDiag g) :
    evalZOne (f * g) = evalZOne f * evalZOne g := by
  ext n
  simp only [evalZOne, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp_rw [map_sum, PowerSeries.coeff_mul, Finset.sum_mul, Finset.mul_sum]
  have hL :
      ∑ m ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.antidiagonal m,
          ∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff p.1 (PowerSeries.coeff r.1 f) *
              PowerSeries.coeff p.2 (PowerSeries.coeff r.2 g) =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ r ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          if r.1 + r.2 ≤ n then
            PowerSeries.coeff p.1 (PowerSeries.coeff r.1 f) *
              PowerSeries.coeff p.2 (PowerSeries.coeff r.2 g)
          else 0 := by
    trans ∑ m ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.antidiagonal n,
          ∑ r ∈ Finset.antidiagonal m,
            PowerSeries.coeff p.1 (PowerSeries.coeff r.1 f) *
              PowerSeries.coeff p.2 (PowerSeries.coeff r.2 g)
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sigma (Finset.range (n + 1)) Finset.antidiagonal
      (fun a ↦ PowerSeries.coeff p.1 (PowerSeries.coeff a.2.1 f) *
        PowerSeries.coeff p.2 (PowerSeries.coeff a.2.2 g))]
    refine Finset.sum_bij_ne_zero (fun a _ _ ↦ a.2) ?_ ?_ ?_ ?_
    · intro a ha _
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at ha
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro a₁ ha₁ _ a₂ ha₂ _ hreq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ha₁ ha₂
      have hm : a₁.1 = a₂.1 := by
        have := congrArg (fun q : ℕ × ℕ ↦ q.1 + q.2) hreq
        omega
      cases a₁; cases a₂; simp only at hm hreq; subst hm; subst hreq; rfl
    · intro r hr hrne
      simp only [Finset.mem_product, Finset.mem_range] at hr
      split_ifs at hrne with hle
      · refine ⟨⟨r.1 + r.2, r⟩, ?_, hrne, rfl⟩
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_antidiagonal.mpr rfl⟩
      · exact absurd rfl hrne
    · intro a ha _
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at ha
      have hle : a.2.1 + a.2.2 ≤ n := by omega
      simp [hle]
  have hR :
      ∑ p ∈ Finset.antidiagonal n,
        ∑ m₁ ∈ Finset.range (p.1 + 1),
          ∑ m₂ ∈ Finset.range (p.2 + 1),
            PowerSeries.coeff p.1 (PowerSeries.coeff m₁ f) *
              PowerSeries.coeff p.2 (PowerSeries.coeff m₂ g) =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ r ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          if r.1 + r.2 ≤ n then
            PowerSeries.coeff p.1 (PowerSeries.coeff r.1 f) *
              PowerSeries.coeff p.2 (PowerSeries.coeff r.2 g)
          else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [← Finset.sum_product']
    trans ∑ r ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
        if r.1 + r.2 ≤ n then
          PowerSeries.coeff p.1 (PowerSeries.coeff r.1 f) *
            PowerSeries.coeff p.2 (PowerSeries.coeff r.2 g)
        else 0
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_product, Finset.mem_range] at hr
      have hle : r.1 + r.2 ≤ n := by omega
      simp [hle]
    · refine Finset.sum_subset (fun r hr ↦ ?_) (fun r _ hrnot ↦ ?_)
      · simp only [Finset.mem_product, Finset.mem_range] at hr ⊢
        exact ⟨by omega, by omega⟩
      · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hrnot
        split_ifs with hle
        · rcases hrnot with h1 | h2
          · rw [hf r.1 p.1 (by omega), zero_mul]
          · rw [hg r.2 p.2 (by omega), mul_zero]
        · rfl
  rw [hL, hR]

private lemma isZVanishBelowDiag_qPolylog {ks : List ℕ} (hks : IsAdmissibleQIndex ks) :
    IsZVanishBelowDiag (qPolylog ks) := by
  cases ks with
  | nil => rw [qPolylog_nil]; exact isZVanishBelowDiag_one
  | cons k rest =>
    rw [isAdmissibleQIndex_cons] at hks
    intro m n hnm
    cases m with
    | zero => omega
    | succ m0 =>
      rw [qPolylog_cons_coeff_succ, qSingleTerm_def, mul_assoc, PowerSeries.coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by nlinarith)

private lemma evalZOne_qPolylog {ks : List ℕ} (hks : IsAdmissibleQIndex ks) :
    evalZOne (qPolylog ks) = qMzv ks := by
  cases ks with
  | nil => rw [qPolylog_nil, evalZOne_one, qMzv_nil]
  | cons k rest =>
    rw [isAdmissibleQIndex_cons] at hks
    ext n
    rw [evalZOne, PowerSeries.coeff_mk, coeff_qMzv, qMzvBound_cons,
      Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    simp only [qPolylog_cons_coeff_zero, map_zero, add_zero, qPolylog_cons_coeff_succ,
      map_add, map_sum]
    have hlast : PowerSeries.coeff n (qSingleTerm k n * qMzvBound n rest) = 0 := by
      rw [qSingleTerm_def, mul_assoc, PowerSeries.coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by nlinarith)
    rw [hlast, add_zero]

private lemma isZVanishBelowDiag_qLi {w : QAlgebra} (hw : w ∈ QHatZero) :
    IsZVanishBelowDiag (qLi w) := by
  rw [← MonoidAlgebra.sum_coeff_single w, Finsupp.sum, map_sum]
  refine Finset.sum_induction _ IsZVanishBelowDiag (fun _ _ ha hb ↦ isZVanishBelowDiag_add ha hb)
    isZVanishBelowDiag_zero fun u hu ↦ ?_
  have hu0 : IsQZeroWord u := mem_qHatZero_iff.mp hw u (Finsupp.mem_support_iff.mp hu)
  rw [qLi_single_oneWord (isQZeroWord_imp_one hu0)]
  exact isZVanishBelowDiag_smul _ (isZVanishBelowDiag_qPolylog
    ((isQZeroWord_qOneIndexEquiv_iff _).mp (by simpa using hu0)))

private lemma evalZOne_qLi {w : QAlgebra} (hw : w ∈ QHatZero) :
    evalZOne (qLi w) = qZeta w := by
  rw [← MonoidAlgebra.sum_coeff_single w, Finsupp.sum, map_sum, map_sum]
  have hsum : ∀ (s : Finset QWord) (f : QWord → PowerSeries (PowerSeries ℚ)),
      evalZOne (∑ x ∈ s, f x) = ∑ x ∈ s, evalZOne (f x) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalZOne_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu0 : IsQZeroWord u := mem_qHatZero_iff.mp hw u (Finsupp.mem_support_iff.mp hu)
  have hadm : IsAdmissibleQIndex (qOneIndexEquiv.symm ⟨u, isQZeroWord_imp_one hu0⟩) :=
    (isQZeroWord_qOneIndexEquiv_iff _).mp (by simpa using hu0)
  rw [qLi_single_oneWord (isQZeroWord_imp_one hu0),
    qZeta_single_of_isQZeroWord hu0,
    evalZOne_smul _ (isZVanishBelowDiag_qPolylog hadm),
    evalZOne_qPolylog hadm]

/-- Multiplicativity of $\zeta_q$ with respect to $\shuffle_q$: for all
$w, u \in \widehat{\mathfrak{H}}^0$, $\zeta_q(w)\zeta_q(u) = \zeta_q(w \shuffle_q u)$. -/
theorem qZeta_qShuffle {w u : QAlgebra} (hw : w ∈ QHatZero) (hu : u ∈ QHatZero) :
    qZeta w * qZeta u = qZeta (qShuffle w u) := by
  rw [← evalZOne_qLi hw, ← evalZOne_qLi hu,
    ← evalZOne_mul (isZVanishBelowDiag_qLi hw) (isZVanishBelowDiag_qLi hu),
    ← qLi_qShuffle (qHatZero_le_qHatOne hw) (qHatZero_le_qHatOne hu),
    evalZOne_qLi (qShuffle_mem_qHatZero hw hu)]

end ZetaQShuffle

/-! ### Section 5: Explicit Weight-$5$ $q$-Shuffle Expansion of $\zeta_q(2)\zeta_q(3)$ -/

section IntroExample

private lemma letterSingle_mul_ofList (c : QLetter) (l : List QLetter) (r : LaurentPolynomial ℚ) :
    letterSingle c * MonoidAlgebra.single (FreeMonoid.ofList l) r =
      MonoidAlgebra.single (FreeMonoid.ofList (c :: l)) r := by
  simp [MonoidAlgebra.single_mul_single, ← FreeMonoid.ofList_cons]

private lemma diaSingle_qShuffleDia_a_a_mul_ofList (l : List QLetter) (r : LaurentPolynomial ℚ) :
    diaSingle qShuffleDia .a .a * MonoidAlgebra.single (FreeMonoid.ofList l) r =
      (LaurentPolynomial.T (R := ℚ) 1) • MonoidAlgebra.single (FreeMonoid.ofList (.a :: l)) r := by
  rw [diaSingle_qShuffleDia_a_a, smul_mul_assoc, letterSingle_mul_ofList]

private lemma diaSingle_qShuffleDia_a_b_mul_ofList (l : List QLetter) (r : LaurentPolynomial ℚ) :
    diaSingle qShuffleDia .a .b * MonoidAlgebra.single (FreeMonoid.ofList l) r =
      -MonoidAlgebra.single (FreeMonoid.ofList (.a :: .b :: l)) r := by
  simp [MonoidAlgebra.single_mul_single, ← FreeMonoid.ofList_cons, mul_assoc]

private lemma diaSingle_qShuffleDia_b_a_mul_ofList (l : List QLetter) (r : LaurentPolynomial ℚ) :
    diaSingle qShuffleDia .b .a * MonoidAlgebra.single (FreeMonoid.ofList l) r =
      -MonoidAlgebra.single (FreeMonoid.ofList (.a :: .b :: l)) r := by
  simp [MonoidAlgebra.single_mul_single, ← FreeMonoid.ofList_cons, mul_assoc]

private lemma diaSingle_qShuffleDia_b_b_mul_ofList (l : List QLetter) (r : LaurentPolynomial ℚ) :
    diaSingle qShuffleDia .b .b * MonoidAlgebra.single (FreeMonoid.ofList l) r =
      -MonoidAlgebra.single (FreeMonoid.ofList (.b :: .b :: l)) r := by
  simp [MonoidAlgebra.single_mul_single, ← FreeMonoid.ofList_cons, mul_assoc]

private lemma qGenE_single_ofList (k : ℕ) :
    qGenE k = MonoidAlgebra.single (FreeMonoid.of .a ^ k * FreeMonoid.of .b) 1 := by
  rw [qGenE_def, qGenA_def, qGenB_def, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, one_mul]

private lemma qGenE_mul_qGenE_single (k l : ℕ) :
    qGenE k * qGenE l = MonoidAlgebra.single (qOneIndexEquiv [k, l]).1 1 := by
  rw [qGenE_single_ofList k, qGenE_single_ofList l, MonoidAlgebra.single_mul_single, one_mul]
  simp [qOneIndexEquiv_apply, qWordOfIndex_cons, qWordOfIndex_nil]

private lemma qGenE_two_mem_qHatZero : qGenE 2 ∈ QHatZero := by
  rw [qGenE_single_ofList 2]
  exact single_mem_qHatZero
    (Or.inr ⟨by simp [pow_succ', FreeMonoid.toList_mul],
      by simp [pow_succ', FreeMonoid.toList_mul]⟩) 1

private lemma qGenE_three_mem_qHatZero : qGenE 3 ∈ QHatZero := by
  rw [qGenE_single_ofList 3]
  exact single_mem_qHatZero
    (Or.inr ⟨by simp [pow_succ', FreeMonoid.toList_mul],
      by simp [pow_succ', FreeMonoid.toList_mul]⟩) 1

/-- Explicit $q$-shuffle expansion of $e_2 \shuffle_q e_3$. -/
theorem qShuffle_qGenE_two_three :
    qShuffle (qGenE 2) (qGenE 3) =
      (3 : LaurentPolynomial ℚ) • (qGenE 3 * qGenE 2) +
        (6 : LaurentPolynomial ℚ) • (qGenE 4 * qGenE 1) +
        qGenE 2 * qGenE 3 +
        (LaurentPolynomial.T (R := ℚ) 1) •
          ((2 : LaurentPolynomial ℚ) • (qGenE 2 * qGenE 2) +
            (7 : LaurentPolynomial ℚ) • (qGenE 3 * qGenE 1) +
            (3 : LaurentPolynomial ℚ) • (qGenE 4 * qGenE 0)) +
        ((LaurentPolynomial.T (R := ℚ) 1) ^ 2) •
          ((2 : LaurentPolynomial ℚ) • (qGenE 3 * qGenE 0) + qGenE 2 * qGenE 1) := by
  have hL : qShuffle (qGenE 2) (qGenE 3) =
      genQuasiShuffleList qShuffleDia [.a, .a, .b] [.a, .a, .a, .b] := by
    rw [qGenE_single_ofList 2, qGenE_single_ofList 3, qShuffle_single_single, one_mul, one_smul,
      genQuasiShuffleWord_def]
    have h2 : (FreeMonoid.of QLetter.a ^ 2 * FreeMonoid.of QLetter.b).toList = [.a, .a, .b] := by
      simp [pow_succ', FreeMonoid.toList_mul]
    have h3 : (FreeMonoid.of QLetter.a ^ 3 * FreeMonoid.of QLetter.b).toList =
        [.a, .a, .a, .b] := by
      simp [pow_succ', FreeMonoid.toList_mul]
    rw [h2, h3]
  have hE (k l : ℕ) : qGenE k * qGenE l =
      MonoidAlgebra.single (FreeMonoid.ofList (List.replicate k .a ++ [.b] ++
        List.replicate l .a ++ [.b])) 1 := by
    rw [qGenE_mul_qGenE_single]
    congr 1
    have hapow (m : ℕ) : (FreeMonoid.of QLetter.a ^ m).toList = List.replicate m .a := by
      induction m with
      | zero => rfl
      | succ n ih => simp [pow_succ', FreeMonoid.toList_mul, ih, List.replicate_succ]
    ext
    simp [qOneIndexEquiv_apply, qWordOfIndex_cons, qWordOfIndex_nil, FreeMonoid.toList_mul,
      hapow, List.append_assoc]
  rw [hL, hE 3 2, hE 4 1, hE 2 3, hE 2 2, hE 3 1, hE 4 0, hE 3 0, hE 2 1]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
    genQuasiShuffleList_nil_left, genQuasiShuffleList_cons_nil, genQuasiShuffleList_cons_cons,
    letterSingle_mul_ofList, diaSingle_qShuffleDia_a_a_mul_ofList,
    diaSingle_qShuffleDia_a_b_mul_ofList, diaSingle_qShuffleDia_b_a_mul_ofList,
    diaSingle_qShuffleDia_b_b_mul_ofList, mul_add, mul_neg, mul_smul_comm]
  module

/-- Explicit weight-$5$ $q$-shuffle expansion of $\zeta_q(2)\zeta_q(3)$ in $\mathbb{Q}[[q]]$:
$\zeta_q(2)\zeta_q(3) = 3\zeta_q(3, 2) + 6\zeta_q(4, 1) + \zeta_q(2, 3)
  + (1 - q)(2\zeta_q(2, 2) + 7\zeta_q(3, 1) + 3\zeta_q(4, 0))
  + (1 - q)^2(2\zeta_q(3, 0) + \zeta_q(2, 1))$. -/
theorem qMzv_two_mul_three_qShuffle :
    qMzv [2] * qMzv [3] =
      3 * qMzv [3, 2] + 6 * qMzv [4, 1] + qMzv [2, 3] +
        (1 - PowerSeries.X) * (2 * qMzv [2, 2] + 7 * qMzv [3, 1] + 3 * qMzv [4, 0]) +
        (1 - PowerSeries.X) ^ 2 * (2 * qMzv [3, 0] + qMzv [2, 1]) := by
  have he2 : qGenE 2 = MonoidAlgebra.single (qOneIndexEquiv [2]).1 1 := by
    rw [qGenE_single_ofList 2]
    simp [qOneIndexEquiv_apply, qWordOfIndex_cons, qWordOfIndex_nil]
  have he3 : qGenE 3 = MonoidAlgebra.single (qOneIndexEquiv [3]).1 1 := by
    rw [qGenE_single_ofList 3]
    simp [qOneIndexEquiv_apply, qWordOfIndex_cons, qWordOfIndex_nil]
  have h := qZeta_qShuffle qGenE_two_mem_qHatZero qGenE_three_mem_qHatZero
  rw [qShuffle_qGenE_two_three] at h
  have hL : qZeta (qGenE 2) * qZeta (qGenE 3) = qMzv [2] * qMzv [3] := by
    rw [he2, he3, qZeta_qOneIndex (by simp), qZeta_qOneIndex (by simp)]
  rw [hL] at h
  simp only [map_add, LinearMap.map_smul, qGenE_mul_qGenE_single,
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [3, 2]),
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [4, 1]),
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [2, 3]),
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [2, 2]),
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [3, 1]),
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [4, 0]),
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [3, 0]),
    qZeta_qOneIndex (by simp : IsAdmissibleQIndex [2, 1])] at h
  simp only [Algebra.smul_def, map_pow, map_ofNat, algebraMap_laurent_T_one] at h
  exact h

end IntroExample

end Papers.arxiv_2303_12386
