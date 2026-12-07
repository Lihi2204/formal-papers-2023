module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12386.QShuffle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Duality Between $q$-Shuffle and $q$-Stuffle Products

Formalization of the first part of Section 3.3 (lines 1202–1279) and the
Introduction $q$-stuffle expansion of $\zeta_q(2)\zeta_q(3)$ (line 197) of Masataka Satoh,
*Generalized quasi-shuffle products* (`arXiv:2303.12386v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `qSigma`, `qSigma_qGenA`, `qSigma_qGenB`, `qSigma_one`, `qSigma_mul`, `qSigma_involutive`,
  `qSigma_mem_qHatZero`:
  the $\mathcal{C}$-linear anti-automorphism $\sigma : \widehat{\mathfrak{H}} \to
  \widehat{\mathfrak{H}}$ sending $a \mapsto \hbar b$, $b \mapsto \hbar^{-1} a$, and
  $\mathbf{1} \mapsto \mathbf{1}$ (Definition 3.19).
- `qSigmaClassical`, `qSigmaClassical_qGenA`, `qSigmaClassical_qGenB`, `qSigmaClassical_one`,
  `qSigmaClassical_mul`, `qSigmaClassical_involutive`:
  the $\hbar = 1$ variant ($a \mapsto b$, $b \mapsto a$) from [EMS] noted in Remark 3.21(i).
- `qIndexAlgToQAlgebra`, `qOneToIndexAlg`, `qSigma_genQuasiShuffle_eq`:
  Proposition 3.18, proving $\sigma(\sigma(w)\hat{\shuffle}_E \sigma(v)) =
  w \hat{\shuffle}_L v$ for all $w, v \in \widehat{\mathfrak{H}}^0$.
- `qShuffle_eq_qSigma_qStuffle`:
  Corollary 3.20, proving $w \shuffle_q v = \sigma(\sigma(w) \ast_q \sigma(v))$ for all
  $w, v \in \widehat{\mathfrak{H}}^0$.
- `qStuffle_qGenE_two_three`, `qMzv_two_mul_three_qStuffle`:
  $q$-stuffle expansion $\zeta_q(2)\zeta_q(3) = \zeta_q(2, 3) + \zeta_q(3, 2) + \zeta_q(5)$
  (Introduction, line 197).

## Source correspondence

- Introduction (line 197): `qStuffle_qGenE_two_three`, `qMzv_two_mul_three_qStuffle`.
- Proposition 3.18 (lines 1205–1222): `qSigma_genQuasiShuffle_eq`.
- Definition 3.19 (lines 1244–1254): `qSigma`, `qSigma_qGenA`, `qSigma_qGenB`,
  `qSigma_one`, `qSigma_mul`, `qSigma_involutive`.
- Corollary 3.20 (lines 1256–1261): `qShuffle_eq_qSigma_qStuffle`.
- Remark (i) (lines 1265–1273): `qSigmaClassical`, `qSigmaClassical_qGenA`,
  `qSigmaClassical_qGenB`, `qSigmaClassical_one`, `qSigmaClassical_mul`,
  `qSigmaClassical_involutive`.

## Formalization notes

None in Section 3.3 (lines 1202–1279) or Introduction line 197.
-/

public section

namespace Papers.arxiv_2303_12386

open scoped Papers.arxiv_2303_12386

/-! ### Section 1: Anti-Automorphism $\sigma$ on $\widehat{\mathfrak{H}}$ (Definition 3.19) -/

section QSigmaDefinition

/-- Word-list recursion for $\sigma : \widehat{\mathfrak{H}} \to \widehat{\mathfrak{H}}$
sending $a \mapsto \hbar b$, $b \mapsto \hbar^{-1} a$, and reversing multiplication. -/
noncomputable def qSigmaWordList : List QLetter → QAlgebra
  | [] => 1
  | .a :: xs => qSigmaWordList xs * ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • qGenB)
  | .b :: xs => qSigmaWordList xs * ((LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) • qGenA)

/-- Basis-word evaluation of $\sigma$ on `QWord`. -/
noncomputable def qSigmaWord (w : QWord) : QAlgebra := qSigmaWordList w.toList

/-- The $\mathcal{C}$-linear anti-automorphism $\sigma : \widehat{\mathfrak{H}} \to
\widehat{\mathfrak{H}}$ satisfying $\sigma(a) = \hbar b$, $\sigma(b) = \hbar^{-1} a$, and
$\sigma(\mathbf{1}) = \mathbf{1}$. -/
noncomputable def qSigma : QAlgebra →ₗ[LaurentPolynomial ℚ] QAlgebra :=
  qLinearLift qSigmaWord

lemma qSigma_def : qSigma = qLinearLift qSigmaWord := by rfl

@[simp] theorem qSigma_one : qSigma 1 = 1 := by
  change qSigma (MonoidAlgebra.single 1 1) = 1
  rw [qSigma_def, qLinearLift_single, one_smul, qSigmaWord, FreeMonoid.toList_one, qSigmaWordList]

@[simp] theorem qSigma_qGenA :
    qSigma qGenA = (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) • qGenB := by
  rw [qGenA_def, qSigma_def, qLinearLift_single, one_smul, qSigmaWord, FreeMonoid.toList_of]
  simp [qSigmaWordList]

@[simp] theorem qSigma_qGenB :
    qSigma qGenB = (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) • qGenA := by
  rw [qGenB_def, qSigma_def, qLinearLift_single, one_smul, qSigmaWord, FreeMonoid.toList_of]
  simp [qSigmaWordList]

private lemma qSigmaWordList_append (l₁ l₂ : List QLetter) :
    qSigmaWordList (l₁ ++ l₂) = qSigmaWordList l₂ * qSigmaWordList l₁ := by
  induction l₁ with
  | nil => simp [qSigmaWordList]
  | cons c cs ih =>
    cases c <;> simp [qSigmaWordList, ih, mul_assoc]

private lemma qSigmaWord_mul (u v : QWord) :
    qSigmaWord (u * v) = qSigmaWord v * qSigmaWord u := by
  simp only [qSigmaWord, FreeMonoid.toList_mul, qSigmaWordList_append]

/-- $\sigma$ is a $\mathcal{C}$-linear anti-homomorphism: $\sigma(uv) = \sigma(v)\sigma(u)$. -/
theorem qSigma_mul (u v : QAlgebra) : qSigma (u * v) = qSigma v * qSigma u := by
  have hleft (x : QWord) (c : LaurentPolynomial ℚ) :
      qSigma (MonoidAlgebra.single x c * v) = qSigma v * qSigma (MonoidAlgebra.single x c) := by
    rw [← MonoidAlgebra.sum_coeff_single v]
    simp only [Finsupp.sum, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, qSigma_def, qLinearLift_single, qLinearLift_single,
      qLinearLift_single, qSigmaWord_mul, mul_comm c (v.coeff y), smul_mul_smul_comm]
  rw [← MonoidAlgebra.sum_coeff_single u]
  simp only [Finsupp.sum, Finset.sum_mul, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ hleft x (u.coeff x)

private lemma qSigmaWordList_involutive :
    ∀ l : List QLetter, qSigma (qSigmaWordList l) = MonoidAlgebra.single (FreeMonoid.ofList l) 1
  | [] => by rw [qSigmaWordList, qSigma_one, FreeMonoid.ofList_nil, MonoidAlgebra.one_def]
  | .a :: xs => by
    rw [qSigmaWordList, qSigma_mul, map_smul, qSigma_qGenB, qSigmaWordList_involutive xs,
      smul_smul, ← LaurentPolynomial.T_add]
    have h0 : (1 : ℤ) + (-1) = 0 := by ring
    rw [h0, LaurentPolynomial.T_zero, one_smul, qGenA_def, MonoidAlgebra.single_mul_single,
      one_mul, ← FreeMonoid.ofList_cons]
  | .b :: xs => by
    rw [qSigmaWordList, qSigma_mul, map_smul, qSigma_qGenA, qSigmaWordList_involutive xs,
      smul_smul, ← LaurentPolynomial.T_add]
    have h0 : (-1 : ℤ) + 1 = 0 := by ring
    rw [h0, LaurentPolynomial.T_zero, one_smul, qGenB_def, MonoidAlgebra.single_mul_single,
      one_mul, ← FreeMonoid.ofList_cons]

/-- $\sigma$ is an involution on $\widehat{\mathfrak{H}}$: $\sigma(\sigma(w)) = w$. -/
@[simp, grind =] theorem qSigma_involutive (w : QAlgebra) : qSigma (qSigma w) = w := by
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [qSigma_def, qLinearLift_single, map_smul, ← qSigma_def, qSigmaWord,
    qSigmaWordList_involutive u.toList, FreeMonoid.ofList_toList, MonoidAlgebra.smul_single',
    mul_one]

private lemma qSigma_qGenA_pow (m : ℕ) :
    qSigma (qGenA ^ m) = (LaurentPolynomial.T (m : ℤ) : LaurentPolynomial ℚ) • (qGenB ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', qSigma_mul, qSigma_qGenA, ih, smul_mul_smul_comm, ← pow_succ,
      ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one, add_comm]

private lemma qSigma_qGenB_pow (m : ℕ) :
    qSigma (qGenB ^ m) = (LaurentPolynomial.T (-(m : ℤ)) : LaurentPolynomial ℚ) • (qGenA ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', qSigma_mul, qSigma_qGenB, ih, smul_mul_smul_comm, ← pow_succ,
      ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one]
    have hexp : -(k : ℤ) + -1 = -((k : ℤ) + 1) := by ring
    rw [hexp]

/-- Action of $\sigma$ on $e_m = a^m b$: $\sigma(e_m) = \hbar^{m-1} a b^m$. -/
theorem qSigma_qGenE (m : ℕ) :
    qSigma (qGenE m) =
      (LaurentPolynomial.T ((m : ℤ) - 1) : LaurentPolynomial ℚ) • (qGenA * qGenB ^ m) := by
  rw [qGenE_def, qSigma_mul, qSigma_qGenB, qSigma_qGenA_pow, smul_mul_smul_comm,
    ← LaurentPolynomial.T_add, sub_eq_add_neg, add_comm]

/-- Dual relation $\sigma(\hbar^{1-m} e_m) = a b^m$. -/
theorem qSigma_T_mul_qGenE (m : ℕ) :
    qSigma ((LaurentPolynomial.T (1 - (m : ℤ)) : LaurentPolynomial ℚ) • qGenE m) =
      qGenA * qGenB ^ m := by
  rw [map_smul, qSigma_qGenE, smul_smul, ← LaurentPolynomial.T_add]
  have h0 : 1 - (m : ℤ) + ((m : ℤ) - 1) = 0 := by ring
  rw [h0, LaurentPolynomial.T_zero, one_smul]

private lemma qSigmaWordList_single (l : List QLetter) :
    ∃ (k : ℤ) (w' : QWord),
      qSigmaWordList l = (LaurentPolynomial.T k : LaurentPolynomial ℚ) • MonoidAlgebra.single w' 1 ∧
      w'.toList = (l.map fun c ↦ match c with | .a => QLetter.b | .b => QLetter.a).reverse := by
  induction l with
  | nil => exact ⟨0, 1, by simp [qSigmaWordList, MonoidAlgebra.one_def], rfl⟩
  | cons c cs ih =>
    rcases ih with ⟨k, w', hw', hlist⟩
    cases c
    · refine ⟨k + 1, w' * FreeMonoid.of .b, ?_, ?_⟩
      · simp only [qSigmaWordList, hw', qGenB_def, smul_mul_smul_comm,
          MonoidAlgebra.single_mul_single, mul_one, ← LaurentPolynomial.T_add]
      · simp [FreeMonoid.toList_mul, hlist]
    · refine ⟨k - 1, w' * FreeMonoid.of .a, ?_, ?_⟩
      · simp only [qSigmaWordList, hw', qGenA_def, smul_mul_smul_comm,
          MonoidAlgebra.single_mul_single, mul_one, ← LaurentPolynomial.T_add, sub_eq_add_neg]
      · simp [FreeMonoid.toList_mul, hlist]

/-- $\sigma$ preserves the admissible submodule $\widehat{\mathfrak{H}}^0$. -/
theorem qSigma_mem_qHatZero {w : QAlgebra} (hw : w ∈ QHatZero) : qSigma w ∈ QHatZero := by
  rw [← MonoidAlgebra.sum_coeff_single w, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  have hu0 : IsQZeroWord u := mem_qHatZero_iff.mp hw u (Finsupp.mem_support_iff.mp hu)
  rw [qSigma_def, qLinearLift_single, qSigmaWord]
  rcases qSigmaWordList_single u.toList with ⟨k, w', hw', hlist⟩
  rw [hw', smul_smul]
  refine Submodule.smul_mem _ _ (single_mem_qHatZero ?_ 1)
  rcases hu0 with rfl | ⟨ha, hb⟩
  · left; ext; simp [hlist]
  · right
    refine ⟨?_, ?_⟩
    · simp only [hlist, List.head?_reverse, List.getLast?_map]
      rw [hb]; rfl
    · simp only [hlist, List.getLast?_reverse, List.head?_map]
      rw [ha]; rfl

/-- Word-list map for the $\hbar = 1$ variant $\sigma_{\mathrm{cl}}$ sending $a \mapsto b$ and
$b \mapsto a$. -/
noncomputable def qSigmaClassicalWordList : List QLetter → QWord
  | [] => 1
  | .a :: xs => qSigmaClassicalWordList xs * FreeMonoid.of .b
  | .b :: xs => qSigmaClassicalWordList xs * FreeMonoid.of .a

/-- The $\hbar = 1$ anti-automorphism on $\widehat{\mathfrak{H}}$ sending $a \mapsto b$ and
$b \mapsto a$. -/
noncomputable def qSigmaClassical : QAlgebra →ₗ[LaurentPolynomial ℚ] QAlgebra :=
  qLinearLift fun w ↦ MonoidAlgebra.single (qSigmaClassicalWordList w.toList) 1

private lemma qSigmaClassicalWordList_append (l₁ l₂ : List QLetter) :
    qSigmaClassicalWordList (l₁ ++ l₂) =
      qSigmaClassicalWordList l₂ * qSigmaClassicalWordList l₁ := by
  induction l₁ with
  | nil => simp [qSigmaClassicalWordList]
  | cons c cs ih => cases c <;> simp [qSigmaClassicalWordList, ih, mul_assoc]

theorem qSigmaClassical_mul (u v : QAlgebra) :
    qSigmaClassical (u * v) = qSigmaClassical v * qSigmaClassical u := by
  have hleft (x : QWord) (c : LaurentPolynomial ℚ) :
      qSigmaClassical (MonoidAlgebra.single x c * v) =
        qSigmaClassical v * qSigmaClassical (MonoidAlgebra.single x c) := by
    rw [← MonoidAlgebra.sum_coeff_single v]
    simp only [Finsupp.sum, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, qSigmaClassical, qLinearLift_single, qLinearLift_single,
      qLinearLift_single, FreeMonoid.toList_mul, qSigmaClassicalWordList_append,
      smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one, mul_comm c (v.coeff y)]
  rw [← MonoidAlgebra.sum_coeff_single u]
  simp only [Finsupp.sum, Finset.sum_mul, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ hleft x (u.coeff x)

lemma qSigmaClassical_def :
    qSigmaClassical =
      qLinearLift fun w ↦ MonoidAlgebra.single (qSigmaClassicalWordList w.toList) 1 := by
  rfl

/-- $\sigma_{\mathrm{cl}}(\mathbf{1}) = \mathbf{1}$. -/
@[simp] theorem qSigmaClassical_one : qSigmaClassical 1 = 1 := by
  change qSigmaClassical (MonoidAlgebra.single 1 1) = 1
  rw [qSigmaClassical_def, qLinearLift_single, one_smul, FreeMonoid.toList_one,
    qSigmaClassicalWordList, MonoidAlgebra.one_def]

/-- $\sigma_{\mathrm{cl}}(a) = b$. -/
@[simp] theorem qSigmaClassical_qGenA : qSigmaClassical qGenA = qGenB := by
  rw [qGenA_def, qSigmaClassical_def, qLinearLift_single, one_smul, FreeMonoid.toList_of,
    qSigmaClassicalWordList, qSigmaClassicalWordList, one_mul, qGenB_def]

/-- $\sigma_{\mathrm{cl}}(b) = a$. -/
@[simp] theorem qSigmaClassical_qGenB : qSigmaClassical qGenB = qGenA := by
  rw [qGenB_def, qSigmaClassical_def, qLinearLift_single, one_smul, FreeMonoid.toList_of,
    qSigmaClassicalWordList, qSigmaClassicalWordList, one_mul, qGenA_def]

private lemma qSigmaClassicalWordList_involutive :
    ∀ l : List QLetter,
      qSigmaClassicalWordList (qSigmaClassicalWordList l).toList = FreeMonoid.ofList l
  | [] => by simp [qSigmaClassicalWordList]
  | .a :: xs => by
    rw [qSigmaClassicalWordList, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      qSigmaClassicalWordList_append, qSigmaClassicalWordList_involutive xs,
      qSigmaClassicalWordList, qSigmaClassicalWordList, one_mul, FreeMonoid.ofList_cons]
  | .b :: xs => by
    rw [qSigmaClassicalWordList, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      qSigmaClassicalWordList_append, qSigmaClassicalWordList_involutive xs,
      qSigmaClassicalWordList, qSigmaClassicalWordList, one_mul, FreeMonoid.ofList_cons]

/-- $\sigma_{\mathrm{cl}}$ is an involution on $\widehat{\mathfrak{H}}$:
$\sigma_{\mathrm{cl}}(\sigma_{\mathrm{cl}}(w)) = w$. -/
@[simp, grind =] theorem qSigmaClassical_involutive (w : QAlgebra) :
    qSigmaClassical (qSigmaClassical w) = w := by
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [qSigmaClassical_def, qLinearLift_single, map_smul, qLinearLift_single, one_smul,
    qSigmaClassicalWordList_involutive u.toList, FreeMonoid.ofList_toList,
    MonoidAlgebra.smul_single', mul_one]

end QSigmaDefinition

/-! ### Section 2: General Duality (Proposition 3.18) and $q$-Duality (Corollary 3.20) -/

section GeneralizedDualAndQDual

/-- Canonical $\mathcal{C}$-linear embedding $\mathcal{C}\langle E \rangle \hookrightarrow
\widehat{\mathfrak{H}}$ sending the letter $e_k$ ($k \in \mathbb{N}$) to $a^k b$. -/
noncomputable def qIndexAlgToQAlgebra :
    WordAlgebra (LaurentPolynomial ℚ) ℕ →ₗ[LaurentPolynomial ℚ] QAlgebra :=
  liftWordMap fun ks ↦ MonoidAlgebra.single (qWordOfIndex ks.toList) 1

lemma qIndexAlgToQAlgebra_def :
    qIndexAlgToQAlgebra = liftWordMap fun ks ↦ MonoidAlgebra.single (qWordOfIndex ks.toList) 1 := by
  rfl

@[simp] lemma qIndexAlgToQAlgebra_one : qIndexAlgToQAlgebra 1 = 1 := by
  change qIndexAlgToQAlgebra (MonoidAlgebra.single 1 1) = 1
  rw [qIndexAlgToQAlgebra_def, liftWordMap_single, one_smul, FreeMonoid.toList_one,
    qWordOfIndex_nil]; rfl

lemma qIndexAlgToQAlgebra_letterSingle (k : ℕ) :
    qIndexAlgToQAlgebra (letterSingle k) = qGenE k := by
  rw [qIndexAlgToQAlgebra_def, liftWordMap_single, one_smul, FreeMonoid.toList_of,
    qWordOfIndex_cons, qWordOfIndex_nil, mul_one, qGenE_def, qGenA_def, qGenB_def,
    MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, one_mul]

private lemma qWordOfIndex_append (as bs : List ℕ) :
    qWordOfIndex (as ++ bs) = qWordOfIndex as * qWordOfIndex bs := by
  induction as with
  | nil => simp
  | cons k rest ih => simp [qWordOfIndex_cons, ih, mul_assoc]

theorem qIndexAlgToQAlgebra_mul (x y : WordAlgebra (LaurentPolynomial ℚ) ℕ) :
    qIndexAlgToQAlgebra (x * y) = qIndexAlgToQAlgebra x * qIndexAlgToQAlgebra y := by
  have hleft (u : FreeMonoid ℕ) (c : LaurentPolynomial ℚ) :
      qIndexAlgToQAlgebra (MonoidAlgebra.single u c * y) =
        qIndexAlgToQAlgebra (MonoidAlgebra.single u c) * qIndexAlgToQAlgebra y := by
    rw [← MonoidAlgebra.sum_coeff_single y]
    simp only [Finsupp.sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, qIndexAlgToQAlgebra_def, liftWordMap_single,
      liftWordMap_single, liftWordMap_single, FreeMonoid.toList_mul, qWordOfIndex_append,
      smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one]
  rw [← MonoidAlgebra.sum_coeff_single x]
  simp only [Finsupp.sum, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ hleft u (x.coeff u)

lemma qIndexAlgToQAlgebra_mem_qHatOne (x : WordAlgebra (LaurentPolynomial ℚ) ℕ) :
    qIndexAlgToQAlgebra x ∈ QHatOne := by
  rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  rw [qIndexAlgToQAlgebra_def, liftWordMap_single]
  exact Submodule.smul_mem _ _ (single_mem_qHatOne (isQOneWord_qWordOfIndex u.toList) 1)

/-- Inverse coordinate map $\widehat{\mathfrak{H}} \to \mathcal{C}\langle E \rangle$ projecting
$\widehat{\mathfrak{H}}^1$ onto $\mathcal{C}\langle E \rangle$ via `qOneIndexEquiv`. -/
noncomputable def qOneToIndexAlg :
    QAlgebra →ₗ[LaurentPolynomial ℚ] WordAlgebra (LaurentPolynomial ℚ) ℕ :=
  qLinearLift fun w ↦
    if h : IsQOneWord w then wordSingle (FreeMonoid.ofList (qOneIndexEquiv.symm ⟨w, h⟩)) else 0

lemma qOneToIndexAlg_def : qOneToIndexAlg = qLinearLift fun w ↦
    if h : IsQOneWord w then
      wordSingle (FreeMonoid.ofList (qOneIndexEquiv.symm ⟨w, h⟩))
    else 0 := by rfl

@[simp] lemma qOneToIndexAlg_one : qOneToIndexAlg 1 = 1 := by
  change qOneToIndexAlg (MonoidAlgebra.single 1 1) = 1
  rw [qOneToIndexAlg_def, qLinearLift_single, one_smul]
  simp only [isQOneWord_one, ↓reduceDIte]
  have h1 :
      (⟨(1 : QWord), isQOneWord_one⟩ : {w : QWord // IsQOneWord w}) = qOneIndexEquiv [] :=
    Subtype.ext (by simp)
  rw [h1, Equiv.symm_apply_apply]; rfl

lemma qOneToIndexAlg_qIndexAlgToQAlgebra (x : WordAlgebra (LaurentPolynomial ℚ) ℕ) :
    qOneToIndexAlg (qIndexAlgToQAlgebra x) = x := by
  rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [qIndexAlgToQAlgebra_def, liftWordMap_single, map_smul, qOneToIndexAlg_def, qLinearLift_single]
  simp only [isQOneWord_qWordOfIndex u.toList, ↓reduceDIte]
  have h1 : (⟨qWordOfIndex u.toList, isQOneWord_qWordOfIndex u.toList⟩ :
      {w : QWord // IsQOneWord w}) = qOneIndexEquiv u.toList :=
    Subtype.ext (by simp [qOneIndexEquiv_apply])
  rw [h1, Equiv.symm_apply_apply, FreeMonoid.ofList_toList, wordSingle_def,
    one_smul, MonoidAlgebra.smul_single', mul_one]

lemma qIndexAlgToQAlgebra_qOneToIndexAlg {w : QAlgebra} (hw : w ∈ QHatOne) :
    qIndexAlgToQAlgebra (qOneToIndexAlg w) = w := by
  rw [← MonoidAlgebra.sum_coeff_single w, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu1 : IsQOneWord u := mem_qHatOne_iff.mp hw u (Finsupp.mem_support_iff.mp hu)
  rw [qOneToIndexAlg_def, qLinearLift_single]
  simp only [hu1, ↓reduceDIte, map_smul, qIndexAlgToQAlgebra_def, liftWordMap_single]
  have heq : qWordOfIndex (qOneIndexEquiv.symm ⟨u, hu1⟩) = u := by
    rw [← qOneIndexEquiv_apply]
    exact congrArg Subtype.val (qOneIndexEquiv.apply_symm_apply ⟨u, hu1⟩)
  rw [heq, one_smul, MonoidAlgebra.smul_single', mul_one]

private lemma isQZeroWord_of_b_mul :
    ∀ (l : List QLetter),
      l.getLast? = some QLetter.b →
      ∃ (m : ℕ) (w' : QWord), IsQZeroWord w' ∧
        FreeMonoid.ofList l = FreeMonoid.of QLetter.b ^ m * w'
  | [], h => by simp at h
  | .a :: xs, h =>
    ⟨0, FreeMonoid.ofList (.a :: xs),
      Or.inr ⟨by simp, by simpa using h⟩,
      by simp⟩
  | .b :: xs, h => by
    cases xs with
    | nil =>
      refine ⟨1, 1, isQZeroWord_one, ?_⟩
      ext; simp
    | cons c cs =>
      have hlast : (c :: cs).getLast? = some QLetter.b := by
        simpa [List.getLast?_cons_cons] using h
      obtain ⟨m, w', hw', heq⟩ := isQZeroWord_of_b_mul (c :: cs) hlast
      refine ⟨m + 1, w', hw', ?_⟩
      have hcons : FreeMonoid.ofList (.b :: c :: cs) =
          FreeMonoid.of QLetter.b * FreeMonoid.ofList (c :: cs) := by
        ext; simp
      rw [hcons, heq, pow_succ', mul_assoc]

private lemma isQZeroWord_decompose {w : QWord} (hw : IsQZeroWord w) :
    w = 1 ∨ ∃ (m : ℕ) (w' : QWord), IsQZeroWord w' ∧
      w = FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w' := by
  rcases hw with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · right
    cases hl : w.toList with
    | nil => simp [hl] at ha
    | cons c cs =>
      have hc : c = .a := by simpa [hl] using ha
      subst hc
      cases cs with
      | nil => simp [hl] at hb
      | cons d ds =>
        have hlast : (d :: ds).getLast? = some QLetter.b := by
          rw [hl] at hb; simpa [List.getLast?_cons_cons] using hb
        obtain ⟨m, w', hw', heq⟩ := isQZeroWord_of_b_mul (d :: ds) hlast
        refine ⟨m, w', hw', ?_⟩
        have hw_eq : w = FreeMonoid.of QLetter.a * FreeMonoid.ofList (d :: ds) := by
          ext; simp [hl]
        rw [hw_eq, heq, mul_assoc]

private lemma neg_mul_qAlg (x y : QAlgebra) : (-x) * y = -(x * y) := by
  have h1 : (-x) * y + x * y = 0 := by rw [← add_mul, neg_add_cancel, zero_mul]
  exact eq_neg_of_add_eq_zero_left h1

private lemma genQuasiShuffle_b_mul_left_list
    {diaL : (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ] QAlgebra}
    (hdiaL_ba : diaSingle diaL .b .a = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_bb : diaSingle diaL .b .b = -wordSingle (FreeMonoid.of .b * FreeMonoid.of .b)) :
    ∀ (l : List QLetter), l ≠ [] → ∀ (x : QAlgebra),
      genQuasiShuffle diaL (qGenB * x) (wordSingle (FreeMonoid.ofList l)) =
        qGenB * genQuasiShuffle diaL x (wordSingle (FreeMonoid.ofList l))
  | [], h, _ => absurd rfl h
  | c :: cs, _, x => by
    let z' := FreeMonoid.ofList cs
    have hz_eq : wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.ofList (c :: cs)) =
        letterSingle c * wordSingle z' := by
      have h1 : FreeMonoid.ofList (c :: cs) = FreeMonoid.of c * z' := by ext; simp [z']
      rw [h1, letterSingle_def, wordSingle_def, wordSingle_def,
        MonoidAlgebra.single_mul_single, one_mul]
    have hb_let : qGenB = letterSingle QLetter.b := by rw [qGenB_def, letterSingle_def]
    rw [hz_eq]
    cases cs with
    | nil =>
      have hz'1 : (wordSingle z' : QAlgebra) = 1 := rfl
      rw [hz'1, hb_let, genQuasiShuffle_letterSingle_mul diaL .b c x 1,
        genQuasiShuffle_one_right, genQuasiShuffle_one_right, mul_one, ← hb_let]
      cases c
      · have hab_eq :
            wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.of .a * FreeMonoid.of .b) =
              letterSingle QLetter.a * qGenB := by
          rw [letterSingle_def, qGenB_def, wordSingle_def,
            MonoidAlgebra.single_mul_single, one_mul]
        rw [hdiaL_ba, hab_eq, neg_mul_qAlg, mul_assoc]
        abel
      · have hbb_eq :
            wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.of .b * FreeMonoid.of .b) =
              letterSingle QLetter.b * qGenB := by
          rw [letterSingle_def, qGenB_def, wordSingle_def,
            MonoidAlgebra.single_mul_single, one_mul]
        rw [hdiaL_bb, hbb_eq, neg_mul_qAlg, mul_assoc]
        abel
    | cons d ds =>
      have ih := genQuasiShuffle_b_mul_left_list hdiaL_ba hdiaL_bb (d :: ds) (by simp) x
      rw [hb_let, genQuasiShuffle_letterSingle_mul diaL .b c x (wordSingle z'),
        ← hb_let, ih]
      cases c
      · have hab_eq :
            wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.of .a * FreeMonoid.of .b) =
              letterSingle QLetter.a * qGenB := by
          rw [letterSingle_def, qGenB_def, wordSingle_def,
            MonoidAlgebra.single_mul_single, one_mul]
        rw [hdiaL_ba, hab_eq, neg_mul_qAlg, mul_assoc]
        abel
      · have hbb_eq :
            wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.of .b * FreeMonoid.of .b) =
              letterSingle QLetter.b * qGenB := by
          rw [letterSingle_def, qGenB_def, wordSingle_def,
            MonoidAlgebra.single_mul_single, one_mul]
        rw [hdiaL_bb, hbb_eq, neg_mul_qAlg, mul_assoc]
        abel

private lemma genQuasiShuffle_b_pow_left_of_isQZeroWord
    {diaL : (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ] QAlgebra}
    (hdiaL_ba : diaSingle diaL .b .a = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_bb : diaSingle diaL .b .b = -wordSingle (FreeMonoid.of .b * FreeMonoid.of .b))
    (m : ℕ) (x : QAlgebra) {z : QWord} (hz : IsQZeroWord z) :
    genQuasiShuffle diaL (qGenB ^ m * x) (wordSingle z) =
      qGenB ^ m * genQuasiShuffle diaL x (wordSingle z) := by
  rcases hz with rfl | ⟨ha, _⟩
  · have hw1 : (wordSingle (1 : QWord) : QAlgebra) = 1 := rfl
    rw [hw1, genQuasiShuffle_one_right, genQuasiShuffle_one_right]
  · have hzl_ne : z.toList ≠ [] := by intro h; rw [h] at ha; simp at ha
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← FreeMonoid.ofList_toList z,
        genQuasiShuffle_b_mul_left_list hdiaL_ba hdiaL_bb z.toList hzl_ne (qGenB ^ k * x),
        FreeMonoid.ofList_toList, ih, ← mul_assoc]

private lemma genQuasiShuffle_b_pow_both
    {diaL : (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ] QAlgebra}
    (hdiaL_ab : diaSingle diaL .a .b = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_ba : diaSingle diaL .b .a = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_bb : diaSingle diaL .b .b = -wordSingle (FreeMonoid.of .b * FreeMonoid.of .b)) :
    ∀ (s m n : ℕ) (w' v' : QWord), m + n ≤ s → IsQZeroWord w' → IsQZeroWord v' →
      genQuasiShuffle diaL (qGenB ^ m * wordSingle w') (qGenB ^ n * wordSingle v') =
        qGenB ^ (m + n) * genQuasiShuffle diaL (wordSingle w') (wordSingle v')
  | 0, m, n, w', v', hs, _, _ => by
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn; simp
  | s + 1, 0, n, w', v', _, hw', _ => by
    rw [pow_zero, one_mul, zero_add, ← genQuasiShuffle_flip diaL]
    rw [genQuasiShuffle_b_pow_left_of_isQZeroWord (diaL := diaL.flip)
      ((diaSingle_flip diaL .b .a).trans hdiaL_ab)
      ((diaSingle_flip diaL .b .b).trans hdiaL_bb) n _ hw',
      genQuasiShuffle_flip diaL]
  | s + 1, m + 1, 0, w', v', _, _, hv' => by
    rw [pow_zero, one_mul, add_zero]
    exact genQuasiShuffle_b_pow_left_of_isQZeroWord hdiaL_ba hdiaL_bb (m + 1) _ hv'
  | s + 1, m + 1, n + 1, w', v', hs, hw', hv' => by
    have hb_let : qGenB = letterSingle QLetter.b := by rw [qGenB_def, letterSingle_def]
    have hbb_eq : wordSingle (R := LaurentPolynomial ℚ) (FreeMonoid.of .b * FreeMonoid.of .b) =
        qGenB * qGenB := by
      rw [qGenB_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
    have hbm : qGenB ^ (m + 1) * wordSingle w' =
        letterSingle QLetter.b * (qGenB ^ m * wordSingle w') := by
      rw [pow_succ', mul_assoc, ← hb_let]
    have hbn : qGenB ^ (n + 1) * wordSingle v' =
        letterSingle QLetter.b * (qGenB ^ n * wordSingle v') := by
      rw [pow_succ', mul_assoc, ← hb_let]
    rw [hbm, hbn,
      genQuasiShuffle_letterSingle_mul diaL .b .b
        (qGenB ^ m * wordSingle w') (qGenB ^ n * wordSingle v'),
      ← hb_let, hdiaL_bb, hbb_eq, ← mul_assoc qGenB (qGenB ^ n), ← mul_assoc qGenB (qGenB ^ m),
      ← pow_succ' qGenB n, ← pow_succ' qGenB m,
      genQuasiShuffle_b_pow_both hdiaL_ab hdiaL_ba hdiaL_bb s m (n + 1) w' v' (by omega) hw' hv',
      genQuasiShuffle_b_pow_both hdiaL_ab hdiaL_ba hdiaL_bb s (m + 1) n w' v' (by omega) hw' hv',
      genQuasiShuffle_b_pow_both hdiaL_ab hdiaL_ba hdiaL_bb s m n w' v' (by omega) hw' hv']
    have h1 : m + (n + 1) + 1 = m + 1 + (n + 1) := by omega
    have h2 : m + 1 + n + 1 = m + 1 + (n + 1) := by omega
    have h3 : m + n + 2 = m + 1 + (n + 1) := by omega
    have hp1 : qGenB * (qGenB ^ (m + (n + 1)) *
          genQuasiShuffle diaL (wordSingle w') (wordSingle v')) =
        qGenB ^ (m + 1 + (n + 1)) * genQuasiShuffle diaL (wordSingle w') (wordSingle v') := by
      rw [← mul_assoc, ← pow_succ', h1]
    have hp2 : qGenB * (qGenB ^ (m + 1 + n) *
          genQuasiShuffle diaL (wordSingle w') (wordSingle v')) =
        qGenB ^ (m + 1 + (n + 1)) * genQuasiShuffle diaL (wordSingle w') (wordSingle v') := by
      rw [← mul_assoc, ← pow_succ', h2]
    have hp3 : -(qGenB * qGenB) * (qGenB ^ (m + n) *
          genQuasiShuffle diaL (wordSingle w') (wordSingle v')) =
        -(qGenB ^ (m + 1 + (n + 1)) * genQuasiShuffle diaL (wordSingle w') (wordSingle v')) := by
      have hq2 : qGenB * qGenB * qGenB ^ (m + n) = qGenB ^ (m + 1 + (n + 1)) := by
        rw [← pow_two, ← pow_add, add_comm 2 (m + n), h3]
      rw [neg_mul_qAlg, ← mul_assoc, hq2]
    rw [hp1, hp2, hp3]
    abel

private lemma hsmul_bilin {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [AddCommMonoid M₃] [Module (LaurentPolynomial ℚ) M₁]
    [Module (LaurentPolynomial ℚ) M₂] [Module (LaurentPolynomial ℚ) M₃]
    (B : M₁ →ₗ[LaurentPolynomial ℚ] M₂ →ₗ[LaurentPolynomial ℚ] M₃)
    (r s : LaurentPolynomial ℚ) (x0 : M₁) (y0 : M₂) :
    B (r • x0) (s • y0) = (r * s) • B x0 y0 := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_comm, smul_smul]

private theorem qSigma_genQuasiShuffle_word_aux
    (diaE : (ℕ →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (ℕ →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      WordAlgebra (LaurentPolynomial ℚ) ℕ)
    (hdiaE : ∀ k l : ℕ,
      qIndexAlgToQAlgebra (diaSingle diaE k l) =
        qGenA ^ (k + l) * qIndexAlgToQAlgebra (diaSingle diaE 0 0))
    (diaL : (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ] QAlgebra)
    (hdiaL_aa : diaSingle diaL .a .a =
      (LaurentPolynomial.T 2 : LaurentPolynomial ℚ) •
        qSigma (qIndexAlgToQAlgebra (diaSingle diaE 0 0)))
    (hdiaL_ab : diaSingle diaL .a .b = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_ba : diaSingle diaL .b .a = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_bb : diaSingle diaL .b .b = -wordSingle (FreeMonoid.of .b * FreeMonoid.of .b)) :
    ∀ (t : ℕ) (w v : QWord),
      w.toList.length + v.toList.length ≤ t →
      IsQZeroWord w → IsQZeroWord v →
      qSigma (qIndexAlgToQAlgebra
        (genQuasiShuffle diaE (qOneToIndexAlg (qSigma (wordSingle w)))
          (qOneToIndexAlg (qSigma (wordSingle v))))) =
        genQuasiShuffle diaL (wordSingle w) (wordSingle v)
  | 0, w, v, ht, _, _ => by
    have hw : w = 1 := by
      ext
      have hlen : w.toList.length = 0 := by omega
      simp [List.eq_nil_of_length_eq_zero hlen]
    have hv : v = 1 := by
      ext
      have hlen : v.toList.length = 0 := by omega
      simp [List.eq_nil_of_length_eq_zero hlen]
    subst hw; subst hv
    have hw1 : (wordSingle (1 : QWord) : QAlgebra) = 1 := rfl
    rw [hw1, qSigma_one, qOneToIndexAlg_one, genQuasiShuffle_one_left,
      qIndexAlgToQAlgebra_one, qSigma_one, genQuasiShuffle_one_left]
  | t + 1, w, v, ht, hw, hv => by
    have hw1 : (wordSingle (1 : QWord) : QAlgebra) = 1 := rfl
    rcases isQZeroWord_decompose hw with rfl | ⟨m, w', hw', rfl⟩
    · have hsigv : qSigma (wordSingle (R := LaurentPolynomial ℚ) v) ∈ QHatOne :=
        qHatZero_le_qHatOne (qSigma_mem_qHatZero (single_mem_qHatZero hv 1))
      rw [hw1, qSigma_one, qOneToIndexAlg_one, genQuasiShuffle_one_left,
        qIndexAlgToQAlgebra_qOneToIndexAlg hsigv, qSigma_involutive, genQuasiShuffle_one_left]
    · rcases isQZeroWord_decompose hv with rfl | ⟨n, v', hv', rfl⟩
      · have hsigw : qSigma (wordSingle (R := LaurentPolynomial ℚ)
            (FreeMonoid.of .a * FreeMonoid.of .b ^ m * w')) ∈ QHatOne :=
          qHatZero_le_qHatOne (qSigma_mem_qHatZero (single_mem_qHatZero hw 1))
        rw [hw1, qSigma_one, qOneToIndexAlg_one, genQuasiShuffle_one_right,
          qIndexAlgToQAlgebra_qOneToIndexAlg hsigw, qSigma_involutive, genQuasiShuffle_one_right]
      · have hw_alg : wordSingle (R := LaurentPolynomial ℚ)
            (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w') =
            qGenA * qGenB ^ m * wordSingle w' := by
          rw [qGenA_def, qGenB_def, wordSingle_def, wordSingle_def,
            MonoidAlgebra.single_pow, one_pow,
            MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul]
        have hv_alg : wordSingle (R := LaurentPolynomial ℚ)
            (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v') =
            qGenA * qGenB ^ n * wordSingle v' := by
          rw [qGenA_def, qGenB_def, wordSingle_def, wordSingle_def,
            MonoidAlgebra.single_pow, one_pow,
            MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul]
        have hsigw' : qSigma (wordSingle (R := LaurentPolynomial ℚ) w') ∈ QHatZero :=
          qSigma_mem_qHatZero (single_mem_qHatZero hw' 1)
        have hsigv' : qSigma (wordSingle (R := LaurentPolynomial ℚ) v') ∈ QHatZero :=
          qSigma_mem_qHatZero (single_mem_qHatZero hv' 1)
        have hsig_w : qOneToIndexAlg
            (qSigma (wordSingle (R := LaurentPolynomial ℚ)
              (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w'))) =
            (LaurentPolynomial.T (1 - (m : ℤ)) : LaurentPolynomial ℚ) •
              (qOneToIndexAlg (qSigma (wordSingle w')) * letterSingle m) := by
          have hexp : -(m : ℤ) + 1 = 1 - (m : ℤ) := by ring
          have h1 : qSigma (wordSingle (R := LaurentPolynomial ℚ)
              (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w')) =
              (LaurentPolynomial.T (1 - (m : ℤ)) : LaurentPolynomial ℚ) •
                qIndexAlgToQAlgebra (qOneToIndexAlg (qSigma (wordSingle w')) * letterSingle m) := by
            rw [hw_alg, qSigma_mul, qSigma_mul, qSigma_qGenA, qSigma_qGenB_pow,
              smul_mul_smul_comm, ← LaurentPolynomial.T_add, hexp, ← qGenE_def, mul_smul_comm,
              qIndexAlgToQAlgebra_mul,
              qIndexAlgToQAlgebra_qOneToIndexAlg (qHatZero_le_qHatOne hsigw'),
              qIndexAlgToQAlgebra_letterSingle]
          rw [h1, map_smul, qOneToIndexAlg_qIndexAlgToQAlgebra]
        have hsig_v : qOneToIndexAlg
            (qSigma (wordSingle (R := LaurentPolynomial ℚ)
              (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v'))) =
            (LaurentPolynomial.T (1 - (n : ℤ)) : LaurentPolynomial ℚ) •
              (qOneToIndexAlg (qSigma (wordSingle v')) * letterSingle n) := by
          have hexp : -(n : ℤ) + 1 = 1 - (n : ℤ) := by ring
          have h1 : qSigma (wordSingle (R := LaurentPolynomial ℚ)
              (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v')) =
              (LaurentPolynomial.T (1 - (n : ℤ)) : LaurentPolynomial ℚ) •
                qIndexAlgToQAlgebra (qOneToIndexAlg (qSigma (wordSingle v')) * letterSingle n) := by
            rw [hv_alg, qSigma_mul, qSigma_mul, qSigma_qGenA, qSigma_qGenB_pow,
              smul_mul_smul_comm, ← LaurentPolynomial.T_add, hexp, ← qGenE_def, mul_smul_comm,
              qIndexAlgToQAlgebra_mul,
              qIndexAlgToQAlgebra_qOneToIndexAlg (qHatZero_le_qHatOne hsigv'),
              qIndexAlgToQAlgebra_letterSingle]
          rw [h1, map_smul, qOneToIndexAlg_qIndexAlgToQAlgebra]
        have hrev_step :
            genQuasiShuffle diaE
              (qOneToIndexAlg (qSigma (wordSingle w')) * letterSingle m)
              (qOneToIndexAlg (qSigma (wordSingle v')) * letterSingle n) =
            genQuasiShuffle diaE
              (qOneToIndexAlg (qSigma (wordSingle w')))
              (qOneToIndexAlg (qSigma (wordSingle v')) * letterSingle n) * letterSingle m +
            genQuasiShuffle diaE
              (qOneToIndexAlg (qSigma (wordSingle w')) * letterSingle m)
              (qOneToIndexAlg (qSigma (wordSingle v'))) * letterSingle n +
            genQuasiShuffle diaE
              (qOneToIndexAlg (qSigma (wordSingle w')))
              (qOneToIndexAlg (qSigma (wordSingle v'))) * diaSingle diaE m n := by
          rw [genQuasiShuffle_eq_revGenQuasiShuffle, genQuasiShuffle_eq_revGenQuasiShuffle diaE,
            genQuasiShuffle_eq_revGenQuasiShuffle diaE, genQuasiShuffle_eq_revGenQuasiShuffle diaE]
          have hlin (X Y : WordAlgebra (LaurentPolynomial ℚ) ℕ) :
              revGenQuasiShuffle diaE (X * letterSingle m) (Y * letterSingle n) =
                revGenQuasiShuffle diaE X (Y * letterSingle n) * letterSingle m +
                revGenQuasiShuffle diaE (X * letterSingle m) Y * letterSingle n +
                revGenQuasiShuffle diaE X Y * diaSingle diaE m n := by
            rw [← MonoidAlgebra.sum_coeff_single X, ← MonoidAlgebra.sum_coeff_single Y]
            simp only [Finsupp.sum, Finset.sum_mul, map_sum, LinearMap.sum_apply]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [letterSingle_def, letterSingle_def, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.single_mul_single,
              revGenQuasiShuffle_single_single, revGenQuasiShuffle_single_single,
              revGenQuasiShuffle_single_single, revGenQuasiShuffle_single_single,
              revGenQuasiShuffleWord_mul_of, mul_one, mul_one,
              smul_add, smul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
              ← letterSingle_def, ← letterSingle_def]
          exact hlin _ _
        have hlen_w : w'.toList.length + 1 ≤
            (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w').toList.length := by
          simp [FreeMonoid.toList_mul]
        have hlen_v : v'.toList.length + 1 ≤
            (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v').toList.length := by
          simp [FreeMonoid.toList_mul]
        have ih1 :=
          qSigma_genQuasiShuffle_word_aux diaE hdiaE diaL hdiaL_aa hdiaL_ab hdiaL_ba hdiaL_bb
            t w' (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v') (by omega) hw' hv
        have ih2 :=
          qSigma_genQuasiShuffle_word_aux diaE hdiaE diaL hdiaL_aa hdiaL_ab hdiaL_ba hdiaL_bb
            t (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w') v' (by omega) hw hv'
        have ih3 :=
          qSigma_genQuasiShuffle_word_aux diaE hdiaE diaL hdiaL_aa hdiaL_ab hdiaL_ba hdiaL_bb
            t w' v' (by omega) hw' hv'
        have hback_v : qOneToIndexAlg (qSigma (wordSingle v')) * letterSingle n =
            (LaurentPolynomial.T ((n : ℤ) - 1) : LaurentPolynomial ℚ) •
              qOneToIndexAlg (qSigma
                (wordSingle (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v'))) := by
          rw [hsig_v, smul_smul, ← LaurentPolynomial.T_add]
          have h0 : (n : ℤ) - 1 + (1 - (n : ℤ)) = 0 := by ring
          rw [h0, LaurentPolynomial.T_zero, one_smul]
        have hback_w : qOneToIndexAlg (qSigma (wordSingle w')) * letterSingle m =
            (LaurentPolynomial.T ((m : ℤ) - 1) : LaurentPolynomial ℚ) •
              qOneToIndexAlg (qSigma
                (wordSingle (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w'))) := by
          rw [hsig_w, smul_smul, ← LaurentPolynomial.T_add]
          have h0 : (m : ℤ) - 1 + (1 - (m : ℤ)) = 0 := by ring
          rw [h0, LaurentPolynomial.T_zero, one_smul]
        let r : LaurentPolynomial ℚ :=
          LaurentPolynomial.T (1 - (m : ℤ)) * LaurentPolynomial.T (1 - (n : ℤ))
        have hterm1 :
            r • qSigma (qIndexAlgToQAlgebra
              (genQuasiShuffle diaE
                (qOneToIndexAlg (qSigma (wordSingle w')))
                (qOneToIndexAlg (qSigma (wordSingle v')) * letterSingle n) * letterSingle m)) =
              (qGenA * qGenB ^ m) * genQuasiShuffle diaL (wordSingle w')
                (wordSingle (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v')) := by
          rw [qIndexAlgToQAlgebra_mul, qIndexAlgToQAlgebra_letterSingle, qSigma_mul, hback_v,
            map_smul, map_smul, map_smul, ih1, mul_smul_comm, smul_smul, ← smul_mul_assoc]
          have hr1 : r * LaurentPolynomial.T ((n : ℤ) - 1) =
              LaurentPolynomial.T (1 - (m : ℤ)) := by
            dsimp only [r]
            rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
            congr 1; ring
          rw [hr1, ← qSigma.map_smul, qSigma_T_mul_qGenE m]
        have hterm2 :
            r • qSigma (qIndexAlgToQAlgebra
              (genQuasiShuffle diaE
                (qOneToIndexAlg (qSigma (wordSingle w')) * letterSingle m)
                (qOneToIndexAlg (qSigma (wordSingle v'))) * letterSingle n)) =
              (qGenA * qGenB ^ n) * genQuasiShuffle diaL
                (wordSingle (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w'))
                (wordSingle v') := by
          rw [qIndexAlgToQAlgebra_mul, qIndexAlgToQAlgebra_letterSingle, qSigma_mul, hback_w,
            map_smul, LinearMap.smul_apply, map_smul, map_smul, ih2, mul_smul_comm, smul_smul,
            ← smul_mul_assoc]
          have hr2 : r * LaurentPolynomial.T ((m : ℤ) - 1) =
              LaurentPolynomial.T (1 - (n : ℤ)) := by
            dsimp only [r]
            rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
            congr 1; ring
          rw [hr2, ← qSigma.map_smul, qSigma_T_mul_qGenE n]
        have hterm3 :
            r • qSigma (qIndexAlgToQAlgebra
              (genQuasiShuffle diaE
                (qOneToIndexAlg (qSigma (wordSingle w')))
                (qOneToIndexAlg (qSigma (wordSingle v'))) * diaSingle diaE m n)) =
              diaSingle diaL .a .a * (qGenB ^ (m + n) *
                genQuasiShuffle diaL (wordSingle w') (wordSingle v')) := by
          rw [qIndexAlgToQAlgebra_mul, qSigma_mul, ih3, hdiaE m n, qSigma_mul, qSigma_qGenA_pow,
            mul_smul_comm, smul_mul_assoc, smul_smul]
          have hr3 : r * LaurentPolynomial.T ((m + n : ℕ) : ℤ) = LaurentPolynomial.T 2 := by
            dsimp only [r]
            rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
            congr 1; push_cast; ring
          rw [hr3, mul_assoc, ← smul_mul_assoc, ← hdiaL_aa]
        rw [hsig_w, hsig_v, hsmul_bilin (genQuasiShuffle diaE), map_smul, map_smul]
        change r • qSigma (qIndexAlgToQAlgebra _) = _
        rw [hrev_step, map_add, map_add, map_add, map_add, smul_add, smul_add,
          hterm1, hterm2, hterm3]
        have hga_let : qGenA = letterSingle QLetter.a := by rw [qGenA_def, letterSingle_def]
        have hwa_let : wordSingle (R := LaurentPolynomial ℚ)
            (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ m * w') =
            letterSingle QLetter.a * (qGenB ^ m * wordSingle w') := by
          rw [hw_alg, mul_assoc, ← hga_let]
        have hva_let : wordSingle (R := LaurentPolynomial ℚ)
            (FreeMonoid.of QLetter.a * FreeMonoid.of QLetter.b ^ n * v') =
            letterSingle QLetter.a * (qGenB ^ n * wordSingle v') := by
          rw [hv_alg, mul_assoc, ← hga_let]
        rw [hwa_let, hva_let, genQuasiShuffle_letterSingle_mul diaL .a .a,
          ← hga_let, ← mul_assoc qGenA (qGenB ^ m), ← mul_assoc qGenA (qGenB ^ n),
          ← hw_alg, ← hv_alg,
          genQuasiShuffle_b_pow_left_of_isQZeroWord hdiaL_ba hdiaL_bb m _ hv,
          ← genQuasiShuffle_flip diaL (qGenB ^ n * wordSingle v'),
          genQuasiShuffle_b_pow_left_of_isQZeroWord (diaL := diaL.flip)
            ((diaSingle_flip diaL .b .a).trans hdiaL_ab)
            ((diaSingle_flip diaL .b .b).trans hdiaL_bb) n _ hw,
          genQuasiShuffle_flip diaL,
          genQuasiShuffle_b_pow_both hdiaL_ab hdiaL_ba hdiaL_bb (m + n) m n w' v' le_rfl hw' hv']
        simp only [← mul_assoc]

/-- Generalized duality relating $\hat{\shuffle}_E$ and $\hat{\shuffle}_L$ via $\sigma$: for all
$w, v \in \widehat{\mathfrak{H}}^0$,
$\sigma(\sigma(w) \hat{\shuffle}_E \sigma(v)) = w \hat{\shuffle}_L v$. -/
theorem qSigma_genQuasiShuffle_eq
    (diaE : (ℕ →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (ℕ →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      WordAlgebra (LaurentPolynomial ℚ) ℕ)
    (hdiaE : ∀ k l : ℕ,
      qIndexAlgToQAlgebra (diaSingle diaE k l) =
        qGenA ^ (k + l) * qIndexAlgToQAlgebra (diaSingle diaE 0 0))
    (diaL : (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (QLetter →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ] QAlgebra)
    (hdiaL_aa : diaSingle diaL .a .a =
      (LaurentPolynomial.T 2 : LaurentPolynomial ℚ) •
        qSigma (qIndexAlgToQAlgebra (diaSingle diaE 0 0)))
    (hdiaL_ab : diaSingle diaL .a .b = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_ba : diaSingle diaL .b .a = -wordSingle (FreeMonoid.of .a * FreeMonoid.of .b))
    (hdiaL_bb : diaSingle diaL .b .b = -wordSingle (FreeMonoid.of .b * FreeMonoid.of .b))
    {w v : QAlgebra} (hw : w ∈ QHatZero) (hv : v ∈ QHatZero) :
    qSigma (qIndexAlgToQAlgebra
      (genQuasiShuffle diaE (qOneToIndexAlg (qSigma w)) (qOneToIndexAlg (qSigma v)))) =
      genQuasiShuffle diaL w v := by
  have hsingle (u₁ u₂ : QWord) (hu₁ : IsQZeroWord u₁) (hu₂ : IsQZeroWord u₂)
      (c d : LaurentPolynomial ℚ) :
      qSigma (qIndexAlgToQAlgebra
        (genQuasiShuffle diaE (qOneToIndexAlg (qSigma (MonoidAlgebra.single u₁ c)))
          (qOneToIndexAlg (qSigma (MonoidAlgebra.single u₂ d))))) =
        genQuasiShuffle diaL (MonoidAlgebra.single u₁ c) (MonoidAlgebra.single u₂ d) := by
    have hc : MonoidAlgebra.single u₁ c = c • wordSingle u₁ := by
      rw [wordSingle_def, MonoidAlgebra.smul_single', mul_one]
    have hd : MonoidAlgebra.single u₂ d = d • wordSingle u₂ := by
      rw [wordSingle_def, MonoidAlgebra.smul_single', mul_one]
    rw [hc, hd, qSigma.map_smul, qSigma.map_smul, qOneToIndexAlg.map_smul,
      qOneToIndexAlg.map_smul, hsmul_bilin (genQuasiShuffle diaE),
      hsmul_bilin (genQuasiShuffle diaL), map_smul, map_smul,
      qSigma_genQuasiShuffle_word_aux diaE hdiaE diaL hdiaL_aa hdiaL_ab hdiaL_ba hdiaL_bb
        _ u₁ u₂ le_rfl hu₁ hu₂]
  have hleft (u₁ : QWord) (hu₁ : IsQZeroWord u₁) (c : LaurentPolynomial ℚ) :
      qSigma (qIndexAlgToQAlgebra
        (genQuasiShuffle diaE (qOneToIndexAlg (qSigma (MonoidAlgebra.single u₁ c)))
          (qOneToIndexAlg (qSigma v)))) =
        genQuasiShuffle diaL (MonoidAlgebra.single u₁ c) v := by
    rw [← MonoidAlgebra.sum_coeff_single v]
    simp only [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun u₂ hu₂ ↦
      hsingle u₁ u₂ hu₁
        (mem_qHatZero_iff.mp hv u₂ (Finsupp.mem_support_iff.mp hu₂)) c (v.coeff u₂)
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun u₁ hu₁ ↦
    hleft u₁ (mem_qHatZero_iff.mp hw u₁ (Finsupp.mem_support_iff.mp hu₁)) (w.coeff u₁)

/-- Index-level bilinear product $e_k \diamond_E e_l = e_{k+l}$ realizing $\ast_q$ on
$\mathcal{C}\langle E \rangle$. -/
noncomputable def qStuffleIndexDia :
    (ℕ →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (ℕ →₀ LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      WordAlgebra (LaurentPolynomial ℚ) ℕ :=
  mkBilinearDia fun k l ↦ letterSingle (k + l)

private lemma diaSingle_qStuffleIndexDia (k l : ℕ) :
    diaSingle qStuffleIndexDia k l = letterSingle (k + l) := by
  simp [qStuffleIndexDia]

private lemma qIndexAlgToQAlgebra_genQuasiShuffle_qStuffleIndexDia
    (x y : WordAlgebra (LaurentPolynomial ℚ) ℕ) :
    qIndexAlgToQAlgebra (genQuasiShuffle qStuffleIndexDia x y) =
      qStuffle (qIndexAlgToQAlgebra x) (qIndexAlgToQAlgebra y) := by
  have hword : ∀ (n : ℕ) (as bs : List ℕ), as.length + bs.length ≤ n →
      qIndexAlgToQAlgebra
        (genQuasiShuffleWord qStuffleIndexDia (FreeMonoid.ofList as) (FreeMonoid.ofList bs)) =
        qStuffle (MonoidAlgebra.single (qOneIndexEquiv as).1 1)
          (MonoidAlgebra.single (qOneIndexEquiv bs).1 1) := by
    intro n; induction n with
    | zero =>
      intro as bs hn
      have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst has; subst hbs
      rw [show (FreeMonoid.ofList ([] : List ℕ)) = 1 from rfl,
        genQuasiShuffleWord_one_left, wordSingle_def, ← MonoidAlgebra.one_def,
        qIndexAlgToQAlgebra_one, qOneIndexEquiv_nil, ← MonoidAlgebra.one_def,
        qStuffle_one_left one_mem_qHatOne]
    | succ m ih =>
      intro as bs hn
      cases as with
      | nil =>
        have hmem :
            MonoidAlgebra.single (qOneIndexEquiv bs).1 (1 : LaurentPolynomial ℚ) ∈ QHatOne :=
          single_mem_qHatOne (qOneIndexEquiv bs).2 1
        rw [show (FreeMonoid.ofList ([] : List ℕ)) = 1 from rfl,
          genQuasiShuffleWord_one_left, wordSingle_def, qIndexAlgToQAlgebra_def,
          liftWordMap_single, one_smul, FreeMonoid.toList_ofList, qOneIndexEquiv_nil,
          ← MonoidAlgebra.one_def, qStuffle_one_left hmem, qOneIndexEquiv_apply]
      | cons k as' =>
        cases bs with
        | nil =>
          have hmem : MonoidAlgebra.single (qOneIndexEquiv (k :: as')).1
              (1 : LaurentPolynomial ℚ) ∈ QHatOne :=
            single_mem_qHatOne (qOneIndexEquiv (k :: as')).2 1
          rw [show (FreeMonoid.ofList ([] : List ℕ)) = 1 from rfl,
            genQuasiShuffleWord_one_right, wordSingle_def, qIndexAlgToQAlgebra_def,
            liftWordMap_single, one_smul, FreeMonoid.toList_ofList, qOneIndexEquiv_nil,
            ← MonoidAlgebra.one_def, qStuffle_one_right hmem, qOneIndexEquiv_apply]
        | cons l bs' =>
          have hka : FreeMonoid.ofList (k :: as') = FreeMonoid.of k * FreeMonoid.ofList as' := by
            ext; simp
          have hlb : FreeMonoid.ofList (l :: bs') = FreeMonoid.of l * FreeMonoid.ofList bs' := by
            ext; simp
          rw [hka, hlb, genQuasiShuffleWord_of_mul, map_add, map_add, qIndexAlgToQAlgebra_mul,
            qIndexAlgToQAlgebra_mul, qIndexAlgToQAlgebra_mul, qIndexAlgToQAlgebra_letterSingle,
            qIndexAlgToQAlgebra_letterSingle, diaSingle_qStuffleIndexDia,
            qIndexAlgToQAlgebra_letterSingle, ← hlb, ← hka,
            ih as' (l :: bs') (by simp at hn ⊢; omega),
            ih (k :: as') bs' (by simp at hn ⊢; omega),
            ih as' bs' (by simp at hn ⊢; omega),
            qStuffle_qGenE_cons_cons]
  have hsingle (z : FreeMonoid ℕ) (d : LaurentPolynomial ℚ) :
      qIndexAlgToQAlgebra (MonoidAlgebra.single z d) =
        d • MonoidAlgebra.single (qOneIndexEquiv z.toList).1 1 := by
    rw [qIndexAlgToQAlgebra_def, liftWordMap_single, qOneIndexEquiv_apply]
  have hleft (u : FreeMonoid ℕ) (c : LaurentPolynomial ℚ) :
      qIndexAlgToQAlgebra (genQuasiShuffle qStuffleIndexDia (MonoidAlgebra.single u c) y) =
        qStuffle (qIndexAlgToQAlgebra (MonoidAlgebra.single u c)) (qIndexAlgToQAlgebra y) := by
    rw [← MonoidAlgebra.sum_coeff_single y]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [genQuasiShuffle_single_single, map_smul, hsingle u, hsingle v, hsmul_bilin qStuffle,
      ← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, FreeMonoid.toList_ofList,
      FreeMonoid.toList_ofList, hword _ u.toList v.toList le_rfl]
  rw [← MonoidAlgebra.sum_coeff_single x]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun u _ ↦ hleft u (x.coeff u)

/-- $q$-duality relating $\shuffle_q$ and $\ast_q$ via $\sigma$: for all
$w, v \in \widehat{\mathfrak{H}}^0$,
$w \shuffle_q v = \sigma(\sigma(w) \ast_q \sigma(v))$. -/
theorem qShuffle_eq_qSigma_qStuffle {w v : QAlgebra} (hw : w ∈ QHatZero) (hv : v ∈ QHatZero) :
    qShuffle w v = qSigma (qStuffle (qSigma w) (qSigma v)) := by
  have hmain := qSigma_genQuasiShuffle_eq qStuffleIndexDia
    (fun k l ↦ by
      simp [diaSingle_qStuffleIndexDia, qIndexAlgToQAlgebra_letterSingle,
        qGenE_def, pow_add, mul_assoc])
    qShuffleDia
    (by
      rw [diaSingle_qStuffleIndexDia, qIndexAlgToQAlgebra_letterSingle, qSigma_qGenE,
        pow_zero, mul_one, smul_smul, ← LaurentPolynomial.T_add, diaSingle_qShuffleDia_a_a,
        qGenA_def, letterSingle_def]
      have h2 : (2 : ℤ) + ((0 : ℕ) - 1) = 1 := by ring
      rw [h2])
    diaSingle_qShuffleDia_a_b diaSingle_qShuffleDia_b_a diaSingle_qShuffleDia_b_b hw hv
  rw [qIndexAlgToQAlgebra_genQuasiShuffle_qStuffleIndexDia,
    qIndexAlgToQAlgebra_qOneToIndexAlg (qHatZero_le_qHatOne (qSigma_mem_qHatZero hw)),
    qIndexAlgToQAlgebra_qOneToIndexAlg (qHatZero_le_qHatOne (qSigma_mem_qHatZero hv))] at hmain
  rw [← qShuffle_def] at hmain
  exact hmain.symm

end GeneralizedDualAndQDual

/-! ### Section 3: Explicit Weight-$5$ $q$-Stuffle Expansion of $\zeta_q(2)\zeta_q(3)$ -/

section QStuffleIntroExample

private lemma qGenE_single_word (k : ℕ) :
    qGenE k = MonoidAlgebra.single (qOneIndexEquiv [k]).1 1 := by
  rw [qGenE_def, qGenA_def, qGenB_def, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, one_mul, qOneIndexEquiv_apply, qWordOfIndex_cons,
    qWordOfIndex_nil, mul_one]

private lemma qGenE_mul_qGenE_word (k l : ℕ) :
    qGenE k * qGenE l = MonoidAlgebra.single (qOneIndexEquiv [k, l]).1 1 := by
  rw [qGenE_single_word k, qGenE_single_word l, MonoidAlgebra.single_mul_single, one_mul]
  simp [qOneIndexEquiv_apply, qWordOfIndex_cons, qWordOfIndex_nil]

private lemma qGenE_two_mem_zero : qGenE 2 ∈ QHatZero := by
  rw [qGenE_single_word 2]
  exact single_mem_qHatZero ((isQZeroWord_qOneIndexEquiv_iff [2]).mpr (by simp)) 1

private lemma qGenE_three_mem_zero : qGenE 3 ∈ QHatZero := by
  rw [qGenE_single_word 3]
  exact single_mem_qHatZero ((isQZeroWord_qOneIndexEquiv_iff [3]).mpr (by simp)) 1

/-- Explicit $q$-stuffle product $e_2 \ast_q e_3 = e_2 e_3 + e_3 e_2 + e_5$. -/
theorem qStuffle_qGenE_two_three :
    qStuffle (qGenE 2) (qGenE 3) = qGenE 2 * qGenE 3 + qGenE 3 * qGenE 2 + qGenE 5 := by
  have h1 : MonoidAlgebra.single (qOneIndexEquiv []).1 (1 : LaurentPolynomial ℚ) = 1 := by
    rw [qOneIndexEquiv_nil, ← MonoidAlgebra.one_def]
  rw [qGenE_single_word 2, qGenE_single_word 3, qStuffle_qGenE_cons_cons 2 3 [] [], h1,
    ← qGenE_single_word 2, ← qGenE_single_word 3,
    qStuffle_one_left (qHatZero_le_qHatOne qGenE_three_mem_zero),
    qStuffle_one_right (qHatZero_le_qHatOne qGenE_two_mem_zero),
    qStuffle_one_left one_mem_qHatOne, mul_one]

/-- Explicit weight-$5$ $q$-stuffle expansion
$\zeta_q(2)\zeta_q(3) = \zeta_q(2, 3) + \zeta_q(3, 2) + \zeta_q(5)$. -/
theorem qMzv_two_mul_three_qStuffle :
    qMzv [2] * qMzv [3] = qMzv [2, 3] + qMzv [3, 2] + qMzv [5] := by
  have h := qZeta_qStuffle qGenE_two_mem_zero qGenE_three_mem_zero
  rw [qStuffle_qGenE_two_three, map_add, map_add,
    qGenE_mul_qGenE_word 2 3, qGenE_mul_qGenE_word 3 2,
    qGenE_single_word 2, qGenE_single_word 3, qGenE_single_word 5,
    qZeta_qOneIndex (by simp), qZeta_qOneIndex (by simp), qZeta_qOneIndex (by simp),
    qZeta_qOneIndex (by simp), qZeta_qOneIndex (by simp)] at h
  exact h

end QStuffleIntroExample

end Papers.arxiv_2303_12386
