module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, Oded
   Yacobi, "4-Strand Burau is Unfaithful Modulo 5", arXiv:2310.02403,
   https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, and Oded
Yacobi, "4-strand Burau is unfaithful modulo 5", arXiv:2310.02403 (v1),
https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2310_02403/README.md.
-/

public import Papers.arxiv_2310_02403.BurauProjlen
public import Papers.arxiv_2310_02403.FourStrandWordEval
public import Papers.arxiv_2310_02403.FourStrandWordEvalModSeven
public import Papers.arxiv_2310_02403.FourStrandWordEvalModSevenOne
public import Papers.arxiv_2310_02403.FourStrandWordEvalModSevenOneB
public import Papers.arxiv_2310_02403.FourStrandWordEvalModSevenTwo
public import Papers.arxiv_2310_02403.FourStrandWordEvalModSevenTwoB

/-!
# Explicit Kernel Elements in the $4$-Strand Reduced Burau Representation Modulo $5$

Formalization of Theorem 1 (`main.tex`, lines 533–535) and Section 5 (`main.tex`, lines 798–888)
of Joel Gibson, Geordie Williamson, and Oded Yacobi, *4-strand Burau is unfaithful modulo 5*
(`arXiv:2310.02403v1`), exhibiting the three explicit nontrivial braids
$\kappa = \Delta^{-27}\sigma$, $\kappa_1 = \Delta^{-29}\sigma_1$, and
$\kappa_2 = \Delta^{-33}\sigma_2$ in $\ker(\pi_4 \otimes \mathbb{F}_5)$ of Garside lengths $54$,
$59$, and $65$, verifying their Garside normal forms, and concluding that $\pi_4 \otimes
\mathbb{F}_5$ is not faithful over $\mathbb{F}_5[v, v^{-1}]$ while none of $\kappa, \kappa_1,
\kappa_2$ lies in $\ker(\pi_4)$ over $\mathbb{Z}[v, v^{-1}]$.

## Main declarations

- **Explicit kernel words, braids, and Garside normal forms**: `kappaWord`, `kappaPositiveBraid`,
  `kappa`, `kappaFactorWords`, `kappaGarsideFactors`, `isGarsideNormalForm_kappa`,
  `garsideDeg_kappa`, `garsideFactors_kappa`, `garsideLength_kappa`, and the corresponding
  declarations for `kappaOne` and `kappaTwo`.
- **Nontriviality and pairwise distinctness**: `kappa_ne_one`, `kappaOne_ne_one`,
  `kappaTwo_ne_one`, `kappa_ne_kappaOne`, `kappa_ne_kappaTwo`, `kappaOne_ne_kappaTwo`.
- **Kernel membership modulo $5$ and integral non-triviality**: `burauModRep_four_five_kappa`,
  `burauModRep_four_five_kappaOne`, `burauModRep_four_five_kappaTwo`,
  `burauLaurentRep_four_int_kappa_ne_one`, `burauLaurentRep_four_int_kappaOne_ne_one`,
  `burauLaurentRep_four_int_kappaTwo_ne_one`.
- **Main theorem (`main.tex`, lines 533–535)**: `burauModRep_four_five_not_injective`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.02403v1`):

- **Section 1, Main Theorem** (`main.tex`, lines 533–535): `burauModRep_four_five_not_injective`.
- **Section 5, smallest kernel element $\kappa = \Delta^{-27}\sigma$** (`main.tex`, lines 802–818,
  832–838): `kappaWord`, `kappaWord_length`, `kappaPositiveBraid`, `kappa`, `kappaFactorWords`,
  `kappaGarsideFactors`, `isGarsideNormalForm_kappa`, `garsideDeg_kappa`, `garsideFactors_kappa`,
  `garsideLength_kappa`, `burauModRep_four_five_kappa`, `projlen_burauModMat_kappa`,
  `projlen_burauModMat_kappaPositiveBraid`.
- **Section 5, additional kernel elements $\kappa_1 = \Delta^{-29}\sigma_1$ and
  $\kappa_2 = \Delta^{-33}\sigma_2$** (`main.tex`, lines 845–874): `kappaOneWord`,
  `kappaOneWord_length`, `kappaOnePositiveBraid`, `kappaOne`, `isGarsideNormalForm_kappaOne`,
  `garsideLength_kappaOne`, `burauModRep_four_five_kappaOne`, `kappaTwoWord`,
  `kappaTwoWord_length`, `kappaTwoPositiveBraid`, `kappaTwo`, `isGarsideNormalForm_kappaTwo`,
  `garsideLength_kappaTwo`, `burauModRep_four_five_kappaTwo`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Equiv.Perm List TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial

namespace Papers.arxiv_2310_02403

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Semantics of Executable Sparse Laurent Matrix Arithmetic -/

section SparseLaurentEval

private noncomputable def sparseEval {R : Type*} [CommRing R] (l : List (ℤ × R)) :
    LaurentPolynomial R :=
  (l.map fun p ↦ C p.2 * T p.1).sum

private lemma sparseEval_nil {R : Type*} [CommRing R] :
    sparseEval ([] : List (ℤ × R)) = 0 := rfl

private lemma sparseEval_cons {R : Type*} [CommRing R] (p : ℤ × R) (l : List (ℤ × R)) :
    sparseEval (p :: l) = C p.2 * T p.1 + sparseEval l := by
  simp [sparseEval]

private lemma sparseEval_insertTerm {R : Type*} [CommRing R] [DecidableEq R] (k : ℤ) (c : R) :
    ∀ l : List (ℤ × R), sparseEval (insertTerm k c l) = C c * T k + sparseEval l
  | [] => by
    simp only [insertTerm]
    split_ifs with hc
    · subst hc; simp [sparseEval_nil]
    · simp [sparseEval_cons, sparseEval_nil]
  | (k', c') :: xs => by
    simp only [insertTerm]
    split_ifs with hlt hc heq hs
    · subst hc; simp [sparseEval_cons]
    · simp [sparseEval_cons]
    · subst heq
      have hcc' : c + c' = 0 := hs
      calc sparseEval xs
          = (C (c + c') * T k) + sparseEval xs := by rw [hcc', map_zero, zero_mul, zero_add]
        _ = C c * T k + (C c' * T k + sparseEval xs) := by rw [map_add, add_mul, add_assoc]
        _ = C c * T k + sparseEval ((k, c') :: xs) := by rw [sparseEval_cons]
    · subst heq
      calc sparseEval ((k, c + c') :: xs)
          = C (c + c') * T k + sparseEval xs := sparseEval_cons _ _
        _ = C c * T k + (C c' * T k + sparseEval xs) := by rw [map_add, add_mul, add_assoc]
        _ = C c * T k + sparseEval ((k, c') :: xs) := by rw [sparseEval_cons]
    · rw [sparseEval_cons, sparseEval_insertTerm, sparseEval_cons]
      ring

private lemma sparseEval_sparseAdd {R : Type*} [CommRing R] [DecidableEq R] :
    ∀ xs ys : List (ℤ × R), sparseEval (sparseAdd xs ys) = sparseEval xs + sparseEval ys
  | [], ys => by simp [sparseAdd, sparseEval_nil]
  | p :: xs, ys => by
    rw [sparseAdd, List.foldl_cons, ← sparseAdd, sparseEval_sparseAdd,
      sparseEval_insertTerm, sparseEval_cons]
    ring

private lemma sparseEval_shiftNeg {R : Type*} [CommRing R] (d : ℤ) :
    ∀ xs : List (ℤ × R), sparseEval (shiftNeg d xs) = sparseEval xs * (C (-1 : R) * T d)
  | [] => by simp [shiftNeg, sparseEval_nil]
  | p :: xs => by
    simp only [shiftNeg, List.map_cons, sparseEval_cons]
    rw [← shiftNeg, sparseEval_shiftNeg]
    calc C (-p.2) * T (p.1 + d) + sparseEval xs * (C (-1 : R) * T d)
        = (C p.2 * T p.1) * (C (-1 : R) * T d) + sparseEval xs * (C (-1 : R) * T d) := by
          simp only [T_add, map_neg, C_eq_algebraMap, map_one]
          ring
      _ = (C p.2 * T p.1 + sparseEval xs) * (C (-1 : R) * T d) := by ring

private def sparseCoeff {R : Type*} [Add R] [Zero R] (k : ℤ) : List (ℤ × R) → R
  | [] => 0
  | (k', c') :: xs => (if k' = k then c' else 0) + sparseCoeff k xs

private lemma sparseEval_coeff {R : Type*} [CommRing R] (k : ℤ) :
    ∀ l : List (ℤ × R), (sparseEval l).coeff k = sparseCoeff k l
  | [] => by simp [sparseEval_nil, sparseCoeff]
  | (k', c') :: xs => by
    rw [sparseEval_cons, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      sparseEval_coeff, sparseCoeff, ← single_eq_C_mul_T]
    change (Finsupp.single k' c') k + sparseCoeff k xs =
      (if k' = k then c' else 0) + sparseCoeff k xs
    rw [Finsupp.single_apply]

private noncomputable def mat3Eval {R : Type*} [CommRing R] (A : SparseMat3 R) :
    Matrix (Fin 3) (Fin 3) (LaurentPolynomial R) :=
  Matrix.of fun i j ↦ sparseEval (A.get i j)

private lemma mat3Eval_one {R : Type*} [CommRing R] [DecidableEq R] :
    mat3Eval (sparseMat3One : SparseMat3 R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat3Eval, sparseMat3One_def, SparseMat3.get_apply, sparseEval_insertTerm, sparseEval_nil]

private lemma mat3Eval_stepGen4 {R : Type*} [CommRing R] [DecidableEq R]
    (A : SparseMat3 R) (k : Fin 3) :
    mat3Eval (stepGen4 A k) =
      mat3Eval A * burauGenMat (n := 4) (T (1 : ℤ) : LaurentPolynomial R) k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [mat3Eval, stepGen4_def, SparseMat3.get_apply, Matrix.mul_apply, Fin.sum_univ_three,
      burauGenMat_apply, sparseEval_sparseAdd, sparseEval_shiftNeg, T_pow]

private lemma mat3Eval_foldl_stepGen4 {R : Type*} [CommRing R] [DecidableEq R]
    (acc : SparseMat3 R) (w : List (Fin 3)) :
    mat3Eval (w.foldl stepGen4 acc) =
      mat3Eval acc * burauLaurentMat R 4 (w.map BraidGroup.sigma).prod := by
  induction w generalizing acc with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, burauLaurentMat_mul]
    rw [ih, mat3Eval_stepGen4, burauLaurentMat_sigma, mul_assoc]

private lemma mat3Eval_evalWord4 {R : Type*} [CommRing R] [DecidableEq R] (w : List (Fin 3)) :
    mat3Eval (evalWord4 w : SparseMat3 R) =
      burauLaurentMat R 4 (w.map BraidGroup.sigma).prod := by
  rw [evalWord4_def, mat3Eval_foldl_stepGen4, mat3Eval_one, one_mul]

private lemma mat3Eval_sparseAntiDiag3 {R : Type*} [CommRing R] [DecidableEq R] (deg : ℤ) :
    mat3Eval (sparseAntiDiag3 deg : SparseMat3 R) =
      antiDiagMat 3 (C ((-1 : R) ^ 5) * T deg) := by
  have hm1 : (-1 : R) ^ 5 = -1 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat3Eval, sparseAntiDiag3_def, SparseMat3.get_apply, antiDiagMat_apply,
      sparseEval_insertTerm, sparseEval_nil, hm1]

private lemma burauModRep_four_five_eq_one_of_eval_eq (k : ℤ) (w : List (Fin 3))
    (hlen : w.length ≤ 225)
    (heval : evalWord4Aux 9 w (sparseMat3One : SparseMat3 (ZMod 5)) =
      sparseAntiDiag3 (4 * (2 * k + 1))) :
    burauModRep 5 4 (halfTwist 4 ^ (-(2 * k + 1)) * (w.map BraidGroup.sigma).prod) = 1 := by
  have heval' : evalWord4 (R := ZMod 5) w = sparseAntiDiag3 (4 * (2 * k + 1)) :=
    (evalWord4Aux_eq_foldl 9 w sparseMat3One hlen).symm.trans heval
  have hmat_pos : burauModMat 5 4 (w.map BraidGroup.sigma).prod =
      burauModMat 5 4 (halfTwist 4 ^ (2 * k + 1)) := by
    change burauLaurentMat (ZMod 5) 4 (w.map BraidGroup.sigma).prod =
      burauLaurentMat (ZMod 5) 4 (halfTwist 4 ^ (2 * k + 1))
    rw [← mat3Eval_evalWord4, heval', mat3Eval_sparseAntiDiag3,
      burauLaurentMat_halfTwist_two_mul_add_one]
    rfl
  have hrep_pos : burauModRep 5 4 (w.map BraidGroup.sigma).prod =
      burauModRep 5 4 (halfTwist 4 ^ (2 * k + 1)) :=
    Units.ext hmat_pos
  rw [map_mul, hrep_pos, ← map_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, map_one]

private noncomputable def mod7LP : LaurentPolynomial ℤ →+* LaurentPolynomial (ZMod 7) where
  toFun f := ⟨f.coeff.mapRange (Int.castRingHom (ZMod 7)) (map_zero _)⟩
  map_zero' := by ext d; simp
  map_one' := by
    ext d
    change ((Finsupp.single (0 : ℤ) (1 : ℤ)).mapRange (Int.castRingHom (ZMod 7)) (map_zero _)) d =
      (Finsupp.single (0 : ℤ) (1 : ZMod 7)) d
    simp [Finsupp.mapRange_single]
  map_add' f g := by ext d; simp
  map_mul' f g := by
    ext d
    simp only [AddMonoidAlgebra.coeff_mul, Finsupp.mapRange_apply]
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp only [map_finsuppSum]
    congr 1
    ext a b
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    congr 1
    ext a₁ b₁
    split_ifs <;> simp

private lemma mod7LP_T (k : ℤ) : mod7LP (T k) = T k := by
  ext d
  change ((Finsupp.single k (1 : ℤ)).mapRange (Int.castRingHom (ZMod 7)) (map_zero _)) d =
    (Finsupp.single k (1 : ZMod 7)) d
  simp [Finsupp.mapRange_single]

private lemma mod7LP_burauLaurentMat (n : ℕ) :
    ∀ w : List (Fin (n - 1)),
      (burauLaurentMat ℤ n (w.map BraidGroup.sigma).prod).map mod7LP =
        burauLaurentMat (ZMod 7) n (w.map BraidGroup.sigma).prod
  | [] => by simp [Matrix.map_one]
  | k :: ks => by
    simp only [List.map_cons, List.prod_cons, burauLaurentMat_mul, Matrix.map_mul,
      mod7LP_burauLaurentMat n ks]
    congr 1
    ext i j
    simp only [Matrix.map_apply, burauLaurentMat_sigma, burauGenMat_apply]
    split_ifs <;> simp [mod7LP_T]

private lemma mod7LP_burauLaurentMat_halfTwist_two_mul_add_one (k : ℤ) :
    (burauLaurentMat ℤ 4 (halfTwist 4 ^ (2 * k + 1))).map mod7LP =
      burauLaurentMat (ZMod 7) 4 (halfTwist 4 ^ (2 * k + 1)) := by
  have hm1 : (-1 : ZMod 7) ^ 5 = -1 := by decide
  rw [burauLaurentMat_halfTwist_two_mul_add_one, burauLaurentMat_halfTwist_two_mul_add_one]
  ext i j
  simp only [Matrix.map_apply, antiDiagMat_apply]
  split_ifs <;> simp [mod7LP_T, hm1]

private lemma burauLaurentRep_four_int_ne_one_of_mod_seven_coeff_ne (k : ℤ) (w : List (Fin 3))
    (hlen : w.length ≤ 225) (i j : Fin 3) (deg : ℤ)
    (hcoeff : sparseCoeff deg
      ((evalWord4Aux 9 w (sparseMat3One : SparseMat3 (ZMod 7))).get i j) ≠
      sparseCoeff deg ((sparseAntiDiag3 (R := ZMod 7) (4 * (2 * k + 1))).get i j)) :
    burauLaurentRep ℤ 4 (halfTwist 4 ^ (-(2 * k + 1)) * (w.map BraidGroup.sigma).prod) ≠ 1 := by
  intro h1
  have hpos : burauLaurentRep ℤ 4 (w.map BraidGroup.sigma).prod =
      burauLaurentRep ℤ 4 (halfTwist 4 ^ (2 * k + 1)) := by
    have hmul := congrArg (fun g ↦ burauLaurentRep ℤ 4 (halfTwist 4 ^ (2 * k + 1)) * g) h1
    rw [← map_mul, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul,
      mul_one] at hmul
    exact hmul
  have hmatZ : burauLaurentMat ℤ 4 (w.map BraidGroup.sigma).prod =
      burauLaurentMat ℤ 4 (halfTwist 4 ^ (2 * k + 1)) :=
    congrArg Units.val hpos
  have hmat7 : burauLaurentMat (ZMod 7) 4 (w.map BraidGroup.sigma).prod =
      burauLaurentMat (ZMod 7) 4 (halfTwist 4 ^ (2 * k + 1)) := by
    rw [← mod7LP_burauLaurentMat 4 w,
      ← mod7LP_burauLaurentMat_halfTwist_two_mul_add_one k, hmatZ]
  have hcoeffEq := congrArg (fun M : Matrix (Fin 3) (Fin 3) (LaurentPolynomial (ZMod 7)) ↦
    (M i j).coeff deg) hmat7
  rw [← mat3Eval_evalWord4, evalWord4_def, ← evalWord4Aux_eq_foldl 9 w sparseMat3One hlen,
    burauLaurentMat_halfTwist_two_mul_add_one, ← mat3Eval_sparseAntiDiag3] at hcoeffEq
  simp only [mat3Eval, Matrix.of_apply, sparseEval_coeff] at hcoeffEq
  exact hcoeff hcoeffEq

private lemma permCoxeterSystem_length_transposition {n : ℕ} (i : Fin (n - 1)) :
    (permCoxeterSystem n).length (transposition i) = 1 := by
  rw [← permCoxeterSystem_simple i, (permCoxeterSystem n).length_simple]

private lemma positiveLift_mul_of_length_add {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    positiveLift (u * v) = positiveLift u * positiveLift v := by
  rw [positiveLift_def, ArtinGroup.simpleLift_def,
    ArtinMonoid.simpleLift_mul_of_length_add h, map_mul,
    ← ArtinGroup.simpleLift_def, ← ArtinGroup.simpleLift_def,
    ← positiveLift_def, ← positiveLift_def]

private lemma strand_val {n : ℕ} (i : Fin (n - 1)) :
    strand i = ⟨(i : ℕ), by omega⟩ := Fin.ext (by simp)

private lemma strandSucc_val {n : ℕ} (i : Fin (n - 1)) :
    strandSucc i = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by simp)

private lemma transposition_four_zero : transposition (n := 4) 0 = Equiv.swap 0 1 :=
  transposition_eq_swap_castSucc_succ (m := 3) 0

private lemma transposition_four_one : transposition (n := 4) 1 = Equiv.swap 1 2 :=
  transposition_eq_swap_castSucc_succ (m := 3) 1

private lemma transposition_four_two : transposition (n := 4) 2 = Equiv.swap 2 3 :=
  transposition_eq_swap_castSucc_succ (m := 3) 2

private lemma permCoxeterSystem_four_length_transposition (i : Fin 3) :
    (permCoxeterSystem 4).length (transposition (n := 4) i) = 1 :=
  permCoxeterSystem_length_transposition (n := 4) i

private lemma length_map_transposition_le :
    ∀ l : List (Fin 3),
      (permCoxeterSystem 4).length ((l.map (transposition (n := 4))).prod) ≤ l.length
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hsub := CoxeterSystem.length_mul_le (permCoxeterSystem 4) (transposition (n := 4) a)
      ((as.map (transposition (n := 4))).prod)
    have ha := permCoxeterSystem_four_length_transposition a
    have ih := length_map_transposition_le as
    omega

private lemma positiveLift_word_prod_eq_sigma_prod :
    ∀ f : List (Fin 3),
      (permCoxeterSystem 4).length ((f.map (transposition (n := 4))).prod) = f.length →
      positiveLift ((f.map (transposition (n := 4))).prod) = (f.map BraidGroup.sigma).prod
  | [], _ => by simp
  | [i], _ => by simp [positiveLift_transposition]
  | i :: j :: rest, hlen => by
    set tl := ((j :: rest).map (transposition (n := 4))).prod
    have hi1 := permCoxeterSystem_four_length_transposition i
    have hsub := CoxeterSystem.length_mul_le (permCoxeterSystem 4) (transposition (n := 4) i) tl
    have hlen' : (permCoxeterSystem 4).length
        (transposition (n := 4) i * ((j :: rest).map (transposition (n := 4))).prod) =
        (j :: rest).length + 1 := by
      simpa only [List.map_cons, List.prod_cons, List.length_cons] using hlen
    change (permCoxeterSystem 4).length (transposition (n := 4) i * tl) =
      (j :: rest).length + 1 at hlen'
    have hupper : (permCoxeterSystem 4).length tl ≤ (j :: rest).length :=
      length_map_transposition_le (j :: rest)
    have hrest_len : (permCoxeterSystem 4).length tl = (j :: rest).length := by omega
    have hstep : (permCoxeterSystem 4).length (transposition (n := 4) i * tl) =
        (permCoxeterSystem 4).length (transposition (n := 4) i) +
          (permCoxeterSystem 4).length tl := by omega
    change positiveLift (transposition (n := 4) i * tl) =
      BraidGroup.sigma i * ((j :: rest).map BraidGroup.sigma).prod
    rw [positiveLift_mul_of_length_add hstep, positiveLift_transposition,
      positiveLift_word_prod_eq_sigma_prod (j :: rest) hrest_len]

private def swapFour (i : Fin 3) : Equiv.Perm (Fin 4) :=
  match i with
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 2 3

private lemma swapFour_eq_transposition (i : Fin 3) : swapFour i = transposition (n := 4) i := by
  fin_cases i
  · exact transposition_four_zero.symm
  · exact transposition_four_one.symm
  · exact transposition_four_two.symm

private def permOfWord4 (f : List (Fin 3)) : Equiv.Perm (Fin 4) :=
  (f.map swapFour).prod

private lemma permOfWord4_eq_prod (f : List (Fin 3)) :
    permOfWord4 f = (f.map (transposition (n := 4))).prod := by
  simp only [permOfWord4]
  congr 1
  exact List.map_congr_left fun i _ ↦ swapFour_eq_transposition i

private abbrev Tuple4 := ℕ × ℕ × ℕ × ℕ

private def tuple4Get (t : Tuple4) (k : ℕ) : ℕ :=
  match k with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2

private def tuple4MulGen (t : Tuple4) (i : Fin 3) : Tuple4 :=
  match i with
  | 0 => (t.2.1, t.1, t.2.2.1, t.2.2.2)
  | 1 => (t.1, t.2.2.1, t.2.1, t.2.2.2)
  | 2 => (t.1, t.2.1, t.2.2.2, t.2.2.1)

private def tuple4OfWord (f : List (Fin 3)) : Tuple4 :=
  f.foldl tuple4MulGen (0, 1, 2, 3)

private lemma tuple4Get_foldl_eq (f : List (Fin 3)) (w : Equiv.Perm (Fin 4)) (t : Tuple4)
    (ht : ∀ x : Fin 4, tuple4Get t (x : ℕ) = (w x : ℕ)) (x : Fin 4) :
    tuple4Get (f.foldl tuple4MulGen t) (x : ℕ) = ((w * permOfWord4 f) x : ℕ) := by
  induction f generalizing w t with
  | nil =>
    simp [permOfWord4, ht]
  | cons i rest ih =>
    simp only [List.foldl_cons, permOfWord4, List.map_cons, List.prod_cons, ← mul_assoc]
    refine ih (w * swapFour i) (tuple4MulGen t i) (fun y ↦ ?_)
    have hy0 := ht 0
    have hy1 := ht 1
    have hy2 := ht 2
    have hy3 := ht 3
    fin_cases i <;> fin_cases y <;>
      simp [tuple4MulGen, tuple4Get, swapFour, Equiv.Perm.mul_apply,
        Equiv.swap_apply_def] at hy0 hy1 hy2 hy3 ⊢ <;>
      omega

private lemma tuple4Get_tuple4OfWord (f : List (Fin 3)) (x : Fin 4) :
    tuple4Get (tuple4OfWord f) (x : ℕ) = (permOfWord4 f x : ℕ) := by
  have h := tuple4Get_foldl_eq f 1 (0, 1, 2, 3) (fun y ↦ by fin_cases y <;> decide) x
  exact h

private def invCount4 (t : Tuple4) : ℕ :=
  (if t.2.1 < t.1 then 1 else 0) +
  (if t.2.2.1 < t.1 then 1 else 0) +
  (if t.2.2.2 < t.1 then 1 else 0) +
  (if t.2.2.1 < t.2.1 then 1 else 0) +
  (if t.2.2.2 < t.2.1 then 1 else 0) +
  (if t.2.2.2 < t.2.2.1 then 1 else 0)

private def fin4Pairs : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private lemma card_inversion_eq_invCount4 (w : Equiv.Perm (Fin 4)) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ w p.2 < w p.1).card =
      invCount4 ((w 0 : ℕ), (w 1 : ℕ), (w 2 : ℕ), (w 3 : ℕ)) := by
  have hsub : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ w p.2 < w p.1) =
      (fin4Pairs.filter fun p ↦ decide (w p.2 < w p.1)).toFinset := by
    ext p
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [fin4Pairs]
  have hnodup : (fin4Pairs.filter fun p ↦ decide (w p.2 < w p.1)).Nodup :=
    List.Nodup.filter (fun p : Fin 4 × Fin 4 ↦ decide (w p.2 < w p.1)) (by decide)
  rw [hsub, List.toFinset_card_of_nodup hnodup]
  simp only [fin4Pairs, List.filter_cons, List.filter_nil, decide_eq_true_eq, Fin.lt_def,
    invCount4]
  split_ifs <;> simp

private def tuple4Pos (t : Tuple4) (v : ℕ) : ℕ :=
  if t.1 == v then 0 else if t.2.1 == v then 1 else if t.2.2.1 == v then 2 else 3

private lemma fin4_cases (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  fin_cases u <;> simp

private lemma tuple4Pos_eq_inv (w : Equiv.Perm (Fin 4)) (v : Fin 4) :
    tuple4Pos ((w 0 : ℕ), (w 1 : ℕ), (w 2 : ℕ), (w 3 : ℕ)) (v : ℕ) = (w⁻¹ v : ℕ) := by
  have hne {a b : Fin 4} (hab : a ≠ b) (hwb : w b = v) : (w a : ℕ) ≠ (v : ℕ) :=
    fun heq ↦ hab (w.injective ((Fin.ext heq).trans hwb.symm))
  have hv : w (w⁻¹ v) = v := w.apply_symm_apply v
  rcases fin4_cases (w⁻¹ v) with h | h | h | h
  · rw [h] at hv ⊢
    simp [tuple4Pos, hv]
  · rw [h] at hv ⊢
    have h0 : (w 0 : ℕ) ≠ (v : ℕ) := hne (by decide) hv
    simp [tuple4Pos, hv, h0]
  · rw [h] at hv ⊢
    have h0 : (w 0 : ℕ) ≠ (v : ℕ) := hne (by decide) hv
    have h1 : (w 1 : ℕ) ≠ (v : ℕ) := hne (by decide) hv
    simp [tuple4Pos, hv, h0, h1]
  · rw [h] at hv ⊢
    have h0 : (w 0 : ℕ) ≠ (v : ℕ) := hne (by decide) hv
    have h1 : (w 1 : ℕ) ≠ (v : ℕ) := hne (by decide) hv
    have h2 : (w 2 : ℕ) ≠ (v : ℕ) := hne (by decide) hv
    simp [tuple4Pos, h0, h1, h2]

private def validFactorWord4 (f : List (Fin 3)) : Bool :=
  let t := tuple4OfWord f
  invCount4 t == f.length && t != (0, 1, 2, 3) && t != (3, 2, 1, 0)

private def validDescentPair4 (f g : List (Fin 3)) : Bool :=
  let a := tuple4OfWord f
  let b := tuple4OfWord g
  (!(tuple4Pos b 1 < tuple4Pos b 0) || tuple4Get a 1 < tuple4Get a 0) &&
  (!(tuple4Pos b 2 < tuple4Pos b 1) || tuple4Get a 2 < tuple4Get a 1) &&
  (!(tuple4Pos b 3 < tuple4Pos b 2) || tuple4Get a 3 < tuple4Get a 2)

private def validFactorChain4 : List (List (Fin 3)) → Bool
  | [] => true
  | [_] => true
  | f :: g :: rest => validDescentPair4 f g && validFactorChain4 (g :: rest)

private lemma tuple4OfWord_eq_tuple (f : List (Fin 3)) :
    tuple4OfWord f =
      ((permOfWord4 f 0 : ℕ), (permOfWord4 f 1 : ℕ),
       (permOfWord4 f 2 : ℕ), (permOfWord4 f 3 : ℕ)) := by
  ext
  · exact tuple4Get_tuple4OfWord f 0
  · exact tuple4Get_tuple4OfWord f 1
  · exact tuple4Get_tuple4OfWord f 2
  · exact tuple4Get_tuple4OfWord f 3

private lemma validFactorWord4_spec {f : List (Fin 3)} (hf : validFactorWord4 f = true) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
      p.1 < p.2 ∧ permOfWord4 f p.2 < permOfWord4 f p.1).card = f.length ∧
    permOfWord4 f ≠ 1 ∧ permOfWord4 f ≠ Fin.revPerm := by
  have ht := tuple4OfWord_eq_tuple f
  simp only [validFactorWord4, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, ht] at hf
  rcases hf with ⟨⟨hinv, hne1⟩, hne0⟩
  refine ⟨(card_inversion_eq_invCount4 (permOfWord4 f)).trans hinv, ?_, ?_⟩
  · intro h1
    apply hne1
    simp [h1]
  · intro h0
    apply hne0
    simp [h0]

private lemma validDescentPair4_spec {f g : List (Fin 3)} (hfg : validDescentPair4 f g = true) :
    ∀ i : Fin 3, (permCoxeterSystem 4).IsLeftDescent (permOfWord4 g) i →
      (permCoxeterSystem 4).IsRightDescent (permOfWord4 f) i := by
  have ha := tuple4OfWord_eq_tuple f
  have hb := tuple4OfWord_eq_tuple g
  simp only [validDescentPair4, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, ha, hb, tuple4Get] at hfg
  have hp0 := tuple4Pos_eq_inv (permOfWord4 g) 0
  have hp1 := tuple4Pos_eq_inv (permOfWord4 g) 1
  have hp2 := tuple4Pos_eq_inv (permOfWord4 g) 2
  have hp3 := tuple4Pos_eq_inv (permOfWord4 g) 3
  have h01 : (⟨0 + 1, by omega⟩ : Fin 4) = 1 := rfl
  have h12 : (⟨1 + 1, by omega⟩ : Fin 4) = 2 := rfl
  have h23 : (⟨2 + 1, by omega⟩ : Fin 4) = 3 := rfl
  intro i hi
  rw [isLeftDescent_permCoxeterSystem_iff, strand_val, strandSucc_val] at hi
  rw [isRightDescent_permCoxeterSystem_iff, strand_val, strandSucc_val]
  fin_cases i
  · simp only [Fin.zero_eta, h01, Fin.lt_def] at hi ⊢
    rw [← hp1, ← hp0] at hi
    exact hfg.1.1.resolve_left (not_not.mpr hi)
  · simp only [Fin.mk_one, h12, Fin.lt_def] at hi ⊢
    rw [← hp2, ← hp1] at hi
    exact hfg.1.2.resolve_left (not_not.mpr hi)
  · simp only [Fin.reduceFinMk, h23, Fin.lt_def] at hi ⊢
    rw [← hp3, ← hp2] at hi
    exact hfg.2.resolve_left (not_not.mpr hi)

private lemma prod_positiveLift_of_valid :
    ∀ l : List (List (Fin 3)),
      l.all validFactorWord4 = true →
      ((l.map fun f ↦ (f.map (transposition (n := 4))).prod).map positiveLift).prod =
        (l.flatten.map BraidGroup.sigma).prod
  | [], _ => by simp
  | f :: fs, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    have hv := validFactorWord4_spec hf.1
    have hred : (permCoxeterSystem 4).length ((f.map (transposition (n := 4))).prod) =
        f.length := by
      rw [permCoxeterSystem_length_eq_card_inversion, ← permOfWord4_eq_prod]
      exact hv.1
    simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.map_append,
      List.prod_append]
    rw [positiveLift_word_prod_eq_sigma_prod f hred, prod_positiveLift_of_valid fs hf.2]

private theorem isGarsideNormalForm_of_valid_aux (d : ℤ) :
    ∀ (fw : List (List (Fin 3))),
      fw.all validFactorWord4 = true →
      validFactorChain4 fw = true →
      IsGarsideNormalForm (halfTwist 4 ^ d * (fw.flatten.map BraidGroup.sigma).prod) d
        (fw.map fun f ↦ (f.map (transposition (n := 4))).prod) := by
  intro fw hvalid hchain
  rw [isGarsideNormalForm_iff_forall]
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    exact (prod_positiveLift_of_valid fw hvalid).symm
  · intro u hu
    rcases List.mem_map.mp hu with ⟨f, hf, rfl⟩
    have hv := validFactorWord4_spec (List.all_eq_true.mp hvalid f hf)
    rw [← permOfWord4_eq_prod]
    exact hv.2
  · induction fw with
    | nil => simp
    | cons f rest ih =>
      cases rest with
      | nil => simp
      | cons g gs =>
        simp only [validFactorChain4, Bool.and_eq_true] at hchain
        have hall : validFactorWord4 f = true ∧ (g :: gs).all validFactorWord4 = true := by
          simpa only [List.all_cons, Bool.and_eq_true] using hvalid
        simp only [List.map_cons, isChain_cons_cons]
        refine ⟨?_, ih hall.2 hchain.2⟩
        intro i hi
        rw [← permOfWord4_eq_prod] at hi ⊢
        exact validDescentPair4_spec hchain.1 i hi

private theorem isGarsideNormalForm_of_valid (d : ℤ) (w : List (Fin 3))
    (fw : List (List (Fin 3)))
    (hflat : fw.flatten = w)
    (hvalid : fw.all validFactorWord4 = true)
    (hchain : validFactorChain4 fw = true) :
    IsGarsideNormalForm (halfTwist 4 ^ d * (w.map BraidGroup.sigma).prod) d
      (fw.map fun f ↦ (f.map (transposition (n := 4))).prod) := by
  subst hflat
  exact isGarsideNormalForm_of_valid_aux d fw hvalid hchain

private lemma length_cons_12 {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) (rest : List α) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: rest).length =
      rest.length + 12 := rfl

end SparseLaurentEval

/-! ### Explicit Kernel Elements in $B_4$ Modulo $5$ (`main.tex`, Section 5) -/

section KernelElementsModFive

/-- Positive braid corresponding to `kappaWord` in `BraidGroup 4`. -/
noncomputable def kappaPositiveBraid : BraidGroup 4 :=
  (kappaWord.map BraidGroup.sigma).prod

/-- Smallest discovered kernel element $\kappa = \Delta^{-27}\sigma \in B_4$ of $\pi_4 \otimes
\mathbb{F}_5$, of Garside length $54$ (`main.tex`, line 804). -/
noncomputable def kappa : BraidGroup 4 :=
  halfTwist 4 ^ (-27 : ℤ) * kappaPositiveBraid

/-- The $54$ reduced simple-reflection words giving the Garside normal form factors of $\kappa$
(`main.tex`, lines 834–837). -/
def kappaFactorWords : List (List (Fin 3)) :=
  [[0, 2], [0, 2], [0, 2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [2, 1], [1], [1, 0, 2],
   [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1], [1], [1, 0, 2], [2, 1],
   [1, 0, 2], [2, 1], [1, 0, 2], [0, 2], [0, 1, 2, 1, 0], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0],
   [1, 0, 2], [0, 2, 1], [1, 0, 2, 1], [1, 0, 2, 1], [1], [1, 0, 2], [2, 1], [1, 0, 2], [2, 1],
   [1, 0, 2], [0, 1, 2, 1, 0], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2],
   [0, 1, 2, 1, 0], [0, 2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [2, 1], [1], [1, 0, 2, 1],
   [1, 0, 2], [0, 1, 2, 1], [1, 0, 2], [0, 1, 2, 1], [1, 0, 2], [0, 1, 2, 1, 0]]

/-- The $54$ Garside permutation factors $(w_1, \dots, w_{54})$ in $S_4$ for $\kappa$
(`main.tex`, lines 834–837). -/
def kappaGarsideFactors : List (Equiv.Perm (Fin 4)) :=
  kappaFactorWords.map fun f ↦ (f.map (transposition (n := 4))).prod

/-- Positive braid corresponding to `kappaOneWord` in `BraidGroup 4`. -/
noncomputable def kappaOnePositiveBraid : BraidGroup 4 :=
  (kappaOneWord.map BraidGroup.sigma).prod

/-- Second discovered kernel element $\kappa_1 = \Delta^{-29}\sigma_1 \in B_4$ of $\pi_4 \otimes
\mathbb{F}_5$, of Garside length $59$ (`main.tex`, line 848). -/
noncomputable def kappaOne : BraidGroup 4 :=
  halfTwist 4 ^ (-29 : ℤ) * kappaOnePositiveBraid

/-- The $59$ reduced simple-reflection words giving the Garside normal form factors of
$\kappa_1$. -/
def kappaOneFactorWords : List (List (Fin 3)) :=
  [[0, 1, 0, 2, 1], [1, 0, 2], [0, 2, 1], [1], [1, 0, 2], [0, 1], [1, 0, 2], [0, 1], [1, 0, 2],
   [0, 2], [0, 1, 2, 1, 0], [0, 1, 2, 1], [1, 0, 2], [0, 1, 2, 1], [1, 0, 2], [0, 2, 1], [1],
   [1, 0, 2], [0, 1], [1, 0, 2], [0, 1], [1], [1, 0, 2], [0, 1, 2, 1], [1, 0, 2], [0, 1, 2, 1],
   [1, 0, 2], [0, 1, 2, 1, 0], [0, 2], [0, 2], [0, 2, 1], [1, 0, 2], [0, 1], [1, 0, 2], [0, 1],
   [1], [1, 0, 2, 1], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2],
   [0, 1, 2, 1, 0], [0, 2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [0, 1, 2, 1, 0],
   [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1], [1, 0, 2, 1], [1], [1, 0, 2],
   [0]]

/-- The $59$ Garside permutation factors in $S_4$ for $\kappa_1$. -/
def kappaOneGarsideFactors : List (Equiv.Perm (Fin 4)) :=
  kappaOneFactorWords.map fun f ↦ (f.map (transposition (n := 4))).prod

/-- Positive braid corresponding to `kappaTwoWord` in `BraidGroup 4`. -/
noncomputable def kappaTwoPositiveBraid : BraidGroup 4 :=
  (kappaTwoWord.map BraidGroup.sigma).prod

/-- Third discovered kernel element $\kappa_2 = \Delta^{-33}\sigma_2 \in B_4$ of $\pi_4 \otimes
\mathbb{F}_5$, of Garside length $65$ (`main.tex`, line 849). -/
noncomputable def kappaTwo : BraidGroup 4 :=
  halfTwist 4 ^ (-33 : ℤ) * kappaTwoPositiveBraid

/-- The $65$ reduced simple-reflection words giving the Garside normal form factors of
$\kappa_2$. -/
def kappaTwoFactorWords : List (List (Fin 3)) :=
  [[0, 2], [0, 2], [0, 2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [0, 1, 2, 1, 0],
   [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1], [1], [1, 0, 2], [2, 1],
   [1, 0, 2], [2, 1], [1, 0, 2], [0, 1, 2, 1, 0], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0],
   [1, 0, 2], [0, 2, 1], [1], [1, 0, 2], [2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [0, 1, 2, 1, 0],
   [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1], [1], [1, 0, 2], [2, 1],
   [1, 0, 2], [2, 1], [1, 0, 2], [0, 1, 2, 1, 0], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0],
   [1, 0, 2], [0, 2, 1], [1], [1, 0, 2], [2, 1], [1, 0, 2], [2, 1], [1, 0, 2], [0, 1, 2, 1, 0],
   [0, 2, 1, 0], [1, 0, 2], [0, 2, 1, 0], [1, 0, 2], [0, 2, 1], [1, 0, 2, 1], [1, 0, 2, 1],
   [1, 0, 2, 1]]

/-- The $65$ Garside permutation factors in $S_4$ for $\kappa_2$. -/
def kappaTwoGarsideFactors : List (Equiv.Perm (Fin 4)) :=
  kappaTwoFactorWords.map fun f ↦ (f.map (transposition (n := 4))).prod

/-- Artin word lengths of $\sigma$, $\sigma_1$, and $\sigma_2$ (`main.tex`, lines 817, 852). -/
theorem kappaWord_length : kappaWord.length = 162 := by
  rw [kappaWord_def]
  repeat rw [length_cons_12]
  rfl

theorem kappaOneWord_length : kappaOneWord.length = 174 := by
  rw [kappaOneWord_def]
  repeat rw [length_cons_12]
  rfl

theorem kappaTwoWord_length : kappaTwoWord.length = 198 := by
  rw [kappaTwoWord_def]
  repeat rw [length_cons_12]
  rfl

/-- Verification of the Garside normal form `(-27, kappaGarsideFactors)` of $\kappa$
(`main.tex`, lines 832–838). -/
theorem isGarsideNormalForm_kappa :
    IsGarsideNormalForm kappa (-27) kappaGarsideFactors :=
  isGarsideNormalForm_of_valid (-27) kappaWord kappaFactorWords (by decide) (by decide) (by decide)

theorem garsideDeg_kappa : garsideDeg kappa = -27 := by
  have h := isGarsideNormalForm_kappa.eq_garsideNormalForm (by decide)
  rw [garsideDeg_def, ← h]

theorem garsideFactors_kappa : garsideFactors kappa = kappaGarsideFactors := by
  have h := isGarsideNormalForm_kappa.eq_garsideNormalForm (by decide)
  rw [garsideFactors_def, ← h]

theorem garsideLength_kappa : garsideLength kappa = 54 := by
  rw [garsideLength_def, garsideFactors_kappa]
  decide

/-- Verification of the Garside normal form `(-29, kappaOneGarsideFactors)` of $\kappa_1$
(`main.tex`, lines 846–848). -/
theorem isGarsideNormalForm_kappaOne :
    IsGarsideNormalForm kappaOne (-29) kappaOneGarsideFactors :=
  isGarsideNormalForm_of_valid (-29) kappaOneWord kappaOneFactorWords
    (by decide) (by decide) (by decide)

theorem garsideDeg_kappaOne : garsideDeg kappaOne = -29 := by
  have h := isGarsideNormalForm_kappaOne.eq_garsideNormalForm (by decide)
  rw [garsideDeg_def, ← h]

theorem garsideFactors_kappaOne : garsideFactors kappaOne = kappaOneGarsideFactors := by
  have h := isGarsideNormalForm_kappaOne.eq_garsideNormalForm (by decide)
  rw [garsideFactors_def, ← h]

theorem garsideLength_kappaOne : garsideLength kappaOne = 59 := by
  rw [garsideLength_def, garsideFactors_kappaOne]
  decide

/-- Verification of the Garside normal form `(-33, kappaTwoGarsideFactors)` of $\kappa_2$
(`main.tex`, lines 846–849). -/
theorem isGarsideNormalForm_kappaTwo :
    IsGarsideNormalForm kappaTwo (-33) kappaTwoGarsideFactors :=
  isGarsideNormalForm_of_valid (-33) kappaTwoWord kappaTwoFactorWords
    (by decide) (by decide) (by decide)

theorem garsideDeg_kappaTwo : garsideDeg kappaTwo = -33 := by
  have h := isGarsideNormalForm_kappaTwo.eq_garsideNormalForm (by decide)
  rw [garsideDeg_def, ← h]

theorem garsideFactors_kappaTwo : garsideFactors kappaTwo = kappaTwoGarsideFactors := by
  have h := isGarsideNormalForm_kappaTwo.eq_garsideNormalForm (by decide)
  rw [garsideFactors_def, ← h]

theorem garsideLength_kappaTwo : garsideLength kappaTwo = 65 := by
  rw [garsideLength_def, garsideFactors_kappaTwo]
  decide

/-- Nontriviality of $\kappa$, $\kappa_1$, and $\kappa_2$ in $B_4$ (`garsideLength` is $54, 59, 65$,
whereas `garsideLength 1 = 0`). -/
theorem kappa_ne_one : kappa ≠ 1 := by
  intro h
  have hl : garsideLength kappa = garsideLength (1 : BraidGroup 4) := congrArg garsideLength h
  rw [garsideLength_kappa, garsideLength_one] at hl
  omega

theorem kappaOne_ne_one : kappaOne ≠ 1 := by
  intro h
  have hl : garsideLength kappaOne = garsideLength (1 : BraidGroup 4) := congrArg garsideLength h
  rw [garsideLength_kappaOne, garsideLength_one] at hl
  omega

theorem kappaTwo_ne_one : kappaTwo ≠ 1 := by
  intro h
  have hl : garsideLength kappaTwo = garsideLength (1 : BraidGroup 4) := congrArg garsideLength h
  rw [garsideLength_kappaTwo, garsideLength_one] at hl
  omega

/-- Pairwise distinctness of $\kappa$, $\kappa_1$, and $\kappa_2$ in $B_4$. -/
theorem kappa_ne_kappaOne : kappa ≠ kappaOne := by
  intro h
  have hl : garsideLength kappa = garsideLength kappaOne := congrArg garsideLength h
  rw [garsideLength_kappa, garsideLength_kappaOne] at hl
  omega

theorem kappa_ne_kappaTwo : kappa ≠ kappaTwo := by
  intro h
  have hl : garsideLength kappa = garsideLength kappaTwo := congrArg garsideLength h
  rw [garsideLength_kappa, garsideLength_kappaTwo] at hl
  omega

theorem kappaOne_ne_kappaTwo : kappaOne ≠ kappaTwo := by
  intro h
  have hl : garsideLength kappaOne = garsideLength kappaTwo := congrArg garsideLength h
  rw [garsideLength_kappaOne, garsideLength_kappaTwo] at hl
  omega

/-- $\kappa = \Delta^{-27}\sigma$ lies in the kernel of $\pi_4 \otimes \mathbb{F}_5$
(`main.tex`, lines 800–805). -/
theorem burauModRep_four_five_kappa : burauModRep 5 4 kappa = 1 :=
  burauModRep_four_five_eq_one_of_eval_eq 13 kappaWord (by rw [kappaWord_length]; decide)
    evalWord4Aux_kappa_mod5

/-- $\kappa_1 = \Delta^{-29}\sigma_1$ lies in the kernel of $\pi_4 \otimes \mathbb{F}_5$
(`main.tex`, lines 845–850). -/
theorem burauModRep_four_five_kappaOne : burauModRep 5 4 kappaOne = 1 :=
  burauModRep_four_five_eq_one_of_eval_eq 14 kappaOneWord (by rw [kappaOneWord_length]; decide)
    evalWord4Aux_kappaOne_mod5

/-- $\kappa_2 = \Delta^{-33}\sigma_2$ lies in the kernel of $\pi_4 \otimes \mathbb{F}_5$
(`main.tex`, lines 845–850). -/
theorem burauModRep_four_five_kappaTwo : burauModRep 5 4 kappaTwo = 1 :=
  burauModRep_four_five_eq_one_of_eval_eq 16 kappaTwoWord (by rw [kappaTwoWord_length]; decide)
    evalWord4Aux_kappaTwo_mod5

/-- Over $\mathbb{Z}[v, v^{-1}]$, $\kappa$ is not in the kernel of the integral reduced Burau
representation $\pi_4$. -/
theorem burauLaurentRep_four_int_kappa_ne_one : burauLaurentRep ℤ 4 kappa ≠ 1 :=
  burauLaurentRep_four_int_ne_one_of_mod_seven_coeff_ne 13 kappaWord
    (by rw [kappaWord_length]; decide) 0 0 56 (by
    rw [evalWord4Aux_kappa_mod7]
    decide)

/-- Over $\mathbb{Z}[v, v^{-1}]$, $\kappa_1$ is not in the kernel of the integral reduced Burau
representation $\pi_4$. -/
theorem burauLaurentRep_four_int_kappaOne_ne_one : burauLaurentRep ℤ 4 kappaOne ≠ 1 :=
  burauLaurentRep_four_int_ne_one_of_mod_seven_coeff_ne 14 kappaOneWord
    (by rw [kappaOneWord_length]; decide) 0 0 62 (by
    rw [evalWord4Aux_kappaOne_mod7]
    decide)

/-- Over $\mathbb{Z}[v, v^{-1}]$, $\kappa_2$ is not in the kernel of the integral reduced Burau
representation $\pi_4$. -/
theorem burauLaurentRep_four_int_kappaTwo_ne_one : burauLaurentRep ℤ 4 kappaTwo ≠ 1 :=
  burauLaurentRep_four_int_ne_one_of_mod_seven_coeff_ne 16 kappaTwoWord
    (by rw [kappaTwoWord_length]; decide) 0 0 68 (by
    rw [evalWord4Aux_kappaTwo_mod7]
    decide)

/-- Projective length $\mathsf{projlen}((\pi_4 \otimes \mathbb{F}_5)(\kappa)) = 0$ and
$\mathsf{projlen}((\pi_4 \otimes \mathbb{F}_5)(\sigma)) = 0$ (`main.tex`, lines 708–710, 825). -/
theorem projlen_burauModMat_kappa : projlen (burauModMat 5 4 kappa) = 0 := by
  have hmat : burauModMat 5 4 kappa = 1 := congrArg Units.val burauModRep_four_five_kappa
  rw [hmat, projlen_one_eq_zero]

theorem projlen_burauModMat_kappaPositiveBraid :
    projlen (burauModMat 5 4 kappaPositiveBraid) = 0 := by
  have hfac : halfTwist 4 ^ (-27 : ℤ) * kappaPositiveBraid =
      halfTwist 4 ^ (-27 : ℤ) * (kappaGarsideFactors.map positiveLift).prod :=
    ((isGarsideNormalForm_iff _ _ _).mp isGarsideNormalForm_kappa).1
  have hpos : kappaPositiveBraid = (kappaGarsideFactors.map positiveLift).prod :=
    mul_left_cancel hfac
  rw [hpos]
  exact projlen_positivePart_eq_zero_of_burauLaurentMat_eq_one (ZMod 5) (by decide) (-27)
    kappaGarsideFactors (by
      rw [← hfac]
      exact congrArg Units.val burauModRep_four_five_kappa)

/-- **Theorem 1 (`main.tex`, lines 533–535)**: the $4$-strand reduced Burau representation
$\pi_4 \otimes \mathbb{F}_5 : B_4 \to \mathrm{GL}_3(\mathbb{F}_5[v, v^{-1}])$ is not faithful. -/
theorem burauModRep_four_five_not_injective : ¬ Function.Injective (burauModRep 5 4) := by
  intro hinj
  exact kappa_ne_one (hinj (burauModRep_four_five_kappa.trans (map_one (burauModRep 5 4)).symm))

end KernelElementsModFive

end Papers.arxiv_2310_02403

end
