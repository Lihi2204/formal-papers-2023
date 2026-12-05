module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "A binary invariant of matrix
   mutation", arXiv:2311.03601, https://arxiv.org/abs/2311.03601v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Papers.arxiv_2311_03601.Invariance

import Mathlib.GroupTheory.Perm.Fin

/-!
# Five-by-Five Congruent Counterexample and Matrix Certificate Lemmas

Formalization of the $5 \times 5$ congruent non-mutation-equivalent example from Roger Casals,
*A binary invariant of matrix mutation* (`arXiv:2311.03601v1`), together with reusable row-major
list certificate helpers for unimodular determinants and modulo-$4$ LU evaluations:

1. **Certificate helpers**: `listMatAt`, `matOfList`, `skew_of_bool_check`, `det_eq_one_of_cert`,
   `deltaInvariant_of_cert`, `deltaInvariant_of_cert_mod4`, and `conj_mod_four_eq_bool`.
2. **Five-by-five congruent example**: `exB5`, `exB5'`, and `exX5` satisfy
   `exB5' = exX5 * exB5 * exX5ᵀ` with `exX5.det = 1`, share determinant `0`, rational rank `4`,
   Smith normal form invariant factors `(1, 1, 1, 1, 0)`, and column entrywise gcds
   `(1, 1, 1, 1, 1)`, yet have `deltaInvariant exB5 = 0` and `deltaInvariant exB5' = 2`, hence
   `¬ MutationEquiv exB5 exB5'`.

## Main declarations

- `Papers.arxiv_2311_03601.listMatAt`, `Papers.arxiv_2311_03601.matOfList`: row-major matrix
  presentation from flat lists.
- `Papers.arxiv_2311_03601.exB5`, `Papers.arxiv_2311_03601.exB5'`,
  `Papers.arxiv_2311_03601.exX5`: the $5 \times 5$ skew-symmetric pair and unimodular congruence
  matrix.
- `Papers.arxiv_2311_03601.congruentOverZ_exB5_exB5'`,
  `Papers.arxiv_2311_03601.exB5_smithNormalForm`,
  `Papers.arxiv_2311_03601.exB5'_smithNormalForm`,
  `Papers.arxiv_2311_03601.exB5_ratRank_eq_four`,
  `Papers.arxiv_2311_03601.exB5'_ratRank_eq_four`,
  `Papers.arxiv_2311_03601.colEntryGcd_exB5_eq_one`,
  `Papers.arxiv_2311_03601.colEntryGcd_exB5'_eq_one`: shared congruence and mutation invariants.
- `Papers.arxiv_2311_03601.deltaInvariant_exB5`,
  `Papers.arxiv_2311_03601.deltaInvariant_exB5'`,
  `Papers.arxiv_2311_03601.not_mutationEquiv_exB5_exB5'`: separation by $\delta$.

## Source correspondence

- `arXiv:2311.03601v1`, `\label{sec:examples}` ($5 \times 5$ subsection, `main.tex:763–790`):
  `exB5`, `exB5'`, `exX5`, `exB5_transpose_eq_neg`, `exB5'_transpose_eq_neg`, `exX5_det_eq_one`,
  `exX5_mul_exB5_mul_transpose`, `congruentOverZ_exB5_exB5'`, `exB5_det_eq_zero`,
  `exB5'_det_eq_zero`, `exB5_smithNormalForm`, `exB5'_smithNormalForm`, `exB5_ratRank_eq_four`,
  `exB5'_ratRank_eq_four`, `colEntryGcd_exB5_eq_one`, `colEntryGcd_exB5'_eq_one`,
  `deltaInvariant_exB5`, `deltaInvariant_exB5'`, `not_mutationEquiv_exB5_exB5'`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2311_03601

/-! ### 1. Flat-List Matrix Verification and Unimodular Determinant Certificates -/

section ListMatrixHelpers

/-- Row-major lookup `(n * i + j)` into a flat entry list `L`, defaulting to `0`. -/
def listMatAt {α : Type*} [Zero α] (n : ℕ) (L : List α) (i j : ℕ) : α :=
  L.getD (n * i + j) 0

theorem listMatAt_def {α : Type*} [Zero α] (n : ℕ) (L : List α) (i j : ℕ) :
    listMatAt n L i j = L.getD (n * i + j) 0 := rfl

/-- Square `n × n` matrix constructed in row-major order from a flat list `L`. -/
def matOfList {α : Type*} [Zero α] (n : ℕ) (L : List α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j ↦ listMatAt n L i.1 j.1

theorem matOfList_def {α : Type*} [Zero α] (n : ℕ) (L : List α) :
    matOfList n L = Matrix.of fun i j ↦ listMatAt n L i.1 j.1 := rfl

@[simp]
theorem matOfList_apply {α : Type*} [Zero α] (n : ℕ) (L : List α) (i j : Fin n) :
    matOfList n L i j = listMatAt n L i.1 j.1 := rfl

/-- Boolean grid check over `Fin n × Fin n` represented on `0 .. n - 1`. -/
def checkMatBool (n : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun i ↦ (List.range n).all fun j ↦ f i j

theorem checkMatBool_def (n : ℕ) (f : ℕ → ℕ → Bool) :
    checkMatBool n f = (List.range n).all fun i ↦ (List.range n).all fun j ↦ f i j := rfl

theorem forall_of_checkMatBool {n : ℕ} {f : ℕ → ℕ → Bool}
    (h : checkMatBool n f = true) (i j : Fin n) : f i.1 j.1 = true := by
  simp only [checkMatBool, List.all_eq_true, List.mem_range] at h
  exact h i.1 i.2 j.1 j.2

/-- Row-by-column inner product over `List.range n` for certificate evaluation. -/
def dotNat {α : Type*} [CommRing α] (A B : ℕ → ℕ → α) (n i j : ℕ) : α :=
  (List.range n).foldl (fun acc k ↦ acc + A i k * B k j) 0

private lemma foldl_range_add_eq_sum {α : Type*} [CommRing α] (f : ℕ → α) :
    ∀ n : ℕ, ∀ acc : α,
      (List.range n).foldl (fun s k ↦ s + f k) acc = acc + ∑ k : Fin n, f k.1
  | 0, acc => by simp
  | n + 1, acc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_range_add_eq_sum f n acc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private lemma mul_of_apply_eq {α : Type*} [CommRing α] {n : ℕ} (M N : Matrix (Fin n) (Fin n) α)
    (f g : ℕ → ℕ → α) (hf : ∀ i j : Fin n, M i j = f i.1 j.1)
    (hg : ∀ i j : Fin n, N i j = g i.1 j.1) (i j : Fin n) :
    (M * N) i j = dotNat f g n i.1 j.1 := by
  rw [Matrix.mul_apply, dotNat, foldl_range_add_eq_sum, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hf i k, hg k j]

/-- Certificate check that an integer matrix `B` is skew-symmetric. -/
theorem skew_of_bool_check {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ i j : Fin n, B i j = f i.1 j.1)
    (hchk : checkMatBool n (fun i j ↦ f j i == -f i j) = true) : Bᵀ = -B := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, hf j i, hf i j]
  exact beq_iff_eq.mp (forall_of_checkMatBool hchk i j)

private lemma mul_eq_of_bool_check {α : Type*} [CommRing α] [DecidableEq α] {n : ℕ}
    (M N C : Matrix (Fin n) (Fin n) α) (f g h : ℕ → ℕ → α)
    (hf : ∀ i j : Fin n, M i j = f i.1 j.1)
    (hg : ∀ i j : Fin n, N i j = g i.1 j.1)
    (hh : ∀ i j : Fin n, C i j = h i.1 j.1)
    (hchk : checkMatBool n (fun i j ↦ dotNat f g n i j == h i j) = true) :
    M * N = C := by
  ext i j
  rw [mul_of_apply_eq M N f g hf hg, hh]
  exact beq_iff_eq.mp (forall_of_checkMatBool hchk i j)

/-- Certificate check for a triple matrix product `X * B * Y = C`. -/
theorem mul_three_eq_of_bool_check {α : Type*} [CommRing α] [DecidableEq α] {n : ℕ}
    (X B Y C : Matrix (Fin n) (Fin n) α) (fX fB fXB fY fC : ℕ → ℕ → α)
    (hfX : ∀ i j : Fin n, X i j = fX i.1 j.1)
    (hfB : ∀ i j : Fin n, B i j = fB i.1 j.1)
    (hfY : ∀ i j : Fin n, Y i j = fY i.1 j.1)
    (hfC : ∀ i j : Fin n, C i j = fC i.1 j.1)
    (h1 : checkMatBool n (fun i j ↦ dotNat fX fB n i j == fXB i j) = true)
    (h2 : checkMatBool n (fun i j ↦ dotNat fXB fY n i j == fC i j) = true) :
    X * B * Y = C := by
  have hXB : X * B = Matrix.of fun i j ↦ fXB i.1 j.1 :=
    mul_eq_of_bool_check X B _ fX fB fXB hfX hfB (fun _ _ ↦ rfl) h1
  rw [hXB]
  exact mul_eq_of_bool_check _ Y C fXB fY fC (fun _ _ ↦ rfl) hfY hfC h2

private lemma isUnit_det_of_mul_eq_one_bool {n : ℕ} (A Ainv : Matrix (Fin n) (Fin n) ℤ)
    (fA fAinv : ℕ → ℕ → ℤ)
    (hfA : ∀ i j : Fin n, A i j = fA i.1 j.1)
    (hfAinv : ∀ i j : Fin n, Ainv i j = fAinv i.1 j.1)
    (hchk : checkMatBool n (fun i j ↦ dotNat fA fAinv n i j == if i == j then 1 else 0) = true) :
    IsUnit A.det := by
  have hmul : A * Ainv = 1 := by
    refine mul_eq_of_bool_check A Ainv 1 fA fAinv (fun i j ↦ if i == j then 1 else 0) hfA hfAinv
      (fun i j ↦ ?_) hchk
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
      simp [hij, hne]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv.mpr ⟨Ainv.det, hdet⟩

private def swapList {n : ℕ} (swaps : List (Fin n × Fin n)) : Equiv.Perm (Fin n) :=
  (swaps.map fun (a, b) ↦ Equiv.swap a b).prod

/-- Evaluation on `ℕ` of a product of transpositions given by index pairs. -/
def swapListNat (swaps : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  swaps.foldr (fun (a, b) x ↦ if x = a then b else if x = b then a else x) i

private lemma coe_swapList_eq {n : ℕ} (swaps : List (Fin n × Fin n)) (i : Fin n) :
    (swapList swaps i : ℕ) = swapListNat (swaps.map fun (a, b) ↦ (a.1, b.1)) i.1 := by
  induction swaps generalizing i with
  | nil => simp [swapList, swapListNat]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [swapList, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      swapListNat, List.foldr_cons]
    change (Equiv.swap a b (swapList ps i) : ℕ) =
      if swapListNat (ps.map fun (a, b) ↦ (a.1, b.1)) i.1 = a.1 then b.1
      else if swapListNat (ps.map fun (a, b) ↦ (a.1, b.1)) i.1 = b.1 then a.1
      else swapListNat (ps.map fun (a, b) ↦ (a.1, b.1)) i.1
    rw [← ih]
    by_cases h1 : swapList ps i = a
    · simp [h1, Equiv.swap_apply_left]
    · by_cases h2 : swapList ps i = b
      · have hne : ¬ (b : ℕ) = (a : ℕ) := fun h ↦ h1 (h2.trans (Fin.ext h))
        simp [h2, hne, Equiv.swap_apply_right]
      · have hne1 : (swapList ps i : ℕ) ≠ a.1 := fun h ↦ h1 (Fin.ext h)
        have hne2 : (swapList ps i : ℕ) ≠ b.1 := fun h ↦ h2 (Fin.ext h)
        simp [hne1, hne2, Equiv.swap_apply_of_ne_of_ne h1 h2]

private def swapListSign {n : ℕ} (swaps : List (Fin n × Fin n)) : ZMod 4 :=
  (swaps.map fun (a, b) ↦ if a = b then (1 : ZMod 4) else (-1 : ZMod 4)).prod

/-- Sign in `ZMod 4` of a product of transpositions on `ℕ` indices. -/
def swapListSignNat (swaps : List (ℕ × ℕ)) : ZMod 4 :=
  (swaps.map fun (a, b) ↦ if a == b then (1 : ZMod 4) else (-1 : ZMod 4)).prod

private lemma swapListSign_eq_nat {n : ℕ} (swaps : List (Fin n × Fin n)) :
    swapListSign swaps = swapListSignNat (swaps.map fun (a, b) ↦ (a.1, b.1)) := by
  induction swaps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    change (if a = b then (1 : ZMod 4) else -1) * swapListSign ps =
      (if a.1 == b.1 then (1 : ZMod 4) else -1) *
        swapListSignNat (ps.map fun (a, b) ↦ (a.1, b.1))
    rw [ih]
    by_cases h : a = b
    · subst h; simp
    · have hne : (a.1 == b.1) = false := beq_false_of_ne (Fin.val_ne_of_ne h)
      simp [h, hne]

private lemma sign_swapList {n : ℕ} (swaps : List (Fin n × Fin n)) :
    ((Equiv.Perm.sign (swapList swaps) : ℤ) : ZMod 4) = swapListSign swaps := by
  induction swaps with
  | nil => simp [swapList, swapListSign]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [swapList, swapListSign, List.map_cons, List.prod_cons, map_mul, Int.cast_mul,
      Units.val_mul]
    rw [← swapList, ← swapListSign, ih]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Equiv.Perm.sign_swap h]

private lemma swapListSign_mul_self {n : ℕ} (s : List (Fin n × Fin n)) :
    swapListSign s * swapListSign s = 1 := by
  induction s with
  | nil => simp [swapListSign]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    change (if a = b then (1 : ZMod 4) else -1) * swapListSign ps *
        ((if a = b then (1 : ZMod 4) else -1) * swapListSign ps) = 1
    by_cases h : a = b
    · simp [h, ih]
    · simp only [h, ↓reduceIte]
      calc (-1 : ZMod 4) * swapListSign ps * (-1 * swapListSign ps)
          = ((-1 : ZMod 4) * -1) * (swapListSign ps * swapListSign ps) := by ring
        _ = 1 := by rw [ih, show (-1 : ZMod 4) * -1 = 1 by decide, one_mul]

private lemma det_of_perm_lu_zmod4_cert {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 4))
    (fA : ℕ → ℕ → ZMod 4) (hfA : ∀ i j : Fin n, A i j = fA i.1 j.1)
    (L : List (ZMod 4)) (rs cs : List (Fin n × Fin n)) (target : ZMod 4)
    (hLdiag : (List.range n).all (fun i ↦ listMatAt n L i i == 1) = true)
    (hLtri : checkMatBool n (fun i j ↦ if i < j then listMatAt n L i j == 0 else true) = true)
    (hUtri : checkMatBool n (fun i j ↦
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c := fA (swapListNat rsn r) (swapListNat csn c)
      if j < i then dotNat (listMatAt n L) P n i j == 0 else true) = true)
    (htarget :
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c := fA (swapListNat rsn r) (swapListNat csn c)
      (swapListSignNat rsn * swapListSignNat csn *
        ((List.range n).map fun i ↦ dotNat (listMatAt n L) P n i i).prod == target) = true) :
    A.det = target := by
  let Lm := matOfList n L
  let P := A.submatrix (swapList rs) (swapList cs)
  let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
  let csn := cs.map fun (a, b) ↦ (a.1, b.1)
  let fP (r c : ℕ) : ZMod 4 := fA (swapListNat rsn r) (swapListNat csn c)
  have hfP : ∀ i j : Fin n, P i j = fP i.1 j.1 := fun i j ↦ by
    change A (swapList rs i) (swapList cs j) = fA (swapListNat rsn i.1) (swapListNat csn j.1)
    rw [hfA, coe_swapList_eq, coe_swapList_eq]
  have hLdiag' : ∀ i : Fin n, Lm i i = 1 := fun i ↦ by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hLdiag
    exact hLdiag i.1 i.2
  have hLtri' : Lm.IsLowerTriangular := fun i j hij ↦ by
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have h := forall_of_checkMatBool hLtri i j
    rw [ite_eq_left hij', beq_iff_eq] at h
    exact h
  have hUtri' : (Lm * P).IsUpperTriangular := fun i j hij ↦ by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    have h := forall_of_checkMatBool hUtri i j
    dsimp only at h
    rw [ite_eq_left hij', beq_iff_eq] at h
    rw [mul_of_apply_eq Lm P (listMatAt n L) fP (fun _ _ ↦ rfl) hfP]
    exact h
  have hPsub : P = (A.submatrix (swapList rs) id).submatrix id (swapList cs) := rfl
  have hPdet : P.det = swapListSign rs * swapListSign cs * A.det := by
    rw [hPsub, Matrix.det_permute', Matrix.det_permute, sign_swapList, sign_swapList]
    ring
  have hLdet : Lm.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Lm hLtri']
    exact Finset.prod_eq_one fun i _ ↦ hLdiag' i
  have hUdet : (Lm * P).det = ∏ i : Fin n, (Lm * P) i i := Matrix.det_of_isUpperTriangular hUtri'
  rw [Matrix.det_mul, hLdet, one_mul, hPdet] at hUdet
  have hsq : swapListSign rs * swapListSign cs * (swapListSign rs * swapListSign cs) = 1 := by
    calc swapListSign rs * swapListSign cs * (swapListSign rs * swapListSign cs)
        = (swapListSign rs * swapListSign rs) * (swapListSign cs * swapListSign cs) := by ring
      _ = 1 := by rw [swapListSign_mul_self, swapListSign_mul_self, one_mul]
  have hdetA : A.det = swapListSign rs * swapListSign cs * ∏ i : Fin n, (Lm * P) i i := by
    calc A.det = 1 * A.det := (one_mul _).symm
      _ = (swapListSign rs * swapListSign cs) * (swapListSign rs * swapListSign cs * A.det) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = swapListSign rs * swapListSign cs * ∏ i : Fin n, (Lm * P) i i := by rw [hUdet]
  have hprod : (∏ i : Fin n, (Lm * P) i i) =
      ((List.range n).map fun i ↦ dotNat (listMatAt n L) fP n i i).prod := by
    have hdiag : ∀ i : Fin n, (Lm * P) i i = dotNat (listMatAt n L) fP n i.1 i.1 := fun i ↦
      mul_of_apply_eq Lm P (listMatAt n L) fP (fun _ _ ↦ rfl) hfP i i
    simp_rw [hdiag]
    rw [← Fin.prod_ofFn]
    have hfin : (List.ofFn fun i : Fin n ↦ dotNat (listMatAt n L) fP n i.1 i.1) =
        ((List.range n).map fun i ↦ dotNat (listMatAt n L) fP n i i) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp
    exact congrArg List.prod hfin
  rw [hdetA, hprod, swapListSign_eq_nat, swapListSign_eq_nat]
  exact beq_iff_eq.mp htarget

/-- Certificate check that `X.det = 1` by combining an integer inverse certificate (`X * Xinv = 1`,
showing `X.det ∈ {1, -1}`) with a modulo-`4` permuted LU certificate (`X.det ≡ 1 (mod 4)`). -/
theorem det_eq_one_of_cert {n : ℕ} (X Xinv : Matrix (Fin n) (Fin n) ℤ)
    (fX fXinv : ℕ → ℕ → ℤ) (hfX : ∀ i j : Fin n, X i j = fX i.1 j.1)
    (hfXinv : ∀ i j : Fin n, Xinv i j = fXinv i.1 j.1)
    (hinv : checkMatBool n (fun i j ↦ dotNat fX fXinv n i j == if i == j then 1 else 0) = true)
    (L : List (ZMod 4)) (rs cs : List (Fin n × Fin n))
    (hLdiag : (List.range n).all (fun i ↦ listMatAt n L i i == 1) = true)
    (hLtri : checkMatBool n (fun i j ↦ if i < j then listMatAt n L i j == 0 else true) = true)
    (hUtri : checkMatBool n (fun i j ↦
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c := (fX (swapListNat rsn r) (swapListNat csn c) : ZMod 4)
      if j < i then dotNat (listMatAt n L) P n i j == 0 else true) = true)
    (htarget :
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c := (fX (swapListNat rsn r) (swapListNat csn c) : ZMod 4)
      (swapListSignNat rsn * swapListSignNat csn *
        ((List.range n).map fun i ↦ dotNat (listMatAt n L) P n i i).prod == 1) = true) :
    X.det = 1 := by
  have hunit := isUnit_det_of_mul_eq_one_bool X Xinv fX fXinv hfX hfXinv hinv
  have hmod : (X.det : ZMod 4) = 1 := by
    change Int.castRingHom (ZMod 4) X.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact det_of_perm_lu_zmod4_cert (X.map (Int.castRingHom (ZMod 4)))
      (fun i j ↦ (fX i j : ZMod 4))
      (fun i j ↦ by simp [hfX i j]) L rs cs 1 hLdiag hLtri hUtri htarget
  rcases Int.isUnit_eq_one_or hunit with hx | hx
  · exact hx
  · rw [hx] at hmod
    exact absurd hmod (by decide)

/-- Modulo-`4` entry of `quasiCartanCompanion B` from an integer entry lookup `fB`. -/
def qccNat (fB : ℕ → ℕ → ℤ) (i j : ℕ) : ZMod 4 :=
  if i == j then 2 else if i < j then (fB i j : ZMod 4) else (fB j i : ZMod 4)

private lemma qccNat_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (fB : ℕ → ℕ → ℤ)
    (hfB : ∀ i j : Fin n, B i j = fB i.1 j.1) (i j : Fin n) :
    ((quasiCartanCompanion B).map (Int.castRingHom (ZMod 4))) i j = qccNat fB i.1 j.1 := by
  simp only [Matrix.map_apply, Int.coe_castRingHom, quasiCartanCompanion_apply, qccNat]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
    by_cases hlt : i < j
    · have hlt' : i.1 < j.1 := Fin.lt_def.mp hlt
      simp [hij, hne, hlt, hlt', hfB]
    · have hlt' : ¬ i.1 < j.1 := fun h ↦ hlt (Fin.lt_def.mpr h)
      simp [hij, hne, hlt, hlt', hfB]

/-- Certificate evaluation of `deltaInvariant B` via a permuted LU factorization over `ZMod 4`. -/
theorem deltaInvariant_of_cert {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (fB : ℕ → ℕ → ℤ) (hfB : ∀ i j : Fin n, B i j = fB i.1 j.1)
    (L : List (ZMod 4)) (rs cs : List (Fin n × Fin n)) (target : ZMod 4)
    (hLdiag : (List.range n).all (fun i ↦ listMatAt n L i i == 1) = true)
    (hLtri : checkMatBool n (fun i j ↦ if i < j then listMatAt n L i j == 0 else true) = true)
    (hUtri : checkMatBool n (fun i j ↦
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c := qccNat fB (swapListNat rsn r) (swapListNat csn c)
      if j < i then dotNat (listMatAt n L) P n i j == 0 else true) = true)
    (htarget :
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c := qccNat fB (swapListNat rsn r) (swapListNat csn c)
      (swapListSignNat rsn * swapListSignNat csn *
        ((List.range n).map fun i ↦ dotNat (listMatAt n L) P n i i).prod == target) = true) :
    deltaInvariant B = target := by
  rw [deltaInvariant_def]
  change Int.castRingHom (ZMod 4) (quasiCartanCompanion B).det = target
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  exact det_of_perm_lu_zmod4_cert ((quasiCartanCompanion B).map (Int.castRingHom (ZMod 4)))
    (qccNat fB) (qccNat_eq B fB hfB) L rs cs target hLdiag hLtri hUtri htarget

/-- Certificate evaluation of `deltaInvariant B` from the modulo-`4` reduction of `B`. -/
theorem deltaInvariant_of_cert_mod4 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (fB4 : ℕ → ℕ → ZMod 4) (hfB4 : ∀ i j : Fin n, (B i j : ZMod 4) = fB4 i.1 j.1)
    (L : List (ZMod 4)) (rs cs : List (Fin n × Fin n)) (target : ZMod 4)
    (hLdiag : (List.range n).all (fun i ↦ listMatAt n L i i == 1) = true)
    (hLtri : checkMatBool n (fun i j ↦ if i < j then listMatAt n L i j == 0 else true) = true)
    (hUtri : checkMatBool n (fun i j ↦
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c :=
        let r' := swapListNat rsn r
        let c' := swapListNat csn c
        if r' == c' then 2 else if r' < c' then fB4 r' c' else fB4 c' r'
      if j < i then dotNat (listMatAt n L) P n i j == 0 else true) = true)
    (htarget :
      let rsn := rs.map fun (a, b) ↦ (a.1, b.1)
      let csn := cs.map fun (a, b) ↦ (a.1, b.1)
      let P r c :=
        let r' := swapListNat rsn r
        let c' := swapListNat csn c
        if r' == c' then 2 else if r' < c' then fB4 r' c' else fB4 c' r'
      (swapListSignNat rsn * swapListSignNat csn *
        ((List.range n).map fun i ↦ dotNat (listMatAt n L) P n i i).prod == target) = true) :
    deltaInvariant B = target := by
  let qccMod4 (i j : ℕ) : ZMod 4 :=
    if i == j then 2 else if i < j then fB4 i j else fB4 j i
  have hqcc : ∀ i j : Fin n,
      ((quasiCartanCompanion B).map (Int.castRingHom (ZMod 4))) i j = qccMod4 i.1 j.1 := by
    intro i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, quasiCartanCompanion_apply, qccMod4]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
      by_cases hlt : i < j
      · have hlt' : i.1 < j.1 := Fin.lt_def.mp hlt
        simp [hij, hne, hlt, hlt', hfB4]
      · have hlt' : ¬ i.1 < j.1 := fun h ↦ hlt (Fin.lt_def.mpr h)
        simp [hij, hne, hlt, hlt', hfB4]
  rw [deltaInvariant_def]
  change Int.castRingHom (ZMod 4) (quasiCartanCompanion B).det = target
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  exact det_of_perm_lu_zmod4_cert ((quasiCartanCompanion B).map (Int.castRingHom (ZMod 4)))
    qccMod4 hqcc L rs cs target hLdiag hLtri hUtri htarget

/-- Certificate verification of the modulo-`4` entries of `X * B * Xᵀ`. -/
theorem conj_mod_four_eq_bool {n : ℕ} (X B : Matrix (Fin n) (Fin n) ℤ)
    (X4 B4 XB4 Bp4 : List (ZMod 4))
    (hmapX : ∀ i j : Fin n, (X i j : ZMod 4) = listMatAt n X4 i.1 j.1)
    (hmapB : ∀ i j : Fin n, (B i j : ZMod 4) = listMatAt n B4 i.1 j.1)
    (hXB : checkMatBool n (fun i j ↦
      dotNat (listMatAt n X4) (listMatAt n B4) n i j == listMatAt n XB4 i j) = true)
    (hBp : checkMatBool n (fun i j ↦
      dotNat (listMatAt n XB4) (fun r c ↦ listMatAt n X4 c r) n i j ==
        listMatAt n Bp4 i j) = true) :
    ∀ i j : Fin n, ((X * B * Xᵀ) i j : ZMod 4) = listMatAt n Bp4 i.1 j.1 := by
  have hmat : (X * B * Xᵀ).map (Int.castRingHom (ZMod 4)) = matOfList n Bp4 := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    exact mul_three_eq_of_bool_check (X.map (Int.castRingHom (ZMod 4)))
      (B.map (Int.castRingHom (ZMod 4))) ((X.map (Int.castRingHom (ZMod 4)))ᵀ)
      (matOfList n Bp4) (listMatAt n X4) (listMatAt n B4) (listMatAt n XB4)
      (fun r c ↦ listMatAt n X4 c r) (listMatAt n Bp4)
      (fun i j ↦ hmapX i j) (fun i j ↦ hmapB i j)
      (fun i j ↦ by rw [Matrix.transpose_apply]; exact hmapX j i)
      (fun _ _ ↦ rfl) hXB hBp
  intro i j
  exact congrFun (congrFun hmat i) j

end ListMatrixHelpers

/-! ### 2. Two $5 \times 5$ Congruent Matrices with Different $\delta$-Invariants -/

section FiveByFive

/-- Row-major integer entry list of `exB5`. -/
def arrB5 : List ℤ := [
  0, 5, 26, 101, 74, -5, 0, 10, 38, 27, -26, -10, 0, 27, 34, -101, -38, -27, 0, 83, -74, -27, -34,
  -83, 0
]

/-- Row-major integer entry list of `exB5'`. -/
def arrBp5 : List ℤ := [
  0, 693, 6624, 4074, -8446, -693, 0, 1136, 1853, -4238, -6624, -1136, 0, 11029, -26677, -4074,
  -1853, -11029, 0, -2349, 8446, 4238, 26677, 2349, 0
]

/-- Row-major integer entry list of `exX5`. -/
def arrX5 : List ℤ := [
  0, 2, -3, 4, -13, 0, 1, -2, 4, -11, -1, 4, -11, 32, -85, -1, -2, 0, 13, -31, 1, 2, 4, -25, 56
]

private def arrX5inv : List ℤ := [
  17, 42, -13, 10, -2, -34, -27, 16, -11, 5, -19, -10, 8, -5, 3, -23, -20, 11, -8, 3, -8, -8, 4,
  -3, 1
]

private def arrXB5 : List ℤ := [
  626, 229, 354, 1074, 284, 457, 165, 276, 897, 291, 3324, 1184, 2040, 6809, 2316, 991, 338, 657,
  2396, 951, -1733, -597, -1183, -4363, -1811
]

private def arrU5 : List ℤ := [
  -15, 0, 0, -2, 0, 2, -6, 1, 0, 0, -155, -152, 514, -91, -91, 0, -27, 38, -10, 0, -267, 722,
  -500, 208, -157
]

private def arrV5 : List ℤ := [
  0, 0, 0, -17, 267, 1, 1515, 12456, -263474, -722, 0, 0, 1, -53, 500, 0, 1, 8, -156, -208, 0, 0,
  0, -10, 157
]

private def arrU5inv : List ℤ := [
  5, 7676, 63114, -1335244, -36582, 0, 38, 314, -6643, -182, -10, -15123, -124344, 2630630, 72072,
  -38, -57570, -473355, 10014330, 274365, -27, -40988, -337010, 7129806, 195337
]

private def arrV5inv : List ℤ := [
  202, 1, -336, -1515, -1276, 4, 0, -8, 1, 20, 3321, 0, 1, 0, -5651, 157, 0, 0, 0, -267, 10, 0, 0,
  0, -17
]

private def arrU5B5 : List ℤ := [
  202, 1, -336, -1515, -1276, 4, 0, -8, 1, 20, 3321, 0, 1, 0, -5651, 157, 0, 0, 0, -267, 0, 0, 0,
  0, 0
]

private def arrLX5 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 3, 0, 1, 1, 0, 0, 0, 0, 1, 1
]

private def arrLSB5 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 1, 0, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 1
]

private def arrLSBp5 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 0, 2, 2, 1, 0, 2, 3, 3, 3, 1
]

/-- The first $5 \times 5$ skew-symmetric matrix `B` (`main.tex:765`). -/
def exB5 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ listMatAt 5 arrB5 i.1 j.1

theorem exB5_def : exB5 = Matrix.of fun i j ↦ listMatAt 5 arrB5 i.1 j.1 := rfl

/-- The second $5 \times 5$ skew-symmetric matrix `B'` (`main.tex:772`). -/
def exB5' : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ listMatAt 5 arrBp5 i.1 j.1

theorem exB5'_def : exB5' = Matrix.of fun i j ↦ listMatAt 5 arrBp5 i.1 j.1 := rfl

/-- The $5 \times 5$ unimodular matrix `X` (`main.tex:782`) with `exB5' = exX5 * exB5 * exX5ᵀ`. -/
def exX5 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ listMatAt 5 arrX5 i.1 j.1

theorem exX5_def : exX5 = Matrix.of fun i j ↦ listMatAt 5 arrX5 i.1 j.1 := rfl

/-- `exB5` is skew-symmetric. -/
theorem exB5_transpose_eq_neg : exB5ᵀ = -exB5 :=
  skew_of_bool_check exB5 (listMatAt 5 arrB5) (fun _ _ ↦ rfl) (by decide)

/-- `exB5'` is skew-symmetric. -/
theorem exB5'_transpose_eq_neg : exB5'ᵀ = -exB5' :=
  skew_of_bool_check exB5' (listMatAt 5 arrBp5) (fun _ _ ↦ rfl) (by decide)

/-- `exX5` has determinant `1`. -/
theorem exX5_det_eq_one : exX5.det = 1 :=
  det_eq_one_of_cert exX5 (matOfList 5 arrX5inv) (listMatAt 5 arrX5) (listMatAt 5 arrX5inv)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by decide) arrLX5 [(0, 2)] [] (by decide) (by decide)
    (by decide) (by decide)

/-- `exB5' = exX5 * exB5 * exX5ᵀ`. -/
theorem exX5_mul_exB5_mul_transpose : exX5 * exB5 * exX5ᵀ = exB5' :=
  mul_three_eq_of_bool_check exX5 exB5 exX5ᵀ exB5' (listMatAt 5 arrX5) (listMatAt 5 arrB5)
    (listMatAt 5 arrXB5) (fun r c ↦ listMatAt 5 arrX5 c r) (listMatAt 5 arrBp5)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i j ↦ by rw [Matrix.transpose_apply]; rfl)
    (fun _ _ ↦ rfl) (by decide) (by decide)

/-- `exB5` and `exB5'` are congruent over `ℤ`. -/
theorem congruentOverZ_exB5_exB5' : CongruentOverZ exB5 exB5' :=
  (congruentOverZ_iff).mpr
    ⟨exX5, exX5_det_eq_one.symm ▸ isUnit_one, exX5_mul_exB5_mul_transpose.symm⟩

/-- `exB5` has determinant `0`. -/
theorem exB5_det_eq_zero : exB5.det = 0 := by
  have h := Matrix.det_transpose exB5
  rw [exB5_transpose_eq_neg, Matrix.det_neg, Fintype.card_fin, (by decide : Odd 5).neg_one_pow,
    neg_one_mul] at h
  omega

/-- `exB5'` has determinant `0`. -/
theorem exB5'_det_eq_zero : exB5'.det = 0 :=
  congruentOverZ_exB5_exB5'.det_eq.trans exB5_det_eq_zero

private lemma exB5_smith_certs :
    IsUnit (matOfList 5 arrU5).det ∧ IsUnit (matOfList 5 arrV5).det ∧
      matOfList 5 arrU5 * exB5 * matOfList 5 arrV5 =
        Matrix.rectDiagonal 5 5 (fun _ : Fin 4 ↦ (1 : ℤ)) := by
  have hU : IsUnit (matOfList 5 arrU5).det :=
    isUnit_det_of_mul_eq_one_bool (matOfList 5 arrU5) (matOfList 5 arrU5inv) (listMatAt 5 arrU5)
      (listMatAt 5 arrU5inv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by decide)
  have hV : IsUnit (matOfList 5 arrV5).det :=
    isUnit_det_of_mul_eq_one_bool (matOfList 5 arrV5) (matOfList 5 arrV5inv) (listMatAt 5 arrV5)
      (listMatAt 5 arrV5inv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by decide)
  refine ⟨hU, hV, ?_⟩
  refine mul_three_eq_of_bool_check (matOfList 5 arrU5) exB5 (matOfList 5 arrV5)
    (Matrix.rectDiagonal 5 5 (fun _ : Fin 4 ↦ (1 : ℤ)))
    (listMatAt 5 arrU5) (listMatAt 5 arrB5) (listMatAt 5 arrU5B5) (listMatAt 5 arrV5)
    (fun i j ↦ if i == j && i < 4 then 1 else 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun i j ↦ ?_) (by decide) (by decide)
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < 4
    · have hi' : i.1 < 4 := hi
      simp [hi', Matrix.rectDiagonal_apply_same 5 5 (fun _ : Fin 4 ↦ (1 : ℤ)) i i rfl hi]
    · have hge : ¬ i.1 < 4 := hi
      simp [hge, Matrix.rectDiagonal_def]
  · have hne : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
    simp [hne, Matrix.rectDiagonal_apply_ne 5 5 (fun _ : Fin 4 ↦ (1 : ℤ))
      (Fin.val_ne_of_ne hij)]

/-- Smith normal form of `exB5` has invariant factors `(1, 1, 1, 1, 0)`. -/
theorem exB5_smithNormalForm :
    ∃ U V : GL (Fin 5) ℤ,
      (U : Matrix (Fin 5) (Fin 5) ℤ) * exB5 * (V : Matrix (Fin 5) (Fin 5) ℤ) =
        Matrix.rectDiagonal 5 5 (fun _ : Fin 4 ↦ (1 : ℤ)) := by
  obtain ⟨hU, hV, hmul⟩ := exB5_smith_certs
  exact ⟨Matrix.nonsingInvUnit _ hU, Matrix.nonsingInvUnit _ hV, hmul⟩

/-- Smith normal form of `exB5'` has the same invariant factors `(1, 1, 1, 1, 0)`. -/
theorem exB5'_smithNormalForm :
    ∃ U' V' : GL (Fin 5) ℤ,
      (U' : Matrix (Fin 5) (Fin 5) ℤ) * exB5' * (V' : Matrix (Fin 5) (Fin 5) ℤ) =
        Matrix.rectDiagonal 5 5 (fun _ : Fin 4 ↦ (1 : ℤ)) := by
  obtain ⟨U, V, hSNF⟩ := exB5_smithNormalForm
  have hXunit : IsUnit exX5.det := exX5_det_eq_one.symm ▸ isUnit_one
  let XGL : GL (Fin 5) ℤ := Matrix.nonsingInvUnit exX5 hXunit
  let XTGL : GL (Fin 5) ℤ := Matrix.nonsingInvUnit exX5ᵀ (by rwa [Matrix.det_transpose])
  refine ⟨U * XGL⁻¹, XTGL⁻¹ * V, ?_⟩
  have hXinv : ((XGL⁻¹ : GL (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ) * exX5 = 1 :=
    Matrix.nonsing_inv_mul exX5 hXunit
  have hXTinv : exX5ᵀ * ((XTGL⁻¹ : GL (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ) = 1 :=
    Matrix.mul_nonsing_inv exX5ᵀ (by rwa [Matrix.det_transpose])
  simp only [Units.val_mul, ← exX5_mul_exB5_mul_transpose]
  calc (U : Matrix (Fin 5) (Fin 5) ℤ) * ((XGL⁻¹ : GL (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ) *
        (exX5 * exB5 * exX5ᵀ) * (((XTGL⁻¹ : GL (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ) * V)
      = (U : Matrix (Fin 5) (Fin 5) ℤ) *
          ((((XGL⁻¹ : GL (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ) * exX5) * exB5 *
            (exX5ᵀ * ((XTGL⁻¹ : GL (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ))) * V := by
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin 5) (Fin 5) ℤ) * exB5 * V := by
          rw [hXinv, hXTinv, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.rectDiagonal 5 5 (fun _ : Fin 4 ↦ (1 : ℤ)) := hSNF

/-- `exB5` has rational rank `4`. -/
theorem exB5_ratRank_eq_four : (exB5.map (Int.castRingHom ℚ)).rank = 4 := by
  obtain ⟨hUdet, hVdet, hSNF⟩ := exB5_smith_certs
  let U := matOfList 5 arrU5
  let V := matOfList 5 arrV5
  have hUQ : IsUnit (U.map (Int.castRingHom ℚ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hUdet.map (Int.castRingHom ℚ)
  have hVQ : IsUnit (V.map (Int.castRingHom ℚ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hVdet.map (Int.castRingHom ℚ)
  have hmap : (U.map (Int.castRingHom ℚ) * exB5.map (Int.castRingHom ℚ) *
      V.map (Int.castRingHom ℚ)).rank = (exB5.map (Int.castRingHom ℚ)).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hVQ,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hUQ]
  rw [← hmap, ← Matrix.map_mul, ← Matrix.map_mul, hSNF]
  let D : Matrix (Fin 5) (Fin 5) ℚ :=
    (Matrix.rectDiagonal 5 5 (fun _ : Fin 4 ↦ (1 : ℤ))).map (Int.castRingHom ℚ)
  change D.rank = 4
  have hD_row4 : ∀ i : Fin 5, Dᵀ.col 4 i = 0 := fun i ↦ by
    rw [Matrix.col_apply, Matrix.transpose_apply]
    simp only [D, Matrix.map_apply, Int.coe_castRingHom, Matrix.rectDiagonal_def, Matrix.of_apply]
    split_ifs with h
    · exfalso; change (4 : ℕ) = (i : ℕ) ∧ (4 : ℕ) < 4 at h; omega
    · rfl
  have hle : D.rank ≤ 4 := by
    rw [← Matrix.rank_transpose]
    have hsub : Submodule.span ℚ (Set.range Dᵀ.col) ≤
        Submodule.span ℚ (Set.range fun j : Fin 4 ↦ Dᵀ.col j.castSucc) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · exact Submodule.subset_span ⟨k, rfl⟩
      · have hzero : Dᵀ.col (Fin.last 4) = 0 := funext hD_row4
        rw [hzero]
        exact Submodule.zero_mem _
    rw [Matrix.rank_eq_finrank_span_cols]
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range Dᵀ.col))
        ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : Fin 4 ↦ Dᵀ.col j.castSucc)) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin 4) := finrank_span_le_card _
      _ = 4 := Fintype.card_fin 4
  have hge : 4 ≤ D.rank := by
    have hli : LinearIndependent ℚ (fun j : Fin 4 ↦ D.col j.castSucc) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hj := congrFun hc j.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Pi.zero_apply,
        smul_eq_mul] at hj
      have hterm : ∀ k : Fin 4, c k * D j.castSucc k.castSucc = if k = j then c j else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          have h1 : D k.castSucc k.castSucc = 1 := by
            simp [D, Matrix.rectDiagonal_apply_same 5 5 (fun _ : Fin 4 ↦ (1 : ℤ))
              k.castSucc k.castSucc rfl k.isLt]
          rw [h1, mul_one, ite_eq_left rfl]
        · have hne : (j.castSucc : ℕ) ≠ (k.castSucc : ℕ) := fun h ↦
            hkj (Fin.ext h.symm)
          have h0 : D j.castSucc k.castSucc = 0 := by
            simp [D, Matrix.rectDiagonal_apply_ne 5 5 (fun _ : Fin 4 ↦ (1 : ℤ)) hne]
          rw [h0, mul_zero, ite_eq_right hkj]
      simp_rw [hterm] at hj
      simpa using hj
    have hsub : Submodule.span ℚ (Set.range fun j : Fin 4 ↦ D.col j.castSucc) ≤
        Submodule.span ℚ (Set.range D.col) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.castSucc, rfl⟩
    rw [Matrix.rank_eq_finrank_span_cols]
    calc 4 = Fintype.card (Fin 4) := (Fintype.card_fin 4).symm
      _ = Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : Fin 4 ↦ D.col j.castSucc)) :=
          (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range D.col)) := Submodule.finrank_mono hsub
  omega

/-- `exB5'` has rational rank `4`. -/
theorem exB5'_ratRank_eq_four : (exB5'.map (Int.castRingHom ℚ)).rank = 4 :=
  congruentOverZ_exB5_exB5'.ratRank_eq.trans exB5_ratRank_eq_four

private lemma colEntryGcd_fin5_eq_one_of_bool (B : Matrix (Fin 5) (Fin 5) ℤ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ i j : Fin 5, B i j = f i.1 j.1)
    (hchk : (List.range 5).all (fun j ↦
      ((f 0 j).natAbs.gcd ((f 1 j).natAbs.gcd ((f 2 j).natAbs.gcd
        ((f 3 j).natAbs.gcd (f 4 j).natAbs)))) == 1) = true)
    (j : Fin 5) : colEntryGcd B j = 1 := by
  rw [colEntryGcd_def]
  have h : ((f 0 j.1).natAbs.gcd ((f 1 j.1).natAbs.gcd ((f 2 j.1).natAbs.gcd
      ((f 3 j.1).natAbs.gcd (f 4 j.1).natAbs)))) = 1 :=
    beq_iff_eq.mp ((List.all_eq_true.mp hchk) j.1 (List.mem_range.mpr j.2))
  have hdvd : (Finset.univ : Finset (Fin 5)).gcd (fun i ↦ B i j) ∣ 1 := by
    have hd : ∀ i : Fin 5, ((Finset.univ : Finset (Fin 5)).gcd (fun r ↦ B r j)).natAbs ∣
        (f i.1 j.1).natAbs := fun i ↦ by
      rw [← hf i j]
      exact Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hnat : ((Finset.univ : Finset (Fin 5)).gcd (fun r ↦ B r j)).natAbs ∣ 1 := by
      rw [← h]
      exact Nat.dvd_gcd (hd 0)
        (Nat.dvd_gcd (hd 1) (Nat.dvd_gcd (hd 2) (Nat.dvd_gcd (hd 3) (hd 4))))
    have hnat_int : (((Finset.univ : Finset (Fin 5)).gcd (fun r ↦ B r j)).natAbs : ℤ) ∣ 1 := by
      exact_mod_cast hnat
    exact Int.natAbs_dvd.mp hnat_int
  have hnonneg : 0 ≤ (Finset.univ : Finset (Fin 5)).gcd (fun i ↦ B i j) := by
    rw [Finset.gcd_def]
    exact Int.natCast_nonneg _
  rcases Int.isUnit_eq_one_or (isUnit_of_dvd_one hdvd) with heq | heq
  · exact heq
  · omega

/-- Every column of `exB5` has entrywise gcd equal to `1`. -/
theorem colEntryGcd_exB5_eq_one (j : Fin 5) : colEntryGcd exB5 j = 1 :=
  colEntryGcd_fin5_eq_one_of_bool exB5 (listMatAt 5 arrB5) (fun _ _ ↦ rfl) (by decide) j

/-- Every column of `exB5'` has entrywise gcd equal to `1`. -/
theorem colEntryGcd_exB5'_eq_one (j : Fin 5) : colEntryGcd exB5' j = 1 :=
  colEntryGcd_fin5_eq_one_of_bool exB5' (listMatAt 5 arrBp5) (fun _ _ ↦ rfl) (by decide) j

/-- `deltaInvariant exB5 = 0`. -/
theorem deltaInvariant_exB5 : deltaInvariant exB5 = 0 :=
  deltaInvariant_of_cert exB5 (listMatAt 5 arrB5) (fun _ _ ↦ rfl) arrLSB5 [(0, 1), (2, 3)] [] 0
    (by decide) (by decide) (by decide) (by decide)

/-- `deltaInvariant exB5' = 2`. -/
theorem deltaInvariant_exB5' : deltaInvariant exB5' = 2 :=
  deltaInvariant_of_cert exB5' (listMatAt 5 arrBp5) (fun _ _ ↦ rfl) arrLSBp5 [(0, 1), (2, 3)] []
    2 (by decide) (by decide) (by decide) (by decide)

/-- `exB5` and `exB5'` are not mutation equivalent, despite being congruent over `ℤ` with identical
determinant, rank, Smith normal form, and column gcds. -/
theorem not_mutationEquiv_exB5_exB5' : ¬ MutationEquiv exB5 exB5' := by
  intro hmut
  have h := deltaInvariant_eq_of_mutationEquiv exB5_transpose_eq_neg hmut
  rw [deltaInvariant_exB5, deltaInvariant_exB5'] at h
  exact absurd h (by decide)

end FiveByFive

end Papers.arxiv_2311_03601
