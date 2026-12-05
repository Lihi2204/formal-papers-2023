module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven-Erik Ekström, David Meadon, "On the
   eigenvalues of Toeplitz matrices with two off-diagonals", arXiv:2305.15107,
   https://arxiv.org/abs/2305.15107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15107.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# GCD Block Splitting, Newton Characteristic Polynomials, and Auxiliary Properties

This module provides shared spectral-splitting and characteristic-polynomial infrastructure for
`arXiv:2305.15107`:

- **Computable Newton trace-power verification**: `intPolyOfList`, `listToMatrix`,
  `newtonCharpolyCheck`, and `charpoly_eq_intPolyOfList_of_newton`, reducing characteristic
  polynomial proofs for integer matrices to kernel-decidable trace-power identities via
  `TauCeti.LinearAlgebra.Matrix.Charpoly.Newton`.
- **Exact GCD block splitting (`sec:main`, `sec:main:constructposreal`)**:
  `charpoly_toeplitzGInt_gcd_split` and `charpoly_toeplitzG_gcd_split`, proving that for every
  `d > 0`, `T_n(g_{d r₀, d s₀})` is permutation-similar to `d - (n % d)` copies of
  `T_{n / d}(g_{r₀, s₀})` and `n % d` copies of `T_{n / d + 1}(g_{r₀, s₀})`.
- **Additional Section 2–3 identities**: `charpoly_toeplitzG_eq_map`, `figure1_zeroEigCounts`
  (`main.tex:208`), and `shapiroRealSymbol_neg` (evenness of `𝔟_{r,s}`, Remark 4, `main.tex:562`).

## Main declarations

- `Papers.arxiv_2305_15107.intPolyOfList`,
  `Papers.arxiv_2305_15107.listToMatrix`,
  `Papers.arxiv_2305_15107.newtonCharpolyCheck`,
  `Papers.arxiv_2305_15107.charpoly_eq_intPolyOfList_of_newton`.
- `Papers.arxiv_2305_15107.charpoly_toeplitzG_eq_map`,
  `Papers.arxiv_2305_15107.charpoly_toeplitzGInt_gcd_split`,
  `Papers.arxiv_2305_15107.charpoly_toeplitzG_gcd_split`.
- `Papers.arxiv_2305_15107.figure1_zeroEigCounts`,
  `Papers.arxiv_2305_15107.shapiroRealSymbol_neg`.

## Source correspondence

Corresponds to Section `\ref{sec:main}` (`\eqref{eq:n0}`, `\eqref{eq:bg}`, `\eqref{eq:ng}`,
`\eqref{eq:rgsg}`), Subsection `\ref{sec:main:propfull}` (`main.tex:208`), and Remark 4
(`main.tex:562`) of `arXiv:2305.15107`.

## Formalization notes

None in this module (the `k = 0` union indexing off-by-one in `\ref{conj:1}` at `main.tex:175,281`
is proved cleanly via `charpoly_toeplitzG_gcd_split`, formalized in `Errata.lean`, and
documented under `## Formalization Notes` in `Papers/arxiv_2305_15107/README.md`).
-/

public section

namespace Papers.arxiv_2305_15107

open Matrix Polynomial

/-! ### 1. Computable Newton Trace-Power Verification -/

section ComputableNewton

/-- Dot product of two integer lists, padded with zeros on mismatch. -/
@[expose] def listDot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + listDot xs ys
  | _, _ => 0

/-- Matrix product of two `d × d` integer matrices represented as nested lists. -/
@[expose] def listMatMul (d : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  let cols := (List.range d).map fun j ↦ B.map fun row ↦ row.getD j 0
  A.map fun rowA ↦ cols.map fun colB ↦ listDot rowA colB

/-- Trace of a `d × d` integer matrix represented as a nested list. -/
@[expose] def listTrace (d : ℕ) (A : List (List ℤ)) : ℤ :=
  ((List.range d).map fun i ↦ (A.getD i []).getD i 0).sum

/-- Auxiliary tail-recursive trace-power sequence
`[tr(curr), tr(curr L), ..., tr(curr L^{k-1})]`. -/
@[expose] def listMatTracePowsAux (d : ℕ) (L curr : List (List ℤ)) : ℕ → List ℤ
  | 0 => []
  | k + 1 => listTrace d curr :: listMatTracePowsAux d L (listMatMul d curr L) k

/-- Trace-power list `[tr(L), tr(L^2), ..., tr(L^d)]` for a `d × d` nested-list matrix. -/
@[expose] def listMatTracePows (d : ℕ) (L : List (List ℤ)) : List ℤ :=
  listMatTracePowsAux d L L d

/-- Predicate checking that `L` has `d` rows each of length `d`. -/
@[expose] def listRowMatches (d : ℕ) (L : List (List ℤ)) : Bool :=
  (L.length == d) && L.all fun row ↦ row.length == d

/-- Boolean Newton trace-power check verifying reversed coefficients `crev` against traces `trs`. -/
@[expose] def newtonRecChecks (crev trs : List ℤ) : Bool :=
  (crev.getD 0 0 == 1) &&
    (List.range trs.length).all fun r0 ↦
      let r := r0 + 1
      ((r : ℤ) * crev.getD r 0 ==
        -((List.range r).map fun j ↦ crev.getD (r - (j + 1)) 0 * trs.getD j 0).sum)

/-- Boolean Newton trace-power check verifying whether `pCoeffs` are the ascending coefficients
of the characteristic polynomial of the `d × d` integer matrix `L`. -/
@[expose] def newtonCharpolyCheck (d : ℕ) (L : List (List ℤ)) (pCoeffs : List ℤ) : Bool :=
  (pCoeffs.length == d + 1) && listRowMatches d L &&
    newtonRecChecks pCoeffs.reverse (listMatTracePows d L)

/-- Matrix `(Fin d) × (Fin d)` over `ℤ` extracted from a nested `List (List ℤ)`. -/
@[expose] def listToMatrix (d : ℕ) (L : List (List ℤ)) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j ↦ (L.getD i.1 []).getD j.1 0

theorem listToMatrix_apply (d : ℕ) (L : List (List ℤ)) (i j : Fin d) :
    listToMatrix d L i j = (L.getD i.1 []).getD j.1 0 := by
  dsimp only [listToMatrix, Matrix.of_apply]

/-- Polynomial over `ℤ` built from a list of ascending coefficients. -/
noncomputable def intPolyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * intPolyOfList as

theorem intPolyOfList_nil : intPolyOfList [] = 0 := by
  dsimp only [intPolyOfList]

theorem intPolyOfList_cons (a : ℤ) (as : List ℤ) :
    intPolyOfList (a :: as) = Polynomial.C a + Polynomial.X * intPolyOfList as := by
  dsimp only [intPolyOfList]

private lemma coeff_intPolyOfList (l : List ℤ) (k : ℕ) :
    (intPolyOfList l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [intPolyOfList_nil]
  | cons a as ih =>
    rw [intPolyOfList_cons]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero k),
        Polynomial.coeff_X_mul, zero_add, ih, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

private lemma natDegree_intPolyOfList_le (l : List ℤ) (d : ℕ) (hl : l.length = d + 1) :
    (intPolyOfList l).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_intPolyOfList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
    Option.getD_none]

private lemma listDot_eq_sum (d : ℕ) (xs ys : List ℤ) (hx : xs.length = d) (hy : ys.length = d) :
    listDot xs ys = ∑ k : Fin d, xs.getD k.1 0 * ys.getD k.1 0 := by
  induction d generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [listDot]
  | succ d ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        rw [listDot, Fin.sum_univ_succ, ih xs ys (by simpa using hx) (by simpa using hy)]
        simp

/-- Characterization of `listRowMatches d L = true` as `L.length = d` and each row length `d`. -/
theorem listRowMatches_iff {d : ℕ} {L : List (List ℤ)} :
    listRowMatches d L = true ↔ L.length = d ∧ ∀ i : Fin d, (L.getD i.1 []).length = d := by
  simp only [listRowMatches, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i ↦ ?_⟩
    have hi : i.1 < L.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hall _ (List.getElem_mem hi)
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun row hrow ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    have h := hall ⟨i, by omega⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h

/-- Soundness of `listMatMul d A B` relative to matrix multiplication on `listToMatrix d`. -/
theorem listMatMul_valid {d : ℕ} {A B : List (List ℤ)}
    (hA : listRowMatches d A = true) (hB : listRowMatches d B = true) :
    listRowMatches d (listMatMul d A B) = true ∧
      listToMatrix d (listMatMul d A B) = listToMatrix d A * listToMatrix d B := by
  obtain ⟨hAlen, hArow⟩ := listRowMatches_iff.mp hA
  obtain ⟨hBlen, hBrow⟩ := listRowMatches_iff.mp hB
  have hlen : (listMatMul d A B).length = d := by simp [listMatMul, hAlen]
  have hvalid : listRowMatches d (listMatMul d A B) = true := by
    rw [listRowMatches_iff]
    refine ⟨hlen, fun i ↦ ?_⟩
    have hi : i.1 < A.length := by omega
    simp [listMatMul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine ⟨hvalid, ?_⟩
  ext i j
  have hi : i.1 < A.length := by omega
  have hj : j.1 < d := j.isLt
  rw [listToMatrix_apply, Matrix.mul_apply]
  have hrowGet : ((listMatMul d A B).getD i.1 []) =
      ((List.range d).map fun c ↦ B.map fun row ↦ row.getD c 0).map
        fun colB ↦ listDot A[i.1] colB := by
    simp [listMatMul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hrowGet]
  have hjGet :
      (((List.range d).map fun c ↦ B.map fun row ↦ row.getD c 0).map
        fun colB ↦ listDot A[i.1] colB).getD j.1 0 =
      listDot A[i.1] (B.map fun row ↦ row.getD j.1 0) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hjGet]
  have hcollen : (B.map fun row ↦ row.getD j.1 0).length = d := by simp [hBlen]
  have hirowlen : A[i.1].length = d := by
    have := hArow i
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  rw [listDot_eq_sum d _ _ hirowlen hcollen]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < B.length := by omega
  rw [listToMatrix_apply, listToMatrix_apply]
  have hAk : A[i.1].getD k.1 0 = (A.getD i.1 []).getD k.1 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hBk : (B.map fun row ↦ row.getD j.1 0).getD k.1 0 = (B.getD k.1 []).getD j.1 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [hAk, hBk]

private lemma listTrace_eq_trace {d : ℕ} (A : List (List ℤ)) :
    listTrace d A = (listToMatrix d A).trace := by
  rw [listTrace]
  change ((List.range d).map fun i ↦ (A.getD i []).getD i 0).sum =
    ∑ i : Fin d, listToMatrix d A i i
  have hsum : ∀ n : ℕ, (hn : n ≤ d) →
      ((List.range n).map fun i ↦ (A.getD i []).getD i 0).sum =
        ∑ i : Fin n, (A.getD i.1 []).getD i.1 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Fin.sum_univ_castSucc, ih (Nat.le_of_succ_le hn)]
      simp
  rw [hsum d le_rfl]
  rfl

private lemma listMatTracePowsAux_length (d : ℕ) (L curr : List (List ℤ)) (rem : ℕ) :
    (listMatTracePowsAux d L curr rem).length = rem := by
  induction rem generalizing curr with
  | zero => rfl
  | succ rem ih => simp [listMatTracePowsAux, ih]

private lemma listMatTracePowsAux_getD (d : ℕ) (L curr : List (List ℤ))
    (hL : listRowMatches d L = true) (hcurr : listRowMatches d curr = true)
    (rem t : ℕ) (ht : t < rem) :
    (listMatTracePowsAux d L curr rem).getD t 0 =
      ((listToMatrix d curr * (listToMatrix d L) ^ t)).trace := by
  induction rem generalizing curr t with
  | zero => omega
  | succ rem ih =>
    rw [listMatTracePowsAux]
    cases t with
    | zero =>
      simp [listTrace_eq_trace]
    | succ t =>
      obtain ⟨hvalid, hmul⟩ := listMatMul_valid hcurr hL
      have hsub := ih (listMatMul d curr L) hvalid t (by omega)
      rw [hmul, Matrix.mul_assoc, ← pow_succ'] at hsub
      simpa using hsub

private lemma list_range_map_sum (f : ℕ → ℤ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

theorem charpoly_eq_intPolyOfList_of_newton {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (L : List (List ℤ)) (pCoeffs : List ℤ)
    (hA : A = listToMatrix d L)
    (hchk : newtonCharpolyCheck d L pCoeffs = true) :
    A.charpoly = intPolyOfList pCoeffs := by
  subst hA
  simp only [newtonCharpolyCheck, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hpLen, hL⟩, hnewton⟩
  simp only [newtonRecChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hnewton
  rcases hnewton with ⟨hhead, hrec⟩
  set P := intPolyOfList pCoeffs
  set Q := P.reflect d
  have hQ_coeff : ∀ r : ℕ, r ≤ d → Q.coeff r = pCoeffs.reverse.getD r 0 := by
    intro r hr
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le hr, coeff_intPolyOfList]
    have hrev : pCoeffs.reverse[r]? = pCoeffs[d - r]? := by
      rw [List.getElem?_reverse (by omega), hpLen, Nat.add_sub_cancel]
    simp [List.getD_eq_getElem?_getD, hrev]
  have hQ0 : Q.coeff 0 = 1 := by
    rw [hQ_coeff 0 (Nat.zero_le d)]
    exact hhead
  have hrev_len : (listMatTracePows d L).length = d :=
    listMatTracePowsAux_length d L L d
  have hcoeff : ∀ r : ℕ, (listToMatrix d L).charpolyRev.coeff r = Q.coeff r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [Matrix.coeff_charpolyRev_zero, hQ0]
      · rcases le_or_gt r d with hrd | hrd
        · have hN := Matrix.mul_coeff_charpolyRev_eq_neg_sum (listToMatrix d L) r
          have hsum :
              ∑ j ∈ Finset.range r,
                (listToMatrix d L).charpolyRev.coeff (r - (j + 1)) *
                  ((listToMatrix d L) ^ (j + 1)).trace =
              ∑ j ∈ Finset.range r,
                pCoeffs.reverse.getD (r - (j + 1)) 0 *
                  (listMatTracePows d L).getD j 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [ih (r - (j + 1)) (by omega), hQ_coeff (r - (j + 1)) (by omega)]
            have hjlt : j < d := by omega
            have htr : (listMatTracePows d L).getD j 0 =
                ((listToMatrix d L) ^ (j + 1)).trace := by
              have h := listMatTracePowsAux_getD d L L hL hL d j hjlt
              rw [← pow_succ'] at h
              exact h
            rw [← htr]
          have hrec_r := hrec (r - 1) (by rw [hrev_len]; omega)
          have hrsub : (r - 1) + 1 = r := by omega
          rw [hrsub] at hrec_r
          have hlistsum := list_range_map_sum
            (fun j ↦ pCoeffs.reverse.getD (r - (j + 1)) 0 * (listMatTracePows d L).getD j 0) r
          rw [hsum, ← hlistsum, ← hrec_r, ← hQ_coeff r hrd] at hN
          have hrZ : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr0
          exact Int.eq_of_mul_eq_mul_left hrZ hN
        · have hA0 : (listToMatrix d L).charpolyRev.coeff r = 0 :=
            Matrix.coeff_charpolyRev_eq_zero _ (by simp [hrd])
          have hPdeg : P.natDegree ≤ d := natDegree_intPolyOfList_le pCoeffs d hpLen
          have hQdeg : Q.natDegree ≤ d := by
            have h := Polynomial.natDegree_reflect_le (N := d) (p := P)
            rwa [max_eq_left hPdeg] at h
          have hQ0' : Q.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hA0, hQ0']
  have hrevEq : (listToMatrix d L).charpolyRev = Q := AddMonoidAlgebra.ext (Finsupp.ext hcoeff)
  rw [Matrix.charpolyRev_eq_reflect, Fintype.card_fin] at hrevEq
  have href := congrArg (Polynomial.reflect d) hrevEq
  simpa [Q] using href

end ComputableNewton

/-! ### 2. GCD Block Splitting and Section 2–3 Properties -/

section GCDSplitting

private lemma toeplitz_charpoly_blockDiagonal' {o R : Type*} {m : o → Type*}
    [Fintype o] [DecidableEq o] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  nontriviality R
  have hrev := Matrix.charpolyRev_blockDiagonal' M
  simp_rw [Matrix.charpolyRev_eq_reflect, Fintype.card_sigma] at hrev
  have hprod :
      (∏ i : o, (M i).charpoly).reflect (∑ i : o, Fintype.card (m i)) =
        ∏ i : o, (M i).charpoly.reflect (Fintype.card (m i)) := by
    clear hrev
    have hdeg : ∀ i : o, (M i).charpoly.natDegree ≤ Fintype.card (m i) :=
      fun i ↦ (Matrix.charpoly_natDegree_eq_dim (M i)).le
    have hgen : ∀ s : Finset o,
        (∏ i ∈ s, (M i).charpoly).reflect (∑ i ∈ s, Fintype.card (m i)) =
          ∏ i ∈ s, (M i).charpoly.reflect (Fintype.card (m i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
          Polynomial.reflect_mul _ _ (hdeg a), ih]
        exact le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum fun i _ ↦ hdeg i)
    exact hgen Finset.univ
  rw [← hprod] at hrev
  have href := congrArg (Polynomial.reflect (∑ i : o, Fintype.card (m i))) hrev
  simpa using href

/-- Base-change identity `(T_n(g_{r,s}) : Matrix _ _ ℂ).charpoly =
(T_n(g_{r,s}) : Matrix _ _ ℤ).charpoly.map (algebraMap ℤ ℂ)`. -/
theorem charpoly_toeplitzG_eq_map (n r s : ℕ) :
    (toeplitzG n r s).charpoly = (toeplitzGInt n r s).charpoly.map (algebraMap ℤ ℂ) := by
  have hmap : (toeplitzGInt n r s).map (algebraMap ℤ ℂ) = toeplitzG n r s := by
    ext i j
    rw [Matrix.map_apply, toeplitzG_def, toeplitzGInt_def, Matrix.toeplitz_apply,
      Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.twoOffDiagCoeff_def]
    simp
  rw [← hmap, Matrix.charpoly_map]

private def modSplitEquiv (n d : ℕ) (hd : 0 < d) :
    (Σ k : Fin d, Fin (if k.1 < n % d then n / d + 1 else n / d)) ≃ Fin n where
  toFun p := ⟨d * p.2.1 + p.1.1, by
    rcases p with ⟨k, i⟩
    have hdivmod : d * (n / d) + n % d = n := Nat.div_add_mod n d
    have hp1 := k.isLt
    have hp2 := i.isLt
    dsimp only at hp2 ⊢
    split_ifs at hp2
    · nlinarith
    · have hi1 : i.1 + 1 ≤ n / d := hp2
      have hm : d * i.1 + d ≤ d * (n / d) := by
        calc d * i.1 + d = d * (i.1 + 1) := by ring
          _ ≤ d * (n / d) := Nat.mul_le_mul_left d hi1
      omega⟩
  invFun x :=
    ⟨⟨x.1 % d, Nat.mod_lt x.1 hd⟩,
     ⟨x.1 / d, by
      have hdivmod_x : d * (x.1 / d) + x.1 % d = x.1 := Nat.div_add_mod x.1 d
      have hdivmod_n : d * (n / d) + n % d = n := Nat.div_add_mod n d
      have hmodlt : n % d < d := Nat.mod_lt n hd
      have hxlt : x.1 < n := x.isLt
      split_ifs with hlt
      · dsimp only at hlt
        by_contra! hge
        have hm : d * (n / d) + d ≤ d * (x.1 / d) := by
          calc d * (n / d) + d = d * (n / d + 1) := by ring
            _ ≤ d * (x.1 / d) := Nat.mul_le_mul_left d hge
        omega
      · dsimp only at hlt
        by_contra! hge
        have : d * (n / d) ≤ d * (x.1 / d) := Nat.mul_le_mul_left d hge
        omega⟩⟩
  left_inv p := by
    rcases p with ⟨k, i⟩
    have hlt : k.1 < d := k.isLt
    have hmod : (d * i.1 + k.1) % d = k.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (d * i.1 + k.1) / d = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add]
    refine Sigma.ext (Fin.ext hmod) ?_
    simp [Fin.heq_ext_iff, hmod, hdiv]
  right_inv x := by
    ext
    exact Nat.div_add_mod x.1 d

private lemma charpoly_toeplitz_congr {R : Type*} [CommRing R] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c : ℤ → R) :
    (Matrix.toeplitz m₁ c).charpoly = (Matrix.toeplitz m₂ c).charpoly := by
  subst h; rfl

private theorem charpoly_toeplitz_twoOffDiag_gcd_split_ring {R : Type*} [CommRing R]
    (n d r₀ s₀ : ℕ) (hd : 0 < d) :
    (Matrix.toeplitz n (Matrix.twoOffDiagCoeff (d * r₀) (d * s₀) (R := R))).charpoly =
      (Matrix.toeplitz (n / d) (Matrix.twoOffDiagCoeff r₀ s₀ (R := R))).charpoly ^ (d - n % d) *
        (Matrix.toeplitz (n / d + 1) (Matrix.twoOffDiagCoeff r₀ s₀ (R := R))).charpoly ^
          (n % d) := by
  let e := modSplitEquiv n d hd
  let blk : ∀ k : Fin d, Matrix (Fin (if k.1 < n % d then n / d + 1 else n / d))
      (Fin (if k.1 < n % d then n / d + 1 else n / d)) R := fun k ↦
    Matrix.toeplitz (if k.1 < n % d then n / d + 1 else n / d)
      (Matrix.twoOffDiagCoeff r₀ s₀ (R := R))
  have hreidx :
      Matrix.reindex e.symm e.symm
          (Matrix.toeplitz n (Matrix.twoOffDiagCoeff (d * r₀) (d * s₀) (R := R))) =
        Matrix.blockDiagonal' blk := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.toeplitz_apply,
      Matrix.twoOffDiagCoeff_def]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Matrix.blockDiagonal'_apply_eq]
      dsimp only [blk, e, modSplitEquiv, Equiv.coe_fn_mk]
      rw [Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def]
      have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have hdiff :
          ((d * i₁.1 + k₁.1 : ℕ) : ℤ) - ((d * i₂.1 + k₁.1 : ℕ) : ℤ) =
            (d : ℤ) * ((i₁.1 : ℤ) - (i₂.1 : ℤ)) := by
        push_cast; ring
      have h1 : (((d * i₁.1 + k₁.1 : ℕ) : ℤ) - ((d * i₂.1 + k₁.1 : ℕ) : ℤ) =
            ((d * r₀ : ℕ) : ℤ)) ↔
          ((i₁.1 : ℤ) - (i₂.1 : ℤ) = (r₀ : ℤ)) := by
        rw [hdiff]; push_cast; exact mul_right_inj' hd_ne
      have h2 : (((d * i₁.1 + k₁.1 : ℕ) : ℤ) - ((d * i₂.1 + k₁.1 : ℕ) : ℤ) =
            -((d * s₀ : ℕ) : ℤ)) ↔
          ((i₁.1 : ℤ) - (i₂.1 : ℤ) = -(s₀ : ℤ)) := by
        rw [hdiff]; push_cast; rw [← mul_neg]; exact mul_right_inj' hd_ne
      exact congrArg₂ (· + ·) (ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (ite_congr (propext h2) (fun _ ↦ rfl) (fun _ ↦ rfl))
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
      have hk1 : k₁.1 < d := k₁.isLt
      have hk2 : k₂.1 < d := k₂.isLt
      have hkne : (k₁.1 : ℤ) ≠ (k₂.1 : ℤ) := fun h ↦ hk (Fin.ext (by omega))
      have h1 : (((e ⟨k₁, i₁⟩).1 : ℕ) : ℤ) - (((e ⟨k₂, i₂⟩).1 : ℕ) : ℤ) ≠
          ((d * r₀ : ℕ) : ℤ) := by
        dsimp only [e, modSplitEquiv, Equiv.coe_fn_mk]
        intro heq
        have hmod : ((d : ℤ) * ((i₁.1 : ℤ) - (i₂.1 : ℤ)) + ((k₁.1 : ℤ) - (k₂.1 : ℤ))) =
            (d : ℤ) * (r₀ : ℤ) := by
          push_cast at heq ⊢; linarith
        have hdvd : (d : ℤ) ∣ ((k₁.1 : ℤ) - (k₂.1 : ℤ)) := by
          refine ⟨(r₀ : ℤ) - ((i₁.1 : ℤ) - (i₂.1 : ℤ)), ?_⟩
          linarith
        rcases hdvd with ⟨q, hq⟩
        have hq0 : q = 0 := by nlinarith
        subst hq0; simp at hq; omega
      have h2 : (((e ⟨k₁, i₁⟩).1 : ℕ) : ℤ) - (((e ⟨k₂, i₂⟩).1 : ℕ) : ℤ) ≠
          -((d * s₀ : ℕ) : ℤ) := by
        dsimp only [e, modSplitEquiv, Equiv.coe_fn_mk]
        intro heq
        have hmod : ((d : ℤ) * ((i₁.1 : ℤ) - (i₂.1 : ℤ)) + ((k₁.1 : ℤ) - (k₂.1 : ℤ))) =
            -(d : ℤ) * (s₀ : ℤ) := by
          push_cast at heq ⊢; linarith
        have hdvd : (d : ℤ) ∣ ((k₁.1 : ℤ) - (k₂.1 : ℤ)) := by
          refine ⟨-(s₀ : ℤ) - ((i₁.1 : ℤ) - (i₂.1 : ℤ)), ?_⟩
          linarith
        rcases hdvd with ⟨q, hq⟩
        have hq0 : q = 0 := by nlinarith
        subst hq0; simp at hq; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_add]
  have hcp :
      (Matrix.toeplitz n (Matrix.twoOffDiagCoeff (d * r₀) (d * s₀) (R := R))).charpoly =
        ∏ k : Fin d, (blk k).charpoly := by
    rw [← Matrix.charpoly_reindex e.symm, hreidx, toeplitz_charpoly_blockDiagonal']
  rw [hcp]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
    (fun k : Fin d ↦ k.1 < n % d) (fun k : Fin d ↦ (blk k).charpoly)
  rw [← hsplit]
  have h1 :
      ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < n % d), (blk k).charpoly =
        (Matrix.toeplitz (n / d + 1) (Matrix.twoOffDiagCoeff r₀ s₀ (R := R))).charpoly ^
          (n % d) := by
    have hcongr :
        ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < n % d), (blk k).charpoly =
          ∏ _k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < n % d),
            (Matrix.toeplitz (n / d + 1)
              (Matrix.twoOffDiagCoeff r₀ s₀ (R := R))).charpoly := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      exact charpoly_toeplitz_congr (ite_eq_left_iff.mpr fun h ↦ absurd hk.2 h) _
    rw [hcongr, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter (fun k : Fin d ↦ k.1 < n % d)).card = n % d := by
      have hlt : n % d < d := Nat.mod_lt n hd
      have hbij :
          Finset.univ.filter (fun k : Fin d ↦ k.1 < n % d) =
            (Finset.range (n % d)).attach.image
              fun x ↦ (⟨x.1, Nat.lt_trans (Finset.mem_range.mp x.2) hlt⟩ : Fin d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        exact ⟨fun hk ↦ ⟨k.1, hk, rfl⟩, fun ⟨a, ha, haeq⟩ ↦ haeq ▸ ha⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        ext; exact Fin.mk.inj hab
    exact hcard
  have h2 :
      ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬k.1 < n % d), (blk k).charpoly =
        (Matrix.toeplitz (n / d) (Matrix.twoOffDiagCoeff r₀ s₀ (R := R))).charpoly ^
          (d - n % d) := by
    have hcongr :
        ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬k.1 < n % d), (blk k).charpoly =
          ∏ _k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬k.1 < n % d),
            (Matrix.toeplitz (n / d)
              (Matrix.twoOffDiagCoeff r₀ s₀ (R := R))).charpoly := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      exact charpoly_toeplitz_congr (ite_eq_right_iff.mpr fun h ↦ absurd h hk.2) _
    rw [hcongr, Finset.prod_const]
    congr 1
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun k : Fin d ↦ k.1 < n % d)
    have hlt : n % d < d := Nat.mod_lt n hd
    have hcard1 : (Finset.univ.filter (fun k : Fin d ↦ k.1 < n % d)).card = n % d := by
      have hbij :
          Finset.univ.filter (fun k : Fin d ↦ k.1 < n % d) =
            (Finset.range (n % d)).attach.image
              fun x ↦ (⟨x.1, Nat.lt_trans (Finset.mem_range.mp x.2) hlt⟩ : Fin d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        exact ⟨fun hk ↦ ⟨k.1, hk, rfl⟩, fun ⟨a, ha, haeq⟩ ↦ haeq ▸ ha⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; ext; exact Fin.mk.inj hab
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot
    omega
  rw [h1, h2, mul_comm]

/-- Exact GCD block-splitting theorem over `ℤ`: for `0 < d`,
`charpoly(T_n(g_{d r₀, d s₀})) = charpoly(T_{n/d}(g_{r₀, s₀}))^{d - n % d} ·
charpoly(T_{n/d + 1}(g_{r₀, s₀}))^{n % d}`. -/
theorem charpoly_toeplitzGInt_gcd_split (n d r₀ s₀ : ℕ) (hd : 0 < d) :
    (toeplitzGInt n (d * r₀) (d * s₀)).charpoly =
      (toeplitzGInt (n / d) r₀ s₀).charpoly ^ (d - n % d) *
        (toeplitzGInt (n / d + 1) r₀ s₀).charpoly ^ (n % d) := by
  simp only [toeplitzGInt_def]
  exact charpoly_toeplitz_twoOffDiag_gcd_split_ring n d r₀ s₀ hd

/-- Exact GCD block-splitting theorem over `ℂ`: for `0 < d`,
`charpoly(T_n(g_{d r₀, d s₀})) = charpoly(T_{n/d}(g_{r₀, s₀}))^{d - n % d} ·
charpoly(T_{n/d + 1}(g_{r₀, s₀}))^{n % d}`. -/
theorem charpoly_toeplitzG_gcd_split (n d r₀ s₀ : ℕ) (hd : 0 < d) :
    (toeplitzG n (d * r₀) (d * s₀)).charpoly =
      (toeplitzG (n / d) r₀ s₀).charpoly ^ (d - n % d) *
        (toeplitzG (n / d + 1) r₀ s₀).charpoly ^ (n % d) := by
  simp only [toeplitzG_def]
  exact charpoly_toeplitz_twoOffDiag_gcd_split_ring n d r₀ s₀ hd

/-- Zero-eigenvalue counts of the three panels in Figure 1 (`main.tex:208`): `n₀ = 2, 0, 2` for
`{32, 1, 2}`, `{32, 3, 5}`, `{32, 4, 6}`. -/
theorem figure1_zeroEigCounts :
    zeroEigCount 32 1 2 = 2 ∧ zeroEigCount 32 3 5 = 0 ∧ zeroEigCount 32 4 6 = 2 := by
  decide

/-- Evenness of the real-valued Shapiro–Böttcher symbol `𝔟_{r,s}(-θ) = 𝔟_{r,s}(θ)`
(Remark 4, `main.tex:562`). -/
theorem shapiroRealSymbol_neg (r s : ℕ) (θ : ℝ) :
    shapiroRealSymbol r s (-θ) = shapiroRealSymbol r s θ := by
  rw [shapiroRealSymbol_def, shapiroRealSymbol_def, mul_neg, mul_neg, Real.sin_neg, Real.sin_neg,
    Real.sin_neg]
  have h0 : (-Real.sin θ) ^ (r + s) = (-1 : ℝ) ^ (r + s) * Real.sin θ ^ (r + s) :=
    neg_pow (Real.sin θ) (r + s)
  have h1 : (-Real.sin ((r : ℝ) / ((r + s : ℕ) : ℝ) * θ)) ^ r =
      (-1 : ℝ) ^ r * Real.sin ((r : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ r :=
    neg_pow _ r
  have h2 : (-Real.sin ((s : ℝ) / ((r + s : ℕ) : ℝ) * θ)) ^ s =
      (-1 : ℝ) ^ s * Real.sin ((s : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ s :=
    neg_pow _ s
  rw [h0, h1, h2]
  have hpow : (-1 : ℝ) ^ (r + s) = (-1 : ℝ) ^ r * (-1 : ℝ) ^ s := pow_add (-1 : ℝ) r s
  have hden : (-1 : ℝ) ^ r * Real.sin ((r : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ r *
      ((-1 : ℝ) ^ s * Real.sin ((s : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ s) =
      ((-1 : ℝ) ^ r * (-1 : ℝ) ^ s) *
        (Real.sin ((r : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ r *
          Real.sin ((s : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ s) := by ring
  rw [hpow, hden, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero r (by norm_num))
    (pow_ne_zero s (by norm_num)))]

end GCDSplitting

end Papers.arxiv_2305_15107
