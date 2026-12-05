module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.RealSturm

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Computable Candidate Generation and Small-Degree Irreducibility in `ℤ[X]`

Pure-integer candidate enumeration (`cantorLists`) and exact polynomial long-division /
irreducibility certification (`intExactDiv`, `isIrredSmallBool`) for degrees `1` to `5`, supporting
the complete certification of Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers of Heights
1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`).

## Main declarations

- `Papers.arxiv_2307_10645.listGcd`,
  `Papers.arxiv_2307_10645.isPrimitive_intListToPoly_of_listGcd`:
  GCD of absolute values of list entries and its link to `Polynomial.IsPrimitive`.
- `Papers.arxiv_2307_10645.cantorLists`, `Papers.arxiv_2307_10645.nodup_cantorLists`,
  `Papers.arxiv_2307_10645.mem_cantorLists_iff`,
  `Papers.arxiv_2307_10645.exists_mem_cantorLists_of_cantor`:
  exact deduplicated enumeration of primitive integer polynomials of degree `k` and Cantor height
  `n`.
- `Papers.arxiv_2307_10645.homogEvalInt`, `Papers.arxiv_2307_10645.cast_homogEvalInt`:
  homogenized integer evaluation of `Polynomial.intListToPoly l` at `p / q`.
- `Papers.arxiv_2307_10645.intExactDiv`, `Papers.arxiv_2307_10645.intExactDiv_eq_true_iff`,
  `Papers.arxiv_2307_10645.isIrredSmallBool`,
  `Papers.arxiv_2307_10645.irreducible_intListToPoly_of_isIrredSmallBool`,
  `Papers.arxiv_2307_10645.isIrredSmallBool_eq_true_iff`:
  pure-`ℤ` exact polynomial divisibility and irreducibility certification for degrees `1` to `5`.

## Source correspondence

- `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 1 (Eqs. (1)--(3))
  and Section 2 (Tables 1--7): primitive irreducible integer polynomials of fixed Cantor height `n`
  and degree `k ≤ 5`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10645

open Polynomial

section ListGcdAndTrim

private lemma list_range_map_sum_eq_finset {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe]; rfl

private lemma aeval_eq_eval_map_intCast {K : Type*} [CommRing K] (P : ℤ[X]) (x : K) :
    aeval x P = (P.map (Int.castRingHom K)).eval x := by
  rw [aeval_def, algebraMap_int_eq, ← eval_map]

/-- Greatest common divisor of the absolute values of all entries of an integer list. -/
def listGcd (l : List ℤ) : ℕ := l.foldr (fun a g ↦ Nat.gcd a.natAbs g) 0

@[simp]
lemma listGcd_nil : listGcd [] = 0 := rfl

@[simp]
lemma listGcd_cons (a : ℤ) (l : List ℤ) :
    listGcd (a :: l) = Nat.gcd a.natAbs (listGcd l) := rfl

private lemma listGcd_dvd_mem {l : List ℤ} {a : ℤ} (ha : a ∈ l) : listGcd l ∣ a.natAbs := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rw [listGcd_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih ht)

private lemma dvd_listGcd_iff {l : List ℤ} {d : ℕ} :
    d ∣ listGcd l ↔ ∀ a ∈ l, d ∣ a.natAbs := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [listGcd_cons, Nat.dvd_gcd_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- If `listGcd l = 1`, then `Polynomial.intListToPoly l` is primitive. -/
theorem isPrimitive_intListToPoly_of_listGcd {l : List ℤ} (h : listGcd l = 1) :
    (intListToPoly l).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have hdvd : r.natAbs ∣ listGcd l := by
    rw [dvd_listGcd_iff]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hri := hr i
    rw [coeff_intListToPoly, List.getElem?_eq_getElem hi, Option.getD_some] at hri
    exact Int.natAbs_dvd_natAbs.mpr hri
  rw [h, Nat.dvd_one] at hdvd
  exact Int.isUnit_iff_natAbs_eq.mpr hdvd

private lemma isPrimitive_intListToPoly_iff_listGcd (l : List ℤ) :
    (intListToPoly l).IsPrimitive ↔ listGcd l = 1 := by
  refine ⟨fun hp ↦ ?_, isPrimitive_intListToPoly_of_listGcd⟩
  have hC : C (listGcd l : ℤ) ∣ intListToPoly l := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_intListToPoly]
    cases hget : l[i]? with
    | none => simp
    | some a =>
      simp only [Option.getD_some]
      exact Int.natCast_dvd.mpr (listGcd_dvd_mem (List.mem_of_getElem? hget))
  simpa using Int.isUnit_iff_natAbs_eq.mp (hp (listGcd l : ℤ) hC)

private lemma getLastD_int_eq_getElem?_getD :
    ∀ l : List ℤ, l.getLastD 0 = l[l.length - 1]?.getD 0
  | [] | [_] => rfl
  | _ :: b :: t => by simpa [List.getLastD] using getLastD_int_eq_getElem?_getD (b :: t)

private lemma getLastD_int_cons_cons (a b : ℤ) (t : List ℤ) :
    (a :: b :: t).getLastD 0 = (b :: t).getLastD 0 := rfl

private lemma getLastD_int_append_singleton (p : List ℤ) (m : ℤ) :
    (p ++ [m]).getLastD 0 = m := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => simp [List.getLastD]

private lemma headD_int_eq_getElem?_getD :
    ∀ l : List ℤ, l.headD 0 = l[0]?.getD 0
  | [] | _ :: _ => rfl

/-- Strip trailing zero coefficients from a little-endian integer coefficient list. -/
def intPolyTrim : List ℤ → List ℤ
  | [] => []
  | a :: l => match intPolyTrim l with | [] => if a == 0 then [] else [a] | t => a :: t

private lemma intPolyTrim_cons (a : ℤ) (l : List ℤ) :
    intPolyTrim (a :: l) =
      match intPolyTrim l with | [] => if a == 0 then [] else [a] | t => a :: t := rfl

private lemma intListToPoly_intPolyTrim (l : List ℤ) :
    intListToPoly (intPolyTrim l) = intListToPoly l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [intPolyTrim_cons]
    cases h : intPolyTrim t with
    | nil =>
      have ht : intListToPoly t = 0 := by rw [← ih, h]; rfl
      split_ifs with ha
      · simp [ht, beq_iff_eq.mp ha]
      · simp [ht]
    | cons b u =>
      rw [intListToPoly_cons, show intListToPoly (b :: u) = intListToPoly t by rw [← h, ih],
        intListToPoly_cons]

private lemma getLastD_intPolyTrim_ne_zero {l : List ℤ} (hl : intPolyTrim l ≠ []) :
    (intPolyTrim l).getLastD 0 ≠ 0 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    rw [intPolyTrim_cons] at hl ⊢
    cases h : intPolyTrim t with
    | nil =>
      rw [h] at hl
      split_ifs at hl ⊢ with ha
      · exact (hl rfl).elim
      · simpa [beq_iff_eq] using ha
    | cons b u => simpa [h] using ih (by simp [h])

private lemma intPolyTrim_eq_nil_iff (l : List ℤ) :
    intPolyTrim l = [] ↔ intListToPoly l = 0 := by
  refine ⟨fun h ↦ by rw [← intListToPoly_intPolyTrim, h, intListToPoly_nil], fun h ↦ ?_⟩
  by_contra hne
  have hc := coeff_intListToPoly (intPolyTrim l) ((intPolyTrim l).length - 1)
  rw [intListToPoly_intPolyTrim, h, coeff_zero, ← getLastD_int_eq_getElem?_getD] at hc
  exact getLastD_intPolyTrim_ne_zero hne hc.symm

private lemma natDegree_intListToPoly_of_intPolyTrim (l : List ℤ) :
    (intListToPoly l).natDegree = (intPolyTrim l).length - 1 := by
  by_cases hl : intPolyTrim l = []
  · rw [hl, (intPolyTrim_eq_nil_iff l).mp hl]; simp
  · have := List.length_pos_iff.mpr hl
    rw [← intListToPoly_intPolyTrim l]
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [coeff_intListToPoly, List.getElem?_eq_none (by omega)]; rfl
    · rw [coeff_intListToPoly, ← getLastD_int_eq_getElem?_getD]
      exact getLastD_intPolyTrim_ne_zero hl

private lemma leadingCoeff_intListToPoly_of_intPolyTrim (l : List ℤ) :
    (intListToPoly l).leadingCoeff = (intPolyTrim l).getLastD 0 := by
  by_cases hl : intPolyTrim l = []
  · rw [hl, (intPolyTrim_eq_nil_iff l).mp hl]; simp
  · rw [leadingCoeff, natDegree_intListToPoly_of_intPolyTrim, ← intListToPoly_intPolyTrim l,
      coeff_intListToPoly, getLastD_int_eq_getElem?_getD]

private lemma intPolyTrim_intPolyTrim (l : List ℤ) :
    intPolyTrim (intPolyTrim l) = intPolyTrim l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [intPolyTrim_cons]
    cases h : intPolyTrim t with
    | nil => split_ifs with ha <;> simp [intPolyTrim, ha]
    | cons b u => rw [intPolyTrim_cons, show intPolyTrim (b :: u) = b :: u by rw [← h, ih]]

private lemma intPolyTrim_length_le : ∀ l : List ℤ, (intPolyTrim l).length ≤ l.length
  | [] => by simp [intPolyTrim]
  | a :: t => by
    have ih := intPolyTrim_length_le t
    rw [intPolyTrim_cons]
    cases h : intPolyTrim t with
    | nil => split_ifs <;> simp
    | cons b u =>
      rw [h] at ih
      simp only [List.length_cons] at ih ⊢
      omega

private lemma intPolyTrim_eq_self_of_getLastD_ne_zero :
    ∀ {l : List ℤ}, l.getLastD 0 ≠ 0 → intPolyTrim l = l
  | [], h => absurd rfl h
  | [a], h => by simp [intPolyTrim, show a ≠ 0 by simpa [List.getLastD] using h]
  | a :: b :: t, h => by
    rw [intPolyTrim_cons, intPolyTrim_eq_self_of_getLastD_ne_zero (l := b :: t)
      (by simpa [List.getLastD] using h)]

/-- If `0 < l.getLastD 0`, then `Polynomial.intListToPoly l` is nonzero. -/
theorem intListToPoly_ne_zero_of_getLastD_pos {l : List ℤ} (hl : 0 < l.getLastD 0) :
    intListToPoly l ≠ 0 := fun h0 ↦ by
  have hnil := (intPolyTrim_eq_nil_iff l).mpr h0
  rw [intPolyTrim_eq_self_of_getLastD_ne_zero hl.ne'] at hnil
  subst hnil; simp at hl

/-- If `0 < l.getLastD 0`, then `(intListToPoly l).natDegree = l.length - 1`. -/
theorem natDegree_intListToPoly_of_getLastD_pos {l : List ℤ} (hl : 0 < l.getLastD 0) :
    (intListToPoly l).natDegree = l.length - 1 := by
  rw [natDegree_intListToPoly_of_intPolyTrim, intPolyTrim_eq_self_of_getLastD_ne_zero hl.ne']

/-- If `0 < l.getLastD 0`, then `(intListToPoly l).leadingCoeff = l.getLastD 0`. -/
theorem leadingCoeff_intListToPoly_of_getLastD_pos {l : List ℤ} (hl : 0 < l.getLastD 0) :
    (intListToPoly l).leadingCoeff = l.getLastD 0 := by
  rw [leadingCoeff_intListToPoly_of_intPolyTrim, intPolyTrim_eq_self_of_getLastD_ne_zero hl.ne']

end ListGcdAndTrim

section CantorCandidates

/-- All integers of prescribed absolute value `j : ℕ`. -/
def intChoicesOfAbs : ℕ → List ℤ
  | 0 => [0]
  | j + 1 => [((j + 1 : ℕ) : ℤ), -((j + 1 : ℕ) : ℤ)]

private lemma mem_intChoicesOfAbs_iff {j : ℕ} {a : ℤ} :
    a ∈ intChoicesOfAbs j ↔ a.natAbs = j := by
  cases j with
  | zero => simp [intChoicesOfAbs]
  | succ j =>
    simp only [intChoicesOfAbs, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl) <;> omega
    · intro h
      rcases Int.natAbs_eq a with ha | ha <;> [left; right] <;> omega

private lemma nodup_intChoicesOfAbs (j : ℕ) : (intChoicesOfAbs j).Nodup := by
  cases j with
  | zero => simp [intChoicesOfAbs]
  | succ j => simp [intChoicesOfAbs]; omega

/-- All integer lists of length `len` whose entries have `natAbs` summing to `s`. -/
def signedListsWithSum : ℕ → ℕ → List (List ℤ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | len + 1, s =>
    (List.range (s + 1)).flatMap fun j ↦
      (intChoicesOfAbs j).flatMap fun a ↦
        (signedListsWithSum len (s - j)).map (a :: ·)

private lemma mem_signedListsWithSum_iff {len s : ℕ} {l : List ℤ} :
    l ∈ signedListsWithSum len s ↔ l.length = len ∧ (l.map Int.natAbs).sum = s := by
  induction len generalizing s l with
  | zero =>
    cases s with
    | zero =>
      simp only [signedListsWithSum, List.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩
    | succ s =>
      simp only [signedListsWithSum, List.not_mem_nil, false_iff, not_and]
      intro hlen; rw [List.length_eq_zero_iff.mp hlen]; simp
  | succ len ih =>
    simp only [signedListsWithSum, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff,
      List.mem_map, mem_intChoicesOfAbs_iff]
    constructor
    · rintro ⟨j, hj, a, rfl, t, ht, rfl⟩
      obtain ⟨htlen, htsum⟩ := (ih (s := s - a.natAbs) (l := t)).mp ht
      simp only [List.length_cons, htlen, List.map_cons, List.sum_cons, true_and]; omega
    · rintro ⟨hlen, hsum⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq, List.map_cons, List.sum_cons] at hlen hsum
        exact ⟨a.natAbs, by omega, a, rfl, t, (ih (s := s - a.natAbs) (l := t)).mpr
          ⟨hlen, by omega⟩, rfl⟩

private lemma nodup_signedListsWithSum (len s : ℕ) : (signedListsWithSum len s).Nodup := by
  induction len generalizing s with
  | zero => cases s <;> simp [signedListsWithSum]
  | succ len ih =>
    rw [signedListsWithSum, List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun a _ ↦ (ih (s - j)).map (fun _ _ h ↦ (List.cons.inj h).2),
        (nodup_intChoicesOfAbs j).imp fun {a₁ a₂} hne ↦ ?_⟩
      dsimp only [Function.onFun]; rw [List.disjoint_left]
      rintro _ h1 h2
      rcases List.mem_map.mp h1 with ⟨t₁, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨t₂, _, h2'⟩
      exact hne (List.cons.inj h2').1.symm
    · refine List.nodup_range.imp fun {j₁ j₂} hne ↦ ?_
      dsimp only [Function.onFun]; rw [List.disjoint_left]
      rintro l h1 h2
      rw [List.mem_flatMap] at h1 h2
      rcases h1 with ⟨a₁, ha₁, h1⟩; rcases h2 with ⟨a₂, ha₂, h2⟩
      rcases List.mem_map.mp h1 with ⟨t₁, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨t₂, _, h2'⟩
      rw [mem_intChoicesOfAbs_iff] at ha₁ ha₂
      exact hne (ha₁.symm.trans ((List.cons.inj h2').1 ▸ ha₂))

/-- Computably generates all deduplicated little-endian coefficient lists `l : List ℤ` of degree
`k` and Cantor height `n`, i.e. satisfying `l.length = k + 1`, `0 < l.getLastD 0`,
`(l.map Int.natAbs).sum + k - 1 = n`, `(2 ≤ k → l.headD 0 ≠ 0)`, and `listGcd l = 1`. -/
def cantorLists (n k : ℕ) : List (List ℤ) :=
  if k ≤ n then
    let K := n + 1 - k
    ((List.range K).flatMap fun t ↦
      let m := t + 1
      (signedListsWithSum k (K - m)).map (· ++ [(m : ℤ)])).filter fun l ↦
        (k < 2 || l.headD 0 != 0) && (listGcd l == 1)
  else []

/-- `cantorLists n k` has no duplicate lists. -/
theorem nodup_cantorLists (n k : ℕ) : (cantorLists n k).Nodup := by
  rw [cantorLists]
  split_ifs with hk
  · refine List.Nodup.filter _ ?_
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ ?_, ?_⟩
    · refine (nodup_signedListsWithSum k _).map_on fun p₁ hp₁ p₂ hp₂ h ↦ ?_
      exact (List.append_inj h ((mem_signedListsWithSum_iff.mp hp₁).1.trans
        (mem_signedListsWithSum_iff.mp hp₂).1.symm)).1
    · refine List.nodup_range.imp fun {t₁ t₂} hne ↦ ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      rintro l h1 h2
      rcases List.mem_map.mp h1 with ⟨p₁, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨p₂, _, h2'⟩
      have hlast := congrArg (fun xs : List ℤ ↦ xs.getLastD 0) h2'
      rw [getLastD_int_append_singleton, getLastD_int_append_singleton] at hlast
      exact hne (by omega)
  · exact List.nodup_nil

/-- Exact characterization of membership in `cantorLists n k`. -/
theorem mem_cantorLists_iff {n k : ℕ} {l : List ℤ} :
    l ∈ cantorLists n k ↔
      l.length = k + 1 ∧ 0 < l.getLastD 0 ∧ (l.map Int.natAbs).sum + k - 1 = n ∧
        (2 ≤ k → l.headD 0 ≠ 0) ∧ listGcd l = 1 := by
  rw [cantorLists]
  split_ifs with hk
  · simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨⟨t, ht, p, hp, rfl⟩, hhead, hgcd⟩
      obtain ⟨hplen, hpsum⟩ := mem_signedListsWithSum_iff.mp hp
      refine ⟨by simp [hplen], ?_, ?_, fun hk2 ↦ hhead.resolve_left (by omega), hgcd⟩
      · rw [getLastD_int_append_singleton]; omega
      · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero, Int.natAbs_natCast]
        rw [hpsum]; omega
    · rintro ⟨hlen, hlast, hsum, hhead, hgcd⟩
      have hlne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdrop : l = l.dropLast ++ [l.getLast hlne] := (List.dropLast_append_getLast hlne).symm
      have hlast_eq : l.getLast hlne = l.getLastD 0 := by
        rw [getLastD_int_eq_getElem?_getD, List.getLast_eq_getElem,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      set m := (l.getLastD 0).natAbs
      have hmpos : 1 ≤ m := by omega
      have hdrop_len : l.dropLast.length = k := by simp [hlen]
      have hsum_split : (l.map Int.natAbs).sum = (l.dropLast.map Int.natAbs).sum + m := by
        conv_lhs => rw [hdrop]
        simp [hlast_eq, m]
      have hm_le : m ≤ n + 1 - k := by omega
      have hm_cast : (m : ℤ) = l.getLastD 0 := Int.natAbs_of_nonneg hlast.le
      refine ⟨⟨m - 1, by omega, l.dropLast, mem_signedListsWithSum_iff.mpr ⟨hdrop_len, ?_⟩, ?_⟩,
        ?_, hgcd⟩
      · omega
      · rw [Nat.sub_add_cancel hmpos, hm_cast, ← hlast_eq]; exact hdrop.symm
      · by_cases hk2 : k < 2
        · exact Or.inl hk2
        · exact Or.inr (hhead (by omega))
  · simp only [List.not_mem_nil, false_iff, not_and]
    intro hlen hlast hsum _ _
    have hlne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : l.getLast hlne = l.getLastD 0 := by
      rw [getLastD_int_eq_getElem?_getD, List.getLast_eq_getElem,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hge1 : 1 ≤ (l.map Int.natAbs).sum := by
      rw [← List.dropLast_append_getLast hlne, List.map_append, List.sum_append, hlast_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    omega

/-- Any primitive integer polynomial of degree `k ≥ 1`, positive leading coefficient, Cantor
height `n`, and nonzero constant term when `k ≥ 2` arises from a unique list in
`cantorLists n k`. -/
theorem exists_mem_cantorLists_of_cantor {n k : ℕ} {P : ℤ[X]} (hp : P.IsPrimitive)
    (hlc : 0 < P.leadingCoeff) (hdeg : P.natDegree = k) (hk : 1 ≤ k)
    (hsum : (∑ j ∈ Finset.range (k + 1), (P.coeff j).natAbs) + k - 1 = n)
    (hhead : 2 ≤ k → P.coeff 0 ≠ 0) :
    ∃! l, l ∈ cantorLists n k ∧ P = intListToPoly l := by
  let l : List ℤ := (List.range (k + 1)).map P.coeff
  have hPeq : P = intListToPoly l := by
    ext j
    rw [coeff_intListToPoly]
    by_cases hj : j < k + 1
    · simp [l, hj]
    · have hjgt : P.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt hjgt, List.getElem?_eq_none (by simp [l]; omega)]
      rfl
  have hlen : l.length = k + 1 := by simp [l]
  have hlast : l.getLastD 0 = P.leadingCoeff := by
    rw [getLastD_int_eq_getElem?_getD, hlen, Nat.add_sub_cancel]
    simp [l, leadingCoeff, hdeg]
  have hl_sum : (l.map Int.natAbs).sum = ∑ j ∈ Finset.range (k + 1), (P.coeff j).natAbs := by
    rw [show l = (List.range (k + 1)).map P.coeff from rfl, List.map_map]
    exact list_range_map_sum_eq_finset (k + 1) fun j ↦ (P.coeff j).natAbs
  have hl_head : l.headD 0 = P.coeff 0 := by
    rw [headD_int_eq_getElem?_getD]; simp [l]
  have hl_gcd : listGcd l = 1 := (isPrimitive_intListToPoly_iff_listGcd l).mp (hPeq ▸ hp)
  have hl_mem : l ∈ cantorLists n k := by
    rw [mem_cantorLists_iff]
    refine ⟨hlen, hlast ▸ hlc, ?_, fun hk2 ↦ hl_head ▸ hhead hk2, hl_gcd⟩
    rw [hl_sum, Nat.add_sub_assoc hk]
    rw [Nat.add_sub_assoc hk] at hsum
    exact hsum
  refine ⟨l, ⟨hl_mem, hPeq⟩, fun l' ⟨hl'_mem, hPeq'⟩ ↦ ?_⟩
  obtain ⟨hl'_len, -⟩ := mem_cantorLists_iff.mp hl'_mem
  refine List.ext_getElem (hl'_len.trans hlen.symm) fun j hj _ ↦ ?_
  have hc := congrArg (fun Q : ℤ[X] ↦ Q.coeff j) (hPeq'.symm.trans hPeq)
  rw [coeff_intListToPoly, coeff_intListToPoly,
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at hc
  simpa using hc

end CantorCandidates

section ExactDivAndIrred

/-- Subtract `c * q` from `r` in little-endian `List ℤ` representation (structural on `q`). -/
def subMul : List ℤ → List ℤ → ℤ → List ℤ
  | r, [], _ => r
  | [], b :: q, c => (-c * b) :: q.map (-c * ·)
  | a :: r, b :: q, c => (a - c * b) :: subMul r q c

/-- Subtract `c * X ^ shift * q` from `r` in little-endian `List ℤ` representation
(structural on `shift`). -/
def subShiftedMul (r q : List ℤ) (c : ℤ) : ℕ → List ℤ
  | 0 => subMul r q c
  | shift + 1 => match r with
    | [] => 0 :: subShiftedMul [] q c shift
    | a :: r' => a :: subShiftedMul r' q c shift

private lemma intListToPoly_map_mul (c : ℤ) (l : List ℤ) :
    intListToPoly (l.map (c * ·)) = C c * intListToPoly l := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, intListToPoly_cons, ih, map_mul]; ring

private lemma intListToPoly_subMul (r q : List ℤ) (c : ℤ) :
    intListToPoly (subMul r q c) = intListToPoly r - C c * intListToPoly q := by
  induction q generalizing r with
  | nil => simp [subMul]
  | cons b q ih =>
    cases r with
    | nil =>
      simp only [subMul, intListToPoly_cons, intListToPoly_nil, intListToPoly_map_mul,
        zero_sub, map_neg, map_mul]
      ring
    | cons a r' =>
      simp only [subMul, intListToPoly_cons, ih r', map_sub, map_mul]
      ring

private lemma intListToPoly_subShiftedMul (r q : List ℤ) (c : ℤ) (shift : ℕ) :
    intListToPoly (subShiftedMul r q c shift) =
      intListToPoly r - C c * X ^ shift * intListToPoly q := by
  induction shift generalizing r with
  | zero => simpa [subShiftedMul] using intListToPoly_subMul r q c
  | succ shift ih =>
    cases r with
    | nil =>
      simp only [subShiftedMul, intListToPoly_cons, ih [], intListToPoly_nil,
        map_zero, zero_add, zero_sub, pow_succ']
      ring
    | cons a r' =>
      simp only [subShiftedMul, intListToPoly_cons, ih r', pow_succ']
      ring

/-- Tests exact divisibility `q ∣ p` in `ℤ[X]` via pure-integer polynomial long division,
requiring `0 < q.getLastD 0`. -/
def intExactDiv (p q : List ℤ) : Bool :=
  let lq := q.getLastD 0
  if lq ≤ 0 then false
  else go q lq (p.length + 1) (intPolyTrim p)
where
  /-- Fuel-bounded exact integer long-division loop for `intExactDiv`. -/
  go (q : List ℤ) (lq : ℤ) : ℕ → List ℤ → Bool
    | 0, _ => false
    | fuel + 1, r =>
      let r' := intPolyTrim r
      if r'.isEmpty then true
      else if r'.length < q.length then false
      else
        let top := r'.getLastD 0
        if top % lq != 0 then false
        else
          let c := top / lq
          let shift := r'.length - q.length
          go q lq fuel (subShiftedMul r' q c shift)

private lemma intExactDiv_go_spec {q : List ℤ} (hq : 0 < q.getLastD 0) :
    ∀ (fuel : ℕ) (r : List ℤ), (intPolyTrim r).length < fuel →
      (intExactDiv.go q (q.getLastD 0) fuel r = true ↔ intListToPoly q ∣ intListToPoly r)
  | 0, r, hlt => by omega
  | fuel + 1, r, hlt => by
    simp only [intExactDiv.go]
    set r' := intPolyTrim r
    have hqne : q ≠ [] := fun h0 ↦ by simp [h0] at hq
    have hqpos : 0 < q.length := List.length_pos_iff.mpr hqne
    have hr_eq : intListToPoly r' = intListToPoly r := intListToPoly_intPolyTrim r
    by_cases hrem : r'.isEmpty = true
    · rw [ite_eq_left hrem]
      have hr0 : r' = [] := List.isEmpty_iff.mp hrem
      have hP0 : intListToPoly r = 0 := by rw [← hr_eq, hr0, intListToPoly_nil]
      simp [hP0]
    · rw [ite_eq_right hrem]
      have hr'ne : r' ≠ [] := fun h0 ↦ hrem (by simp [h0])
      have hr'pos : 0 < r'.length := List.length_pos_iff.mpr hr'ne
      have hP0 : intListToPoly r ≠ 0 := mt (intPolyTrim_eq_nil_iff r).mpr hr'ne
      have hdeg_r : (intListToPoly r).natDegree = r'.length - 1 :=
        natDegree_intListToPoly_of_intPolyTrim r
      have hdeg_q : (intListToPoly q).natDegree = q.length - 1 :=
        natDegree_intListToPoly_of_getLastD_pos hq
      by_cases hlen : r'.length < q.length
      · rw [ite_eq_left hlen]
        simp only [Bool.false_eq_true, false_iff]
        intro hdvd
        have hle := natDegree_le_of_dvd hdvd hP0
        omega
      · rw [ite_eq_right hlen]
        have hqle : q.length ≤ r'.length := Nat.le_of_not_lt hlen
        set top := r'.getLastD 0
        have htop_eq : top = (intListToPoly r).leadingCoeff :=
          (leadingCoeff_intListToPoly_of_intPolyTrim r).symm
        by_cases hmod : (top % q.getLastD 0 != 0) = true
        · rw [ite_eq_left hmod]
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨s, hs⟩
          have hlc : top = q.getLastD 0 * s.leadingCoeff := by
            rw [htop_eq, hs, leadingCoeff_mul, leadingCoeff_intListToPoly_of_getLastD_pos hq]
          rw [bne_iff_ne, ne_eq] at hmod
          exact hmod (Int.emod_eq_zero_of_dvd ⟨s.leadingCoeff, hlc⟩)
        · rw [ite_eq_right hmod]
          have hmod0 : top % q.getLastD 0 = 0 := by simpa [bne_iff_ne] using hmod
          have hc_mul : top / q.getLastD 0 * q.getLastD 0 = top :=
            Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod0)
          set c := top / q.getLastD 0
          set shift := r'.length - q.length
          set next := subShiftedMul r' q c shift
          have hnext_poly : intListToPoly next =
              intListToPoly r - C c * X ^ shift * intListToPoly q := by
            rw [intListToPoly_subShiftedMul, hr_eq]
          have hnext_coeff : ∀ k, r'.length - 1 ≤ k → (intListToPoly next).coeff k = 0 := by
            intro k hk
            rw [hnext_poly, coeff_sub, mul_comm (C c) (X ^ shift), mul_assoc, coeff_X_pow_mul']
            split_ifs with hks
            · have hk_sub : k - shift = q.length - 1 ∨ q.length ≤ k - shift := by omega
              rcases hk_sub with hkq | hkq
              · have hk_top : k = r'.length - 1 := by omega
                rw [hk_top, ← hr_eq, coeff_intListToPoly, ← getLastD_int_eq_getElem?_getD,
                  show r'.length - 1 - shift = q.length - 1 by omega, coeff_C_mul,
                  coeff_intListToPoly, ← getLastD_int_eq_getElem?_getD, hc_mul, sub_self]
              · have h1 : r'.length ≤ k := by omega
                rw [← hr_eq, coeff_intListToPoly, List.getElem?_eq_none h1, Option.getD_none,
                  coeff_C_mul, coeff_intListToPoly, List.getElem?_eq_none hkq,
                  Option.getD_none, mul_zero, sub_zero]
            · omega
          have hnext_len : (intPolyTrim next).length < fuel := by
            by_cases h0 : intPolyTrim next = []
            · rw [h0, List.length_nil]; omega
            · have hc0 : (intListToPoly next).coeff ((intPolyTrim next).length - 1) ≠ 0 := by
                rw [← intListToPoly_intPolyTrim, coeff_intListToPoly,
                  ← getLastD_int_eq_getElem?_getD]
                exact getLastD_intPolyTrim_ne_zero h0
              have hlt : (intPolyTrim next).length - 1 < r'.length - 1 :=
                by_contra fun hge ↦ hc0 (hnext_coeff _ (by omega))
              omega
          rw [intExactDiv_go_spec hq fuel next hnext_len, hnext_poly]
          exact ⟨fun hd ↦ by
              have h := dvd_add hd (dvd_mul_left (intListToPoly q) (C c * X ^ shift))
              rwa [sub_add_cancel] at h,
            fun hd ↦ dvd_sub hd (dvd_mul_left _ _)⟩

/-- Exact soundness and completeness of `intExactDiv` for divisibility in `ℤ[X]`
when `0 < q.getLastD 0`. -/
theorem intExactDiv_eq_true_iff {p q : List ℤ} (hq : 0 < q.getLastD 0) :
    intExactDiv p q = true ↔ intListToPoly q ∣ intListToPoly p := by
  rw [intExactDiv, ite_eq_right (not_le.mpr hq)]
  have hlen : (intPolyTrim (intPolyTrim p)).length < p.length + 1 := by
    rw [intPolyTrim_intPolyTrim]
    exact Nat.lt_succ_of_le (intPolyTrim_length_le p)
  simpa [intListToPoly_intPolyTrim] using intExactDiv_go_spec hq (p.length + 1) (intPolyTrim p) hlen

/-- Homogenized evaluation $\sum_{j=0}^{k} a_j p^j q^{k - j}$ of a coefficient list `l` at
`p / q`. -/
def homogEvalInt (l : List ℤ) (p : ℤ) (q : ℕ) : ℤ :=
  (go l p (q : ℤ)).1
where
  /-- Accumulator returning `(homogenized value, q ^ l.length)` for `homogEvalInt`. -/
  go : List ℤ → ℤ → ℤ → ℤ × ℤ
    | [], _, _ => (0, 1)
    | a :: t, p, qz =>
      let res := go t p qz
      (a * res.2 + p * res.1, qz * res.2)

@[simp]
lemma homogEvalInt_nil (p : ℤ) (q : ℕ) : homogEvalInt [] p q = 0 := rfl

private lemma homogEvalInt_go_snd (l : List ℤ) (p qz : ℤ) :
    (homogEvalInt.go l p qz).2 = qz ^ l.length := by
  induction l with
  | nil => simp [homogEvalInt.go]
  | cons a t ih => simp [homogEvalInt.go, ih, pow_succ']

@[simp]
lemma homogEvalInt_cons (a : ℤ) (t : List ℤ) (p : ℤ) (q : ℕ) :
    homogEvalInt (a :: t) p q = a * (q : ℤ) ^ t.length + p * homogEvalInt t p q := by
  simp [homogEvalInt, homogEvalInt.go, homogEvalInt_go_snd]

/-- Casting `homogEvalInt l p q` into any characteristic-zero field `K` equals
`q ^ (l.length - 1) * aeval (p / q) (intListToPoly l)` when `q ≠ 0`. -/
theorem cast_homogEvalInt {K : Type*} [Field K] [CharZero K] (l : List ℤ) (p : ℤ)
    {q : ℕ} (hq : q ≠ 0) :
    ((homogEvalInt l p q : ℤ) : K) =
      (q : K) ^ (l.length - 1) * aeval ((p : K) / q) (intListToPoly l) := by
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [homogEvalInt_cons]; push_cast; rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel, intListToPoly_cons, map_add, map_mul,
        aeval_X, map_intCast, eq_intCast]
      rw [pow_succ' (q : K) u.length, mul_add]
      field_simp [hqK]

private lemma dvd_head_mul_pow_of_homogEvalInt_eq_zero {a : ℤ} {t : List ℤ} {p : ℤ} {q : ℕ}
    (h : homogEvalInt (a :: t) p q = 0) : p ∣ a * (q : ℤ) ^ t.length := by
  rw [homogEvalInt_cons] at h
  exact ⟨-homogEvalInt t p q, by linear_combination h⟩

private lemma dvd_homogEvalInt_sub_getLast_mul_pow :
    ∀ {l : List ℤ}, l ≠ [] → ∀ (p : ℤ) (q : ℕ),
      (q : ℤ) ∣ homogEvalInt l p q - l.getLastD 0 * p ^ (l.length - 1)
  | [], h, _, _ => absurd rfl h
  | [a], _, p, q => by simp [List.getLastD]
  | a :: b :: t, _, p, q => by
    have ih := dvd_homogEvalInt_sub_getLast_mul_pow (l := b :: t) (List.cons_ne_nil b t) p q
    rw [homogEvalInt_cons, getLastD_int_cons_cons,
      show (a :: b :: t).length - 1 = (b :: t).length from rfl]
    have hrew : a * (q : ℤ) ^ (b :: t).length + p * homogEvalInt (b :: t) p q -
          (b :: t).getLastD 0 * p ^ (b :: t).length =
        a * ((q : ℤ) ^ t.length * q) +
          p * (homogEvalInt (b :: t) p q - (b :: t).getLastD 0 * p ^ ((b :: t).length - 1)) := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ, pow_succ']; ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right ih _)

/-- Positive divisors of `n : ℕ`. -/
def posDivisors (n : ℕ) : List ℕ :=
  ((List.range n).map (· + 1)).filter (n % · == 0)

private lemma mem_posDivisors_iff {n c : ℕ} (hn : 0 < n) :
    c ∈ posDivisors n ↔ 0 < c ∧ c ∣ n := by
  simp only [posDivisors, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨⟨k, _, hk⟩, h⟩ ↦ ⟨hk ▸ Nat.succ_pos k, Nat.dvd_of_mod_eq_zero h⟩,
    fun ⟨hc, hd⟩ ↦ ⟨⟨c - 1, by have := Nat.le_of_dvd hn hd; omega, by omega⟩,
      Nat.mod_eq_zero_of_dvd hd⟩⟩

/-- Nonzero integer divisors of `a : ℤ`. -/
def nzIntDivisors (a : ℤ) : List ℤ :=
  (posDivisors a.natAbs).flatMap fun m : ℕ ↦ [(m : ℤ), -(m : ℤ)]

private lemma mem_nzIntDivisors_iff {a d : ℤ} (ha : a ≠ 0) :
    d ∈ nzIntDivisors a ↔ d ≠ 0 ∧ d ∣ a := by
  have hna : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  rw [nzIntDivisors, List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hmem⟩
    obtain ⟨hm0, hmdvd⟩ := (mem_posDivisors_iff hna).mp hm
    rcases by simpa using hmem with rfl | rfl
    · exact ⟨by omega, Int.natCast_dvd.mpr hmdvd⟩
    · exact ⟨by omega, neg_dvd.mpr (Int.natCast_dvd.mpr hmdvd)⟩
  · rintro ⟨hd0, hddvd⟩
    refine ⟨d.natAbs, (mem_posDivisors_iff hna).mpr
      ⟨Int.natAbs_pos.mpr hd0, Int.natAbs_dvd_natAbs.mpr hddvd⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases Int.natAbs_eq d with h | h <;> [left; right] <;> omega

/-- All integers `b : ℤ` with `b.natAbs ≤ B`. -/
def intIcc (B : ℕ) : List ℤ :=
  (List.range (2 * B + 1)).map fun i : ℕ ↦ (i : ℤ) - (B : ℤ)

private lemma mem_intIcc_iff {B : ℕ} {b : ℤ} : b ∈ intIcc B ↔ b.natAbs ≤ B := by
  rw [intIcc, List.mem_map]
  refine ⟨fun ⟨i, hi, hib⟩ ↦ by have := List.mem_range.mp hi; omega,
    fun hb ↦ ⟨(b + (B : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩⟩

/-- Guard predicate for `isIrredSmallBool`: primitive, positive leading coefficient, length
`2 ≤ l.length ≤ 6`, and nonzero constant coefficient when `3 ≤ l.length`. -/
def irredGuardBool (l : List ℤ) : Bool :=
  listGcd l == 1 && decide (0 < l.getLastD 0) && decide (2 ≤ l.length) &&
    decide (l.length ≤ 6) && (decide (l.length < 3) || l.headD 0 != 0)

/-- Characterization of `irredGuardBool l = true`. -/
theorem irredGuardBool_eq_true_iff (l : List ℤ) :
    irredGuardBool l = true ↔
      listGcd l = 1 ∧ 0 < l.getLastD 0 ∧ 2 ≤ l.length ∧ l.length ≤ 6 ∧
        (3 ≤ l.length → l.headD 0 ≠ 0) := by
  simp only [irredGuardBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, fun hlen3 ↦ h5.resolve_left (by omega)⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
      if hlt : l.length < 3 then Or.inl hlt else Or.inr (h5 (by omega))⟩⟩

/-- Searches for a linear factor `c * X + d` of `Polynomial.intListToPoly l` via
`homogEvalInt l (-d) c = 0`. -/
def hasLinFactorBool (l : List ℤ) : Bool :=
  (posDivisors (l.getLastD 0).natAbs).any fun c ↦
    (nzIntDivisors (l.headD 0)).any fun d ↦ homogEvalInt l (-d) c == 0

/-- Searches for a quadratic factor `c * X ^ 2 + b * X + d` of `Polynomial.intListToPoly l`. -/
def hasQuadFactorBool (l : List ℤ) : Bool :=
  (posDivisors (l.getLastD 0).natAbs).any fun c ↦
    (nzIntDivisors (l.headD 0)).any fun d ↦
      (intIcc (l.sum.natAbs + c + d.natAbs)).any fun b ↦
        let s := (c : ℤ) + b + d
        s != 0 && l.sum % s == 0 && intExactDiv l [d, b, (c : ℤ)]

/-- Computable irreducibility test in `ℤ[X]` for primitive lists `l` of length `2 ≤ l.length ≤ 6`
with `0 < l.getLastD 0` and nonzero constant term when `3 ≤ l.length`. -/
def isIrredSmallBool (l : List ℤ) : Bool :=
  if !irredGuardBool l then false
  else if l.length == 2 then true
  else if hasLinFactorBool l then false
  else if l.length < 5 then true
  else !hasQuadFactorBool l

private lemma eval_one_intListToPoly (l : List ℤ) :
    (intListToPoly l).eval 1 = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [intListToPoly_cons, ih]

private lemma rat_root_of_lin_witness {l : List ℤ} {c : ℕ} {d : ℤ}
    (hc : 0 < c) (heval : homogEvalInt l (-d) c = 0) :
    IsRoot ((intListToPoly l).map (Int.castRingHom ℚ)) ((-d : ℚ) / c) := by
  rw [IsRoot, ← aeval_eq_eval_map_intCast]
  have hcast := cast_homogEvalInt (K := ℚ) l (-d) hc.ne'
  rw [heval, Int.cast_zero, Int.cast_neg] at hcast
  have hpow : (c : ℚ) ^ (l.length - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hc.ne')
  exact (mul_eq_zero.mp hcast.symm).resolve_left hpow

private lemma lin_witness_of_rat_root {l : List ℤ} (hl_ne : l ≠ []) (hhead : l.headD 0 ≠ 0)
    (hlc : 0 < l.getLastD 0) {r : ℚ}
    (hr : IsRoot ((intListToPoly l).map (Int.castRingHom ℚ)) r) :
    hasLinFactorBool l = true := by
  have hqpos : 0 < r.den := r.den_pos
  have hcast := cast_homogEvalInt (K := ℚ) l r.num hqpos.ne'
  have hev : aeval ((r.num : ℚ) / r.den) (intListToPoly l) = 0 := by
    rw [Rat.num_div_den, aeval_eq_eval_map_intCast]
    exact hr
  rw [hev, mul_zero] at hcast
  have heval0 : homogEvalInt l r.num r.den = 0 := Int.cast_eq_zero.mp hcast
  have hrnum0 : r.num ≠ 0 := by
    intro h0
    have hr0 : r = 0 := Rat.num_eq_zero.mp h0
    rw [hr0, IsRoot] at hr
    have hc0 := (coeff_zero_eq_eval_zero _).trans hr
    rw [coeff_map, coeff_intListToPoly, ← headD_int_eq_getElem?_getD] at hc0
    exact hhead (Int.cast_eq_zero.mp hc0)
  have hcop : r.num.natAbs.Coprime r.den := r.reduced
  have hdvd_head : r.num ∣ l.headD 0 := by
    cases l with
    | nil => exact (hl_ne rfl).elim
    | cons a t =>
      have hd1 := dvd_head_mul_pow_of_homogEvalInt_eq_zero heval0
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hd1
      exact Int.natAbs_dvd_natAbs.mp ((hcop.pow_right t.length).dvd_of_dvd_mul_right hd1)
  have hdvd_last : (r.den : ℤ) ∣ l.getLastD 0 := by
    have hd2 := dvd_homogEvalInt_sub_getLast_mul_pow hl_ne r.num r.den
    rw [heval0, zero_sub, dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast] at hd2
    exact Int.natCast_dvd.mpr ((hcop.symm.pow_right (l.length - 1)).dvd_of_dvd_mul_right hd2)
  rw [hasLinFactorBool, List.any_eq_true]
  refine ⟨r.den, (mem_posDivisors_iff (Int.natAbs_pos.mpr hlc.ne')).mpr
    ⟨hqpos, Int.natCast_dvd.mp hdvd_last⟩, List.any_eq_true.mpr ⟨-r.num,
      (mem_nzIntDivisors_iff hhead).mpr ⟨neg_ne_zero.mpr hrnum0, neg_dvd.mpr hdvd_head⟩, ?_⟩⟩
  simp [heval0]

/-- If `isIrredSmallBool l = true`, then `Polynomial.intListToPoly l` is irreducible in `ℤ[X]`. -/
theorem irreducible_intListToPoly_of_isIrredSmallBool {l : List ℤ}
    (h : isIrredSmallBool l = true) : Irreducible (intListToPoly l) := by
  rw [isIrredSmallBool] at h
  by_cases hguard : irredGuardBool l = true
  swap
  · simp [hguard] at h
  obtain ⟨hgcd, hlc, hlen2, hlen6, hhead_imp⟩ := (irredGuardBool_eq_true_iff l).mp hguard
  have hprim : (intListToPoly l).IsPrimitive := isPrimitive_intListToPoly_of_listGcd hgcd
  have hdeg_eq : (intListToPoly l).natDegree = l.length - 1 :=
    natDegree_intListToPoly_of_getLastD_pos hlc
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  set P := intListToPoly l
  set PQ := P.map (Int.castRingHom ℚ)
  have hPQdeg : PQ.natDegree = l.length - 1 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg_eq]
  by_cases hlen : l.length = 2
  · exact irreducible_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr (by omega))
  have hhead : l.headD 0 ≠ 0 := hhead_imp (by omega)
  have hlin_f : hasLinFactorBool l = false := by
    by_contra hlin_t
    have hlin : hasLinFactorBool l = true := Bool.eq_true_of_not_eq_false hlin_t
    simp [hguard, hlen, hlin] at h
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnoroot : ∀ r : ℚ, ¬ IsRoot PQ r := fun r hr ↦ by
    have := lin_witness_of_rat_root hlne hhead hlc hr
    rw [hlin_f] at this
    exact Bool.false_ne_true this
  by_cases hlen5 : l.length < 5
  · rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    exact fun r hr ↦ hnoroot r (isRoot_of_mem_roots hr)
  have hquad_f : hasQuadFactorBool l = false := by
    by_contra hqt
    have hqt' : hasQuadFactorBool l = true := Bool.eq_true_of_not_eq_false hqt
    simp [hguard, hlen, hlin_f, hlen5, hqt'] at h
  have hP1 : l.sum ≠ 0 := fun hs ↦ hnoroot 1 <| by
    rw [IsRoot, eval_map, ← RingHom.comp_id (Int.castRingHom ℚ)]
    change (intListToPoly l).eval₂ ((Int.castRingHom ℚ).comp (RingHom.id ℤ))
      ((Int.castRingHom ℚ) 1) = 0
    rw [← hom_eval₂]
    exact (congrArg (Int.castRingHom ℚ) ((eval_one_intListToPoly l).trans hs)).trans
      (map_zero (Int.castRingHom ℚ))
  have hPQ0 : PQ ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr
    (intListToPoly_ne_zero_of_getLastD_pos hlc)
  have hnotUnit : ¬ IsUnit PQ := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff]
  refine ⟨hnotUnit, fun A B hAB ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hPQ0)
  have hB0 : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hPQ0)
  have hAdeg : 0 < A.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hnot.1 (isUnit_iff_degree_eq_zero.mpr ((degree_eq_natDegree hA0).trans (by simp [h0])))
  have hBdeg : 0 < B.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hnot.2 (isUnit_iff_degree_eq_zero.mpr ((degree_eq_natDegree hB0).trans (by simp [h0])))
  have hsum_deg : A.natDegree + B.natDegree = PQ.natDegree := by rw [hAB, natDegree_mul hA0 hB0]
  obtain ⟨F, hFPQ, hF1, hF2⟩ : ∃ F : ℚ[X], F ∣ PQ ∧ 1 ≤ F.natDegree ∧ F.natDegree ≤ 2 := by
    by_cases hle : A.natDegree ≤ B.natDegree
    · exact ⟨A, ⟨B, hAB⟩, hAdeg, by omega⟩
    · exact ⟨B, ⟨A, by rw [hAB, mul_comm]⟩, hBdeg, by omega⟩
  have hF0 : F ≠ 0 := ne_zero_of_dvd_ne_zero hPQ0 hFPQ
  have hFdeg2 : F.natDegree = 2 := by
    by_contra hne2
    obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr (by omega : F.natDegree = 1))
    rcases hFPQ with ⟨G, hG⟩
    exact hnoroot r (by rw [IsRoot, hG, eval_mul, hr, zero_mul])
  set q₁ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) F
  obtain ⟨u, hu, huF⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) F
  have hu0 : (u : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hu
  have huQ0 : ((u : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu0
  set qp := q₁.primPart
  have hqp0 : qp ≠ 0 := primPart_ne_zero q₁
  let Q₀ : ℤ[X] := if 0 < qp.leadingCoeff then qp else -qp
  have hQ₀_prim : Q₀.IsPrimitive := by
    dsimp [Q₀]; split_ifs
    · exact isPrimitive_primPart q₁
    · exact fun r ⟨w, hw⟩ ↦ isPrimitive_primPart q₁ r ⟨-w, by linear_combination -hw⟩
  have hQ₀_lc : 0 < Q₀.leadingCoeff := by
    have hne0 : qp.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqp0
    dsimp [Q₀]; split_ifs with hpos <;> [exact hpos; (rw [leadingCoeff_neg]; omega)]
  have hq₁_map : q₁.map (Int.castRingHom ℚ) = C ((u : ℤ) : ℚ) * F := by
    rw [← algebraMap_int_eq, huF, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ ℚ ℚ[X],
      algebraMap_int_eq, eq_intCast, Polynomial.algebraMap_eq]
  have hQ₀_deg : Q₀.natDegree = 2 := by
    have hq₁_deg : q₁.natDegree = 2 := by
      rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
        hq₁_map, natDegree_C_mul huQ0, hFdeg2]
    dsimp [Q₀, qp]; split_ifs
    · rw [natDegree_primPart, hq₁_deg]
    · rw [natDegree_neg, natDegree_primPart, hq₁_deg]
  have hQ₀_dvd_P : Q₀ ∣ P := by
    have hQ₀_dvd_q₁ : Q₀ ∣ q₁ := by
      dsimp [Q₀, qp]; split_ifs <;> [exact primPart_dvd q₁; exact neg_dvd.mpr (primPart_dvd q₁)]
    have hm := Polynomial.map_dvd (Int.castRingHom ℚ) hQ₀_dvd_q₁
    rw [hq₁_map] at hm
    have hF_dvd := (isUnit_C.mpr huQ0.isUnit).dvd_mul_left.mp hm
    exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q₀ P hQ₀_prim).mpr (hF_dvd.trans hFPQ)
  obtain ⟨R, hPR⟩ := hQ₀_dvd_P
  let c := Q₀.coeff 2; let b := Q₀.coeff 1; let d := Q₀.coeff 0
  have hc_eq : c = Q₀.leadingCoeff := by dsimp only [c]; rw [leadingCoeff, hQ₀_deg]
  have hc_pos : 0 < c := hc_eq ▸ hQ₀_lc
  have hQ₀_list : Q₀ = intListToPoly [d, b, c] := by
    ext i; rw [coeff_intListToPoly]
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
  have hc_dvd : c ∣ l.getLastD 0 := by
    rw [← leadingCoeff_intListToPoly_of_getLastD_pos hlc]
    change c ∣ P.leadingCoeff; rw [hPR, leadingCoeff_mul, ← hc_eq]; exact dvd_mul_right _ _
  have hd_dvd : d ∣ l.headD 0 := by
    rw [headD_int_eq_getElem?_getD, ← coeff_intListToPoly]
    change d ∣ P.coeff 0; rw [hPR, mul_coeff_zero]; exact dvd_mul_right _ _
  have hd0 : d ≠ 0 := fun h0 ↦ hhead (by rw [h0, zero_dvd_iff] at hd_dvd; exact hd_dvd)
  have hs_dvd : c + b + d ∣ l.sum := by
    rw [← eval_one_intListToPoly]
    change c + b + d ∣ P.eval 1; rw [hPR, eval_mul]
    refine ⟨R.eval 1, ?_⟩
    congr 1; rw [hQ₀_list, eval_one_intListToPoly]; simp; ring
  have hs0 : c + b + d ≠ 0 := fun h0 ↦ hP1 (by rw [h0, zero_dvd_iff] at hs_dvd; exact hs_dvd)
  have hs_le : (c + b + d).natAbs ≤ l.sum.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hP1) (Int.natAbs_dvd_natAbs.mpr hs_dvd)
  have hdiv_true : intExactDiv l [d, b, c] = true :=
    (intExactDiv_eq_true_iff (by simpa [List.getLastD] using hc_pos)).mpr (hQ₀_list ▸ ⟨R, hPR⟩)
  have hquad_t : hasQuadFactorBool l = true := by
    rw [hasQuadFactorBool, List.any_eq_true]
    refine ⟨c.natAbs, (mem_posDivisors_iff (Int.natAbs_pos.mpr hlc.ne')).mpr
      ⟨Int.natAbs_pos.mpr hc_pos.ne', Int.natAbs_dvd_natAbs.mpr hc_dvd⟩, ?_⟩
    rw [List.any_eq_true]
    refine ⟨d, (mem_nzIntDivisors_iff hhead).mpr ⟨hd0, hd_dvd⟩, List.any_eq_true.mpr ?_⟩
    have hcc : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc_pos.le
    refine ⟨b, mem_intIcc_iff.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, hcc]
    exact ⟨⟨hs0, Int.emod_eq_zero_of_dvd hs_dvd⟩, hdiv_true⟩
  rw [hquad_f] at hquad_t
  exact Bool.false_ne_true hquad_t

/-- Any list passing `isIrredSmallBool` has positive leading coefficient `0 < l.getLastD 0`. -/
theorem getLastD_pos_of_isIrredSmallBool {l : List ℤ} (h : isIrredSmallBool l = true) :
    0 < l.getLastD 0 := by
  have hg : irredGuardBool l = true := by
    rw [isIrredSmallBool] at h; by_contra hng; simp [hng] at h
  exact ((irredGuardBool_eq_true_iff l).mp hg).2.1

/-- Exact soundness and completeness of `isIrredSmallBool` under the standing small-degree
primitive assumptions on `l`. -/
theorem isIrredSmallBool_eq_true_iff {l : List ℤ} (hgcd : listGcd l = 1) (hlc : 0 < l.getLastD 0)
    (hlen2 : 2 ≤ l.length) (hlen6 : l.length ≤ 6) (hhead : 3 ≤ l.length → l.headD 0 ≠ 0) :
    isIrredSmallBool l = true ↔ Irreducible (intListToPoly l) := by
  refine ⟨irreducible_intListToPoly_of_isIrredSmallBool, fun hirr ↦ ?_⟩
  have hguard : irredGuardBool l = true :=
    (irredGuardBool_eq_true_iff l).mpr ⟨hgcd, hlc, hlen2, hlen6, hhead⟩
  rw [isIrredSmallBool, ite_eq_right (by simp [hguard])]
  by_cases hlen : l.length = 2
  · simp [hlen]
  rw [ite_eq_right (mt beq_iff_eq.mp hlen)]
  have hprim : (intListToPoly l).IsPrimitive := isPrimitive_intListToPoly_of_listGcd hgcd
  have hirrQ : Irreducible ((intListToPoly l).map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have hdeg_eq : (intListToPoly l).natDegree = l.length - 1 :=
    natDegree_intListToPoly_of_getLastD_pos hlc
  have hdeg_ge2 : 2 ≤ ((intListToPoly l).map (Int.castRingHom ℚ)).natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg_eq]; omega
  have hno_lin : hasLinFactorBool l = false := by
    rw [Bool.eq_false_iff, ne_eq, hasLinFactorBool, List.any_eq_true]
    rintro ⟨c, hc, hds⟩
    rw [List.any_eq_true] at hds
    rcases hds with ⟨d, _, heval⟩
    have hcpos : 0 < c := ((mem_posDivisors_iff (Int.natAbs_pos.mpr hlc.ne')).mp hc).1
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (rat_root_of_lin_witness hcpos (beq_iff_eq.mp heval))
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hirrQ.ne_zero)
    rcases hirrQ.isUnit_or_isUnit hQ with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at this; exact one_ne_zero this
    · have hdegQ := natDegree_eq_zero_of_isUnit hu
      have hmul := congrArg natDegree hQ
      rw [natDegree_mul (X_sub_C_ne_zero _) hQ0, natDegree_X_sub_C, hdegQ] at hmul; omega
  rw [ite_eq_right (by simp [hno_lin])]
  by_cases hlen5 : l.length < 5
  · simp [hlen5]
  rw [ite_eq_right (by simp [hlen5])]
  have hno_quad : hasQuadFactorBool l = false := by
    rw [Bool.eq_false_iff, ne_eq, hasQuadFactorBool, List.any_eq_true]
    rintro ⟨c, hc, hds⟩
    rw [List.any_eq_true] at hds
    rcases hds with ⟨d, _, hbs⟩
    rw [List.any_eq_true] at hbs
    rcases hbs with ⟨b, _, hcond⟩
    simp only [Bool.and_eq_true] at hcond
    have hcpos : 0 < c := ((mem_posDivisors_iff (Int.natAbs_pos.mpr hlc.ne')).mp hc).1
    have hlast_q : 0 < ([d, b, (c : ℤ)] : List ℤ).getLastD 0 := by
      simpa [List.getLastD] using Int.natCast_pos.mpr hcpos
    obtain ⟨R, hR⟩ := (intExactDiv_eq_true_iff hlast_q).mp hcond.2
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hirr.ne_zero)
    have hqdeg : (intListToPoly [d, b, (c : ℤ)]).natDegree = 2 := by
      rw [natDegree_intListToPoly_of_getLastD_pos hlast_q]; rfl
    rcases hirr.isUnit_or_isUnit hR with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu; omega
    · have hdegR := natDegree_eq_zero_of_isUnit hu
      have hmul := congrArg natDegree hR
      rw [natDegree_mul (intListToPoly_ne_zero_of_getLastD_pos hlast_q) hR0,
        hqdeg, hdegR, hdeg_eq] at hmul
      omega
  simp [hno_quad]

end ExactDivAndIrred

end Papers.arxiv_2307_10645
