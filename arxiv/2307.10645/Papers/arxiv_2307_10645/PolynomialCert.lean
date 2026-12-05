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

public import Papers.arxiv_2307_10645.PolynomialIrredCert
public import TauCeti.FieldTheory.Minpoly.Primitive

import Mathlib.Topology.Algebra.Polynomial

/-!
# Sturm Real-Root Counting and Bracketed Batch Certification

Kernel-verified Sturm root counting (`sturmRootCount`), sign-change interval isolation
(`checkBracket`, `checkBracketsList`, `bracketRoot`), and degree-batch certification
(`checkDegreeBatchBool`, `batchRoots`) for Wolfdieter Lang, *Cantor's List of Real Algebraic
Numbers of Heights 1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`).

## Main declarations

- `Papers.arxiv_2307_10645.sturmRootCount`,
  `Papers.arxiv_2307_10645.sturmRootCount_eq_card_roots`:
  computable Sturm root count over `ℝ`.
- `Papers.arxiv_2307_10645.checkBracket`, `Papers.arxiv_2307_10645.checkBracketsList`,
  `Papers.arxiv_2307_10645.bracketRoot`, `Papers.arxiv_2307_10645.bracketRoot_mem_Ioo`,
  `Papers.arxiv_2307_10645.aeval_bracketRoot`,
  `Papers.arxiv_2307_10645.primitiveMinpoly_bracketRoot`,
  `Papers.arxiv_2307_10645.pairwise_lt_map_bracketRoot`,
  `Papers.arxiv_2307_10645.nodup_map_bracketRoot`,
  `Papers.arxiv_2307_10645.bracketRoot_eq_of_isRoot`,
  `Papers.arxiv_2307_10645.setOf_aeval_eq_map_bracketRoot`:
  bracketed real root isolation and uniqueness.
- `Papers.arxiv_2307_10645.checkDegreeBatchBool`,
  `Papers.arxiv_2307_10645.checkDegreeBatchBool_entry_spec`,
  `Papers.arxiv_2307_10645.batchRoots`, `Papers.arxiv_2307_10645.batchRoots_def`,
  `Papers.arxiv_2307_10645.mem_batchRoots_iff`,
  `Papers.arxiv_2307_10645.cantorRoots_of_checkDegreeBatchBool`:
  complete degree-batch certification.

## Source correspondence

- `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 1 (Remark (h)
  increasing root order) and Section 2 (Tables 1--7 and Table 9): exhaustive real root isolation
  and counting for fixed height `n` and degree `k`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10645

open Polynomial

section Helpers

private lemma list_range_map_sum_eq_finset {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe]; rfl

private lemma pairwise_imp_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) (h : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.Pairwise S := by
  induction hl with
  | nil => exact .nil
  | @cons a t ha _ ih =>
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ h a (by simp) b (List.mem_cons_of_mem a hb) (ha b hb),
      ih fun x hx y hy ↦ h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

private lemma aeval_eq_eval_map_intCast {K : Type*} [CommRing K] (P : ℤ[X]) (x : K) :
    aeval x P = (P.map (Int.castRingHom K)).eval x := by
  rw [aeval_def, algebraMap_int_eq, ← eval_map]

private lemma headD_int_eq_getElem?_getD :
    ∀ l : List ℤ, l.headD 0 = l[0]?.getD 0
  | [] | _ :: _ => rfl

end Helpers

section SturmCounting

/-- Computable Sturm count of distinct real roots of `Polynomial.intListToPoly l`. -/
def sturmRootCount (l : List ℤ) : ℕ :=
  let p := l.map Rat.ofInt
  let seq := polySturmSeq p (polyDeriv p)
  polySignVarBot seq - polySignVarTop seq

/-- Agreement of `sturmRootCount l` with the number of distinct real roots of
`(Polynomial.intListToPoly l).map (Int.castRingHom ℝ)` when `Polynomial.intListToPoly l ≠ 0`. -/
theorem sturmRootCount_eq_card_roots {l : List ℤ} (hl : intListToPoly l ≠ 0) :
    sturmRootCount l = ((intListToPoly l).map (Int.castRingHom ℝ)).roots.toFinset.card := by
  let p := l.map Rat.ofInt
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have hp_rat : ratListToPoly p = (intListToPoly l).map (Int.castRingHom ℚ) := by
    rw [show p = l.map (Int.cast : ℤ → ℚ) from rfl, intListToPoly_map_rat]
  have hp_real : (ratListToPoly p).map f = (intListToPoly l).map (Int.castRingHom ℝ) := by
    rw [hp_rat, Polynomial.map_map,
      RingHom.ext_int (f.comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
  set PR := (intListToPoly l).map (Int.castRingHom ℝ)
  have hPR0 : PR ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hl
  have hbot : polySignVarBot (polySturmSeq p (polyDeriv p)) =
      TauCeti.Sturm.signVariationsAtBot (sturmSeq PR PR.derivative) := by
    rw [polySignVarBot_eq, map_ratListToPoly_polySturmSeq, ratListToPoly_polyDeriv,
      ← TauCeti.Sturm.signVariationsAtBot_map _ f Rat.cast_strictMono, ← sturmSeq_map,
      ← derivative_map, hp_real]
  have htop : polySignVarTop (polySturmSeq p (polyDeriv p)) =
      TauCeti.Sturm.signVariationsAtTop (sturmSeq PR PR.derivative) := by
    rw [polySignVarTop_eq, map_ratListToPoly_polySturmSeq, ratListToPoly_polyDeriv,
      ← TauCeti.Sturm.signVariationsAtTop_map _ f Rat.cast_strictMono, ← sturmSeq_map,
      ← derivative_map, hp_real]
  have hsigned := TauCeti.Sturm.IsSignedRemainderSeq.sturmSeq PR (1 * PR.derivative)
  have hseed := (TauCeti.Sturm.IsTarskiSeed.mul_derivative PR 1).sturmSeq
  rw [sturmSeq_cons hPR0] at hsigned hseed
  have hsum := TauCeti.Sturm.sum_sign_univ hsigned hseed
  rw [← sturmSeq_cons hPR0, one_mul] at hsum
  simp only [eval_one, sign_one, SignType.coe_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [sturmRootCount, hbot, htop]
  exact_mod_cast (by rw [Nat.cast_sub (by omega)]; exact hsum :
    ((TauCeti.Sturm.signVariationsAtBot (PR.sturmSeq PR.derivative) -
      TauCeti.Sturm.signVariationsAtTop (PR.sturmSeq PR.derivative) : ℕ) : ℤ) =
      (PR.roots.toFinset.card : ℤ))

end SturmCounting

section BracketedRealRoots

/-- Check that `(p₁ / q, p₂ / q)` is a valid sign-change bracket for
`Polynomial.intListToPoly l`. -/
def checkBracket (l : List ℤ) (p₁ p₂ : ℤ) (q : ℕ) : Bool :=
  decide (p₁ < p₂) && decide (0 < q) && decide (homogEvalInt l p₁ q * homogEvalInt l p₂ q < 0)

/-- Unfolding characterization of `checkBracket l p₁ p₂ q = true`. -/
theorem checkBracket_eq_true_iff {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ} :
    checkBracket l p₁ p₂ q = true ↔
      (p₁ < p₂ ∧ 0 < q) ∧ homogEvalInt l p₁ q * homogEvalInt l p₂ q < 0 := by
  simp [checkBracket]

/-- Check that consecutive rational intervals `(p₁ / q, p₂ / q)` in `bs` are non-overlapping
and increasing. -/
def checkDisjointChain : List (ℤ × ℤ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (_, p₂, q) :: (p₁', p₂', q') :: rest =>
    decide (p₂ * (q' : ℤ) ≤ p₁' * (q : ℤ)) && checkDisjointChain ((p₁', p₂', q') :: rest)

/-- Check that `bs` is a complete ordered list of sign-change brackets isolating every distinct
real root of `Polynomial.intListToPoly l`. -/
def checkBracketsList (l : List ℤ) (bs : List (ℤ × ℤ × ℕ)) : Bool :=
  bs.all (fun b ↦ checkBracket l b.1 b.2.1 b.2.2) &&
    checkDisjointChain bs &&
    decide (bs.length = sturmRootCount l)

/-- If `checkBracket l p₁ p₂ q = true`, then `Polynomial.intListToPoly l` has a real root strictly
inside `(p₁ / q, p₂ / q)`. -/
theorem exists_root_of_checkBracket {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (h : checkBracket l p₁ p₂ q = true) :
    ∃ x : ℝ, (p₁ : ℝ) / q < x ∧ x < (p₂ : ℝ) / q ∧ aeval x (intListToPoly l) = 0 := by
  rcases checkBracket_eq_true_iff.mp h with ⟨⟨hp, hq⟩, hsign⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set a : ℝ := (p₁ : ℝ) / q
  set b : ℝ := (p₂ : ℝ) / q
  have hab : a < b := div_lt_div_of_pos_right (Int.cast_lt.mpr hp) hqR
  set f : ℝ → ℝ := fun x ↦ aeval x (intListToPoly l)
  have hcont : ContinuousOn f (Set.Icc a b) :=
    ((intListToPoly l).map (Int.castRingHom ℝ)).continuous.continuousOn.congr
      fun x _ ↦ by dsimp only [f]; rw [aeval_eq_eval_map_intCast]
  have he1 : ((homogEvalInt l p₁ q : ℤ) : ℝ) = (q : ℝ) ^ (l.length - 1) * f a :=
    cast_homogEvalInt (K := ℝ) l p₁ hq.ne'
  have he2 : ((homogEvalInt l p₂ q : ℤ) : ℝ) = (q : ℝ) ^ (l.length - 1) * f b :=
    cast_homogEvalInt (K := ℝ) l p₂ hq.ne'
  have hprod_neg : f a * f b < 0 := by
    have hmul : ((homogEvalInt l p₁ q * homogEvalInt l p₂ q : ℤ) : ℝ) < 0 :=
      Int.cast_lt_zero.mpr hsign
    rw [Int.cast_mul, he1, he2] at hmul
    have hpow_pos : (0 : ℝ) < ((q : ℝ) ^ (l.length - 1)) ^ 2 := pow_pos (pow_pos hqR _) 2
    have hsq : ((q : ℝ) ^ (l.length - 1) * f a) * ((q : ℝ) ^ (l.length - 1) * f b) =
        ((q : ℝ) ^ (l.length - 1)) ^ 2 * (f a * f b) := by ring
    rw [hsq] at hmul
    exact (mul_neg_iff.mp hmul).resolve_right (fun hbad ↦ not_lt.mpr hpow_pos.le hbad.1) |>.2
  have ha_ne : f a ≠ 0 := left_ne_zero_of_mul hprod_neg.ne
  have hb_ne : f b ≠ 0 := right_ne_zero_of_mul hprod_neg.ne
  have hex_icc : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases mul_neg_iff.mp hprod_neg with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hfb.le, hfa.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨hfa.le, hfb.le⟩
  rcases hex_icc with ⟨x, ⟨hax, hxb⟩, hfx⟩
  exact ⟨x, lt_of_le_of_ne hax fun hxa ↦ ha_ne (hxa ▸ hfx) |>.elim,
    lt_of_le_of_ne hxb fun hxb' ↦ hb_ne (hxb' ▸ hfx), hfx⟩

/-- Canonical real root selected inside the open interval `(p₁ / q, p₂ / q)` (with default `0` if
no root lies in the interval). -/
noncomputable def bracketRoot (l : List ℤ) (p₁ p₂ : ℤ) (q : ℕ) : ℝ :=
  @dite ℝ (∃ x : ℝ, (p₁ : ℝ) / q < x ∧ x < (p₂ : ℝ) / q ∧ aeval x (intListToPoly l) = 0)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ 0)

/-- If `checkBracket l p₁ p₂ q = true`, then `bracketRoot l p₁ p₂ q` lies in
`Set.Ioo ((p₁ : ℝ) / q) ((p₂ : ℝ) / q)`. -/
theorem bracketRoot_mem_Ioo {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ} (h : checkBracket l p₁ p₂ q = true) :
    bracketRoot l p₁ p₂ q ∈ Set.Ioo ((p₁ : ℝ) / q) ((p₂ : ℝ) / q) := by
  have hex := exists_root_of_checkBracket h; rw [bracketRoot, dite_eq_left hex]
  exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩

/-- If `checkBracket l p₁ p₂ q = true`, then `bracketRoot l p₁ p₂ q` is a root of
`Polynomial.intListToPoly l`. -/
theorem aeval_bracketRoot {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ} (h : checkBracket l p₁ p₂ q = true) :
    aeval (bracketRoot l p₁ p₂ q) (intListToPoly l) = 0 := by
  have hex := exists_root_of_checkBracket h; rw [bracketRoot, dite_eq_left hex]
  exact (Classical.choose_spec hex).2.2

/-- If `isIrredSmallBool l = true` and `checkBracket l p₁ p₂ q = true`, then the primitive minimal
polynomial of `bracketRoot l p₁ p₂ q` is `Polynomial.intListToPoly l`. -/
theorem primitiveMinpoly_bracketRoot {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hirr : isIrredSmallBool l = true) (hbr : checkBracket l p₁ p₂ q = true) :
    TauCeti.primitiveMinpoly (bracketRoot l p₁ p₂ q) = intListToPoly l := by
  have hP_irr := irreducible_intListToPoly_of_isIrredSmallBool hirr
  have hlc : 0 < l.getLastD 0 := getLastD_pos_of_isIrredSmallBool hirr
  exact TauCeti.primitiveMinpoly_eq_of_irreducible hP_irr
    (by rw [leadingCoeff_intListToPoly_of_getLastD_pos hlc]; exact hlc) (aeval_bracketRoot hbr)

private lemma pairwise_interval_le_of_checkDisjointChain :
    ∀ {bs : List (ℤ × ℤ × ℕ)},
      (∀ b ∈ bs, b.1 < b.2.1 ∧ 0 < b.2.2) → checkDisjointChain bs = true →
      bs.Pairwise (fun b₁ b₂ ↦ (b₁.2.1 : ℝ) / b₁.2.2 ≤ (b₂.1 : ℝ) / b₂.2.2)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | (p₁, p₂, q) :: (p₁', p₂', q') :: rest, hvalid, hchain => by
    simp only [checkDisjointChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
    have ih := pairwise_interval_le_of_checkDisjointChain
      (fun b hb ↦ hvalid b (List.mem_cons_of_mem _ hb)) hchain.2
    have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (hvalid (p₁, p₂, q) (by simp)).2
    have hq' : (0 : ℝ) < q' := Nat.cast_pos.mpr (hvalid (p₁', p₂', q') (by simp)).2
    have hstep : (p₂ : ℝ) / q ≤ (p₁' : ℝ) / q' := by
      rw [div_le_div_iff₀ hq hq']; exact_mod_cast hchain.1
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih⟩
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact hstep
    · have hlt' : (p₁' : ℝ) / q' < (p₂' : ℝ) / q' :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr (hvalid (p₁', p₂', q') (by simp)).1) hq'
      exact hstep.trans (hlt'.le.trans ((List.pairwise_cons.mp ih).1 b hrest))

/-- The bracketed roots of a certified list `bs` are strictly increasing (Remark (h)). -/
theorem pairwise_lt_map_bracketRoot {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)}
    (h : checkBracketsList l bs = true) :
    (bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2).Pairwise (· < ·) := by
  simp only [checkBracketsList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hall, hchain⟩, _⟩
  have hvalid : ∀ b ∈ bs, b.1 < b.2.1 ∧ 0 < b.2.2 := fun b hb ↦ by
    have hb' := hall b hb; simp only [checkBracket, Bool.and_eq_true, decide_eq_true_eq] at hb'
    exact hb'.1
  rw [List.pairwise_map]
  exact pairwise_imp_of_mem (pairwise_interval_le_of_checkDisjointChain hvalid hchain)
    fun b₁ hb₁ b₂ hb₂ hle ↦ lt_of_lt_of_le (bracketRoot_mem_Ioo (hall b₁ hb₁)).2
      (hle.trans (bracketRoot_mem_Ioo (hall b₂ hb₂)).1.le)

/-- The bracketed roots of a certified list `bs` have no duplicates. -/
theorem nodup_map_bracketRoot {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)}
    (h : checkBracketsList l bs = true) :
    (bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2).Nodup :=
  (pairwise_lt_map_bracketRoot h).imp ne_of_lt

/-- The set of real roots of `Polynomial.intListToPoly l` equals the `Finset` of bracketed roots
when `checkBracketsList l bs = true` and `Polynomial.intListToPoly l ≠ 0`. -/
theorem setOf_aeval_eq_map_bracketRoot {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)}
    (hl : intListToPoly l ≠ 0) (hbs : checkBracketsList l bs = true) :
    {x : ℝ | aeval x (intListToPoly l) = 0} =
      ((bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2).toFinset : Set ℝ) := by
  have hbs' := hbs
  simp only [checkBracketsList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbs'
  rcases hbs' with ⟨⟨hall, _⟩, hlen⟩
  set rs := bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2
  set PR := (intListToPoly l).map (Int.castRingHom ℝ)
  have hPR0 : PR ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hl
  have hsub : rs.toFinset ⊆ PR.roots.toFinset := fun x hx ↦ by
    rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨b, hb, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hPR0, IsRoot.def]
    change PR.eval (bracketRoot l b.1 b.2.1 b.2.2) = 0
    rw [← aeval_eq_eval_map_intCast]; exact aeval_bracketRoot (hall b hb)
  have heq : rs.toFinset = PR.roots.toFinset := Finset.eq_of_subset_of_card_le hsub <| by
    rw [List.toFinset_card_of_nodup (nodup_map_bracketRoot hbs), List.length_map, hlen,
      sturmRootCount_eq_card_roots hl]
  ext x
  rw [Set.mem_ofPred_eq, Finset.mem_coe, heq, Multiset.mem_toFinset, mem_roots hPR0, IsRoot.def]
  change (aeval x) (intListToPoly l) = 0 ↔ PR.eval x = 0
  rw [aeval_eq_eval_map_intCast]

/-- Any real root `x` of `Polynomial.intListToPoly l` lying inside one of the isolating intervals
`(p₁ / q, p₂ / q)` of `bs` equals `bracketRoot l p₁ p₂ q`. -/
theorem bracketRoot_eq_of_isRoot {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} {p₁ p₂ : ℤ} {q : ℕ}
    {x : ℝ} (hl : intListToPoly l ≠ 0) (hbs : checkBracketsList l bs = true)
    (hmem : (p₁, p₂, q) ∈ bs) (hroot : aeval x (intListToPoly l) = 0)
    (hx : x ∈ Set.Ioo ((p₁ : ℝ) / q) ((p₂ : ℝ) / q)) : bracketRoot l p₁ p₂ q = x := by
  have hx_mem : x ∈ ((bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2).toFinset : Set ℝ) :=
    setOf_aeval_eq_map_bracketRoot hl hbs ▸ hroot
  rcases List.mem_map.mp (List.mem_toFinset.mp hx_mem) with ⟨b', hb', rfl⟩
  have hbs' := hbs
  simp only [checkBracketsList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbs'
  rcases hbs' with ⟨⟨hall, hchain⟩, _⟩
  have hvalid : ∀ b ∈ bs, b.1 < b.2.1 ∧ 0 < b.2.2 := fun b hb ↦ by
    have hb' := hall b hb; simp only [checkBracket, Bool.and_eq_true, decide_eq_true_eq] at hb'
    exact hb'.1
  have hp := pairwise_interval_le_of_checkDisjointChain hvalid hchain
  obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb'
  have hb'_ioo := bracketRoot_mem_Ioo (hall b' hb')
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle := List.pairwise_iff_getElem.mp hp i j hi hj hij; rw [hbi, hbj] at hle
    exact absurd (by linarith [hb'_ioo.1, hx.2, hle] : (b'.1 : ℝ) / b'.2.2 < (b'.1 : ℝ) / b'.2.2)
      (lt_irrefl _)
  · rw [hbi] at hbj; cases hbj; rfl
  · have hle := List.pairwise_iff_getElem.mp hp j i hj hi hji; rw [hbi, hbj] at hle
    exact absurd (by linarith [hb'_ioo.2, hx.1, hle] : (p₁ : ℝ) / q < (p₁ : ℝ) / q) (lt_irrefl _)

end BracketedRealRoots

section DegreeBatchCert

/-- Computable `Nodup` check on a list using `BEq`. -/
def listNodupBool {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupBool xs

private lemma listNodupBool_eq_true_iff {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ l : List α, listNodupBool l = true ↔ l.Nodup
  | [] => by simp [listNodupBool]
  | x :: xs => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, listNodupBool_eq_true_iff xs, List.nodup_cons]

/-- Certifies a complete batch `batch : List (List ℤ × List (ℤ × ℤ × ℕ))` of irreducible
Cantor polynomials of height `n` and degree `k` together with isolating brackets for all their
real roots. -/
def checkDegreeBatchBool (n k : ℕ) (batch : List (List ℤ × List (ℤ × ℤ × ℕ))) : Bool :=
  let cands := (cantorLists n k).filter isIrredSmallBool
  let keys := batch.map Prod.fst
  listNodupBool keys &&
    (keys.length == cands.length) &&
    keys.all (cands.contains ·) &&
    batch.all fun (l, bs) ↦
      if bs.isEmpty then sturmRootCount l == 0 else checkBracketsList l bs

/-- All bracketed real roots extracted from a batch of `(l, bs)` pairs. -/
noncomputable def batchRoots (batch : List (List ℤ × List (ℤ × ℤ × ℕ))) : List ℝ :=
  batch.flatMap fun (l, bs) ↦ bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2

/-- Unfolding lemma for `batchRoots`. -/
theorem batchRoots_def (batch : List (List ℤ × List (ℤ × ℤ × ℕ))) :
    batchRoots batch =
      batch.flatMap fun (l, bs) ↦ bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2 := rfl

@[simp]
theorem batchRoots_nil : batchRoots [] = [] := rfl

@[simp]
theorem batchRoots_cons (l : List ℤ) (bs : List (ℤ × ℤ × ℕ))
    (rest : List (List ℤ × List (ℤ × ℤ × ℕ))) :
    batchRoots ((l, bs) :: rest) =
      (bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2) ++ batchRoots rest := rfl

/-- Membership characterization for `batchRoots`. -/
theorem mem_batchRoots_iff {batch : List (List ℤ × List (ℤ × ℤ × ℕ))} {x : ℝ} :
    x ∈ batchRoots batch ↔
      ∃ e ∈ batch, ∃ b ∈ e.2, bracketRoot e.1 b.1 b.2.1 b.2.2 = x := by
  rw [batchRoots_def, List.mem_flatMap]
  refine ⟨fun ⟨e, he, hx⟩ ↦ ?_, fun ⟨e, he, b, hb, hx⟩ ↦ ?_⟩
  · rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact ⟨e, he, b, hb, rfl⟩
  · exact ⟨e, he, List.mem_map.mpr ⟨b, hb, hx⟩⟩

/-- Extracts irreducibility, row bracket certification, and individual bracket validity for any
entry of a passing `checkDegreeBatchBool` batch. -/
theorem checkDegreeBatchBool_entry_spec {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs) :
    isIrredSmallBool l = true ∧ checkBracketsList l bs = true ∧
      checkBracket l p₁ p₂ q = true := by
  simp only [checkDegreeBatchBool, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hbatch
  have hl_cands := hbatch.1.2 l (List.mem_map.mpr ⟨(l, bs), hmem, rfl⟩)
  rw [List.mem_filter] at hl_cands
  have hchk : checkBracketsList l bs = true := by
    simpa [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hb)] using hbatch.2 (l, bs) hmem
  have hchk' := hchk
  simp only [checkBracketsList, Bool.and_eq_true, List.all_eq_true] at hchk'
  exact ⟨hl_cands.2, hchk, hchk'.1.1 (p₁, p₂, q) hb⟩

private lemma batchRoots_nodup_of_spec {n k : ℕ} {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hkeys_nodup : (batch.map Prod.fst).Nodup)
    (hkeys_sub : ∀ l ∈ batch.map Prod.fst, l ∈ (cantorLists n k).filter isIrredSmallBool)
    (hrows : ∀ e ∈ batch, (e.2 = [] ∧ sturmRootCount e.1 = 0) ∨
      (e.2 ≠ [] ∧ checkBracketsList e.1 e.2 = true)) : (batchRoots batch).Nodup := by
  rw [batchRoots, List.nodup_flatMap]
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rcases hrows e he with ⟨hbs0, _⟩ | ⟨_, hbs⟩
    · simp [hbs0]
    · exact nodup_map_bracketRoot hbs
  · refine pairwise_imp_of_mem (List.pairwise_map.mp hkeys_nodup) fun e₁ he₁ e₂ he₂ hne ↦ ?_
    dsimp only [Function.onFun]; rw [List.disjoint_left]
    intro x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨b₁, hb₁, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨b₂, hb₂, hxeq⟩
    have hbs₁ := ((hrows e₁ he₁).resolve_left fun h ↦ List.ne_nil_of_mem hb₁ h.1).2
    have hbs₂ := ((hrows e₂ he₂).resolve_left fun h ↦ List.ne_nil_of_mem hb₂ h.1).2
    simp only [checkBracketsList, Bool.and_eq_true, List.all_eq_true] at hbs₁ hbs₂
    have hc₁ := hkeys_sub e₁.1 (List.mem_map.mpr ⟨e₁, he₁, rfl⟩)
    have hc₂ := hkeys_sub e₂.1 (List.mem_map.mpr ⟨e₂, he₂, rfl⟩)
    rw [List.mem_filter] at hc₁ hc₂
    have hpoly : intListToPoly e₁.1 = intListToPoly e₂.1 := by
      rw [← primitiveMinpoly_bracketRoot hc₁.2 (hbs₁.1.1 b₁ hb₁),
        ← primitiveMinpoly_bracketRoot hc₂.2 (hbs₂.1.1 b₂ hb₂), hxeq]
    have hlen₁ := (mem_cantorLists_iff.mp hc₁.1).1; have hlen₂ := (mem_cantorLists_iff.mp hc₂.1).1
    refine hne (List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi _ ↦ ?_)
    have hc := congrArg (fun Q : ℤ[X] ↦ Q.coeff i) hpoly
    rw [coeff_intListToPoly, coeff_intListToPoly, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega)] at hc
    simpa using hc

/-- Master certification theorem for `checkDegreeBatchBool`: for `k ≤ 5`, a passing batch
certificate establishes
1. the exact `Finset` equality for all real algebraic numbers of Cantor height `n` and degree `k`
   (whose defining primitive irreducible polynomial has nonzero constant term when `k ≥ 2`),
2. duplicate-freeness (`Nodup`) of `batchRoots batch`, and
3. the exact `.ncard` equal to `(batch.map fun e ↦ e.2.length).sum`. -/
theorem cantorRoots_of_checkDegreeBatchBool {n k : ℕ} (hk : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true) :
    {x : ℝ | ∃ P : ℤ[X], P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ Irreducible P ∧
        P.natDegree = k ∧
        (∑ j ∈ Finset.range (k + 1), (P.coeff j).natAbs) + k - 1 = n ∧
        (2 ≤ k → P.coeff 0 ≠ 0) ∧ aeval x P = 0} =
      ((batchRoots batch).toFinset : Set ℝ) ∧
    (batchRoots batch).Nodup ∧
    {x : ℝ | ∃ P : ℤ[X], P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ Irreducible P ∧
        P.natDegree = k ∧
        (∑ j ∈ Finset.range (k + 1), (P.coeff j).natAbs) + k - 1 = n ∧
        (2 ≤ k → P.coeff 0 ≠ 0) ∧ aeval x P = 0}.ncard =
      (batch.map fun e ↦ e.2.length).sum := by
  let cands := (cantorLists n k).filter isIrredSmallBool
  simp only [checkDegreeBatchBool, Bool.and_eq_true, listNodupBool_eq_true_iff, beq_iff_eq,
    List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hbatch
  rcases hbatch with ⟨⟨⟨hkeys_nodup, hkeys_len⟩, hkeys_sub⟩, hrows_bool⟩
  have hcands_nodup : cands.Nodup := (nodup_cantorLists n k).filter _
  have hrows : ∀ e ∈ batch, (e.2 = [] ∧ sturmRootCount e.1 = 0) ∨
      (e.2 ≠ [] ∧ checkBracketsList e.1 e.2 = true) := fun e he ↦ by
    have hb := hrows_bool e he
    by_cases he0 : e.2 = []
    · simp only [he0, List.isEmpty_nil, ↓reduceIte, beq_iff_eq] at hb; exact Or.inl ⟨he0, hb⟩
    · simp only [List.isEmpty_eq_false_iff.mpr he0, Bool.false_eq_true, ↓reduceIte] at hb
      exact Or.inr ⟨he0, hb⟩
  have hperm : (batch.map Prod.fst).Perm cands := by
    have heq_fin : (batch.map Prod.fst).toFinset = cands.toFinset :=
      Finset.eq_of_subset_of_card_le
        (fun l hl ↦ List.mem_toFinset.mpr (hkeys_sub l (List.mem_toFinset.mp hl)))
        (by rw [List.toFinset_card_of_nodup hkeys_nodup, List.toFinset_card_of_nodup hcands_nodup,
          hkeys_len])
    exact (List.perm_ext_iff_of_nodup hkeys_nodup hcands_nodup).mpr fun l ↦ by
      simpa [List.mem_toFinset] using Finset.ext_iff.mp heq_fin l
  have hnodup_roots : (batchRoots batch).Nodup :=
    batchRoots_nodup_of_spec hkeys_nodup hkeys_sub hrows
  have hset_eq : {x : ℝ | ∃ P : ℤ[X], P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ Irreducible P ∧
      P.natDegree = k ∧ (∑ j ∈ Finset.range (k + 1), (P.coeff j).natAbs) + k - 1 = n ∧
      (2 ≤ k → P.coeff 0 ≠ 0) ∧ aeval x P = 0} = ((batchRoots batch).toFinset : Set ℝ) := by
    ext x
    rw [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, batchRoots, List.mem_flatMap]
    constructor
    · rintro ⟨P, hprim, hlc, hirr, hdeg, hsum, hhead, hax⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        rw [eq_C_of_natDegree_eq_zero (hdeg.trans (by omega))] at hprim hirr
        exact hirr.not_isUnit (isUnit_C.mpr (hprim (P.coeff 0) dvd_rfl))
      obtain ⟨l, ⟨hl_mem, rfl⟩, -⟩ :=
        exists_mem_cantorLists_of_cantor hprim hlc hdeg hk1 hsum hhead
      obtain ⟨hlen, hlast, _, hlhead, hgcd⟩ := mem_cantorLists_iff.mp hl_mem
      have hirr_bool : isIrredSmallBool l = true := (isIrredSmallBool_eq_true_iff hgcd hlast
        (by omega) (by omega) (fun h3 ↦ hlhead (by omega))).mpr hirr
      rcases List.mem_map.mp (hperm.mem_iff.mpr (List.mem_filter.mpr ⟨hl_mem, hirr_bool⟩)) with
        ⟨⟨l', bs⟩, he_mem, rfl⟩
      have hl0 : intListToPoly l' ≠ 0 := intListToPoly_ne_zero_of_getLastD_pos hlast
      rcases hrows (l', bs) he_mem with ⟨hbs0, hst0⟩ | ⟨_, hbs⟩
      · have hcard0 : ((intListToPoly l').map (Int.castRingHom ℝ)).roots.toFinset.card = 0 := by
          rw [← sturmRootCount_eq_card_roots hl0, hst0]
        rw [Finset.card_eq_zero] at hcard0
        have hrootR : x ∈ ((intListToPoly l').map (Int.castRingHom ℝ)).roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots ((Polynomial.map_ne_zero_iff
            (RingHom.injective_int _)).mpr hl0), IsRoot.def, ← aeval_eq_eval_map_intCast]
          exact hax
        exact absurd (hcard0 ▸ hrootR) (Finset.notMem_empty _)
      · have hx_set : x ∈ ((bs.map fun b ↦ bracketRoot l' b.1 b.2.1 b.2.2).toFinset : Set ℝ) :=
          setOf_aeval_eq_map_bracketRoot hl0 hbs ▸ hax
        exact ⟨(l', bs), he_mem, List.mem_toFinset.mp (Finset.mem_coe.mp hx_set)⟩
    · rintro ⟨⟨l, bs⟩, he_mem, hx_mem⟩
      rcases List.mem_map.mp hx_mem with ⟨b, hb_mem, rfl⟩
      have hbs := ((hrows (l, bs) he_mem).resolve_left fun h ↦ List.ne_nil_of_mem hb_mem h.1).2
      have hbr : checkBracket l b.1 b.2.1 b.2.2 = true := by
        simp only [checkBracketsList, Bool.and_eq_true, List.all_eq_true] at hbs
        exact hbs.1.1 b hb_mem
      have hl_cands := hkeys_sub l (List.mem_map.mpr ⟨(l, bs), he_mem, rfl⟩)
      rw [List.mem_filter] at hl_cands
      obtain ⟨hlen, hlast, hsum, hhead, hgcd⟩ := mem_cantorLists_iff.mp hl_cands.1
      refine ⟨intListToPoly l, isPrimitive_intListToPoly_of_listGcd hgcd,
        (leadingCoeff_intListToPoly_of_getLastD_pos hlast).symm ▸ hlast,
        irreducible_intListToPoly_of_isIrredSmallBool hl_cands.2,
        by rw [natDegree_intListToPoly_of_getLastD_pos hlast, hlen, Nat.add_sub_cancel],
        ?_, fun hk2 ↦ by rw [coeff_intListToPoly, ← headD_int_eq_getElem?_getD]; exact hhead hk2,
        aeval_bracketRoot hbr⟩
      have hsum_coeff : (∑ j ∈ Finset.range (k + 1), ((intListToPoly l).coeff j).natAbs) =
          (l.map Int.natAbs).sum := by
        rw [← hlen, ← list_range_map_sum_eq_finset]
        congr 1; exact List.ext_getElem (by simp) fun j hj _ ↦ by
          simp [coeff_intListToPoly, List.getElem?_eq_getElem (by simpa using hj)]
      rwa [hsum_coeff]
  refine ⟨hset_eq, hnodup_roots, ?_⟩
  rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_roots, batchRoots,
    List.length_flatMap]
  congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; simp

end DegreeBatchCert

end Papers.arxiv_2307_10645
