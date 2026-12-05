module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bouquet, Andrés R. Vindas-Meléndez,
   "Combinatorial Results on Barcode Lattices", arXiv:2312.08705,
   https://arxiv.org/abs/2312.08705, DOI: https://doi.org/10.1007/s11083-024-09670-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2312_08705.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import TauCeti.Data.List.OfFn

/-!
# Combinatorial Barcode Lattices of Pairs and Perfect Matchings

For `n : ℕ`, let `uniformTwo n : Fin n → ℕ := fun _ ↦ 2` be the uniform multiplicity tuple of
pairs (`BL(2^n)`). This module formalizes Section 6 of `main.tex`
(lines 787–833), connecting `Barcode (uniformTwo n) (uniformTwo_pos n)` with
`TauCeti.PerfectMatching (Fin (2 * n))`:

1. **Canonical bijection with perfect matchings**: `barcodeTwoEquivPerfectMatching n` maps a
   barcode `s : Barcode (uniformTwo n) (uniformTwo_pos n)` to the perfect matching pairing
   `s.fiberEmb i 0` and `s.fiberEmb i 1` via `finCongr`, and inversely assigns labels `0 .. n - 1`
   by sorting the `n` arc openers `{a : Fin (2 * n) | a < D.val a}` in increasing order, giving
   `card_barcodeTwo : Fintype.card (Barcode (uniformTwo n) (uniformTwo_pos n)) = (2 * n - 1)‼`.
2. **Permutational (`1122`-avoiding) matchings**: `IsPermutational`, the separating matching
   `permMatchingMid n` (`12⋯n 12⋯n`), `top_barcodeTwo_eq` (`12⋯n n⋯21`),
   `isPermutational_iff_mem_Icc`, the explicit bijection `iccPermMatchingMidTopEquivPerm n` with
   `Equiv.Perm (Fin n)`, and `card_Icc_permMatchingMid_top` (`= n!`).
3. **Non-nesting (`1221`-avoiding) matchings**: `IsNonNesting`, `isNonNesting_iff_mem_Iic`, the
   explicit bijection `nonNestingEquivDyckWord n` with Dyck words of semilength `n` (sending
   openers to `U` and closers to `D`, and inversely pairing the `k`-th `U` with the `k`-th `D`),
   yielding `card_Icc_bot_permMatchingMid_eq_catalan` (`= catalan n`) and
   `card_Icc_bot_permMatchingMid_eq_centralBinom_div` (`= (2 * n).choose n / (n + 1)`).
4. **Concrete witnesses (`n = 2` and `n = 3`)**: exact interval and total sizes at `n = 2`
   (`2! = 2`, `catalan 2 = 2`, total `3`) and `n = 3` (`3! = 6`, `catalan 3 = 5`, total `15`),
   together with separation witnesses.

## Main declarations

* `Papers.arxiv_2312_08705.uniformTwo`, `Papers.arxiv_2312_08705.uniformTwo_pos`,
  `Papers.arxiv_2312_08705.barcodeTwoEquivPerfectMatching`,
  `Papers.arxiv_2312_08705.card_barcodeTwo`: canonical equivalence between `BL(2^n)` and
  `TauCeti.PerfectMatching (Fin (2 * n))`.
* `Papers.arxiv_2312_08705.IsPermutational`, `Papers.arxiv_2312_08705.permMatchingMid`,
  `Papers.arxiv_2312_08705.top_barcodeTwo_eq`,
  `Papers.arxiv_2312_08705.isPermutational_iff_mem_Icc`,
  `Papers.arxiv_2312_08705.iccPermMatchingMidTopEquivPerm`,
  `Papers.arxiv_2312_08705.card_Icc_permMatchingMid_top`: permutational (`1122`-avoiding)
  matchings as `[12⋯n 12⋯n, ⊤]` and their factorial enumeration.
* `Papers.arxiv_2312_08705.IsNonNesting`,
  `Papers.arxiv_2312_08705.isNonNesting_iff_mem_Iic`,
  `Papers.arxiv_2312_08705.nonNestingEquivDyckWord`,
  `Papers.arxiv_2312_08705.card_Icc_bot_permMatchingMid_eq_catalan`,
  `Papers.arxiv_2312_08705.card_Icc_bot_permMatchingMid_eq_centralBinom_div`: non-nesting
  (`1221`-avoiding) matchings as `[⊥, 12⋯n 12⋯n]` and their Catalan enumeration.

## Source correspondence

`main.tex` (Section 6, lines 787–833):

* `lines 789–790`: `uniformTwo`, `uniformTwo_pos`, `barcodeTwoEquivPerfectMatching`,
  `card_barcodeTwo`.
* Proposition (`lines 791–805`): `IsPermutational`, `permMatchingMid`, `top_barcodeTwo_eq`,
  `isPermutational_iff_mem_Icc`.
* Corollary `\label{permutational cor}` (`lines 807–813`): `iccPermMatchingMidTopEquivPerm`,
  `card_Icc_permMatchingMid_top`.
* Proposition (`lines 815–824`): `IsNonNesting`, `isNonNesting_iff_mem_Iic`.
* Corollary `\label{nonnesting cor}` (`lines 826–832`): `nonNestingEquivDyckWord`,
  `card_Icc_bot_permMatchingMid_eq_catalan`, `card_Icc_bot_permMatchingMid_eq_centralBinom_div`.

## Formalization Notes

* `main.tex` (Section 6, line 816): the ambient lattice for the
  non-nesting interval `[1122⋯nn, 12⋯n12⋯n]` is written `\mathbf{BL}(\mathbf m)` rather than
  `\mathbf{BL}(2^n)`.
* `main.tex` (Section 6, line 823): the proof prints
  `\{(j_1, i_2) \mid j < i\}` for the inversion set of `12⋯n 12⋯n`, swapping the indices relative
  to `\{(i_1, j_2) \mid j < i\}` on line 821 (where `i_1` precedes `j_2` despite `j_2 < i_1` in the
  block order).
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2312_08705

/-! ### Uniform pair multiplicities and canonical bijection with perfect matchings -/

section UniformTwoAndMatchings

/-- Uniform multiplicity tuple `(2, …, 2)` of length `n`, giving `BL(2^n)`. -/
def uniformTwo (n : ℕ) : Fin n → ℕ := fun _ ↦ 2

/-- Every multiplicity in `uniformTwo n` is strictly positive. -/
theorem uniformTwo_pos (n : ℕ) : ∀ i : Fin n, 0 < uniformTwo n i := fun _ ↦ Nat.zero_lt_two

/-- Definitional evaluation of `uniformTwo`. -/
@[simp, grind =] theorem uniformTwo_apply (n : ℕ) (i : Fin n) : uniformTwo n i = 2 := (rfl)

/-- Every entry of `uniformTwo n` is nonzero. -/
instance instNeZeroUniformTwo (n : ℕ) (i : Fin n) : NeZero (uniformTwo n i) :=
  ⟨(uniformTwo_pos n i).ne'⟩

/-- Total word length of a barcode in `BL(2^n)` is `2 * n`. -/
theorem sum_uniformTwo (n : ℕ) : ∑ i : Fin n, uniformTwo n i = 2 * n := by
  simp [uniformTwo, mul_comm]

private lemma val_one_uniformTwo {n : ℕ} {i : Fin n} : ((1 : Fin (uniformTwo n i)) : ℕ) = 1 := rfl

private lemma fin_uniformTwo_cases {n : ℕ} {i : Fin n} (j : Fin (uniformTwo n i)) :
    j = 0 ∨ j = 1 := by
  have hj : j.1 < 2 := j.isLt
  rcases Nat.eq_zero_or_pos j.1 with h0 | _
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext (by rw [val_one_uniformTwo]; omega))

private lemma zero_lt_one_uniformTwo {n : ℕ} {i : Fin n} : (0 : Fin (uniformTwo n i)) < 1 := by
  rw [Fin.lt_def, Fin.val_zero, val_one_uniformTwo]; exact Nat.zero_lt_one

private lemma fiberEmb_zero_lt_one {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n))
    (i : Fin n) : s.fiberEmb i 0 < s.fiberEmb i 1 :=
  (s.fiberEmb i).strictMono zero_lt_one_uniformTwo

private lemma fiberEmb_zero_eq_firstOcc {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n))
    (i : Fin n) : s.fiberEmb i 0 = s.firstOcc i := by
  rw [← Barcode.toPerm_symm_finSigmaFinEquiv,
    show (0 : Fin (uniformTwo n i)) = ⟨0, uniformTwo_pos n i⟩ from rfl,
    Barcode.toPerm_symm_finSigmaFinEquiv_zero]

private lemma fiberEmb_eq_zero_or_one {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n))
    {i : Fin n} {p : Fin (∑ k, uniformTwo n k)} (hp : s.word p = i) :
    p = s.fiberEmb i 0 ∨ p = s.fiberEmb i 1 := by
  have hrec := s.fiberEmb_apply_rankAt p
  have hcast : s.fiberEmb i ⟨s.rankAt p, hp ▸ s.rankAt_lt p⟩ =
      s.fiberEmb (s.word p) ⟨s.rankAt p, s.rankAt_lt p⟩ := by subst hp; rfl
  rcases fin_uniformTwo_cases (⟨s.rankAt p, hp ▸ s.rankAt_lt p⟩ : Fin (uniformTwo n i)) with
    h0 | h1
  · exact Or.inl (hrec.symm.trans (hcast.symm.trans (congrArg (s.fiberEmb i) h0)))
  · exact Or.inr (hrec.symm.trans (hcast.symm.trans (congrArg (s.fiberEmb i) h1)))

private lemma fiberEmb_eq_of_lt {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n))
    {i : Fin n} {p₀ p₁ : Fin (∑ k, uniformTwo n k)} (hlt : p₀ < p₁)
    (hp₀ : s.word p₀ = i) (hp₁ : s.word p₁ = i) :
    s.fiberEmb i 0 = p₀ ∧ s.fiberEmb i 1 = p₁ := by
  rcases fiberEmb_eq_zero_or_one s hp₀ with rfl | rfl <;>
    rcases fiberEmb_eq_zero_or_one s hp₁ with h | h
  · exact False.elim (hlt.ne h.symm)
  · exact ⟨rfl, h.symm⟩
  · exact False.elim (lt_asymm hlt (h ▸ fiberEmb_zero_lt_one s i))
  · exact False.elim (hlt.ne h.symm)

private lemma count_eq_of_pairs {n : ℕ} (w : Fin (2 * n) → Fin n) (p₀ p₁ : Fin n → Fin (2 * n))
    (hlt : ∀ i, p₀ i < p₁ i) (hiff : ∀ q i, w q = i ↔ q = p₀ i ∨ q = p₁ i) (i : Fin n) :
    (Finset.univ.filter fun p : Fin (∑ k, uniformTwo n k) ↦
      (w ∘ finCongr (sum_uniformTwo n)) p = i).card = uniformTwo n i := by
  have hcard := Finset.card_equiv (finCongr (sum_uniformTwo n))
    (s := Finset.univ.filter fun p : Fin (∑ k, uniformTwo n k) ↦
      (w ∘ finCongr (sum_uniformTwo n)) p = i)
    (t := Finset.univ.filter fun q : Fin (2 * n) ↦ w q = i) (fun p ↦ by simp)
  have hflt : (Finset.univ.filter fun q : Fin (2 * n) ↦ w q = i) = {p₀ i, p₁ i} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hiff q i]
  rw [hcard, hflt, Finset.card_pair (hlt i).ne, uniformTwo_apply]

private lemma firstOcc_strictMono_of_pairs {n : ℕ} {w : Fin (2 * n) → Fin n}
    (p₀ p₁ : Fin n → Fin (2 * n)) (hlt : ∀ i, p₀ i < p₁ i) (hmono : StrictMono p₀)
    (hiff : ∀ q i, w q = i ↔ q = p₀ i ∨ q = p₁ i) ⦃i₁ i₂ : Fin n⦄ (hi : i₁ < i₂) :
    wordFirstOcc (w ∘ finCongr (sum_uniformTwo n))
        (exists_mem_of_card_eq (uniformTwo_pos n) (count_eq_of_pairs w p₀ p₁ hlt hiff)) i₁ <
      wordFirstOcc (w ∘ finCongr (sum_uniformTwo n))
        (exists_mem_of_card_eq (uniformTwo_pos n) (count_eq_of_pairs w p₀ p₁ hlt hiff)) i₂ := by
  rw [wordFirstOcc_lt_iff]; intro p hp; rw [Function.comp_apply, hiff] at hp
  refine ⟨(finCongr (sum_uniformTwo n)).symm (p₀ i₁), Fin.lt_def.mpr ?_, by
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hiff, true_or]⟩
  have hcast : (finCongr (sum_uniformTwo n) p).1 = p.1 := rfl
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
  rcases hp with h | h
  · rw [← hcast, congrArg Fin.val h]; exact Fin.lt_def.mp (hmono hi)
  · rw [← hcast, congrArg Fin.val h]; exact Fin.lt_def.mp ((hmono hi).trans (hlt i₂))

private lemma fiberEmb_of_pairs {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n))
    {w : Fin (2 * n) → Fin n} (hw : s.word = w ∘ finCongr (sum_uniformTwo n))
    (p₀ p₁ : Fin n → Fin (2 * n)) (hlt : ∀ i, p₀ i < p₁ i)
    (hiff : ∀ q i, w q = i ↔ q = p₀ i ∨ q = p₁ i) (i : Fin n) :
    s.fiberEmb i 0 = (finCongr (sum_uniformTwo n)).symm (p₀ i) ∧
      s.fiberEmb i 1 = (finCongr (sum_uniformTwo n)).symm (p₁ i) :=
  fiberEmb_eq_of_lt s (Fin.lt_def.mpr (by
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]; exact Fin.lt_def.mp (hlt i)))
    (by rw [hw, Function.comp_apply, Equiv.apply_symm_apply, hiff]; exact Or.inl rfl)
    (by rw [hw, Function.comp_apply, Equiv.apply_symm_apply, hiff]; exact Or.inr rfl)

private lemma sigmaLex_lt_iff {n : ℕ} {p q : Σ i : Fin n, Fin (uniformTwo n i)} :
    toLex p < toLex q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | left _ _ hi => exact Or.inl hi
    | right _ _ hj => exact Or.inr ⟨rfl, Fin.lt_def.mp hj⟩
  · rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    rcases h with hi | ⟨rfl, hj⟩
    · exact Sigma.Lex.lt_def.mpr (Or.inl hi)
    · exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Fin.lt_def.mpr hj⟩)

/-- Finset of arc openers `{a : Fin (2 * n) | a < D.val a}` of a perfect matching `D`. -/
def openerFinset {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun a ↦ a < D.val a

private def closerFinset {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter fun a ↦ D.val a < a

/-- Membership in `openerFinset D` means `a < D.val a`. -/
@[simp, grind =] theorem mem_openerFinset {n : ℕ} {D : TauCeti.PerfectMatching (Fin (2 * n))}
    {a : Fin (2 * n)} : a ∈ openerFinset D ↔ a < D.val a := by simp [openerFinset]

private lemma mem_closerFinset {n : ℕ} {D : TauCeti.PerfectMatching (Fin (2 * n))}
    {a : Fin (2 * n)} : a ∈ closerFinset D ↔ D.val a < a := by simp [closerFinset]

private lemma card_openerFinset_eq_closerFinset {n : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    (openerFinset D).card = (closerFinset D).card := by
  refine Finset.card_nbij' D.val D.val (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    (fun a _ ↦ D.apply_apply a) (fun a _ ↦ D.apply_apply a)
  · rw [Finset.mem_coe, mem_closerFinset, D.apply_apply]
    exact mem_openerFinset.mp (Finset.mem_coe.mp ha)
  · rw [Finset.mem_coe, mem_openerFinset, D.apply_apply]
    exact mem_closerFinset.mp (Finset.mem_coe.mp ha)

/-- A perfect matching on `Fin (2 * n)` has exactly `n` arc openers. -/
theorem card_openerFinset {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    (openerFinset D).card = n := by
  have hdisj : Disjoint (openerFinset D) (closerFinset D) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : openerFinset D ∪ closerFinset D = Finset.univ := by
    ext a; simp only [Finset.mem_union, mem_openerFinset, mem_closerFinset, Finset.mem_univ,
      iff_true]
    exact lt_or_gt_of_ne (D.apply_ne a).symm
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, ← card_openerFinset_eq_closerFinset] at hsum
  omega

/-- Increasing enumeration of the `n` arc openers of `D : TauCeti.PerfectMatching (Fin (2 * n))`. -/
def openerEmb {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) : Fin n ↪o Fin (2 * n) :=
  (openerFinset D).orderEmbOfFin (card_openerFinset D)

/-- Every value of `openerEmb D` is an arc opener (`openerEmb D i < D.val (openerEmb D i)`). -/
theorem openerEmb_lt_apply {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) (i : Fin n) :
    openerEmb D i < D.val (openerEmb D i) :=
  mem_openerFinset.mp (Finset.orderEmbOfFin_mem (openerFinset D) (card_openerFinset D) i)

/-- Every element `a` satisfying `a < D.val a` is in the range of `openerEmb D`. -/
theorem exists_openerEmb_eq {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n)))
    {a : Fin (2 * n)} (ha : a < D.val a) : ∃ i : Fin n, openerEmb D i = a := by
  have hmem : a ∈ Set.range (openerEmb D) := by
    rw [openerEmb, Finset.range_orderEmbOfFin]; exact mem_openerFinset.mpr ha
  exact hmem

/-- Increasing order isomorphism from `Fin n` to the arc openers `openerFinset D`. -/
def openerIso {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) : Fin n ≃o openerFinset D :=
  (openerFinset D).orderIsoOfFin (card_openerFinset D)

/-- Label `Fin n` assigned to position `a : Fin (2 * n)` by sorting the arc openers of `D`. -/
def matchingLabel {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) (a : Fin (2 * n)) : Fin n :=
  (openerIso D).symm ⟨min a (D.val a), by
    rw [mem_openerFinset]
    rcases lt_or_gt_of_ne (D.apply_ne a).symm with h | h
    · rwa [min_eq_left h.le]
    · rwa [min_eq_right h.le, D.apply_apply]⟩

private lemma matchingLabel_eq_iff {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n)))
    (a : Fin (2 * n)) (i : Fin n) :
    matchingLabel D a = i ↔ a = openerEmb D i ∨ a = D.val (openerEmb D i) := by
  rw [matchingLabel, OrderIso.symm_apply_eq, Subtype.ext_iff]
  change min a (D.val a) = openerEmb D i ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases min_choice a (D.val a) with hm | hm
    · exact Or.inl (hm.symm.trans h)
    · exact Or.inr (D.apply_eq_of_apply_eq (hm.symm.trans h)).symm
  · rcases h with rfl | rfl
    · exact min_eq_left (openerEmb_lt_apply D i).le
    · rw [D.apply_apply, min_comm]; exact min_eq_left (openerEmb_lt_apply D i).le

/-- Fixed-point-free involution on `Σ i : Fin n, Fin (uniformTwo n i)` swapping `0` and `1`. -/
def pairFlipPerm (n : ℕ) : Equiv.Perm (Σ i : Fin n, Fin (uniformTwo n i)) where
  toFun p := ⟨p.1, if p.2 = 0 then 1 else 0⟩
  invFun p := ⟨p.1, if p.2 = 0 then 1 else 0⟩
  left_inv := fun ⟨_, j⟩ ↦ by
    rcases fin_uniformTwo_cases j with rfl | rfl <;> simp [zero_lt_one_uniformTwo.ne']
  right_inv := fun ⟨_, j⟩ ↦ by
    rcases fin_uniformTwo_cases j with rfl | rfl <;> simp [zero_lt_one_uniformTwo.ne']

/-- Canonical perfect matching on `Σ i : Fin n, Fin (uniformTwo n i)` pairing `(i, 0)` with
`(i, 1)`. -/
def pairFlipMatching (n : ℕ) : TauCeti.PerfectMatching (Σ i : Fin n, Fin (uniformTwo n i)) :=
  ⟨pairFlipPerm n, TauCeti.isPerfectMatching_iff.mpr ⟨fun ⟨_, j⟩ ↦ by
    rcases fin_uniformTwo_cases j with rfl | rfl <;>
      simp [pairFlipPerm, zero_lt_one_uniformTwo.ne'],
   fun ⟨_, j⟩ h ↦ by
    rcases fin_uniformTwo_cases j with rfl | rfl <;>
      simp [pairFlipPerm, zero_lt_one_uniformTwo.ne'] at h⟩⟩

/-- Equivalence from `Σ i : Fin n, Fin (uniformTwo n i)` to `Fin (2 * n)` induced by
`s.toPerm.symm` and `finCongr (sum_uniformTwo n)`. -/
def barcodePermEquiv {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n)) :
    (Σ i : Fin n, Fin (uniformTwo n i)) ≃ Fin (2 * n) :=
  (finSigmaFinEquiv (n := uniformTwo n)).trans (s.toPerm.symm.trans (finCongr (sum_uniformTwo n)))

private lemma barcodeTwoToPerfectMatching_apply_fiberEmb (n : ℕ)
    (s : Barcode (uniformTwo n) (uniformTwo_pos n)) (i : Fin n) :
    (TauCeti.PerfectMatching.congr (barcodePermEquiv s) (pairFlipMatching n)).val
        (finCongr (sum_uniformTwo n) (s.fiberEmb i 0)) =
      finCongr (sum_uniformTwo n) (s.fiberEmb i 1) ∧
    (TauCeti.PerfectMatching.congr (barcodePermEquiv s) (pairFlipMatching n)).val
        (finCongr (sum_uniformTwo n) (s.fiberEmb i 1)) =
      finCongr (sum_uniformTwo n) (s.fiberEmb i 0) := by
  have he (j : Fin (uniformTwo n i)) :
      barcodePermEquiv s ⟨i, j⟩ = finCongr (sum_uniformTwo n) (s.fiberEmb i j) := by
    simp [barcodePermEquiv]
  refine ⟨?_, ?_⟩
  · rw [← he 0, TauCeti.PerfectMatching.congr_val_apply_apply]
    have hf : (pairFlipMatching n).val ⟨i, 0⟩ = ⟨i, 1⟩ := by simp [pairFlipMatching, pairFlipPerm]
    rw [hf, he 1]
  · rw [← he 1, TauCeti.PerfectMatching.congr_val_apply_apply]
    have hf : (pairFlipMatching n).val ⟨i, 1⟩ = ⟨i, 0⟩ := by
      simp [pairFlipMatching, pairFlipPerm, zero_lt_one_uniformTwo.ne']
    rw [hf, he 0]

/-- Barcode in `BL(2^n)` obtained from a perfect matching `D` on `Fin (2 * n)` by sorting its `n`
arc openers in increasing order. -/
def perfectMatchingToBarcode (n : ℕ) (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    Barcode (uniformTwo n) (uniformTwo_pos n) where
  word := matchingLabel D ∘ finCongr (sum_uniformTwo n)
  count_eq' := by
    exact count_eq_of_pairs (matchingLabel D) (openerEmb D) (fun i ↦ D.val (openerEmb D i))
      (openerEmb_lt_apply D) (matchingLabel_eq_iff D)
  firstOcc_strictMono' := by
    exact firstOcc_strictMono_of_pairs (openerEmb D) (fun i ↦ D.val (openerEmb D i))
      (openerEmb_lt_apply D) (openerEmb D).strictMono (matchingLabel_eq_iff D)

private lemma openerEmb_barcodeTwoToPerfectMatching (n : ℕ)
    (s : Barcode (uniformTwo n) (uniformTwo_pos n)) (i : Fin n) :
    openerEmb (TauCeti.PerfectMatching.congr (barcodePermEquiv s) (pairFlipMatching n)) i =
      finCongr (sum_uniformTwo n) (s.fiberEmb i 0) := by
  let D := TauCeti.PerfectMatching.congr (barcodePermEquiv s) (pairFlipMatching n)
  let f : Fin n → Fin (2 * n) := fun k ↦ finCongr (sum_uniformTwo n) (s.fiberEmb k 0)
  have hf_mem : ∀ k, f k ∈ openerFinset D := fun k ↦ by
    rw [mem_openerFinset]; dsimp only [f, D]
    rw [(barcodeTwoToPerfectMatching_apply_fiberEmb n s k).1, Fin.lt_def, finCongr_apply,
      finCongr_apply, Fin.val_cast, Fin.val_cast]
    exact fiberEmb_zero_lt_one s k
  have hf_mono : StrictMono f := fun _ _ hi ↦ by
    dsimp only [f]; rw [Fin.lt_def, finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast,
      fiberEmb_zero_eq_firstOcc, fiberEmb_zero_eq_firstOcc]
    exact s.firstOcc_strictMono hi
  exact (congrFun (Finset.orderEmbOfFin_unique (card_openerFinset D) hf_mem hf_mono) i).symm

private lemma barcode_left_inv (n : ℕ) (s : Barcode (uniformTwo n) (uniformTwo_pos n)) :
    perfectMatchingToBarcode n
        (TauCeti.PerfectMatching.congr (barcodePermEquiv s) (pairFlipMatching n)) = s := by
  let D := TauCeti.PerfectMatching.congr (barcodePermEquiv s) (pairFlipMatching n)
  refine Barcode.ext (funext fun p ↦ ?_)
  rcases fiberEmb_eq_zero_or_one s (rfl : s.word p = s.word p) with hp | hp <;>
  · conv_lhs => rw [hp]
    change matchingLabel D (finCongr (sum_uniformTwo n) (s.fiberEmb (s.word p) _)) = s.word p
    rw [matchingLabel_eq_iff, openerEmb_barcodeTwoToPerfectMatching]
    first
    | exact Or.inl rfl
    | exact Or.inr (barcodeTwoToPerfectMatching_apply_fiberEmb n s _).1.symm

private lemma barcode_right_inv (n : ℕ) (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    TauCeti.PerfectMatching.congr (barcodePermEquiv (perfectMatchingToBarcode n D))
        (pairFlipMatching n) = D := by
  symm
  refine TauCeti.PerfectMatching.ext_of_eqOn (s := (openerFinset D : Set (Fin (2 * n))))
    (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_coe, mem_openerFinset, not_lt] at ha
    rw [Finset.mem_coe, mem_openerFinset, D.apply_apply]
    exact ha.lt_of_ne (D.apply_ne a)
  · obtain ⟨i, hi⟩ := (openerIso D).surjective ⟨a, ha⟩
    have ha_eq : a = openerEmb D i := (congrArg Subtype.val hi).symm
    rw [ha_eq]
    have hs := fiberEmb_of_pairs (perfectMatchingToBarcode n D) rfl (openerEmb D)
      (fun j ↦ D.val (openerEmb D j)) (openerEmb_lt_apply D) (matchingLabel_eq_iff D) i
    have h0 := (barcodeTwoToPerfectMatching_apply_fiberEmb n (perfectMatchingToBarcode n D) i).1
    rw [hs.1, hs.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h0
    exact h0.symm

/-- Canonical equivalence between the barcode lattice `BL(2^n)` and perfect matchings of
`Fin (2 * n)`: forward maps `s` to the matching swapping `s.fiberEmb i 0` and `s.fiberEmb i 1`
via `finCongr`, and inversely assigns labels `0 .. n - 1` by sorting the `n` arc openers
`{a | a < D.val a}` in increasing order. -/
def barcodeTwoEquivPerfectMatching (n : ℕ) :
    Barcode (uniformTwo n) (uniformTwo_pos n) ≃ TauCeti.PerfectMatching (Fin (2 * n)) where
  toFun s := TauCeti.PerfectMatching.congr (barcodePermEquiv s) (pairFlipMatching n)
  invFun := perfectMatchingToBarcode n
  left_inv := by exact barcode_left_inv n
  right_inv := by exact barcode_right_inv n

/-- Under `barcodeTwoEquivPerfectMatching n s`, `Fin.cast (sum_uniformTwo n) (s.fiberEmb i 0)`
maps to `Fin.cast (sum_uniformTwo n) (s.fiberEmb i 1)`. -/
@[simp] theorem barcodeTwoEquivPerfectMatching_apply_cast_fiberEmb_zero {n : ℕ}
    (s : Barcode (uniformTwo n) (uniformTwo_pos n)) (i : Fin n) :
    (barcodeTwoEquivPerfectMatching n s).val (Fin.cast (sum_uniformTwo n) (s.fiberEmb i 0)) =
      Fin.cast (sum_uniformTwo n) (s.fiberEmb i 1) :=
  (barcodeTwoToPerfectMatching_apply_fiberEmb n s i).1

/-- Under `barcodeTwoEquivPerfectMatching n s`, `Fin.cast (sum_uniformTwo n) (s.fiberEmb i 1)`
maps to `Fin.cast (sum_uniformTwo n) (s.fiberEmb i 0)`. -/
@[simp] theorem barcodeTwoEquivPerfectMatching_apply_cast_fiberEmb_one {n : ℕ}
    (s : Barcode (uniformTwo n) (uniformTwo_pos n)) (i : Fin n) :
    (barcodeTwoEquivPerfectMatching n s).val (Fin.cast (sum_uniformTwo n) (s.fiberEmb i 1)) =
      Fin.cast (sum_uniformTwo n) (s.fiberEmb i 0) :=
  (barcodeTwoToPerfectMatching_apply_fiberEmb n s i).2

/-- Under `barcodeTwoEquivPerfectMatching n s`, the first occurrence `s.fiberEmb i 0` maps to
the second occurrence `s.fiberEmb i 1` via `finCongr`. -/
theorem barcodeTwoEquivPerfectMatching_apply_fiberEmb_zero {n : ℕ}
    (s : Barcode (uniformTwo n) (uniformTwo_pos n)) (i : Fin n) :
    (barcodeTwoEquivPerfectMatching n s).val (finCongr (sum_uniformTwo n) (s.fiberEmb i 0)) =
      finCongr (sum_uniformTwo n) (s.fiberEmb i 1) :=
  (barcodeTwoToPerfectMatching_apply_fiberEmb n s i).1

/-- Under `barcodeTwoEquivPerfectMatching n s`, the second occurrence `s.fiberEmb i 1` maps to
the first occurrence `s.fiberEmb i 0` via `finCongr`. -/
theorem barcodeTwoEquivPerfectMatching_apply_fiberEmb_one {n : ℕ}
    (s : Barcode (uniformTwo n) (uniformTwo_pos n)) (i : Fin n) :
    (barcodeTwoEquivPerfectMatching n s).val (finCongr (sum_uniformTwo n) (s.fiberEmb i 1)) =
      finCongr (sum_uniformTwo n) (s.fiberEmb i 0) :=
  (barcodeTwoToPerfectMatching_apply_fiberEmb n s i).2

/-- The first occurrence of label `i` in `(barcodeTwoEquivPerfectMatching n).symm D` is the
`i`-th arc opener `openerEmb D i` via `(finCongr (sum_uniformTwo n)).symm`. -/
@[simp] theorem barcodeTwoEquivPerfectMatching_symm_fiberEmb_zero {n : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * n))) (i : Fin n) :
    ((barcodeTwoEquivPerfectMatching n).symm D).fiberEmb i 0 =
      (finCongr (sum_uniformTwo n)).symm (openerEmb D i) := by
  have h := openerEmb_barcodeTwoToPerfectMatching n ((barcodeTwoEquivPerfectMatching n).symm D) i
  change openerEmb (barcodeTwoEquivPerfectMatching n
    ((barcodeTwoEquivPerfectMatching n).symm D)) i = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact (Equiv.eq_symm_apply (finCongr (sum_uniformTwo n))).mpr h.symm

/-- The second occurrence of label `i` in `(barcodeTwoEquivPerfectMatching n).symm D` is the
closer `D.val (openerEmb D i)` via `(finCongr (sum_uniformTwo n)).symm`. -/
@[simp] theorem barcodeTwoEquivPerfectMatching_symm_fiberEmb_one {n : ℕ}
    (D : TauCeti.PerfectMatching (Fin (2 * n))) (i : Fin n) :
    ((barcodeTwoEquivPerfectMatching n).symm D).fiberEmb i 1 =
      (finCongr (sum_uniformTwo n)).symm (D.val (openerEmb D i)) := by
  have h := barcodeTwoEquivPerfectMatching_apply_fiberEmb_zero
    ((barcodeTwoEquivPerfectMatching n).symm D) i
  rw [Equiv.apply_symm_apply, barcodeTwoEquivPerfectMatching_symm_fiberEmb_zero,
    Equiv.apply_symm_apply] at h
  exact (Equiv.eq_symm_apply (finCongr (sum_uniformTwo n))).mpr h.symm

/-- Partner characterization for `barcodeTwoEquivPerfectMatching n s`: two positions are paired if
and only if they are distinct positions carrying the same label in `s`. -/
theorem val_barcodeTwoEquivPerfectMatching_eq_iff {n : ℕ}
    (s : Barcode (uniformTwo n) (uniformTwo_pos n)) {p q : Fin (∑ i, uniformTwo n i)} :
    (barcodeTwoEquivPerfectMatching n s).val (finCongr (sum_uniformTwo n) p) =
        finCongr (sum_uniformTwo n) q ↔ p ≠ q ∧ s.word p = s.word q := by
  rcases fiberEmb_eq_zero_or_one s (rfl : s.word p = s.word p) with hp | hp
  · conv_lhs => rw [hp, barcodeTwoEquivPerfectMatching_apply_fiberEmb_zero]
    rw [(finCongr (sum_uniformTwo n)).apply_eq_iff_eq]
    refine ⟨fun h ↦ ⟨hp ▸ h ▸ (fiberEmb_zero_lt_one s (s.word p)).ne,
        by rw [← h, s.word_fiberEmb]⟩, fun ⟨hne, hw⟩ ↦ ?_⟩
    rcases fiberEmb_eq_zero_or_one s hw.symm with hq | hq
    · exact False.elim (hne (hp.trans hq.symm))
    · exact hq.symm
  · conv_lhs => rw [hp, barcodeTwoEquivPerfectMatching_apply_fiberEmb_one]
    rw [(finCongr (sum_uniformTwo n)).apply_eq_iff_eq]
    refine ⟨fun h ↦ ⟨hp ▸ h ▸ (fiberEmb_zero_lt_one s (s.word p)).ne',
        by rw [← h, s.word_fiberEmb]⟩, fun ⟨hne, hw⟩ ↦ ?_⟩
    rcases fiberEmb_eq_zero_or_one s hw.symm with hq | hq
    · exact hq.symm
    · exact False.elim (hne (hp.trans hq.symm))

/-- Total cardinality of the barcode lattice `BL(2^n)` equals `(2 * n - 1)‼`. -/
theorem card_barcodeTwo (n : ℕ) :
    Fintype.card (Barcode (uniformTwo n) (uniformTwo_pos n)) = (2 * n - 1)‼ := by
  rw [Fintype.card_congr (barcodeTwoEquivPerfectMatching n)]
  exact TauCeti.card_perfectMatching (Fin (2 * n)) (Fintype.card_fin (2 * n))

end UniformTwoAndMatchings

/-! ### Permutational (`1122`-avoiding) matchings and factorial enumeration -/

section PermutationalMatchings

/-- A perfect matching `D` on `Fin (2 * n)` is **permutational** (`1122`-avoiding) if no two
arcs `{a, D a}` and `{b, D b}` satisfy `a < D a < b < D b`. -/
def IsPermutational {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) : Prop :=
  ¬ ∃ a b : Fin (2 * n), a < D.val a ∧ D.val a < b ∧ b < D.val b

/-- Decidability of `IsPermutational`. -/
instance instDecidableIsPermutational {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    Decidable (IsPermutational D) :=
  inferInstanceAs (Decidable (¬ ∃ a b : Fin (2 * n), a < D.val a ∧ D.val a < b ∧ b < D.val b))

/-- Definitional unfolding of `IsPermutational`. -/
theorem isPermutational_def {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    IsPermutational D = (¬ ∃ a b : Fin (2 * n), a < D.val a ∧ D.val a < b ∧ b < D.val b) := (rfl)

/-- A perfect matching is permutational if and only if every opener `b < D b` strictly precedes
every closer `D a` (with `a < D a`). -/
@[simp, grind =] theorem isPermutational_iff {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    IsPermutational D ↔ ∀ ⦃a b : Fin (2 * n)⦄, a < D.val a → b < D.val b → b < D.val a := by
  rw [isPermutational_def, not_exists]
  refine ⟨fun h a b ha hb ↦ ?_, fun h a ↦ ?_⟩
  · have hle : b ≤ D.val a := not_lt.mp fun hlt ↦ h a ⟨b, ha, hlt, hb⟩
    refine hle.lt_of_ne fun heq ↦ ?_
    rw [heq, D.apply_apply] at hb; exact lt_asymm ha hb
  · rintro ⟨b, ha, hab, hb⟩; exact lt_asymm hab (h ha hb)

/-- Word on `Fin (2 * n)` placing `0, …, n - 1` in the first half and `σ` in the second half. -/
def permToIccMidTopWordFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin (2 * n)) : Fin n :=
  if h : q.1 < n then ⟨q.1, h⟩ else σ ⟨q.1 - n, by have := q.isLt; omega⟩

private lemma permToIccMidTopWordFun_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin (2 * n))
    (i : Fin n) :
    permToIccMidTopWordFun σ q = i ↔
      q = ⟨i.1, by have := i.isLt; omega⟩ ∨
        q = ⟨n + (σ.symm i).1, by have := (σ.symm i).isLt; omega⟩ := by
  by_cases hq : q.1 < n
  · rw [permToIccMidTopWordFun, dite_eq_left hq, Fin.ext_iff]
    refine ⟨fun h ↦ Or.inl (Fin.ext h), fun h ↦ ?_⟩
    rcases h with rfl | h
    · rfl
    · have h' := congrArg Fin.val h; dsimp only at h'; omega
  · rw [permToIccMidTopWordFun, dite_eq_right hq]
    refine ⟨fun h ↦ Or.inr (Fin.ext ?_), fun h ↦ ?_⟩
    · have hs := congrArg Fin.val ((Equiv.eq_symm_apply σ).mpr h); dsimp only at hs ⊢; omega
    · rcases h with h | rfl
      · exact False.elim (hq ((congrArg Fin.val h) ▸ i.isLt))
      · have hsub : (⟨n + (σ.symm i).1 - n, by simp⟩ : Fin n) = σ.symm i := Fin.ext (by simp)
        rw [hsub, Equiv.apply_symm_apply]

/-- Barcode in `[12⋯n 12⋯n, ⊤] ⊆ BL(2^n)` corresponding to `σ : Equiv.Perm (Fin n)`. -/
def permToIccMidTop {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Barcode (uniformTwo n) (uniformTwo_pos n) where
  word := permToIccMidTopWordFun σ ∘ finCongr (sum_uniformTwo n)
  count_eq' := by
    exact count_eq_of_pairs (permToIccMidTopWordFun σ)
      (fun i ↦ ⟨i.1, by have := i.isLt; omega⟩)
      (fun i ↦ ⟨n + (σ.symm i).1, by have := (σ.symm i).isLt; omega⟩)
      (fun i ↦ Fin.lt_def.mpr (by dsimp only; omega)) (permToIccMidTopWordFun_eq_iff σ)
  firstOcc_strictMono' := by
    exact firstOcc_strictMono_of_pairs
      (fun i ↦ ⟨i.1, by have := i.isLt; omega⟩)
      (fun i ↦ ⟨n + (σ.symm i).1, by have := (σ.symm i).isLt; omega⟩)
      (fun i ↦ Fin.lt_def.mpr (by dsimp only; omega))
      (fun i₁ i₂ hi ↦ Fin.lt_def.mpr (Fin.lt_def.mp hi)) (permToIccMidTopWordFun_eq_iff σ)

/-- The separating barcode `permMatchingMid n = 12⋯n 12⋯n` in `BL(2^n)`. -/
def permMatchingMid (n : ℕ) : Barcode (uniformTwo n) (uniformTwo_pos n) :=
  permToIccMidTop (1 : Equiv.Perm (Fin n))

/-- First half of `permMatchingMid n`: for `p.1 < n`, its letter is `p.1`. -/
theorem permMatchingMid_word_apply_lt {n : ℕ} (p : Fin (∑ i, uniformTwo n i)) (hp : p.1 < n) :
    (permMatchingMid n).word p = ⟨p.1, hp⟩ :=
  dite_eq_left (by simpa using hp)

/-- Second half of `permMatchingMid n`: for `n ≤ p.1`, its letter is `p.1 - n`. -/
theorem permMatchingMid_word_apply_ge {n : ℕ} (p : Fin (∑ i, uniformTwo n i)) (hp : n ≤ p.1) :
    (permMatchingMid n).word p =
      ⟨p.1 - n, by have h := (finCongr (sum_uniformTwo n) p).isLt; simp at h; omega⟩ := by
  change (if h : (finCongr (sum_uniformTwo n) p).1 < n then _ else _) = _
  rw [dite_eq_right (not_lt.mpr (by simpa using hp))]
  rfl

/-- First occurrence of label `i` in `permMatchingMid n` is position `i`. -/
@[simp] theorem permMatchingMid_fiberEmb_zero (n : ℕ) (i : Fin n) :
    (permMatchingMid n).fiberEmb i 0 =
      (finCongr (sum_uniformTwo n)).symm ⟨i.1, by have := i.isLt; omega⟩ :=
  (fiberEmb_of_pairs (permMatchingMid n) rfl
    (fun k ↦ ⟨k.1, by have := k.isLt; omega⟩) (fun k ↦ ⟨n + k.1, by have := k.isLt; omega⟩)
    (fun k ↦ Fin.lt_def.mpr (by dsimp only; omega)) (permToIccMidTopWordFun_eq_iff 1) i).1

/-- Second occurrence of label `i` in `permMatchingMid n` is position `n + i`. -/
@[simp] theorem permMatchingMid_fiberEmb_one (n : ℕ) (i : Fin n) :
    (permMatchingMid n).fiberEmb i 1 =
      (finCongr (sum_uniformTwo n)).symm ⟨n + i.1, by have := i.isLt; omega⟩ :=
  (fiberEmb_of_pairs (permMatchingMid n) rfl
    (fun k ↦ ⟨k.1, by have := k.isLt; omega⟩) (fun k ↦ ⟨n + k.1, by have := k.isLt; omega⟩)
    (fun k ↦ Fin.lt_def.mpr (by dsimp only; omega)) (permToIccMidTopWordFun_eq_iff 1) i).2

private lemma permMatchingMid_toPerm_symm_lt_iff {n : ℕ} {i₁ i₂ : Fin n}
    {j₁ : Fin (uniformTwo n i₁)} {j₂ : Fin (uniformTwo n i₂)}
    (hlex : toLex (⟨i₁, j₁⟩ : Σ i, Fin (uniformTwo n i)) < toLex ⟨i₂, j₂⟩) :
    (permMatchingMid n).toPerm.symm (finSigmaFinEquiv ⟨i₂, j₂⟩) <
        (permMatchingMid n).toPerm.symm (finSigmaFinEquiv ⟨i₁, j₁⟩) ↔
      i₁ < i₂ ∧ j₁ = 1 ∧ j₂ = 0 := by
  rw [Barcode.toPerm_symm_finSigmaFinEquiv, Barcode.toPerm_symm_finSigmaFinEquiv]
  rw [sigmaLex_lt_iff] at hlex
  rcases hlex with hi | ⟨hi_eq, hj⟩
  · have hi' : i₁.1 < i₂.1 := Fin.lt_def.mp hi
    have hi₂ : i₂.1 < n := i₂.isLt
    rcases fin_uniformTwo_cases j₁ with rfl | rfl <;>
      rcases fin_uniformTwo_cases j₂ with rfl | rfl <;>
      simp only [permMatchingMid_fiberEmb_zero, permMatchingMid_fiberEmb_one, Fin.lt_def,
        finCongr_symm, finCongr_apply, Fin.val_cast]
    · exact iff_of_false (by omega) fun ⟨_, h, _⟩ ↦ zero_lt_one_uniformTwo.ne h
    · exact iff_of_false (by omega) fun ⟨_, h, _⟩ ↦ zero_lt_one_uniformTwo.ne h
    · exact iff_of_true (by omega) ⟨hi, trivial, trivial⟩
    · exact iff_of_false (by omega) fun ⟨_, _, h⟩ ↦ zero_lt_one_uniformTwo.ne' h
  · dsimp only at hj
    rcases fin_uniformTwo_cases j₁ with rfl | rfl <;>
      rcases fin_uniformTwo_cases j₂ with rfl | rfl
    · simp only [Fin.val_zero, lt_self_iff_false] at hj
    · simp only [permMatchingMid_fiberEmb_zero, permMatchingMid_fiberEmb_one, Fin.lt_def,
        finCongr_symm, finCongr_apply, Fin.val_cast]
      exact iff_of_false (by have := congrArg Fin.val hi_eq; omega) fun ⟨h, _⟩ ↦ hi_eq.not_lt h
    · simp only [Fin.val_zero, val_one_uniformTwo, Nat.not_lt_zero] at hj
    · simp only [val_one_uniformTwo, lt_self_iff_false] at hj

/-- Explicit description of the top barcode `⊤ = 12⋯n n⋯21` in `BL(2^n)`. -/
theorem top_barcodeTwo_eq (n : ℕ) :
    (⊤ : Barcode (uniformTwo n) (uniformTwo_pos n)).word = fun p ↦
      if h : p.1 < n then ⟨p.1, h⟩
      else ⟨2 * n - 1 - p.1, by
        have hp : p.1 < 2 * n := by
          have h' := (finCongr (sum_uniformTwo n) p).isLt; simpa using h'
        omega⟩ := by
  ext p
  by_cases hp : p.1 < n
  · rw [top_word_apply_lt p hp, dite_eq_left hp]
  · rw [dite_eq_right hp]
    have hp2 : p.1 < 2 * n := by
      have h' := (finCongr (sum_uniformTwo n) p).isLt; simpa using h'
    let i : Fin n := ⟨2 * n - 1 - p.1, by omega⟩
    have hbeta : betaPos (uniformTwo n) (uniformTwo_pos n) ⟨i, 1⟩ = p := by
      apply Fin.ext; rw [betaPos_val]
      have hj : (1 : Fin (uniformTwo n i)).1 = 1 := val_one_uniformTwo
      rw [ite_eq_right (by rw [hj]; exact Nat.one_ne_zero), hj]
      have hsum : ∑ k ∈ Finset.Ioi i, (uniformTwo n k - 1) = n - 1 - i.1 := by
        rw [← Fin.card_Ioi i, Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [uniformTwo_apply]
      rw [hsum]; dsimp only [i]; omega
    have hperm : betaPerm (uniformTwo n) (uniformTwo_pos n) p = finSigmaFinEquiv ⟨i, 1⟩ := by
      apply (betaPerm (uniformTwo n) (uniformTwo_pos n)).symm.injective
      rw [Equiv.symm_apply_apply, betaPerm_symm_finSigmaFinEquiv, hbeta]
    rw [top_word, Function.comp_apply, hperm, blockLabel_finSigmaFinEquiv]

private lemma permMatchingMid_le_iff {n : ℕ} {s : Barcode (uniformTwo n) (uniformTwo_pos n)} :
    permMatchingMid n ≤ s ↔ ∀ i₁ i₂ : Fin n, s.fiberEmb i₂ 0 < s.fiberEmb i₁ 1 := by
  rw [Barcode.le_iff_perm_inversion]
  refine ⟨fun h i₁ i₂ ↦ ?_, fun h x y hxy hmid ↦ ?_⟩
  · rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · let x := finSigmaFinEquiv (n := uniformTwo n) ⟨i₁, 1⟩
      let y := finSigmaFinEquiv (n := uniformTwo n) ⟨i₂, 0⟩
      have hmid : (permMatchingMid n).toPerm.symm y < (permMatchingMid n).toPerm.symm x := by
        dsimp only [x, y]
        rw [permMatchingMid_toPerm_symm_lt_iff (Sigma.Lex.lt_def.mpr (Or.inl hi))]
        exact ⟨hi, rfl, rfl⟩
      simpa [x, y] using h (finSigmaFinEquiv_mk_lt_mk_of_lt hi 1 0) hmid
    · exact fiberEmb_zero_lt_one s i₁
    · rw [fiberEmb_zero_eq_firstOcc]
      exact (s.firstOcc_strictMono hi).trans
        ((fiberEmb_zero_eq_firstOcc s i₁) ▸ fiberEmb_zero_lt_one s i₁)
  · rcases hx : finSigmaFinEquiv.symm x with ⟨i₁, j₁⟩
    rcases hy : finSigmaFinEquiv.symm y with ⟨i₂, j₂⟩
    have hxe : x = finSigmaFinEquiv ⟨i₁, j₁⟩ := by
      simpa [hx] using (finSigmaFinEquiv.apply_symm_apply x).symm
    have hye : y = finSigmaFinEquiv ⟨i₂, j₂⟩ := by
      simpa [hy] using (finSigmaFinEquiv.apply_symm_apply y).symm
    rw [hxe, hye] at hxy hmid ⊢
    rw [finSigmaFinEquiv_lt_iff] at hxy
    obtain ⟨_, rfl, rfl⟩ := (permMatchingMid_toPerm_symm_lt_iff hxy).mp hmid
    simpa using h i₁ i₂

private lemma fiberEmb_zero_lt_barcodeTwo {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n))
    (i : Fin n) :
    finCongr (sum_uniformTwo n) (s.fiberEmb i 0) <
      (barcodeTwoEquivPerfectMatching n s).val (finCongr (sum_uniformTwo n) (s.fiberEmb i 0)) := by
  rw [barcodeTwoEquivPerfectMatching_apply_fiberEmb_zero, Fin.lt_def, finCongr_apply,
    finCongr_apply, Fin.val_cast, Fin.val_cast]
  exact fiberEmb_zero_lt_one s i

/-- **Proposition (lines 791–805)**: a barcode `s ∈ BL(2^n)` corresponds to a permutational
(`1122`-avoiding) perfect matching if and only if `s ∈ [12⋯n 12⋯n, ⊤]`. -/
theorem isPermutational_iff_mem_Icc {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n)) :
    IsPermutational (barcodeTwoEquivPerfectMatching n s) ↔ permMatchingMid n ≤ s ∧ s ≤ ⊤ := by
  rw [and_iff_left (le_top : s ≤ ⊤), permMatchingMid_le_iff, isPermutational_iff]
  let D := barcodeTwoEquivPerfectMatching n s
  refine ⟨fun h i₁ i₂ ↦ ?_, fun h a b ha hb ↦ ?_⟩
  · have hres := h (fiberEmb_zero_lt_barcodeTwo s i₁) (fiberEmb_zero_lt_barcodeTwo s i₂)
    rw [barcodeTwoEquivPerfectMatching_apply_fiberEmb_zero, Fin.lt_def, finCongr_apply,
      finCongr_apply, Fin.val_cast, Fin.val_cast] at hres
    exact hres
  · have hD : s = (barcodeTwoEquivPerfectMatching n).symm D :=
      ((barcodeTwoEquivPerfectMatching n).symm_apply_apply s).symm
    obtain ⟨i₁, rfl⟩ := exists_openerEmb_eq D ha
    obtain ⟨i₂, rfl⟩ := exists_openerEmb_eq D hb
    have hlt := h i₁ i₂
    rw [hD, barcodeTwoEquivPerfectMatching_symm_fiberEmb_one,
      barcodeTwoEquivPerfectMatching_symm_fiberEmb_zero, Fin.lt_def, finCongr_symm,
      finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast] at hlt
    exact hlt

private lemma strictMono_fin_le_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (k : ℕ) (hk : k < n) : k ≤ (f ⟨k, hk⟩).1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 := ih (Nat.lt_of_succ_lt hk)
    have h2 : (f ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (f ⟨k + 1, hk⟩).1 :=
      Fin.lt_def.mp (hf (Fin.lt_def.mpr (by dsimp only; omega)))
    omega

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (i : Fin n) :
    f i = i := by
  let g : Fin n → Fin n := fun x ↦ Fin.rev (f (Fin.rev x))
  have hg : StrictMono g := fun _ _ hxy ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hxy))
  have hrev_eq : Fin.rev ⟨n - 1 - i.1, by omega⟩ = i := Fin.ext (by simp; omega)
  have hrev : n - 1 - i.1 ≤ n - ((f i).1 + 1) := by
    simpa [g, hrev_eq, Fin.val_rev] using strictMono_fin_le_id hg (n - 1 - i.1) (by omega)
  have hle : i.1 ≤ (f i).1 := by simpa using strictMono_fin_le_id hf i.1 i.isLt
  have hi_lt : (f i).1 < n := (f i).isLt
  exact Fin.ext (by omega)

private lemma permMatchingMid_le_fiberEmb_eq {n : ℕ}
    {s : Barcode (uniformTwo n) (uniformTwo_pos n)} (hs : permMatchingMid n ≤ s) (i : Fin n) :
    (s.fiberEmb i 0).1 = i.1 ∧ n ≤ (s.fiberEmb i 1).1 := by
  have hle := permMatchingMid_le_iff.mp hs
  have hge : ∀ k : Fin n, n ≤ (s.fiberEmb k 1).1 := fun k ↦ by
    have hf_inj : Function.Injective (fun j : Fin n ↦ s.fiberEmb j 0) := fun _ _ hj ↦ by
      dsimp only at hj; rw [fiberEmb_zero_eq_firstOcc, fiberEmb_zero_eq_firstOcc] at hj
      exact s.firstOcc_strictMono.injective hj
    have hsub : Finset.univ.image (fun j : Fin n ↦ s.fiberEmb j 0) ⊆ Finset.Iio (s.fiberEmb k 1) :=
      fun _ hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨j, -, rfl⟩; exact Finset.mem_Iio.mpr (hle k j)
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin,
      Fin.card_Iio] at hcard
  have hlt : ∀ k : Fin n, (s.fiberEmb k 0).1 < n := fun k ↦ by
    have hf_inj : Function.Injective (fun j : Fin n ↦ s.fiberEmb j 1) := fun _ _ hj ↦ by
      have hw := congrArg s.word hj; simpa using hw
    have hsub : Finset.univ.image (fun j : Fin n ↦ s.fiberEmb j 1) ⊆ Finset.Ioi (s.fiberEmb k 0) :=
      fun _ hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨j, -, rfl⟩; exact Finset.mem_Ioi.mpr (hle j k)
    have hcard := Finset.card_le_card hsub
    have hsum : ∑ r : Fin n, uniformTwo n r = 2 * n := sum_uniformTwo n
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin,
      Fin.card_Ioi] at hcard
    omega
  refine ⟨?_, hge i⟩
  let g : Fin n → Fin n := fun k ↦ ⟨(s.fiberEmb k 0).1, hlt k⟩
  have hg : StrictMono g := fun k₁ k₂ hk ↦ by
    change (s.fiberEmb k₁ 0).1 < (s.fiberEmb k₂ 0).1
    rw [fiberEmb_zero_eq_firstOcc, fiberEmb_zero_eq_firstOcc]
    exact Fin.lt_def.mp (s.firstOcc_strictMono hk)
  exact congrArg Fin.val (strictMono_fin_eq_id hg i)

private lemma permToIccMidTop_mem_Icc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permToIccMidTop σ ∈
      Set.Icc (permMatchingMid n) (⊤ : Barcode (uniformTwo n) (uniformTwo_pos n)) := by
  refine ⟨permMatchingMid_le_iff.mpr fun i₁ i₂ ↦ ?_, le_top⟩
  have h1 := (fiberEmb_of_pairs (permToIccMidTop σ) rfl
    (fun i ↦ ⟨i.1, by have := i.isLt; omega⟩)
    (fun i ↦ ⟨n + (σ.symm i).1, by have := (σ.symm i).isLt; omega⟩)
    (fun i ↦ Fin.lt_def.mpr (by dsimp only; omega)) (permToIccMidTopWordFun_eq_iff σ) i₁).2
  have h2 := (fiberEmb_of_pairs (permToIccMidTop σ) rfl
    (fun i ↦ ⟨i.1, by have := i.isLt; omega⟩)
    (fun i ↦ ⟨n + (σ.symm i).1, by have := (σ.symm i).isLt; omega⟩)
    (fun i ↦ Fin.lt_def.mpr (by dsimp only; omega)) (permToIccMidTopWordFun_eq_iff σ) i₂).1
  rw [h1, h2, Fin.lt_def]; simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
  have hi₂ : i₂.1 < n := i₂.isLt; omega

/-- Explicit equivalence between the interval `[12⋯n 12⋯n, ⊤]` in `BL(2^n)` and
`Equiv.Perm (Fin n)`, reading off the labels in positions `n .. 2 * n - 1`. -/
def iccPermMatchingMidTopEquivPerm (n : ℕ) :
    Set.Icc (permMatchingMid n) (⊤ : Barcode (uniformTwo n) (uniformTwo_pos n)) ≃
      Equiv.Perm (Fin n) where
  toFun x :=
    { toFun := fun j ↦
        x.1.word ((finCongr (sum_uniformTwo n)).symm ⟨n + j.1, by have := j.isLt; omega⟩)
      invFun := fun i ↦
        ⟨(x.1.fiberEmb i 1).1 - n, by
          have hp := (finCongr (sum_uniformTwo n) (x.1.fiberEmb i 1)).isLt
          simp only [finCongr_apply, Fin.val_cast] at hp; omega⟩
      left_inv := fun j ↦ by
        let q : Fin (∑ k, uniformTwo n k) :=
          (finCongr (sum_uniformTwo n)).symm ⟨n + j.1, by have := j.isLt; omega⟩
        let i := x.1.word q
        have hmem := permMatchingMid_le_fiberEmb_eq x.2.1 i
        have hne : q ≠ x.1.fiberEmb i 0 := fun heq ↦ by
          have hv := congrArg Fin.val heq; rw [hmem.1] at hv
          dsimp only [q] at hv; simp only [finCongr_symm, finCongr_apply, Fin.val_cast] at hv
          omega
        have hq : x.1.fiberEmb i 1 = q := by
          rcases fiberEmb_eq_zero_or_one x.1 (rfl : x.1.word q = i) with h0 | h1
          · exact False.elim (hne h0)
          · exact h1.symm
        apply Fin.ext; dsimp only; rw [hq]; dsimp only [q]; simp
      right_inv := fun i ↦ by
        have hge := (permMatchingMid_le_fiberEmb_eq x.2.1 i).2
        have hp : ((finCongr (sum_uniformTwo n)).symm
            ⟨n + ((x.1.fiberEmb i 1).1 - n), by
              have hlt := (finCongr (sum_uniformTwo n) (x.1.fiberEmb i 1)).isLt
              simp only [finCongr_apply, Fin.val_cast] at hlt; omega⟩) = x.1.fiberEmb i 1 := by
          apply Fin.ext; simp only [finCongr_symm, finCongr_apply, Fin.val_cast]; omega
        dsimp only; rw [hp, x.1.word_fiberEmb] }
  invFun σ := ⟨permToIccMidTop σ, by exact permToIccMidTop_mem_Icc σ⟩
  left_inv x := by
    refine Subtype.ext (Barcode.ext (funext fun p ↦ ?_))
    by_cases hp : p.1 < n
    · have h0 := (permMatchingMid_le_fiberEmb_eq x.2.1 ⟨p.1, hp⟩).1
      have hpeq : p = x.1.fiberEmb ⟨p.1, hp⟩ 0 := Fin.ext h0.symm
      change permToIccMidTopWordFun _ (finCongr (sum_uniformTwo n) p) = x.1.word p
      rw [permToIccMidTopWordFun, dite_eq_left (by simpa using hp)]
      conv_rhs => rw [hpeq, x.1.word_fiberEmb]
      exact Fin.ext (by simp)
    · have hpeq : (finCongr (sum_uniformTwo n)).symm
          ⟨n + ((finCongr (sum_uniformTwo n) p).1 - n), by
            have hlt := (finCongr (sum_uniformTwo n) p).isLt; omega⟩ = p := by
        apply Fin.ext; simp only [finCongr_symm, finCongr_apply, Fin.val_cast]; omega
      change permToIccMidTopWordFun _ (finCongr (sum_uniformTwo n) p) = x.1.word p
      rw [permToIccMidTopWordFun, dite_eq_right (by simpa using hp)]
      change x.1.word ((finCongr (sum_uniformTwo n)).symm
        ⟨n + ((finCongr (sum_uniformTwo n) p).1 - n), _⟩) = x.1.word p
      rw [hpeq]
  right_inv σ := by
    refine Equiv.ext fun j ↦ ?_
    change permToIccMidTopWordFun σ (finCongr (sum_uniformTwo n)
      ((finCongr (sum_uniformTwo n)).symm ⟨n + j.1, by have := j.isLt; omega⟩)) = σ j
    rw [Equiv.apply_symm_apply, permToIccMidTopWordFun, dite_eq_right (by dsimp only; omega)]
    exact congrArg σ (Fin.ext (by simp))

/-- Evaluation of `iccPermMatchingMidTopEquivPerm n` at index `j : Fin n`. -/
@[simp] theorem iccPermMatchingMidTopEquivPerm_apply {n : ℕ}
    (x : Set.Icc (permMatchingMid n) (⊤ : Barcode (uniformTwo n) (uniformTwo_pos n)))
    (j : Fin n) :
    iccPermMatchingMidTopEquivPerm n x j =
      x.1.word ((finCongr (sum_uniformTwo n)).symm ⟨n + j.1, by have := j.isLt; omega⟩) :=
  (rfl)

/-- Coercion of `(iccPermMatchingMidTopEquivPerm n).symm σ` to `Barcode` is `permToIccMidTop σ`. -/
@[simp] theorem coe_iccPermMatchingMidTopEquivPerm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((iccPermMatchingMidTopEquivPerm n).symm σ : Barcode (uniformTwo n) (uniformTwo_pos n)) =
      permToIccMidTop σ :=
  (rfl)

/-- **Corollary `\label{permutational cor}` (lines 807–813)**: the interval
`[12⋯n 12⋯n, ⊤]` in `BL(2^n)` has cardinality `n!`. -/
theorem card_Icc_permMatchingMid_top (n : ℕ) :
    Fintype.card (Set.Icc (permMatchingMid n) (⊤ : Barcode (uniformTwo n) (uniformTwo_pos n))) =
      n.factorial := by
  rw [Fintype.card_congr (iccPermMatchingMidTopEquivPerm n), Fintype.card_perm, Fintype.card_fin]

/-- There are `n!` permutational (`1122`-avoiding) perfect matchings on `Fin (2 * n)`. -/
theorem card_isPermutational (n : ℕ) :
    Fintype.card {D : TauCeti.PerfectMatching (Fin (2 * n)) // IsPermutational D} =
      n.factorial := by
  have heq : Fintype.card {D : TauCeti.PerfectMatching (Fin (2 * n)) // IsPermutational D} =
      Fintype.card (Set.Icc (permMatchingMid n) (⊤ : Barcode (uniformTwo n) (uniformTwo_pos n))) :=
    Fintype.card_congr ((Equiv.subtypeEquiv (barcodeTwoEquivPerfectMatching n) fun s ↦ by
      rw [isPermutational_iff_mem_Icc, Set.mem_Icc]).symm)
  rw [heq, card_Icc_permMatchingMid_top]

end PermutationalMatchings

/-! ### Non-nesting (`1221`-avoiding) matchings, Dyck words, and Catalan enumeration -/

section NonNestingMatchings

/-- A perfect matching `D` on `Fin (2 * n)` is **non-nesting** (`1221`-avoiding) if no two arcs
`{a, D a}` and `{b, D b}` satisfy `a < b < D b < D a`. -/
def IsNonNesting {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) : Prop :=
  ¬ ∃ a b : Fin (2 * n), a < b ∧ b < D.val b ∧ D.val b < D.val a

/-- Decidability of `IsNonNesting`. -/
instance instDecidableIsNonNesting {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    Decidable (IsNonNesting D) :=
  inferInstanceAs (Decidable (¬ ∃ a b : Fin (2 * n), a < b ∧ b < D.val b ∧ D.val b < D.val a))

/-- Definitional unfolding of `IsNonNesting`. -/
theorem isNonNesting_def {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    IsNonNesting D = (¬ ∃ a b : Fin (2 * n), a < b ∧ b < D.val b ∧ D.val b < D.val a) := (rfl)

/-- A perfect matching is non-nesting if and only if the closer map `a ↦ D a` is strictly
monotone on the set of arc openers `{a | a < D a}`. -/
@[simp, grind =] theorem isNonNesting_iff {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    IsNonNesting D ↔
      ∀ ⦃a b : Fin (2 * n)⦄, a < D.val a → b < D.val b → a < b → D.val a < D.val b := by
  rw [isNonNesting_def, not_exists]
  refine ⟨fun h a b _ hb hab ↦ ?_, fun h a ↦ ?_⟩
  · have hle : D.val a ≤ D.val b := not_lt.mp fun hlt ↦ h a ⟨b, hab, hb, hlt⟩
    exact hle.lt_of_ne (D.val.injective.ne hab.ne)
  · rintro ⟨b, hab, hb, hlt⟩; exact lt_asymm hlt (h (hab.trans (hb.trans hlt)) hb hab)

private lemma le_permMatchingMid_iff {n : ℕ} {s : Barcode (uniformTwo n) (uniformTwo_pos n)} :
    s ≤ permMatchingMid n ↔ ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ → s.fiberEmb i₁ 1 < s.fiberEmb i₂ 1 := by
  rw [Barcode.le_iff_perm_inversion]
  refine ⟨fun h i₁ i₂ hi ↦ ?_, fun h x y hxy hs ↦ ?_⟩
  · let x := finSigmaFinEquiv (n := uniformTwo n) ⟨i₁, 1⟩
    let y := finSigmaFinEquiv (n := uniformTwo n) ⟨i₂, 1⟩
    have hlt : x < y := finSigmaFinEquiv_mk_lt_mk_of_lt hi 1 1
    have hnot : ¬ ((permMatchingMid n).toPerm.symm y < (permMatchingMid n).toPerm.symm x) := by
      dsimp only [x, y]
      rw [permMatchingMid_toPerm_symm_lt_iff (Sigma.Lex.lt_def.mpr (Or.inl hi))]
      rintro ⟨_, -, h2⟩; exact zero_lt_one_uniformTwo.ne' h2
    have hle : s.toPerm.symm x ≤ s.toPerm.symm y := not_lt.mp fun hs' ↦ hnot (h hlt hs')
    simpa [x, y] using hle.lt_of_ne (s.toPerm.symm.injective.ne hlt.ne)
  · rcases hx : finSigmaFinEquiv.symm x with ⟨i₁, j₁⟩
    rcases hy : finSigmaFinEquiv.symm y with ⟨i₂, j₂⟩
    have hxe : x = finSigmaFinEquiv ⟨i₁, j₁⟩ := by
      simpa [hx] using (finSigmaFinEquiv.apply_symm_apply x).symm
    have hye : y = finSigmaFinEquiv ⟨i₂, j₂⟩ := by
      simpa [hy] using (finSigmaFinEquiv.apply_symm_apply y).symm
    rw [hxe, hye] at hxy hs ⊢
    rw [finSigmaFinEquiv_lt_iff, sigmaLex_lt_iff] at hxy
    rw [Barcode.toPerm_symm_finSigmaFinEquiv, Barcode.toPerm_symm_finSigmaFinEquiv] at hs
    rcases hxy with hi | ⟨hi_eq, hj⟩
    · rcases fin_uniformTwo_cases j₁ with rfl | rfl <;>
        rcases fin_uniformTwo_cases j₂ with rfl | rfl
      · rw [fiberEmb_zero_eq_firstOcc, fiberEmb_zero_eq_firstOcc] at hs
        exact False.elim (lt_asymm hs (s.firstOcc_strictMono hi))
      · have h0 : s.fiberEmb i₁ 0 < s.fiberEmb i₂ 0 := by
          rw [fiberEmb_zero_eq_firstOcc, fiberEmb_zero_eq_firstOcc]
          exact s.firstOcc_strictMono hi
        exact False.elim (lt_asymm hs (h0.trans (fiberEmb_zero_lt_one s i₂)))
      · rw [permMatchingMid_toPerm_symm_lt_iff (Sigma.Lex.lt_def.mpr (Or.inl hi))]
        exact ⟨hi, rfl, rfl⟩
      · exact False.elim (lt_asymm hs (h hi))
    · dsimp only at hj
      rcases fin_uniformTwo_cases j₁ with rfl | rfl <;>
        rcases fin_uniformTwo_cases j₂ with rfl | rfl
      · simp only [Fin.val_zero, lt_self_iff_false] at hj
      · have he : s.fiberEmb i₂ 0 = s.fiberEmb i₁ 0 := by cases hi_eq; rfl
        rw [← he] at hs; exact False.elim (lt_asymm hs (fiberEmb_zero_lt_one s i₂))
      · simp only [Fin.val_zero, val_one_uniformTwo, Nat.not_lt_zero] at hj
      · simp only [val_one_uniformTwo, lt_self_iff_false] at hj

/-- **Proposition (lines 815–824)**: a barcode `s ∈ BL(2^n)` corresponds to a non-nesting
(`1221`-avoiding) perfect matching if and only if `s ≤ 12⋯n 12⋯n`. -/
theorem isNonNesting_iff_mem_Iic {n : ℕ} (s : Barcode (uniformTwo n) (uniformTwo_pos n)) :
    IsNonNesting (barcodeTwoEquivPerfectMatching n s) ↔ s ≤ permMatchingMid n := by
  rw [le_permMatchingMid_iff, isNonNesting_iff]
  let D := barcodeTwoEquivPerfectMatching n s
  refine ⟨fun h i₁ i₂ hi ↦ ?_, fun h a b ha hb hab ↦ ?_⟩
  · have h0 : finCongr (sum_uniformTwo n) (s.fiberEmb i₁ 0) <
        finCongr (sum_uniformTwo n) (s.fiberEmb i₂ 0) := by
      rw [Fin.lt_def, finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast,
        fiberEmb_zero_eq_firstOcc, fiberEmb_zero_eq_firstOcc]
      exact s.firstOcc_strictMono hi
    have hres := h (fiberEmb_zero_lt_barcodeTwo s i₁) (fiberEmb_zero_lt_barcodeTwo s i₂) h0
    rw [barcodeTwoEquivPerfectMatching_apply_fiberEmb_zero,
      barcodeTwoEquivPerfectMatching_apply_fiberEmb_zero, Fin.lt_def, finCongr_apply,
      finCongr_apply, Fin.val_cast, Fin.val_cast] at hres
    exact hres
  · have hD : s = (barcodeTwoEquivPerfectMatching n).symm D :=
      ((barcodeTwoEquivPerfectMatching n).symm_apply_apply s).symm
    obtain ⟨i₁, rfl⟩ := exists_openerEmb_eq D ha
    obtain ⟨i₂, rfl⟩ := exists_openerEmb_eq D hb
    have hlt := h ((openerEmb D).lt_iff_lt.mp hab)
    rw [hD, barcodeTwoEquivPerfectMatching_symm_fiberEmb_one,
      barcodeTwoEquivPerfectMatching_symm_fiberEmb_one, Fin.lt_def, finCongr_symm,
      finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast] at hlt
    exact hlt

/-- Dyck step associated with a perfect matching `D` at position `a`: `U` if `a < D.val a`
(opener), and `D` if `D.val a < a` (closer). -/
def matchingDyckStep {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) (a : Fin (2 * n)) :
    DyckStep :=
  if a < D.val a then DyckStep.U else DyckStep.D

private lemma matchingDyckStep_eq_U_iff {n : ℕ} {D : TauCeti.PerfectMatching (Fin (2 * n))}
    {a : Fin (2 * n)} : matchingDyckStep D a = DyckStep.U ↔ a < D.val a := by
  rw [matchingDyckStep]; split_ifs with h <;> simp [h]

private lemma matchingDyckStep_eq_D_iff {n : ℕ} {D : TauCeti.PerfectMatching (Fin (2 * n))}
    {a : Fin (2 * n)} : matchingDyckStep D a = DyckStep.D ↔ D.val a < a := by
  rw [matchingDyckStep]; split_ifs with h
  · simp [h.not_gt]
  · simp [(not_lt.mp h).lt_of_ne (D.apply_ne a)]

/-- Dyck word attached to a perfect matching `D` by sending openers to `U` and closers to `D`. -/
def matchingToDyckWord {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) : DyckWord where
  toList := List.ofFn (matchingDyckStep D)
  count_U_eq_count_D := by
    rw [← List.take_length (l := List.ofFn (matchingDyckStep D)), List.length_ofFn,
      List.count_take_ofFn, List.count_take_ofFn]
    symm
    refine Finset.card_nbij' D.val D.val (fun a ha ↦ ?_) (fun a ha ↦ ?_)
      (fun a _ ↦ D.apply_apply a) (fun a _ ↦ D.apply_apply a)
    all_goals
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        matchingDyckStep_eq_U_iff, matchingDyckStep_eq_D_iff, D.apply_apply, Fin.is_lt] at ha ⊢
      exact ha
  count_D_le_count_U j := by
    rw [List.count_take_ofFn, List.count_take_ofFn]
    refine Finset.card_le_card_of_injOn D.val (fun a ha ↦ ?_) D.val.injective.injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      matchingDyckStep_eq_U_iff, matchingDyckStep_eq_D_iff, D.apply_apply] at ha ⊢
    exact ⟨lt_trans (Fin.lt_def.mp ha.2) ha.1, ha.2⟩

private lemma semilength_matchingToDyckWord {n : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * n))) :
    (matchingToDyckWord D).semilength = n := by
  have h := (matchingToDyckWord D).two_mul_semilength_eq_length
  change 2 * (matchingToDyckWord D).semilength = (List.ofFn (matchingDyckStep D)).length at h
  rw [List.length_ofFn] at h; omega

/-- The `a`-th step of a Dyck word `d` of semilength `n`. -/
def dyckStepAt {n : ℕ} (d : DyckWord) (hd : d.semilength = n) (a : Fin (2 * n)) : DyckStep :=
  d.toList[a.1]'(by rw [← d.two_mul_semilength_eq_length, hd]; exact a.isLt)

private lemma list_ofFn_dyckStepAt {n : ℕ} (d : DyckWord) (hd : d.semilength = n) :
    List.ofFn (dyckStepAt d hd) = d.toList := by
  have hlen : d.toList.length = 2 * n := by rw [← d.two_mul_semilength_eq_length, hd]
  refine List.ext_getElem (by simp [hlen]) fun i _ _ ↦ ?_
  rw [List.getElem_ofFn]; rfl

/-- Finset of positions of `U` steps in a Dyck word `d` of semilength `n`. -/
def dyckUSet {n : ℕ} (d : DyckWord) (hd : d.semilength = n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun a ↦ dyckStepAt d hd a = DyckStep.U

/-- Finset of positions of `D` steps in a Dyck word `d` of semilength `n`. -/
def dyckDSet {n : ℕ} (d : DyckWord) (hd : d.semilength = n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun a ↦ dyckStepAt d hd a = DyckStep.D

private lemma count_take_dyckStepAt {n : ℕ} (d : DyckWord) (hd : d.semilength = n)
    (s : DyckStep) (j : ℕ) :
    (d.toList.take j).count s =
      (Finset.univ.filter fun a : Fin (2 * n) ↦ (a : ℕ) < j ∧ dyckStepAt d hd a = s).card := by
  conv_lhs => rw [← list_ofFn_dyckStepAt d hd]
  exact List.count_take_ofFn (dyckStepAt d hd) s j

private lemma card_dyckStepSet {n : ℕ} (d : DyckWord) (hd : d.semilength = n) (s : DyckStep) :
    (Finset.univ.filter fun a : Fin (2 * n) ↦ dyckStepAt d hd a = s).card = n := by
  have hlen : d.toList.length = 2 * n := by rw [← d.two_mul_semilength_eq_length, hd]
  have h := count_take_dyckStepAt d hd s (2 * n)
  rw [List.take_of_length_le hlen.le] at h
  have hcount : d.toList.count s = n := by
    cases s <;> [exact hd; exact (d.count_U_eq_count_D.symm.trans hd)]
  rw [hcount] at h
  have hflt : (Finset.univ.filter fun a : Fin (2 * n) ↦ dyckStepAt d hd a = s) =
      Finset.univ.filter fun a : Fin (2 * n) ↦ (a : ℕ) < 2 * n ∧ dyckStepAt d hd a = s := by
    ext a; simp
  rw [hflt, ← h]

/-- A Dyck word of semilength `n` has `n` up steps `U`. -/
theorem card_dyckUSet {n : ℕ} (d : DyckWord) (hd : d.semilength = n) : (dyckUSet d hd).card = n :=
  card_dyckStepSet d hd DyckStep.U

/-- A Dyck word of semilength `n` has `n` down steps `D`. -/
theorem card_dyckDSet {n : ℕ} (d : DyckWord) (hd : d.semilength = n) : (dyckDSet d hd).card = n :=
  card_dyckStepSet d hd DyckStep.D

/-- Increasing enumeration of the `n` up steps `U` in `d`. -/
def dyckUEmb {n : ℕ} (d : DyckWord) (hd : d.semilength = n) : Fin n ↪o Fin (2 * n) :=
  (dyckUSet d hd).orderEmbOfFin (card_dyckUSet d hd)

/-- Increasing enumeration of the `n` down steps `D` in `d`. -/
def dyckDEmb {n : ℕ} (d : DyckWord) (hd : d.semilength = n) : Fin n ↪o Fin (2 * n) :=
  (dyckDSet d hd).orderEmbOfFin (card_dyckDSet d hd)

private lemma dyckStepAt_dyckUEmb {n : ℕ} (d : DyckWord) (hd : d.semilength = n) (k : Fin n) :
    dyckStepAt d hd (dyckUEmb d hd k) = DyckStep.U :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dyckUSet d hd) (card_dyckUSet d hd) k)).2

private lemma dyckStepAt_dyckDEmb {n : ℕ} (d : DyckWord) (hd : d.semilength = n) (k : Fin n) :
    dyckStepAt d hd (dyckDEmb d hd k) = DyckStep.D :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (dyckDSet d hd) (card_dyckDSet d hd) k)).2

private lemma dyckUEmb_lt_dyckDEmb {n : ℕ} (d : DyckWord) (hd : d.semilength = n) (k : Fin n) :
    dyckUEmb d hd k < dyckDEmb d hd k := by
  by_contra hnot
  have hle : dyckDEmb d hd k ≤ dyckUEmb d hd k := not_lt.mp hnot
  let j : ℕ := (dyckDEmb d hd k : ℕ) + 1
  have hD_card : k.1 + 1 ≤ (d.toList.take j).count DyckStep.D := by
    rw [count_take_dyckStepAt d hd]
    have hsub : (Finset.Iic k).image (dyckDEmb d hd) ⊆
        Finset.univ.filter fun a : Fin (2 * n) ↦ (a : ℕ) < j ∧ dyckStepAt d hd a = DyckStep.D := by
      intro a ha; rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      have hle' := Fin.le_def.mp ((dyckDEmb d hd).monotone (Finset.mem_Iic.mp hi))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j]; omega,
        dyckStepAt_dyckDEmb d hd i⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (dyckDEmb d hd).injective, Fin.card_Iic] at hcard
  have hU_card : (d.toList.take j).count DyckStep.U ≤ k.1 := by
    rw [count_take_dyckStepAt d hd]
    have hsub : (Finset.univ.filter fun a : Fin (2 * n) ↦
          (a : ℕ) < j ∧ dyckStepAt d hd a = DyckStep.U) ⊆
        (Finset.Iio k).image (dyckUEmb d hd) := by
      intro a ha; rw [Finset.mem_filter] at ha
      have ha_rng : a ∈ Set.range (dyckUEmb d hd) := by
        rw [dyckUEmb, Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2.2⟩
      rcases ha_rng with ⟨i, rfl⟩
      have hne : dyckUEmb d hd i ≠ dyckDEmb d hd k := fun heq ↦ by
        have hstep := ha.2.2; rw [heq, dyckStepAt_dyckDEmb] at hstep; exact absurd hstep (by decide)
      have hlt_de : dyckUEmb d hd i < dyckDEmb d hd k :=
        lt_of_le_of_ne (Fin.le_def.mpr (by dsimp only [j] at ha; omega)) hne
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Iio.mpr ((dyckUEmb d hd).lt_iff_lt.mp
        (hlt_de.trans_le hle)), rfl⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (dyckUEmb d hd).injective, Fin.card_Iio] at hcard
  have hbal := d.count_D_le_count_U j
  omega

/-- Computable bijection `Fin n ⊕ Fin n ≃ Fin (2 * n)` indexing the `U` positions on the left
summand and the `D` positions on the right summand. -/
def dyckSumEquiv {n : ℕ} (d : DyckWord) (hd : d.semilength = n) :
    (Fin n ⊕ Fin n) ≃ Fin (2 * n) where
  toFun := Sum.elim (dyckUEmb d hd) (dyckDEmb d hd)
  invFun a :=
    if h : dyckStepAt d hd a = DyckStep.U then
      Sum.inl (((dyckUSet d hd).orderIsoOfFin (card_dyckUSet d hd)).symm
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    else
      Sum.inr (((dyckDSet d hd).orderIsoOfFin (card_dyckDSet d hd)).symm
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (DyckStep.dichotomy (dyckStepAt d hd a)).resolve_left h⟩⟩)
  left_inv x := by
    rcases x with k | k
    · have hU : dyckStepAt d hd (dyckUEmb d hd k) = DyckStep.U := dyckStepAt_dyckUEmb d hd k
      dsimp only [Sum.elim_inl]; split_ifs
      exact congrArg Sum.inl (OrderIso.symm_apply_apply _ k)
    · have hD : dyckStepAt d hd (dyckDEmb d hd k) = DyckStep.D := dyckStepAt_dyckDEmb d hd k
      dsimp only [Sum.elim_inr]; split_ifs with h
      · exact absurd (hD.symm.trans h) (by decide)
      · exact congrArg Sum.inr (OrderIso.symm_apply_apply _ k)
  right_inv a := by
    dsimp only; split_ifs
    · exact congrArg Subtype.val (OrderIso.apply_symm_apply
        ((dyckUSet d hd).orderIsoOfFin (card_dyckUSet d hd)) ⟨a, _⟩)
    · exact congrArg Subtype.val (OrderIso.apply_symm_apply
        ((dyckDSet d hd).orderIsoOfFin (card_dyckDSet d hd)) ⟨a, _⟩)

/-- Perfect matching on `Fin n ⊕ Fin n` swapping `Sum.inl k` and `Sum.inr k`. -/
def sumSwapMatching (n : ℕ) : TauCeti.PerfectMatching (Fin n ⊕ Fin n) :=
  ⟨Equiv.sumComm (Fin n) (Fin n),
   TauCeti.isPerfectMatching_iff.mpr ⟨fun x ↦ by cases x <;> rfl,
     fun x h ↦ by cases x <;> simp at h⟩⟩

/-- Non-nesting perfect matching on `Fin (2 * n)` obtained from a Dyck word `d` of semilength `n`
by pairing the `k`-th `U` with the `k`-th `D`. -/
def dyckWordToMatching {n : ℕ} (d : DyckWord) (hd : d.semilength = n) :
    TauCeti.PerfectMatching (Fin (2 * n)) :=
  TauCeti.PerfectMatching.congr (dyckSumEquiv d hd) (sumSwapMatching n)

private lemma dyckWordToMatching_apply_dyckUEmb {n : ℕ} (d : DyckWord) (hd : d.semilength = n)
    (k : Fin n) : (dyckWordToMatching d hd).val (dyckUEmb d hd k) = dyckDEmb d hd k := by
  have hinl : dyckSumEquiv d hd (.inl k) = dyckUEmb d hd k := rfl
  have hinr : dyckSumEquiv d hd (.inr k) = dyckDEmb d hd k := rfl
  rw [← hinl, dyckWordToMatching, TauCeti.PerfectMatching.congr_val_apply_apply]
  have hs : (sumSwapMatching n).val (.inl k) = .inr k := rfl
  rw [hs, hinr]

private lemma dyckWordToMatching_apply_dyckDEmb {n : ℕ} (d : DyckWord) (hd : d.semilength = n)
    (k : Fin n) : (dyckWordToMatching d hd).val (dyckDEmb d hd k) = dyckUEmb d hd k := by
  rw [(dyckWordToMatching d hd).apply_eq_comm, dyckWordToMatching_apply_dyckUEmb]

private lemma isNonNesting_dyckWordToMatching {n : ℕ} (d : DyckWord) (hd : d.semilength = n) :
    IsNonNesting (dyckWordToMatching d hd) := by
  rw [isNonNesting_iff]
  intro a b ha hb hab
  obtain ⟨x, rfl⟩ := (dyckSumEquiv d hd).surjective a
  obtain ⟨y, rfl⟩ := (dyckSumEquiv d hd).surjective b
  rcases x with i | i
  · change dyckUEmb d hd i < _ at ha
    rcases y with j | j
    · change dyckUEmb d hd i < dyckUEmb d hd j at hab
      change (dyckWordToMatching d hd).val (dyckUEmb d hd i) <
        (dyckWordToMatching d hd).val (dyckUEmb d hd j)
      rw [dyckWordToMatching_apply_dyckUEmb, dyckWordToMatching_apply_dyckUEmb]
      exact (dyckDEmb d hd).strictMono ((dyckUEmb d hd).lt_iff_lt.mp hab)
    · change dyckDEmb d hd j < (dyckWordToMatching d hd).val (dyckDEmb d hd j) at hb
      rw [dyckWordToMatching_apply_dyckDEmb] at hb
      exact False.elim (lt_asymm hb (dyckUEmb_lt_dyckDEmb d hd j))
  · change dyckDEmb d hd i < (dyckWordToMatching d hd).val (dyckDEmb d hd i) at ha
    rw [dyckWordToMatching_apply_dyckDEmb] at ha
    exact False.elim (lt_asymm ha (dyckUEmb_lt_dyckDEmb d hd i))

private lemma dyckWord_left_inv (n : ℕ)
    (x : {D : TauCeti.PerfectMatching (Fin (2 * n)) // IsNonNesting D}) :
    ⟨dyckWordToMatching (matchingToDyckWord x.1) (semilength_matchingToDyckWord x.1),
      isNonNesting_dyckWordToMatching (matchingToDyckWord x.1)
        (semilength_matchingToDyckWord x.1)⟩ = x := by
  apply Subtype.ext; symm
  let d := matchingToDyckWord x.1; let hd := semilength_matchingToDyckWord x.1
  refine TauCeti.PerfectMatching.ext_of_eqOn (s := (openerFinset x.1 : Set (Fin (2 * n))))
    (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_coe, mem_openerFinset, not_lt] at ha
    rw [Finset.mem_coe, mem_openerFinset, x.1.apply_apply]
    exact ha.lt_of_ne (x.1.apply_ne a)
  · have hU_eq : dyckUSet d hd = openerFinset x.1 := by
      ext c; simp only [dyckUSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_openerFinset]
      change (List.ofFn (matchingDyckStep x.1))[c.1] = DyckStep.U ↔ c < x.1.val c
      rw [List.getElem_ofFn, matchingDyckStep_eq_U_iff]
    have hD_eq : dyckDSet d hd = closerFinset x.1 := by
      ext c; simp only [dyckDSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_closerFinset]
      change (List.ofFn (matchingDyckStep x.1))[c.1] = DyckStep.D ↔ x.1.val c < c
      rw [List.getElem_ofFn, matchingDyckStep_eq_D_iff]
    have hu_emb : dyckUEmb d hd = openerEmb x.1 := by
      rw [dyckUEmb, openerEmb]
      refine (Finset.orderEmbOfFin_unique' (card_dyckUSet d hd)
        (f := openerEmb x.1) fun k ↦ ?_).symm
      rw [hU_eq]; exact Finset.orderEmbOfFin_mem (openerFinset x.1) (card_openerFinset x.1) k
    have hd_emb : (fun k : Fin n ↦ x.1.val (openerEmb x.1 k)) = dyckDEmb d hd := by
      refine Finset.orderEmbOfFin_unique (card_dyckDSet d hd) (fun k ↦ ?_) (fun i j hij ↦ ?_)
      · rw [hD_eq, mem_closerFinset, x.1.apply_apply]; exact openerEmb_lt_apply x.1 k
      · exact (isNonNesting_iff x.1).mp x.2 (openerEmb_lt_apply x.1 i)
          (openerEmb_lt_apply x.1 j) ((openerEmb x.1).strictMono hij)
    obtain ⟨i, hi⟩ := (openerIso x.1).surjective ⟨a, ha⟩
    have ha_eq : a = openerEmb x.1 i := (congrArg Subtype.val hi).symm
    rw [ha_eq]
    have hpartner : x.1.val (openerEmb x.1 i) = dyckDEmb d hd i := congrFun hd_emb i
    rw [hpartner, ← congrArg (fun e ↦ e i) hu_emb, dyckWordToMatching_apply_dyckUEmb]

private lemma dyckWord_right_inv (n : ℕ) (p : {d : DyckWord // d.semilength = n}) :
    (⟨matchingToDyckWord (dyckWordToMatching p.1 p.2),
      semilength_matchingToDyckWord (dyckWordToMatching p.1 p.2)⟩ :
        {d : DyckWord // d.semilength = n}) = p := by
  apply Subtype.ext; ext1
  change List.ofFn (matchingDyckStep (dyckWordToMatching p.1 p.2)) = p.1.toList
  rw [← list_ofFn_dyckStepAt p.1 p.2]; congr 1; ext a
  obtain ⟨x, rfl⟩ := (dyckSumEquiv p.1 p.2).surjective a
  rcases x with k | k
  · change matchingDyckStep (dyckWordToMatching p.1 p.2) (dyckUEmb p.1 p.2 k) =
      dyckStepAt p.1 p.2 (dyckUEmb p.1 p.2 k)
    rw [dyckStepAt_dyckUEmb, matchingDyckStep_eq_U_iff, dyckWordToMatching_apply_dyckUEmb]
    exact dyckUEmb_lt_dyckDEmb p.1 p.2 k
  · change matchingDyckStep (dyckWordToMatching p.1 p.2) (dyckDEmb p.1 p.2 k) =
      dyckStepAt p.1 p.2 (dyckDEmb p.1 p.2 k)
    rw [dyckStepAt_dyckDEmb, matchingDyckStep_eq_D_iff, dyckWordToMatching_apply_dyckDEmb]
    exact dyckUEmb_lt_dyckDEmb p.1 p.2 k

/-- Explicit equivalence between non-nesting (`1221`-avoiding) perfect matchings on `Fin (2 * n)`
and Dyck words of semilength `n`: forward sends openers to `U` and closers to `D`, while the
inverse pairs the `k`-th `U` with the `k`-th `D`. -/
def nonNestingEquivDyckWord (n : ℕ) :
    {D : TauCeti.PerfectMatching (Fin (2 * n)) // IsNonNesting D} ≃
      {d : DyckWord // d.semilength = n} where
  toFun x := ⟨matchingToDyckWord x.1, by exact semilength_matchingToDyckWord x.1⟩
  invFun p := ⟨dyckWordToMatching p.1 p.2, by exact isNonNesting_dyckWordToMatching p.1 p.2⟩
  left_inv := by exact dyckWord_left_inv n
  right_inv := by exact dyckWord_right_inv n

/-- The underlying step list of `nonNestingEquivDyckWord n x` is
`List.ofFn (matchingDyckStep x.1)`. -/
@[simp] theorem toList_nonNestingEquivDyckWord {n : ℕ}
    (x : {D : TauCeti.PerfectMatching (Fin (2 * n)) // IsNonNesting D}) :
    (nonNestingEquivDyckWord n x).1.toList = List.ofFn (matchingDyckStep x.1) := (rfl)

/-- **Corollary `\label{nonnesting cor}` (lines 826–832, Catalan form)**: the interval
`[⊥, 12⋯n 12⋯n]` in `BL(2^n)` has cardinality `catalan n`. -/
theorem card_Icc_bot_permMatchingMid_eq_catalan (n : ℕ) :
    Fintype.card (Set.Icc (⊥ : Barcode (uniformTwo n) (uniformTwo_pos n)) (permMatchingMid n)) =
      catalan n := by
  have heq : Set.Icc (⊥ : Barcode (uniformTwo n) (uniformTwo_pos n)) (permMatchingMid n) ≃
      {d : DyckWord // d.semilength = n} :=
    ((Equiv.subtypeEquivRight fun s ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨bot_le, h⟩⟩).trans
      ((barcodeTwoEquivPerfectMatching n).subtypeEquiv fun s ↦ by
        rw [isNonNesting_iff_mem_Iic])).trans (nonNestingEquivDyckWord n)
  rw [Fintype.card_congr heq, DyckWord.card_dyckWord_semilength_eq_catalan]

/-- **Corollary `\label{nonnesting cor}` (lines 826–832, central binomial form)**: the interval
`[⊥, 12⋯n 12⋯n]` in `BL(2^n)` has cardinality `(2 * n).choose n / (n + 1)`. -/
theorem card_Icc_bot_permMatchingMid_eq_centralBinom_div (n : ℕ) :
    Fintype.card (Set.Icc (⊥ : Barcode (uniformTwo n) (uniformTwo_pos n)) (permMatchingMid n)) =
      (2 * n).choose n / (n + 1) := by
  rw [card_Icc_bot_permMatchingMid_eq_catalan, catalan_eq_centralBinom_div,
    Nat.centralBinom_eq_two_mul_choose]

/-- There are `catalan n` non-nesting (`1221`-avoiding) perfect matchings on `Fin (2 * n)`. -/
theorem card_isNonNesting (n : ℕ) :
    Fintype.card {D : TauCeti.PerfectMatching (Fin (2 * n)) // IsNonNesting D} = catalan n := by
  rw [Fintype.card_congr (nonNestingEquivDyckWord n), DyckWord.card_dyckWord_semilength_eq_catalan]

end NonNestingMatchings

/-! ### Concrete witnesses at `n = 2` and `n = 3` -/

section Witnesses

private lemma bot_lt_permMatchingMid {n : ℕ} (hn : 1 < n) :
    (⊥ : Barcode (uniformTwo n) (uniformTwo_pos n)) < permMatchingMid n := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  let p : Fin (∑ i, uniformTwo n i) := (finCongr (sum_uniformTwo n)).symm ⟨1, by omega⟩
  have hp_lt : p.1 < n := by
    dsimp only [p]; simp only [finCongr_symm, finCongr_apply, Fin.val_cast]; exact hn
  have hw := congrArg (fun s : Barcode (uniformTwo n) (uniformTwo_pos n) ↦ s.word p) h
  rw [bot_word, permMatchingMid_word_apply_lt p hp_lt] at hw
  have hp_sig : p = finSigmaFinEquiv ⟨⟨0, by omega⟩, 1⟩ := by
    apply Fin.ext; rw [val_finSigmaFinEquiv_eq_sum_Iio]
    have h0 : ∑ k ∈ Finset.Iio (⟨0, by omega⟩ : Fin n), uniformTwo n k = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        absurd (Fin.lt_def.mp (Finset.mem_Iio.mp hk)) (Nat.not_lt_zero _)
    dsimp only [p]; rw [h0, val_one_uniformTwo]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, zero_add]
  have hw' : blockLabel (uniformTwo n) (finSigmaFinEquiv ⟨⟨0, by omega⟩, 1⟩) = ⟨p.1, hp_lt⟩ := by
    rw [← hp_sig]; exact hw
  rw [blockLabel_finSigmaFinEquiv] at hw'
  have hv := congrArg Fin.val hw'
  dsimp only [p] at hv; simp only [finCongr_symm, finCongr_apply, Fin.val_cast] at hv; omega

private lemma permMatchingMid_lt_top {n : ℕ} (hn : 1 < n) :
    permMatchingMid n < (⊤ : Barcode (uniformTwo n) (uniformTwo_pos n)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  let p : Fin (∑ i, uniformTwo n i) := (finCongr (sum_uniformTwo n)).symm ⟨n, by omega⟩
  have hp_ge : n ≤ p.1 := by
    dsimp only [p]; simp only [finCongr_symm, finCongr_apply, Fin.val_cast, le_refl]
  have hw := congrArg (fun s : Barcode (uniformTwo n) (uniformTwo_pos n) ↦ s.word p) h
  rw [permMatchingMid_word_apply_ge p hp_ge, top_barcodeTwo_eq] at hw
  dsimp only at hw; rw [dite_eq_right (not_lt.mpr hp_ge)] at hw
  have hv := congrArg Fin.val hw
  dsimp only [p] at hv; simp only [finCongr_symm, finCongr_apply, Fin.val_cast] at hv; omega

/-- At `n = 2`, `BL(2, 2)` has `3` elements, `[1212, 1221]` has `2! = 2` elements, and
`[1122, 1212]` has `catalan 2 = 2` elements. -/
theorem witnesses_card_two :
    Fintype.card (Barcode (uniformTwo 2) (uniformTwo_pos 2)) = 3 ∧
    Fintype.card (Set.Icc (permMatchingMid 2) (⊤ : Barcode (uniformTwo 2) (uniformTwo_pos 2))) = 2 ∧
    Fintype.card (Set.Icc (⊥ : Barcode (uniformTwo 2) (uniformTwo_pos 2)) (permMatchingMid 2)) =
      2 := by
  rw [card_barcodeTwo, card_Icc_permMatchingMid_top, card_Icc_bot_permMatchingMid_eq_catalan,
    catalan_two]
  exact ⟨by decide, rfl, rfl⟩

/-- At `n = 3`, `BL(2, 2, 2)` has `15` elements, `[123123, 123321]` has `3! = 6` elements, and
`[112233, 123123]` has `catalan 3 = 5` elements. -/
theorem witnesses_card_three :
    Fintype.card (Barcode (uniformTwo 3) (uniformTwo_pos 3)) = 15 ∧
    Fintype.card (Set.Icc (permMatchingMid 3) (⊤ : Barcode (uniformTwo 3) (uniformTwo_pos 3))) = 6 ∧
    Fintype.card (Set.Icc (⊥ : Barcode (uniformTwo 3) (uniformTwo_pos 3)) (permMatchingMid 3)) =
      5 := by
  rw [card_barcodeTwo, card_Icc_permMatchingMid_top, card_Icc_bot_permMatchingMid_eq_catalan,
    catalan_three]
  exact ⟨by decide, rfl, rfl⟩

/-- Separation witness at `n = 2`: `⊥ < permMatchingMid 2 < ⊤`, with `⊥` non-nesting but not
permutational, `⊤` permutational but not non-nesting, and `permMatchingMid 2` both. -/
theorem witness_separation_two :
    (⊥ : Barcode (uniformTwo 2) (uniformTwo_pos 2)) < permMatchingMid 2 ∧
    permMatchingMid 2 < (⊤ : Barcode (uniformTwo 2) (uniformTwo_pos 2)) ∧
    IsNonNesting (barcodeTwoEquivPerfectMatching 2 ⊥) ∧
    ¬ IsPermutational (barcodeTwoEquivPerfectMatching 2 ⊥) ∧
    IsPermutational (barcodeTwoEquivPerfectMatching 2 ⊤) ∧
    ¬ IsNonNesting (barcodeTwoEquivPerfectMatching 2 ⊤) ∧
    IsPermutational (barcodeTwoEquivPerfectMatching 2 (permMatchingMid 2)) ∧
    IsNonNesting (barcodeTwoEquivPerfectMatching 2 (permMatchingMid 2)) := by
  have hbot := bot_lt_permMatchingMid (n := 2) (by decide)
  have hmid := permMatchingMid_lt_top (n := 2) (by decide)
  refine ⟨hbot, hmid, (isNonNesting_iff_mem_Iic ⊥).mpr bot_le, ?_,
    (isPermutational_iff_mem_Icc ⊤).mpr ⟨le_top, le_rfl⟩, ?_,
    (isPermutational_iff_mem_Icc (permMatchingMid 2)).mpr ⟨le_rfl, le_top⟩,
    (isNonNesting_iff_mem_Iic (permMatchingMid 2)).mpr le_rfl⟩
  · rw [isPermutational_iff_mem_Icc]; exact fun ⟨hle, _⟩ ↦ hbot.not_ge hle
  · rw [isNonNesting_iff_mem_Iic]; exact fun hle ↦ hmid.not_ge hle

/-- Concrete barcode `122313 ∈ BL(2, 2, 2)` witnessing that for `n = 3` not every matching is
permutational or non-nesting. -/
def exampleGapThree : Barcode (uniformTwo 3) (uniformTwo_pos 3) where
  word := ![0, 1, 1, 2, 0, 2] ∘ finCongr (sum_uniformTwo 3)
  count_eq' := by
    exact count_eq_of_pairs ![0, 1, 1, 2, 0, 2] ![0, 1, 3] ![4, 2, 5] (by decide) (by decide)
  firstOcc_strictMono' := by
    exact firstOcc_strictMono_of_pairs ![0, 1, 3] ![4, 2, 5] (by decide) (by decide) (by decide)

/-- Separation witness at `n = 3`: `⊥ < permMatchingMid 3 < ⊤`, and `exampleGapThree` (`122313`)
is neither permutational nor non-nesting (`¬ permMatchingMid 3 ≤ exampleGapThree` and
`¬ exampleGapThree ≤ permMatchingMid 3`). -/
theorem witness_separation_three :
    (⊥ : Barcode (uniformTwo 3) (uniformTwo_pos 3)) < permMatchingMid 3 ∧
    permMatchingMid 3 < (⊤ : Barcode (uniformTwo 3) (uniformTwo_pos 3)) ∧
    ¬ IsPermutational (barcodeTwoEquivPerfectMatching 3 exampleGapThree) ∧
    ¬ IsNonNesting (barcodeTwoEquivPerfectMatching 3 exampleGapThree) := by
  refine ⟨bot_lt_permMatchingMid (n := 3) (by decide), permMatchingMid_lt_top (n := 3) (by decide),
    ?_, ?_⟩
  · rw [isPermutational_iff_mem_Icc]; rintro ⟨hle, _⟩
    have hmid := permMatchingMid_le_iff.mp hle 1 2
    have hf1 := (fiberEmb_of_pairs exampleGapThree rfl ![0, 1, 3] ![4, 2, 5]
      (by decide) (by decide) 1).2
    have hf2 := (fiberEmb_of_pairs exampleGapThree rfl ![0, 1, 3] ![4, 2, 5]
      (by decide) (by decide) 2).1
    rw [hf1, hf2, Fin.lt_def] at hmid; simp at hmid
  · rw [isNonNesting_iff_mem_Iic]; intro hle
    have hle' := le_permMatchingMid_iff.mp hle (by decide : (0 : Fin 3) < 1)
    have hf0 := (fiberEmb_of_pairs exampleGapThree rfl ![0, 1, 3] ![4, 2, 5]
      (by decide) (by decide) 0).2
    have hf1 := (fiberEmb_of_pairs exampleGapThree rfl ![0, 1, 3] ![4, 2, 5]
      (by decide) (by decide) 1).2
    rw [hf0, hf1, Fin.lt_def] at hle'; simp at hle'

end Witnesses

end Papers.arxiv_2312_08705
