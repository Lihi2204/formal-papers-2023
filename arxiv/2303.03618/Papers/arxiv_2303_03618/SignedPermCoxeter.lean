module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Li, Suho Oh, Edward Richmond, Grace
   Yan, Kimberley You, "Demazure Product of Permutations and Hopping", arXiv:2303.03618,
   https://arxiv.org/abs/2303.03618, DOI: https://doi.org/10.37236/11983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.Monoid
public import TauCeti.GroupTheory.Perm.Coxeter
public import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# Type B Coxeter Structure on Signed Permutations and Unfolding

This module realizes the hyperoctahedral group `SignedPerm n` as a Coxeter system of type $B_n$
(`CoxeterMatrix.B n`) with simple reflections `simpleB n i` (obtained by conjugating
`SignedPerm.coxeterSystem n` by coordinate reversal), constructs the unfolding embedding
`unfoldB n : SignedPerm n →* Equiv.Perm (Fin (2 * n))` and its left inverse `foldB n`, proves the
type $B$ Demazure unfolding identity (`unfoldB_demazureMul`, `demazureMul_signedPerm_eq_foldB`),
and establishes the cyclic-block decomposition `cycB` of signed permutations.

## Main declarations

- `Papers.arxiv_2303_03618.simpleB`: the $n$ simple reflections $s_0, \dots, s_{n-1}$ of
  `SignedPerm n`, where $s_i$ swaps $i$ and $i+1$ for $i < n - 1$ and $s_{n-1}$ flips the sign at
  coordinate $n - 1$.
- `Papers.arxiv_2303_03618.unfoldB`, `Papers.arxiv_2303_03618.foldB`: the centrosymmetric
  embedding `SignedPerm n →* Equiv.Perm (Fin (2 * n))` under the order
  $0 < 1 < \dots < n-1 < \mathrm{rev}(n-1) < \dots < \mathrm{rev}(0)$ and its folding inverse.
- `Papers.arxiv_2303_03618.lengthB`, `Papers.arxiv_2303_03618.signedPermCoxeterSystem`:
  type $B_n$ Coxeter length and `CoxeterSystem (CoxeterMatrix.B n) (SignedPerm n)` constructed by
  conjugating `SignedPerm.coxeterSystem n` by coordinate reversal (`Fin.revPerm`).
- `Papers.arxiv_2303_03618.unfoldB_demazureMul`,
  `Papers.arxiv_2303_03618.demazureMul_signedPerm_eq_foldB`: compatibility of Demazure
  multiplication on `SignedPerm n` with unfolding into `Equiv.Perm (Fin (2 * n))`.
- `Papers.arxiv_2303_03618.foldIdxB`, `Papers.arxiv_2303_03618.cycB`,
  `Papers.arxiv_2303_03618.cycProdB`, `Papers.arxiv_2303_03618.cycSuffixB`,
  `Papers.arxiv_2303_03618.existsUnique_cycProdB`: folded generator indices, type $B$ cyclic
  shift blocks $\mathrm{C}^B_{a,b}$, unique inversion-sequence decomposition, and suffix
  order-preservation.

## Source correspondence

Corresponds to Section 4 (Part 1) of Tina Li, Suho Oh, Edward Richmond, Grace Yan, Kimberley You,
*Demazure product of permutations and hopping*, `arXiv:2303.03618` (2024):
- Equation `\label{eqn:BtoA}`: `simpleB`, `unfoldB`, `unfoldB_simpleB_lt`, `unfoldB_simpleB_last`,
  `foldB`, `foldB_unfoldB`, `unfoldB_foldB`, `unfold_example_finFour`.
- Lemma `\label{lem:b_unfold}`: `signedPermCoxeterSystem`,
  `unfoldB_demazureMul`, `demazureMul_signedPerm_eq_foldB`.
- Cyclic block definition and unique decomposition (`\mathrm{C}^B_{a,b}`): `foldIdxB`, `cycB`,
  `unfoldB_cycB`, `cycProdB`, `cycSuffixB`, `existsUnique_cycProdB`,
  `unfoldB_cycSuffixB_order_iff`, `cycB_example_finSeven`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2303_03618

open TauCeti TauCeti.BraidGroup

section SimpleAndUnfold

private def castPos (n : ℕ) (k : Fin n) : Fin (2 * n) :=
  ⟨k.val, by omega⟩

@[simp] private lemma val_castPos (n : ℕ) (k : Fin n) : (castPos n k : ℕ) = k.val := rfl

@[simp] private lemma castPos_inj {n : ℕ} {a b : Fin n} :
    castPos n a = castPos n b ↔ a = b :=
  ⟨fun h ↦ Fin.ext (congrArg (Fin.val (n := 2 * n)) h), congrArg (castPos n)⟩

@[simp] private lemma rev_castPos_ne_castPos {n : ℕ} (a b : Fin n) :
    Fin.rev (castPos n a) ≠ castPos n b := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_rev, val_castPos] at this
  omega

/-- The `i`-th simple reflection of the type-$B_n$ Coxeter group `SignedPerm n`: for `i < n - 1`
it swaps coordinates `i` and `i + 1` with all signs `false`, and for `i = n - 1` it is the
identity permutation flipping the sign at coordinate `n - 1`. -/
def simpleB (n : ℕ) (i : Fin n) : SignedPerm n :=
  if _h : i.val < n - 1 then
    ⟨Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, fun _ ↦ false⟩
  else
    ⟨1, fun k ↦ decide (k = i)⟩

/-- Definitional unfolding of `simpleB n i`. -/
theorem simpleB_def (n : ℕ) (i : Fin n) :
    simpleB n i = if _h : i.val < n - 1 then
      ⟨Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, fun _ ↦ false⟩
    else
      ⟨1, fun k ↦ decide (k = i)⟩ := (rfl)

/-- For `i < n - 1`, `simpleB n i` is the adjacent transposition swapping `i` and `i + 1`. -/
theorem simpleB_lt (n : ℕ) {i : Fin n} (hi : i.val < n - 1) :
    simpleB n i = ⟨Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, fun _ ↦ false⟩ := by
  rw [simpleB_def, dite_eq_left hi]

/-- For `0 < n`, `simpleB n ⟨n - 1, _⟩` negates coordinate `n - 1` without permuting entries. -/
theorem simpleB_last (n : ℕ) (hn : 0 < n) :
    simpleB n ⟨n - 1, by omega⟩ = ⟨1, fun k ↦ decide (k = ⟨n - 1, by omega⟩)⟩ := by
  have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).val < n - 1 := by
    change ¬ n - 1 < n - 1
    exact Nat.lt_irrefl _
  rw [simpleB_def, dite_eq_right hnot]

/-- Every simple reflection `simpleB n i` is an involution. -/
@[simp, grind =] theorem simpleB_mul_self (n : ℕ) (i : Fin n) :
    simpleB n i * simpleB n i = 1 := by
  rw [simpleB_def]
  split_ifs with hi
  · exact SignedPerm.ext (Equiv.swap_mul_self _ _) (funext fun _ ↦ rfl)
  · refine SignedPerm.ext (mul_one _) (funext fun k ↦ ?_)
    change (decide (k = i) ^^ decide (k = i)) = false
    exact Bool.xor_self _

private def unfoldFun (n : ℕ) (w : SignedPerm n) (x : Fin (2 * n)) : Fin (2 * n) :=
  if h : x.val < n then
    let k : Fin n := ⟨x.val, h⟩
    if w.sign k then Fin.rev (castPos n (w.perm k)) else castPos n (w.perm k)
  else
    let k : Fin n := ⟨2 * n - 1 - x.val, by omega⟩
    if w.sign k then castPos n (w.perm k) else Fin.rev (castPos n (w.perm k))

private lemma unfoldFun_castPos (n : ℕ) (w : SignedPerm n) (k : Fin n) :
    unfoldFun n w (castPos n k) =
      if w.sign k then Fin.rev (castPos n (w.perm k)) else castPos n (w.perm k) := by
  rw [unfoldFun, dite_eq_left (show (castPos n k).val < n from k.isLt)]
  rfl

private lemma unfoldFun_rev_castPos (n : ℕ) (w : SignedPerm n) (k : Fin n) :
    unfoldFun n w (Fin.rev (castPos n k)) =
      if w.sign k then castPos n (w.perm k) else Fin.rev (castPos n (w.perm k)) := by
  have h1 : ¬ (Fin.rev (castPos n k)).val < n := by simp; omega
  have h2 : (⟨2 * n - 1 - (Fin.rev (castPos n k)).val, by simp; omega⟩ : Fin n) = k := by
    ext; simp; omega
  rw [unfoldFun, dite_eq_right h1, h2]

private lemma unfoldFun_rev (n : ℕ) (w : SignedPerm n) (x : Fin (2 * n)) :
    unfoldFun n w (Fin.rev x) = Fin.rev (unfoldFun n w x) := by
  by_cases hx : x.val < n
  · have heq : x = castPos n ⟨x.val, hx⟩ := Fin.ext rfl
    rw [heq, unfoldFun_rev_castPos, unfoldFun_castPos]; split_ifs <;> simp
  · have heq : x = Fin.rev (castPos n ⟨2 * n - 1 - x.val, by omega⟩) := by ext; simp; omega
    rw [heq, Fin.rev_rev, unfoldFun_castPos, unfoldFun_rev_castPos]; split_ifs <;> simp

private lemma unfoldFun_inv_apply (n : ℕ) (w : SignedPerm n) (x : Fin (2 * n)) :
    unfoldFun n w⁻¹ (unfoldFun n w x) = x := by
  by_cases hx : x.val < n
  · have heq : x = castPos n ⟨x.val, hx⟩ := Fin.ext rfl
    rw [heq, unfoldFun_castPos]
    by_cases hs : w.sign ⟨x.val, hx⟩ = true
    · simp [hs, unfoldFun_rev_castPos]
    · simp [hs, unfoldFun_castPos]
  · have heq : x = Fin.rev (castPos n ⟨2 * n - 1 - x.val, by omega⟩) := by ext; simp; omega
    rw [heq, unfoldFun_rev_castPos]
    by_cases hs : w.sign ⟨2 * n - 1 - x.val, by omega⟩ = true
    · simp [hs, unfoldFun_castPos]
    · simp [hs, unfoldFun_rev_castPos]

private lemma unfoldFun_mul (n : ℕ) (a b : SignedPerm n) (x : Fin (2 * n)) :
    unfoldFun n (a * b) x = unfoldFun n a (unfoldFun n b x) := by
  suffices hcast : ∀ k : Fin n,
      unfoldFun n (a * b) (castPos n k) = unfoldFun n a (unfoldFun n b (castPos n k)) by
    by_cases hx : x.val < n
    · exact hcast ⟨x.val, hx⟩
    · have heq : x = Fin.rev (castPos n ⟨2 * n - 1 - x.val, by omega⟩) := by ext; simp; omega
      rw [heq, unfoldFun_rev, unfoldFun_rev, unfoldFun_rev, hcast]
  intro k
  rw [unfoldFun_castPos, unfoldFun_castPos]
  simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, SignedPerm.mul_sign]
  by_cases hb : b.sign k = true
  · simp only [hb, ↓reduceIte, unfoldFun_rev_castPos, Bool.xor_true]
    by_cases ha : a.sign (b.perm k) = true <;> simp [ha]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, unfoldFun_castPos, Bool.xor_false]

/-- The centrosymmetric unfolding embedding `SignedPerm n →* Equiv.Perm (Fin (2 * n))` sending
`k < n` (`+k`) to `w.perm k` if `w.sign k = false` and `Fin.rev (w.perm k)` if `w.sign k = true`,
and commuting with `Fin.rev`. -/
def unfoldB (n : ℕ) : SignedPerm n →* Equiv.Perm (Fin (2 * n)) where
  toFun w :=
    { toFun := unfoldFun n w
      invFun := unfoldFun n w⁻¹
      left_inv := unfoldFun_inv_apply n w
      right_inv x := by simpa only [inv_inv] using unfoldFun_inv_apply n w⁻¹ x }
  map_one' := Equiv.Perm.ext fun x ↦ by
    by_cases hx : x.val < n
    · have heq : x = castPos n ⟨x.val, hx⟩ := Fin.ext rfl
      change unfoldFun n 1 x = x; rw [heq, unfoldFun_castPos]; simp
    · have heq : x = Fin.rev (castPos n ⟨2 * n - 1 - x.val, by omega⟩) := by ext; simp; omega
      change unfoldFun n 1 x = x; rw [heq, unfoldFun_rev_castPos]; simp
  map_mul' a b := Equiv.Perm.ext fun x ↦ unfoldFun_mul n a b x

/-- Evaluation of `unfoldB n w` on a positive coordinate index `castPos n k`. -/
private lemma unfoldB_apply_castPos_aux (n : ℕ) (w : SignedPerm n) (k : Fin n) :
    unfoldB n w (castPos n k) =
      if w.sign k then Fin.rev (castPos n (w.perm k)) else castPos n (w.perm k) :=
  unfoldFun_castPos n w k

/-- Evaluation of `unfoldB n w` on a positive coordinate index `k : Fin n`. -/
theorem unfoldB_apply_castPos (n : ℕ) (w : SignedPerm n) (k : Fin n) :
    unfoldB n w ⟨k.val, by omega⟩ =
      if w.sign k then Fin.rev ⟨(w.perm k).val, by omega⟩ else ⟨(w.perm k).val, by omega⟩ :=
  unfoldFun_castPos n w k

/-- Centrosymmetry of `unfoldB n w`: it commutes with `Fin.rev`. -/
theorem unfoldB_apply_rev (n : ℕ) (w : SignedPerm n) (x : Fin (2 * n)) :
    unfoldB n w (Fin.rev x) = Fin.rev (unfoldB n w x) :=
  unfoldFun_rev n w x

/-- `unfoldB n : SignedPerm n →* Equiv.Perm (Fin (2 * n))` is injective. -/
theorem unfoldB_injective (n : ℕ) : Function.Injective (unfoldB n) := by
  intro a b hab
  have hcast : ∀ k : Fin n, a.perm k = b.perm k ∧ a.sign k = b.sign k := by
    intro k
    have hk := DFunLike.congr_fun hab ⟨k.val, by omega⟩
    rw [unfoldB_apply_castPos, unfoldB_apply_castPos] at hk
    by_cases ha : a.sign k = true <;> by_cases hb : b.sign k = true
    · simp only [ha, hb, ↓reduceIte, Fin.ext_iff, Fin.val_rev] at hk
      exact ⟨Fin.ext (by omega), ha.trans hb.symm⟩
    · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff, Fin.val_rev] at hk
      omega
    · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff, Fin.val_rev] at hk
      omega
    · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff] at hk
      exact ⟨Fin.ext hk, (Bool.eq_false_iff.mpr ha).trans (Bool.eq_false_iff.mpr hb).symm⟩
  exact SignedPerm.ext (Equiv.Perm.ext fun k ↦ (hcast k).1) (funext fun k ↦ (hcast k).2)

/-- `unfoldB n w = unfoldB n v ↔ w = v`. -/
@[simp, grind =] theorem unfoldB_inj (n : ℕ) {w v : SignedPerm n} :
    unfoldB n w = unfoldB n v ↔ w = v :=
  (unfoldB_injective n).eq_iff

/-- Unfolding of `simpleB n i` for `i < n - 1` is the product of two mirror-image adjacent
transpositions in `Equiv.Perm (Fin (2 * n))`. -/
theorem unfoldB_simpleB_lt (n : ℕ) {i : Fin n} (hi : i.val < n - 1) :
    unfoldB n (simpleB n i) =
      (permCoxeterSystem (2 * n)).simple ⟨i.val, by omega⟩ *
        (permCoxeterSystem (2 * n)).simple ⟨2 * n - 2 - i.val, by omega⟩ := by
  rw [simpleB_lt n hi, permCoxeterSystem_simple, permCoxeterSystem_simple]
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, val_transposition_apply]
  by_cases hx : x.val < n
  · let k : Fin n := ⟨x.val, hx⟩
    have heq : x = ⟨k.val, by omega⟩ := Fin.ext rfl
    rw [heq, unfoldB_apply_castPos]
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := n)), Fin.ext_iff]
    have hxlt := x.isLt
    have hil := i.isLt
    dsimp [k]
    split_ifs <;> omega
  · let k : Fin n := ⟨2 * n - 1 - x.val, by omega⟩
    have heq : x = Fin.rev ⟨k.val, by omega⟩ := by ext; simp [k]; omega
    rw [heq, unfoldB_apply_rev, unfoldB_apply_castPos]
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.swap_apply_def,
      apply_ite (Fin.val (n := n)), Fin.ext_iff, Fin.val_rev, k]
    have hxlt := x.isLt
    have hil := i.isLt
    split_ifs <;> omega

/-- Unfolding of `simpleB n ⟨n - 1, _⟩` for `0 < n` is the middle adjacent transposition of
`Equiv.Perm (Fin (2 * n))`. -/
theorem unfoldB_simpleB_last (n : ℕ) (hn : 0 < n) :
    unfoldB n (simpleB n ⟨n - 1, by omega⟩) =
      (permCoxeterSystem (2 * n)).simple ⟨n - 1, by omega⟩ := by
  rw [simpleB_last n hn, permCoxeterSystem_simple]
  ext x
  simp only [val_transposition_apply]
  by_cases hx : x.val < n
  · let k : Fin n := ⟨x.val, hx⟩
    have heq : x = ⟨k.val, by omega⟩ := Fin.ext rfl
    rw [heq, unfoldB_apply_castPos]
    simp only [decide_eq_true_eq, Equiv.Perm.one_apply, Fin.ext_iff, k]
    have hxlt := x.isLt
    split_ifs <;> simp only [Fin.val_rev] <;> omega
  · let k : Fin n := ⟨2 * n - 1 - x.val, by omega⟩
    have heq : x = Fin.rev ⟨k.val, by omega⟩ := by ext; simp [k]; omega
    rw [heq, unfoldB_apply_rev, unfoldB_apply_castPos]
    simp only [decide_eq_true_eq, Equiv.Perm.one_apply, apply_ite (Fin.rev (n := 2 * n)),
      Fin.rev_rev, Fin.ext_iff, Fin.val_rev, k]
    have hxlt := x.isLt
    split_ifs <;> simp only [Fin.val_rev] <;> omega

private def foldPermFun (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (k : Fin n) : Fin n :=
  if h : (σ (castPos n k)).val < n then ⟨(σ (castPos n k)).val, h⟩
  else ⟨2 * n - 1 - (σ (castPos n k)).val, by omega⟩

private def foldSignFun (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (k : Fin n) : Bool :=
  decide ¬ (σ (castPos n k)).val < n

/-- Folding a permutation `σ : Equiv.Perm (Fin (2 * n))` back into `SignedPerm n` when its
folded coordinate map is bijective (such as on centrosymmetric permutations), defaulting to `1`
otherwise. -/
noncomputable def foldB (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : SignedPerm n :=
  if h : Function.Bijective (foldPermFun n σ) then
    ⟨Equiv.ofBijective (foldPermFun n σ) h, foldSignFun n σ⟩
  else
    1

/-- Folding after unfolding recovers the original signed permutation. -/
@[simp, grind =] theorem foldB_unfoldB (n : ℕ) (w : SignedPerm n) :
    foldB n (unfoldB n w) = w := by
  have hp : foldPermFun n (unfoldB n w) = w.perm := by
    funext k
    apply Fin.ext
    dsimp [foldPermFun]
    by_cases hs : w.sign k = true
    · have hval : (unfoldB n w (castPos n k)).val = 2 * n - 1 - (w.perm k).val := by
        rw [unfoldB_apply_castPos_aux, ite_eq_left hs]
        simp only [Fin.val_rev, val_castPos]
        omega
      have hn : ¬ (unfoldB n w (castPos n k)).val < n := by omega
      rw [dite_eq_right hn]
      dsimp only
      omega
    · have hval : (unfoldB n w (castPos n k)).val = (w.perm k).val := by
        rw [unfoldB_apply_castPos_aux, ite_eq_right hs]
        rfl
      have hn : (unfoldB n w (castPos n k)).val < n := by omega
      rw [dite_eq_left hn]
      exact hval
  have hs : foldSignFun n (unfoldB n w) = w.sign := by
    funext k
    change decide ¬ (unfoldB n w (castPos n k)).val < n = w.sign k
    rw [unfoldB_apply_castPos_aux]
    by_cases hsk : w.sign k = true
    · simp [hsk, castPos]; omega
    · simp [hsk, castPos]
  have hbij : Function.Bijective (foldPermFun n (unfoldB n w)) := hp ▸ w.perm.bijective
  classical
  rw [foldB, dite_eq_left hbij]
  exact SignedPerm.ext (Equiv.Perm.ext fun k ↦ by simp [hp]) hs

/-- Unfolding after folding recovers any centrosymmetric permutation in
`Equiv.Perm (Fin (2 * n))`. -/
theorem unfoldB_foldB (n : ℕ) {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : ∀ x, σ (Fin.rev x) = Fin.rev (σ x)) :
    unfoldB n (foldB n σ) = σ := by
  have hinj : Function.Injective (foldPermFun n σ) := by
    intro k₁ k₂ heq
    have hval : (foldPermFun n σ k₁).val = (foldPermFun n σ k₂).val := congrArg Fin.val heq
    simp only [foldPermFun] at hval
    by_cases h1 : (σ (castPos n k₁)).val < n <;>
      by_cases h2 : (σ (castPos n k₂)).val < n <;>
      simp only [h1, h2, ↓reduceDIte] at hval
    · exact Fin.ext (by
        have := congrArg Fin.val (σ.injective (Fin.ext hval))
        simpa [castPos] using this)
    · exfalso
      have heq' : σ (castPos n k₁) = Fin.rev (σ (castPos n k₂)) := by ext; simp; omega
      rw [← hσ] at heq'
      have hcast := congrArg Fin.val (σ.injective heq')
      simp only [val_castPos, Fin.val_rev] at hcast
      omega
    · exfalso
      have heq' : Fin.rev (σ (castPos n k₁)) = σ (castPos n k₂) := by ext; simp; omega
      rw [← hσ] at heq'
      have hcast := congrArg Fin.val (σ.injective heq')
      simp only [val_castPos, Fin.val_rev] at hcast
      omega
    · have h2n1 : (σ (castPos n k₁)).val < 2 * n := (σ (castPos n k₁)).isLt
      have h2n2 : (σ (castPos n k₂)).val < 2 * n := (σ (castPos n k₂)).isLt
      have h12 : (σ (castPos n k₁)).val = (σ (castPos n k₂)).val := by omega
      have hinjσ := σ.injective (Fin.ext h12)
      exact castPos_inj.mp hinjσ
  have hbij : Function.Bijective (foldPermFun n σ) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  classical
  have hfold : foldB n σ = ⟨Equiv.ofBijective (foldPermFun n σ) hbij, foldSignFun n σ⟩ := by
    rw [foldB, dite_eq_left hbij]
  suffices hcast : ∀ k : Fin n, unfoldB n (foldB n σ) ⟨k.val, by omega⟩ = σ ⟨k.val, by omega⟩ by
    ext x
    by_cases hx : x.val < n
    · have hx_eq : x = ⟨(⟨x.val, hx⟩ : Fin n).val, by omega⟩ := Fin.ext rfl
      rw [hx_eq, hcast ⟨x.val, hx⟩]
    · have heq : x = Fin.rev ⟨2 * n - 1 - x.val, by omega⟩ := by ext; simp; omega
      rw [heq, unfoldB_apply_rev, hcast ⟨2 * n - 1 - x.val, by omega⟩, hσ]
  intro k
  rw [hfold, unfoldB_apply_castPos]
  have hperm_val : ((Equiv.ofBijective (foldPermFun n σ) hbij) k).val =
      (foldPermFun n σ k).val :=
    congrArg Fin.val (Equiv.ofBijective_apply (foldPermFun n σ) hbij k)
  by_cases hk : (σ (castPos n k)).val < n
  · have hsign : foldSignFun n σ k = false := by
      simp [foldSignFun, hk]
    rw [ite_eq_right (by simp [hsign])]
    ext
    change ((Equiv.ofBijective (foldPermFun n σ) hbij) k).val = (σ ⟨k.val, by omega⟩).val
    rw [hperm_val, foldPermFun, dite_eq_left hk]
    rfl
  · have hsign : foldSignFun n σ k = true := by
      simp [foldSignFun, hk]
    rw [ite_eq_left hsign]
    ext
    simp only [Fin.val_rev]
    rw [hperm_val, foldPermFun, dite_eq_right hk]
    dsimp only [castPos]
    have hlt := (σ ⟨k.val, by omega⟩).isLt
    omega

/-- Concrete unfolding example in `B_4` (`[4, -2, 3, -1]` unfolds to
`[4, 7, 3, 8, 1, 6, 2, 5]` in `S_8`, corresponding to `[4, -2, 3, -1, 1, -3, 2, -4]`). -/
theorem unfold_example_finFour :
    let w : SignedPerm 4 :=
      ⟨{ toFun := ![3, 1, 2, 0]
         invFun := ![3, 1, 2, 0]
         left_inv := by decide
         right_inv := by decide }, ![false, true, false, true]⟩
    List.ofFn (fun i : Fin 8 ↦ (unfoldB 4 w i).val) = [3, 6, 2, 7, 0, 5, 1, 4] := by
  decide

end SimpleAndUnfold

section CoxeterSystemB

/-- Reversal automorphism of `SignedPerm n` conjugating coordinates and signs by `Fin.revPerm`. -/
def revConjB (n : ℕ) : SignedPerm n ≃* SignedPerm n where
  toFun w := ⟨Equiv.permCongr Fin.revPerm w.perm, fun k ↦ w.sign k.rev⟩
  invFun w := ⟨Equiv.permCongr Fin.revPerm w.perm, fun k ↦ w.sign k.rev⟩
  left_inv w := SignedPerm.ext (Equiv.Perm.ext fun k ↦ by simp) (funext fun k ↦ by simp)
  right_inv w := SignedPerm.ext (Equiv.Perm.ext fun k ↦ by simp) (funext fun k ↦ by simp)
  map_mul' a b := by
    refine SignedPerm.ext (Equiv.Perm.ext fun k ↦ ?_) (funext fun k ↦ ?_)
    · simp [SignedPerm.mul_perm]
    · simp [SignedPerm.mul_sign]

/-- Explicit formula for `revConjB n w`: conjugates `w.perm` by `Fin.revPerm` and reverses the
sign function. -/
theorem revConjB_apply (n : ℕ) (w : SignedPerm n) :
    revConjB n w = ⟨Equiv.permCongr Fin.revPerm w.perm, fun k ↦ w.sign k.rev⟩ := (rfl)

@[simp] private lemma revConjB_apply_coxeterSimple (n : ℕ) (i : Fin n) :
    revConjB n (SignedPerm.coxeterSimple i) = simpleB n i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    refine SignedPerm.ext (Equiv.Perm.ext fun k ↦ ?_) (funext fun k ↦ ?_)
    · change Equiv.permCongr Fin.revPerm (SignedPerm.coxeterSimple i).perm k =
        (simpleB (m + 1) i).perm k
      refine Fin.lastCases (motive := fun j ↦
          Equiv.permCongr Fin.revPerm (SignedPerm.coxeterSimple j).perm k =
            (simpleB (m + 1) j).perm k) ?_ ?_ i
      · have hlast : Fin.last m = ⟨(m + 1) - 1, by omega⟩ := rfl
        rw [SignedPerm.coxeterSimple_last, SignedPerm.flipGen_perm, hlast,
          simpleB_last (m + 1) (by omega)]
        simp
      · intro j
        rw [SignedPerm.coxeterSimple_castSucc, simpleB_lt (m + 1) (by simp)]
        apply Fin.ext
        rw [Equiv.permCongr_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev,
          SignedPerm.val_swapGen_perm]
        simp only [Equiv.swap_apply_def, apply_ite (Fin.val (n := m + 1)), Fin.ext_iff,
          Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc]
        have hkm := k.isLt
        have hjm := j.isLt
        split_ifs <;> omega
    · change (SignedPerm.coxeterSimple i).sign k.rev = (simpleB (m + 1) i).sign k
      refine Fin.lastCases (motive := fun j ↦
          (SignedPerm.coxeterSimple j).sign k.rev = (simpleB (m + 1) j).sign k) ?_ ?_ i
      · have hlast : Fin.last m = ⟨(m + 1) - 1, by omega⟩ := rfl
        rw [SignedPerm.coxeterSimple_last, SignedPerm.flipGen_sign, hlast,
          simpleB_last (m + 1) (by omega)]
        simp only [decide_eq_decide, Fin.ext_iff, Fin.val_rev]
        have hkm := k.isLt
        change (m + 1 - (k.val + 1) = 0 ↔ k.val = m + 1 - 1)
        omega
      · intro j
        rw [SignedPerm.coxeterSimple_castSucc, SignedPerm.swapGen_sign,
          simpleB_lt (m + 1) (by simp)]

/-- The hyperoctahedral group `SignedPerm n` as a Coxeter system of type $B_n$
(`CoxeterMatrix.B n`) with simple reflections `simpleB n`. -/
noncomputable def signedPermCoxeterSystem (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.B n) (SignedPerm n) :=
  (SignedPerm.coxeterSystem n).map (revConjB n)

/-- The simple reflections of `signedPermCoxeterSystem n` are `simpleB n`. -/
@[simp] theorem signedPermCoxeterSystem_simple (n : ℕ) (i : Fin n) :
    (signedPermCoxeterSystem n).simple i = simpleB n i := by
  rw [signedPermCoxeterSystem, CoxeterSystem.map_simple, SignedPerm.coxeterSystem_simple,
    revConjB_apply_coxeterSimple]

/-- Type-$B_n$ Coxeter length on `SignedPerm n`, equal to `(signedPermCoxeterSystem n).length w`. -/
noncomputable def lengthB (n : ℕ) (w : SignedPerm n) : ℕ :=
  (signedPermCoxeterSystem n).length w

/-- The Coxeter length function of `signedPermCoxeterSystem n` is `lengthB n`. -/
@[simp] theorem signedPermCoxeterSystem_length (n : ℕ) (w : SignedPerm n) :
    (signedPermCoxeterSystem n).length w = lengthB n w := (rfl)

/-- The identity signed permutation has type-$B_n$ length `0`. -/
@[simp] theorem lengthB_one (n : ℕ) : lengthB n 1 = 0 := by
  simp [lengthB]

/-- Every simple reflection `simpleB n i` has type-$B_n$ length `1`. -/
@[simp] theorem lengthB_simpleB (n : ℕ) (i : Fin n) : lengthB n (simpleB n i) = 1 := by
  rw [lengthB, ← signedPermCoxeterSystem_simple, CoxeterSystem.length_simple]

private lemma isRightDescent_revConjB_iff (n : ℕ) (w : SignedPerm n) (i : Fin n) :
    (signedPermCoxeterSystem n).IsRightDescent w i ↔
      (SignedPerm.coxeterSystem n).IsRightDescent (revConjB n w) i := by
  have h1 : (signedPermCoxeterSystem n).length w =
      (SignedPerm.coxeterSystem n).length (revConjB n w) := by
    rw [signedPermCoxeterSystem]
    calc ((SignedPerm.coxeterSystem n).map (revConjB n)).length w
        = ((SignedPerm.coxeterSystem n).map (revConjB n)).length (revConjB n (revConjB n w)) := by
          have : revConjB n (revConjB n w) = w := (revConjB n).right_inv w
          rw [this]
      _ = (SignedPerm.coxeterSystem n).length (revConjB n w) :=
          CoxeterSystem.length_map _ _ _
  have h2 : (signedPermCoxeterSystem n).length (w * (signedPermCoxeterSystem n).simple i) =
      (SignedPerm.coxeterSystem n).length
        (revConjB n w * (SignedPerm.coxeterSystem n).simple i) := by
    have hsi : (signedPermCoxeterSystem n).simple i =
        revConjB n ((SignedPerm.coxeterSystem n).simple i) := by
      rw [signedPermCoxeterSystem, CoxeterSystem.map_simple]
    have hrevw : revConjB n (revConjB n w) = w := (revConjB n).right_inv w
    have hmul : w * (signedPermCoxeterSystem n).simple i =
        revConjB n (revConjB n w * (SignedPerm.coxeterSystem n).simple i) := by
      rw [hsi, map_mul, hrevw]
    rw [hmul, signedPermCoxeterSystem, CoxeterSystem.length_map]
  simp only [CoxeterSystem.IsRightDescent, h1, h2]

/-- Right descent characterization for `signedPermCoxeterSystem n`: `i` is a right descent of `w`
iff `unfoldB n w` reverses the adjacent pair `(i, i + 1)` in `Fin (2 * n)`. -/
theorem isRightDescent_signedPermCoxeterSystem_iff (n : ℕ) (w : SignedPerm n) (i : Fin n) :
    (signedPermCoxeterSystem n).IsRightDescent w i ↔
      unfoldB n w ⟨i.val + 1, by omega⟩ < unfoldB n w ⟨i.val, by omega⟩ := by
  rw [isRightDescent_revConjB_iff]
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hinv_rev : ((SignedPerm.coxeterSystem (m + 1)).IsRightDescent (revConjB (m + 1) w) i ↔
        (SignedPerm.coxeterSystemRev (m + 1)).IsRightDescent (revConjB (m + 1) w) i.rev) := by
      simp only [CoxeterSystem.IsRightDescent, SignedPerm.coxeterSystemRev_length_eq_invCount,
        SignedPerm.coxeterSystem_length_eq_invCount, SignedPerm.coxeterSystemRev_simple,
        SignedPerm.coxeterSystem_simple, SignedPerm.coxeterSimple_def]
    rw [hinv_rev]
    refine Fin.lastCases (motive := fun j ↦
        ((SignedPerm.coxeterSystemRev (m + 1)).IsRightDescent (revConjB (m + 1) w) j.rev ↔
          unfoldB (m + 1) w ⟨j.val + 1, by omega⟩ < unfoldB (m + 1) w ⟨j.val, by omega⟩))
        ?_ ?_ i
    · rw [Fin.rev_last, SignedPerm.isRightDescent_coxeterSystemRev_zero_iff]
      simp only [SignedPerm.isNegative_iff, revConjB, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        Fin.rev_zero]
      have h2 : (⟨(Fin.last m).val + 1, by omega⟩ : Fin (2 * (m + 1))) =
          Fin.rev ⟨(Fin.last m).val, by omega⟩ := by
        ext; simp; omega
      rw [h2, unfoldB_apply_rev, unfoldB_apply_castPos]
      by_cases hs : w.sign (Fin.last m) = true <;> simp [hs, Fin.lt_def] <;> omega
    · intro j
      rw [Fin.rev_castSucc, SignedPerm.isRightDescent_coxeterSystemRev_succ_iff]
      simp only [SignedPerm.signedVal_def, revConjB, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        Equiv.permCongr_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc,
        Fin.rev_rev]
      change _ ↔ unfoldB (m + 1) w ⟨j.succ.val, by omega⟩ <
          unfoldB (m + 1) w ⟨j.castSucc.val, by omega⟩
      rw [unfoldB_apply_castPos, unfoldB_apply_castPos]
      by_cases hs1 : w.sign j.succ = true <;> by_cases hs0 : w.sign j.castSucc = true <;>
        simp only [hs1, hs0, ↓reduceIte, Bool.false_eq_true, Fin.lt_def, Fin.val_rev,
          neg_one_mul, one_mul] <;> omega

/-- Left descent characterization for `signedPermCoxeterSystem n`: `i` is a left descent of `w`
iff `unfoldB n w⁻¹` reverses the adjacent pair `(i, i + 1)` in `Fin (2 * n)`. -/
theorem isLeftDescent_signedPermCoxeterSystem_iff (n : ℕ) (w : SignedPerm n) (i : Fin n) :
    (signedPermCoxeterSystem n).IsLeftDescent w i ↔
      unfoldB n w⁻¹ ⟨i.val + 1, by omega⟩ < unfoldB n w⁻¹ ⟨i.val, by omega⟩ := by
  rw [← CoxeterSystem.isRightDescent_inv_iff, isRightDescent_signedPermCoxeterSystem_iff]

end CoxeterSystemB

section UnfoldDemazure

private lemma length_transposition_pair (n : ℕ) {i : ℕ} (hi : i < n - 1) :
    let j₁ : Fin (2 * n - 1) := ⟨i, by omega⟩
    let j₂ : Fin (2 * n - 1) := ⟨2 * n - 2 - i, by omega⟩
    (permCoxeterSystem (2 * n)).length
        ((permCoxeterSystem (2 * n)).simple j₁ * (permCoxeterSystem (2 * n)).simple j₂) =
      (permCoxeterSystem (2 * n)).length ((permCoxeterSystem (2 * n)).simple j₁) +
        (permCoxeterSystem (2 * n)).length ((permCoxeterSystem (2 * n)).simple j₂) := by
  intro j₁ j₂
  have hnd : ¬ (permCoxeterSystem (2 * n)).IsRightDescent ((permCoxeterSystem (2 * n)).simple j₁)
      j₂ := by
    rw [permCoxeterSystem_simple, isRightDescent_permCoxeterSystem_iff]
    simp only [val_transposition_apply, Fin.lt_def]
    have hs1 : (strandSucc j₂ : Fin (2 * n)).val = 2 * n - 1 - i := by simp [j₂]; omega
    have hs0 : (strand j₂ : Fin (2 * n)).val = 2 * n - 2 - i := by simp [j₂]
    have hj1 : j₁.val = i := rfl
    rw [hs1, hs0, hj1]
    split_ifs <;> omega
  have hlen := (permCoxeterSystem (2 * n)).not_isRightDescent_iff.mp hnd
  rw [hlen, (permCoxeterSystem (2 * n)).length_simple j₂]

private lemma unfoldB_demazureMul_simpleB (n : ℕ) (i : Fin n) (v : SignedPerm n) :
    unfoldB n ((signedPermCoxeterSystem n).demazureMul (simpleB n i) v) =
      (permCoxeterSystem (2 * n)).demazureMul (unfoldB n (simpleB n i)) (unfoldB n v) := by
  rw [← signedPermCoxeterSystem_simple, CoxeterSystem.simple_demazureMul]
  by_cases hd : (signedPermCoxeterSystem n).IsLeftDescent v i
  · rw [(signedPermCoxeterSystem n).demazureLeftStep_of_isLeftDescent hd,
      signedPermCoxeterSystem_simple]
    have hd_inv : unfoldB n v⁻¹ ⟨i.val + 1, by omega⟩ < unfoldB n v⁻¹ ⟨i.val, by omega⟩ :=
      (isLeftDescent_signedPermCoxeterSystem_iff n v i).mp hd
    rw [map_inv] at hd_inv
    by_cases hi : i.val < n - 1
    · rw [unfoldB_simpleB_lt n hi]
      let j₁ : Fin (2 * n - 1) := ⟨i.val, by omega⟩
      let j₂ : Fin (2 * n - 1) := ⟨2 * n - 2 - i.val, by omega⟩
      have hj1s : (strandSucc j₁ : Fin (2 * n)) = ⟨i.val + 1, by omega⟩ := by ext; simp [j₁]
      have hj1 : (strand j₁ : Fin (2 * n)) = ⟨i.val, by omega⟩ := by ext; simp [j₁]
      have hd1 : (permCoxeterSystem (2 * n)).IsLeftDescent (unfoldB n v) j₁ := by
        rw [isLeftDescent_permCoxeterSystem_iff, hj1s, hj1]
        exact hd_inv
      have hd2 : (permCoxeterSystem (2 * n)).IsLeftDescent (unfoldB n v) j₂ := by
        rw [isLeftDescent_permCoxeterSystem_iff]
        have hs1 : (strand j₂ : Fin (2 * n)) = Fin.rev (strandSucc j₁) := by
          ext; simp [j₁, j₂]; omega
        have hs2 : (strandSucc j₂ : Fin (2 * n)) = Fin.rev (strand j₁) := by
          ext; simp [j₁, j₂]; omega
        rw [hs1, hs2, hj1s, hj1, ← map_inv, unfoldB_apply_rev, unfoldB_apply_rev]
        simp only [Fin.lt_def, Fin.val_rev, map_inv] at hd_inv ⊢
        omega
      have hlen := length_transposition_pair n hi
      have hstep2 : (permCoxeterSystem (2 * n)).demazureMul
          ((permCoxeterSystem (2 * n)).simple j₂) (unfoldB n v) = unfoldB n v := by
        rw [CoxeterSystem.simple_demazureMul,
          (permCoxeterSystem (2 * n)).demazureLeftStep_of_isLeftDescent hd2]
      have hstep1 : (permCoxeterSystem (2 * n)).demazureMul
          ((permCoxeterSystem (2 * n)).simple j₁) (unfoldB n v) = unfoldB n v := by
        rw [CoxeterSystem.simple_demazureMul,
          (permCoxeterSystem (2 * n)).demazureLeftStep_of_isLeftDescent hd1]
      rw [← PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add
            (permCoxeterSystem (2 * n)) hlen,
        CoxeterSystem.demazureMul_assoc, hstep2, hstep1]
    · have hi_val : i.val = n - 1 := by omega
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi_val
      have hd_last : (permCoxeterSystem (2 * n)).IsLeftDescent (unfoldB n v)
          ⟨n - 1, by omega⟩ := by
        rw [isLeftDescent_permCoxeterSystem_iff]
        have h1 : (strandSucc (⟨n - 1, by omega⟩ : Fin (2 * n - 1)) : Fin (2 * n)) =
            ⟨i.val + 1, by omega⟩ := by ext; simp [hi_val]
        have h0 : (strand (⟨n - 1, by omega⟩ : Fin (2 * n - 1)) : Fin (2 * n)) =
            ⟨i.val, by omega⟩ := by ext; simp [hi_val]
        rw [h1, h0]
        exact hd_inv
      rw [hi_eq, unfoldB_simpleB_last n (by omega), CoxeterSystem.simple_demazureMul,
        (permCoxeterSystem (2 * n)).demazureLeftStep_of_isLeftDescent hd_last]
  · rw [(signedPermCoxeterSystem n).demazureLeftStep_of_not_isLeftDescent hd,
      signedPermCoxeterSystem_simple, map_mul]
    have hnd_inv : ¬ unfoldB n v⁻¹ ⟨i.val + 1, by omega⟩ < unfoldB n v⁻¹ ⟨i.val, by omega⟩ :=
      mt (isLeftDescent_signedPermCoxeterSystem_iff n v i).mpr hd
    rw [map_inv] at hnd_inv
    by_cases hi : i.val < n - 1
    · rw [unfoldB_simpleB_lt n hi]
      let j₁ : Fin (2 * n - 1) := ⟨i.val, by omega⟩
      let j₂ : Fin (2 * n - 1) := ⟨2 * n - 2 - i.val, by omega⟩
      have hnd2 : ¬ (permCoxeterSystem (2 * n)).IsLeftDescent (unfoldB n v) j₂ := by
        rw [isLeftDescent_permCoxeterSystem_iff]
        have hs1 : (strand j₂ : Fin (2 * n)) = Fin.rev (strandSucc j₁) := by
          ext; simp [j₁, j₂]; omega
        have hs2 : (strandSucc j₂ : Fin (2 * n)) = Fin.rev (strand j₁) := by
          ext; simp [j₁, j₂]; omega
        have hj1s : (strandSucc j₁ : Fin (2 * n)) = ⟨i.val + 1, by omega⟩ := by
          ext; simp [j₁]
        have hj1 : (strand j₁ : Fin (2 * n)) = ⟨i.val, by omega⟩ := by
          ext; simp [j₁]
        rw [hs1, hs2, hj1s, hj1, ← map_inv, unfoldB_apply_rev, unfoldB_apply_rev]
        simp only [Fin.lt_def, Fin.val_rev, map_inv] at hnd_inv ⊢
        omega
      have hlen := length_transposition_pair n hi
      have hnd1' : ¬ (permCoxeterSystem (2 * n)).IsLeftDescent
          ((permCoxeterSystem (2 * n)).simple j₂ * unfoldB n v) j₁ := by
        rw [isLeftDescent_permCoxeterSystem_iff, mul_inv_rev, CoxeterSystem.inv_simple,
          permCoxeterSystem_simple, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have heq1 : transposition j₂ (strandSucc j₁) = strandSucc j₁ := by
          ext; rw [val_transposition_apply]
          have hs1 : (strandSucc j₁ : Fin (2 * n)).val = i.val + 1 := by simp [j₁]
          have hj2 : j₂.val = 2 * n - 2 - i.val := rfl
          split_ifs <;> omega
        have heq2 : transposition j₂ (strand j₁) = strand j₁ := by
          ext; rw [val_transposition_apply]
          have hs0 : (strand j₁ : Fin (2 * n)).val = i.val := by simp [j₁]
          have hj2 : j₂.val = 2 * n - 2 - i.val := rfl
          split_ifs <;> omega
        rw [heq1, heq2]
        have hs1 : (strandSucc j₁ : Fin (2 * n)) = ⟨i.val + 1, by omega⟩ := by ext; simp [j₁]
        have hs0 : (strand j₁ : Fin (2 * n)) = ⟨i.val, by omega⟩ := by ext; simp [j₁]
        rw [hs1, hs0]
        exact hnd_inv
      have hstep2 : (permCoxeterSystem (2 * n)).demazureMul
          ((permCoxeterSystem (2 * n)).simple j₂) (unfoldB n v) =
          (permCoxeterSystem (2 * n)).simple j₂ * unfoldB n v := by
        rw [CoxeterSystem.simple_demazureMul,
          (permCoxeterSystem (2 * n)).demazureLeftStep_of_not_isLeftDescent hnd2]
      have hstep1 : (permCoxeterSystem (2 * n)).demazureMul
          ((permCoxeterSystem (2 * n)).simple j₁)
          ((permCoxeterSystem (2 * n)).simple j₂ * unfoldB n v) =
          (permCoxeterSystem (2 * n)).simple j₁ *
            ((permCoxeterSystem (2 * n)).simple j₂ * unfoldB n v) := by
        rw [CoxeterSystem.simple_demazureMul,
          (permCoxeterSystem (2 * n)).demazureLeftStep_of_not_isLeftDescent hnd1']
      rw [mul_assoc, ← hstep1, ← hstep2, ← CoxeterSystem.demazureMul_assoc,
        PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add
          (permCoxeterSystem (2 * n)) hlen]
    · have hi_val : i.val = n - 1 := by omega
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi_val
      have hnd_last : ¬ (permCoxeterSystem (2 * n)).IsLeftDescent (unfoldB n v)
          ⟨n - 1, by omega⟩ := by
        rw [isLeftDescent_permCoxeterSystem_iff]
        intro hlt
        apply hnd_inv
        have hs1 : (⟨i.val + 1, by omega⟩ : Fin (2 * n)) =
            strandSucc (⟨n - 1, by omega⟩ : Fin (2 * n - 1)) := by
          ext; simp [hi_val]
        have hs0 : (⟨i.val, by omega⟩ : Fin (2 * n)) =
            strand (⟨n - 1, by omega⟩ : Fin (2 * n - 1)) := by
          ext; simp [hi_val]
        rw [hs1, hs0]
        exact hlt
      rw [hi_eq, unfoldB_simpleB_last n (by omega), CoxeterSystem.simple_demazureMul,
        (permCoxeterSystem (2 * n)).demazureLeftStep_of_not_isLeftDescent hnd_last]

/-- Unfolding commutes with Demazure multiplication: unfolding `w ⋆ v` in `SignedPerm n` yields
the type-$A_{2n-1}$ Demazure product of `unfoldB n w` and `unfoldB n v`. -/
theorem unfoldB_demazureMul (n : ℕ) (w v : SignedPerm n) :
    unfoldB n ((signedPermCoxeterSystem n).demazureMul w v) =
      (permCoxeterSystem (2 * n)).demazureMul (unfoldB n w) (unfoldB n v) := by
  obtain ⟨ω, hω, rfl⟩ := (signedPermCoxeterSystem n).exists_isReduced w
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hred' : (signedPermCoxeterSystem n).IsReduced ω := by
      simpa using hω.drop 1
    have hnd : ¬ (signedPermCoxeterSystem n).IsLeftDescent
        ((signedPermCoxeterSystem n).wordProd ω) i := by
      rw [CoxeterSystem.isLeftDescent_iff, ← CoxeterSystem.wordProd_cons]
      have h1 := hω.eq
      have h2 := hred'.eq
      simp only [List.length_cons] at h1
      omega
    have hdem : (signedPermCoxeterSystem n).demazureMul
        (simpleB n i) ((signedPermCoxeterSystem n).wordProd ω) =
        (signedPermCoxeterSystem n).wordProd (i :: ω) := by
      rw [← signedPermCoxeterSystem_simple, CoxeterSystem.simple_demazureMul,
        (signedPermCoxeterSystem n).demazureLeftStep_of_not_isLeftDescent hnd,
        CoxeterSystem.wordProd_cons]
    rw [← hdem, CoxeterSystem.demazureMul_assoc, unfoldB_demazureMul_simpleB, ih hred',
      ← CoxeterSystem.demazureMul_assoc, ← unfoldB_demazureMul_simpleB]

/-- Type-$B_n$ Demazure product via unfolding and folding
(`w ⋆ v = fold(unfold(w) ⋆ unfold(v))`). -/
theorem demazureMul_signedPerm_eq_foldB (n : ℕ) (w v : SignedPerm n) :
    (signedPermCoxeterSystem n).demazureMul w v =
      foldB n ((permCoxeterSystem (2 * n)).demazureMul (unfoldB n w) (unfoldB n v)) := by
  rw [← unfoldB_demazureMul, foldB_unfoldB]

end UnfoldDemazure

section CyclicBlocksB

/-- Folds an unfolded generator index `k < 2 * n - 1` into `Fin n` via `k ↦ k` for `k < n` and
`k ↦ 2 * n - 2 - k` for `k ≥ n`. -/
def foldIdxB (n k : ℕ) (hk : k < 2 * n - 1) : Fin n :=
  if h : k < n then ⟨k, h⟩ else ⟨2 * n - 2 - k, by omega⟩

/-- Definitional unfolding of `foldIdxB`. -/
theorem foldIdxB_def (n k : ℕ) (hk : k < 2 * n - 1) :
    foldIdxB n k hk = if h : k < n then ⟨k, h⟩ else ⟨2 * n - 2 - k, by omega⟩ := (rfl)

/-- Type-$B_n$ cyclic block $\mathrm{C}^B_{a,b} = s_a s_{a+1} \cdots s_{a+b-1}$ with reflected
indices $s_{n+j} = s_{n-j}$ when $a + b - 1 \ge n$. -/
def cycB (n a : ℕ) : ℕ → SignedPerm n
  | 0 => 1
  | b + 1 =>
    if h : a + b < 2 * n - 1 then
      cycB n a b * simpleB n (foldIdxB n (a + b) h)
    else
      cycB n a b

/-- `cycB n a 0` is the identity signed permutation. -/
@[simp] theorem cycB_zero (n a : ℕ) : cycB n a 0 = 1 := (rfl)

/-- Step recurrence for `cycB n a (b + 1)`. -/
theorem cycB_succ (n a b : ℕ) :
    cycB n a (b + 1) =
      if h : a + b < 2 * n - 1 then
        cycB n a b * simpleB n (foldIdxB n (a + b) h)
      else
        cycB n a b := (rfl)

/-- Right step recurrence for `cycB n a (b + 1)` when `a + b < 2 * n - 1`. -/
theorem cycB_succ_lt {n a b : ℕ} (h : a + b < 2 * n - 1) :
    cycB n a (b + 1) = cycB n a b * simpleB n (foldIdxB n (a + b) h) := by
  rw [cycB_succ, dite_eq_left h]

private lemma unfoldB_simpleB_foldIdxB (n k : ℕ) (hk : k < 2 * n - 1) :
    unfoldB n (simpleB n (foldIdxB n k hk)) =
      if k = n - 1 then
        transposition (n := 2 * n) ⟨k, by omega⟩
      else
        transposition (n := 2 * n) ⟨k, by omega⟩ *
          transposition (n := 2 * n) ⟨2 * n - 2 - k, by omega⟩ := by
  rw [foldIdxB_def]
  by_cases hkn : k < n
  · rw [dite_eq_left hkn]
    by_cases hlast : k = n - 1
    · rw [ite_eq_left hlast]
      have hidx : (⟨k, hkn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hlast
      rw [hidx, unfoldB_simpleB_last n (by omega), permCoxeterSystem_simple]
      congr 1; exact Fin.ext hlast.symm
    · rw [ite_eq_right hlast, unfoldB_simpleB_lt n (by dsimp; omega), permCoxeterSystem_simple,
        permCoxeterSystem_simple]
  · rw [dite_eq_right hkn]
    have hnot : k ≠ n - 1 := by omega
    rw [ite_eq_right hnot, unfoldB_simpleB_lt n (by dsimp; omega), permCoxeterSystem_simple,
      permCoxeterSystem_simple]
    have hidx : (⟨2 * n - 2 - (2 * n - 2 - k), by omega⟩ : Fin (2 * n - 1)) = ⟨k, hk⟩ := by
      ext; simp; omega
    rw [hidx]
    exact transposition_mul_transposition_comm (n := 2 * n) (by dsimp; omega)

private lemma unfoldB_simpleB_foldIdxB_apply (n k : ℕ) (hk : k < 2 * n - 1) (x : Fin (2 * n)) :
    (unfoldB n (simpleB n (foldIdxB n k hk)) x).val =
      if k = n - 1 then
        if x.val = k then k + 1 else if x.val = k + 1 then k else x.val
      else
        let z := if x.val = 2 * n - 2 - k then 2 * n - 2 - k + 1
          else if x.val = 2 * n - 2 - k + 1 then 2 * n - 2 - k else x.val
        if z = k then k + 1 else if z = k + 1 then k else z := by
  rw [unfoldB_simpleB_foldIdxB]
  have hxlt := x.isLt
  by_cases hlast : k = n - 1
  · rw [ite_eq_left hlast, ite_eq_left hlast]
    simp only [val_transposition_apply]
  · rw [ite_eq_right hlast, ite_eq_right hlast]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, val_transposition_apply]

private def cycBRank (n a b v : ℕ) : ℕ :=
  if v = a + b then a
  else if v = 2 * n - 1 - (a + b) then 2 * n - 1 - a
  else
    let rk := v - (if a + b < v then 1 else 0) - (if 2 * n - 1 - (a + b) < v then 1 else 0)
    let rk1 := rk + if a ≤ rk then 1 else 0
    rk1 + if 2 * n - 1 - a ≤ rk1 then 1 else 0

private lemma cycBRank_eq_rk (n a b v : ℕ) (hv1 : v ≠ a + b) (hv2 : v ≠ 2 * n - 1 - (a + b)) :
    cycBRank n a b v =
      (let rk := v - (if a + b < v then 1 else 0) - (if 2 * n - 1 - (a + b) < v then 1 else 0)
       let rk1 := rk + if a ≤ rk then 1 else 0
       rk1 + if 2 * n - 1 - a ≤ rk1 then 1 else 0) := by
  simp only [cycBRank, ite_eq_right hv1, ite_eq_right hv2]

private lemma cycBRank_step_aux (n a b v : ℕ) (ha : a < n) (hab : a + (b + 1) < 2 * n)
    (hv : v < 2 * n) :
    let yv :=
      if a + b = n - 1 then
        if v = a + b then a + b + 1 else if v = a + b + 1 then a + b else v
      else
        let z := if v = 2 * n - 2 - (a + b) then 2 * n - 2 - (a + b) + 1
          else if v = 2 * n - 2 - (a + b) + 1 then 2 * n - 2 - (a + b) else v
        if z = a + b then a + b + 1 else if z = a + b + 1 then a + b else z
    cycBRank n a b yv = cycBRank n a (b + 1) v := by
  intro yv
  by_cases hlast : a + b = n - 1
  · have hy : yv = if v = n - 1 then n else if v = n then n - 1 else v := by
      dsimp only [yv]
      rw [ite_eq_left hlast]
      split_ifs <;> omega
    rw [hy]
    by_cases hv1 : v = n - 1
    · have hyeq : (if v = n - 1 then n else if v = n then n - 1 else v) = n := ite_eq_left hv1
      rw [hyeq, cycBRank, ite_eq_right (by omega), ite_eq_left (by omega),
        cycBRank, ite_eq_right (by omega), ite_eq_left (by omega)]
    · by_cases hv2 : v = n
      · have hyeq : (if v = n - 1 then n else if v = n then n - 1 else v) = n - 1 := by
          rw [ite_eq_right hv1, ite_eq_left hv2]
        rw [hyeq, cycBRank, ite_eq_left (by omega), cycBRank, ite_eq_left (by omega)]
      · have hyeq : (if v = n - 1 then n else if v = n then n - 1 else v) = v := by
          rw [ite_eq_right hv1, ite_eq_right hv2]
        rw [hyeq, cycBRank_eq_rk n a b v (by omega) (by omega),
          cycBRank_eq_rk n a (b + 1) v (by omega) (by omega)]
        have hrk : v - (if a + b < v then 1 else 0) -
            (if 2 * n - 1 - (a + b) < v then 1 else 0) =
            v - (if a + (b + 1) < v then 1 else 0) -
              (if 2 * n - 1 - (a + (b + 1)) < v then 1 else 0) := by
          split_ifs <;> omega
        dsimp only
        rw [hrk]
  · have hy_eq : yv =
        (let z := if v = 2 * n - 2 - (a + b) then 2 * n - 2 - (a + b) + 1
          else if v = 2 * n - 2 - (a + b) + 1 then 2 * n - 2 - (a + b) else v
         if z = a + b then a + b + 1 else if z = a + b + 1 then a + b else z) := by
      dsimp only [yv]
      exact ite_eq_right hlast
    rw [hy_eq]
    by_cases hv0 : v = a + b
    · have hy : (let z := if v = 2 * n - 2 - (a + b) then 2 * n - 2 - (a + b) + 1
          else if v = 2 * n - 2 - (a + b) + 1 then 2 * n - 2 - (a + b) else v
          if z = a + b then a + b + 1 else if z = a + b + 1 then a + b else z) = a + b + 1 := by
        dsimp only; split_ifs <;> omega
      rw [hy, cycBRank_eq_rk n a b (a + b + 1) (by omega) (by omega),
        cycBRank_eq_rk n a (b + 1) v (by omega) (by omega)]
      have hrk : (a + b + 1) - (if a + b < a + b + 1 then 1 else 0) -
          (if 2 * n - 1 - (a + b) < a + b + 1 then 1 else 0) =
          v - (if a + (b + 1) < v then 1 else 0) -
            (if 2 * n - 1 - (a + (b + 1)) < v then 1 else 0) := by
        split_ifs <;> omega
      dsimp only
      rw [hrk]
    · by_cases hv1 : v = a + b + 1
      · have hy : (let z := if v = 2 * n - 2 - (a + b) then 2 * n - 2 - (a + b) + 1
            else if v = 2 * n - 2 - (a + b) + 1 then 2 * n - 2 - (a + b) else v
            if z = a + b then a + b + 1 else if z = a + b + 1 then a + b else z) = a + b := by
          dsimp only; split_ifs <;> omega
        rw [hy, cycBRank, ite_eq_left rfl, cycBRank, ite_eq_left (by omega)]
      · by_cases hv2 : v = 2 * n - 2 - (a + b)
        · have hy : (let z := if v = 2 * n - 2 - (a + b) then 2 * n - 2 - (a + b) + 1
              else if v = 2 * n - 2 - (a + b) + 1 then 2 * n - 2 - (a + b) else v
              if z = a + b then a + b + 1 else if z = a + b + 1 then a + b else z) =
              2 * n - 1 - (a + b) := by
            dsimp only; split_ifs <;> omega
          rw [hy, cycBRank, ite_eq_right (by omega), ite_eq_left rfl,
            cycBRank, ite_eq_right (by omega), ite_eq_left (by omega)]
        · by_cases hv3 : v = 2 * n - 2 - (a + b) + 1
          · have hy : (let z := if v = 2 * n - 2 - (a + b) then 2 * n - 2 - (a + b) + 1
                else if v = 2 * n - 2 - (a + b) + 1 then 2 * n - 2 - (a + b) else v
                if z = a + b then a + b + 1 else if z = a + b + 1 then a + b else z) =
                2 * n - 2 - (a + b) := by
              dsimp only; split_ifs <;> omega
            rw [hy, cycBRank_eq_rk n a b (2 * n - 2 - (a + b)) (by omega) (by omega),
              cycBRank_eq_rk n a (b + 1) v (by omega) (by omega)]
            have hrk : (2 * n - 2 - (a + b)) - (if a + b < 2 * n - 2 - (a + b) then 1 else 0) -
                (if 2 * n - 1 - (a + b) < 2 * n - 2 - (a + b) then 1 else 0) =
                v - (if a + (b + 1) < v then 1 else 0) -
                  (if 2 * n - 1 - (a + (b + 1)) < v then 1 else 0) := by
              split_ifs <;> omega
            dsimp only
            rw [hrk]
          · have hy : (let z := if v = 2 * n - 2 - (a + b) then 2 * n - 2 - (a + b) + 1
                else if v = 2 * n - 2 - (a + b) + 1 then 2 * n - 2 - (a + b) else v
                if z = a + b then a + b + 1 else if z = a + b + 1 then a + b else z) = v := by
              dsimp only
              rw [ite_eq_right hv2, ite_eq_right hv3, ite_eq_right hv0, ite_eq_right hv1]
            rw [hy, cycBRank_eq_rk n a b v hv0 (by omega),
              cycBRank_eq_rk n a (b + 1) v (by omega) (by omega)]
            have hrk : v - (if a + b < v then 1 else 0) -
                (if 2 * n - 1 - (a + b) < v then 1 else 0) =
                v - (if a + (b + 1) < v then 1 else 0) -
                  (if 2 * n - 1 - (a + (b + 1)) < v then 1 else 0) := by
              split_ifs <;> omega
            dsimp only
            rw [hrk]

/-- Closed-form action of `unfoldB n (cycB n a b)` on `Fin (2 * n)` for `a < n` and `a + b < 2 * n`:
it places `+a` at position `a + b`, places `Fin.rev (+a)` at `Fin.rev (a + b)`, and preserves
the relative order of all remaining indices. -/
theorem unfoldB_cycB (n a b : ℕ) (ha : a < n) (hab : a + b < 2 * n) (x : Fin (2 * n)) :
    (unfoldB n (cycB n a b) x).val =
      if x.val = a + b then a
      else if x.val = 2 * n - 1 - (a + b) then 2 * n - 1 - a
      else
        let rk := x.val - (if a + b < x.val then 1 else 0) -
          (if 2 * n - 1 - (a + b) < x.val then 1 else 0)
        let rk1 := rk + if a ≤ rk then 1 else 0
        rk1 + if 2 * n - 1 - a ≤ rk1 then 1 else 0 := by
  change (unfoldB n (cycB n a b) x).val = cycBRank n a b x.val
  induction b generalizing x with
  | zero =>
    rw [cycB_zero, map_one, Equiv.Perm.one_apply]
    simp only [cycBRank, add_zero]
    have hxlt := x.isLt
    split_ifs <;> omega
  | succ b ih =>
    rw [cycB_succ, dite_eq_left (by omega), map_mul, Equiv.Perm.mul_apply]
    let y : Fin (2 * n) := unfoldB n (simpleB n (foldIdxB n (a + b) (by omega))) x
    have hyval := unfoldB_simpleB_foldIdxB_apply n (a + b) (by omega) x
    change (unfoldB n (cycB n a b) y).val = cycBRank n a (b + 1) x.val
    rw [ih (by omega) y, hyval]
    exact cycBRank_step_aux n a b x.val ha hab x.isLt

/-- `unfoldB n (cycB n a b)` sends `⟨a + b, hab⟩` to `⟨a, by omega⟩`. -/
theorem unfoldB_cycB_apply_add (n a b : ℕ) (ha : a < n) (hab : a + b < 2 * n) :
    unfoldB n (cycB n a b) ⟨a + b, hab⟩ = ⟨a, by omega⟩ := by
  ext; rw [unfoldB_cycB n a b ha hab]
  simp only [↓reduceIte]

/-- `unfoldB n (cycB n a b)` sends `Fin.rev ⟨a + b, hab⟩` to `Fin.rev ⟨a, by omega⟩`. -/
theorem unfoldB_cycB_apply_rev_add (n a b : ℕ) (ha : a < n) (hab : a + b < 2 * n) :
    unfoldB n (cycB n a b) (Fin.rev ⟨a + b, hab⟩) = Fin.rev ⟨a, by omega⟩ := by
  rw [unfoldB_apply_rev, unfoldB_cycB_apply_add n a b ha hab]

/-- Concrete cyclic-block example in `B_7`: `cycB 7 4 6` (which is `C^B_{5,6}` in 1-based indexing)
has unfolded image `[0, 1, 2, 9, 3, 5, 6, 7, 8, 10, 4, 11, 12, 13]` (1-based signed permutation
`[1, 2, 3, -5, 4, 6, 7]`). -/
theorem cycB_example_finSeven :
    List.ofFn (fun i : Fin 14 ↦ (unfoldB 7 (cycB 7 4 6) i).val) =
      [0, 1, 2, 9, 3, 5, 6, 7, 8, 10, 4, 11, 12, 13] := by
  have h : ∀ i : Fin 14, (unfoldB 7 (cycB 7 4 6) i).val =
      ([0, 1, 2, 9, 3, 5, 6, 7, 8, 10, 4, 11, 12, 13] : List ℕ)[i] := by
    intro i
    rw [unfoldB_cycB 7 4 6 (by omega) (by omega) i]
    fin_cases i <;> decide
  refine List.ext_getElem (by simp) fun m h1 _ ↦ ?_
  rw [List.getElem_ofFn]
  exact h ⟨m, by simpa using h1⟩

/-- Prefix product `cycB n (k - 1) (j ⟨k - 1, _⟩) * ... * cycB n 0 (j ⟨0, _⟩)` of the first `k`
type-$B$ cyclic blocks. -/
def cycProdB (n : ℕ) : (k : ℕ) → (Fin k → ℕ) → SignedPerm n
  | 0, _ => 1
  | k + 1, j => cycB n k (j ⟨k, Nat.lt_succ_self k⟩) * cycProdB n k fun r ↦ j r.castSucc

/-- `cycProdB n 0 j` is the identity signed permutation. -/
@[simp] theorem cycProdB_zero (n : ℕ) (j : Fin 0 → ℕ) : cycProdB n 0 j = 1 := (rfl)

/-- Step recurrence for `cycProdB n (k + 1) j`. -/
theorem cycProdB_succ (n k : ℕ) (j : Fin (k + 1) → ℕ) :
    cycProdB n (k + 1) j =
      cycB n k (j ⟨k, Nat.lt_succ_self k⟩) * cycProdB n k fun r ↦ j r.castSucc := (rfl)

/-- Suffix product `cycB n (n - 1) (j ⟨n - 1, _⟩) * ... * cycB n i (j ⟨i, _⟩)` of the type-$B$
cyclic blocks from index `i` up to `n - 1`. -/
def cycSuffixB (n i : ℕ) (j : Fin n → ℕ) : SignedPerm n :=
  Nat.recOn (n - i) 1 fun d acc ↦
    if h : n - 1 - d < n then
      acc * cycB n (n - 1 - d) (j ⟨n - 1 - d, h⟩)
    else
      acc

/-- When `n ≤ i`, the suffix cyclic-block product `cycSuffixB n i j` is `1`. -/
theorem cycSuffixB_eq_self_of_ge {n i : ℕ} (hi : n ≤ i) (j : Fin n → ℕ) :
    cycSuffixB n i j = 1 := by
  have h0 : n - i = 0 := Nat.sub_eq_zero_of_le hi
  simp [cycSuffixB, h0]

/-- Left recurrence for `cycSuffixB n i j` when `i < n`. -/
theorem cycSuffixB_eq_mul_cycB {n i : ℕ} (hi : i < n) (j : Fin n → ℕ) :
    cycSuffixB n i j = cycSuffixB n (i + 1) j * cycB n i (j ⟨i, hi⟩) := by
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  simp only [cycSuffixB, hsub]
  have hidx : n - 1 - (n - (i + 1)) = i := by omega
  simp only [hidx, hi, ↓reduceDIte]

/-- Prefix/suffix factorization of `cycProdB n n j` at any cutoff `k ≤ n`. -/
theorem cycProdB_eq_cycSuffixB_mul {n : ℕ} (j : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) :
    cycProdB n n j =
      cycSuffixB n k j *
        cycProdB n k fun r : Fin k ↦ j ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, n - k = d := ⟨n - k, rfl⟩
  induction d generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    rw [cycSuffixB_eq_self_of_ge le_rfl, one_mul]
  | succ d ih =>
    have hkn : k < n := by omega
    rw [ih (k + 1) (by omega) (by omega), cycSuffixB_eq_mul_cycB hkn, mul_assoc]
    rfl

/-- For `a < n` and `b < 2 * (n - a)`, `unfoldB n (cycB n a b)` fixes every coordinate outside
`[a, 2 * n - 1 - a]`. -/
theorem unfoldB_cycB_fixes_outside {n a b : ℕ} (ha : a < n) (hb : b < 2 * (n - a))
    {x : Fin (2 * n)} (hx : x.val < a ∨ 2 * n - 1 - a < x.val) :
    unfoldB n (cycB n a b) x = x := by
  ext; rw [unfoldB_cycB n a b ha (by omega)]
  have hxlt := x.isLt
  by_cases h1 : x.val < a
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    split_ifs <;> omega
  · have h2 : 2 * n - 1 - a < x.val := Or.resolve_left hx h1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    split_ifs <;> omega

private lemma unfoldB_cycB_strictMono_on {n a b : ℕ} (ha : a < n) (hab : a + b < 2 * n)
    {x y : Fin (2 * n)} (hx1 : x ≠ ⟨a + b, hab⟩) (hx2 : x ≠ Fin.rev ⟨a + b, hab⟩)
    (hy1 : y ≠ ⟨a + b, hab⟩) (hy2 : y ≠ Fin.rev ⟨a + b, hab⟩) (hxy : x < y) :
    unfoldB n (cycB n a b) x < unfoldB n (cycB n a b) y := by
  have hvx := unfoldB_cycB n a b ha hab x
  have hvy := unfoldB_cycB n a b ha hab y
  have hxlt := x.isLt
  have hylt := y.isLt
  simp only [ne_eq, Fin.ext_iff, Fin.val_rev, Fin.lt_def] at hx1 hx2 hy1 hy2 hxy hvx hvy ⊢
  rw [hvx, hvy]
  have hx2' : x.val ≠ 2 * n - 1 - (a + b) := by omega
  have hy2' : y.val ≠ 2 * n - 1 - (a + b) := by omega
  rw [ite_eq_right hx1, ite_eq_right hx2', ite_eq_right hy1, ite_eq_right hy2']
  split_ifs <;> omega

private lemma unfoldB_cycProdB_inv_strictMono {n : ℕ} (k : ℕ) (hk : k ≤ n) (j : Fin k → ℕ)
    (hj : ∀ r : Fin k, j r < 2 * (n - r.val)) :
    ∀ x y : Fin (2 * n),
      (k ≤ x.val ∧ x.val ≤ 2 * n - 1 - k) →
      (k ≤ y.val ∧ y.val ≤ 2 * n - 1 - k) →
      x < y → (unfoldB n (cycProdB n k j))⁻¹ x < (unfoldB n (cycProdB n k j))⁻¹ y := by
  induction k with
  | zero =>
    intro x y _ _ hxy
    simpa [cycProdB] using hxy
  | succ k ih =>
    intro x y hx hy hxy
    simp only [cycProdB, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
    let c := cycB n k (j ⟨k, Nat.lt_succ_self k⟩)
    have hjk : j ⟨k, Nat.lt_succ_self k⟩ < 2 * (n - k) := hj ⟨k, Nat.lt_succ_self k⟩
    have hkn : k < n := by omega
    have hinv_prop : ∀ z : Fin (2 * n),
        k + 1 ≤ z.val ∧ z.val ≤ 2 * n - 1 - (k + 1) →
        (unfoldB n c)⁻¹ z ≠ ⟨k + j ⟨k, Nat.lt_succ_self k⟩, by omega⟩ ∧
        (unfoldB n c)⁻¹ z ≠ Fin.rev ⟨k + j ⟨k, Nat.lt_succ_self k⟩, by omega⟩ ∧
        (k ≤ ((unfoldB n c)⁻¹ z).val ∧ ((unfoldB n c)⁻¹ z).val ≤ 2 * n - 1 - k) := by
      intro z hz
      have hzeq : unfoldB n c ((unfoldB n c)⁻¹ z) = z :=
        Equiv.apply_symm_apply (unfoldB n c) z
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [h, unfoldB_cycB_apply_add n k _ hkn (by omega)] at hzeq
        have hval := congrArg Fin.val hzeq
        dsimp only at hval
        omega
      · intro h; rw [h, unfoldB_cycB_apply_rev_add n k _ hkn (by omega)] at hzeq
        have hval := congrArg Fin.val hzeq
        simp only [Fin.val_rev] at hval
        omega
      · by_contra hout
        have hout' : ((unfoldB n c)⁻¹ z).val < k ∨
            2 * n - 1 - k < ((unfoldB n c)⁻¹ z).val := by omega
        have hfix := unfoldB_cycB_fixes_outside hkn hjk hout'
        change unfoldB n c ((unfoldB n c)⁻¹ z) = _ at hfix
        rw [hzeq] at hfix
        rw [hfix] at hout'
        omega
    obtain ⟨hne1, hne1', hbx⟩ := hinv_prop x hx
    obtain ⟨hne2, hne2', hby⟩ := hinv_prop y hy
    have hlt' : (unfoldB n c)⁻¹ x < (unfoldB n c)⁻¹ y := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · exact hxy.ne ((unfoldB n c).symm.injective heq).symm
      · have hsm := unfoldB_cycB_strictMono_on hkn (by omega) hne2 hne2' hne1 hne1' hgt
        have hyeq : unfoldB n c ((unfoldB n c)⁻¹ y) = y := Equiv.apply_symm_apply (unfoldB n c) y
        have hxeq : unfoldB n c ((unfoldB n c)⁻¹ x) = x := Equiv.apply_symm_apply (unfoldB n c) x
        change unfoldB n c ((unfoldB n c)⁻¹ y) < unfoldB n c ((unfoldB n c)⁻¹ x) at hsm
        rw [hyeq, hxeq] at hsm
        exact lt_asymm hxy hsm
    exact ih (by omega) (fun r ↦ j r.castSucc) (fun r ↦ hj r.castSucc)
      ((unfoldB n c)⁻¹ x) ((unfoldB n c)⁻¹ y) hbx hby hlt'

/-- The suffix cyclic-block product `cycSuffixB n i j` fixes every coordinate outside
`[i, 2 * n - 1 - i]` whenever `j a < 2 * (n - a)` for all `a`. -/
theorem unfoldB_cycSuffixB_fixes_lt {n i : ℕ} (j : Fin n → ℕ)
    (hj : ∀ a : Fin n, j a < 2 * (n - a.val)) {x : Fin (2 * n)}
    (hx : x.val < i ∨ 2 * n - 1 - i < x.val) :
    unfoldB n (cycSuffixB n i j) x = x := by
  by_cases hi : n ≤ i
  · rw [cycSuffixB_eq_self_of_ge hi, map_one, Equiv.Perm.one_apply]
  · obtain ⟨d, hd⟩ : ∃ d, n - i = d := ⟨n - i, rfl⟩
    induction d generalizing i x with
    | zero => omega
    | succ d ih =>
      have hin : i < n := by omega
      rw [cycSuffixB_eq_mul_cycB hin, map_mul, Equiv.Perm.mul_apply,
        unfoldB_cycB_fixes_outside hin (hj ⟨i, hin⟩) hx]
      by_cases hi1 : n ≤ i + 1
      · rw [cycSuffixB_eq_self_of_ge hi1, map_one, Equiv.Perm.one_apply]
      · exact ih (by omega) (by omega) (by omega)

/-- Existence and uniqueness of the type-$B_n$ inversion-sequence decomposition
`w = cycB n (n - 1) (j ⟨n - 1, _⟩) * ... * cycB n 0 (j ⟨0, _⟩)` with `j a < 2 * (n - a)`. -/
theorem existsUnique_cycProdB (n : ℕ) (w : SignedPerm n) :
    ∃! j : Fin n → ℕ, (∀ a : Fin n, j a < 2 * (n - a.val)) ∧ cycProdB n n j = w := by
  have hex : ∀ (k : ℕ) (hk : k ≤ n), ∃ jk : Fin k → ℕ,
      (∀ r : Fin k, jk r < 2 * (n - r.val)) ∧
      ∀ b : Fin n, b.val < k →
        unfoldB n (w * (cycProdB n k jk)⁻¹) ⟨b.val, by omega⟩ = ⟨b.val, by omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun _ hb ↦ absurd hb (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨jk, hjk, hfix⟩ := ih (by omega)
      set P := cycProdB n k jk
      set wk := w * P⁻¹
      have hfix_rev : ∀ b : Fin n, b.val < k →
          unfoldB n wk (Fin.rev ⟨b.val, by omega⟩) = Fin.rev ⟨b.val, by omega⟩ := by
        intro b hb; rw [unfoldB_apply_rev, hfix b hb]
      let a : Fin n := ⟨k, hk⟩
      let pos := (unfoldB n wk).symm ⟨a.val, by omega⟩
      have hpos_ge : k ≤ pos.val := by
        by_contra hlt
        have hlt' : pos.val < k := Nat.not_le.mp hlt
        have heq := hfix ⟨pos.val, by omega⟩ hlt'
        have hpos_eq : unfoldB n wk pos = ⟨a.val, by omega⟩ := (unfoldB n wk).apply_symm_apply _
        have h1 : pos.val = a.val := congrArg Fin.val (heq.symm.trans hpos_eq)
        dsimp [a] at h1; omega
      have hpos_le : pos.val ≤ 2 * n - 1 - k := by
        by_contra hgt
        have hb_lt : 2 * n - 1 - pos.val < k := by omega
        have heq := hfix_rev ⟨2 * n - 1 - pos.val, by omega⟩ hb_lt
        have hrev_eq : Fin.rev (⟨2 * n - 1 - pos.val, by omega⟩ : Fin (2 * n)) = pos := by
          ext; simp; omega
        rw [hrev_eq] at heq
        have hpos_eq : unfoldB n wk pos = ⟨a.val, by omega⟩ := (unfoldB n wk).apply_symm_apply _
        have := congrArg Fin.val (heq.symm.trans hpos_eq)
        simp [a] at this; omega
      let ja := pos.val - k
      let jk' : Fin (k + 1) → ℕ := Fin.snoc jk ja
      refine ⟨jk', fun r ↦ ?_, fun b hb ↦ ?_⟩
      · refine Fin.lastCases ?_ ?_ r
        · simp only [jk', Fin.snoc_last, Fin.val_last]; omega
        · intro r'
          simp only [jk', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hjk r'
      · have hprod' : cycProdB n (k + 1) jk' = cycB n k ja * P := by
          change cycB n k (jk' (Fin.last k)) * (cycProdB n k fun r ↦ jk' r.castSucc) =
            cycB n k ja * P
          have hl : jk' (Fin.last k) = ja :=
            Fin.snoc_last (α := fun _ : Fin (k + 1) ↦ ℕ) ja jk
          have hc : (fun r : Fin k ↦ jk' r.castSucc) = jk :=
            funext fun r ↦ Fin.snoc_castSucc (α := fun _ : Fin (k + 1) ↦ ℕ) ja jk r
          rw [hl, hc]
        have hwk' : w * (cycProdB n (k + 1) jk')⁻¹ = wk * (cycB n k ja)⁻¹ := by
          rw [hprod', mul_inv_rev, mul_assoc]
        rw [hwk', map_mul, map_inv, Equiv.Perm.mul_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbk | hbk
        · have hfix_c := unfoldB_cycB_fixes_outside (b := ja) hk (by omega)
            (x := ⟨b.val, by omega⟩) (Or.inl hbk)
          have hinv_c : (unfoldB n (cycB n k ja))⁻¹ ⟨b.val, by omega⟩ = ⟨b.val, by omega⟩ :=
            (unfoldB n (cycB n k ja)).symm_apply_eq.mpr hfix_c.symm
          rw [hinv_c, hfix b hbk]
        · have hba : b = a := Fin.ext hbk
          rw [hba]
          have hadd := unfoldB_cycB_apply_add n k ja hk (by omega)
          have hpos_k : (⟨k + ja, by omega⟩ : Fin (2 * n)) = pos := by
            ext; simp [ja]; omega
          rw [hpos_k] at hadd
          have hinv_c : (unfoldB n (cycB n k ja))⁻¹ ⟨a.val, by omega⟩ = pos :=
            (unfoldB n (cycB n k ja)).symm_apply_eq.mpr hadd.symm
          rw [hinv_c]
          exact (unfoldB n wk).apply_symm_apply _
  obtain ⟨j, hj, hfix⟩ := hex n le_rfl
  have hhw : cycProdB n n j = w := by
    have hunf : unfoldB n (w * (cycProdB n n j)⁻¹) = 1 := by
      ext x
      by_cases hx : x.val < n
      · have hx_eq : x = ⟨(⟨x.val, hx⟩ : Fin n).val, by omega⟩ := Fin.ext rfl
        rw [hx_eq, hfix ⟨x.val, hx⟩ hx]; simp
      · let y : Fin n := ⟨2 * n - 1 - x.val, by omega⟩
        have heq : x = Fin.rev ⟨y.val, by omega⟩ := by ext; simp [y]; omega
        rw [heq, unfoldB_apply_rev, hfix y (by omega)]; simp
    have hinv_eq : w * (cycProdB n n j)⁻¹ = 1 :=
      unfoldB_injective n (hunf.trans (map_one (unfoldB n)).symm)
    exact (mul_inv_eq_one.mp hinv_eq).symm
  refine ⟨j, ⟨hj, hhw⟩, ?_⟩
  intro j' ⟨hj', hw'⟩
  funext a
  obtain ⟨k, rfl⟩ : ∃ k, a.val = k := ⟨a.val, rfl⟩
  have hpref : ∀ (m : ℕ) (hm : m ≤ n) (r : Fin m),
      j' ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ = j ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ := by
    intro m hm
    induction m with
    | zero => intro r; exact Fin.elim0 r
    | succ m ihm =>
      intro r
      have hmr : r.val < m + 1 := r.isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmr with hrm | hrm
      · exact ihm (by omega) ⟨r.val, hrm⟩
      · obtain rfl : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm
        let Pm : Fin m → ℕ := fun s ↦ j ⟨s.val, by have := s.isLt; omega⟩
        let Pm' : Fin m → ℕ := fun s ↦ j' ⟨s.val, by have := s.isLt; omega⟩
        have hPm_eq : Pm' = Pm := funext fun s ↦ ihm (by omega) s
        have h1 := cycProdB_eq_cycSuffixB_mul j (m + 1) hm
        have h2 := cycProdB_eq_cycSuffixB_mul j' (m + 1) hm
        have hmn : m < n := by omega
        have hprod1 : (cycProdB n (m + 1) fun s ↦ j ⟨s.val, by omega⟩) =
            cycB n m (j ⟨m, hmn⟩) * cycProdB n m Pm := rfl
        have hprod2 : (cycProdB n (m + 1) fun s ↦ j' ⟨s.val, by omega⟩) =
            cycB n m (j' ⟨m, hmn⟩) * cycProdB n m Pm' := rfl
        rw [hprod1] at h1; rw [hprod2, hPm_eq] at h2
        have hmul_eq : cycSuffixB n (m + 1) j' * cycB n m (j' ⟨m, hmn⟩) =
            cycSuffixB n (m + 1) j * cycB n m (j ⟨m, hmn⟩) :=
          mul_right_cancel (b := cycProdB n m Pm) (by
            calc (cycSuffixB n (m + 1) j' * cycB n m (j' ⟨m, hmn⟩)) * cycProdB n m Pm
                = cycSuffixB n (m + 1) j' * (cycB n m (j' ⟨m, hmn⟩) * cycProdB n m Pm) :=
                  mul_assoc _ _ _
              _ = cycProdB n n j' := h2.symm
              _ = w := hw'
              _ = cycProdB n n j := hhw.symm
              _ = cycSuffixB n (m + 1) j * (cycB n m (j ⟨m, hmn⟩) * cycProdB n m Pm) := h1
              _ = (cycSuffixB n (m + 1) j * cycB n m (j ⟨m, hmn⟩)) * cycProdB n m Pm :=
                  (mul_assoc _ _ _).symm)
        let am : Fin n := ⟨m, hmn⟩
        have hjam : m + j' am < 2 * n := by
          have hlt := hj' am
          dsimp [am] at hlt ⊢
          omega
        have hev := congrArg (fun u : SignedPerm n ↦ unfoldB n u ⟨m + j' am, hjam⟩) hmul_eq
        simp only [map_mul, Equiv.Perm.mul_apply] at hev
        rw [unfoldB_cycB_apply_add n m (j' am) hmn hjam,
          unfoldB_cycSuffixB_fixes_lt j' hj' (Or.inl (by omega))] at hev
        have hinv := congrArg (unfoldB n (cycSuffixB n (m + 1) j)).symm hev
        rw [(unfoldB n (cycSuffixB n (m + 1) j)).symm_apply_apply] at hinv
        have hfix_am : (unfoldB n (cycSuffixB n (m + 1) j)).symm ⟨m, by omega⟩ =
            ⟨m, by omega⟩ :=
          (unfoldB n (cycSuffixB n (m + 1) j)).symm_apply_eq.mpr
            (unfoldB_cycSuffixB_fixes_lt j hj (Or.inl (by omega))).symm
        rw [hfix_am] at hinv
        have hjam' : m + j am < 2 * n := by
          have hlt := hj am
          dsimp [am] at hlt ⊢
          omega
        have hadd : (⟨m + j' am, hjam⟩ : Fin (2 * n)) = ⟨m + j am, hjam'⟩ :=
          (unfoldB n (cycB n m (j am))).injective
            (hinv.symm.trans (unfoldB_cycB_apply_add n m (j am) hmn hjam').symm)
        have := congrArg Fin.val hadd
        simp [am] at this ⊢; omega
  exact hpref n le_rfl a

/-- The suffix product `cycSuffixB n i j` preserves `{x : Fin (2 * n) | i ≤ x.val}` (and hence the
upper-coordinate interval `[i, 2n - 1 - i]`) whenever `j a < 2 * (n - a)` for all `a`. -/
theorem unfoldB_cycSuffixB_ge_iff {n i : ℕ} (hi : i < n) (j : Fin n → ℕ)
    (hj : ∀ a : Fin n, j a < 2 * (n - a.val)) (x : Fin (2 * n)) :
    (⟨i, by omega⟩ : Fin (2 * n)) ≤ unfoldB n (cycSuffixB n i j) x ↔
      (⟨i, by omega⟩ : Fin (2 * n)) ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hlt
    have hlt' : x.val < i := Fin.lt_def.mp (Fin.not_le.mp hlt)
    rw [unfoldB_cycSuffixB_fixes_lt j hj (Or.inl hlt')] at h
    exact hlt h
  · by_contra hlt
    have hlt' : (unfoldB n (cycSuffixB n i j) x).val < i := Fin.lt_def.mp (Fin.not_le.mp hlt)
    have hfix := unfoldB_cycSuffixB_fixes_lt j hj (Or.inl hlt')
    have hfix' : unfoldB n (cycSuffixB n i j) (unfoldB n (cycSuffixB n i j) x) =
        unfoldB n (cycSuffixB n i j) x := hfix
    have hx_eq := (unfoldB n (cycSuffixB n i j)).injective hfix'
    rw [hx_eq] at hlt; exact hlt h

/-- Prefix order-preservation of the suffix cyclic-block product: on the upper-coordinate interval
`[i, 2n - 1 - i]`, the relative positions of values in `unfoldB n (cycSuffixB n i j)` match those
in `unfoldB n (cycProdB n n j)`. -/
theorem unfoldB_cycSuffixB_order_iff {n i : ℕ} (hi : i < n) (j : Fin n → ℕ)
    (hj : ∀ a : Fin n, j a < 2 * (n - a.val)) {u v : Fin (2 * n)}
    (hu : i ≤ u.val ∧ u.val ≤ 2 * n - 1 - i)
    (hv : i ≤ v.val ∧ v.val ≤ 2 * n - 1 - i) :
    (unfoldB n (cycSuffixB n i j))⁻¹ u < (unfoldB n (cycSuffixB n i j))⁻¹ v ↔
      (unfoldB n (cycProdB n n j))⁻¹ u < (unfoldB n (cycProdB n n j))⁻¹ v := by
  have hdecomp := cycProdB_eq_cycSuffixB_mul j i (by omega)
  rw [hdecomp, map_mul, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hmem : ∀ z : Fin (2 * n), i ≤ z.val ∧ z.val ≤ 2 * n - 1 - i →
      i ≤ ((unfoldB n (cycSuffixB n i j))⁻¹ z).val ∧
        ((unfoldB n (cycSuffixB n i j))⁻¹ z).val ≤ 2 * n - 1 - i := by
    intro z hz
    by_contra hout
    have hout' : ((unfoldB n (cycSuffixB n i j))⁻¹ z).val < i ∨
        2 * n - 1 - i < ((unfoldB n (cycSuffixB n i j))⁻¹ z).val := by omega
    have hfix := unfoldB_cycSuffixB_fixes_lt j hj hout'
    have hzeq : unfoldB n (cycSuffixB n i j) ((unfoldB n (cycSuffixB n i j))⁻¹ z) = z :=
      Equiv.apply_symm_apply (unfoldB n (cycSuffixB n i j)) z
    change unfoldB n (cycSuffixB n i j) ((unfoldB n (cycSuffixB n i j))⁻¹ z) = _ at hfix
    rw [hzeq] at hfix
    rw [hfix] at hout'
    omega
  refine ⟨fun hlt ↦ unfoldB_cycProdB_inv_strictMono i (by omega)
      (fun r ↦ j ⟨r.val, by omega⟩) (fun r ↦ hj ⟨r.val, by omega⟩)
      _ _ (hmem u hu) (hmem v hv) hlt, fun hlt ↦ ?_⟩
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
  · rw [heq] at hlt; exact lt_irrefl _ hlt
  · exact lt_asymm hlt (unfoldB_cycProdB_inv_strictMono i (by omega)
      (fun r ↦ j ⟨r.val, by omega⟩) (fun r ↦ hj ⟨r.val, by omega⟩)
      _ _ (hmem v hv) (hmem u hu) hgt)

end CyclicBlocksB

end Papers.arxiv_2303_03618
