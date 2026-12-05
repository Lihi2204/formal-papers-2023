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

public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.Monoid
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Basic Demazure Product Identities and Type-A Cyclic-Shift Decomposition

This module formalizes foundational properties of the Demazure (0-Hecke) product on Coxeter
groups and the type-`A` cyclic-shift / inversion-sequence decomposition of permutations, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_03618.wordProd_bruhatLE_demazureProd`,
  `Papers.arxiv_2303_03618.demazureProd_eq_wordProd_of_isReduced`,
  `Papers.arxiv_2303_03618.length_demazureProd_eq_length_iff_isReduced`,
  `Papers.arxiv_2303_03618.simple_demazureMul_eq_ite`,
  `Papers.arxiv_2303_03618.simple_demazureMul_of_length_lt`,
  `Papers.arxiv_2303_03618.simple_demazureMul_of_length_gt`: Bruhat dominance of the Demazure
  product over ordinary word products, reduced-word equality and length characterization, and the
  left simple-reflection step.
* `Papers.arxiv_2303_03618.wordProd_eq_demazureProd_not_isReduced_counterexample`: concrete
  counterexample in `Equiv.Perm (Fin 3)` (`ω = [0, 0, 0]`) showing that
  `wordProd ω = demazureProd ω` does not imply `IsReduced ω`.
* `Papers.arxiv_2303_03618.bruhatLE_demazureMul_iff`: characterization of the Bruhat lower
  interval `[1, w ⋆ u]` as `{a * b | a ≤ w, b ≤ u}`.
* `Papers.arxiv_2303_03618.permCoxeterSystem4_demazureMul_example`: concrete verification on
  `Equiv.Perm (Fin 4)` equipped with `TauCeti.permCoxeterSystem 4`.
* `Papers.arxiv_2303_03618.cycA`, `Papers.arxiv_2303_03618.cycA_apply`,
  `Papers.arxiv_2303_03618.cycA_symm_apply`, `Papers.arxiv_2303_03618.length_cycA`:
  type-`A` cyclic shifts `C_{a, b} = s_a s_{a+1} ⋯ s_{a+b-1}`, their permutation action,
  inverse action, and Coxeter length.
* `Papers.arxiv_2303_03618.invSeqA`, `Papers.arxiv_2303_03618.suffixCycA`,
  `Papers.arxiv_2303_03618.prefixCycA`, `Papers.arxiv_2303_03618.suffixCycA_eq_self`,
  `Papers.arxiv_2303_03618.prefixCycA_mul_suffixCycA`,
  `Papers.arxiv_2303_03618.prefixCycA_lt_iff`: inversion sequence of a permutation in
  `Equiv.Perm (Fin n)`, decomposition into cyclic shifts, and preservation of relative order on
  `{x | i ≤ x.val}`.

## Source correspondence

From `main.tex` (`arXiv:2303.03618`):

* `\label{lemma:moniod_properties}`: `wordProd_bruhatLE_demazureProd`,
  `demazureProd_eq_wordProd_of_isReduced`, `length_demazureProd_eq_length_iff_isReduced`,
  `wordProd_eq_demazureProd_not_isReduced_counterexample`, `simple_demazureMul_eq_ite`,
  `simple_demazureMul_of_length_lt`, `simple_demazureMul_of_length_gt`.
* `\label{prop:interval_product}`: `bruhatLE_demazureMul_iff`.
* `\label{fig:4231lower}`: `permCoxeterSystem4_demazureMul_example`.
* `\label{eqn:type_A_stringcomposition}`: `cycA`, `invSeqA`, `suffixCycA`, `prefixCycA`,
  `suffixCycA_eq_self`, `prefixCycA_mul_suffixCycA`, `prefixCycA_lt_iff`.
-/

public section

namespace Papers.arxiv_2303_03618

section CoxeterBasics

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The ordinary group product of any word in the simple reflections lies below its Demazure
product in the Bruhat order. -/
theorem wordProd_bruhatLE_demazureProd (ω : List B) :
    cs.BruhatLE (cs.wordProd ω) (cs.demazureProd ω) :=
  cs.bruhatLE_wordProd_demazureProd ω

/-- Note on `\label{lemma:moniod_properties}` (1): if `ω` is reduced then
`cs.wordProd ω = cs.demazureProd ω`, and in general `cs.IsReduced ω` is equivalent to
`cs.length (cs.demazureProd ω) = ω.length` (the paper's converse `wordProd ω = demazureProd ω →
IsReduced ω` is false; see `wordProd_eq_demazureProd_not_isReduced_counterexample`). -/
theorem demazureProd_eq_wordProd_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    cs.demazureProd ω = cs.wordProd ω :=
  cs.demazureProd_eq_wordProd_of_isReduced hω

/-- Length characterization of reducedness via the Demazure product:
`cs.length (cs.demazureProd ω) = ω.length ↔ cs.IsReduced ω`. -/
theorem length_demazureProd_eq_length_iff_isReduced (ω : List B) :
    cs.length (cs.demazureProd ω) = ω.length ↔ cs.IsReduced ω :=
  cs.length_demazureProd_eq_length_iff

/-- Left Demazure multiplication by a simple reflection `cs.simple i` fixes `w` when
`cs.length (cs.simple i * w) < cs.length w` and returns `cs.simple i * w` otherwise. -/
theorem simple_demazureMul_eq_ite (i : B) (w : W) :
    cs.demazureMul (cs.simple i) w =
      if cs.length (cs.simple i * w) < cs.length w then w else cs.simple i * w := by
  rw [cs.simple_demazureMul]
  rcases cs.length_simple_mul w i with hgt | hlt
  · have hnlt : ¬ cs.length (cs.simple i * w) < cs.length w := by omega
    have hnd : ¬ cs.IsLeftDescent w i := mt cs.isLeftDescent_iff.mp (by omega)
    rw [ite_eq_right hnlt, cs.demazureLeftStep_of_not_isLeftDescent hnd]
  · have hlt' : cs.length (cs.simple i * w) < cs.length w := by omega
    have hd : cs.IsLeftDescent w i := cs.isLeftDescent_iff.mpr hlt
    rw [ite_eq_left hlt', cs.demazureLeftStep_of_isLeftDescent hd]

/-- Left Demazure multiplication by a simple reflection `cs.simple i` fixes `w` when `sᵢ` is a
left descent of `w`. -/
theorem simple_demazureMul_of_length_lt {i : B} {w : W}
    (h : cs.length (cs.simple i * w) < cs.length w) :
    cs.demazureMul (cs.simple i) w = w := by
  rw [simple_demazureMul_eq_ite, ite_eq_left h]

/-- Left Demazure multiplication by a simple reflection `cs.simple i` equals `cs.simple i * w` when
`sᵢ` lengthens `w`. -/
theorem simple_demazureMul_of_length_gt {i : B} {w : W}
    (h : cs.length w < cs.length (cs.simple i * w)) :
    cs.demazureMul (cs.simple i) w = cs.simple i * w := by
  rw [simple_demazureMul_eq_ite, ite_eq_right (Nat.not_lt.mpr h.le)]

/-- Characterization of the Bruhat lower interval below `cs.demazureMul w u`: an element `z`
satisfies `z ≤ w ⋆ u` in the Bruhat order if and only if `z = a * b` for some `a ≤ w` and
`b ≤ u`. -/
theorem bruhatLE_demazureMul_iff (w u z : W) :
    cs.BruhatLE z (cs.demazureMul w u) ↔
      ∃ a b : W, cs.BruhatLE a w ∧ cs.BruhatLE b u ∧ z = a * b := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_isReduced w
  obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_isReduced u
  rw [PaperLib.CoxeterSystem.demazureMul_wordProd_of_isReduced cs h₁ h₂,
    PaperLib.CoxeterSystem.bruhatLE_demazureProd_append_iff cs,
    cs.demazureProd_eq_wordProd_of_isReduced h₁, cs.demazureProd_eq_wordProd_of_isReduced h₂]

end CoxeterBasics

section BruhatExample

/-- Concrete counterexample to the converse in Lemma `lemma:moniod_properties` (1): in
`Equiv.Perm (Fin 3)` (the symmetric group `S_3`), the non-reduced word `ω = [0, 0, 0]` satisfies
`wordProd ω = demazureProd ω` (both equal `s_0`). -/
theorem wordProd_eq_demazureProd_not_isReduced_counterexample :
    let cs := TauCeti.permCoxeterSystem 3
    let ω : List (Fin 2) := [0, 0, 0]
    cs.wordProd ω = cs.demazureProd ω ∧ ¬ cs.IsReduced ω := by
  intro cs ω
  have hwp : cs.wordProd ω = cs.simple 0 := by
    simp [ω, cs.wordProd_cons]
  have hdp : cs.demazureProd ω = cs.simple 0 := by
    rw [show ω = [0, 0, 0] from rfl, cs.demazureProd_cons_cons_self,
      cs.demazureProd_cons_cons_self, cs.demazureProd_singleton]
  refine ⟨hwp.trans hdp.symm, fun hred ↦ ?_⟩
  have h1 := hred.eq
  rw [hwp, cs.length_simple] at h1
  simp [ω] at h1

private lemma length_perm4 (σ : Equiv.Perm (Fin 4)) :
    (TauCeti.permCoxeterSystem 4).length σ =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j ∧ σ j < σ i then 1 else 0 := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.card_filter,
    Fintype.sum_prod_type]

/-- Concrete illustration in `Equiv.Perm (Fin 4)` equipped with `TauCeti.permCoxeterSystem 4`:
for `s i = (TauCeti.permCoxeterSystem 4).simple i`, we have `(s 1 * s 2) ⋆ s 0 = s 1 * s 2 * s 0`,
with `s 1 * s 2 ≤ s 0 * s 1 * s 2` and `s 0 ≤ s 1 * s 0` in the Bruhat order. -/
theorem permCoxeterSystem4_demazureMul_example :
    let cs := TauCeti.permCoxeterSystem 4
    let s : Fin 3 → Equiv.Perm (Fin 4) := cs.simple
    cs.demazureMul (s 1 * s 2) (s 0) = s 1 * s 2 * s 0 ∧
      cs.BruhatLE (s 1 * s 2) (s 0 * s 1 * s 2) ∧
      cs.BruhatLE (s 0) (s 1 * s 0) := by
  intro cs s
  refine ⟨?_, ?_, ?_⟩
  · apply PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs
    simp only [cs, s, length_perm4, TauCeti.permCoxeterSystem_simple, Fin.sum_univ_four,
      Fin.lt_def, Equiv.Perm.coe_mul, Function.comp_apply,
      TauCeti.BraidGroup.val_transposition_apply]
    decide
  · have hred : cs.IsReduced [0, 1, 2] := by
      rw [CoxeterSystem.IsReduced, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton]
      simp only [cs, length_perm4, TauCeti.permCoxeterSystem_simple, Fin.sum_univ_four,
        Fin.lt_def, Equiv.Perm.coe_mul, Function.comp_apply,
        TauCeti.BraidGroup.val_transposition_apply, List.length_cons, List.length_nil]
      decide
    exact (cs.bruhatLE_iff_exists_sublist_wordProd_eq hred).mpr
      ⟨[1, 2], by simp, by simp [s, cs.wordProd_cons]⟩
  · have hred : cs.IsReduced [1, 0] := by
      rw [CoxeterSystem.IsReduced, cs.wordProd_cons, cs.wordProd_singleton]
      simp only [cs, length_perm4, TauCeti.permCoxeterSystem_simple, Fin.sum_univ_four,
        Fin.lt_def, Equiv.Perm.coe_mul, Function.comp_apply,
        TauCeti.BraidGroup.val_transposition_apply, List.length_cons, List.length_nil]
      decide
    exact (cs.bruhatLE_iff_exists_sublist_wordProd_eq hred).mpr
      ⟨[0], by simp, by simp [s, cs.wordProd_singleton]⟩

end BruhatExample

section CyclicShiftA

/-- The type-`A` cyclic shift `C_{a, b} = s_a s_{a+1} ⋯ s_{a+b-1}` in `Equiv.Perm (Fin n)`
(with `C_{a, 0} = 1`), shifting `a, a + 1, …, a + b` cyclically to `a + 1, …, a + b, a` when
`a + b ≤ n`. -/
noncomputable def cycA (n a : ℕ) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | b + 1 =>
    if h : a + b < n - 1 then
      cycA n a b * (TauCeti.permCoxeterSystem n).simple ⟨a + b, h⟩
    else
      cycA n a b

/-- `cycA n a 0` is the identity permutation. -/
@[simp, grind =] theorem cycA_zero (n a : ℕ) : cycA n a 0 = 1 := (rfl)

/-- Right recurrence for `cycA n a (b + 1)` when `a + b < n - 1`. -/
theorem cycA_succ_right {n a b : ℕ} (h : a + b < n - 1) :
    cycA n a (b + 1) = cycA n a b * (TauCeti.permCoxeterSystem n).simple ⟨a + b, h⟩ := by
  simp [cycA, h]

/-- Pointwise evaluation of `cycA n a b` on `Fin n` for `a + b < n`: it sends
`a + b` to `a`, shifts `k ∈ [a, a + b)` to `k + 1`, and fixes all other elements. -/
theorem cycA_apply {n a b : ℕ} (hab : a + b < n) (x : Fin n) :
    (cycA n a b x : ℕ) =
      if (x : ℕ) = a + b then a
      else if a ≤ (x : ℕ) ∧ (x : ℕ) < a + b then (x : ℕ) + 1
      else (x : ℕ) := by
  induction b generalizing x with
  | zero =>
    simp only [cycA_zero, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | succ b ih =>
    have hlt : a + b < n - 1 := by omega
    rw [cycA_succ_right hlt, Equiv.Perm.mul_apply, ih (by omega),
      TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply]
    dsimp only
    split_ifs <;> omega

/-- Left recurrence for `cycA n a (b + 1)` when `a + b < n - 1`:
`C_{a, b + 1} = s_a * C_{a + 1, b}`. -/
theorem cycA_succ_left {n a b : ℕ} (h : a + b < n - 1) :
    cycA n a (b + 1) =
      (TauCeti.permCoxeterSystem n).simple ⟨a, by omega⟩ * cycA n (a + 1) b := by
  ext x
  rw [Equiv.Perm.mul_apply, TauCeti.permCoxeterSystem_simple]
  have h1 := cycA_apply (n := n) (a := a) (b := b + 1) (by omega) x
  have h2 := cycA_apply (n := n) (a := a + 1) (b := b) (by omega) x
  have h3 := TauCeti.BraidGroup.val_transposition_apply (⟨a, by omega⟩ : Fin (n - 1))
    (cycA n (a + 1) b x)
  rw [h1, h3, h2]
  dsimp only
  split_ifs <;> omega

/-- Pointwise evaluation of `(cycA n a b).symm` on `Fin n` for `a + b < n`: it sends `a` to
`a + b`, shifts `k ∈ (a, a + b]` to `k - 1`, and fixes all other elements. -/
theorem cycA_symm_apply {n a b : ℕ} (hab : a + b < n) (x : Fin n) :
    ((cycA n a b).symm x : ℕ) =
      if (x : ℕ) = a then a + b
      else if a < (x : ℕ) ∧ (x : ℕ) ≤ a + b then (x : ℕ) - 1
      else (x : ℕ) := by
  have hx : (cycA n a b ((cycA n a b).symm x) : ℕ) = (x : ℕ) := by simp
  rw [cycA_apply hab] at hx
  split_ifs at hx ⊢ <;> omega

/-- For `a + b < n`, the Coxeter length of `cycA n a b` in `TauCeti.permCoxeterSystem n` is `b`. -/
@[simp] theorem length_cycA {n a b : ℕ} (hab : a + b < n) :
    (TauCeti.permCoxeterSystem n).length (cycA n a b) = b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hlt : a + b < n - 1 := by omega
    rw [cycA_succ_right hlt]
    have hnd : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent (cycA n a b) ⟨a + b, hlt⟩ := by
      rw [TauCeti.isRightDescent_permCoxeterSystem_iff, Fin.not_lt]
      rw [Fin.le_iff_val_le_val, cycA_apply (by omega), cycA_apply (by omega),
        TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
      dsimp only
      split_ifs <;> omega
    rw [(TauCeti.permCoxeterSystem n).not_isRightDescent_iff.mp hnd, ih (by omega)]

end CyclicShiftA

section InversionDecomposition

/-- The `i`-th entry of the inversion sequence of `w : Equiv.Perm (Fin n)`: the number of values
`k > i` appearing strictly to the left of `i` in the one-line notation of `w`. -/
def invSeqA {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if hi : i < n then
    (Finset.univ.filter fun k : Fin n ↦ w.symm k < w.symm ⟨i, hi⟩ ∧ i < k.val).card
  else 0

/-- Definitional unfolding of `invSeqA`. -/
theorem invSeqA_def {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) :
    invSeqA w i = if hi : i < n then
      (Finset.univ.filter fun k : Fin n ↦ w.symm k < w.symm ⟨i, hi⟩ ∧ i < k.val).card
    else 0 := (rfl)

/-- For `n ≤ i`, `invSeqA w i = 0`. -/
theorem invSeqA_of_ge {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : n ≤ i) :
    invSeqA w i = 0 := by
  simp [invSeqA, Nat.not_lt.mpr hi]

/-- Upper bound `i + invSeqA w i ≤ n - 1` for every `i < n`. -/
theorem add_invSeqA_le {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    i + invSeqA w i ≤ n - 1 := by
  rw [invSeqA, dite_eq_left hi]
  have hsub : (Finset.univ.filter fun k : Fin n ↦ w.symm k < w.symm ⟨i, hi⟩ ∧ i < k.val) ⊆
      Finset.univ.filter fun k : Fin n ↦ i < k.val := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.2
  have hcard : (Finset.univ.filter fun k : Fin n ↦ i < k.val).card = n - 1 - i := by
    let f : Fin (n - 1 - i) ↪ Fin n :=
      ⟨fun j ↦ ⟨i + 1 + j.val, by omega⟩, fun a b h ↦ Fin.ext (by simp at h; omega)⟩
    have heq : (Finset.univ.filter fun k : Fin n ↦ i < k.val) = Finset.univ.map f := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      refine ⟨fun hk ↦ ⟨⟨k.val - (i + 1), by omega⟩,
        Fin.ext (by change i + 1 + (k.val - (i + 1)) = k.val; omega)⟩, ?_⟩
      rintro ⟨j, rfl⟩
      change i < i + 1 + j.val
      omega
    rw [heq, Finset.card_map, Finset.card_fin]
  have hle := (Finset.card_le_card hsub).trans_eq hcard
  omega

/-- Partial suffix product `C_{m - 1, j_{m - 1}} * ⋯ * C_{0, j_0}` of cyclic shifts associated
to the inversion sequence of `w : Equiv.Perm (Fin n)`. -/
noncomputable def suffixCycA {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | m + 1 => cycA n m (invSeqA w m) * suffixCycA w m

/-- `suffixCycA w 0` is the identity permutation. -/
@[simp, grind =] theorem suffixCycA_zero {n : ℕ} (w : Equiv.Perm (Fin n)) :
    suffixCycA w 0 = 1 := (rfl)

/-- Step recurrence `suffixCycA w (m + 1) = cycA n m (invSeqA w m) * suffixCycA w m`. -/
@[simp, grind =] theorem suffixCycA_succ {n : ℕ} (w : Equiv.Perm (Fin n)) (m : ℕ) :
    suffixCycA w (m + 1) = cycA n m (invSeqA w m) * suffixCycA w m := (rfl)

/-- Partial prefix product `C_{n - 2, j_{n - 2}} * ⋯ * C_{i, j_i}` of cyclic shifts associated
to the inversion sequence of `w : Equiv.Perm (Fin n)`. -/
noncomputable def prefixCycA {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) : Equiv.Perm (Fin n) :=
  if _hi : i < n - 1 then
    prefixCycA w (i + 1) * cycA n i (invSeqA w i)
  else
    1
termination_by n - 1 - i

/-- For `n - 1 ≤ i`, `prefixCycA w i = 1`. -/
theorem prefixCycA_of_ge {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : n - 1 ≤ i) :
    prefixCycA w i = 1 := by
  rw [prefixCycA, dite_eq_right (Nat.not_lt.mpr hi)]

/-- For `i < n - 1`, `prefixCycA w i = prefixCycA w (i + 1) * cycA n i (invSeqA w i)`. -/
theorem prefixCycA_of_lt {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n - 1) :
    prefixCycA w i = prefixCycA w (i + 1) * cycA n i (invSeqA w i) := by
  rw [prefixCycA, dite_eq_left hi]

private lemma suffixCycA_invariant {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∀ i ≤ n,
      (∀ x : Fin n, x.val < i → (suffixCycA w i).symm x = w.symm x) ∧
      (∀ x y : Fin n, i ≤ x.val → i ≤ y.val →
        ((suffixCycA w i).symm x < (suffixCycA w i).symm y ↔ x < y)) := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨fun x hx ↦ absurd hx (Nat.not_lt_zero _), fun x y _ _ ↦ ?_⟩
    rw [suffixCycA_zero]
    rfl
  | succ i ih =>
    obtain ⟨ihA, ihB⟩ := ih (by omega)
    have hle : i + invSeqA w i ≤ n - 1 := add_invSeqA_le w hi
    set j := invSeqA w i
    set σ := suffixCycA w i
    have hstepA : ∀ x : Fin n, x.val < i + 1 → (cycA n i j * σ).symm x = w.symm x := by
      intro x hx
      change ((cycA n i j * σ)⁻¹) x = w.symm x
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      change σ.symm ((cycA n i j).symm x) = w.symm x
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hlt | heq
      · have hfix : (cycA n i j).symm x = x := by
          apply Fin.ext
          rw [cycA_symm_apply (by omega)]
          split_ifs <;> omega
        rw [hfix]
        exact ihA x hlt
      · have hxi : x = ⟨i, hi⟩ := Fin.ext heq
        subst hxi
        let zj : Fin n := ⟨i + j, by omega⟩
        have hzj : (cycA n i j).symm ⟨i, hi⟩ = zj := by
          apply Fin.ext
          rw [cycA_symm_apply (by omega)]
          dsimp [zj]
          split_ifs <;> omega
        rw [hzj]
        let B : Finset (Fin n) := (Finset.univ.filter fun k : Fin n ↦ i ≤ k.val).image w.symm
        have haB : σ.symm zj ∈ B := by
          have hnot : σ.symm zj ∉ (Finset.univ.filter fun k : Fin n ↦ k.val < i).image w.symm := by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
              not_and]
            intro k hk heqk
            rw [← ihA k hk] at heqk
            have hkz := σ.symm.injective heqk
            have := congrArg Fin.val hkz
            dsimp [zj] at this
            omega
          have hcompl : B = Finset.univ \
              (Finset.univ.filter fun k : Fin n ↦ k.val < i).image w.symm := by
            ext p
            simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff]
            constructor
            · rintro ⟨k, hk, rfl⟩
              rintro ⟨k', hk', heq'⟩
              have := congrArg Fin.val (w.symm.injective heq')
              omega
            · intro hnot'
              refine ⟨w p, ?_, w.symm_apply_apply p⟩
              by_contra hlt'
              exact hnot' ⟨w p, Nat.not_le.mp hlt', w.symm_apply_apply p⟩
          rw [hcompl, Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, hnot⟩
        have hbB : w.symm ⟨i, hi⟩ ∈ B :=
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
        have hBσ : B = (Finset.univ.filter fun k : Fin n ↦ i ≤ k.val).image σ.symm := by
          ext p
          simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩
            refine ⟨σ (w.symm k), ?_, σ.symm_apply_apply _⟩
            by_contra hlt'
            have hlt'' : (σ (w.symm k)).val < i := Nat.not_le.mp hlt'
            have heq' := ihA (σ (w.symm k)) hlt''
            rw [σ.symm_apply_apply] at heq'
            have := congrArg Fin.val (w.symm.injective heq')
            omega
          · rintro ⟨k, hk, rfl⟩
            refine ⟨w (σ.symm k), ?_, w.symm_apply_apply _⟩
            by_contra hlt'
            have hlt'' : (w (σ.symm k)).val < i := Nat.not_le.mp hlt'
            have heq' := ihA (w (σ.symm k)) hlt''
            rw [w.symm_apply_apply] at heq'
            have := congrArg Fin.val (σ.symm.injective heq')
            omega
        have hcardA : (B.filter fun p ↦ p < σ.symm zj).card = j := by
          rw [hBσ, Finset.filter_image, Finset.card_image_of_injective _ σ.symm.injective,
            Finset.filter_filter]
          have hfilt : (Finset.univ.filter fun k : Fin n ↦ i ≤ k.val ∧ σ.symm k < σ.symm zj) =
              Finset.univ.filter fun k : Fin n ↦ i ≤ k.val ∧ k.val < i + j := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hk, hlt'⟩ ↦ ⟨hk, ?_⟩, fun ⟨hk, hlt'⟩ ↦ ⟨hk, ?_⟩⟩
            · exact (ihB k zj hk (by dsimp [zj]; omega)).mp hlt'
            · exact (ihB k zj hk (by dsimp [zj]; omega)).mpr hlt'
          rw [hfilt]
          let f : Fin j ↪ Fin n :=
            ⟨fun t ↦ ⟨i + t.val, by omega⟩, fun a b h ↦ Fin.ext (by simp at h; omega)⟩
          have himg : (Finset.univ.filter fun k : Fin n ↦ i ≤ k.val ∧ k.val < i + j) =
              Finset.univ.map f := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
            refine ⟨fun ⟨hk1, hk2⟩ ↦ ⟨⟨k.val - i, by omega⟩,
              Fin.ext (by change i + (k.val - i) = k.val; omega)⟩, ?_⟩
            rintro ⟨t, rfl⟩
            change i ≤ i + t.val ∧ i + t.val < i + j
            omega
          rw [himg, Finset.card_map, Finset.card_fin]
        have hcardB : (B.filter fun p ↦ p < w.symm ⟨i, hi⟩).card = j := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ w.symm.injective,
            Finset.filter_filter]
          have hfilt : (Finset.univ.filter fun k : Fin n ↦ i ≤ k.val ∧ w.symm k < w.symm ⟨i, hi⟩) =
              Finset.univ.filter fun k : Fin n ↦ w.symm k < w.symm ⟨i, hi⟩ ∧ i < k.val := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hk, hlt'⟩
              refine ⟨hlt', ?_⟩
              by_cases hki : k.val = i
              · have hkfin : k = ⟨i, hi⟩ := Fin.ext hki
                rw [hkfin] at hlt'
                exact absurd hlt' (lt_irrefl _)
              · omega
            · rintro ⟨hlt', hk⟩
              exact ⟨by omega, hlt'⟩
          rw [hfilt]
          dsimp [j]
          rw [invSeqA, dite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hsub : (B.filter fun p ↦ p < σ.symm zj) ⊂ (B.filter fun p ↦ p < w.symm ⟨i, hi⟩) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun p hp ↦ ?_, fun heq' ↦ ?_⟩
            · simp only [Finset.mem_filter] at hp ⊢
              exact ⟨hp.1, lt_trans hp.2 hlt'⟩
            · have hmem : σ.symm zj ∈ B.filter fun p ↦ p < w.symm ⟨i, hi⟩ :=
                Finset.mem_filter.mpr ⟨haB, hlt'⟩
              rw [← heq', Finset.mem_filter] at hmem
              exact lt_irrefl _ hmem.2
          have := Finset.card_lt_card hsub
          omega
        · have hsub : (B.filter fun p ↦ p < w.symm ⟨i, hi⟩) ⊂ (B.filter fun p ↦ p < σ.symm zj) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun p hp ↦ ?_, fun heq' ↦ ?_⟩
            · simp only [Finset.mem_filter] at hp ⊢
              exact ⟨hp.1, lt_trans hp.2 hgt'⟩
            · have hmem : w.symm ⟨i, hi⟩ ∈ B.filter fun p ↦ p < σ.symm zj :=
                Finset.mem_filter.mpr ⟨hbB, hgt'⟩
              rw [← heq', Finset.mem_filter] at hmem
              exact lt_irrefl _ hmem.2
          have := Finset.card_lt_card hsub
          omega
    refine ⟨hstepA, fun x y hx hy ↦ ?_⟩
    change ((cycA n i j * σ)⁻¹) x < ((cycA n i j * σ)⁻¹) y ↔ x < y
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change σ.symm ((cycA n i j).symm x) < σ.symm ((cycA n i j).symm y) ↔ x < y
    have hx' : i ≤ ((cycA n i j).symm x).val := by
      rw [cycA_symm_apply (by omega)]
      split_ifs <;> omega
    have hy' : i ≤ ((cycA n i j).symm y).val := by
      rw [cycA_symm_apply (by omega)]
      split_ifs <;> omega
    rw [ihB _ _ hx' hy', Fin.lt_def, Fin.lt_def,
      cycA_symm_apply (by omega), cycA_symm_apply (by omega)]
    split_ifs <;> omega

/-- The full cyclic-shift product `suffixCycA w (n - 1)` reconstructs `w`. -/
theorem suffixCycA_eq_self {n : ℕ} (w : Equiv.Perm (Fin n)) :
    suffixCycA w (n - 1) = w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext x
    exact x.elim0
  · have hinv := (suffixCycA_invariant w (n - 1) (by omega)).1
    apply Equiv.symm_bijective.injective
    refine Equiv.ext fun x ↦ ?_
    by_cases hx : x.val < n - 1
    · exact hinv x hx
    · have hxeq : x = ⟨n - 1, by omega⟩ := Fin.ext (by change x.val = n - 1; omega)
      rw [hxeq]
      by_contra hne
      have hy : (w ((suffixCycA w (n - 1)).symm ⟨n - 1, by omega⟩)).val < n - 1 := by
        have hne' : w ((suffixCycA w (n - 1)).symm ⟨n - 1, by omega⟩) ≠ ⟨n - 1, by omega⟩ := by
          intro heq
          apply hne
          have := congrArg w.symm heq
          rw [w.symm_apply_apply] at this
          exact this
        have hval_ne : (w ((suffixCycA w (n - 1)).symm ⟨n - 1, by omega⟩)).val ≠ n - 1 := by
          intro hval
          exact hne' (Fin.ext hval)
        have hlt := (w ((suffixCycA w (n - 1)).symm ⟨n - 1, by omega⟩)).isLt
        omega
      have heq := hinv (w ((suffixCycA w (n - 1)).symm ⟨n - 1, by omega⟩)) hy
      rw [w.symm_apply_apply] at heq
      have hinj : w ((suffixCycA w (n - 1)).symm ⟨n - 1, by omega⟩) = ⟨n - 1, by omega⟩ :=
        (suffixCycA w (n - 1)).symm.injective heq
      have hinj' : (suffixCycA w (n - 1)).symm ⟨n - 1, by omega⟩ = w.symm ⟨n - 1, by omega⟩ := by
        have := congrArg w.symm hinj
        rwa [w.symm_apply_apply] at this
      exact hne hinj'

/-- `suffixCycA w n` also equals `w`. -/
theorem suffixCycA_nat_eq_self {n : ℕ} (w : Equiv.Perm (Fin n)) :
    suffixCycA w n = w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext x
    exact x.elim0
  · have hsub : n = (n - 1) + 1 := by omega
    have hzero : invSeqA w (n - 1) = 0 := by
      have := add_invSeqA_le w (i := n - 1) (by omega)
      omega
    have hstep : suffixCycA w n = suffixCycA w ((n - 1) + 1) := congrArg (suffixCycA w) hsub
    rw [hstep, suffixCycA_succ, hzero, cycA_zero, one_mul, suffixCycA_eq_self]

/-- Splitting identity `prefixCycA w i * suffixCycA w i = w` for all `i ≤ n`. -/
theorem prefixCycA_mul_suffixCycA {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) :
    prefixCycA w i * suffixCycA w i = w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext x
    exact x.elim0
  · by_cases hin : i = n
    · subst hin
      rw [prefixCycA_of_ge w (by omega), one_mul, suffixCycA_nat_eq_self]
    · have hi' : i ≤ n - 1 := by omega
      suffices h : ∀ k ≤ n - 1, prefixCycA w (n - 1 - k) * suffixCycA w (n - 1 - k) = w by
        simpa [Nat.sub_sub_self hi'] using h (n - 1 - i) (by omega)
      intro k hk
      induction k with
      | zero =>
        simp [prefixCycA_of_ge w le_rfl, suffixCycA_eq_self]
      | succ k ih =>
        have hlt : n - 1 - (k + 1) < n - 1 := by omega
        have hsucc : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
        rw [prefixCycA_of_lt w hlt, mul_assoc, ← suffixCycA_succ, ← hsucc]
        exact ih (by omega)

/-- The full cyclic-shift factorization `prefixCycA w 0 = w`. -/
@[simp] theorem prefixCycA_zero {n : ℕ} (w : Equiv.Perm (Fin n)) :
    prefixCycA w 0 = w := by
  simpa using prefixCycA_mul_suffixCycA w (Nat.zero_le n)

private lemma prefixCycA_symm_ge {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (x : Fin n)
    (hx : i ≤ x.val) : i ≤ ((prefixCycA w i).symm x).val := by
  by_cases hi : n - 1 ≤ i
  · rw [prefixCycA_of_ge w hi]
    exact hx
  · suffices h : ∀ k m (y : Fin n), m < n → n - 1 - m = k → m ≤ y.val →
        m ≤ ((prefixCycA w m).symm y).val from
      h (n - 1 - i) i x (by omega) rfl hx
    intro k
    induction k with
    | zero =>
      intro m y hm hsub hym
      rw [prefixCycA_of_ge w (by omega)]
      exact hym
    | succ k ih =>
      intro m y hm hsub hym
      have hm_lt : m < n - 1 := by omega
      rw [prefixCycA_of_lt w hm_lt]
      change m ≤ (((prefixCycA w (m + 1) * cycA n m (invSeqA w m))⁻¹) y).val
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      change m ≤ ((cycA n m (invSeqA w m)).symm ((prefixCycA w (m + 1)).symm y)).val
      have hle : m + invSeqA w m ≤ n - 1 := add_invSeqA_le w hm
      have h2 : ∀ z : Fin n, m ≤ z.val → m ≤ ((cycA n m (invSeqA w m)).symm z).val := by
        intro z hz
        rw [cycA_symm_apply (by omega)]
        split_ifs <;> omega
      rcases eq_or_lt_of_le hym with hmy | hlt
      · have hyfix : prefixCycA w (m + 1) ⟨m, hm⟩ = ⟨m, hm⟩ := by
          clear h2 ih k hsub
          suffices hf : ∀ d m', m' ≤ n - 1 → n - 1 - m' = d →
              ∀ z : Fin n, z.val < m' → prefixCycA w m' z = z by
            have hz : (⟨m, hm⟩ : Fin n).val < m + 1 := Nat.lt_succ_self m
            exact hf (n - 1 - (m + 1)) (m + 1) (by omega) rfl ⟨m, hm⟩ hz
          intro d
          induction d with
          | zero =>
            intro m' hm' hsub' z hz
            rw [prefixCycA_of_ge w (by omega), Equiv.Perm.one_apply]
          | succ d ihd =>
            intro m' hm' hsub' z hz
            rw [prefixCycA_of_lt w (by omega), Equiv.Perm.mul_apply]
            have hcz : cycA n m' (invSeqA w m') z = z := by
              have hle' : m' + invSeqA w m' ≤ n - 1 := add_invSeqA_le w (by omega)
              ext; rw [cycA_apply (by omega)]; split_ifs <;> omega
            rw [hcz]
            exact ihd (m' + 1) (by omega) (by omega) z (by omega)
        have hsymm_fix : (prefixCycA w (m + 1)).symm ⟨m, hm⟩ = ⟨m, hm⟩ :=
          (prefixCycA w (m + 1)).symm_apply_eq.mpr hyfix.symm
        have hy_eq : y = ⟨m, hm⟩ := Fin.ext hmy.symm
        rw [hy_eq, hsymm_fix]
        exact h2 ⟨m, hm⟩ le_rfl
      · have h1 := ih (m + 1) y (by omega) (by omega) hlt
        exact h2 _ (by omega)

/-- Relative-order preservation: on `{x : Fin n | i ≤ x.val}`, `(prefixCycA w i).symm` induces the
same linear order as `w.symm`. -/
theorem prefixCycA_lt_iff {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n)
    {x y : Fin n} (hx : i ≤ x.val) (hy : i ≤ y.val) :
    (prefixCycA w i).symm x < (prefixCycA w i).symm y ↔ w.symm x < w.symm y := by
  have hsplit : (suffixCycA w i).symm * (prefixCycA w i).symm = w.symm := by
    change (suffixCycA w i)⁻¹ * (prefixCycA w i)⁻¹ = w⁻¹
    rw [← mul_inv_rev, prefixCycA_mul_suffixCycA w hi]
  have hwx : w.symm x = (suffixCycA w i).symm ((prefixCycA w i).symm x) := by
    rw [← hsplit, Equiv.Perm.mul_apply]
  have hwy : w.symm y = (suffixCycA w i).symm ((prefixCycA w i).symm y) := by
    rw [← hsplit, Equiv.Perm.mul_apply]
  rw [hwx, hwy]
  exact ((suffixCycA_invariant w i hi).2 _ _
    (prefixCycA_symm_ge w x hx) (prefixCycA_symm_ge w y hy)).symm

end InversionDecomposition

end Papers.arxiv_2303_03618
