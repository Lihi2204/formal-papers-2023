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

public import Papers.arxiv_2303_03618.Basic

/-!
# Type-A Hopping Operator and Demazure Product Formula

This module formalizes Sections 2 and 3 of Tina Li, Suho Oh, Edward Richmond, Grace Yan, and
Kimberley You, *Demazure Product of Permutations and Hopping*, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_03618.hopStepA`, `Papers.arxiv_2303_03618.hopA`: single-step selection and
  iterated type-`A` hopping operator `h_{t, L}` on `Equiv.Perm (Fin n)` with basic API
  (`hopA_def`, `hopA_of_none`, `hopA_of_some`, `hopA_nil`, `hopA_filter_gt`, `hopA_singleton`,
  `hopA_idem`) and worked `S_9` examples (`hopA_example_one`, `hopA_example_two`).
* `Papers.arxiv_2303_03618.lem_transhop_eq_counterexample`,
  `Papers.arxiv_2303_03618.cor_shcomm_eq_counterexample`: counterexamples in `Equiv.Perm (Fin 3)`
  showing that `i = t` (resp. `a = t, b = 1`) breaks commutation in `\label{lem:transhop}` and
  `\label{cor:shcomm}`.
* `Papers.arxiv_2303_03618.simple_mul_hopA`, `Papers.arxiv_2303_03618.cycA_mul_hopA`: sharp
  commutation relations of `hopA t L` with simple transpositions (`t.val < i.val`) and cyclic
  shifts (`t.val < a ∨ b = 0`, with `a + b < n ∨ b = 0`), plus the `S_6` example
  `simple_mul_hopA_example`.
* `Papers.arxiv_2303_03618.cycA_eq_wordProd`, `Papers.arxiv_2303_03618.demazureMul_cycA`,
  `Papers.arxiv_2303_03618.demazureMul_cycA_example`: hopping formula for `C_{i, b} ⋆ v` and
  its `S_9` worked example.
* `Papers.arxiv_2303_03618.leftSubwordA`, `Papers.arxiv_2303_03618.hopProdFromA`,
  `Papers.arxiv_2303_03618.hopProdA`,
  `Papers.arxiv_2303_03618.demazureMul_perm_eq_hopProdA`: left subwords `w ↖ a`, composed
  hopping operator, the main type-`A` Demazure hopping theorem `w ⋆ v = hopProdA w (w * v)`, and
  the `S_7` worked example `demazureMul_perm_eq_hopProdA_example`.

## Source correspondence

From `main.tex` (`arXiv:2303.03618`, lines 409–525):

* `\label{def:hopping_typeA}`: `hopStepA`, `hopA`, `hopA_example_one`, `hopA_example_two`.
* `\label{lem:transhop}`: `simple_mul_hopA`, `lem_transhop_eq_counterexample`,
  `simple_mul_hopA_example`.
* `\label{cor:shcomm}`: `cycA_mul_hopA`, `cor_shcomm_eq_counterexample`.
* `\label{prop:cyclehop}`: `cycA_eq_wordProd`, `demazureMul_cycA`, `demazureMul_cycA_example`.
* `\label{def:typeA_left_subword}`: `leftSubwordA`, `leftSubwordA_example_one`,
  `leftSubwordA_example_two`.
* `\label{thm:main}`: `hopProdFromA`, `hopProdA`, `demazureMul_perm_eq_hopProdA`,
  `demazureMul_perm_eq_hopProdA_example`.

## Formalization Notes

* `\label{lem:transhop}` and `\label{cor:shcomm}`: The paper states `i ≥ t` in
  `\label{lem:transhop}` and `a ≥ t` in `\label{cor:shcomm}`. Both fail when `i = t`
  (resp. `a = t, b ≥ 1`) because `s_t` maps `t + 1` to `t`, removing `t + 1 > t` from the
  admissible list. See `lem_transhop_eq_counterexample` and `cor_shcomm_eq_counterexample`, and
  the sharp repaired conditions `t.val < i.val` (`simple_mul_hopA`) and `t.val < a ∨ b = 0`
  (`cycA_mul_hopA`).
-/

public section

namespace Papers.arxiv_2303_03618

section HoppingA

/-- One hopping step for `hopA`: finds the element furthest to the right in `L` that is strictly
greater than `t` and lies strictly to the right of `t` in the one-line notation of `w`
(`w.symm t < w.symm q`), returning `none` if no such element exists. -/
def hopStepA {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) : Option (Fin n) :=
  L.reverse.find? fun q ↦ decide (t < q ∧ w.symm t < w.symm q)

/-- Definitional unfolding of `hopStepA`. -/
theorem hopStepA_def {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    hopStepA t L w = L.reverse.find? fun q ↦ decide (t < q ∧ w.symm t < w.symm q) := (rfl)

/-- `hopStepA` on the empty list always returns `none`. -/
@[simp] theorem hopStepA_nil {n : ℕ} (t : Fin n) (w : Equiv.Perm (Fin n)) :
    hopStepA t [] w = none := by
  simp [hopStepA_def]

/-- Specification of `hopStepA t L w = some q`: `q` belongs to `L`, satisfies `t < q`, and lies
strictly to the right of `t` in `w`. -/
theorem hopStepA_eq_some_spec {n : ℕ} {t q : Fin n} {L : List (Fin n)} {w : Equiv.Perm (Fin n)}
    (h : hopStepA t L w = some q) : q ∈ L ∧ t < q ∧ w.symm t < w.symm q := by
  rw [hopStepA_def] at h
  have hmem : q ∈ L.reverse := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact ⟨List.mem_reverse.mp hmem, hpred.1, hpred.2⟩

/-- Characterization of `hopStepA t L w = none`: no element `q ∈ L` satisfies both `t < q` and
`w.symm t < w.symm q`. -/
theorem hopStepA_eq_none_iff {n : ℕ} {t : Fin n} {L : List (Fin n)} {w : Equiv.Perm (Fin n)} :
    hopStepA t L w = none ↔ ∀ q ∈ L, ¬ (t < q ∧ w.symm t < w.symm q) := by
  rw [hopStepA_def, List.find?_eq_none]
  simp [List.mem_reverse, decide_eq_true_eq]

private lemma swap_mul_symm_fst {n : ℕ} (t q : Fin n) (w : Equiv.Perm (Fin n)) :
    (Equiv.swap t q * w).symm t = w.symm q := by
  change (Equiv.swap t q * w)⁻¹ t = w.symm q
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  change w.symm ((Equiv.swap t q).symm t) = w.symm q
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

private lemma swap_mul_symm_snd {n : ℕ} (t q : Fin n) (w : Equiv.Perm (Fin n)) :
    (Equiv.swap t q * w).symm q = w.symm t := by
  change (Equiv.swap t q * w)⁻¹ q = w.symm t
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  change w.symm ((Equiv.swap t q).symm q) = w.symm t
  rw [Equiv.symm_swap, Equiv.swap_apply_right]

private lemma swap_mul_symm_of_ne {n : ℕ} {t q x : Fin n} (hxt : x ≠ t) (hxq : x ≠ q)
    (w : Equiv.Perm (Fin n)) : (Equiv.swap t q * w).symm x = w.symm x := by
  change (Equiv.swap t q * w)⁻¹ x = w.symm x
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  change w.symm ((Equiv.swap t q).symm x) = w.symm x
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxt hxq]

/-- Truncating `L` to elements strictly greater than `t` does not change `hopStepA t L w`. -/
theorem hopStepA_filter_gt {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    hopStepA t (L.filter fun q ↦ decide (t < q)) w = hopStepA t L w := by
  rw [hopStepA_def, hopStepA_def, ← List.filter_reverse, List.find?_filter]
  congr 1
  ext q
  simp only [decide_eq_true_eq, decide_eq_decide]
  tauto

/-- The type-`A` hopping operator `h_{t, L} : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)`: repeatedly
swaps `t` with the element `q` returned by `hopStepA t L w` until `hopStepA t L w = none`. -/
def hopA {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  match h : hopStepA t L w with
  | none => w
  | some q =>
    have hlt : w.symm t < w.symm q := (hopStepA_eq_some_spec h).2.2
    have _hdec : n - 1 - ((Equiv.swap t q * w).symm t).val < n - 1 - (w.symm t).val := by
      rw [swap_mul_symm_fst]
      have hq : (w.symm q).val < n := (w.symm q).isLt
      have htq : (w.symm t).val < (w.symm q).val := hlt
      omega
    hopA t L (Equiv.swap t q * w)
termination_by n - 1 - (w.symm t).val

/-- When `hopStepA t L w = none`, `hopA t L w = w`. -/
theorem hopA_of_none {n : ℕ} {t : Fin n} {L : List (Fin n)} {w : Equiv.Perm (Fin n)}
    (h : hopStepA t L w = none) : hopA t L w = w := by
  rw [hopA.eq_1]
  split
  · rfl
  · rename_i q hq
    cases h.symm.trans hq

/-- When `hopStepA t L w = some q`, `hopA t L w` steps to `hopA t L (Equiv.swap t q * w)`. -/
theorem hopA_of_some {n : ℕ} {t q : Fin n} {L : List (Fin n)} {w : Equiv.Perm (Fin n)}
    (h : hopStepA t L w = some q) : hopA t L w = hopA t L (Equiv.swap t q * w) := by
  rw [hopA.eq_1]
  split
  · rename_i hnone
    cases h.symm.trans hnone
  · rename_i q' hq'
    have hqq' : q = q' := Option.some.inj (h.symm.trans hq')
    subst hqq'
    rfl

/-- One-step unfolding equation for `hopA`. -/
theorem hopA_def {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    hopA t L w =
      match hopStepA t L w with
      | none => w
      | some q => hopA t L (Equiv.swap t q * w) := by
  cases h : hopStepA t L w with
  | none => exact hopA_of_none h
  | some q => exact hopA_of_some h

/-- Hopping along the empty list is the identity on permutations. -/
@[simp] theorem hopA_nil {n : ℕ} (t : Fin n) (w : Equiv.Perm (Fin n)) :
    hopA t [] w = w :=
  hopA_of_none (hopStepA_nil t w)

/-- Induction principle along the hopping steps of `hopA t L`: to prove `P w (hopA t L w)` for
all `w`, it suffices to handle the terminal case `hopStepA t L w = none` and the step case
`hopStepA t L w = some q`. -/
theorem hopA_induction {n : ℕ} (t : Fin n) (L : List (Fin n))
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop)
    (hbase : ∀ w, hopStepA t L w = none → P w w)
    (hstep : ∀ w q, hopStepA t L w = some q →
      P (Equiv.swap t q * w) (hopA t L (Equiv.swap t q * w)) →
      P w (hopA t L (Equiv.swap t q * w)))
    (w : Equiv.Perm (Fin n)) : P w (hopA t L w) := by
  suffices h : ∀ d w, n - 1 - (w.symm t).val = d → P w (hopA t L w) from h _ w rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hd
    cases hq : hopStepA t L w with
    | none =>
      rw [hopA_of_none hq]
      exact hbase w hq
    | some q =>
      have hlt : w.symm t < w.symm q := (hopStepA_eq_some_spec hq).2.2
      have hdec : n - 1 - ((Equiv.swap t q * w).symm t).val < d := by
        rw [← hd, swap_mul_symm_fst]
        have hq' : (w.symm q).val < n := (w.symm q).isLt
        have htq : (w.symm t).val < (w.symm q).val := hlt
        omega
      rw [hopA_of_some hq]
      exact hstep w q hq (ih _ hdec _ rfl)

/-- Truncating `L` to elements strictly greater than `t` does not change `hopA t L w`. -/
theorem hopA_filter_gt {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    hopA t (L.filter fun q ↦ decide (t < q)) w = hopA t L w := by
  apply hopA_induction t L (fun w res ↦ hopA t (L.filter fun q ↦ decide (t < q)) w = res)
  · intro w hnone
    exact hopA_of_none ((hopStepA_filter_gt t L w).trans hnone)
  · intro w q hsome ih
    rw [hopA_of_some ((hopStepA_filter_gt t L w).trans hsome)]
    exact ih

/-- Evaluation of `hopA` on a singleton list `[q]`: swaps `t` and `q` if `t < q` and `q` lies
strictly to the right of `t` in `w`, and fixes `w` otherwise. -/
theorem hopA_singleton {n : ℕ} (t q : Fin n) (w : Equiv.Perm (Fin n)) :
    hopA t [q] w = if t < q ∧ w.symm t < w.symm q then Equiv.swap t q * w else w := by
  by_cases hcond : t < q ∧ w.symm t < w.symm q
  · have hs1 : hopStepA t [q] w = some q := by
      simp [hopStepA_def, hcond]
    have hs2 : hopStepA t [q] (Equiv.swap t q * w) = none := by
      rw [hopStepA_eq_none_iff]
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      rw [swap_mul_symm_fst, swap_mul_symm_snd]
      intro hlt
      exact lt_asymm hcond.2 hlt.2
    rw [hopA_of_some hs1, hopA_of_none hs2, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
  · have hs1 : hopStepA t [q] w = none := by
      rw [hopStepA_eq_none_iff]
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hcond
    rw [hopA_of_none hs1, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]

/-- At the termination of `hopA t L w`, no further step is possible. -/
theorem hopStepA_hopA_eq_none {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    hopStepA t L (hopA t L w) = none := by
  apply hopA_induction t L (fun _ res ↦ hopStepA t L res = none)
  · exact fun _ h ↦ h
  · exact fun _ _ _ ih ↦ ih

/-- Applying `hopA t L` twice is the same as applying it once. -/
@[simp] theorem hopA_idem {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    hopA t L (hopA t L w) = hopA t L w :=
  hopA_of_none (hopStepA_hopA_eq_none t L w)

/-- Every value strictly smaller than `t` stays at its original position under `hopA t L`. -/
theorem hopA_symm_eq_of_lt {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n))
    {x : Fin n} (hx : x < t) : (hopA t L w).symm x = w.symm x := by
  apply hopA_induction t L (fun w res ↦ res.symm x = w.symm x)
  · exact fun _ _ ↦ rfl
  · intro w q hsome ih
    have hspec := hopStepA_eq_some_spec hsome
    rw [ih, swap_mul_symm_of_ne (ne_of_lt hx) (ne_of_lt (lt_trans hx hspec.2.1))]

/-- Every position holding a value strictly smaller than `t` is fixed by `hopA t L`. -/
theorem hopA_apply_of_lt {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n))
    {pos : Fin n} (hpos : w pos < t) : hopA t L w pos = w pos := by
  have h := hopA_symm_eq_of_lt t L w hpos
  rw [w.symm_apply_apply] at h
  exact ((hopA t L w).symm_apply_eq.mp h).symm

/-- The position of `t` moves weakly to the right under `hopA t L`. -/
theorem hopA_symm_t_le {n : ℕ} (t : Fin n) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    w.symm t ≤ (hopA t L w).symm t := by
  apply hopA_induction t L (fun w res ↦ w.symm t ≤ res.symm t)
  · exact fun _ _ ↦ le_rfl
  · intro w q hsome ih
    have hlt : w.symm t < w.symm q := (hopStepA_eq_some_spec hsome).2.2
    rw [swap_mul_symm_fst] at ih
    exact le_trans hlt.le ih

/-- Worked example 1 from `\label{def:hopping_typeA}` in `S_9` (0-based `Fin 9`):
`h_{0, [1,2,3,4,5,6,7]}(891726435) = 897625431`. -/
theorem hopA_example_one :
    let w891726435 : Equiv.Perm (Fin 9) :=
      ⟨![7, 8, 0, 6, 1, 5, 3, 2, 4], ![2, 4, 7, 6, 8, 5, 3, 0, 1], by decide, by decide⟩
    let w897625431 : Equiv.Perm (Fin 9) :=
      ⟨![7, 8, 6, 5, 1, 4, 3, 2, 0], ![8, 4, 7, 6, 5, 3, 2, 0, 1], by decide, by decide⟩
    hopA 0 [1, 2, 3, 4, 5, 6, 7] w891726435 = w897625431 := by
  intro w891726435 w897625431
  rw [hopA_of_some (q := 6) (by decide), hopA_of_some (q := 5) (by decide),
    hopA_of_some (q := 4) (by decide), hopA_of_none (by decide)]
  ext i; fin_cases i <;> decide

/-- Worked example 2 from `\label{def:hopping_typeA}` in `S_9` (0-based `Fin 9`):
`h_{0, [2,5,4,6,1]}(891726435) = 892756431`. -/
theorem hopA_example_two :
    let w891726435 : Equiv.Perm (Fin 9) :=
      ⟨![7, 8, 0, 6, 1, 5, 3, 2, 4], ![2, 4, 7, 6, 8, 5, 3, 0, 1], by decide, by decide⟩
    let w892756431 : Equiv.Perm (Fin 9) :=
      ⟨![7, 8, 1, 6, 4, 5, 3, 2, 0], ![8, 2, 7, 6, 4, 5, 3, 0, 1], by decide, by decide⟩
    hopA 0 [2, 5, 4, 6, 1] w891726435 = w892756431 := by
  intro w891726435 w892756431
  rw [hopA_of_some (q := 1) (by decide), hopA_of_some (q := 4) (by decide),
    hopA_of_none (by decide)]
  ext i; fin_cases i <;> decide

end HoppingA

section CommutationA

/-- Erratum counterexample for `\label{lem:transhop}`: in `Equiv.Perm (Fin 3)` with `i = t = 0`,
`L = [1]`, and `w = 1`, we have `s_0 * hopA 0 [1] 1 = 1` whereas
`hopA 0 ([1].map s_0) (s_0 * 1) = s_0`, so the paper's stated bound `i ≥ t` fails at `i = t`. -/
theorem lem_transhop_eq_counterexample :
    let cs := TauCeti.permCoxeterSystem 3
    let t : Fin 3 := 0
    let i : Fin 2 := 0
    cs.simple i * hopA t [1] 1 ≠ hopA t ([1].map (cs.simple i)) (cs.simple i * 1) := by
  intro cs t i
  have hsi : cs.simple i = Equiv.swap (0 : Fin 3) 1 := by
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  have h1 : hopA t [1] 1 = cs.simple i := by
    have hcond : t < (1 : Fin 3) ∧ (1 : Equiv.Perm (Fin 3)).symm t <
        (1 : Equiv.Perm (Fin 3)).symm 1 := by
      decide
    rw [hopA_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), mul_one, hsi]
  have h2 : hopA t ([1].map (cs.simple i)) (cs.simple i * 1) = cs.simple i := by
    have hmap : [1].map (cs.simple i) = [0] := by
      rw [hsi]
      decide
    rw [hmap, hopA_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by decide)), mul_one]
  rw [h1, h2, ← sq, cs.simple_sq]
  intro hne
  have := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0 : ℕ)) hne
  rw [hsi] at this
  simp at this

/-- Erratum counterexample for `\label{cor:shcomm}`: in `Equiv.Perm (Fin 3)` with `a = t = 0`,
`b = 1`, `L = [1]`, and `w = 1`, `cycA 3 0 1` fails to commute past `hopA 0`. -/
theorem cor_shcomm_eq_counterexample :
    let t : Fin 3 := 0
    cycA 3 0 1 * hopA t [1] 1 ≠ hopA t ([1].map (cycA 3 0 1)) (cycA 3 0 1 * 1) := by
  have hcyc : cycA 3 0 1 = (TauCeti.permCoxeterSystem 3).simple 0 := by
    have h0 : (⟨0 + 0, by omega⟩ : Fin 2) = 0 := rfl
    rw [cycA_succ_right (by omega), cycA_zero, one_mul, h0]
  simpa [hcyc] using lem_transhop_eq_counterexample

private lemma simple_apply_eq_self_of_lt {n : ℕ} {t : Fin n} {i : Fin (n - 1)}
    (hti : t.val < i.val) : (TauCeti.permCoxeterSystem n).simple i t = t := by
  apply Fin.ext
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.val_transposition_apply]
  split_ifs <;> omega

private lemma simple_lt_iff_of_lt {n : ℕ} {t : Fin n} {i : Fin (n - 1)}
    (hti : t.val < i.val) (q : Fin n) :
    t < (TauCeti.permCoxeterSystem n).simple i q ↔ t < q := by
  rw [Fin.lt_def, Fin.lt_def, TauCeti.permCoxeterSystem_simple,
    TauCeti.BraidGroup.val_transposition_apply]
  split_ifs <;> omega

private lemma hopStepA_simple_mul {n : ℕ} {t : Fin n} {i : Fin (n - 1)}
    (hti : t.val < i.val) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    hopStepA t (L.map ((TauCeti.permCoxeterSystem n).simple i))
        ((TauCeti.permCoxeterSystem n).simple i * w) =
      (hopStepA t L w).map ((TauCeti.permCoxeterSystem n).simple i) := by
  set s := (TauCeti.permCoxeterSystem n).simple i
  rw [hopStepA_def, hopStepA_def, ← List.map_reverse, List.find?_map]
  congr 2
  funext q
  simp only [Function.comp_apply, decide_eq_decide]
  have hs_inv : s⁻¹ = s := by
    exact inv_eq_of_mul_eq_one_left ((TauCeti.permCoxeterSystem n).simple_sq i)
  have hst : s t = t := simple_apply_eq_self_of_lt hti
  have hsymm_t : (s * w).symm t = w.symm t := by
    change (s * w)⁻¹ t = w.symm t
    rw [mul_inv_rev, Equiv.Perm.mul_apply, hs_inv]
    change w.symm (s t) = w.symm t
    rw [hst]
  have hsymm_q : (s * w).symm (s q) = w.symm q := by
    change (s * w)⁻¹ (s q) = w.symm q
    rw [mul_inv_rev, Equiv.Perm.mul_apply, hs_inv]
    change w.symm (s (s q)) = w.symm q
    have hsq : s (s q) = q := by
      rw [← Equiv.Perm.mul_apply, ← sq, (TauCeti.permCoxeterSystem n).simple_sq i,
        Equiv.Perm.one_apply]
    rw [hsq]
  rw [hsymm_t, hsymm_q, simple_lt_iff_of_lt hti q]

/-- Sharp repaired `\label{lem:transhop}`: a simple transposition `s_i` commutes past `hopA t L`
whenever `t.val < i.val`. -/
theorem simple_mul_hopA {n : ℕ} {t : Fin n} {i : Fin (n - 1)} (hti : t.val < i.val)
    (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).simple i * hopA t L w =
      hopA t (L.map ((TauCeti.permCoxeterSystem n).simple i))
        ((TauCeti.permCoxeterSystem n).simple i * w) := by
  set s := (TauCeti.permCoxeterSystem n).simple i
  apply hopA_induction t L (fun w res ↦ s * res = hopA t (L.map s) (s * w))
  · intro w hnone
    have hstep := hopStepA_simple_mul hti L w
    rw [hnone, Option.map_none] at hstep
    exact (hopA_of_none hstep).symm
  · intro w q hsome ih
    have hstep := hopStepA_simple_mul hti L w
    rw [hsome, Option.map_some] at hstep
    have hst : s t = t := simple_apply_eq_self_of_lt hti
    have hconj : s * (Equiv.swap t q * w) = Equiv.swap t (s q) * (s * w) := by
      rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul, hst, mul_assoc]
    rw [hopA_of_some hstep, ← hconj]
    exact ih

/-- Worked example from `\label{lem:transhop}` in `S_6` (0-based `Fin 6`):
`s_2 * h_{0, [1,2,3,4]}(514632) = h_{0, [1,3,2,4]}(s_2 * 514632) = 534621`. -/
theorem simple_mul_hopA_example :
    let cs := TauCeti.permCoxeterSystem 6
    let s2 := cs.simple 2
    let w514632 : Equiv.Perm (Fin 6) :=
      ⟨![4, 0, 3, 5, 2, 1], ![1, 5, 4, 2, 0, 3], by decide, by decide⟩
    let w534621 : Equiv.Perm (Fin 6) :=
      ⟨![4, 2, 3, 5, 1, 0], ![5, 4, 1, 2, 0, 3], by decide, by decide⟩
    s2 * hopA 0 [1, 2, 3, 4] w514632 = w534621 ∧
      hopA 0 ([1, 2, 3, 4].map s2) (s2 * w514632) = w534621 := by
  intro cs s2 w514632 w534621
  have h1 : hopA 0 [1, 2, 3, 4] w514632 =
      ⟨![4, 3, 2, 5, 1, 0], ![5, 4, 2, 1, 0, 3], by decide, by decide⟩ := by
    rw [hopA_of_some (q := 3) (by decide)]
    rw [hopA_of_some (q := 2) (by decide)]
    rw [hopA_of_some (q := 1) (by decide)]
    rw [hopA_of_none (by decide)]
    ext i
    fin_cases i <;> decide
  have hs2 : s2 = ⟨![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5], by decide, by decide⟩ := by
    ext i
    simp only [s2, cs, TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.val_transposition_apply]
    fin_cases i <;> decide
  have hcomm := simple_mul_hopA (n := 6) (t := 0) (i := 2) (by decide) [1, 2, 3, 4] w514632
  have hlhs : s2 * hopA 0 [1, 2, 3, 4] w514632 = w534621 := by
    rw [h1, hs2]
    ext i
    fin_cases i <;> decide
  exact ⟨hlhs, hcomm.symm.trans hlhs⟩

/-- Sharp repaired `\label{cor:shcomm}`: cyclic shifts `cycA n a b` commute past `hopA t L` when
`t.val < a ∨ b = 0` (and `a + b < n ∨ b = 0`). -/
theorem cycA_mul_hopA {n : ℕ} {t : Fin n} {a b : ℕ} (hta : t.val < a ∨ b = 0)
    (hab : a + b < n ∨ b = 0) (L : List (Fin n)) (w : Equiv.Perm (Fin n)) :
    cycA n a b * hopA t L w = hopA t (L.map (cycA n a b)) (cycA n a b * w) := by
  induction b generalizing L w with
  | zero => simp [cycA_zero]
  | succ b ih =>
    have hta' : t.val < a := by omega
    have hab' : a + (b + 1) < n := by omega
    have hlt : a + b < n - 1 := by omega
    have ih' := ih (Or.inl hta') (Or.inl (by omega))
    rw [cycA_succ_right hlt, mul_assoc, simple_mul_hopA (by simp; omega), ih', List.map_map,
      ← mul_assoc]
    rfl

end CommutationA

section CycleHopA

/-- `cycA n i b` equals the word product of the consecutive simple reflections
`[i, i + 1, ..., i + b - 1]` when `i + b < n`. -/
theorem cycA_eq_wordProd {n i b : ℕ} (hib : i + b < n) :
    cycA n i b = (TauCeti.permCoxeterSystem n).wordProd
      ((List.finRange b).map fun k ↦ ⟨i + k.val, by omega⟩) := by
  induction b generalizing i with
  | zero => simp [cycA_zero]
  | succ b ih =>
    rw [cycA_succ_left (by omega), List.finRange_succ, List.map_cons, List.map_map,
      CoxeterSystem.wordProd_cons, ih (i := i + 1) (by omega)]
    apply congrArg ((TauCeti.permCoxeterSystem n).simple ⟨i, by omega⟩ *
      (TauCeti.permCoxeterSystem n).wordProd ·)
    apply List.map_congr_left
    intro k _
    exact Fin.ext (by dsimp; omega)

/-- The cyclic-shift word `[i, i + 1, ..., i + b - 1]` is reduced in
`TauCeti.permCoxeterSystem n` when `i + b < n`. -/
theorem isReduced_cycAWord {n i b : ℕ} (hib : i + b < n) :
    (TauCeti.permCoxeterSystem n).IsReduced
      ((List.finRange b).map fun k ↦ ⟨i + k.val, by omega⟩) := by
  rw [CoxeterSystem.IsReduced, ← cycA_eq_wordProd hib, length_cycA hib, List.length_map,
    List.length_finRange]

/-- The Demazure product of the cyclic-shift word `[i, i + 1, ..., i + b - 1]` equals
`cycA n i b`. -/
theorem demazureProd_cycAWord {n i b : ℕ} (hib : i + b < n) :
    (TauCeti.permCoxeterSystem n).demazureProd
      ((List.finRange b).map fun k ↦ ⟨i + k.val, by omega⟩) = cycA n i b := by
  rw [demazureProd_eq_wordProd_of_isReduced _ (isReduced_cycAWord hib), cycA_eq_wordProd hib]

private lemma hopStepA_cons_of_lt {n : ℕ} {t₀ t₁ : Fin n} (h01 : t₀ < t₁)
    {L : List (Fin n)} (hL : ∀ q ∈ L, t₁ < q) (u : Equiv.Perm (Fin n)) :
    hopStepA t₁ L (Equiv.swap t₀ t₁ * u) = hopStepA t₀ L u := by
  set s := Equiv.swap t₀ t₁
  have hsymm_t1 : (s * u).symm t₁ = u.symm t₀ := swap_mul_symm_snd t₀ t₁ u
  rw [hopStepA_def, hopStepA_def]
  suffices hgen : ∀ M : List (Fin n), (∀ q ∈ M, t₁ < q) →
      M.find? (fun q ↦ decide (t₁ < q ∧ (s * u).symm t₁ < (s * u).symm q)) =
      M.find? (fun q ↦ decide (t₀ < q ∧ u.symm t₀ < u.symm q)) from
    hgen L.reverse (fun q hq ↦ hL q (List.mem_reverse.mp hq))
  intro M hM
  induction M with
  | nil => rfl
  | cons a l ih =>
    have ha : t₁ < a := hM a (by simp)
    have hne0 : a ≠ t₀ := ne_of_gt (lt_trans h01 ha)
    have hne1 : a ≠ t₁ := ne_of_gt ha
    have hsymm_a : (s * u).symm a = u.symm a := swap_mul_symm_of_ne hne0 hne1 u
    have hpred : decide (t₁ < a ∧ (s * u).symm t₁ < (s * u).symm a) =
        decide (t₀ < a ∧ u.symm t₀ < u.symm a) := by
      rw [hsymm_t1, hsymm_a]
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ ⟨lt_trans h01 h.1, h.2⟩, fun h ↦ ⟨ha, h.2⟩⟩
    simp only [List.find?_cons, hpred]
    cases decide (t₀ < a ∧ u.symm t₀ < u.symm a) with
    | true => rfl
    | false => exact ih (fun q hq ↦ hM q (by simp [hq]))

private lemma hopA_singleton_mul_hopA_cons {n : ℕ} {t₀ t₁ : Fin n} (h01 : t₀ < t₁)
    {L : List (Fin n)} (hL : ∀ q ∈ L, t₁ < q) (u : Equiv.Perm (Fin n)) :
    hopA t₀ [t₁] (Equiv.swap t₀ t₁ * hopA t₁ L (Equiv.swap t₀ t₁ * u)) =
      hopA t₀ (t₁ :: L) u := by
  set s := Equiv.swap t₀ t₁
  suffices h : ∀ d u, n - 1 - (u.symm t₀).val = d →
      hopA t₀ [t₁] (s * hopA t₁ L (s * u)) = hopA t₀ (t₁ :: L) u from
    h _ u rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u hd
    have hstepB : hopStepA t₁ L (s * u) = hopStepA t₀ L u :=
      hopStepA_cons_of_lt h01 hL u
    have hstepA : hopStepA t₀ (t₁ :: L) u =
        (hopStepA t₀ L u).or (hopStepA t₀ [t₁] u) := by
      rw [hopStepA_def, hopStepA_def, hopStepA_def, List.reverse_cons, List.find?_append]
      rfl
    cases hq : hopStepA t₀ L u with
    | some q =>
      have hspec := hopStepA_eq_some_spec hq
      have hqL : t₁ < q := hL q hspec.1
      have hne0 : q ≠ t₀ := ne_of_gt (lt_trans h01 hqL)
      have hne1 : q ≠ t₁ := ne_of_gt hqL
      rw [hq] at hstepB
      rw [hq, Option.some_or] at hstepA
      have hdec : n - 1 - ((Equiv.swap t₀ q * u).symm t₀).val < d := by
        rw [← hd, swap_mul_symm_fst]
        have hq' : (u.symm q).val < n := (u.symm q).isLt
        have htq : (u.symm t₀).val < (u.symm q).val := hspec.2.2
        omega
      have hconj : Equiv.swap t₁ q * (s * u) = s * (Equiv.swap t₀ q * u) := by
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        symm
        rw [Equiv.mul_swap_eq_swap_mul]
        simp [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hopA_of_some hstepB, hconj, ih _ hdec _ rfl, hopA_of_some hstepA]
    | none =>
      rw [hq] at hstepB
      rw [hq, Option.none_or] at hstepA
      rw [hopA_of_none hstepB]
      have hss : s * (s * u) = u := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [hss]
      by_cases hlt01 : u.symm t₀ < u.symm t₁
      · have hs1 : hopStepA t₀ [t₁] u = some t₁ := by
          simp [hopStepA_def, h01, hlt01]
        rw [hs1] at hstepA
        rw [hopA_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h01, hlt01⟩ h),
          hopA_of_some hstepA]
        symm
        apply hopA_of_none
        rw [hopStepA_eq_none_iff]
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hrL
        · rw [swap_mul_symm_fst, swap_mul_symm_snd]
          exact fun h ↦ lt_asymm hlt01 h.2
        · have hr1 : t₁ < r := hL r hrL
          have hr0 : t₀ < r := lt_trans h01 hr1
          have hno := (hopStepA_eq_none_iff.mp hq) r hrL
          have hle : u.symm r ≤ u.symm t₀ := not_lt.mp fun h ↦ hno ⟨hr0, h⟩
          rw [swap_mul_symm_fst, swap_mul_symm_of_ne (ne_of_gt hr0) (ne_of_gt hr1)]
          exact fun h ↦ not_lt_of_ge hle (lt_trans hlt01 h.2)
      · have hs1 : hopStepA t₀ [t₁] u = none := by
          rw [hopStepA_eq_none_iff]
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact fun h ↦ hlt01 h.2
        rw [hs1] at hstepA
        rw [hopA_of_none hs1, hopA_of_none hstepA]

/-- Cyclic-shift Demazure hopping: for `i + b < n`,
`cycA n i b ⋆ v = h_{i, [i+1, ..., i+b]}(cycA n i b * v)`. -/
theorem demazureMul_cycA {n i b : ℕ} (hib : i + b < n) (v : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).demazureMul (cycA n i b) v =
      hopA ⟨i, by omega⟩ ((List.finRange b).map fun k ↦ ⟨i + 1 + k.val, by omega⟩)
        (cycA n i b * v) := by
  set cs := TauCeti.permCoxeterSystem n
  induction b generalizing i v with
  | zero =>
    simp [cycA_zero, cs.one_demazureMul]
  | succ b ih =>
    have hi : i < n - 1 := by omega
    have hbi : i + b < n - 1 := by omega
    have hs_eq : cs.simple ⟨i, hi⟩ = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
      rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
      congr 1 <;> exact Fin.ext (by
        simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc])
    have hsimple : ∀ u : Equiv.Perm (Fin n),
        cs.demazureMul (cs.simple ⟨i, hi⟩) u =
          hopA ⟨i, by omega⟩ [⟨i + 1, by omega⟩] (cs.simple ⟨i, hi⟩ * u) := by
      intro u
      rw [simple_demazureMul_eq_ite, hopA_singleton, hs_eq]
      have hdesc : cs.length (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ * u) <
            cs.length u ↔
          (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ * u).symm ⟨i, by omega⟩ <
            (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ * u).symm
              ⟨i + 1, by omega⟩ := by
        rw [← hs_eq]
        have hleft : cs.length (cs.simple ⟨i, hi⟩ * u) < cs.length u ↔
            cs.IsLeftDescent u ⟨i, hi⟩ :=
          ⟨fun h ↦ cs.isLeftDescent_iff.mpr
            ((cs.length_simple_mul u ⟨i, hi⟩).resolve_left (by omega)),
           fun h ↦ by have := cs.isLeftDescent_iff.mp h; omega⟩
        rw [hleft, TauCeti.isLeftDescent_permCoxeterSystem_iff, hs_eq, swap_mul_symm_fst,
          swap_mul_symm_snd]
        have hst0 : TauCeti.BraidGroup.strand ⟨i, hi⟩ = ⟨i, by omega⟩ :=
          Fin.ext (by simp [TauCeti.BraidGroup.val_strand])
        have hst1 : TauCeti.BraidGroup.strandSucc ⟨i, hi⟩ = ⟨i + 1, by omega⟩ :=
          Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])
        rw [hst0, hst1]
        rfl
      have hlt01 : (⟨i, by omega⟩ : Fin n) < ⟨i + 1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      by_cases hlt : cs.length (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ * u) <
          cs.length u
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlt01, hdesc.mp hlt⟩ h),
          ← mul_assoc, Equiv.swap_mul_self, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hdesc.mpr h.2) hlt)]
    have hlen : cs.length (cs.simple ⟨i, hi⟩ * cycA n (i + 1) b) =
        cs.length (cs.simple ⟨i, hi⟩) + cs.length (cycA n (i + 1) b) := by
      rw [← cycA_succ_left hbi, length_cycA hib, cs.length_simple, length_cycA (by omega)]
      omega
    have hmul : cycA n i (b + 1) = cs.demazureMul (cs.simple ⟨i, hi⟩) (cycA n (i + 1) b) := by
      rw [cycA_succ_left hbi, PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
    conv_lhs => rw [hmul, cs.demazureMul_assoc, ih (i := i + 1) (by omega) v, hsimple]
    have hss : cs.simple ⟨i, hi⟩ * (cycA n i (b + 1) * v) = cycA n (i + 1) b * v := by
      rw [cycA_succ_left hbi, ← mul_assoc, ← mul_assoc]
      have hsimp :
          cs.simple ⟨i, hi⟩ * (TauCeti.permCoxeterSystem n).simple ⟨i, by omega⟩ = 1 := by
        change cs.simple ⟨i, hi⟩ * cs.simple ⟨i, hi⟩ = 1
        rw [← sq, cs.simple_sq]
      rw [hsimp, one_mul]
    rw [← hss, hs_eq]
    have hlist : (List.finRange (b + 1)).map (fun k ↦ (⟨i + 1 + k.val, by omega⟩ : Fin n)) =
        ⟨i + 1, by omega⟩ ::
          (List.finRange b).map (fun k ↦ (⟨i + 1 + 1 + k.val, by omega⟩ : Fin n)) := by
      rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact Fin.ext (by dsimp; omega)
    rw [hlist]
    apply hopA_singleton_mul_hopA_cons (Fin.lt_def.mpr (by dsimp; omega))
    intro q hq
    simp only [List.mem_map, List.mem_finRange, true_and] at hq
    rcases hq with ⟨k, rfl⟩
    exact Fin.lt_def.mpr (by dsimp; omega)

/-- Worked example from `\label{prop:cyclehop}` in `S_9` (0-based `Fin 9`):
`C_{2,6} ⋆ 891726435 = 981726543`. -/
theorem demazureMul_cycA_example :
    let v : Equiv.Perm (Fin 9) :=
      ⟨![7, 8, 0, 6, 1, 5, 3, 2, 4], ![2, 4, 7, 6, 8, 5, 3, 0, 1], by decide, by decide⟩
    let res : Equiv.Perm (Fin 9) :=
      ⟨![8, 7, 0, 6, 1, 5, 4, 3, 2], ![2, 4, 8, 7, 6, 5, 3, 1, 0], by decide, by decide⟩
    (TauCeti.permCoxeterSystem 9).demazureMul (cycA 9 2 6) v = res := by
  intro v res
  rw [demazureMul_cycA (n := 9) (i := 2) (b := 6) (by decide)]
  have hlist : (List.finRange 6).map (fun k ↦ (⟨2 + 1 + k.val, by omega⟩ : Fin 9)) =
      [3, 4, 5, 6, 7, 8] := by
    decide
  have hprod : cycA 9 2 6 * v =
      ⟨![8, 2, 0, 7, 1, 6, 4, 3, 5], ![2, 4, 1, 7, 6, 8, 5, 3, 0], by decide, by decide⟩ := by
    ext i
    rw [Equiv.Perm.mul_apply, cycA_apply (by decide)]
    fin_cases i <;> decide
  rw [hlist, hprod]
  rw [hopA_of_some (q := 7) (by decide)]
  rw [hopA_of_some (q := 6) (by decide)]
  rw [hopA_of_some (q := 5) (by decide)]
  rw [hopA_of_none (by decide)]
  ext i
  fin_cases i <;> decide

end CycleHopA

section MainTheoremA

/-- The left subword `w ↖ a`: elements in the one-line
notation of `w` lying strictly to the left of `a` that are strictly greater than `a`. -/
def leftSubwordA {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) : List (Fin n) :=
  ((List.finRange n).map w).filter fun x ↦ decide (w.symm x < w.symm a ∧ a < x)

/-- Definitional unfolding of `leftSubwordA`. -/
theorem leftSubwordA_def {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) :
    leftSubwordA w a =
      ((List.finRange n).map w).filter fun x ↦ decide (w.symm x < w.symm a ∧ a < x) := (rfl)

/-- Membership characterization for `leftSubwordA w a`. -/
@[simp] theorem mem_leftSubwordA {n : ℕ} {w : Equiv.Perm (Fin n)} {a x : Fin n} :
    x ∈ leftSubwordA w a ↔ w.symm x < w.symm a ∧ a < x := by
  rw [leftSubwordA_def, List.mem_filter, List.mem_map]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact ⟨w.symm x, w.apply_symm_apply x⟩

/-- `leftSubwordA w a` has no duplicate elements. -/
theorem nodup_leftSubwordA {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) :
    (leftSubwordA w a).Nodup :=
  ((List.nodup_finRange n).map w.injective).filter _

/-- Truncating the full subword of `w` strictly left of `a` to elements greater than `a`
gives the same hopping operator as `hopA a (leftSubwordA w a)`. -/
theorem hopA_filter_leftSubwordA {n : ℕ} (w u : Equiv.Perm (Fin n)) (a : Fin n) :
    hopA a (((List.finRange n).map w).filter fun x ↦ decide (w.symm x < w.symm a)) u =
      hopA a (leftSubwordA w a) u := by
  rw [← hopA_filter_gt, List.filter_filter, leftSubwordA_def]
  congr 1
  ext x
  simp only [Bool.decide_and, Bool.and_comm]

private lemma pairwise_lt_finRange (m : ℕ) : (List.finRange m).Pairwise (· < ·) := by
  rw [List.pairwise_iff_get]
  intro a b hab
  simpa using hab

private lemma eq_of_pairwise_of_mem_iff {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (hasym : ∀ a b, r a b → ¬ r b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise r → l₂.Pairwise r → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a l₁ ih =>
    intro l₂ hp1 hp2 hmem
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b l₂ =>
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ l₂ :=
          ((List.mem_cons.mp ((hmem a).mp (by simp)))).resolve_left hne
        have hb1 : b ∈ l₁ :=
          ((List.mem_cons.mp ((hmem b).mpr (by simp)))).resolve_left (Ne.symm hne)
        exact hasym a b ((List.pairwise_cons.mp hp1).1 b hb1)
          ((List.pairwise_cons.mp hp2).1 a ha2)
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
      intro x
      have hx := hmem x
      simp only [List.mem_cons] at hx
      have ha1 : a ∉ l₁ := fun h ↦ hirr a ((List.pairwise_cons.mp hp1).1 a h)
      have ha2 : a ∉ l₂ := fun h ↦ hirr a ((List.pairwise_cons.mp hp2).1 a h)
      exact ⟨fun h ↦ (hx.mp (Or.inr h)).resolve_left (fun hxa ↦ ha1 (hxa ▸ h)),
        fun h ↦ (hx.mpr (Or.inr h)).resolve_left (fun hxa ↦ ha2 (hxa ▸ h))⟩

/-- For a cyclic shift `cycA n i b` (`i + b < n`), its left subword at `i` is
`[i + 1, i + 2, ..., i + b]`. -/
theorem leftSubwordA_cycA {n i b : ℕ} (hib : i + b < n) :
    leftSubwordA (cycA n i b) ⟨i, by omega⟩ =
      (List.finRange b).map fun k ↦ ⟨i + 1 + k.val, by omega⟩ := by
  set c := cycA n i b
  let t₀ : Fin n := ⟨i, by omega⟩
  have hsymm_t0 : c.symm t₀ = ⟨i + b, hib⟩ := by
    apply Fin.ext
    rw [cycA_symm_apply hib]
    dsimp [t₀]
    split_ifs <;> omega
  let r : Fin n → Fin n → Prop := fun x y ↦ c.symm x < c.symm y
  apply eq_of_pairwise_of_mem_iff (r := r) (fun _ ↦ lt_irrefl _) (fun _ _ ↦ lt_asymm)
  · rw [leftSubwordA_def]
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (pairwise_lt_finRange n).imp fun hab ↦ by
      change c.symm (c _) < c.symm (c _); simpa using hab
  · rw [List.pairwise_map]
    refine (pairwise_lt_finRange b).imp ?_
    intro x y hxy
    have hx : c.symm ⟨i + 1 + x.val, by omega⟩ = ⟨i + x.val, by omega⟩ := by
      apply Fin.ext; rw [cycA_symm_apply hib]; dsimp only; split_ifs <;> omega
    have hy : c.symm ⟨i + 1 + y.val, by omega⟩ = ⟨i + y.val, by omega⟩ := by
      apply Fin.ext; rw [cycA_symm_apply hib]; dsimp only; split_ifs <;> omega
    change c.symm ⟨i + 1 + x.val, by omega⟩ < c.symm ⟨i + 1 + y.val, by omega⟩
    rw [hx, hy, Fin.lt_def]
    dsimp only
    have : x.val < y.val := hxy
    omega
  · intro x
    simp only [mem_leftSubwordA, List.mem_map, List.mem_finRange, true_and]
    change (c.symm x < c.symm t₀ ∧ t₀ < x) ↔ _
    rw [hsymm_t0]
    constructor
    · rintro ⟨hlt, hxgt⟩
      have hp_lt : (c.symm x).val < i + b := hlt
      have hx_gt : i < x.val := hxgt
      have hcp_val := congrArg Fin.val (c.apply_symm_apply x)
      rw [cycA_apply hib] at hcp_val
      have hle : i ≤ (c.symm x).val ∧ x.val = (c.symm x).val + 1 := by
        split_ifs at hcp_val <;> omega
      refine ⟨⟨(c.symm x).val - i, by omega⟩, Fin.ext ?_⟩
      dsimp only; omega
    · rintro ⟨k, rfl⟩
      have hcs : (c.symm ⟨i + 1 + k.val, by omega⟩).val = i + k.val := by
        rw [cycA_symm_apply hib]; dsimp only; split_ifs <;> omega
      refine ⟨Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr ?_⟩
      dsimp [t₀]; omega

/-- Worked example 1 from `\label{def:typeA_left_subword}`: `(891726435) ↖ 1 = [7, 8, 6]`
(1-based `897`). -/
theorem leftSubwordA_example_one :
    let w891726435 : Equiv.Perm (Fin 9) :=
      ⟨![7, 8, 0, 6, 1, 5, 3, 2, 4], ![2, 4, 7, 6, 8, 5, 3, 0, 1], by decide, by decide⟩
    leftSubwordA w891726435 1 = [7, 8, 6] := by
  decide

/-- Worked example 2 from `\label{def:typeA_left_subword}`: `(891726435) ↖ 3 = [7, 8, 6, 5]`
(1-based `8976`). -/
theorem leftSubwordA_example_two :
    let w891726435 : Equiv.Perm (Fin 9) :=
      ⟨![7, 8, 0, 6, 1, 5, 3, 2, 4], ![2, 4, 7, 6, 8, 5, 3, 0, 1], by decide, by decide⟩
    leftSubwordA w891726435 3 = [7, 8, 6, 5] := by
  decide

/-- Suffix hopping composition `h_{n - 2, w ↖ (n - 2)} ∘ ⋯ ∘ h_{i, w ↖ i}` applied to `u`. -/
def hopProdFromA {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) (u : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if hi : i < n - 1 then
    hopProdFromA w (i + 1) (hopA ⟨i, by omega⟩ (leftSubwordA w ⟨i, by omega⟩) u)
  else
    u
termination_by n - 1 - i

/-- For `n - 1 ≤ i`, `hopProdFromA w i u = u`. -/
theorem hopProdFromA_of_ge {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : n - 1 ≤ i)
    (u : Equiv.Perm (Fin n)) : hopProdFromA w i u = u := by
  rw [hopProdFromA, dite_eq_right (Nat.not_lt.mpr hi)]

/-- For `i < n - 1`, `hopProdFromA w i u` applies `hopA i (leftSubwordA w i)` first and then
`hopProdFromA w (i + 1)`. -/
theorem hopProdFromA_of_lt {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n - 1)
    (u : Equiv.Perm (Fin n)) :
    hopProdFromA w i u =
      hopProdFromA w (i + 1) (hopA ⟨i, by omega⟩ (leftSubwordA w ⟨i, by omega⟩) u) := by
  rw [hopProdFromA, dite_eq_left hi]

/-- The full type-`A` hopping product `h_{n-2, w ↖ (n-2)} ∘ ⋯ ∘ h_{0, w ↖ 0}` applied to `u`. -/
def hopProdA {n : ℕ} (w u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  hopProdFromA w 0 u

/-- Definitional unfolding of `hopProdA`. -/
theorem hopProdA_def {n : ℕ} (w u : Equiv.Perm (Fin n)) :
    hopProdA w u = hopProdFromA w 0 u := (rfl)

/-- `hopProdA w u` agrees with left folding `hopA a (leftSubwordA w a)` over `Fin (n - 1)`. -/
theorem hopProdA_eq_foldl {n : ℕ} (w u : Equiv.Perm (Fin n)) :
    hopProdA w u =
      (List.finRange (n - 1)).foldl
        (fun acc a ↦ hopA ⟨a.val, by omega⟩ (leftSubwordA w ⟨a.val, by omega⟩) acc) u := by
  rw [hopProdA_def]
  suffices h : ∀ k i (hi : i ≤ n - 1) (hk : k = n - 1 - i) u,
      hopProdFromA w i u =
        ((List.finRange (n - 1)).drop i).foldl
          (fun acc a ↦ hopA ⟨a.val, by omega⟩ (leftSubwordA w ⟨a.val, by omega⟩) acc) u by
    simpa using h (n - 1) 0 (Nat.zero_le _) rfl u
  intro k
  induction k with
  | zero =>
    intro i hi hk u
    have heq : i = n - 1 := by omega
    subst heq
    rw [hopProdFromA_of_ge w le_rfl, List.drop_of_length_le (by simp)]
    rfl
  | succ k ih =>
    intro i hi hk u
    have hilt : i < n - 1 := by omega
    rw [hopProdFromA_of_lt w hilt, ih (i + 1) (by omega) (by omega)]
    have hdrop : (List.finRange (n - 1)).drop i =
        ⟨i, hilt⟩ :: (List.finRange (n - 1)).drop (i + 1) := by
      have hlen : i < (List.finRange (n - 1)).length := by simpa using hilt
      rw [← List.getElem_cons_drop hlen]
      simp
    rw [hdrop, List.foldl_cons]

private lemma prefixCycA_eq_self_of_lt {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ}
    {x : Fin n} (hx : x.val < i) : prefixCycA w i x = x := by
  by_cases hi : n - 1 ≤ i
  · rw [prefixCycA_of_ge w hi, Equiv.Perm.one_apply]
  · suffices h : ∀ d m, m ≤ n - 1 → n - 1 - m = d → ∀ z : Fin n, z.val < m →
        prefixCycA w m z = z from
      h (n - 1 - i) i (by omega) rfl x hx
    intro d
    induction d with
    | zero =>
      intro m hm hsub z hz
      rw [prefixCycA_of_ge w (by omega), Equiv.Perm.one_apply]
    | succ d ihd =>
      intro m hm hsub z hz
      have hm_lt : m < n - 1 := by omega
      rw [prefixCycA_of_lt w hm_lt, Equiv.Perm.mul_apply]
      have hle : m + invSeqA w m ≤ n - 1 := add_invSeqA_le w (by omega)
      have hcz : cycA n m (invSeqA w m) z = z := by
        apply Fin.ext
        rw [cycA_apply (by omega)]
        split_ifs <;> omega
      rw [hcz]
      exact ihd (m + 1) (by omega) (by omega) z (by omega)

private lemma prefixCycA_lt_of_lt {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ}
    {z : Fin n} (hz : i ≤ z.val) : i ≤ (prefixCycA w i z).val := by
  by_contra hlt
  have hlt' : (prefixCycA w i z).val < i := Nat.not_le.mp hlt
  have hfix := prefixCycA_eq_self_of_lt w hlt'
  have hinj := (prefixCycA w i).injective hfix
  have := congrArg Fin.val hinj
  omega

private lemma length_mul_cycA_of_fix_le {n i b : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x : Fin n, x.val ≤ i → σ x = x) (hib : i + b < n) :
    (TauCeti.permCoxeterSystem n).length (σ * cycA n i b) =
      (TauCeti.permCoxeterSystem n).length σ + b := by
  induction b with
  | zero => simp [cycA_zero]
  | succ b ih =>
    have hlt : i + b < n - 1 := by omega
    rw [cycA_succ_right hlt, ← mul_assoc]
    have hnd : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent (σ * cycA n i b) ⟨i + b, hlt⟩ := by
      rw [TauCeti.isRightDescent_permCoxeterSystem_iff, Fin.not_lt]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h1 : cycA n i b (TauCeti.BraidGroup.strand ⟨i + b, hlt⟩) = ⟨i, by omega⟩ := by
        apply Fin.ext
        rw [cycA_apply (by omega), TauCeti.BraidGroup.val_strand]
        dsimp only
        split_ifs <;> omega
      have h2 : cycA n i b (TauCeti.BraidGroup.strandSucc ⟨i + b, hlt⟩) =
          ⟨i + b + 1, by omega⟩ := by
        apply Fin.ext
        rw [cycA_apply (by omega), TauCeti.BraidGroup.val_strandSucc]
        dsimp only
        split_ifs <;> omega
      rw [h1, h2, hσ ⟨i, by omega⟩ le_rfl]
      rw [Fin.le_iff_val_le_val]
      dsimp only
      by_contra hbad
      have hle : (σ ⟨i + b + 1, by omega⟩).val ≤ i := Nat.not_lt.mp (fun h ↦ hbad h.le)
      have hfix := hσ (σ ⟨i + b + 1, by omega⟩) hle
      have := congrArg Fin.val (σ.injective hfix)
      dsimp only at this
      omega
    rw [(TauCeti.permCoxeterSystem n).not_isRightDescent_iff.mp hnd, ih (by omega)]
    omega

private lemma prefixCycA_mul_hopA {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ}
    {t : Fin n} (hti : t.val < i) (L : List (Fin n)) (u : Equiv.Perm (Fin n)) :
    prefixCycA w i * hopA t L u =
      hopA t (L.map (prefixCycA w i)) (prefixCycA w i * u) := by
  by_cases hn : n - 1 ≤ i
  · rw [prefixCycA_of_ge w hn, one_mul, one_mul]
    simp
  · suffices h : ∀ d m, m ≤ n - 1 → n - 1 - m = d → t.val < m → ∀ L u,
        prefixCycA w m * hopA t L u =
          hopA t (L.map (prefixCycA w m)) (prefixCycA w m * u) from
      h (n - 1 - i) i (by omega) rfl hti L u
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro m hm hsub htm L u
      by_cases hmlt : m < n - 1
      · have hle : m + invSeqA w m ≤ n - 1 := add_invSeqA_le w (by omega)
        have hstep1 := cycA_mul_hopA (n := n) (t := t) (a := m) (b := invSeqA w m)
          (Or.inl htm) (Or.inl (by omega)) L u
        have ih' := ih (n - 1 - (m + 1)) (by omega) (m + 1) (by omega) rfl (by omega)
          (L.map (cycA n m (invSeqA w m))) (cycA n m (invSeqA w m) * u)
        rw [prefixCycA_of_lt w hmlt, mul_assoc, hstep1, ih', List.map_map, ← mul_assoc]
        rfl
      · rw [prefixCycA_of_ge w (by omega), one_mul, one_mul]
        simp

private lemma map_prefixCycA_cycList_eq_leftSubwordA {n i : ℕ} (w : Equiv.Perm (Fin n))
    (hi : i < n - 1) :
    ((List.finRange (invSeqA w i)).map
      fun k ↦ (⟨i + 1 + k.val, by
        have := add_invSeqA_le w (by omega : i < n)
        omega⟩ : Fin n)).map (prefixCycA w (i + 1)) =
      leftSubwordA w ⟨i, by omega⟩ := by
  set j := invSeqA w i
  have hle : i + j ≤ n - 1 := add_invSeqA_le w (by omega)
  set σ := prefixCycA w (i + 1)
  set τ := prefixCycA w i
  let t₀ : Fin n := ⟨i, by omega⟩
  set L₀ : List (Fin n) := (List.finRange j).map fun k ↦ ⟨i + 1 + k.val, by omega⟩
  have hτ : τ = σ * cycA n i j := prefixCycA_of_lt w hi
  have hσ_ge : ∀ k : ℕ, (hk : i + 1 + k < n) → i < (σ ⟨i + 1 + k, hk⟩).val :=
    fun k hk ↦ prefixCycA_lt_of_lt w (i := i + 1) (z := ⟨i + 1 + k, hk⟩) (by dsimp; omega)
  have hτ_val : ∀ k : ℕ, (hk : k < j) → τ ⟨i + k, by omega⟩ = σ ⟨i + 1 + k, by omega⟩ := by
    intro k hk
    rw [hτ, Equiv.Perm.mul_apply]
    congr 1
    apply Fin.ext
    rw [cycA_apply (by omega)]
    dsimp only
    split_ifs <;> omega
  have hτ_t0 : τ ⟨i + j, by omega⟩ = t₀ := by
    rw [hτ, Equiv.Perm.mul_apply]
    have hc : cycA n i j ⟨i + j, by omega⟩ = t₀ := by
      apply Fin.ext
      rw [cycA_apply (by omega)]
      dsimp only [t₀]
      split_ifs <;> omega
    rw [hc]
    exact prefixCycA_eq_self_of_lt w (by dsimp [t₀]; omega)
  have hτ_symm_t0 : τ.symm t₀ = ⟨i + j, by omega⟩ :=
    τ.symm_apply_eq.mpr hτ_t0.symm
  have hτ_fix_lt : ∀ p : Fin n, p.val < i → τ p = p :=
    fun p hp ↦ prefixCycA_eq_self_of_lt w hp
  let r : Fin n → Fin n → Prop := fun x y ↦ w.symm x < w.symm y
  apply eq_of_pairwise_of_mem_iff (r := r) (fun _ ↦ lt_irrefl _) (fun _ _ ↦ lt_asymm)
  · rw [List.pairwise_map, List.pairwise_map]
    refine (pairwise_lt_finRange j).imp ?_
    intro a b hab
    have hxa : τ.symm (σ ⟨i + 1 + a.val, by omega⟩) = ⟨i + a.val, by omega⟩ :=
      τ.symm_apply_eq.mpr (hτ_val a.val a.isLt).symm
    have hxb : τ.symm (σ ⟨i + 1 + b.val, by omega⟩) = ⟨i + b.val, by omega⟩ :=
      τ.symm_apply_eq.mpr (hτ_val b.val b.isLt).symm
    have hτlt : τ.symm (σ ⟨i + 1 + a.val, by omega⟩) < τ.symm (σ ⟨i + 1 + b.val, by omega⟩) := by
      rw [hxa, hxb, Fin.lt_def]
      dsimp only
      have : a.val < b.val := hab
      omega
    exact (prefixCycA_lt_iff w (by omega)
      (by have := hσ_ge a.val (by omega); omega)
      (by have := hσ_ge b.val (by omega); omega)).mp hτlt
  · rw [leftSubwordA_def]
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    refine (pairwise_lt_finRange n).imp ?_
    intro a b hab
    change w.symm (w a) < w.symm (w b)
    simpa using hab
  · intro x
    simp only [L₀, List.mem_map, List.mem_finRange, true_and, mem_leftSubwordA]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      have hxgt : t₀ < σ ⟨i + 1 + k.val, by omega⟩ :=
        Fin.lt_def.mpr (hσ_ge k.val (by omega))
      have hτx : τ.symm (σ ⟨i + 1 + k.val, by omega⟩) = ⟨i + k.val, by omega⟩ :=
        τ.symm_apply_eq.mpr (hτ_val k.val k.isLt).symm
      have hτlt : τ.symm (σ ⟨i + 1 + k.val, by omega⟩) < τ.symm t₀ := by
        rw [hτx, hτ_symm_t0, Fin.lt_def]
        dsimp only
        omega
      have hwlt := (prefixCycA_lt_iff w (by omega)
        (by have := hσ_ge k.val (by omega); omega) (by dsimp [t₀]; omega)).mp hτlt
      exact ⟨hwlt, hxgt⟩
    · rintro ⟨hwlt, hxgt⟩
      have hx_gt_i : i < x.val := hxgt
      have hτlt : τ.symm x < τ.symm t₀ :=
        (prefixCycA_lt_iff w (by omega) (by omega) (by dsimp [t₀]; omega)).mpr hwlt
      rw [hτ_symm_t0, Fin.lt_def] at hτlt
      dsimp only at hτlt
      have hge : i ≤ (τ.symm x).val := by
        by_contra hlt
        have hlt' : (τ.symm x).val < i := Nat.not_le.mp hlt
        have hfix := hτ_fix_lt (τ.symm x) hlt'
        rw [τ.apply_symm_apply] at hfix
        have : x.val < i := hfix ▸ hlt'
        omega
      refine ⟨⟨i + 1 + ((τ.symm x).val - i), by omega⟩,
        ⟨⟨(τ.symm x).val - i, by omega⟩, rfl⟩, ?_⟩
      have harg : (⟨i + ((τ.symm x).val - i), by omega⟩ : Fin n) = τ.symm x := by
        apply Fin.ext
        dsimp only
        omega
      rw [← hτ_val ((τ.symm x).val - i) (by omega), harg, τ.apply_symm_apply]

/-- Main theorem: the Demazure product of `w, v : Equiv.Perm (Fin n)` in
`TauCeti.permCoxeterSystem n` equals `hopProdA w (w * v)`. -/
theorem demazureMul_perm_eq_hopProdA {n : ℕ} (w v : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).demazureMul w v = hopProdA w (w * v) := by
  set cs := TauCeti.permCoxeterSystem n
  suffices h : ∀ k i (hi : i ≤ n) (hk : k = n - 1 - i) (v : Equiv.Perm (Fin n)),
      cs.demazureMul (prefixCycA w i) v = hopProdFromA w i (prefixCycA w i * v) by
    have h0 := h (n - 1) 0 (Nat.zero_le n) rfl v
    rwa [prefixCycA_zero, ← hopProdA_def] at h0
  intro k
  induction k with
  | zero =>
    intro i hi hk v
    have hge : n - 1 ≤ i := by omega
    rw [prefixCycA_of_ge w hge, cs.one_demazureMul, one_mul, hopProdFromA_of_ge w hge]
  | succ k ih =>
    intro i hi hk v
    have hilt : i < n - 1 := by omega
    have hle : i + invSeqA w i ≤ n - 1 := add_invSeqA_le w (by omega)
    have hfix : ∀ x : Fin n, x.val ≤ i → prefixCycA w (i + 1) x = x :=
      fun x hx ↦ prefixCycA_eq_self_of_lt w (Nat.lt_succ_of_le hx)
    have hlen : cs.length (prefixCycA w (i + 1) * cycA n i (invSeqA w i)) =
        cs.length (prefixCycA w (i + 1)) + cs.length (cycA n i (invSeqA w i)) := by
      rw [length_mul_cycA_of_fix_le (prefixCycA w (i + 1)) hfix (by omega),
        length_cycA (by omega)]
    have hdem : prefixCycA w i =
        cs.demazureMul (prefixCycA w (i + 1)) (cycA n i (invSeqA w i)) := by
      rw [prefixCycA_of_lt w hilt,
        PaperLib.CoxeterSystem.demazureMul_eq_mul_of_length_add cs hlen]
    conv_lhs =>
      rw [hdem, cs.demazureMul_assoc, demazureMul_cycA (by omega) v]
      rw [ih (i + 1) (by omega) (by omega)]
      rw [prefixCycA_mul_hopA w (Nat.lt_succ_self i)]
      rw [map_prefixCycA_cycList_eq_leftSubwordA w hilt]
      rw [← mul_assoc, ← prefixCycA_of_lt w hilt]
    rw [hopProdFromA_of_lt w hilt]

/-- Worked example from `\label{thm:main}` in `S_7` (0-based `Fin 7`):
`6541723 ⋆ 5436217 = 7654213`. -/
theorem demazureMul_perm_eq_hopProdA_example :
    let w6541723 : Equiv.Perm (Fin 7) :=
      ⟨![5, 4, 3, 0, 6, 1, 2], ![3, 5, 6, 2, 1, 0, 4], by decide, by decide⟩
    let v5436217 : Equiv.Perm (Fin 7) :=
      ⟨![4, 3, 2, 5, 1, 0, 6], ![5, 4, 2, 1, 0, 3, 6], by decide, by decide⟩
    let res7654213 : Equiv.Perm (Fin 7) :=
      ⟨![6, 5, 4, 3, 1, 0, 2], ![5, 4, 6, 3, 2, 1, 0], by decide, by decide⟩
    (TauCeti.permCoxeterSystem 7).demazureMul w6541723 v5436217 = res7654213 := by
  intro w6541723 v5436217 res7654213
  rw [demazureMul_perm_eq_hopProdA, hopProdA_def]
  have hprod : w6541723 * v5436217 =
      ⟨![6, 0, 3, 1, 4, 5, 2], ![1, 3, 6, 2, 4, 5, 0], by decide, by decide⟩ := by
    ext i
    fin_cases i <;> decide
  have hl0 : leftSubwordA w6541723 ⟨0, by omega⟩ = [5, 4, 3] := by decide
  have hl1 : leftSubwordA w6541723 ⟨1, by omega⟩ = [5, 4, 3, 6] := by decide
  have hl2 : leftSubwordA w6541723 ⟨2, by omega⟩ = [5, 4, 3, 6] := by decide
  have hl3 : leftSubwordA w6541723 ⟨3, by omega⟩ = [5, 4] := by decide
  have hl4 : leftSubwordA w6541723 ⟨4, by omega⟩ = [5] := by decide
  have hl5 : leftSubwordA w6541723 ⟨5, by omega⟩ = [] := by decide
  rw [hprod, hopProdFromA_of_lt _ (by omega), hl0, hopA_of_some (q := 3) (by decide),
    hopA_of_some (q := 4) (by decide), hopA_of_some (q := 5) (by decide), hopA_of_none (by decide)]
  rw [hopProdFromA_of_lt _ (by omega), hl1, hopA_of_some (q := 5) (by decide),
    hopA_of_none (by decide)]
  rw [hopProdFromA_of_lt _ (by omega), hl2, hopA_of_none (by decide)]
  rw [hopProdFromA_of_lt _ (by omega), hl3, hopA_of_some (q := 4) (by decide),
    hopA_of_some (q := 5) (by decide), hopA_of_none (by decide)]
  rw [hopProdFromA_of_lt _ (by omega), hl4, hopA_of_some (q := 5) (by decide),
    hopA_of_none (by decide)]
  rw [hopProdFromA_of_lt _ (by omega), hl5, hopA_nil, hopProdFromA_of_ge _ (by omega)]
  ext i; fin_cases i <;> decide

end MainTheoremA

end Papers.arxiv_2303_03618
