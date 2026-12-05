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

public import Papers.arxiv_2303_03618.SignedPermCoxeter

/-!
# Type-B Hopping Operator and Commutation Laws

This module formalizes the type-`B` hopping operator `h_{t, L}` on `SignedPerm n` and its sharp
commutation relations with simple reflections, cyclic blocks, and suffix products from Section 4 of
Tina Li, Suho Oh, Edward Richmond, Grace Yan, and Kimberley You, *Demazure Product of Permutations
and Hopping* (`arXiv:2303.03618`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_03618.hopStepB`, `Papers.arxiv_2303_03618.hopUnfoldStep`,
  `Papers.arxiv_2303_03618.hopUnfoldB`, `Papers.arxiv_2303_03618.hopB`: type-`B` hopping
  operator `h_{t, L}` on `SignedPerm n` via centrosymmetric swaps on `Equiv.Perm (Fin (2 * n))`,
  with induction and basic API (`hopB_nil`, `hopB_filter_gt`, `hopB_singleton`, `hopB_idem`),
  plus the worked `B_5` example `hopB_example`.
* `Papers.arxiv_2303_03618.lem_b_transhop_eq_counterexample`,
  `Papers.arxiv_2303_03618.lem_b_transhop_last_counterexample`,
  `Papers.arxiv_2303_03618.cor_b_shcomm_wrap_counterexample`,
  `Papers.arxiv_2303_03618.simpleB_mul_hopB`, `Papers.arxiv_2303_03618.cycB_mul_hopB`,
  `Papers.arxiv_2303_03618.cycSuffixB_mul_hopB`: erratum counterexamples and sharp
  commutation laws with simple reflections, cyclic blocks, and suffix products.

## Source correspondence

From `main.tex` (`arXiv:2303.03618`, lines 589–632):
* `\label{def:hopping_typeB}`: `hopStepB`, `hopUnfoldStep`, `hopUnfoldB`, `hopB`, `hopB_example`.
* `\label{lem:typeB_simple_commute}` / `\label{lem:b_transhop}` / `\label{cor:b_shcomm}`:
  `simpleB_mul_hopB`, `cycB_mul_hopB`, `cycSuffixB_mul_hopB`, and counterexamples.

## Formalization Notes

* `\label{lem:typeB_simple_commute}` / `\label{cor:b_shcomm}`: equality `i = t` fails
  (`lem_b_transhop_eq_counterexample`, `lem_b_transhop_last_counterexample`), and cyclic blocks
  wrapping back to `t` (`a + b ≥ 2 * n - 1 - t.val`) also fail
  (`cor_b_shcomm_wrap_counterexample`); the sharp condition is `t.val < a ∧ a + b < 2 * n - 1 - t`.
-/

public section

namespace Papers.arxiv_2303_03618

section HoppingB

/-- Single hopping step for `hopB`: finds the element furthest to the right in `L` strictly
greater than `t` and lying strictly to the right of `t` in the unfolded permutation `σ`. -/
def hopStepB {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n))) (σ : Equiv.Perm (Fin (2 * n))) :
    Option (Fin (2 * n)) :=
  L.reverse.find? fun q ↦ decide (t < q ∧ σ.symm t < σ.symm q)

/-- Definitional unfolding of `hopStepB`. -/
theorem hopStepB_def {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (2 * n))) :
    hopStepB t L σ = L.reverse.find? fun q ↦ decide (t < q ∧ σ.symm t < σ.symm q) := (rfl)

/-- `hopStepB` on the empty list always returns `none`. -/
@[simp] theorem hopStepB_nil {n : ℕ} (t : Fin (2 * n)) (σ : Equiv.Perm (Fin (2 * n))) :
    hopStepB t [] σ = none := by
  simp [hopStepB_def]

/-- Specification of `hopStepB t L σ = some q`: `q ∈ L`, `t < q`, and `σ.symm t < σ.symm q`. -/
theorem hopStepB_eq_some_spec {n : ℕ} {t q : Fin (2 * n)} {L : List (Fin (2 * n))}
    {σ : Equiv.Perm (Fin (2 * n))} (h : hopStepB t L σ = some q) :
    q ∈ L ∧ t < q ∧ σ.symm t < σ.symm q := by
  rw [hopStepB_def] at h
  have hmem : q ∈ L.reverse := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact ⟨List.mem_reverse.mp hmem, hpred.1, hpred.2⟩

/-- Characterization of `hopStepB t L σ = none`: no `q ∈ L` satisfies `t < q ∧ σ.symm t < σ.symm q`.
-/
theorem hopStepB_eq_none_iff {n : ℕ} {t : Fin (2 * n)} {L : List (Fin (2 * n))}
    {σ : Equiv.Perm (Fin (2 * n))} :
    hopStepB t L σ = none ↔ ∀ q ∈ L, ¬ (t < q ∧ σ.symm t < σ.symm q) := by
  rw [hopStepB_def, List.find?_eq_none]
  simp [List.mem_reverse, decide_eq_true_eq]

/-- Filtering `L` to elements strictly greater than `t` does not change `hopStepB t L σ`. -/
theorem hopStepB_filter_gt {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (2 * n))) :
    hopStepB t (L.filter fun q ↦ decide (t < q)) σ = hopStepB t L σ := by
  rw [hopStepB_def, hopStepB_def, ← List.filter_reverse, List.find?_filter]
  congr 1
  ext q
  simp only [decide_eq_true_eq, decide_eq_decide]
  tauto

/-- Centrosymmetric swap step in `Equiv.Perm (Fin (2 * n))`: swaps `t` and `q`, and also swaps
`Fin.rev t` and `Fin.rev q` when `Fin.rev t ≠ q`. -/
def hopUnfoldStep {n : ℕ} (t q : Fin (2 * n)) : Equiv.Perm (Fin (2 * n)) :=
  if Fin.rev t = q then Equiv.swap t q
  else Equiv.swap t q * Equiv.swap (Fin.rev t) (Fin.rev q)

/-- Definitional unfolding of `hopUnfoldStep`. -/
theorem hopUnfoldStep_def {n : ℕ} (t q : Fin (2 * n)) :
    hopUnfoldStep t q =
      if Fin.rev t = q then Equiv.swap t q
      else Equiv.swap t q * Equiv.swap (Fin.rev t) (Fin.rev q) := (rfl)

/-- No element of `Fin (2 * n)` is fixed by `Fin.rev`. -/
theorem rev_ne_self_finTwoMul {n : ℕ} (x : Fin (2 * n)) : Fin.rev x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_rev] at hv
  have hx := x.isLt
  omega

private lemma rev_swap_apply {n : ℕ} (a b x : Fin n) :
    Fin.rev (Equiv.swap a b x) = Equiv.swap (Fin.rev a) (Fin.rev b) (Fin.rev x) := by
  simp only [Equiv.swap_apply_def, apply_ite Fin.rev, Fin.rev_inj]

private lemma swap_rev_comm {n : ℕ} {t q : Fin (2 * n)} (hrev : Fin.rev t ≠ q) :
    Equiv.swap t q * Equiv.swap (Fin.rev t) (Fin.rev q) =
      Equiv.swap (Fin.rev t) (Fin.rev q) * Equiv.swap t q := by
  by_cases htq : t = q
  · subst htq; simp
  · have hrev' : t ≠ Fin.rev q := fun h ↦ hrev (by rw [h, Fin.rev_rev])
    have htr : Fin.rev t ≠ t := rev_ne_self_finTwoMul t
    have hqr : Fin.rev q ≠ q := rev_ne_self_finTwoMul q
    have hrtq : Fin.rev t ≠ Fin.rev q := fun h ↦ htq (Fin.rev_injective h)
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hxt : x = t
    · subst hxt
      simp [Equiv.swap_apply_of_ne_of_ne htr.symm hrev',
        Equiv.swap_apply_of_ne_of_ne hrev.symm hqr.symm]
    · by_cases hxq : x = q
      · subst hxq
        simp [Equiv.swap_apply_of_ne_of_ne hrev.symm hqr.symm,
          Equiv.swap_apply_of_ne_of_ne htr.symm hrev']
      · by_cases hxrt : x = Fin.rev t
        · subst hxrt
          simp [Equiv.swap_apply_of_ne_of_ne hrev'.symm hqr,
            Equiv.swap_apply_of_ne_of_ne htr hrev]
        · by_cases hxrq : x = Fin.rev q
          · subst hxrq
            simp [Equiv.swap_apply_of_ne_of_ne htr hrev,
              Equiv.swap_apply_of_ne_of_ne hrev'.symm hqr]
          · simp [Equiv.swap_apply_of_ne_of_ne hxt hxq,
              Equiv.swap_apply_of_ne_of_ne hxrt hxrq]

/-- `hopUnfoldStep t q` commutes with `Fin.rev`. -/
theorem hopUnfoldStep_rev_comm {n : ℕ} (t q x : Fin (2 * n)) :
    hopUnfoldStep t q (Fin.rev x) = Fin.rev (hopUnfoldStep t q x) := by
  rw [hopUnfoldStep_def]
  split_ifs with hrev
  · rw [rev_swap_apply, hrev, ← hrev, Fin.rev_rev, Equiv.swap_comm]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [rev_swap_apply, rev_swap_apply, Fin.rev_rev, Fin.rev_rev]
    have hcomm := DFunLike.congr_fun (swap_rev_comm hrev) (Fin.rev x)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hcomm
    exact hcomm

/-- Every `hopUnfoldStep t q` is an involution. -/
@[simp] theorem hopUnfoldStep_mul_self {n : ℕ} (t q : Fin (2 * n)) :
    hopUnfoldStep t q * hopUnfoldStep t q = 1 := by
  rw [hopUnfoldStep_def]
  split_ifs with hrev
  · exact Equiv.swap_mul_self t q
  · calc (Equiv.swap t q * Equiv.swap (Fin.rev t) (Fin.rev q)) *
          (Equiv.swap t q * Equiv.swap (Fin.rev t) (Fin.rev q))
        = Equiv.swap t q * (Equiv.swap (Fin.rev t) (Fin.rev q) * Equiv.swap t q) *
            Equiv.swap (Fin.rev t) (Fin.rev q) := by
          simp only [mul_assoc]
      _ = Equiv.swap t q * (Equiv.swap t q * Equiv.swap (Fin.rev t) (Fin.rev q)) *
            Equiv.swap (Fin.rev t) (Fin.rev q) := by
          rw [swap_rev_comm hrev]
      _ = (Equiv.swap t q * Equiv.swap t q) *
            (Equiv.swap (Fin.rev t) (Fin.rev q) * Equiv.swap (Fin.rev t) (Fin.rev q)) := by
          simp only [mul_assoc]
      _ = 1 := by simp [Equiv.swap_mul_self]

/-- The inverse permutation of `hopUnfoldStep t q` is `hopUnfoldStep t q`. -/
@[simp] theorem hopUnfoldStep_symm_eq {n : ℕ} (t q : Fin (2 * n)) :
    (hopUnfoldStep t q).symm = hopUnfoldStep t q := by
  change (hopUnfoldStep t q)⁻¹ = hopUnfoldStep t q
  exact inv_eq_of_mul_eq_one_left (hopUnfoldStep_mul_self t q)

/-- `hopUnfoldStep t q` maps `t` to `q`. -/
@[simp] theorem hopUnfoldStep_apply_fst {n : ℕ} (t q : Fin (2 * n)) :
    hopUnfoldStep t q t = q := by
  rw [hopUnfoldStep_def]
  split_ifs with hrev
  · exact Equiv.swap_apply_left t q
  · have htr : Fin.rev t ≠ t := rev_ne_self_finTwoMul t
    have hqr : Fin.rev q ≠ t := fun h ↦ hrev (by rw [← h, Fin.rev_rev])
    simp [Equiv.swap_apply_of_ne_of_ne htr.symm hqr.symm, Equiv.swap_apply_left]

/-- `hopUnfoldStep t q` maps `q` to `t`. -/
@[simp] theorem hopUnfoldStep_apply_snd {n : ℕ} (t q : Fin (2 * n)) :
    hopUnfoldStep t q q = t := by
  rw [hopUnfoldStep_def]
  split_ifs with hrev
  · exact Equiv.swap_apply_right t q
  · have hqr : Fin.rev q ≠ q := rev_ne_self_finTwoMul q
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hrev) hqr.symm, Equiv.swap_apply_right]

/-- Position of `t` after applying `hopUnfoldStep t q * σ`. -/
@[simp] theorem hopUnfoldStep_symm_fst {n : ℕ} (t q : Fin (2 * n))
    (σ : Equiv.Perm (Fin (2 * n))) :
    (hopUnfoldStep t q * σ).symm t = σ.symm q := by
  change (hopUnfoldStep t q * σ)⁻¹ t = σ.symm q
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  change σ.symm ((hopUnfoldStep t q).symm t) = σ.symm q
  rw [hopUnfoldStep_symm_eq, hopUnfoldStep_apply_fst]

/-- Position of `q` after applying `hopUnfoldStep t q * σ`. -/
@[simp] theorem hopUnfoldStep_symm_snd {n : ℕ} (t q : Fin (2 * n))
    (σ : Equiv.Perm (Fin (2 * n))) :
    (hopUnfoldStep t q * σ).symm q = σ.symm t := by
  change (hopUnfoldStep t q * σ)⁻¹ q = σ.symm t
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  change σ.symm ((hopUnfoldStep t q).symm q) = σ.symm t
  rw [hopUnfoldStep_symm_eq, hopUnfoldStep_apply_snd]

/-- Position of any element distinct from `t, q, Fin.rev t, Fin.rev q` is unchanged by
`hopUnfoldStep t q * σ`. -/
theorem hopUnfoldStep_symm_of_ne {n : ℕ} {t q x : Fin (2 * n)} (hxt : x ≠ t) (hxq : x ≠ q)
    (hxrt : x ≠ Fin.rev t) (hxrq : x ≠ Fin.rev q) (σ : Equiv.Perm (Fin (2 * n))) :
    (hopUnfoldStep t q * σ).symm x = σ.symm x := by
  change (hopUnfoldStep t q * σ)⁻¹ x = σ.symm x
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  change σ.symm ((hopUnfoldStep t q).symm x) = σ.symm x
  rw [hopUnfoldStep_symm_eq, hopUnfoldStep_def]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne hxt hxq]
  · simp [Equiv.swap_apply_of_ne_of_ne hxt hxq, Equiv.swap_apply_of_ne_of_ne hxrt hxrq]

/-- Iterated unfolded type-`B` hopping operator on `Equiv.Perm (Fin (2 * n))`. -/
def hopUnfoldB {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * n)) :=
  match h : hopStepB t L σ with
  | none => σ
  | some q =>
    have hlt : σ.symm t < σ.symm q := (hopStepB_eq_some_spec h).2.2
    have _hdec : 2 * n - 1 - ((hopUnfoldStep t q * σ).symm t).val < 2 * n - 1 - (σ.symm t).val :=
      by
        rw [hopUnfoldStep_symm_fst]
        have hq : (σ.symm q).val < 2 * n := (σ.symm q).isLt
        have htq : (σ.symm t).val < (σ.symm q).val := hlt
        omega
    hopUnfoldB t L (hopUnfoldStep t q * σ)
termination_by 2 * n - 1 - (σ.symm t).val

/-- When `hopStepB t L σ = none`, `hopUnfoldB t L σ = σ`. -/
theorem hopUnfoldB_of_none {n : ℕ} {t : Fin (2 * n)} {L : List (Fin (2 * n))}
    {σ : Equiv.Perm (Fin (2 * n))} (h : hopStepB t L σ = none) :
    hopUnfoldB t L σ = σ := by
  rw [hopUnfoldB.eq_1]
  split
  · rfl
  · rename_i q hq
    cases h.symm.trans hq

/-- When `hopStepB t L σ = some q`, `hopUnfoldB t L σ` steps to
`hopUnfoldB t L (hopUnfoldStep t q * σ)`. -/
theorem hopUnfoldB_of_some {n : ℕ} {t q : Fin (2 * n)} {L : List (Fin (2 * n))}
    {σ : Equiv.Perm (Fin (2 * n))} (h : hopStepB t L σ = some q) :
    hopUnfoldB t L σ = hopUnfoldB t L (hopUnfoldStep t q * σ) := by
  rw [hopUnfoldB.eq_1]
  split
  · rename_i hnone
    cases h.symm.trans hnone
  · rename_i q' hq'
    have hqq' : q = q' := Option.some.inj (h.symm.trans hq')
    subst hqq'
    rfl

/-- One-step unfolding equation for `hopUnfoldB`. -/
theorem hopUnfoldB_def {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (2 * n))) :
    hopUnfoldB t L σ =
      match hopStepB t L σ with
      | none => σ
      | some q => hopUnfoldB t L (hopUnfoldStep t q * σ) := by
  cases h : hopStepB t L σ with
  | none => exact hopUnfoldB_of_none h
  | some q => exact hopUnfoldB_of_some h

/-- Induction principle along the hopping steps of `hopUnfoldB t L`. -/
theorem hopUnfoldB_induction {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (P : Equiv.Perm (Fin (2 * n)) → Equiv.Perm (Fin (2 * n)) → Prop)
    (hbase : ∀ σ, hopStepB t L σ = none → P σ σ)
    (hstep : ∀ σ q, hopStepB t L σ = some q →
      P (hopUnfoldStep t q * σ) (hopUnfoldB t L (hopUnfoldStep t q * σ)) →
      P σ (hopUnfoldB t L (hopUnfoldStep t q * σ)))
    (σ : Equiv.Perm (Fin (2 * n))) : P σ (hopUnfoldB t L σ) := by
  suffices h : ∀ d σ, 2 * n - 1 - (σ.symm t).val = d → P σ (hopUnfoldB t L σ) from h _ σ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro σ hd
    cases hq : hopStepB t L σ with
    | none =>
      rw [hopUnfoldB_of_none hq]
      exact hbase σ hq
    | some q =>
      have hlt : σ.symm t < σ.symm q := (hopStepB_eq_some_spec hq).2.2
      have hdec : 2 * n - 1 - ((hopUnfoldStep t q * σ).symm t).val < d := by
        rw [← hd, hopUnfoldStep_symm_fst]
        have hq' : (σ.symm q).val < 2 * n := (σ.symm q).isLt
        have htq : (σ.symm t).val < (σ.symm q).val := hlt
        omega
      rw [hopUnfoldB_of_some hq]
      exact hstep σ q hq (ih _ hdec _ rfl)

/-- Centrosymmetry is preserved by `hopUnfoldB`. -/
theorem hopUnfoldB_rev_comm {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    {σ : Equiv.Perm (Fin (2 * n))} (hσ : ∀ x, σ (Fin.rev x) = Fin.rev (σ x))
    (x : Fin (2 * n)) :
    hopUnfoldB t L σ (Fin.rev x) = Fin.rev (hopUnfoldB t L σ x) := by
  suffices h : ∀ σ : Equiv.Perm (Fin (2 * n)),
      (∀ y, σ (Fin.rev y) = Fin.rev (σ y)) →
      ∀ y, hopUnfoldB t L σ (Fin.rev y) = Fin.rev (hopUnfoldB t L σ y) from
    h σ hσ x
  intro σ'
  refine hopUnfoldB_induction t L
    (fun π res ↦ (∀ y, π (Fin.rev y) = Fin.rev (π y)) → ∀ y, res (Fin.rev y) = Fin.rev (res y))
    ?_ ?_ σ'
  · intro π _ hπ y
    exact hπ y
  · intro π q _ ih hπ y
    apply ih
    intro z
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ, hopUnfoldStep_rev_comm]

/-- The type-`B` hopping operator `h_{t, L} : SignedPerm n → SignedPerm n`. -/
noncomputable def hopB {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n))) (w : SignedPerm n) :
    SignedPerm n :=
  foldB n (hopUnfoldB t L (unfoldB n w))

/-- Definitional unfolding of `hopB`. -/
theorem hopB_def {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n))) (w : SignedPerm n) :
    hopB t L w = foldB n (hopUnfoldB t L (unfoldB n w)) := (rfl)

/-- Unfolding `hopB t L w` recovers `hopUnfoldB t L (unfoldB n w)`. -/
@[simp] theorem unfoldB_hopB {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (w : SignedPerm n) :
    unfoldB n (hopB t L w) = hopUnfoldB t L (unfoldB n w) := by
  rw [hopB_def]
  exact unfoldB_foldB n (hopUnfoldB_rev_comm t L (unfoldB_apply_rev n w))

/-- Hopping along the empty list is the identity on `SignedPerm n`. -/
@[simp] theorem hopB_nil {n : ℕ} (t : Fin (2 * n)) (w : SignedPerm n) :
    hopB t [] w = w := by
  apply unfoldB_injective n
  rw [unfoldB_hopB, hopUnfoldB_of_none (hopStepB_nil t (unfoldB n w))]

/-- Filtering `L` to elements strictly greater than `t` does not change `hopB t L w`. -/
theorem hopB_filter_gt {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n))) (w : SignedPerm n) :
    hopB t (L.filter fun q ↦ decide (t < q)) w = hopB t L w := by
  apply unfoldB_injective n
  rw [unfoldB_hopB, unfoldB_hopB]
  apply hopUnfoldB_induction t L
    (fun σ res ↦ hopUnfoldB t (L.filter fun q ↦ decide (t < q)) σ = res)
  · intro σ hnone
    exact hopUnfoldB_of_none ((hopStepB_filter_gt t L σ).trans hnone)
  · intro σ q hsome ih
    rw [hopUnfoldB_of_some ((hopStepB_filter_gt t L σ).trans hsome)]
    exact ih

/-- Evaluation of `hopB` on a singleton list `[q]`. -/
theorem hopB_singleton {n : ℕ} (t q : Fin (2 * n)) (w : SignedPerm n) :
    hopB t [q] w =
      if t < q ∧ (unfoldB n w).symm t < (unfoldB n w).symm q then
        foldB n (hopUnfoldStep t q * unfoldB n w)
      else w := by
  apply unfoldB_injective n
  rw [unfoldB_hopB]
  by_cases hcond : t < q ∧ (unfoldB n w).symm t < (unfoldB n w).symm q
  · have hs1 : hopStepB t [q] (unfoldB n w) = some q := by
      simp [hopStepB_def, hcond]
    have hs2 : hopStepB t [q] (hopUnfoldStep t q * unfoldB n w) = none := by
      rw [hopStepB_eq_none_iff]
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      rw [hopUnfoldStep_symm_fst, hopUnfoldStep_symm_snd]
      intro hlt
      exact lt_asymm hcond.2 hlt.2
    rw [hopUnfoldB_of_some hs1, hopUnfoldB_of_none hs2,
      ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    symm
    apply unfoldB_foldB n
    intro x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, unfoldB_apply_rev, hopUnfoldStep_rev_comm]
  · have hs1 : hopStepB t [q] (unfoldB n w) = none := by
      rw [hopStepB_eq_none_iff]
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hcond
    rw [hopUnfoldB_of_none hs1, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]

/-- At termination of `hopUnfoldB t L σ`, no further hopping step is possible. -/
theorem hopStepB_hopUnfoldB_eq_none {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (2 * n))) :
    hopStepB t L (hopUnfoldB t L σ) = none := by
  apply hopUnfoldB_induction t L (fun _ res ↦ hopStepB t L res = none)
  · exact fun _ h ↦ h
  · exact fun _ _ _ ih ↦ ih

/-- Applying `hopB t L` twice is the same as applying it once. -/
@[simp] theorem hopB_idem {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n))) (w : SignedPerm n) :
    hopB t L (hopB t L w) = hopB t L w := by
  apply unfoldB_injective n
  rw [unfoldB_hopB, unfoldB_hopB]
  exact hopUnfoldB_of_none (hopStepB_hopUnfoldB_eq_none t L (unfoldB n w))

/-- Induction principle along the hopping steps of `hopB t L`. -/
theorem hopB_induction {n : ℕ} (t : Fin (2 * n)) (L : List (Fin (2 * n)))
    (P : Equiv.Perm (Fin (2 * n)) → Equiv.Perm (Fin (2 * n)) → Prop)
    (hbase : ∀ σ, hopStepB t L σ = none → P σ σ)
    (hstep : ∀ σ q, hopStepB t L σ = some q →
      P (hopUnfoldStep t q * σ) (hopUnfoldB t L (hopUnfoldStep t q * σ)) →
      P σ (hopUnfoldB t L (hopUnfoldStep t q * σ)))
    (w : SignedPerm n) : P (unfoldB n w) (unfoldB n (hopB t L w)) := by
  rw [unfoldB_hopB]
  exact hopUnfoldB_induction t L P hbase hstep (unfoldB n w)

private lemma val_unfoldB_apply {n : ℕ} (w : SignedPerm n) (x : Fin (2 * n)) :
    (unfoldB n w x).val =
      if h : x.val < n then
        let k : Fin n := ⟨x.val, h⟩
        if w.sign k then 2 * n - 1 - (w.perm k).val else (w.perm k).val
      else
        let k : Fin n := ⟨2 * n - 1 - x.val, by omega⟩
        if w.sign k then (w.perm k).val else 2 * n - 1 - (w.perm k).val := by
  by_cases hx : x.val < n
  · have heq : x = ⟨(⟨x.val, hx⟩ : Fin n).val, by omega⟩ := Fin.ext rfl
    have hu := unfoldB_apply_castPos n w ⟨x.val, hx⟩
    rw [← heq] at hu
    rw [dite_eq_left hx, hu]
    by_cases hs : w.sign ⟨x.val, hx⟩ = true
    · simp [hs, Fin.val_rev]; omega
    · simp [hs]
  · have heq : x = Fin.rev ⟨(⟨2 * n - 1 - x.val, by omega⟩ : Fin n).val, by omega⟩ := by
      ext; simp; omega
    have hu := unfoldB_apply_castPos n w ⟨2 * n - 1 - x.val, by omega⟩
    have hrev := unfoldB_apply_rev n w ⟨(⟨2 * n - 1 - x.val, by omega⟩ : Fin n).val, by omega⟩
    rw [← heq] at hrev
    rw [dite_eq_right hx, hrev, hu]
    by_cases hs : w.sign ⟨2 * n - 1 - x.val, by omega⟩ = true
    · simp [hs]
    · simp [hs]; omega

/-- Worked `B_5` example from `\label{def:hopping_typeB}` (0-based `Fin 10`):
`h_{1, [-2, -3, 4]}([2, 3, 5, -1, 4]) = [-1, 2, 5, 3, 4]`. -/
theorem hopB_example :
    let w : SignedPerm 5 :=
      ⟨{ toFun := ![1, 2, 4, 0, 3], invFun := ![3, 0, 1, 4, 2],
         left_inv := by decide, right_inv := by decide }, ![false, false, false, true, false]⟩
    let res : SignedPerm 5 :=
      ⟨{ toFun := ![0, 1, 4, 2, 3], invFun := ![0, 1, 3, 4, 2],
         left_inv := by decide, right_inv := by decide }, ![true, false, false, false, false]⟩
    hopB 0 [8, 7, 3] w = res := by
  intro w res
  apply unfoldB_injective 5
  rw [unfoldB_hopB]
  have hσw : unfoldB 5 w =
      ⟨![1, 2, 4, 9, 3, 6, 0, 5, 7, 8], ![6, 0, 1, 4, 2, 7, 5, 8, 9, 3],
        by decide, by decide⟩ := by
    ext i; rw [val_unfoldB_apply]; fin_cases i <;> decide
  have hσres : unfoldB 5 res =
      ⟨![9, 1, 4, 2, 3, 6, 7, 5, 8, 0], ![9, 1, 3, 4, 2, 7, 5, 6, 8, 0],
        by decide, by decide⟩ := by
    ext i; rw [val_unfoldB_apply]; fin_cases i <;> decide
  rw [hσw, hσres]
  rw [hopUnfoldB_of_some (q := 7) (by decide), hopUnfoldB_of_some (q := 8) (by decide),
    hopUnfoldB_of_none (by decide)]
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
  fin_cases i <;> decide

end HoppingB

section CommutationB

/-- Erratum counterexample for `\label{lem:typeB_simple_commute}` / `\label{lem:b_transhop}`:
in `SignedPerm 2` with `t = 0, i = 0, L = [1], w = 1`, `i = t` fails to commute. -/
theorem lem_b_transhop_eq_counterexample :
    simpleB 2 0 * hopB 0 [1] 1 ≠
      hopB 0 ([1].map (unfoldB 2 (simpleB 2 0))) (simpleB 2 0 * 1) := by
  intro h
  have hu := congrArg (unfoldB 2) h
  rw [map_mul, unfoldB_hopB, unfoldB_hopB, map_mul, map_one, mul_one] at hu
  let s0 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  have hs0 : unfoldB 2 (simpleB 2 0) = s0 := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [unfoldB_simpleB_lt 2 (by decide), TauCeti.permCoxeterSystem_simple,
      TauCeti.permCoxeterSystem_simple, Equiv.Perm.coe_mul, Function.comp_apply]
    simp only [TauCeti.BraidGroup.val_transposition_apply]
    fin_cases i <;> decide
  rw [hs0] at hu
  have hL : hopUnfoldB (n := 2) 0 [1] (1 : Equiv.Perm (Fin 4)) = s0 := by
    rw [hopUnfoldB_of_some (q := 1) (by decide), hopUnfoldB_of_none (by decide)]
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have hR : hopUnfoldB (n := 2) 0 ([1].map s0) s0 = s0 := hopUnfoldB_of_none (by decide)
  rw [hL, hR] at hu
  have hv := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0 : ℕ)) hu
  revert hv
  decide

/-- Erratum counterexample for `\label{lem:typeB_simple_commute}` / `\label{lem:b_transhop}` at
the last generator: in `SignedPerm 2` with `t = 1, i = 1, L = [2], w = 1`, `i = t = n - 1` fails
to commute. -/
theorem lem_b_transhop_last_counterexample :
    simpleB 2 1 * hopB 1 [2] 1 ≠
      hopB 1 ([2].map (unfoldB 2 (simpleB 2 1))) (simpleB 2 1 * 1) := by
  intro h
  have hu := congrArg (unfoldB 2) h
  rw [map_mul, unfoldB_hopB, unfoldB_hopB, map_mul, map_one, mul_one] at hu
  let s1 : Equiv.Perm (Fin 4) := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
  have hs1 : unfoldB 2 (simpleB 2 1) = s1 := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, unfoldB_simpleB_last 2 (by decide),
      TauCeti.permCoxeterSystem_simple]
    simp only [TauCeti.BraidGroup.val_transposition_apply]
    fin_cases i <;> decide
  rw [hs1] at hu
  have hL : hopUnfoldB (n := 2) 1 [2] (1 : Equiv.Perm (Fin 4)) = s1 := by
    rw [hopUnfoldB_of_some (q := 2) (by decide), hopUnfoldB_of_none (by decide)]
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have hR : hopUnfoldB (n := 2) 1 ([2].map s1) s1 = s1 := hopUnfoldB_of_none (by decide)
  rw [hL, hR] at hu
  have hv := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 1 : ℕ)) hu
  revert hv
  decide

/-- Erratum counterexample for `\label{cor:b_shcomm}`: in `SignedPerm 3` with
`t = 0, a = 1, b = 4, L = [1], w = 1`, `C^B_{2,4}` contains `s_1` (`a + b = 2 * n - 1 - t`),
so `t.val < a` alone is insufficient for commutation. -/
theorem cor_b_shcomm_wrap_counterexample :
    cycB 3 1 4 * hopB 0 [1] 1 ≠
      hopB 0 ([1].map (unfoldB 3 (cycB 3 1 4))) (cycB 3 1 4 * 1) := by
  intro h
  have hu := congrArg (unfoldB 3) h
  rw [map_mul, unfoldB_hopB, unfoldB_hopB, map_mul, map_one, mul_one] at hu
  let cycPerm : Equiv.Perm (Fin 6) :=
    ⟨![4, 0, 2, 3, 5, 1], ![1, 5, 2, 3, 0, 4], by decide, by decide⟩
  have hcyc : unfoldB 3 (cycB 3 1 4) = cycPerm := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [unfoldB_cycB 3 1 4 (by decide) (by decide)]
    fin_cases i <;> decide
  rw [hcyc] at hu
  have hL : hopUnfoldB (n := 3) 0 [1] (1 : Equiv.Perm (Fin 6)) =
      ⟨![1, 0, 2, 3, 5, 4], ![1, 0, 2, 3, 5, 4], by decide, by decide⟩ := by
    rw [hopUnfoldB_of_some (q := 1) (by decide), hopUnfoldB_of_none (by decide)]
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hopUnfoldStep_def]
    fin_cases i <;> decide
  have hR : hopUnfoldB (n := 3) 0 ([1].map cycPerm) cycPerm = cycPerm :=
    hopUnfoldB_of_none (by decide)
  rw [hL, hR] at hu
  have hv := congrArg (fun σ : Equiv.Perm (Fin 6) ↦ (σ 0 : ℕ)) hu
  revert hv
  decide

private lemma simpleB_apply_eq_self_of_lt {n : ℕ} {t : Fin (2 * n)} {i : Fin n}
    (hti : t.val < i.val) : unfoldB n (simpleB n i) t = t := by
  have hi_lt := i.isLt
  have ht_lt := t.isLt
  by_cases hi : i.val < n - 1
  · ext
    rw [unfoldB_simpleB_lt n hi, TauCeti.permCoxeterSystem_simple,
      TauCeti.permCoxeterSystem_simple, Equiv.Perm.coe_mul, Function.comp_apply]
    simp only [TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    ext
    rw [hi_eq, unfoldB_simpleB_last n (by omega), TauCeti.permCoxeterSystem_simple]
    simp only [TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega

private lemma simpleB_lt_iff_of_lt {n : ℕ} {t : Fin (2 * n)} {i : Fin n}
    (hti : t.val < i.val) (q : Fin (2 * n)) :
    t < unfoldB n (simpleB n i) q ↔ t < q := by
  have hi_lt := i.isLt
  have ht_lt := t.isLt
  have hq_lt := q.isLt
  rw [Fin.lt_def, Fin.lt_def]
  by_cases hi : i.val < n - 1
  · rw [unfoldB_simpleB_lt n hi, TauCeti.permCoxeterSystem_simple,
      TauCeti.permCoxeterSystem_simple, Equiv.Perm.coe_mul, Function.comp_apply]
    simp only [TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, unfoldB_simpleB_last n (by omega), TauCeti.permCoxeterSystem_simple]
    simp only [TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega

/-- Conjugating `hopUnfoldStep t q` by any centrosymmetric permutation `s` yields
`hopUnfoldStep (s t) (s q)`. -/
theorem conj_hopUnfoldStep_of_rev {n : ℕ} {s : Equiv.Perm (Fin (2 * n))}
    (hsrev : ∀ x, s (Fin.rev x) = Fin.rev (s x)) (t q : Fin (2 * n)) :
    s * hopUnfoldStep t q = hopUnfoldStep (s t) (s q) * s := by
  have hrev_iff : Fin.rev t = q ↔ Fin.rev (s t) = s q := by
    rw [← hsrev t]
    exact s.injective.eq_iff.symm
  rw [hopUnfoldStep_def, hopUnfoldStep_def]
  by_cases hrev : Fin.rev t = q
  · rw [ite_eq_left hrev, ite_eq_left (hrev_iff.mp hrev), Equiv.mul_swap_eq_swap_mul]
  · rw [ite_eq_right hrev, ite_eq_right (mt hrev_iff.mpr hrev)]
    calc s * (Equiv.swap t q * Equiv.swap (Fin.rev t) (Fin.rev q))
        = (s * Equiv.swap t q) * Equiv.swap (Fin.rev t) (Fin.rev q) := (mul_assoc _ _ _).symm
      _ = (Equiv.swap (s t) (s q) * s) * Equiv.swap (Fin.rev t) (Fin.rev q) := by
          rw [Equiv.mul_swap_eq_swap_mul s t q]
      _ = Equiv.swap (s t) (s q) * (s * Equiv.swap (Fin.rev t) (Fin.rev q)) := mul_assoc _ _ _
      _ = Equiv.swap (s t) (s q) * (Equiv.swap (s (Fin.rev t)) (s (Fin.rev q)) * s) := by
          rw [Equiv.mul_swap_eq_swap_mul s (Fin.rev t) (Fin.rev q)]
      _ = (Equiv.swap (s t) (s q) * Equiv.swap (Fin.rev (s t)) (Fin.rev (s q))) * s := by
          rw [hsrev t, hsrev q, mul_assoc]

private lemma hopStepB_simpleB_mul {n : ℕ} {t : Fin (2 * n)} {i : Fin n} (hti : t.val < i.val)
    (L : List (Fin (2 * n))) (σ : Equiv.Perm (Fin (2 * n))) :
    hopStepB t (L.map (unfoldB n (simpleB n i))) (unfoldB n (simpleB n i) * σ) =
      (hopStepB t L σ).map (unfoldB n (simpleB n i)) := by
  set s := unfoldB n (simpleB n i)
  rw [hopStepB_def, hopStepB_def, ← List.map_reverse, List.find?_map]
  congr 2
  funext q
  simp only [Function.comp_apply, decide_eq_decide]
  have hs2 : s * s = 1 := by
    rw [← map_mul, simpleB_mul_self, map_one]
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs2
  have hst : s t = t := simpleB_apply_eq_self_of_lt hti
  have hsymm_t : (s * σ).symm t = σ.symm t := by
    change (s * σ)⁻¹ t = σ.symm t
    rw [mul_inv_rev, Equiv.Perm.mul_apply, hsinv]
    change σ.symm (s t) = σ.symm t
    rw [hst]
  have hsymm_q : (s * σ).symm (s q) = σ.symm q := by
    change (s * σ)⁻¹ (s q) = σ.symm q
    rw [mul_inv_rev, Equiv.Perm.mul_apply, hsinv]
    change σ.symm (s (s q)) = σ.symm q
    have hsq : s (s q) = q := by
      rw [← Equiv.Perm.mul_apply, hs2, Equiv.Perm.one_apply]
    rw [hsq]
  rw [hsymm_t, hsymm_q, simpleB_lt_iff_of_lt hti q]

/-- Sharp repaired `\label{lem:typeB_simple_commute}` / `\label{lem:b_transhop}`:
a simple reflection `simpleB n i` commutes past `hopB t L` whenever `t.val < i.val`. -/
theorem simpleB_mul_hopB {n : ℕ} {t : Fin (2 * n)} {i : Fin n} (hti : t.val < i.val)
    (L : List (Fin (2 * n))) (w : SignedPerm n) :
    simpleB n i * hopB t L w =
      hopB t (L.map (unfoldB n (simpleB n i))) (simpleB n i * w) := by
  apply unfoldB_injective n
  rw [map_mul, unfoldB_hopB, unfoldB_hopB, map_mul]
  set s := unfoldB n (simpleB n i)
  have hst : s t = t := simpleB_apply_eq_self_of_lt hti
  apply hopUnfoldB_induction t L (fun σ res ↦ s * res = hopUnfoldB t (L.map s) (s * σ))
  · intro σ hnone
    have hstep := hopStepB_simpleB_mul hti L σ
    rw [hnone, Option.map_none] at hstep
    exact (hopUnfoldB_of_none hstep).symm
  · intro σ q hsome ih
    have hstep := hopStepB_simpleB_mul hti L σ
    rw [hsome, Option.map_some] at hstep
    have hconj : s * (hopUnfoldStep t q * σ) = hopUnfoldStep t (s q) * (s * σ) := by
      rw [← mul_assoc, conj_hopUnfoldStep_of_rev (unfoldB_apply_rev n (simpleB n i)),
        hst, mul_assoc]
    rw [hopUnfoldB_of_some hstep, ← hconj]
    exact ih

/-- Sharp repaired `\label{cor:b_shcomm}`: cyclic blocks `cycB n a b` commute past `hopB t L`
when `(t.val < a ∧ a + b < 2 * n - 1 - t.val) ∨ b = 0`. -/
theorem cycB_mul_hopB {n : ℕ} {t : Fin (2 * n)} {a b : ℕ}
    (ht : (t.val < a ∧ a + b < 2 * n - 1 - t.val) ∨ b = 0)
    (L : List (Fin (2 * n))) (w : SignedPerm n) :
    cycB n a b * hopB t L w =
      hopB t (L.map (unfoldB n (cycB n a b))) (cycB n a b * w) := by
  induction b generalizing L w with
  | zero => simp [cycB_zero]
  | succ b ih =>
    rcases ht with ⟨hta, hab⟩ | h0
    · have hlt : a + b < 2 * n - 1 := by omega
      have ih' := ih (Or.inl ⟨hta, by omega⟩)
      have hti : t.val < (foldIdxB n (a + b) hlt).val := by
        rw [foldIdxB_def]
        split_ifs <;> dsimp only <;> omega
      rw [cycB_succ_lt hlt, mul_assoc, simpleB_mul_hopB hti, ih', List.map_map, ← mul_assoc]
      congr 2
      ext x
      simp [map_mul]
    · cases h0

/-- Suffix cyclic-block products `cycSuffixB n m j` (with `∀ r, j r < 2 * (n - r)`) commute
past `hopB t L` whenever `t.val < m`. -/
theorem cycSuffixB_mul_hopB {n : ℕ} {t : Fin (2 * n)} {m : ℕ} (htm : t.val < m)
    (j : Fin n → ℕ) (hj : ∀ r : Fin n, j r < 2 * (n - r.val))
    (L : List (Fin (2 * n))) (w : SignedPerm n) :
    cycSuffixB n m j * hopB t L w =
      hopB t (L.map (unfoldB n (cycSuffixB n m j))) (cycSuffixB n m j * w) := by
  obtain ⟨d, hd⟩ : ∃ d, n - m = d := ⟨n - m, rfl⟩
  induction d generalizing m L w with
  | zero =>
    have hm : n ≤ m := by omega
    rw [cycSuffixB_eq_self_of_ge hm, one_mul, one_mul, map_one]
    simp
  | succ d ih =>
    have hmn : m < n := by omega
    have hjm := hj ⟨m, hmn⟩
    have hcyc := cycB_mul_hopB (n := n) (t := t) (a := m) (b := j ⟨m, hmn⟩)
      (Or.inl ⟨htm, by dsimp only at hjm; omega⟩)
    rw [cycSuffixB_eq_mul_cycB hmn, mul_assoc, hcyc, ih (m := m + 1) (by omega) _ _ (by omega),
      List.map_map, ← mul_assoc]
    congr 2
    ext x
    simp [map_mul]

end CommutationB

end Papers.arxiv_2303_03618

