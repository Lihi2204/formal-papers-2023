module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.PsiInterp
public import Papers.arxiv_2301_09234.BlindMin
import Mathlib.Tactic.FinCases

/-!
# Concrete Two-Dimensional FO Interpretations and Theorem `thm:polyblind-refutation`

This module formalizes Examples `exa:interp0` and `exa:innsq-interp`, Theorem
`thm:polyblind-refutation` (refuting Nguyên–Pradic Conjecture 10.1 via two-sorted FO
interpretations and Corollary `cor:innsq-not-polyblind`), and the literal-formula counterexample
for Example `exa:innsq-interp` (`main.tex:871-879`).

## Main definitions

* `Papers.arxiv_2301_09234.AB`: binary output alphabet `{a, b}` for Example `exa:interp0`.
* `Papers.arxiv_2301_09234.interp0`: Example `exa:interp0` (`a^n ↦ (a^{n-1} b)^{n-1}`).
* `Papers.arxiv_2301_09234.innsqInterp`: sharp two-sorted 2D FO interpretation computing
  `innsq` (Example `exa:innsq-interp`).
* `Papers.arxiv_2301_09234.innsqInterpLiteral`: literal order formula printed in `main.tex`
  for Example `exa:innsq-interp`.

## Main results

* `Papers.arxiv_2301_09234.interp0_eval`, `interp0_image`: exact evaluation and output
  language `{(a^m b)^m | m ∈ ℕ}` of Example `exa:interp0`.
* `Papers.arxiv_2301_09234.innsqInterp_eval`, `innsqInterp_isTwoSorted`: `innsqInterp`
  is two-sorted and computes `innsq` on all inputs.
* `Papers.arxiv_2301_09234.polyblind_conjecture_refutation`: Theorem `thm:polyblind-refutation`.
* `Papers.arxiv_2301_09234.innsqInterpLiteral_not_represents_hash_a`,
  `innsqInterpLiteral_eval_ne_innsq`: disproof showing `innsqInterpLiteral` fails antisymmetry
  on `#a`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## Example `exa:interp0`: `a^n ↦ (a^{n-1} b)^{n-1}` -/

/-- Binary output alphabet `{a, b}` for Example `exa:interp0` (`main.tex:838-841`). -/
inductive AB : Type
  | a : AB
  | b : AB
  deriving DecidableEq

instance : Fintype AB where
  elems := {.a, .b}
  complete := fun x => by cases x <;> simp

/-- Example `exa:interp0` (`main.tex:838-841`): two-dimensional FO interpretation sending
`a^n` (`Unit^n`) to `(a^{n-1} b)^{n-1}`. -/
def interp0 : TwoDimFOInterp Unit AB where
  letter
    | .a => ∼ (wfMax (wfVar 0)) ⊓ ∼ (wfMax (wfVar 1))
    | .b => ∼ (wfMax (wfVar 0)) ⊓ wfMax (wfVar 1)
  le := wfLex2 (wfVar (0, 0)) (wfVar (0, 1)) (wfVar (1, 0)) (wfVar (1, 1))

/-- `interp0` is syntactically two-sorted. -/
theorem interp0_isTwoSorted : interp0.IsTwoSorted := by
  rw [TwoDimFOInterp.isTwoSorted_iff]
  refine ⟨fun c => ?_, ?_⟩
  · cases c with
    | a => exact .inf (.not (.wfMax _)) (.not (.wfMax _))
    | b => exact .inf (.not (.wfMax _)) (.wfMax _)
  · exact .wfLex2 (by simp) (by simp)

/-- Target word `(a^m b)^m` over `{a, b}`. -/
def abSqWord (m : ℕ) : List AB :=
  (List.replicate m (List.replicate m AB.a ++ [AB.b])).flatten

/-- Unfolding equation for `abSqWord`. -/
theorem abSqWord_eq (m : ℕ) :
    abSqWord m = (List.replicate m (List.replicate m AB.a ++ [AB.b])).flatten := by rfl

private theorem abSqWord_length (m : ℕ) : (abSqWord m).length = m * (m + 1) := by
  simp [abSqWord, List.length_flatten, List.map_replicate, List.sum_replicate]

private theorem abSqWord_getElem (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (abSqWord m)[i.1 * (m + 1) + j.1]'(by
      rw [abSqWord_length]
      have hi : i.1 + 1 ≤ m := i.2
      have hj : j.1 < m + 1 := j.2
      nlinarith) = if j.1 < m then AB.a else AB.b := by
  let blk : List AB := List.replicate m AB.a ++ [AB.b]
  have hblk_len : blk.length = m + 1 := by simp [blk]
  have hrep : ∀ k : ℕ, ∀ (r : ℕ) (hr : r < k) (c : ℕ) (hc : c < m + 1),
      (List.replicate k blk).flatten[r * (m + 1) + c]'(by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate, hblk_len]
        nlinarith) = blk[c]'(by omega) := by
    intro k
    induction k with
    | zero => intro r hr; omega
    | succ k ih =>
      intro r hr c hc
      cases r with
      | zero =>
        simp only [List.replicate_succ, List.flatten_cons, zero_mul, zero_add]
        rw [List.getElem_append_left (by omega)]
      | succ r =>
        simp only [List.replicate_succ, List.flatten_cons]
        rw [List.getElem_append_right (by rw [hblk_len]; nlinarith)]
        have hidx : (r + 1) * (m + 1) + c - blk.length = r * (m + 1) + c := by
          rw [hblk_len]; ring_nf; omega
        simp only [hidx]
        exact ih r (by omega) c hc
  have h1 := hrep m i.1 i.2 j.1 j.2
  refine h1.trans ?_
  by_cases hj : j.1 < m
  · simp only [hj, ↓reduceIte, blk]
    rw [List.getElem_append_left (by simp [hj])]
    simp
  · have hjeq : j.1 = m := by omega
    simp only [hj, ↓reduceIte, blk]
    rw [List.getElem_append_right (by simp; omega)]
    simp [hjeq]

/-- Example `exa:interp0`: `interp0` maps `a^n` (`List.replicate n ()`) to `(a^{n-1} b)^{n-1}`. -/
theorem interp0_eval (n : ℕ) :
    interp0.eval (List.replicate n ()) = abSqWord (n - 1) := by
  cases n with
  | zero =>
    have hrep : interp0.Represents [] [] := by
      rw [interp0.represents_iff]
      exact ⟨{
        toFun := fun p => Fin.elim0 p.1.1
        invFun := fun i => Fin.elim0 i
        left_inv := fun p => Fin.elim0 p.1.1
        right_inv := fun i => Fin.elim0 i }, fun p => Fin.elim0 p.1.1, fun p => Fin.elim0 p.1.1⟩
    exact interp0.eval_eq_of_represents hrep
  | succ m =>
    let u := List.replicate (m + 1) ()
    have hmax_iff : ∀ x : Fin u.length, (∀ y : Fin u.length, y ≤ x) ↔ x.1 = m := by
      intro x
      constructor
      · intro h
        have hle := h ⟨m, by simp [u]⟩
        have hx : x.1 < m + 1 := by simpa [u] using x.2
        change m ≤ x.1 at hle
        omega
      · intro hx y
        have hy : y.1 < m + 1 := by simpa [u] using y.2
        change y.1 ≤ x.1; omega
    have hlet_a : ∀ p : Fin u.length × Fin u.length,
        interp0.relLetter u .a p ↔ p.1.1 < m ∧ p.2.1 < m := by
      intro p
      rw [interp0.relLetter_iff]
      simp only [interp0, wfSat_iff_wfEval, wfEval_inf, wfEval_not, wfEval_wfMax,
        wfTermEval_wfVar, TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one, hmax_iff]
      have h1 : p.1.1 < m + 1 := by simpa [u] using p.1.2
      have h2 : p.2.1 < m + 1 := by simpa [u] using p.2.2
      omega
    have hlet_b : ∀ p : Fin u.length × Fin u.length,
        interp0.relLetter u .b p ↔ p.1.1 < m ∧ p.2.1 = m := by
      intro p
      rw [interp0.relLetter_iff]
      simp only [interp0, wfSat_iff_wfEval, wfEval_inf, wfEval_not, wfEval_wfMax,
        wfTermEval_wfVar, TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one, hmax_iff]
      have h1 : p.1.1 < m + 1 := by simpa [u] using p.1.2
      omega
    have hdom_iff : ∀ p : Fin u.length × Fin u.length, p ∈ interp0.dom u ↔ p.1.1 < m := by
      intro p
      rw [interp0.mem_dom_iff]
      constructor
      · rintro ⟨c, hc⟩
        cases c with
        | a => exact ((hlet_a p).1 hc).1
        | b => exact ((hlet_b p).1 hc).1
      · intro h1
        have h2 : p.2.1 < m + 1 := by simpa [u] using p.2.2
        by_cases hlt : p.2.1 < m
        · exact ⟨.a, (hlet_a p).2 ⟨h1, hlt⟩⟩
        · exact ⟨.b, (hlet_b p).2 ⟨h1, by omega⟩⟩
    have hle_iff : ∀ p q : Fin u.length × Fin u.length,
        interp0.relLe u p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by
      intro p q
      rw [interp0.relLe_iff]
      simp [interp0, wfSat_iff_wfEval]
    have hrep : interp0.Represents u (abSqWord m) := by
      rw [interp0.represents_iff]
      let toF (p : { p : Fin u.length × Fin u.length // p ∈ interp0.dom u }) :
          Fin (abSqWord m).length :=
        ⟨p.1.1.1 * (m + 1) + p.1.2.1, by
          rw [abSqWord_length]
          have h1 : p.1.1.1 < m := (hdom_iff p.1).1 p.2
          have h2 : p.1.2.1 < m + 1 := by simpa [u] using p.1.2.2
          nlinarith⟩
      let ofF (k : Fin (abSqWord m).length) :
          { p : Fin u.length × Fin u.length // p ∈ interp0.dom u } :=
        have hk : k.1 < m * (m + 1) := by
          simpa [abSqWord_length] using k.2
        have hq : k.1 / (m + 1) < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr : k.1 % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        ⟨(⟨k.1 / (m + 1), by simpa [u] using Nat.lt_succ_of_lt hq⟩,
          ⟨k.1 % (m + 1), by simpa [u] using hr⟩), (hdom_iff _).2 hq⟩
      let e : { p : Fin u.length × Fin u.length // p ∈ interp0.dom u } ≃
          Fin (abSqWord m).length :=
        { toFun := toF
          invFun := ofF
          left_inv := fun p => by
            have h2 : p.1.2.1 < m + 1 := by simpa [u] using p.1.2.2
            refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
            · simp only [ofF, toF]
              rw [mul_comm, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt h2, add_zero]
            · simp only [ofF, toF]
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
          right_inv := fun k => by
            refine Fin.ext ?_
            simp only [toF, ofF]
            rw [mul_comm, Nat.div_add_mod] }
      refine ⟨e, fun p c => ?_, fun p q => ?_⟩
      · have h1 : p.1.1.1 < m := (hdom_iff p.1).1 p.2
        have h2 : p.1.2.1 < m + 1 := by simpa [u] using p.1.2.2
        have hget := abSqWord_getElem m ⟨p.1.1.1, h1⟩ ⟨p.1.2.1, h2⟩
        change interp0.relLetter u c p.1 ↔ (abSqWord m)[p.1.1.1 * (m + 1) + p.1.2.1]'_ = c
        rw [hget]
        cases c with
        | a =>
          rw [hlet_a]
          by_cases hj : p.1.2.1 < m <;> simp [h1, hj]
        | b =>
          rw [hlet_b]
          by_cases hj : p.1.2.1 < m
          · simp [hj]; omega
          · simp [hj, h1]; omega
      · rw [hle_iff]
        have hp2 : p.1.2.1 < m + 1 := by simpa [u] using p.1.2.2
        have hq2 : q.1.2.1 < m + 1 := by simpa [u] using q.1.2.2
        change p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≤ q.1.2) ↔
          p.1.1.1 * (m + 1) + p.1.2.1 ≤ q.1.1.1 * (m + 1) + q.1.2.1
        constructor
        · rintro (hlt | ⟨heq, hle⟩)
          · have : p.1.1.1 + 1 ≤ q.1.1.1 := hlt
            nlinarith
          · have h1 : p.1.1.1 = q.1.1.1 := congrArg Fin.val heq
            have h2 : p.1.2.1 ≤ q.1.2.1 := hle
            rw [h1]; omega
        · intro hle
          rcases lt_trichotomy p.1.1.1 q.1.1.1 with hlt | heq | hgt
          · exact Or.inl hlt
          · refine Or.inr ⟨Fin.ext heq, ?_⟩
            change p.1.2.1 ≤ q.1.2.1
            rw [heq] at hle; omega
          · have : q.1.1.1 + 1 ≤ p.1.1.1 := hgt
            nlinarith
    simpa [u] using interp0.eval_eq_of_represents hrep

/-- Output language of Example `exa:interp0`: `{(a^m b)^m | m ∈ ℕ}`. -/
theorem interp0_image :
    interp0.image = { v : List AB | ∃ m : ℕ, v = abSqWord m } := by
  ext v
  rw [interp0.mem_image_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have hu : u = List.replicate u.length () := List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
    refine ⟨u.length - 1, ?_⟩
    conv_lhs => rw [hu]
    exact interp0_eval u.length
  · rintro ⟨m, rfl⟩
    exact ⟨List.replicate (m + 1) (), by simpa using interp0_eval (m + 1)⟩

/-! ## Example `exa:innsq-interp` (sharp two-sorted repair) & Theorem `thm:polyblind-refutation` -/

/-- Block-start formula for `InnsqAlpha` (`main.tex:875-877` sharpened with `¬#(x₃)`):
`x₃ ≤ x₁`, `¬#(x₃)`, no `#` strictly between `x₃` and `x₁`, and any immediate predecessor of `x₃`
is `#`. -/
def wfInnsqBlockStart {α : Type*} {n : ℕ}
    (x₃ x₁ : (wordLanguage InnsqAlpha).Term (α ⊕ Fin n)) :
    (wordLanguage InnsqAlpha).BoundedFormula α n :=
  wfLe x₃ x₁ ⊓
  ∼ (wfLetter InnsqAlpha.hash x₃) ⊓
  ∀' ((wfLt (wfLiftB x₃) (wfBVar (Fin.last n)) ⊓
       wfLt (wfBVar (Fin.last n)) (wfLiftB x₁)) ⟹
      ∼ (wfLetter InnsqAlpha.hash (wfBVar (Fin.last n)))) ⊓
  ∀' (wfPred (wfBVar (Fin.last n)) (wfLiftB x₃) ⟹
      wfLetter InnsqAlpha.hash (wfBVar (Fin.last n)))

/-- Semantic characterization of `wfInnsqBlockStart`: `s` is the first position of the non-`#`
block containing `x`. -/
private def IsBlockStart (u : List InnsqAlpha) (s x : Fin u.length) : Prop :=
  s ≤ x ∧ u[s] ≠ .hash ∧
  (∀ z : Fin u.length, s < z → z < x → u[z] ≠ .hash) ∧
  (∀ z : Fin u.length, z.1 + 1 = s.1 → u[z] = .hash)

private theorem wfEval_wfInnsqBlockStart {α : Type*} {n : ℕ} (u : List InnsqAlpha)
    (x₃ x₁ : (wordLanguage InnsqAlpha).Term (α ⊕ Fin n))
    (v : α → Fin u.length) (xs : Fin n → Fin u.length) :
    wfEval u (wfInnsqBlockStart x₃ x₁) v xs ↔
      IsBlockStart u (wfTermEval u x₃ v xs) (wfTermEval u x₁ v xs) := by
  simp only [wfInnsqBlockStart, IsBlockStart, wfEval_inf, wfEval_wfLe, wfEval_not, wfEval_wfLetter,
    wfEval_all, wfEval_imp, wfEval_wfLt, wfEval_wfPred, wfTermEval_wfBVar, wfTermEval_wfLiftB,
    Fin.snoc_last]
  tauto

private theorem HasTwoSorted.wfInnsqBlockStart {α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {x₃ x₁ : (wordLanguage InnsqAlpha).Term (α ⊕ Fin n)}
    (h : s (termVar x₃) = s (termVar x₁)) :
    HasTwoSorted s (wfInnsqBlockStart x₃ x₁) := by
  have hlift : ∀ t : (wordLanguage InnsqAlpha).Term (α ⊕ Fin n),
      Sum.elim (s ∘ Sum.inl) (Fin.snoc (s ∘ Sum.inr) (s (termVar x₃))) (termVar (wfLiftB t)) =
        s (termVar t) := by
    intro t
    rw [termVar_wfLiftB]
    cases termVar t with
    | inl a => rfl
    | inr i => simp
  refine .inf (.inf (.inf (.wfLe h) (.not (.wfLetter InnsqAlpha.hash _)))
    (.all (s (termVar x₃)) ?_)) (.all (s (termVar x₃)) ?_)
  · refine .imp (.inf (.wfLt ?_) (.wfLt ?_)) (.not (.wfLetter InnsqAlpha.hash _))
    · rw [hlift x₃]; simp
    · rw [hlift x₁]; simp [h]
  · refine .imp (.wfPred ?_) (.wfLetter InnsqAlpha.hash _)
    rw [hlift x₃]; simp

private theorem isBlockStart_unique {u : List InnsqAlpha} {s₁ s₂ x : Fin u.length}
    (h₁ : IsBlockStart u s₁ x) (h₂ : IsBlockStart u s₂ x) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · have hpos : 0 < s₂.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    let prev : Fin u.length := ⟨s₂.1 - 1, by omega⟩
    have hprev : u[prev] = .hash := h₂.2.2.2 prev (by dsimp [prev]; omega)
    rcases Nat.eq_or_lt_of_le (show s₁.1 ≤ prev.1 by dsimp [prev]; omega) with heq' | hlt'
    · have hfeq : s₁ = prev := Fin.ext heq'
      exact absurd (by simp only [hfeq]; exact hprev) h₁.2.1
    · exact absurd hprev (h₁.2.2.1 prev hlt' (show prev.1 < x.1 by
        have : s₂.1 ≤ x.1 := h₂.1; dsimp [prev]; omega))
  · exact heq
  · have hpos : 0 < s₁.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
    let prev : Fin u.length := ⟨s₁.1 - 1, by omega⟩
    have hprev : u[prev] = .hash := h₁.2.2.2 prev (by dsimp [prev]; omega)
    rcases Nat.eq_or_lt_of_le (show s₂.1 ≤ prev.1 by dsimp [prev]; omega) with heq' | hlt'
    · have hfeq : s₂ = prev := Fin.ext heq'
      exact absurd (by simp only [hfeq]; exact hprev) h₂.2.1
    · exact absurd hprev (h₂.2.2.1 prev hlt' (show prev.1 < x.1 by
        have : s₁.1 ≤ x.1 := h₁.1; dsimp [prev]; omega))

/-- Sharp two-sorted 2D FO interpretation for Example `exa:innsq-interp` (`main.tex:842-882`):
computes `innsq` identically on every word `u : List InnsqAlpha` while strictly respecting
two-sortedness (`IsTwoSorted`). -/
def innsqInterp : TwoDimFOInterp InnsqAlpha InnsqAlpha where
  letter
    | .a => wfLetter .a (wfVar 0) ⊓ wfLetter .hash (wfVar 1)
    | .b => wfLetter .b (wfVar 0) ⊓ wfLetter .hash (wfVar 1)
    | .hash => wfLetter .hash (wfVar 0) ⊓ wfMax (wfVar 1)
  le :=
    ((wfLetter .hash (wfVar (0, 0)) ⊔ wfLetter .hash (wfVar (1, 0))) ⊓
      wfLe (wfVar (0, 0)) (wfVar (1, 0))) ⊔
    (∼ (wfLetter .hash (wfVar (0, 0))) ⊓ ∼ (wfLetter .hash (wfVar (1, 0))) ⊓
      ∃' ∃' (wfInnsqBlockStart (wfBVar 0) (wfVar (0, 0)) ⊓
             wfInnsqBlockStart (wfBVar 1) (wfVar (1, 0)) ⊓
             wfLex3 (wfBVar 0) (wfVar (0, 1)) (wfVar (0, 0))
                    (wfBVar 1) (wfVar (1, 1)) (wfVar (1, 0))))

/-- `innsqInterp` satisfies the syntactic two-sortedness discipline of Theorem
`thm:polyblind-refutation` (with `x₃, y₃` of sort `0`). -/
theorem innsqInterp_isTwoSorted : innsqInterp.IsTwoSorted := by
  rw [TwoDimFOInterp.isTwoSorted_iff]
  refine ⟨fun c => ?_, ?_⟩
  · cases c with
    | a => exact .inf (.wfLetter InnsqAlpha.a _) (.wfLetter InnsqAlpha.hash _)
    | b => exact .inf (.wfLetter InnsqAlpha.b _) (.wfLetter InnsqAlpha.hash _)
    | hash => exact .inf (.wfLetter InnsqAlpha.hash _) (.wfMax _)
  · refine .sup
      (.inf (.sup (.wfLetter InnsqAlpha.hash _) (.wfLetter InnsqAlpha.hash _)) (.wfLe (by simp))) ?_
    refine .inf (.inf (.not (.wfLetter InnsqAlpha.hash _)) (.not (.wfLetter InnsqAlpha.hash _)))
      (.ex 0 (.ex 0 ?_))
    refine .inf (.inf (.wfInnsqBlockStart (by simp [Fin.snoc]))
      (.wfInnsqBlockStart (by simp [Fin.snoc]))) ?_
    exact .wfLex3 (by simp [Fin.snoc]) (by simp) (by simp)

/-- Helper: intercalate a list of blocks with a list of separator elements. -/
private def intercalateSep {α : Type*} : List (List α) → List α → List α
  | [], _ => []
  | [b], _ => b
  | b :: bs, s :: ss => b ++ s :: intercalateSep bs ss
  | b :: _, [] => b

private theorem map_intercalateSep {α β : Type*} (f : α → β) (c : β) :
    ∀ (bs : List (List α)) (ss : List α),
      bs.length = ss.length + 1 → (∀ s ∈ ss, f s = c) →
      (intercalateSep bs ss).map f = List.intercalate [c] (bs.map (List.map f))
  | [], _, h, _ => by simp at h
  | [b], [], _, _ => by simp [intercalateSep]
  | [b], _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h
  | b₁ :: b₂ :: bs, s :: ss, h, hs => by
    have hlen : (b₂ :: bs).length = ss.length + 1 := by simp at h ⊢; omega
    have hs0 : f s = c := hs s List.mem_cons_self
    have ih := map_intercalateSep f c (b₂ :: bs) ss hlen
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [intercalateSep, List.map_append, List.map_cons, hs0, ih,
      List.intercalate_cons_cons, List.append_assoc, List.singleton_append]

private theorem mem_intercalateSep {α : Type*} :
    ∀ (bs : List (List α)) (ss : List α), bs.length = ss.length + 1 →
      ∀ x : α, x ∈ intercalateSep bs ss ↔ (∃ b ∈ bs, x ∈ b) ∨ x ∈ ss
  | [], _, h, _ => by simp at h
  | [b], [], _, x => by simp [intercalateSep]
  | [b], _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h
  | b₁ :: b₂ :: bs, s :: ss, h, x => by
    have hlen : (b₂ :: bs).length = ss.length + 1 := by simp at h ⊢; omega
    have ih := mem_intercalateSep (b₂ :: bs) ss hlen x
    simp only [intercalateSep, List.mem_append, List.mem_cons, ih, exists_eq_or_imp]
    constructor
    · rintro (h1 | h2 | (h3 | h4) | h5)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inr (Or.inl h3))
      · exact Or.inl (Or.inr (Or.inr h4))
      · exact Or.inr (Or.inr h5)
    · rintro ((h1 | h2 | h3) | (h4 | h5))
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl (Or.inl h2)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr h3)))
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr (Or.inr h5))

private theorem pairwise_intercalateSep {α : Type*} {R : α → α → Prop} :
    ∀ (bs : List (List α)) (ss : List α), bs.length = ss.length + 1 →
      (∀ b ∈ bs, b.Pairwise R) →
      ss.Pairwise R →
      (∀ (i : ℕ) (hi : i < bs.length) (j : ℕ) (hj : j < ss.length),
        i ≤ j → ∀ x ∈ bs[i], R x ss[j]) →
      (∀ (i : ℕ) (hi : i < bs.length) (j : ℕ) (hj : j < ss.length),
        j < i → ∀ x ∈ bs[i], R ss[j] x) →
      (∀ (i k : ℕ) (hi : i < bs.length) (hk : k < bs.length),
        i < k → ∀ x ∈ bs[i], ∀ y ∈ bs[k], R x y) →
      (intercalateSep bs ss).Pairwise R
  | [], _, h, _, _, _, _, _ => by simp at h
  | [b], [], _, hbp, _, _, _, _ => hbp b List.mem_cons_self
  | [b], _ :: _, h, _, _, _, _, _ => by simp at h
  | _ :: _ :: _, [], h, _, _, _, _, _ => by simp at h
  | b₁ :: b₂ :: bs, s :: ss, h, hbp, hsp, hle, hgt, hbb => by
    have hlen : (b₂ :: bs).length = ss.length + 1 := by simp at h ⊢; omega
    have hsp' := List.pairwise_cons.1 hsp
    have htail : (intercalateSep (b₂ :: bs) ss).Pairwise R :=
      pairwise_intercalateSep (b₂ :: bs) ss hlen
        (fun b hb => hbp b (List.mem_cons_of_mem _ hb)) hsp'.2
        (fun i hi j hj hij x hx =>
          hle (i + 1) (by simp at hi ⊢; omega) (j + 1) (by simp at hj ⊢; omega) (by omega) x hx)
        (fun i hi j hj hji x hx =>
          hgt (i + 1) (by simp at hi ⊢; omega) (j + 1) (by simp at hj ⊢; omega) (by omega) x hx)
        (fun i k hi hk hik x hx y hy =>
          hbb (i + 1) (k + 1) (by simp at hi ⊢; omega) (by simp at hk ⊢; omega) (by omega)
            x hx y hy)
    refine List.pairwise_append.2
      ⟨hbp b₁ List.mem_cons_self, List.pairwise_cons.2 ⟨?_, htail⟩, ?_⟩
    · intro y hy
      rcases (mem_intercalateSep (b₂ :: bs) ss hlen y).1 hy with ⟨b, hb, hyb⟩ | hyss
      · rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
        exact hgt (i + 1) (by simp at hi ⊢; omega) 0 (by simp) (by omega) y hyb
      · exact hsp'.1 y hyss
    · intro x hx y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hle 0 (by simp) 0 (by simp) le_rfl x hx
      · rcases (mem_intercalateSep (b₂ :: bs) ss hlen y).1 hy' with ⟨b, hb, hyb⟩ | hyss
        · rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
          exact hbb 0 (i + 1) (by simp) (by simp at hi ⊢; omega) (by omega) x hx y hyb
        · rcases List.getElem_of_mem hyss with ⟨j, hj, rfl⟩
          exact hle 0 (by simp) (j + 1) (by simp at hj ⊢; omega) (by omega) x hx

/-- Positions of `#` in `u : List InnsqAlpha`, in strictly increasing order. -/
private def hashPositions : (u : List InnsqAlpha) → List (Fin u.length)
  | [] => []
  | .hash :: ws => 0 :: (hashPositions ws).map Fin.succ
  | .a :: ws => (hashPositions ws).map Fin.succ
  | .b :: ws => (hashPositions ws).map Fin.succ

/-- Blocks of non-`#` positions in `u`, mirroring `splitHash u`. -/
private def splitHashIdx : (u : List InnsqAlpha) → List (List (Fin u.length))
  | [] => [ [] ]
  | .hash :: ws => [] :: (splitHashIdx ws).map (List.map Fin.succ)
  | .a :: ws =>
    match splitHashIdx ws with
    | [] => [ [0] ]
    | b :: bs => (0 :: b.map Fin.succ) :: bs.map (List.map Fin.succ)
  | .b :: ws =>
    match splitHashIdx ws with
    | [] => [ [0] ]
    | b :: bs => (0 :: b.map Fin.succ) :: bs.map (List.map Fin.succ)

private theorem splitHashIdx_ne_nil (u : List InnsqAlpha) : splitHashIdx u ≠ [] := by
  induction u with
  | nil => simp [splitHashIdx]
  | cons c ws ih =>
    cases c with
    | hash => simp [splitHashIdx]
    | a =>
      cases h : splitHashIdx ws with
      | nil => exact absurd h ih
      | cons b bs => simp [splitHashIdx, h]
    | b =>
      cases h : splitHashIdx ws with
      | nil => exact absurd h ih
      | cons b bs => simp [splitHashIdx, h]

private theorem hashPositions_length (u : List InnsqAlpha) :
    (hashPositions u).length = u.count .hash := by
  induction u with
  | nil => rfl
  | cons c ws ih =>
    cases c <;> simp [hashPositions, ih]

private theorem splitHashIdx_length (u : List InnsqAlpha) :
    (splitHashIdx u).length = (hashPositions u).length + 1 := by
  induction u with
  | nil => rfl
  | cons c ws ih =>
    cases c with
    | hash => simp [splitHashIdx, hashPositions, ih]
    | a =>
      cases h : splitHashIdx ws with
      | nil => exact absurd h (splitHashIdx_ne_nil ws)
      | cons b bs => simp [splitHashIdx, hashPositions, h] at ih ⊢; omega
    | b =>
      cases h : splitHashIdx ws with
      | nil => exact absurd h (splitHashIdx_ne_nil ws)
      | cons b bs => simp [splitHashIdx, hashPositions, h] at ih ⊢; omega

private theorem splitHashIdx_map_getElem (u : List InnsqAlpha) :
    (splitHashIdx u).map (List.map fun i : Fin u.length => u[i]) = splitHash u := by
  induction u with
  | nil => rfl
  | cons c ws ih =>
    cases c with
    | hash =>
      simp only [splitHashIdx, splitHash_cons_hash, List.map_cons, List.map_nil, List.map_map]
      congr 1
      rw [← ih]
      refine List.map_congr_left fun b _ => ?_
      simp [List.map_map, Function.comp_def]
    | a =>
      cases h : splitHashIdx ws with
      | nil => exact absurd h (splitHashIdx_ne_nil ws)
      | cons b bs =>
        have hsp : splitHash ws = b.map (fun i => ws[i]) :: bs.map (List.map fun i => ws[i]) := by
          rw [← ih, h]; rfl
        simp only [splitHashIdx, splitHash_cons_a, h, hsp, List.map_cons, List.map_map,
          Function.comp_def]
        rfl
    | b =>
      cases h : splitHashIdx ws with
      | nil => exact absurd h (splitHashIdx_ne_nil ws)
      | cons b bs =>
        have hsp : splitHash ws = b.map (fun i => ws[i]) :: bs.map (List.map fun i => ws[i]) := by
          rw [← ih, h]; rfl
        simp only [splitHashIdx, splitHash_cons_b, h, hsp, List.map_cons, List.map_map,
          Function.comp_def]
        rfl

private theorem mem_hashPositions_iff (u : List InnsqAlpha) (i : Fin u.length) :
    i ∈ hashPositions u ↔ u[i] = .hash := by
  induction u with
  | nil => exact Fin.elim0 i
  | cons c ws ih =>
    cases c with
    | hash =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hashPositions]
      · simp only [hashPositions, List.mem_cons, Fin.succ_ne_zero, false_or, List.mem_map,
          Fin.succ_inj, exists_eq_right]
        exact ih j
    | a =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hashPositions]
      · simp only [hashPositions, List.mem_map, Fin.succ_inj, exists_eq_right]
        exact ih j
    | b =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hashPositions]
      · simp only [hashPositions, List.mem_map, Fin.succ_inj, exists_eq_right]
        exact ih j

private theorem hashPositions_pairwise_lt (u : List InnsqAlpha) :
    (hashPositions u).Pairwise (· < ·) := by
  induction u with
  | nil => exact .nil
  | cons c ws ih =>
    cases c with
    | hash =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_,
        List.pairwise_map.2 (ih.imp fun h => Fin.succ_lt_succ_iff.2 h)⟩
      rcases List.mem_map.1 hy with ⟨j, _, rfl⟩
      exact Fin.succ_pos j
    | a => exact List.pairwise_map.2 (ih.imp fun h => Fin.succ_lt_succ_iff.2 h)
    | b => exact List.pairwise_map.2 (ih.imp fun h => Fin.succ_lt_succ_iff.2 h)

private theorem splitHashIdx_cons_nonHash {c : InnsqAlpha} (hc : c ≠ .hash) (ws : List InnsqAlpha) :
    splitHashIdx (c :: ws) =
      match splitHashIdx ws with
      | [] => [ [0] ]
      | blk :: blks => (0 :: blk.map Fin.succ) :: blks.map (List.map Fin.succ) := by
  cases c with
  | hash => exact absurd rfl hc
  | a => rfl
  | b => rfl

private theorem hashPositions_cons_nonHash {c : InnsqAlpha} (hc : c ≠ .hash)
    (ws : List InnsqAlpha) :
    hashPositions (c :: ws) = (hashPositions ws).map Fin.succ := by
  cases c with
  | hash => exact absurd rfl hc
  | a => rfl
  | b => rfl

private theorem splitHashIdx_props (u : List InnsqAlpha) :
    (∀ blk ∈ splitHashIdx u, blk.Pairwise (· < ·)) ∧
    (∀ i : Fin u.length, u[i] ≠ .hash → ∃ blk ∈ splitHashIdx u, i ∈ blk) ∧
    (∀ blk ∈ splitHashIdx u, ∀ i ∈ blk, u[i] ≠ .hash) ∧
    (∀ (k : ℕ) (hk : k < (splitHashIdx u).length) (j : ℕ) (hj : j < (hashPositions u).length),
      k ≤ j → ∀ i ∈ (splitHashIdx u)[k], i < (hashPositions u)[j]) ∧
    (∀ (k : ℕ) (hk : k < (splitHashIdx u).length) (j : ℕ) (hj : j < (hashPositions u).length),
      j < k → ∀ i ∈ (splitHashIdx u)[k], (hashPositions u)[j] < i) ∧
    (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < (splitHashIdx u).length) (hk₂ : k₂ < (splitHashIdx u).length),
      k₁ < k₂ → ∀ i₁ ∈ (splitHashIdx u)[k₁], ∀ i₂ ∈ (splitHashIdx u)[k₂], i₁ < i₂) ∧
    (∀ blk ∈ splitHashIdx u, ∀ (hblk : blk ≠ []),
      ∀ i ∈ blk, IsBlockStart u (blk.head hblk) i) := by
  induction u with
  | nil =>
    refine ⟨by simp [splitHashIdx], fun i => Fin.elim0 i, by simp [splitHashIdx],
      fun _ _ j hj => by simp [hashPositions] at hj,
      fun _ _ j hj => by simp [hashPositions] at hj,
      fun k₁ k₂ hk₁ hk₂ hlt => by simp [splitHashIdx] at hk₁ hk₂; omega,
      fun blk hblk hne => by
        simp only [splitHashIdx, List.mem_singleton] at hblk
        exact absurd hblk hne⟩
  | cons c ws ih =>
    rcases ih with ⟨hbpw, hcov, hnonh, hle_h, hgt_h, hbb, hstart⟩
    have hsucc_bs : ∀ (ch : InnsqAlpha) (s x : Fin ws.length),
        IsBlockStart ws s x → (s.1 = 0 → ch = .hash) →
        IsBlockStart (ch :: ws) s.succ x.succ := by
      intro ch s x hs hch
      refine ⟨Fin.succ_le_succ_iff.2 hs.1, hs.2.1, fun z hz1 hz2 => ?_, fun z hz => ?_⟩
      · refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun j hj1 hj2 => ?_) z hz1 hz2
        exact hs.2.2.1 j (Fin.succ_lt_succ_iff.1 hj1) (Fin.succ_lt_succ_iff.1 hj2)
      · refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) z hz
        · exact hch (by simp at h0; omega)
        · exact hs.2.2.2 j (by simp at hj; omega)
    by_cases hch : c = .hash
    · subst hch
      have hsp_eq : splitHashIdx (.hash :: ws) = [] :: (splitHashIdx ws).map (List.map Fin.succ) :=
        rfl
      have hhp_eq : hashPositions (.hash :: ws) = 0 :: (hashPositions ws).map Fin.succ := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro blk hblk
        rw [hsp_eq] at hblk
        rcases List.mem_cons.1 hblk with rfl | hblk'
        · exact .nil
        · rcases List.mem_map.1 hblk' with ⟨blk', hmem, rfl⟩
          exact List.pairwise_map.2 ((hbpw blk' hmem).imp fun h => Fin.succ_lt_succ_iff.2 h)
      · intro i hi
        refine Fin.cases (fun h0 => absurd rfl h0) (fun j hj => ?_) i hi
        rcases hcov j hj with ⟨blk, hblk, hjb⟩
        exact ⟨blk.map Fin.succ, hsp_eq ▸ List.mem_cons_of_mem _ (List.mem_map.2 ⟨blk, hblk, rfl⟩),
          List.mem_map.2 ⟨j, hjb, rfl⟩⟩
      · intro blk hblk i hi
        rw [hsp_eq] at hblk
        rcases List.mem_cons.1 hblk with rfl | hblk'
        · simp at hi
        · rcases List.mem_map.1 hblk' with ⟨blk', hmem, rfl⟩
          rcases List.mem_map.1 hi with ⟨j, hj, rfl⟩
          exact hnonh blk' hmem j hj
      · intro k hk j hj hkj i hi
        cases k with
        | zero =>
          simp only [hsp_eq, List.getElem_cons_zero, List.not_mem_nil] at hi
        | succ k =>
          cases j with
          | zero => omega
          | succ j =>
            simp only [hsp_eq, List.getElem_cons_succ, List.getElem_map, List.mem_map] at hi
            rcases hi with ⟨x, hx, rfl⟩
            simp only [hhp_eq, List.getElem_cons_succ, List.getElem_map]
            exact Fin.succ_lt_succ_iff.2 (hle_h k (by rw [hsp_eq] at hk; simp at hk; omega) j
              (by rw [hhp_eq] at hj; simp at hj; omega) (by omega) x hx)
      · intro k hk j hj hjk i hi
        cases k with
        | zero => omega
        | succ k =>
          simp only [hsp_eq, List.getElem_cons_succ, List.getElem_map, List.mem_map] at hi
          rcases hi with ⟨x, hx, rfl⟩
          cases j with
          | zero => simp [hhp_eq]
          | succ j =>
            simp only [hhp_eq, List.getElem_cons_succ, List.getElem_map]
            exact Fin.succ_lt_succ_iff.2 (hgt_h k (by rw [hsp_eq] at hk; simp at hk; omega) j
              (by rw [hhp_eq] at hj; simp at hj; omega) (by omega) x hx)
      · intro k₁ k₂ hk₁ hk₂ hlt i₁ hi₁ i₂ hi₂
        cases k₁ with
        | zero => simp only [hsp_eq, List.getElem_cons_zero, List.not_mem_nil] at hi₁
        | succ k₁ =>
          cases k₂ with
          | zero => omega
          | succ k₂ =>
            simp only [hsp_eq, List.getElem_cons_succ, List.getElem_map,
              List.mem_map] at hi₁ hi₂
            rcases hi₁ with ⟨x₁, hx₁, rfl⟩
            rcases hi₂ with ⟨x₂, hx₂, rfl⟩
            exact Fin.succ_lt_succ_iff.2 (hbb k₁ k₂ (by rw [hsp_eq] at hk₁; simp at hk₁; omega)
              (by rw [hsp_eq] at hk₂; simp at hk₂; omega) (by omega) x₁ hx₁ x₂ hx₂)
      · intro blk hblk hne i hi
        rw [hsp_eq] at hblk
        rcases List.mem_cons.1 hblk with rfl | hblk'
        · exact absurd rfl hne
        · rcases List.mem_map.1 hblk' with ⟨blk', hmem, rfl⟩
          have hne' : blk' ≠ [] := by intro h; subst h; exact hne rfl
          rcases List.mem_map.1 hi with ⟨x, hx, rfl⟩
          rw [List.head_map]
          exact hsucc_bs .hash (blk'.head hne') x (hstart blk' hmem hne' x hx) (fun _ => rfl)
    · cases hsp : splitHashIdx ws with
      | nil => exact absurd hsp (splitHashIdx_ne_nil ws)
      | cons blk₀ blks =>
        have hsp_eq : splitHashIdx (c :: ws) =
            (0 :: blk₀.map Fin.succ) :: blks.map (List.map Fin.succ) := by
          rw [splitHashIdx_cons_nonHash hch, hsp]
        have hhp_eq : hashPositions (c :: ws) = (hashPositions ws).map Fin.succ :=
          hashPositions_cons_nonHash hch ws
        have hblk₀_mem : blk₀ ∈ splitHashIdx ws := hsp ▸ List.mem_cons_self
        have hblks_mem : ∀ blk ∈ blks, blk ∈ splitHashIdx ws :=
          fun blk hblk => hsp ▸ List.mem_cons_of_mem _ hblk
        have hstart_head0 : ∀ x ∈ blk₀, IsBlockStart (c :: ws) 0 x.succ := by
          intro x hx
          have hb0_zero : ∀ z : Fin ws.length, z < x → ws[z] ≠ .hash := by
            intro z hz hzh
            rcases List.getElem_of_mem ((mem_hashPositions_iff ws z).2 hzh) with ⟨j, hj, hjz⟩
            have hlt_x := hle_h 0 (by simp [hsp]) j hj (Nat.zero_le j) x (by simp [hsp, hx])
            rw [hjz] at hlt_x
            exact lt_asymm hz hlt_x
          refine ⟨Fin.zero_le _, by simpa using hch, fun z hz1 hz2 => ?_, fun z hz => by simp at hz⟩
          refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun j _ hj2 => ?_) z hz1 hz2
          exact hb0_zero j (Fin.succ_lt_succ_iff.1 hj2)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro blk hblk
          rw [hsp_eq] at hblk
          rcases List.mem_cons.1 hblk with rfl | hblk'
          · refine List.pairwise_cons.2 ⟨fun y hy => ?_,
              List.pairwise_map.2 ((hbpw blk₀ hblk₀_mem).imp fun h => Fin.succ_lt_succ_iff.2 h)⟩
            rcases List.mem_map.1 hy with ⟨j, _, rfl⟩
            exact Fin.succ_pos j
          · rcases List.mem_map.1 hblk' with ⟨blk', hmem, rfl⟩
            exact List.pairwise_map.2
              ((hbpw blk' (hblks_mem blk' hmem)).imp fun h => Fin.succ_lt_succ_iff.2 h)
        · intro i hi
          refine Fin.cases ?_ (fun j hj => ?_) i hi
          · intro _
            exact ⟨0 :: blk₀.map Fin.succ, hsp_eq ▸ List.mem_cons_self, List.mem_cons_self⟩
          · rcases hcov j hj with ⟨blk, hblk, hjb⟩
            rw [hsp] at hblk
            rcases List.mem_cons.1 hblk with heq | hblk'
            · subst heq
              exact ⟨0 :: blk.map Fin.succ, hsp_eq ▸ List.mem_cons_self,
                List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, hjb, rfl⟩)⟩
            · exact ⟨blk.map Fin.succ,
                hsp_eq ▸ List.mem_cons_of_mem _ (List.mem_map.2 ⟨blk, hblk', rfl⟩),
                List.mem_map.2 ⟨j, hjb, rfl⟩⟩
        · intro blk hblk i hi
          rw [hsp_eq] at hblk
          rcases List.mem_cons.1 hblk with rfl | hblk'
          · rcases List.mem_cons.1 hi with rfl | hi'
            · simpa using hch
            · rcases List.mem_map.1 hi' with ⟨x, hx, rfl⟩
              exact hnonh blk₀ hblk₀_mem x hx
          · rcases List.mem_map.1 hblk' with ⟨blk', hmem, rfl⟩
            rcases List.mem_map.1 hi with ⟨x, hx, rfl⟩
            exact hnonh blk' (hblks_mem blk' hmem) x hx
        · intro k hk j hj hkj i hi
          simp only [hhp_eq, List.getElem_map]
          cases k with
          | zero =>
            simp only [hsp_eq, List.getElem_cons_zero, List.mem_cons, List.mem_map] at hi
            rcases hi with rfl | ⟨x, hx, rfl⟩
            · exact Fin.succ_pos _
            · exact Fin.succ_lt_succ_iff.2 (hle_h 0 (by simp [hsp]) j
                (by rw [hhp_eq] at hj; simpa using hj) (Nat.zero_le j) x (by simp [hsp, hx]))
          | succ k =>
            simp only [hsp_eq, List.getElem_cons_succ, List.getElem_map, List.mem_map] at hi
            rcases hi with ⟨x, hx, rfl⟩
            exact Fin.succ_lt_succ_iff.2 (hle_h (k + 1)
              (by rw [hsp_eq] at hk; simp at hk; simp [hsp]; omega) j
              (by rw [hhp_eq] at hj; simpa using hj) hkj x (by simp [hsp, hx]))
        · intro k hk j hj hjk i hi
          simp only [hhp_eq, List.getElem_map]
          cases k with
          | zero => omega
          | succ k =>
            simp only [hsp_eq, List.getElem_cons_succ, List.getElem_map, List.mem_map] at hi
            rcases hi with ⟨x, hx, rfl⟩
            exact Fin.succ_lt_succ_iff.2 (hgt_h (k + 1)
              (by rw [hsp_eq] at hk; simp at hk; simp [hsp]; omega) j
              (by rw [hhp_eq] at hj; simpa using hj) hjk x (by simp [hsp, hx]))
        · intro k₁ k₂ hk₁ hk₂ hlt i₁ hi₁ i₂ hi₂
          cases k₂ with
          | zero => omega
          | succ k₂ =>
            simp only [hsp_eq, List.getElem_cons_succ, List.getElem_map, List.mem_map] at hi₂
            rcases hi₂ with ⟨x₂, hx₂, rfl⟩
            cases k₁ with
            | zero =>
              simp only [hsp_eq, List.getElem_cons_zero, List.mem_cons, List.mem_map] at hi₁
              rcases hi₁ with rfl | ⟨x₁, hx₁, rfl⟩
              · exact Fin.succ_pos _
              · exact Fin.succ_lt_succ_iff.2 (hbb 0 (k₂ + 1) (by simp [hsp])
                  (by rw [hsp_eq] at hk₂; simp at hk₂; simp [hsp]; omega) (by omega)
                  x₁ (by simp [hsp, hx₁]) x₂ (by simp [hsp, hx₂]))
            | succ k₁ =>
              simp only [hsp_eq, List.getElem_cons_succ, List.getElem_map, List.mem_map] at hi₁
              rcases hi₁ with ⟨x₁, hx₁, rfl⟩
              exact Fin.succ_lt_succ_iff.2 (hbb (k₁ + 1) (k₂ + 1)
                (by rw [hsp_eq] at hk₁; simp at hk₁; simp [hsp]; omega)
                (by rw [hsp_eq] at hk₂; simp at hk₂; simp [hsp]; omega) hlt
                x₁ (by simp [hsp, hx₁]) x₂ (by simp [hsp, hx₂]))
        · intro blk hblk hne i hi
          rw [hsp_eq] at hblk
          rcases List.mem_cons.1 hblk with rfl | hblk'
          · rcases List.mem_cons.1 hi with rfl | hi'
            · exact ⟨le_rfl, by simpa using hch,
                fun z h1 h2 => absurd h1 (not_lt.2 (le_of_lt h2)), fun z hz => by simp at hz⟩
            · rcases List.mem_map.1 hi' with ⟨x, hx, rfl⟩
              exact hstart_head0 x hx
          · rcases List.mem_map.1 hblk' with ⟨blk', hmem, rfl⟩
            have hne' : blk' ≠ [] := by intro h; subst h; exact hne rfl
            rcases List.mem_map.1 hi with ⟨x, hx, rfl⟩
            rw [List.head_map]
            have hhead_gt0 : (blk'.head hne').1 ≠ 0 := by
              intro hz0
              rcases List.getElem_of_mem hmem with ⟨k, hk, hbk⟩
              have hlen_h := splitHashIdx_length ws
              have h0_lt : 0 < (hashPositions ws).length := by
                rw [hsp] at hlen_h; simp at hlen_h; omega
              have hgt := hgt_h (k + 1) (by simp [hsp]; omega) 0 h0_lt (by omega)
                (blk'.head hne') (by simp [hsp, hbk, List.head_mem hne'])
              have : (hashPositions ws)[0].1 < (blk'.head hne').1 := hgt
              omega
            exact hsucc_bs c (blk'.head hne') x (hstart blk' (hblks_mem blk' hmem) hne' x hx)
              (fun h0 => absurd h0 hhead_gt0)

private theorem innsqInterp_relLetter_iff (u : List InnsqAlpha) (c : InnsqAlpha)
    (p : Fin u.length × Fin u.length) :
    innsqInterp.relLetter u c p ↔
      match c with
      | .a => u[p.1] = .a ∧ u[p.2] = .hash
      | .b => u[p.1] = .b ∧ u[p.2] = .hash
      | .hash => u[p.1] = .hash ∧ ∀ y : Fin u.length, y ≤ p.2 := by
  rw [innsqInterp.relLetter_iff]
  cases c <;> simp [innsqInterp, wfSat_iff_wfEval]

private theorem innsqInterp_relLe_iff (u : List InnsqAlpha)
    (p q : Fin u.length × Fin u.length) :
    innsqInterp.relLe u p q ↔
      ((u[p.1] = .hash ∨ u[q.1] = .hash) ∧ p.1 ≤ q.1) ∨
      (u[p.1] ≠ .hash ∧ u[q.1] ≠ .hash ∧
        ∃ x₃ y₃ : Fin u.length,
          IsBlockStart u x₃ p.1 ∧ IsBlockStart u y₃ q.1 ∧
          (x₃ < y₃ ∨ (x₃ = y₃ ∧ (p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1))))) := by
  have hs2 : ∀ a b : Fin u.length,
      (Fin.snoc (α := fun _ => Fin u.length)
        (Fin.snoc (α := fun _ => Fin u.length) Fin.elim0 a) b) 0 = a ∧
      (Fin.snoc (α := fun _ => Fin u.length)
        (Fin.snoc (α := fun _ => Fin u.length) Fin.elim0 a) b) 1 = b := by
    intro a b; exact ⟨by simp [Fin.snoc], by simp [Fin.snoc]⟩
  rw [innsqInterp.relLe_iff]
  simp only [innsqInterp, wfSat_iff_wfEval, wfEval_sup, wfEval_inf, wfEval_not, wfEval_wfLetter,
    wfEval_wfLe, wfEval_ex, wfEval_wfInnsqBlockStart, wfEval_wfLex3, wfTermEval_wfVar,
    wfTermEval_wfBVar, TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
    TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
  refine or_congr_right ?_
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun x₃ => exists_congr fun y₃ => ?_
  have h2 := hs2 x₃ y₃
  simp only [h2.1, h2.2]
  exact and_assoc

/-- Example `exa:innsq-interp` (`main.tex:842-882`): `innsqInterp` computes `innsq` on all
words. -/
theorem innsqInterp_eval : innsqInterp.eval = innsq := by
  funext u
  by_cases hcnt : u.count .hash = 0
  · have hno_hash : ∀ i : Fin u.length, u[i] ≠ .hash := by
      intro i hi
      have hmem : InnsqAlpha.hash ∈ u := hi ▸ List.getElem_mem i.2
      have hpos : 0 < u.count .hash := List.count_pos_iff.2 hmem
      omega
    have hdom_empty : ∀ p : Fin u.length × Fin u.length, p ∉ innsqInterp.dom u := by
      intro p hp
      rcases (innsqInterp.mem_dom_iff u p).1 hp with ⟨c, hc⟩
      rw [innsqInterp_relLetter_iff] at hc
      cases c with
      | a => exact hno_hash p.2 hc.2
      | b => exact hno_hash p.2 hc.2
      | hash => exact hno_hash p.1 hc.1
    have hrep : innsqInterp.Represents u [] := by
      rw [innsqInterp.represents_iff]
      refine ⟨{
        toFun := fun p => absurd p.2 (hdom_empty p.1)
        invFun := fun i => Fin.elim0 i
        left_inv := fun p => absurd p.2 (hdom_empty p.1)
        right_inv := fun i => Fin.elim0 i },
        fun p => absurd p.2 (hdom_empty p.1), fun p => absurd p.2 (hdom_empty p.1)⟩
    rw [innsqInterp.eval_eq_of_represents hrep]
    have hlen1 : (splitHash u).length = 1 := by
      have h := splitHashIdx_length u
      rw [hashPositions_length, hcnt] at h
      rw [← splitHashIdx_map_getElem u, List.length_map, h]
    cases hsp : splitHash u with
    | nil => simp [hsp] at hlen1
    | cons b bs =>
      have hbs : bs = [] := by
        cases bs with | nil => rfl | cons _ _ => simp [hsp] at hlen1
      subst hbs
      simp [innsq_eq, hcnt, hsp]
  · have hu_pos : 0 < u.length := by
      cases u with | nil => simp at hcnt | cons _ _ => simp
    let uLast : Fin u.length := ⟨u.length - 1, by omega⟩
    have huLast_iff : ∀ y : Fin u.length, (∀ z : Fin u.length, z ≤ y) ↔ y = uLast := by
      intro y
      constructor
      · intro h
        have hy : y.1 < u.length := y.2
        have hle := h uLast
        change u.length - 1 ≤ y.1 at hle
        exact Fin.ext (by dsimp only [uLast]; omega)
      · rintro rfl z
        have hz : z.1 < u.length := z.2
        change z.1 ≤ u.length - 1; omega
    let hs := hashPositions u
    let bs := splitHashIdx u
    have hprops := splitHashIdx_props u
    rcases hprops with ⟨hbpw, hcov, hnonh, hle_h, hgt_h, hbb, hstart⟩
    let mkBlk (b : List (Fin u.length)) : List ((Fin u.length × Fin u.length) × InnsqAlpha) :=
      hs.flatMap fun h => b.map fun i => ((i, h), u[i])
    let blocks : List (List ((Fin u.length × Fin u.length) × InnsqAlpha)) := bs.map mkBlk
    let seps : List ((Fin u.length × Fin u.length) × InnsqAlpha) :=
      hs.map fun h => ((h, uLast), .hash)
    have hblen : blocks.length = seps.length + 1 := by
      simp [blocks, seps, bs, hs, splitHashIdx_length]
    let entries := intercalateSep blocks seps
    have hmap_snd : entries.map Prod.snd = innsq u := by
      have h1 := map_intercalateSep Prod.snd InnsqAlpha.hash blocks seps hblen (by
        intro s hs'; simp only [seps, List.mem_map] at hs'; rcases hs' with ⟨_, _, rfl⟩; rfl)
      rw [h1, innsq_eq]
      congr 1
      rw [← splitHashIdx_map_getElem u, List.map_map, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      dsimp only [Function.comp_def, mkBlk]
      rw [List.map_flatMap]
      have hconst : (hs.map fun _ => b.map fun i => u[i]) =
          List.replicate (u.count .hash) (b.map fun i => u[i]) := by
        rw [List.map_const', hashPositions_length]
      rw [List.flatMap_def]
      have hmap_eq : (hs.map fun h => (b.map fun i => ((i, h), u[i])).map Prod.snd) =
          hs.map fun _ => b.map fun i => u[i] := by
        refine List.map_congr_left fun h _ => ?_
        simp [List.map_map, Function.comp_def]
      rw [hmap_eq, hconst]
    have hentry_letter : ∀ q ∈ entries, ∀ c : InnsqAlpha,
        innsqInterp.relLetter u c q.1 ↔ q.2 = c := by
      intro q hq c
      rw [innsqInterp_relLetter_iff]
      rcases (mem_intercalateSep blocks seps hblen q).1 hq with ⟨blk, hblk, hqblk⟩ | hqs
      · rcases List.mem_map.1 hblk with ⟨b, hb, rfl⟩
        rcases List.mem_flatMap.1 hqblk with ⟨h, hh, hqi⟩
        rcases List.mem_map.1 hqi with ⟨i, hi, rfl⟩
        have hh_eq : u[h] = .hash := (mem_hashPositions_iff u h).1 hh
        have hi_ne : u[i] ≠ .hash := hnonh b hb i hi
        cases c with
        | a => simp [hh_eq]
        | b => simp [hh_eq]
        | hash => exact ⟨fun h' => absurd h'.1 hi_ne, fun h' => absurd h' hi_ne⟩
      · rcases List.mem_map.1 hqs with ⟨h, hh, rfl⟩
        have hh_eq : u[h] = .hash := (mem_hashPositions_iff u h).1 hh
        cases c with
        | a => simp [hh_eq]
        | b => simp [hh_eq]
        | hash => simp [hh_eq, huLast_iff]
    have hcomplete : ∀ p ∈ innsqInterp.dom u, ∃ q ∈ entries, q.1 = p := by
      intro p hp
      rcases (innsqInterp.mem_dom_iff u p).1 hp with ⟨c, hc⟩
      rw [innsqInterp_relLetter_iff] at hc
      cases c with
      | a =>
        have hi_ne : u[p.1] ≠ .hash := by rw [hc.1]; simp
        rcases hcov p.1 hi_ne with ⟨b, hb, hib⟩
        have hh : p.2 ∈ hs := (mem_hashPositions_iff u p.2).2 hc.2
        refine ⟨(p, u[p.1]), (mem_intercalateSep blocks seps hblen _).2 (Or.inl ⟨mkBlk b,
          List.mem_map.2 ⟨b, hb, rfl⟩, List.mem_flatMap.2 ⟨p.2, hh,
            List.mem_map.2 ⟨p.1, hib, rfl⟩⟩⟩), rfl⟩
      | b =>
        have hi_ne : u[p.1] ≠ .hash := by rw [hc.1]; simp
        rcases hcov p.1 hi_ne with ⟨b, hb, hib⟩
        have hh : p.2 ∈ hs := (mem_hashPositions_iff u p.2).2 hc.2
        refine ⟨(p, u[p.1]), (mem_intercalateSep blocks seps hblen _).2 (Or.inl ⟨mkBlk b,
          List.mem_map.2 ⟨b, hb, rfl⟩, List.mem_flatMap.2 ⟨p.2, hh,
            List.mem_map.2 ⟨p.1, hib, rfl⟩⟩⟩), rfl⟩
      | hash =>
        have hh : p.1 ∈ hs := (mem_hashPositions_iff u p.1).2 hc.1
        have hp2 : p.2 = uLast := (huLast_iff p.2).1 hc.2
        refine ⟨((p.1, uLast), .hash), (mem_intercalateSep blocks seps hblen _).2
          (Or.inr (List.mem_map.2 ⟨p.1, hh, rfl⟩)), Prod.ext rfl hp2.symm⟩
    let strictInnsq (p q : Fin u.length × Fin u.length) : Prop :=
      innsqInterp.relLe u p q ∧ ¬ innsqInterp.relLe u q p
    have hstrict_nonhash : ∀ (b₁ b₂ : List (Fin u.length)) (hb₁ : b₁ ∈ bs) (hb₂ : b₂ ∈ bs)
        (hne₁ : b₁ ≠ []) (hne₂ : b₂ ≠ [])
        (i₁ i₂ h₁ h₂ : Fin u.length), i₁ ∈ b₁ → i₂ ∈ b₂ →
        (b₁.head hne₁ < b₂.head hne₂ ∨
          (b₁.head hne₁ = b₂.head hne₂ ∧ (h₁ < h₂ ∨ (h₁ = h₂ ∧ i₁ < i₂)))) →
        strictInnsq (i₁, h₁) (i₂, h₂) := by
      intro b₁ b₂ hb₁ hb₂ hne₁ hne₂ i₁ i₂ h₁ h₂ hi₁ hi₂ hlex
      have hni₁ : u[i₁] ≠ .hash := hnonh b₁ hb₁ i₁ hi₁
      have hni₂ : u[i₂] ≠ .hash := hnonh b₂ hb₂ i₂ hi₂
      have hs₁ : IsBlockStart u (b₁.head hne₁) i₁ := hstart b₁ hb₁ hne₁ i₁ hi₁
      have hs₂ : IsBlockStart u (b₂.head hne₂) i₂ := hstart b₂ hb₂ hne₂ i₂ hi₂
      refine ⟨?_, ?_⟩
      · rw [innsqInterp_relLe_iff]
        refine Or.inr ⟨hni₁, hni₂, b₁.head hne₁, b₂.head hne₂, hs₁, hs₂, ?_⟩
        rcases hlex with h | ⟨heq, h | ⟨heqh, hlti⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨heq, Or.inl h⟩
        · exact Or.inr ⟨heq, Or.inr ⟨heqh, le_of_lt hlti⟩⟩
      · rw [innsqInterp_relLe_iff]
        rintro (⟨h1 | h2, _⟩ | ⟨_, _, x₃, y₃, hx₃, hy₃, hrev⟩)
        · exact hni₂ h1
        · exact hni₁ h2
        · have hx : x₃ = b₂.head hne₂ := isBlockStart_unique hx₃ hs₂
          have hy : y₃ = b₁.head hne₁ := isBlockStart_unique hy₃ hs₁
          subst hx; subst hy
          rcases hlex with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
          · rcases hrev with h' | ⟨h', _⟩
            · exact lt_asymm h1 h'
            · rw [h'] at h1; exact lt_irrefl _ h1
          · rcases hrev with h' | ⟨_, h2' | ⟨h2', _⟩⟩
            · rw [h1] at h'; exact lt_irrefl _ h'
            · exact lt_asymm h2 h2'
            · dsimp only at h2'; rw [← h2'] at h2; exact lt_irrefl _ h2
          · rcases hrev with h' | ⟨_, h2' | ⟨_, h3'⟩⟩
            · rw [h1] at h'; exact lt_irrefl _ h'
            · dsimp only at h2'; rw [h2] at h2'; exact lt_irrefl _ h2'
            · exact absurd h3 (not_lt.2 h3')
    have hentries_pw : entries.Pairwise (fun a b => strictInnsq a.1 b.1) := by
      refine pairwise_intercalateSep blocks seps hblen ?_ ?_ ?_ ?_ ?_
      · intro blk hblk
        rcases List.mem_map.1 hblk with ⟨b, hb, rfl⟩
        refine List.pairwise_flatMap.2 ⟨fun h _ => ?_, ?_⟩
        · refine List.pairwise_map.2 ((hbpw b hb).imp_of_mem fun {i₁ i₂} hi₁ hi₂ hlt => ?_)
          have hne : b ≠ [] := List.ne_nil_of_mem hi₁
          exact hstrict_nonhash b b hb hb hne hne i₁ i₂ h h hi₁ hi₂
            (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩)
        · refine (hashPositions_pairwise_lt u).imp fun {h₁ h₂} hlt a ha c hc => ?_
          rcases List.mem_map.1 ha with ⟨i₁, hi₁, rfl⟩
          rcases List.mem_map.1 hc with ⟨i₂, hi₂, rfl⟩
          have hne : b ≠ [] := List.ne_nil_of_mem hi₁
          exact hstrict_nonhash b b hb hb hne hne i₁ i₂ h₁ h₂ hi₁ hi₂ (Or.inr ⟨rfl, Or.inl hlt⟩)
      · refine List.pairwise_map.2
          ((hashPositions_pairwise_lt u).imp_of_mem fun {h₁ h₂} hh₁ hh₂ hlt => ?_)
        have h1 : u[h₁] = .hash := (mem_hashPositions_iff u h₁).1 hh₁
        have h2 : u[h₂] = .hash := (mem_hashPositions_iff u h₂).1 hh₂
        refine ⟨?_, ?_⟩
        · rw [innsqInterp_relLe_iff]; exact Or.inl ⟨Or.inl h1, le_of_lt hlt⟩
        · rw [innsqInterp_relLe_iff]
          rintro (⟨_, hle⟩ | ⟨hnh, _⟩)
          · exact absurd hlt (not_lt.2 hle)
          · exact hnh h2
      · intro k hk j hj hkj x hx
        simp only [blocks, List.getElem_map, mkBlk, List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨h, _, i, hi, rfl⟩
        simp only [seps, List.getElem_map]
        have hlt := hle_h k (by simpa [blocks] using hk) j (by simpa [seps] using hj) hkj i hi
        have hhash : u[hs[j]'(by simpa [seps] using hj)] = .hash :=
          (mem_hashPositions_iff u _).1 (List.getElem_mem _)
        refine ⟨?_, ?_⟩
        · rw [innsqInterp_relLe_iff]; exact Or.inl ⟨Or.inr hhash, le_of_lt hlt⟩
        · rw [innsqInterp_relLe_iff]
          rintro (⟨_, hle⟩ | ⟨hnh, _⟩)
          · exact absurd hlt (not_lt.2 hle)
          · exact hnh hhash
      · intro k hk j hj hjk x hx
        simp only [blocks, List.getElem_map, mkBlk, List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨h, _, i, hi, rfl⟩
        simp only [seps, List.getElem_map]
        have hlt := hgt_h k (by simpa [blocks] using hk) j (by simpa [seps] using hj) hjk i hi
        have hhash : u[hs[j]'(by simpa [seps] using hj)] = .hash :=
          (mem_hashPositions_iff u _).1 (List.getElem_mem _)
        refine ⟨?_, ?_⟩
        · rw [innsqInterp_relLe_iff]; exact Or.inl ⟨Or.inl hhash, le_of_lt hlt⟩
        · rw [innsqInterp_relLe_iff]
          rintro (⟨_, hle⟩ | ⟨_, hnh, _⟩)
          · exact absurd hlt (not_lt.2 hle)
          · exact hnh hhash
      · intro k₁ k₂ hk₁ hk₂ hlt x hx y hy
        simp only [blocks, List.getElem_map, mkBlk, List.mem_flatMap, List.mem_map] at hx hy
        rcases hx with ⟨h₁, _, i₁, hi₁, rfl⟩
        rcases hy with ⟨h₂, _, i₂, hi₂, rfl⟩
        have hb₁ : bs[k₁]'(by simpa [blocks] using hk₁) ∈ bs := List.getElem_mem _
        have hb₂ : bs[k₂]'(by simpa [blocks] using hk₂) ∈ bs := List.getElem_mem _
        have hne₁ : bs[k₁]'(by simpa [blocks] using hk₁) ≠ [] := List.ne_nil_of_mem hi₁
        have hne₂ : bs[k₂]'(by simpa [blocks] using hk₂) ≠ [] := List.ne_nil_of_mem hi₂
        have hhead_lt := hbb k₁ k₂ (by simpa [blocks] using hk₁) (by simpa [blocks] using hk₂) hlt
          _ (List.head_mem hne₁) _ (List.head_mem hne₂)
        exact hstrict_nonhash _ _ hb₁ hb₂ hne₁ hne₂ i₁ i₂ h₁ h₂ hi₁ hi₂ (Or.inl hhead_lt)
    have hentry_refl : ∀ idx : Fin entries.length,
        innsqInterp.relLe u entries[idx].1 entries[idx].1 := by
      intro idx
      rw [innsqInterp_relLe_iff]
      by_cases hh : u[entries[idx].1.1] = .hash
      · exact Or.inl ⟨Or.inl hh, le_rfl⟩
      · rcases hcov entries[idx].1.1 hh with ⟨b, hb, hi⟩
        have hne : b ≠ [] := List.ne_nil_of_mem hi
        exact Or.inr ⟨hh, hh, b.head hne, b.head hne, hstart b hb hne _ hi, hstart b hb hne _ hi,
          Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
    have hle_entries : ∀ idx₁ idx₂ : Fin entries.length,
        innsqInterp.relLe u entries[idx₁].1 entries[idx₂].1 ↔ idx₁ ≤ idx₂ := by
      intro idx₁ idx₂
      rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
      · have hst := (List.pairwise_iff_getElem.1 hentries_pw) idx₁.1 idx₂.1 idx₁.2 idx₂.2 hlt
        exact ⟨fun _ => le_of_lt hlt, fun _ => hst.1⟩
      · exact ⟨fun _ => le_rfl, fun _ => hentry_refl idx₁⟩
      · have hst := (List.pairwise_iff_getElem.1 hentries_pw) idx₂.1 idx₁.1 idx₂.2 idx₁.2 hgt
        exact ⟨fun h => absurd h hst.2, fun h => absurd hgt (not_lt.2 h)⟩
    have hfirst_inj : Function.Injective fun idx : Fin entries.length => entries[idx].1 := by
      intro idx₁ idx₂ heq
      change entries[idx₁].1 = entries[idx₂].1 at heq
      have h1 : innsqInterp.relLe u entries[idx₁].1 entries[idx₂].1 := by
        rw [heq]; exact hentry_refl idx₂
      have h2 : innsqInterp.relLe u entries[idx₂].1 entries[idx₁].1 := by
        rw [heq]; exact hentry_refl idx₂
      exact le_antisymm ((hle_entries idx₁ idx₂).1 h1) ((hle_entries idx₂ idx₁).1 h2)
    have hentry_dom : ∀ idx : Fin entries.length, entries[idx].1 ∈ innsqInterp.dom u := by
      intro idx
      exact (innsqInterp.mem_dom_iff u _).2
        ⟨entries[idx].2, (hentry_letter entries[idx] (List.getElem_mem idx.2) entries[idx].2).2 rfl⟩
    let toDom (idx : Fin entries.length) : { p // p ∈ innsqInterp.dom u } :=
      ⟨entries[idx].1, hentry_dom idx⟩
    have hbij : Function.Bijective toDom := by
      refine ⟨fun i j hij => hfirst_inj (congrArg Subtype.val hij), fun p => ?_⟩
      rcases hcomplete p.1 p.2 with ⟨q, hq, hqp⟩
      rcases List.getElem_of_mem hq with ⟨k, hk, hqk⟩
      exact ⟨⟨k, hk⟩, Subtype.ext (by change entries[k].1 = p.1; rw [hqk, hqp])⟩
    let e_entries : { p // p ∈ innsqInterp.dom u } ≃ Fin entries.length :=
      (Equiv.ofBijective toDom hbij).symm
    have hlen_eq : entries.length = (innsq u).length := by
      rw [← hmap_snd, List.length_map]
    let e' : { p // p ∈ innsqInterp.dom u } ≃ Fin (innsq u).length :=
      e_entries.trans (Fin.castOrderIso hlen_eq).toEquiv
    have hrep : innsqInterp.Represents u (innsq u) := by
      rw [innsqInterp.represents_iff]
      refine ⟨e', fun p c => ?_, fun p q => ?_⟩
      · let idx := e_entries p
        have hp_eq : entries[idx].1 = p.1 :=
          congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofBijective toDom hbij) p)
        have hlet_idx := hentry_letter entries[idx] (List.getElem_mem idx.2) c
        rw [hp_eq] at hlet_idx
        have hget : (innsq u)[e' p] = entries[idx].2 := by
          have h1 : (entries.map Prod.snd)[idx.1]'(by simp) = entries[idx].2 := by simp
          simp only [e', Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply]
          convert h1 using 1
          · simp [hmap_snd, idx]
        rw [hget]
        exact hlet_idx
      · let idx₁ := e_entries p
        let idx₂ := e_entries q
        have hp_eq : entries[idx₁].1 = p.1 :=
          congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofBijective toDom hbij) p)
        have hq_eq : entries[idx₂].1 = q.1 :=
          congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofBijective toDom hbij) q)
        rw [← hp_eq, ← hq_eq, hle_entries idx₁ idx₂]
        simp [e', idx₁, idx₂]
    exact innsqInterp.eval_eq_of_represents hrep

/-- **Theorem `thm:polyblind-refutation`** (`main.tex:908-919`): There exists a syntactically
two-sorted two-dimensional first-order interpretation (over finite alphabets) whose defined
string-to-string function is not polyblind (refuting Nguyên–Pradic, Conjecture 10.1). -/
theorem polyblind_conjecture_refutation :
    ∃ (Γ Ω : Type) (_ : Fintype Γ) (_ : Fintype Ω) (I : TwoDimFOInterp Γ Ω),
      I.IsTwoSorted ∧ ∀ ℓ : ℕ, I.eval ∉ Blind ℓ :=
  ⟨InnsqAlpha, InnsqAlpha, inferInstance, inferInstance, innsqInterp, innsqInterp_isTwoSorted, by
    rw [innsqInterp_eval]; exact innsq_not_polyblind⟩

/-! ## Case-1 Source-Formula Counterexamples (`exa:innsq-interp` and `lem:engelfrieteries`) -/

/-- Literal block-start condition as printed in `main.tex:875-877` (without `¬#(x₃)`). -/
private def wfBlockStartLiteral {α : Type*} {n : ℕ}
    (x₃ x₁ : (wordLanguage InnsqAlpha).Term (α ⊕ Fin n)) :
    (wordLanguage InnsqAlpha).BoundedFormula α n :=
  wfLe x₃ x₁ ⊓
  ∀' ((wfLt (wfLiftB x₃) (wfBVar (Fin.last n)) ⊓
       wfLt (wfBVar (Fin.last n)) (wfLiftB x₁)) ⟹
      ∼ (wfLetter InnsqAlpha.hash (wfBVar (Fin.last n)))) ⊓
  ∀' (wfPred (wfBVar (Fin.last n)) (wfLiftB x₃) ⟹
      ∼ (wfLetter InnsqAlpha.a (wfBVar (Fin.last n)) ⊔
         wfLetter InnsqAlpha.b (wfBVar (Fin.last n))))

/-- Literal 2D FO interpretation as printed in `main.tex:871-879` for Example `exa:innsq-interp`. -/
def innsqInterpLiteral : TwoDimFOInterp InnsqAlpha InnsqAlpha where
  letter := innsqInterp.letter
  le :=
    (wfLetter .hash (wfVar (1, 0)) ⊓ wfLe (wfVar (0, 0)) (wfVar (1, 0))) ⊔
    ∃' ∃' (wfBlockStartLiteral (wfBVar 0) (wfVar (0, 0)) ⊓
           wfBlockStartLiteral (wfBVar 1) (wfVar (1, 0)) ⊓
           wfLex3 (wfBVar 0) (wfVar (0, 1)) (wfVar (0, 0))
                  (wfBVar 1) (wfVar (1, 1)) (wfVar (1, 0)))

/-- Public counterexample to `innsqInterpLiteral`: on the 2-letter word `u = [# , a]`, both
`(0, 1)` and `(1, 0)` lie in the domain, and `innsqInterpLiteral.relLe u` holds in both
directions (taking `x₃ = y₃ = 0` in the existential disjunct for `(1, 0) ≤ (0, 1)` and taking
`x₃ = 0, y₃ = 1` for `(0, 1) ≤ (1, 0)`), violating antisymmetry; hence `innsqInterpLiteral` does
not represent any word on `[#, a]` and evaluates to `[] ≠ [#, a] = innsq [#, a]`. -/
theorem innsqInterpLiteral_not_represents_hash_a :
    ¬ ∃ v, innsqInterpLiteral.Represents [.hash, .a] v := by
  let u : List InnsqAlpha := [.hash, .a]
  rw [innsqInterpLiteral.exists_represents_iff]
  rintro ⟨_, _, hantisym, _, _⟩
  let p : Fin u.length × Fin u.length := (⟨0, by simp [u]⟩, ⟨1, by simp [u]⟩)
  let q : Fin u.length × Fin u.length := (⟨1, by simp [u]⟩, ⟨0, by simp [u]⟩)
  have hp_dom : p ∈ innsqInterpLiteral.dom u := by
    rw [innsqInterpLiteral.mem_dom_iff]
    refine ⟨.hash, ?_⟩
    rw [innsqInterpLiteral.relLetter_iff]
    change wfSat u (innsqInterp.letter .hash) (TwoDimFOInterp.pairAssign p)
    rw [← innsqInterp.relLetter_iff, innsqInterp_relLetter_iff]
    refine ⟨rfl, fun y => ?_⟩
    have : y.1 < 2 := y.2
    change y.1 ≤ 1; omega
  have hq_dom : q ∈ innsqInterpLiteral.dom u := by
    rw [innsqInterpLiteral.mem_dom_iff]
    refine ⟨.a, ?_⟩
    rw [innsqInterpLiteral.relLetter_iff]
    change wfSat u (innsqInterp.letter .a) (TwoDimFOInterp.pairAssign q)
    rw [← innsqInterp.relLetter_iff, innsqInterp_relLetter_iff]
    exact ⟨rfl, rfl⟩
  have hblk_eval : ∀ (a b : Fin u.length) (x₃ x₁ : (wordLanguage InnsqAlpha).Term
      ((Fin 2 × Fin 2) ⊕ Fin 2)) (v : Fin 2 × Fin 2 → Fin u.length),
      wfEval u (wfBlockStartLiteral x₃ x₁) v (Fin.snoc (Fin.snoc Fin.elim0 a) b) ↔
        wfTermEval u x₃ v (Fin.snoc (Fin.snoc Fin.elim0 a) b) ≤
          wfTermEval u x₁ v (Fin.snoc (Fin.snoc Fin.elim0 a) b) ∧
        (∀ z : Fin u.length,
          wfTermEval u x₃ v (Fin.snoc (Fin.snoc Fin.elim0 a) b) < z →
          z < wfTermEval u x₁ v (Fin.snoc (Fin.snoc Fin.elim0 a) b) → u[z] ≠ .hash) ∧
        (∀ z : Fin u.length, z.1 + 1 =
          (wfTermEval u x₃ v (Fin.snoc (Fin.snoc Fin.elim0 a) b)).1 →
          ¬ (u[z] = .a ∨ u[z] = .b)) := by
    intro a b x₃ x₁ v
    simp only [wfBlockStartLiteral, wfEval_inf, wfEval_wfLe, wfEval_all, wfEval_imp, wfEval_wfLt,
      wfEval_not, wfEval_wfLetter, wfEval_wfPred, wfEval_sup, wfTermEval_wfBVar,
      wfTermEval_wfLiftB, Fin.snoc_last]
    tauto
  have hs2 : ∀ a b : Fin u.length,
      (Fin.snoc (α := fun _ => Fin u.length)
        (Fin.snoc (α := fun _ => Fin u.length) Fin.elim0 a) b) 0 = a ∧
      (Fin.snoc (α := fun _ => Fin u.length)
        (Fin.snoc (α := fun _ => Fin u.length) Fin.elim0 a) b) 1 = b := by
    intro a b; exact ⟨by simp [Fin.snoc], by simp [Fin.snoc]⟩
  have hpq : innsqInterpLiteral.relLe u p q := by
    rw [innsqInterpLiteral.relLe_iff]
    simp only [innsqInterpLiteral, wfSat_iff_wfEval, wfEval_sup, wfEval_inf, wfEval_wfLetter,
      wfEval_wfLe, wfEval_ex, wfEval_wfLex3, wfTermEval_wfVar, wfTermEval_wfBVar,
      TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
      TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
    right
    refine ⟨⟨0, by simp [u]⟩, ⟨1, by simp [u]⟩, ?_⟩
    rw [hblk_eval, hblk_eval]
    have h2 := hs2 ⟨0, by simp [u]⟩ ⟨1, by simp [u]⟩
    simp only [wfTermEval_wfBVar, wfTermEval_wfVar, h2.1, h2.2,
      TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
      TwoDimFOInterp.pairAssign_zero]
    refine ⟨⟨⟨le_rfl, fun z h1 h2 => absurd h1 (not_lt.2 (le_of_lt h2)),
        fun z hz => by omega⟩,
      ⟨le_rfl, fun z h1 h2 => absurd h1 (not_lt.2 (le_of_lt h2)),
        fun z hz => by
          have hz0 : z = ⟨0, by simp [u]⟩ := Fin.ext (show z.1 = 0 by omega)
          rw [hz0]; decide⟩⟩, Or.inl (by decide)⟩
  have hqp : innsqInterpLiteral.relLe u q p := by
    rw [innsqInterpLiteral.relLe_iff]
    simp only [innsqInterpLiteral, wfSat_iff_wfEval, wfEval_sup, wfEval_inf, wfEval_wfLetter,
      wfEval_wfLe, wfEval_ex, wfEval_wfLex3, wfTermEval_wfVar, wfTermEval_wfBVar,
      TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
      TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
    right
    refine ⟨⟨0, by simp [u]⟩, ⟨0, by simp [u]⟩, ?_⟩
    rw [hblk_eval, hblk_eval]
    have h2 := hs2 ⟨0, by simp [u]⟩ ⟨0, by simp [u]⟩
    simp only [wfTermEval_wfBVar, wfTermEval_wfVar, h2.1, h2.2,
      TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
      TwoDimFOInterp.pairAssign_zero]
    refine ⟨⟨⟨by decide, fun z h1 h2 => by
          have : 0 < z.1 := h1; have : z.1 < 1 := h2; omega,
        fun z hz => by omega⟩,
      ⟨le_rfl, fun z h1 h2 => absurd h1 (not_lt.2 (le_of_lt h2)),
        fun z hz => by omega⟩⟩, Or.inr ⟨trivial, Or.inl (by decide)⟩⟩
  have heq := hantisym p hp_dom q hq_dom hpq hqp
  have h01 : (0 : ℕ) = 1 := congrArg (fun x => x.1.1) heq
  omega

theorem innsqInterpLiteral_eval_ne_innsq :
    innsqInterpLiteral.eval [.hash, .a] ≠ innsq [.hash, .a] := by
  rw [innsqInterpLiteral.eval_eq_nil_of_not_represents innsqInterpLiteral_not_represents_hash_a]
  decide

end Papers.arxiv_2301_09234

end
