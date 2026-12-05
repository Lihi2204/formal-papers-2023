module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minki Hhan, Takashi Yamakawa, Aaram Yun,
   "Quantum Complexity for Discrete Logarithms and Related Problems", arXiv:2307.03065,
   https://arxiv.org/abs/2307.03065, DOI: https://doi.org/10.1007/978-3-031-68391-6_1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2307_03065.GGM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical GGM Lower Bounds for DL, CDH, and DDH (Theorem 1.1)

This module proves Theorem 1.1 (`thm: GGM_DL`, `main.tex:520-527`) and its quantum-local
extension (Remark 3, `remark: quantum_alg_in_GGM`, `main.tex:557-559`) of Minki Hhan, Takashi
Yamakawa, and Aaram Yun, "Quantum Complexity for Discrete Logarithms and Related Problems"
(`arXiv:2307.03065`):

- Symbolic affine linear forms `AffineForm p d` over `ZMod p`, tracking all table entries during
  a collision-free symbolic execution of a classical GGM algorithm.
- Exact root-counting bounds for nonzero affine linear forms and degree-`≤ 2` bilinear forms
  over prime fields `ZMod p`.
- Explicit non-asymptotic upper bounds for deterministic, randomized, and quantum-local
  classical-query GGM adversaries making at most `Q ≥ 1` group operation queries on any
  prime-order cyclic group `G`:
  - `dlAdvantage_le`: `Adv_DL(A) ≤ 7 * Q^2 / p` (sharply `((Q + 3).choose 2 + 1) / p`),
  - `cdhAdvantage_le`: `Adv_CDH(A) ≤ 12 * Q^2 / p` (sharply `((Q + 4).choose 2 + 2) / p`),
  - `ddhAdvantage_le`: `Adv_DDH(A) ≤ 30 * Q^2 / p` (sharply `(2 * (Q + 5).choose 2) / p`).
- Unified Theorem 1.1 (`thm_ggm_dl_cdh_ddh_lower_bound`) and its `Ω(√|G|)` query-complexity
  corollary (`thm_ggm_dl_cdh_ddh_query_lower_bound`), including the Remark 3 versions for
  adversaries with arbitrary quantum local computation.
-/

public section

namespace Papers.arxiv_2307_03065

/-! ### Formal Affine Linear Forms over `ZMod p` -/

/-- A formal affine linear form `c + ∑ i, v_i X_i` in `d` variables over `ZMod p`. -/
@[ext]
structure AffineForm (p d : ℕ) : Type where
  /-- Constant coefficient. -/
  const : ZMod p
  /-- Linear coefficient vector. -/
  lin : Fin d → ZMod p

instance {p d : ℕ} : DecidableEq (AffineForm p d) := fun f g ↦
  if h : f.const = g.const ∧ f.lin = g.lin then
    isTrue (AffineForm.ext h.1 h.2)
  else
    isFalse (fun heq ↦ h ⟨congrArg AffineForm.const heq, congrArg AffineForm.lin heq⟩)

/-- Evaluate an `AffineForm p d` at `x : Fin d → ZMod p`. -/
def AffineForm.eval {p d : ℕ} (f : AffineForm p d) (x : Fin d → ZMod p) : ZMod p :=
  f.const + ∑ i : Fin d, f.lin i * x i

/-- Zero affine form `0`. -/
def AffineForm.zero (p d : ℕ) : AffineForm p d := ⟨0, 0⟩

/-- Constant-one affine form `1`. -/
def AffineForm.one (p d : ℕ) : AffineForm p d := ⟨1, 0⟩

/-- Coordinate variable affine form `X_j`. -/
def AffineForm.var (p : ℕ) {d : ℕ} (j : Fin d) : AffineForm p d := ⟨0, Pi.single j 1⟩

/-- Pointwise addition of affine forms. -/
def AffineForm.add {p d : ℕ} (f g : AffineForm p d) : AffineForm p d :=
  ⟨f.const + g.const, fun i ↦ f.lin i + g.lin i⟩

/-- Pointwise subtraction of affine forms. -/
def AffineForm.sub {p d : ℕ} (f g : AffineForm p d) : AffineForm p d :=
  ⟨f.const - g.const, fun i ↦ f.lin i - g.lin i⟩

@[simp]
theorem AffineForm.eval_zero {p d : ℕ} (x : Fin d → ZMod p) :
    (AffineForm.zero p d).eval x = 0 := by
  simp [eval, zero]

@[simp]
theorem AffineForm.eval_one {p d : ℕ} (x : Fin d → ZMod p) :
    (AffineForm.one p d).eval x = 1 := by
  simp [eval, one]

@[simp]
theorem AffineForm.eval_var {p d : ℕ} (j : Fin d) (x : Fin d → ZMod p) :
    (AffineForm.var p j).eval x = x j := by
  classical
  simp [eval, var, Pi.single_apply]

@[simp]
theorem AffineForm.eval_add {p d : ℕ} (f g : AffineForm p d) (x : Fin d → ZMod p) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [eval, add, add_mul, Finset.sum_add_distrib]
  ring

@[simp]
theorem AffineForm.eval_sub {p d : ℕ} (f g : AffineForm p d) (x : Fin d → ZMod p) :
    (f.sub g).eval x = f.eval x - g.eval x := by
  simp only [eval, sub, sub_mul, Finset.sum_sub_distrib]
  ring

@[simp]
theorem AffineForm.sub_lin {p d : ℕ} (f g : AffineForm p d) (i : Fin d) :
    (f.sub g).lin i = f.lin i - g.lin i := by rfl

/-- Difference of evaluations of an `AffineForm` depends only on its linear part. -/
theorem AffineForm.eval_sub_eval {p d : ℕ} (f : AffineForm p d) (x y : Fin d → ZMod p) :
    f.eval y - f.eval x = ∑ j : Fin d, f.lin j * (y j - x j) := by
  simp only [eval, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Two affine forms differ iff their difference is nonzero. -/
theorem AffineForm.sub_ne_zero_iff {p d : ℕ} (f g : AffineForm p d) :
    f.sub g ≠ AffineForm.zero p d ↔ f ≠ g := by
  constructor
  · intro h hfg
    apply h
    subst hfg
    ext <;> simp [sub, zero]
  · intro h hsub
    apply h
    ext
    · have hc := congrArg AffineForm.const hsub
      exact sub_eq_zero.mp hc
    · rename_i i
      have hl := congrFun (congrArg AffineForm.lin hsub) i
      exact sub_eq_zero.mp hl

/-! ### Collision-Free Symbolic Execution of a Deterministic GGM Algorithm -/

/-- Run a deterministic GGM algorithm symbolically assuming no accidental collisions between
distinct formal affine forms: every equality query `(i, j)` is answered by formal syntactic
equality `S i = S j`. Returns `(finalOutput, finalSymTable, allCreatedForms)`. -/
def symRun {α : Type*} {p d : ℕ} :
    GGMAlg α → (ℕ → AffineForm p d) → Finset (AffineForm p d) →
      GGMOutput α × (ℕ → AffineForm p d) × Finset (AffineForm p d)
  | .done out, S, seen => (out, S, seen)
  | .groupOp b i j k next, S, seen =>
      let f := if b then (S i).sub (S j) else (S i).add (S j)
      symRun next (Function.update S k f) (insert f seen)
  | .eqQuery i j next, S, seen =>
      symRun (next (decide (S i = S j))) S seen

/-- Every form already in `seen` remains in the final form set returned by `symRun`. -/
theorem symRun_subset_seen {α : Type*} {p d : ℕ} :
    ∀ (A : GGMAlg α) (S : ℕ → AffineForm p d) (seen : Finset (AffineForm p d)),
      seen ⊆ (symRun A S seen).2.2
  | .done _, _, _ => Finset.Subset.refl _
  | .groupOp _ _ _ _ next, _, seen =>
      Finset.Subset.trans (Finset.subset_insert _ seen) (symRun_subset_seen next _ _)
  | .eqQuery i j next, S, seen =>
      symRun_subset_seen (next (decide (S i = S j))) S seen

/-- `symRun` adds at most `A.maxGroupOps` new affine forms to `seen`. -/
theorem symRun_card_le {α : Type*} {p d : ℕ} :
    ∀ (A : GGMAlg α) (S : ℕ → AffineForm p d) (seen : Finset (AffineForm p d)),
      (symRun A S seen).2.2.card ≤ seen.card + A.maxGroupOps
  | .done _, _, _ => by simp [symRun]
  | .groupOp b i j k next, S, seen => by
      let f := if b then (S i).sub (S j) else (S i).add (S j)
      simp only [symRun, GGMAlg.maxGroupOps_groupOp]
      have ih := symRun_card_le next (Function.update S k f) (insert f seen)
      have hins : (insert f seen).card ≤ seen.card + 1 := Finset.card_insert_le f seen
      dsimp only [f] at ih hins
      omega
  | .eqQuery i j next, S, seen => by
      simp only [symRun, GGMAlg.maxGroupOps_eqQuery]
      have ih := symRun_card_le (next (decide (S i = S j))) S seen
      cases h : decide (S i = S j) <;> rw [h] at ih
      · exact le_trans ih (Nat.add_le_add_left (le_max_left _ _) _)
      · exact le_trans ih (Nat.add_le_add_left (le_max_right _ _) _)

/-- Every entry of the final symbolic table produced by `symRun` belongs to the final form set. -/
theorem symRun_table_mem_seen {α : Type*} {p d : ℕ} :
    ∀ (A : GGMAlg α) (S : ℕ → AffineForm p d) (seen : Finset (AffineForm p d)),
      (∀ r, S r ∈ seen) → ∀ r, (symRun A S seen).2.1 r ∈ (symRun A S seen).2.2
  | .done _, _, _, hS, r => hS r
  | .groupOp b i j k next, S, seen, hS, r => by
      refine symRun_table_mem_seen next _ _ (fun u ↦ ?_) r
      by_cases hu : u = k
      · subst hu
        simp [Function.update]
      · rw [Function.update_of_ne hu]
        exact Finset.mem_insert_of_mem (hS u)
  | .eqQuery i j next, S, seen, hS, r =>
      symRun_table_mem_seen (next (decide (S i = S j))) S seen hS r

/-- Key simulation agreement lemma: if input `x` induces no collision between any two distinct
affine forms in `(symRun A S seen).2.2`, then executing `A` on `fun r ↦ (S r).eval x` follows the
exact same branch as `symRun A S seen` and produces `(symRun A S seen).1.eval (S_final.eval x)`. -/
theorem symRun_agree {α : Type*} {p d : ℕ} :
    ∀ (A : GGMAlg α) (S : ℕ → AffineForm p d) (seen : Finset (AffineForm p d))
      (x : Fin d → ZMod p),
      (∀ r, S r ∈ seen) →
      (∀ f ∈ (symRun A S seen).2.2, ∀ g ∈ (symRun A S seen).2.2,
        f ≠ g → f.eval x ≠ g.eval x) →
      A.run (fun r ↦ (S r).eval x) =
        (symRun A S seen).1.eval (fun r ↦ ((symRun A S seen).2.1 r).eval x)
  | .done out, S, _, x, _, _ => by simp [GGMAlg.run_done, symRun]
  | .groupOp b i j k next, S, seen, x, hS, hNoColl => by
      simp only [GGMAlg.run_groupOp, symRun]
      let f := if b then (S i).sub (S j) else (S i).add (S j)
      have hstep : ggmGroupOpStep (fun r ↦ (S r).eval x) b i j k =
          fun r ↦ (Function.update S k f r).eval x := by
        funext r
        by_cases hr : r = k
        · subst hr
          rw [ggmGroupOpStep_same]
          cases b <;> simp [Function.update, f]
        · rw [ggmGroupOpStep_ne _ _ _ _ _ _ hr]
          simp [Function.update, hr]
      rw [hstep]
      refine symRun_agree next (Function.update S k f) (insert f seen) x (fun u ↦ ?_) hNoColl
      by_cases hu : u = k
      · subst hu; simp [Function.update]
      · rw [Function.update_of_ne hu]
        exact Finset.mem_insert_of_mem (hS u)
  | .eqQuery i j next, S, seen, x, hS, hNoColl => by
      simp only [symRun]
      rw [GGMAlg.run_eqQuery]
      have hi : S i ∈ (symRun (next (decide (S i = S j))) S seen).2.2 :=
        symRun_subset_seen _ _ _ (hS i)
      have hj : S j ∈ (symRun (next (decide (S i = S j))) S seen).2.2 :=
        symRun_subset_seen _ _ _ (hS j)
      have hiff : (S i).eval x = (S j).eval x ↔ S i = S j := by
        constructor
        · intro hev
          by_contra hne
          exact hNoColl (S i) hi (S j) hj hne hev
        · intro heq
          rw [heq]
      have hdec : decide ((S i).eval x = (S j).eval x) = decide (S i = S j) := by
        simp [hiff]
      rw [hdec]
      exact symRun_agree (next (decide (S i = S j))) S seen x hS hNoColl

/-! ### Exact Root-Counting Bounds over Prime Fields `ZMod p` -/

private theorem card_affine_roots_le_one {p : ℕ} [Fact p.Prime]
    (f : AffineForm p 1) (hf : f ≠ AffineForm.zero p 1) :
    (Finset.univ.filter fun x : Fin 1 → ZMod p ↦ f.eval x = 0).card ≤ 1 := by
  by_cases hlin : f.lin 0 = 0
  · have hc : f.const ≠ 0 := by
      intro hc0
      apply hf
      ext
      · exact hc0
      · rename_i i
        fin_cases i
        exact hlin
    have hemp : Finset.univ.filter (fun x : Fin 1 → ZMod p ↦ f.eval x = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      simp [AffineForm.eval, hlin, hc]
    simp [hemp]
  · refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AffineForm.eval,
      Fin.sum_univ_one] at hx hy
    funext i
    fin_cases i
    have hdiff : f.lin 0 * (x 0 - y 0) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.mp hdiff with h0 | hxy
    · exact absurd h0 hlin
    · exact sub_eq_zero.mp hxy

private theorem card_linear2_roots_le {p : ℕ} [Fact p.Prime]
    (a b c : ZMod p) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun q : ZMod p × ZMod p ↦ a + b * q.1 + c * q.2 = 0).card ≤ p := by
  by_cases hb : b ≠ 0
  · calc (Finset.univ.filter fun q : ZMod p × ZMod p ↦ a + b * q.1 + c * q.2 = 0).card
        ≤ (Finset.univ : Finset (ZMod p)).card := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) ?_
          intro q₁ hq₁ q₂ hq₂ hsnd
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          ext
          · have hdiff : b * (q₁.1 - q₂.1) = 0 := by
              rw [hsnd] at hq₁
              linear_combination hq₁ - hq₂
            rcases mul_eq_zero.mp hdiff with h0 | h12
            · exact absurd h0 hb
            · exact sub_eq_zero.mp h12
          · exact hsnd
      _ = p := by simp [ZMod.card]
  · push Not at hb
    by_cases hc : c ≠ 0
    · calc (Finset.univ.filter fun q : ZMod p × ZMod p ↦ a + b * q.1 + c * q.2 = 0).card
          ≤ (Finset.univ : Finset (ZMod p)).card := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
            intro q₁ hq₁ q₂ hq₂ hfst
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
            ext
            · exact hfst
            · have hdiff : c * (q₁.2 - q₂.2) = 0 := by
                rw [hb] at hq₁ hq₂
                linear_combination hq₁ - hq₂
              rcases mul_eq_zero.mp hdiff with h0 | h12
              · exact absurd h0 hc
              · exact sub_eq_zero.mp h12
        _ = p := by simp [ZMod.card]
    · push Not at hc
      have ha : a ≠ 0 := by
        rcases hne with ha | hb' | hc'
        · exact ha
        · exact absurd hb hb'
        · exact absurd hc hc'
      have hemp : Finset.univ.filter (fun q : ZMod p × ZMod p ↦ a + b * q.1 + c * q.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q _
        simp [hb, hc, ha]
      simp [hemp]

private theorem card_bilinear_roots_le {p : ℕ} [Fact p.Prime]
    (a b c d : ZMod p) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (Finset.univ.filter fun q : ZMod p × ZMod p ↦
      a + b * q.1 + c * q.2 + d * (q.1 * q.2) = 0).card ≤ 2 * p := by
  by_cases hd : d = 0
  · have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      rcases hne with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd hd h
    have hle := card_linear2_roots_le a b c hne'
    have heq : (Finset.univ.filter fun q : ZMod p × ZMod p ↦
        a + b * q.1 + c * q.2 + d * (q.1 * q.2) = 0) =
        (Finset.univ.filter fun q : ZMod p × ZMod p ↦ a + b * q.1 + c * q.2 = 0) := by
      ext q; simp [hd]
    rw [heq]
    omega
  · let S := Finset.univ.filter fun q : ZMod p × ZMod p ↦
      a + b * q.1 + c * q.2 + d * (q.1 * q.2) = 0
    let y₀ : ZMod p := -(b * d⁻¹)
    let S₁ := S.filter fun q ↦ q.2 = y₀
    let S₂ := S.filter fun q ↦ q.2 ≠ y₀
    have hS : S.card = S₁.card + S₂.card := by
      simpa [S₁, S₂] using (Finset.card_filter_add_card_filter_not (s := S) (p :=
        fun q ↦ q.2 = y₀)).symm
    have hS₁ : S₁.card ≤ p := by
      calc S₁.card ≤ (Finset.univ : Finset (ZMod p)).card := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
            intro q₁ hq₁ q₂ hq₂ hfst
            simp only [S₁, Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
            ext
            · exact hfst
            · rw [hq₁.2, hq₂.2]
        _ = p := by simp [ZMod.card]
    have hS₂ : S₂.card ≤ p := by
      calc S₂.card ≤ (Finset.univ : Finset (ZMod p)).card := by
            refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) ?_
            intro q₁ hq₁ q₂ hq₂ hsnd
            simp only [S₂, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hq₁ hq₂
            ext
            · have hcoeff : b + d * q₁.2 ≠ 0 := by
                intro hzero
                apply hq₁.2
                have h1 : d * q₁.2 = -b := eq_neg_of_add_eq_zero_right hzero
                have h2 : q₁.2 = -(b * d⁻¹) := by
                  calc q₁.2 = d⁻¹ * (d * q₁.2) := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
                    _ = d⁻¹ * (-b) := by rw [h1]
                    _ = -(b * d⁻¹) := by ring
                exact h2
              rw [hsnd] at hq₁ hcoeff
              have hdiff : (b + d * q₂.2) * (q₁.1 - q₂.1) = 0 := by
                linear_combination hq₁.1 - hq₂.1
              rcases mul_eq_zero.mp hdiff with h0 | h12
              · exact absurd h0 hcoeff
              · exact sub_eq_zero.mp h12
            · exact hsnd
        _ = p := by simp [ZMod.card]
    change S.card ≤ 2 * p
    omega

private theorem card_linear3_roots_le {p : ℕ} [Fact p.Prime]
    (a b c d : ZMod p) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
      a + b * q.1 + c * q.2.1 + d * q.2.2 = 0).card ≤ p ^ 2 := by
  by_cases hd : d ≠ 0
  · calc (Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
          a + b * q.1 + c * q.2.1 + d * q.2.2 = 0).card
        ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := by
          refine Finset.card_le_card_of_injOn (fun q ↦ (q.1, q.2.1))
            (fun _ _ ↦ Finset.mem_univ _) ?_
          intro q₁ hq₁ q₂ hq₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          dsimp only at heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          have hdiff : d * (q₁.2.2 - q₂.2.2) = 0 := by
            rw [h1, h2] at hq₁
            linear_combination hq₁ - hq₂
          have h3 : q₁.2.2 = q₂.2.2 := by
            rcases mul_eq_zero.mp hdiff with h0 | hsub
            · exact absurd h0 hd
            · exact sub_eq_zero.mp hsub
          exact Prod.ext h1 (Prod.ext h2 h3)
      _ = p ^ 2 := by simp [ZMod.card, sq]
  · push Not at hd
    have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      rcases hne with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd hd h
    let S2 := Finset.univ.filter fun q : ZMod p × ZMod p ↦ a + b * q.1 + c * q.2 = 0
    have hcard : (Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
        a + b * q.1 + c * q.2.1 + d * q.2.2 =
          0).card ≤ (S2 ×ˢ (Finset.univ : Finset (ZMod p))).card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ ((q.1, q.2.1), q.2.2)) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [S2, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]
        simpa [hd] using hq
      · intro q₁ _ q₂ _ heq
        dsimp only at heq
        obtain ⟨h12, h3⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj h12
        exact Prod.ext h1 (Prod.ext h2 h3)
    have hle := card_linear2_roots_le a b c hne'
    calc (Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
          a + b * q.1 + c * q.2.1 + d * q.2.2 = 0).card
        ≤ S2.card * (Finset.univ : Finset (ZMod p)).card := by
          simpa [Finset.card_product] using hcard
      _ ≤ p * p := by simpa [ZMod.card] using Nat.mul_le_mul_right p hle
      _ = p ^ 2 := (sq p).symm

/-- Union bound over unordered pairs `{f, g} ⊆ seen`: if every pair of distinct forms `f ≠ g` in
`seen` collides on at most `R` inputs `ω : Ω`, then the total number of inputs causing any
collision among `seen` is at most `seen.card.choose 2 * R`. -/
private theorem card_collision_union_bound {Ω : Type*} [Fintype Ω] {p d : ℕ}
    (seen : Finset (AffineForm p d)) (ev : Ω → Fin d → ZMod p) (R : ℕ)
    (hPair : ∀ f ∈ seen, ∀ g ∈ seen, f ≠ g →
      (Finset.univ.filter fun ω : Ω ↦ f.eval (ev ω) = g.eval (ev ω)).card ≤ R) :
    (Finset.univ.filter fun ω : Ω ↦
      ∃ f ∈ seen, ∃ g ∈ seen, f ≠ g ∧ f.eval (ev ω) = g.eval (ev ω)).card ≤
      seen.card.choose 2 * R := by
  classical
  let bad := Finset.univ.filter fun ω : Ω ↦
    ∃ f ∈ seen, ∃ g ∈ seen, f ≠ g ∧ f.eval (ev ω) = g.eval (ev ω)
  let pairBad : Finset (AffineForm p d) → Finset Ω := fun s ↦
    Finset.univ.filter fun ω : Ω ↦ ∃ f ∈ s, ∃ g ∈ s, f ≠ g ∧ f.eval (ev ω) = g.eval (ev ω)
  have hsub : bad ⊆ (seen.powersetCard 2).biUnion pairBad := by
    intro ω hω
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨f, hf, g, hg, hfg, hev⟩
    rw [Finset.mem_biUnion]
    refine ⟨{f, g}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hfg⟩
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · simp only [pairBad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f, Finset.mem_insert_self _ _, g,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hfg, hev⟩
  calc bad.card
      ≤ ((seen.powersetCard 2).biUnion pairBad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ seen.powersetCard 2, (pairBad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ seen.powersetCard 2, R := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨f, g, hfg, rfl⟩
        have hf : f ∈ seen := hs.1 (Finset.mem_insert_self _ _)
        have hg : g ∈ seen := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hEq : pairBad {f, g} ⊆
            Finset.univ.filter fun ω : Ω ↦ f.eval (ev ω) = g.eval (ev ω) := by
          intro ω hω
          simp only [pairBad, Finset.mem_filter, Finset.mem_univ, true_and] at hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hω with ⟨u, hu, v, hv, huv, hev⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact hev
          · exact hev.symm
          · exact absurd rfl huv
        exact le_trans (Finset.card_le_card hEq) (hPair f hf g hg hfg)
    _ = seen.card.choose 2 * R := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-! ### Theorem 1.1: DL, CDH, and DDH Lower Bounds (`thm: GGM_DL`, `main.tex:520-527`) -/

/-- Exact combinatorial upper bound for deterministic DL algorithms in the classical GGM. -/
theorem dlAdvantage_le_choose {p Q : ℕ} [Fact p.Prime]
    (A : GGMAlg (ZMod p)) (hQ : A.maxGroupOps ≤ Q) :
    dlAdvantage p A ≤ (((Q + 3).choose 2 + 1 : ℕ) : ℝ) / (p : ℝ) := by
  classical
  let S₀ : ℕ → AffineForm p 1 := fun i ↦
    if i = 1 then AffineForm.one p 1 else if i = 2 then AffineForm.var p 0 else AffineForm.zero p 1
  let seen₀ : Finset (AffineForm p 1) :=
    {AffineForm.zero p 1, AffineForm.one p 1, AffineForm.var p 0}
  have hS₀ : ∀ r, S₀ r ∈ seen₀ := by
    intro r
    dsimp only [S₀, seen₀]
    split_ifs <;> simp
  have hInit : ∀ x : ZMod p, dlInit x = fun r ↦ (S₀ r).eval ![x] := by
    intro x
    funext r
    dsimp only [S₀]
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h2 : r = 2
      · subst h2; simp
      · rw [dlInit_of_ne x h1 h2]
        simp [h1, h2]
  let res := symRun A S₀ seen₀
  let seenF := res.2.2
  have hseenCard : seenF.card ≤ Q + 3 := by
    have h0 : seen₀.card ≤ 3 := by
      calc seen₀.card ≤ ({AffineForm.one p 1, AffineForm.var p 0} : Finset _).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({AffineForm.var p 0} : Finset _).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have h1 : seenF.card ≤ seen₀.card + A.maxGroupOps := symRun_card_le A S₀ seen₀
    omega
  let bad := Finset.univ.filter fun x : ZMod p ↦
    ∃ f ∈ seenF, ∃ g ∈ seenF, f ≠ g ∧ f.eval ![x] = g.eval ![x]
  have hBad : bad.card ≤ seenF.card.choose 2 := by
    simpa [bad, mul_one] using card_collision_union_bound seenF (fun x : ZMod p ↦ ![x]) 1
      (fun f _ g _ hfg ↦ by
        have hsub : f.sub g ≠ AffineForm.zero p 1 := (AffineForm.sub_ne_zero_iff f g).mpr hfg
        have hle := card_affine_roots_le_one (f.sub g) hsub
        calc (Finset.univ.filter fun x : ZMod p ↦ f.eval ![x] = g.eval ![x]).card
            ≤ (Finset.univ.filter fun v : Fin 1 → ZMod p ↦ (f.sub g).eval v = 0).card := by
              refine Finset.card_le_card_of_injOn (fun x : ZMod p ↦ ![x]) ?_ ?_
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                rw [AffineForm.eval_sub, sub_eq_zero]
                exact hx
              · intro x₁ _ x₂ _ heq
                simpa using congrFun heq 0
          _ ≤ 1 := hle)
  let win := Finset.univ.filter fun x : ZMod p ↦ A.run (dlInit x) = Sum.inl x
  have hGoodWin : (win.filter fun x ↦ x ∉ bad).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [win, bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hx hy
    have hagx := symRun_agree A S₀ seen₀ ![x] hS₀ (fun f hf g hg hfg ↦ hx.2 f hf g hg hfg)
    have hagy := symRun_agree A S₀ seen₀ ![y] hS₀ (fun f hf g hg hfg ↦ hy.2 f hf g hg hfg)
    rw [← hInit x] at hagx
    rw [← hInit y] at hagy
    have hwx : res.1.eval (fun r ↦ (res.2.1 r).eval ![x]) = Sum.inl x := hagx.symm.trans hx.1
    have hwy : res.1.eval (fun r ↦ (res.2.1 r).eval ![y]) = Sum.inl y := hagy.symm.trans hy.1
    cases hout : res.1 with
    | classical a =>
      rw [hout, GGMOutput.eval_classical] at hwx hwy
      exact (Sum.inl.inj hwx).symm.trans (Sum.inl.inj hwy)
    | group idx =>
      rw [hout, GGMOutput.eval_group] at hwx
      exact absurd hwx (by simp)
  have hWinCard : win.card ≤ (Q + 3).choose 2 + 1 := by
    have hsplit : win.card = (win.filter fun x ↦ x ∈ bad).card +
        (win.filter fun x ↦ x ∉ bad).card :=
      (Finset.card_filter_add_card_filter_not (s := win) (p := fun x ↦ x ∈ bad)).symm
    have hwb : (win.filter fun x ↦ x ∈ bad).card ≤ bad.card :=
      Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    have hmono : seenF.card.choose 2 ≤ (Q + 3).choose 2 := Nat.choose_le_choose 2 hseenCard
    omega
  rw [dlAdvantage_eq_card_div]
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hWinCard) hp.le

/-- Quadratic upper bound for deterministic DL algorithms in the classical GGM:
`Adv_DL(A) ≤ 7 * Q^2 / p` for all `Q ≥ 1` and prime `p`. -/
theorem dlAdvantage_le {p Q : ℕ} [Fact p.Prime] (hQpos : 1 ≤ Q)
    (A : GGMAlg (ZMod p)) (hQ : A.maxGroupOps ≤ Q) :
    dlAdvantage p A ≤ 7 * (Q : ℝ) ^ 2 / (p : ℝ) := by
  have h1 := dlAdvantage_le_choose A hQ
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine le_trans h1 (div_le_div_of_nonneg_right ?_ hp.le)
  have hnat : (Q + 3).choose 2 + 1 ≤ 7 * Q ^ 2 := by
    have hc : 2 * (Q + 3).choose 2 = (Q + 3) * (Q + 2) := by
      have := Nat.choose_two_right (Q + 3)
      have hdiv : 2 ∣ (Q + 3) * (Q + 3 - 1) := Nat.even_mul_pred_self (Q + 3) |>.two_dvd
      rw [this, Nat.mul_div_cancel' hdiv]
      rfl
    have hmul : (Q + 3) * (Q + 2) + 2 ≤ 14 * Q ^ 2 := by nlinarith
    omega
  exact_mod_cast hnat

/-- Exact combinatorial upper bound for deterministic CDH algorithms in the classical GGM. -/
theorem cdhAdvantage_le_choose {α : Type*} {p Q : ℕ} [Fact p.Prime]
    (A : GGMAlg α) (hQ : A.maxGroupOps ≤ Q) :
    cdhAdvantage p A ≤ (((Q + 4).choose 2 + 2 : ℕ) : ℝ) / (p : ℝ) := by
  classical
  let S₀ : ℕ → AffineForm p 2 := fun i ↦
    if i = 1 then AffineForm.one p 2
    else if i = 2 then AffineForm.var p 0
    else if i = 3 then AffineForm.var p 1
    else AffineForm.zero p 2
  let seen₀ : Finset (AffineForm p 2) :=
    {AffineForm.zero p 2, AffineForm.one p 2, AffineForm.var p 0, AffineForm.var p 1}
  have hS₀ : ∀ r, S₀ r ∈ seen₀ := by
    intro r
    dsimp only [S₀, seen₀]
    split_ifs <;> simp
  have hInit : ∀ q : ZMod p × ZMod p, cdhInit q.1 q.2 = fun r ↦ (S₀ r).eval ![q.1, q.2] := by
    intro ⟨x, y⟩
    funext r
    dsimp only [S₀]
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h2 : r = 2
      · subst h2; simp
      · by_cases h3 : r = 3
        · subst h3; simp
        · rw [cdhInit_of_ne x y h1 h2 h3]
          simp [h1, h2, h3]
  let res := symRun A S₀ seen₀
  let seenF := res.2.2
  have hseenCard : seenF.card ≤ Q + 4 := by
    have h0 : seen₀.card ≤ 4 := by
      calc seen₀.card
          ≤ ({AffineForm.one p 2, AffineForm.var p 0, AffineForm.var p 1} : Finset _).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({AffineForm.var p 0, AffineForm.var p 1} : Finset _).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({AffineForm.var p 1} : Finset _).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    have h1 : seenF.card ≤ seen₀.card + A.maxGroupOps := symRun_card_le A S₀ seen₀
    omega
  let bad := Finset.univ.filter fun q : ZMod p × ZMod p ↦
    ∃ f ∈ seenF, ∃ g ∈ seenF, f ≠ g ∧ f.eval ![q.1, q.2] = g.eval ![q.1, q.2]
  have hBad : bad.card ≤ seenF.card.choose 2 * p := by
    exact card_collision_union_bound seenF (fun q : ZMod p × ZMod p ↦ ![q.1, q.2]) p
      (fun f _ g _ hfg ↦ by
        let h := f.sub g
        have hne : h ≠ AffineForm.zero p 2 := (AffineForm.sub_ne_zero_iff f g).mpr hfg
        have hne3 : h.const ≠ 0 ∨ h.lin 0 ≠ 0 ∨ h.lin 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          ext
          · exact hall.1
          · rename_i i
            fin_cases i
            · exact hall.2.1
            · exact hall.2.2
        have hle := card_linear2_roots_le h.const (h.lin 0) (h.lin 1) hne3
        refine le_trans (Finset.card_le_card ?_) hle
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hev : h.eval ![q.1, q.2] = 0 := by
          rw [AffineForm.eval_sub, sub_eq_zero]
          exact hq
        simpa [AffineForm.eval, Fin.sum_univ_two, add_assoc, mul_comm] using hev)
  let win := Finset.univ.filter fun q : ZMod p × ZMod p ↦
    A.run (cdhInit q.1 q.2) = Sum.inr (q.1 * q.2)
  have hGoodWin : (win.filter fun q ↦ q ∉ bad).card ≤ 2 * p := by
    cases hout : res.1 with
    | classical a =>
      have hemp : win.filter (fun q ↦ q ∉ bad) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq
        simp only [win, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        intro hnb
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hnb
        have hag := symRun_agree A S₀ seen₀ ![q.1, q.2] hS₀ (fun f hf g hg hfg ↦ hnb f hf g hg hfg)
        rw [← hInit q] at hag
        have hw := hag.symm.trans hq
        rw [hout, GGMOutput.eval_classical] at hw
        exact absurd hw (by simp)
      simp [hemp]
    | group idx =>
      let f := res.2.1 idx
      have hle := card_bilinear_roots_le f.const (f.lin 0) (f.lin 1) (-1)
        (Or.inr (Or.inr (Or.inr (neg_ne_zero.mpr one_ne_zero))))
      refine le_trans (Finset.card_le_card ?_) hle
      intro q hq
      simp only [win, bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and] at hq ⊢
      have hag := symRun_agree A S₀ seen₀ ![q.1, q.2] hS₀ (fun u hu v hv huv ↦ hq.2 u hu v hv huv)
      rw [← hInit q] at hag
      have hw := hag.symm.trans hq.1
      rw [hout, GGMOutput.eval_group] at hw
      have heq := Sum.inr.inj hw
      have hev : f.const + f.lin 0 * q.1 + f.lin 1 * q.2 = q.1 * q.2 := by
        simpa [f, AffineForm.eval, Fin.sum_univ_two, add_assoc] using heq
      linear_combination hev
  have hWinCard : win.card ≤ ((Q + 4).choose 2 + 2) * p := by
    have hsplit : win.card = (win.filter fun q ↦ q ∈ bad).card +
        (win.filter fun q ↦ q ∉ bad).card :=
      (Finset.card_filter_add_card_filter_not (s := win) (p := fun q ↦ q ∈ bad)).symm
    have hwb : (win.filter fun q ↦ q ∈ bad).card ≤ bad.card :=
      Finset.card_le_card (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    have hmono : seenF.card.choose 2 ≤ (Q + 4).choose 2 := Nat.choose_le_choose 2 hseenCard
    have hbm : seenF.card.choose 2 * p ≤ (Q + 4).choose 2 * p := Nat.mul_le_mul_right p hmono
    calc win.card
        = (win.filter fun q ↦ q ∈ bad).card + (win.filter fun q ↦ q ∉ bad).card := hsplit
      _ ≤ bad.card + 2 * p := Nat.add_le_add hwb hGoodWin
      _ ≤ (Q + 4).choose 2 * p + 2 * p := Nat.add_le_add_right (le_trans hBad hbm) (2 * p)
      _ = ((Q + 4).choose 2 + 2) * p := by ring
  rw [cdhAdvantage_eq_card_div]
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  calc (win.card : ℝ) / ((p : ℝ) ^ 2)
      ≤ ((((Q + 4).choose 2 + 2) * p : ℕ) : ℝ) / ((p : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hWinCard) (sq_nonneg _)
    _ = (((Q + 4).choose 2 + 2 : ℕ) : ℝ) / (p : ℝ) := by
        push_cast
        field_simp [hp.ne']

/-- Quadratic upper bound for deterministic CDH algorithms in the classical GGM:
`Adv_CDH(A) ≤ 12 * Q^2 / p` for all `Q ≥ 1` and prime `p`. -/
theorem cdhAdvantage_le {α : Type*} {p Q : ℕ} [Fact p.Prime] (hQpos : 1 ≤ Q)
    (A : GGMAlg α) (hQ : A.maxGroupOps ≤ Q) :
    cdhAdvantage p A ≤ 12 * (Q : ℝ) ^ 2 / (p : ℝ) := by
  have h1 := cdhAdvantage_le_choose (p := p) A hQ
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine le_trans h1 (div_le_div_of_nonneg_right ?_ hp.le)
  have hnat : (Q + 4).choose 2 + 2 ≤ 12 * Q ^ 2 := by
    have hc : 2 * (Q + 4).choose 2 = (Q + 4) * (Q + 3) := by
      have := Nat.choose_two_right (Q + 4)
      have hdiv : 2 ∣ (Q + 4) * (Q + 4 - 1) := Nat.even_mul_pred_self (Q + 4) |>.two_dvd
      rw [this, Nat.mul_div_cancel' hdiv]
      rfl
    have hmul : (Q + 4) * (Q + 3) + 4 ≤ 24 * Q ^ 2 := by nlinarith
    omega
  exact_mod_cast hnat

/-- Exact combinatorial upper bound for deterministic DDH algorithms in the classical GGM. -/
theorem ddhAdvantage_le_choose {p Q : ℕ} [Fact p.Prime]
    (A : GGMAlg Bool) (hQ : A.maxGroupOps ≤ Q) :
    ddhAdvantage p A ≤ ((2 * (Q + 5).choose 2 : ℕ) : ℝ) / (p : ℝ) := by
  classical
  let S₀ : ℕ → AffineForm p 3 := fun i ↦
    if i = 1 then AffineForm.one p 3
    else if i = 2 then AffineForm.var p 0
    else if i = 3 then AffineForm.var p 1
    else if i = 4 then AffineForm.var p 2
    else AffineForm.zero p 3
  let seen₀ : Finset (AffineForm p 3) :=
    {AffineForm.zero p 3, AffineForm.one p 3, AffineForm.var p 0, AffineForm.var p 1,
      AffineForm.var p 2}
  have hS₀ : ∀ r, S₀ r ∈ seen₀ := by
    intro r
    dsimp only [S₀, seen₀]
    split_ifs <;> simp
  have hInit : ∀ (x y z : ZMod p), ddhInit x y z = fun r ↦ (S₀ r).eval ![x, y, z] := by
    intro x y z
    funext r
    dsimp only [S₀]
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h2 : r = 2
      · subst h2; simp
      · by_cases h3 : r = 3
        · subst h3; simp
        · by_cases h4 : r = 4
          · subst h4; simp
          · rw [ddhInit_of_ne x y z h1 h2 h3 h4]
            simp [h1, h2, h3, h4]
  let res := symRun A S₀ seen₀
  let seenF := res.2.2
  have hseenCard : seenF.card ≤ Q + 5 := by
    have h0 : seen₀.card ≤ 5 := by
      calc seen₀.card
          ≤ ({AffineForm.one p 3, AffineForm.var p 0, AffineForm.var p 1,
              AffineForm.var p 2} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({AffineForm.var p 0, AffineForm.var p 1,
              AffineForm.var p 2} : Finset _).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({AffineForm.var p 1, AffineForm.var p 2} : Finset _).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ ≤ ({AffineForm.var p 2} : Finset _).card + 1 + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1
        _ = 5 := by simp
    have h1 : seenF.card ≤ seen₀.card + A.maxGroupOps := symRun_card_le A S₀ seen₀
    omega
  have hmono : seenF.card.choose 2 ≤ (Q + 5).choose 2 := Nat.choose_le_choose 2 hseenCard
  -- Bad inputs in real DDH game: (x, y) causing a collision under z = x * y.
  let badReal := Finset.univ.filter fun q : ZMod p × ZMod p ↦
    ∃ f ∈ seenF, ∃ g ∈ seenF, f ≠ g ∧ f.eval ![q.1, q.2, q.1 * q.2] = g.eval ![q.1, q.2, q.1 * q.2]
  have hBadReal : badReal.card ≤ (2 * (Q + 5).choose 2) * p := by
    have hu := card_collision_union_bound seenF
      (fun q : ZMod p × ZMod p ↦ ![q.1, q.2, q.1 * q.2]) (2 * p)
      (fun f _ g _ hfg ↦ by
        let h := f.sub g
        have hne : h ≠ AffineForm.zero p 3 := (AffineForm.sub_ne_zero_iff f g).mpr hfg
        have hne4 : h.const ≠ 0 ∨ h.lin 0 ≠ 0 ∨ h.lin 1 ≠ 0 ∨ h.lin 2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          ext
          · exact hall.1
          · rename_i i
            fin_cases i
            · exact hall.2.1
            · exact hall.2.2.1
            · exact hall.2.2.2
        have hle := card_bilinear_roots_le h.const (h.lin 0) (h.lin 1) (h.lin 2) hne4
        refine le_trans (Finset.card_le_card ?_) hle
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hev : h.eval ![q.1, q.2, q.1 * q.2] = 0 := by
          rw [AffineForm.eval_sub, sub_eq_zero]
          exact hq
        simpa [AffineForm.eval, Fin.sum_univ_three, add_assoc] using hev)
    calc badReal.card
        ≤ seenF.card.choose 2 * (2 * p) := hu
      _ ≤ (Q + 5).choose 2 * (2 * p) := Nat.mul_le_mul_right (2 * p) hmono
      _ = (2 * (Q + 5).choose 2) * p := by ring
  -- Bad inputs in random DDH game: (x, y, r) causing a collision.
  let badRand := Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
    ∃ f ∈ seenF, ∃ g ∈ seenF, f ≠ g ∧ f.eval ![q.1, q.2.1, q.2.2] = g.eval ![q.1, q.2.1, q.2.2]
  have hBadRand : badRand.card ≤ (2 * (Q + 5).choose 2) * p ^ 2 := by
    have hu := card_collision_union_bound seenF
      (fun q : ZMod p × ZMod p × ZMod p ↦ ![q.1, q.2.1, q.2.2]) (p ^ 2)
      (fun f _ g _ hfg ↦ by
        let h := f.sub g
        have hne : h ≠ AffineForm.zero p 3 := (AffineForm.sub_ne_zero_iff f g).mpr hfg
        have hne4 : h.const ≠ 0 ∨ h.lin 0 ≠ 0 ∨ h.lin 1 ≠ 0 ∨ h.lin 2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          ext
          · exact hall.1
          · rename_i i
            fin_cases i
            · exact hall.2.1
            · exact hall.2.2.1
            · exact hall.2.2.2
        have hle := card_linear3_roots_le h.const (h.lin 0) (h.lin 1) (h.lin 2) hne4
        refine le_trans (Finset.card_le_card ?_) hle
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hev : h.eval ![q.1, q.2.1, q.2.2] = 0 := by
          rw [AffineForm.eval_sub, sub_eq_zero]
          exact hq
        simpa [AffineForm.eval, Fin.sum_univ_three, add_assoc] using hev)
    calc badRand.card
        ≤ seenF.card.choose 2 * p ^ 2 := hu
      _ ≤ (Q + 5).choose 2 * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hmono
      _ ≤ (2 * (Q + 5).choose 2) * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) (by omega)
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let B : ℝ := ((2 * (Q + 5).choose 2 : ℕ) : ℝ) / (p : ℝ)
  have hBReal : (badReal.card : ℝ) / ((p : ℝ) ^ 2) ≤ B := by
    calc (badReal.card : ℝ) / ((p : ℝ) ^ 2)
        ≤ (((2 * (Q + 5).choose 2) * p : ℕ) : ℝ) / ((p : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hBadReal) (sq_nonneg _)
      _ = B := by
          dsimp only [B]
          push_cast
          field_simp [hp.ne']
  have hBRand : (badRand.card : ℝ) / ((p : ℝ) ^ 3) ≤ B := by
    calc (badRand.card : ℝ) / ((p : ℝ) ^ 3)
        ≤ (((2 * (Q + 5).choose 2) * p ^ 2 : ℕ) : ℝ) / ((p : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hBadRand) (pow_nonneg hp.le 3)
      _ = B := by
          dsimp only [B]
          push_cast
          field_simp [hp.ne']
  have hProbs := ddhProbs_mem_Icc p A
  have hAccReal_eq : ddhRealProb p A =
      ((Finset.univ.filter fun q : ZMod p × ZMod p ↦
        A.run (ddhInit q.1 q.2 (q.1 * q.2)) = Sum.inl true).card : ℝ) / ((p : ℝ) ^ 2) :=
    ddhRealProb_eq_card_div p A
  have hAccRand_eq : ddhRandProb p A =
      ((Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
        A.run (ddhInit q.1 q.2.1 q.2.2) = Sum.inl true).card : ℝ) / ((p : ℝ) ^ 3) :=
    ddhRandProb_eq_card_div p A
  by_cases hSym : res.1 = GGMOutput.classical true
  · -- Symbolic output is `classical true`: both real and random probabilities are ≥ 1 - B.
    have hRealGe : 1 - B ≤ ddhRealProb p A := by
      have hcompl : (Finset.univ \ badReal) ⊆
          Finset.univ.filter fun q : ZMod p × ZMod p ↦
            A.run (ddhInit q.1 q.2 (q.1 * q.2)) = Sum.inl true := by
        intro q hq
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, badReal, Finset.mem_filter,
          not_exists, not_and] at hq ⊢
        have hag := symRun_agree A S₀ seen₀ ![q.1, q.2, q.1 * q.2] hS₀
          (fun f hf g hg hfg ↦ hq f hf g hg hfg)
        rw [← hInit q.1 q.2 (q.1 * q.2)] at hag
        rw [hag, hSym, GGMOutput.eval_classical]
      have hcard : (p ^ 2 : ℝ) - (badReal.card : ℝ) ≤
          ((Finset.univ.filter fun q : ZMod p × ZMod p ↦
            A.run (ddhInit q.1 q.2 (q.1 * q.2)) = Sum.inl true).card : ℝ) := by
        have h1 : (Finset.univ \ badReal).card ≤
            (Finset.univ.filter fun q : ZMod p × ZMod p ↦
              A.run (ddhInit q.1 q.2 (q.1 * q.2)) = Sum.inl true).card :=
          Finset.card_le_card hcompl
        have h2 : badReal.card + (Finset.univ \ badReal).card = p ^ 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ]
          have hle : badReal.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          have hu : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
            simp [ZMod.card, sq]
          omega
        have h1r : ((Finset.univ \ badReal).card : ℝ) ≤ _ := Nat.cast_le.mpr h1
        have h2r : (badReal.card : ℝ) + ((Finset.univ \ badReal).card : ℝ) = (p : ℝ) ^ 2 := by
          exact_mod_cast h2
        linarith
      rw [hAccReal_eq]
      have hdiv : 1 - (badReal.card : ℝ) / ((p : ℝ) ^ 2) ≤
          ((Finset.univ.filter fun q : ZMod p × ZMod p ↦
            A.run (ddhInit q.1 q.2 (q.1 * q.2)) = Sum.inl true).card : ℝ) / ((p : ℝ) ^ 2) := by
        rw [one_sub_div (pow_ne_zero 2 hp.ne')]
        exact div_le_div_of_nonneg_right hcard (sq_nonneg _)
      linarith
    have hRandGe : 1 - B ≤ ddhRandProb p A := by
      have hcompl : (Finset.univ \ badRand) ⊆
          Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
            A.run (ddhInit q.1 q.2.1 q.2.2) = Sum.inl true := by
        intro q hq
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, badRand, Finset.mem_filter,
          not_exists, not_and] at hq ⊢
        have hag := symRun_agree A S₀ seen₀ ![q.1, q.2.1, q.2.2] hS₀
          (fun f hf g hg hfg ↦ hq f hf g hg hfg)
        rw [← hInit q.1 q.2.1 q.2.2] at hag
        rw [hag, hSym, GGMOutput.eval_classical]
      have hcard : (p ^ 3 : ℝ) - (badRand.card : ℝ) ≤
          ((Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
            A.run (ddhInit q.1 q.2.1 q.2.2) = Sum.inl true).card : ℝ) := by
        have h1 : (Finset.univ \ badRand).card ≤
            (Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
              A.run (ddhInit q.1 q.2.1 q.2.2) = Sum.inl true).card :=
          Finset.card_le_card hcompl
        have h2 : badRand.card + (Finset.univ \ badRand).card = p ^ 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ]
          have hle : badRand.card ≤ (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          have hu : (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card = p ^ 3 := by
            simp [ZMod.card, pow_succ, mul_assoc]
          omega
        have h1r : ((Finset.univ \ badRand).card : ℝ) ≤ _ := Nat.cast_le.mpr h1
        have h2r : (badRand.card : ℝ) + ((Finset.univ \ badRand).card : ℝ) = (p : ℝ) ^ 3 := by
          exact_mod_cast h2
        linarith
      rw [hAccRand_eq]
      have hdiv : 1 - (badRand.card : ℝ) / ((p : ℝ) ^ 3) ≤
          ((Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
            A.run (ddhInit q.1 q.2.1 q.2.2) = Sum.inl true).card : ℝ) / ((p : ℝ) ^ 3) := by
        rw [one_sub_div (pow_ne_zero 3 hp.ne')]
        exact div_le_div_of_nonneg_right hcard (pow_nonneg hp.le 3)
      linarith
    rw [ddhAdvantage_eq_abs, abs_le]
    constructor <;> linarith [hProbs.1.2, hProbs.2.2]
  · -- Symbolic output is not `classical true`: both real and random probabilities are ≤ B.
    have hRealLe : ddhRealProb p A ≤ B := by
      have hsub : (Finset.univ.filter fun q : ZMod p × ZMod p ↦
          A.run (ddhInit q.1 q.2 (q.1 * q.2)) = Sum.inl true) ⊆ badReal := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        by_contra hnb
        simp only [badReal, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and] at hnb
        have hag := symRun_agree A S₀ seen₀ ![q.1, q.2, q.1 * q.2] hS₀
          (fun f hf g hg hfg ↦ hnb f hf g hg hfg)
        rw [← hInit q.1 q.2 (q.1 * q.2)] at hag
        have hw := hag.symm.trans hq
        cases hout : res.1 with
        | classical b =>
          rw [hout, GGMOutput.eval_classical] at hw
          have hb : b = true := Sum.inl.inj hw
          exact hSym (hout.trans (congrArg GGMOutput.classical hb))
        | group idx =>
          rw [hout, GGMOutput.eval_group] at hw
          exact absurd hw (by simp)
      rw [hAccReal_eq]
      exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
        (sq_nonneg _)) hBReal
    have hRandLe : ddhRandProb p A ≤ B := by
      have hsub : (Finset.univ.filter fun q : ZMod p × ZMod p × ZMod p ↦
          A.run (ddhInit q.1 q.2.1 q.2.2) = Sum.inl true) ⊆ badRand := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        by_contra hnb
        simp only [badRand, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and] at hnb
        have hag := symRun_agree A S₀ seen₀ ![q.1, q.2.1, q.2.2] hS₀
          (fun f hf g hg hfg ↦ hnb f hf g hg hfg)
        rw [← hInit q.1 q.2.1 q.2.2] at hag
        have hw := hag.symm.trans hq
        cases hout : res.1 with
        | classical b =>
          rw [hout, GGMOutput.eval_classical] at hw
          have hb : b = true := Sum.inl.inj hw
          exact hSym (hout.trans (congrArg GGMOutput.classical hb))
        | group idx =>
          rw [hout, GGMOutput.eval_group] at hw
          exact absurd hw (by simp)
      rw [hAccRand_eq]
      exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
        (pow_nonneg hp.le 3)) hBRand
    rw [ddhAdvantage_eq_abs, abs_le]
    constructor <;> linarith [hProbs.1.1, hProbs.2.1]

/-- Quadratic upper bound for deterministic DDH algorithms in the classical GGM:
`Adv_DDH(A) ≤ 30 * Q^2 / p` for all `Q ≥ 1` and prime `p`. -/
theorem ddhAdvantage_le {p Q : ℕ} [Fact p.Prime] (hQpos : 1 ≤ Q)
    (A : GGMAlg Bool) (hQ : A.maxGroupOps ≤ Q) :
    ddhAdvantage p A ≤ 30 * (Q : ℝ) ^ 2 / (p : ℝ) := by
  have h1 := ddhAdvantage_le_choose (p := p) A hQ
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine le_trans h1 (div_le_div_of_nonneg_right ?_ hp.le)
  have hnat : 2 * (Q + 5).choose 2 ≤ 30 * Q ^ 2 := by
    have hc : 2 * (Q + 5).choose 2 = (Q + 5) * (Q + 4) := by
      have := Nat.choose_two_right (Q + 5)
      have hdiv : 2 ∣ (Q + 5) * (Q + 5 - 1) := Nat.even_mul_pred_self (Q + 5) |>.two_dvd
      rw [this, Nat.mul_div_cancel' hdiv]
      rfl
    rw [hc]
    nlinarith
  exact_mod_cast hnat

/-! ### Theorem 1.1: Unified Statements for Prime-Order Cyclic Groups and Remark 3 -/

/-- Theorem 1.1 (`thm: GGM_DL`, `main.tex:520-527`, Maurer 2005 / Shoup 1997):
For any prime-order cyclic group `G` with generator `g`, any positive integer `Q ≥ 1`, and any
randomized GGM adversary making at most `Q` group operation queries (and arbitrarily many free
equality queries), its DL, CDH, and DDH advantages satisfy
`Adv_*(A) ≤ 30 * Q^2 / |G| = O(Q^2 / |G|)`. -/
theorem thm_ggm_dl_cdh_ddh_lower_bound {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {Q : ℕ} (hQpos : 1 ≤ Q) {α : Type*}
    (Rdl : RandGGMAlg (ZMod (Fintype.card G)) Q)
    (Rcdh : RandGGMAlg α Q)
    (Rddh : RandGGMAlg Bool Q) :
    dlAdvantageGroup g hg Rdl ≤ 30 * (Q : ℝ) ^ 2 / (Fintype.card G : ℝ) ∧
    cdhAdvantageGroup g hg Rcdh ≤ 30 * (Q : ℝ) ^ 2 / (Fintype.card G : ℝ) ∧
    ddhAdvantageGroup g hg Rddh ≤ 30 * (Q : ℝ) ^ 2 / (Fintype.card G : ℝ) := by
  have hfact : Fact (Fintype.card G).Prime := ⟨hp⟩
  have hnz : NeZero (Fintype.card G) := ⟨hp.ne_zero⟩
  have hpPos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hp.pos
  have hQ2 : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := sq_nonneg _
  rw [dlAdvantageGroup_eq_rand, cdhAdvantageGroup_eq_rand, ddhAdvantageGroup_eq_rand]
  refine ⟨?_, ?_, ?_⟩
  · refine dlAdvantageRand_le_of_det (Fintype.card G) Rdl fun A hA ↦ ?_
    refine le_trans (dlAdvantage_le hQpos A hA) ?_
    exact div_le_div_of_nonneg_right (by linarith) hpPos.le
  · refine cdhAdvantageRand_le_of_det (Fintype.card G) Rcdh fun A hA ↦ ?_
    refine le_trans (cdhAdvantage_le hQpos A hA) ?_
    exact div_le_div_of_nonneg_right (by linarith) hpPos.le
  · exact ddhAdvantageRand_le_of_det (Fintype.card G) Rddh fun A hA ↦ ddhAdvantage_le hQpos A hA

/-- Theorem 1.1 (`thm: GGM_DL`, `main.tex:526`, query complexity corollary):
any constant-advantage (`≥ c > 0`) generic algorithm in the GGM solving DL, CDH, or DDH over a
prime-order cyclic group `G` with generator `g` makes at least `√(c / 30) * √|G| = Ω(√|G|)` group
operation queries. -/
theorem thm_ggm_dl_cdh_ddh_query_lower_bound {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {Q : ℕ} (hQpos : 1 ≤ Q) {c : ℝ} (hc : 0 < c) {α : Type*}
    (Rdl : RandGGMAlg (ZMod (Fintype.card G)) Q)
    (Rcdh : RandGGMAlg α Q)
    (Rddh : RandGGMAlg Bool Q)
    (hAdv :
      c ≤ dlAdvantageGroup g hg Rdl ∨
      c ≤ cdhAdvantageGroup g hg Rcdh ∨
      c ≤ ddhAdvantageGroup g hg Rddh) :
    Real.sqrt (c / 30) * Real.sqrt (Fintype.card G : ℝ) ≤ (Q : ℝ) := by
  have hbounds := thm_ggm_dl_cdh_ddh_lower_bound hp g hg hQpos Rdl Rcdh Rddh
  have hle : c ≤ 30 * (Q : ℝ) ^ 2 / (Fintype.card G : ℝ) := by
    rcases hAdv with h | h | h
    · exact le_trans h hbounds.1
    · exact le_trans h hbounds.2.1
    · exact le_trans h hbounds.2.2
  have hpPos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hp.pos
  have hmul : (c / 30) * (Fintype.card G : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have h1 : c * (Fintype.card G : ℝ) ≤ 30 * (Q : ℝ) ^ 2 := (le_div_iff₀ hpPos).mp hle
    linarith
  have hsqrt : Real.sqrt ((c / 30) * (Fintype.card G : ℝ)) ≤ Real.sqrt ((Q : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg Q)] at hsqrt
  exact hsqrt

/-- Remark 3 (`remark: quantum_alg_in_GGM`, `main.tex:557-559`) applied to Theorem 1.1:
the `O(Q^2 / |G|)` lower bounds for DL, CDH, and DDH hold unchanged for adversaries with
arbitrary quantum local computation over any complex inner-product space `H` that make at most
`Q ≥ 1` classical group operation queries. -/
theorem thm_ggm_dl_cdh_ddh_quantum_local_bound {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) {Q : ℕ} (hQpos : 1 ≤ Q)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type*}
    (Adl : QuantumLocalGGMAlg H (ZMod (Fintype.card G))) (hQdl : Adl.maxGroupOps ≤ Q)
    (Acdh : QuantumLocalGGMAlg H α) (hQcdh : Acdh.maxGroupOps ≤ Q)
    (Addh : QuantumLocalGGMAlg H Bool) (hQddh : Addh.maxGroupOps ≤ Q) :
    @dlAdvantageQuantumLocal H _ _ (Fintype.card G) ⟨hp.ne_zero⟩ Adl ≤
      30 * (Q : ℝ) ^ 2 / (Fintype.card G : ℝ) ∧
    @cdhAdvantageQuantumLocal H _ _ α (Fintype.card G) ⟨hp.ne_zero⟩ Acdh ≤
      30 * (Q : ℝ) ^ 2 / (Fintype.card G : ℝ) ∧
    @ddhAdvantageQuantumLocal H _ _ (Fintype.card G) ⟨hp.ne_zero⟩ Addh ≤
      30 * (Q : ℝ) ^ 2 / (Fintype.card G : ℝ) := by
  have hnz : NeZero (Fintype.card G) := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := exists_generator_of_prime_card hp
  rw [dlAdvantageQuantumLocal_eq_rand (Fintype.card G) Adl hQdl,
    cdhAdvantageQuantumLocal_eq_rand (Fintype.card G) Acdh hQcdh,
    ddhAdvantageQuantumLocal_eq_rand (Fintype.card G) Addh hQddh,
    ← dlAdvantageGroup_eq_rand g hg, ← cdhAdvantageGroup_eq_rand g hg,
    ← ddhAdvantageGroup_eq_rand g hg]
  exact thm_ggm_dl_cdh_ddh_lower_bound hp g hg hQpos
    (Adl.toRandGGMAlg hQdl) (Acdh.toRandGGMAlg hQcdh) (Addh.toRandGGMAlg hQddh)

end Papers.arxiv_2307_03065
end
