module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalOddSmall

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step Blocks and Prefix Lemmas for Odd-Order Circulants (`thm:oddncirc`) in arXiv:2304.11021

This module defines the step blocks `blockB` (Table `table:330`) and `blkC2` (Table `table:331`),
together with `walkFromSteps` and the modular-sum, length, membership, and entry-index lemmas
supporting the general odd-order (`n ≥ 23`) proof of Theorem `thm:oddncirc` in
`Papers/arxiv_2304_11021/MaximalOdd.lean`.

## Main declarations

- `Papers.arxiv_2304_11021.oddCircBlockB`, `Papers.arxiv_2304_11021.oddCircBlockC2`
- `Papers.arxiv_2304_11021.walkFromSteps`
- `Papers.arxiv_2304_11021.oddCircBlockB_mem_abs`
- `Papers.arxiv_2304_11021.oddCircSum_blkC2_prefix_zmod`
- `Papers.arxiv_2304_11021.oddCirc_take_mid_eq`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 211–263):
- Tables `\ref{table:330}` and `\ref{table:331}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

section OddCirculantBlocks

private lemma isAvoidingPair_copy_odd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u u' : V} {C₁ C₂ : G.Walk u u} (h : G.IsAvoidingPair C₁ C₂) (hu : u = u') :
    G.IsAvoidingPair (C₁.copy hu hu) (C₂.copy hu hu) := by
  subst hu; exact h

/-- An Eulerian circulant graph over an `AddCommGroup` is doubly Eulerian if vertex `0` admits an
avoiding Eulerian pair. -/
theorem circulant_doubly_of_zero_odd {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] (s : Set V) [DecidableRel (circulantGraph s).Adj]
    (heul : (circulantGraph s).IsEulerianGraph)
    (h0 : ∃ C₁ C₂ : (circulantGraph s).Walk 0 0, (circulantGraph s).IsAvoidingPair C₁ C₂) :
    (circulantGraph s).IsDoublyEulerian := by
  refine ⟨heul, fun v ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := h0
  let φ : circulantGraph s ≃g circulantGraph s :=
    { toFun := fun x ↦ x + v
      invFun := fun x ↦ x - v
      left_inv := fun x ↦ add_sub_cancel_right x v
      right_inv := fun x ↦ sub_add_cancel x v
      map_rel_iff' := by
        intro a b
        simp [circulantGraph_adj] }
  have hφ0 : φ 0 = v := zero_add v
  refine ⟨(C₁.map φ.toHom).copy hφ0 hφ0, (C₂.map φ.toHom).copy hφ0 hφ0, ?_⟩
  exact isAvoidingPair_copy_odd ⟨h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩ hφ0

private lemma zmod_val_nat_odd {n : ℕ} {k : ℕ} (hk : k < n) :
    ((k : ℕ) : ZMod n).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

/-- Distinct natural numbers strictly below `n` have distinct casts in `ZMod n`. -/
theorem zmod_nat_ne_odd {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_val_nat_odd ha, zmod_val_nat_odd hb] at hv
  exact hab hv

/-! ### Table `table:330`: Connection block `B` and its sum mod `n` -/

private def isPosGen (n c : ℕ) : Bool :=
  match n % 8 with
  | 1 =>
    if c ≤ 9 then c == 4 || c == 5 || c == 7
    else c % 4 == 1 || c % 4 == 2
  | 3 =>
    if c ≤ 9 then c == 4 || c == 7
    else c % 4 == 2 || c % 4 == 3
  | 5 =>
    (if c ≤ 9 then c == 5 || c == 6 || c == 7 || c == 9
     else c % 4 == 1 || c % 4 == 2) || (c == (n - 21) / 2)
  | 7 =>
    (if c ≤ 9 then c == 1 || c == 5 || c == 6 || c == 7
     else c % 4 == 2 || c % 4 == 3) || (c == (n - 15) / 2)
  | _ => false

private def termB (n c : ℕ) : ℤ :=
  if isPosGen n c then (c : ℤ) else -(c : ℤ)

private lemma termB_natAbs (n c : ℕ) : (termB n c).natAbs = c := by
  dsimp [termB]
  split_ifs <;> simp

private def midB (f : ℕ) : List ℤ :=
  (List.range (f - 5)).map fun j ↦ termB (2 * f + 3) (j + 4)

private lemma midB_length {f : ℕ} : (midB f).length = f - 5 := by
  simp [midB]

/-- Connection block `B` of length `f` from Table `table:330` for `n = 2 * f + 3`. -/
def oddCircBlockB (f : ℕ) : List ℤ :=
  [-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ midB f ++ [-(f : ℤ), 2, 3]

/-- `oddCircBlockB f` has length `f` when `5 ≤ f`. -/
theorem oddCircBlockB_length {f : ℕ} (hf : 5 ≤ f) : (oddCircBlockB f).length = f := by
  simp [oddCircBlockB, midB_length]
  omega

private lemma list_sum_map_range (m : ℕ) (g : ℕ → ℤ) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma sum_range_eq_of_eq (m : ℕ) (g₁ g₂ : ℕ → ℤ)
    (h : ∀ j < m, g₁ j = g₂ j) :
    ∑ j ∈ Finset.range m, g₁ j = ∑ j ∈ Finset.range m, g₂ j :=
  Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_range.mp hj)

private lemma sum_range_two_diff (m j₀ j₁ : ℕ) (hj₀ : j₀ < m) (hj₁ : j₁ < m) (hne : j₀ ≠ j₁)
    (g₁ g₂ : ℕ → ℤ) (h : ∀ j < m, j ≠ j₀ → j ≠ j₁ → g₁ j = g₂ j) :
    ∑ j ∈ Finset.range m, g₁ j =
      ∑ j ∈ Finset.range m, g₂ j + (g₁ j₀ - g₂ j₀) + (g₁ j₁ - g₂ j₁) := by
  have hm0 : j₀ ∈ Finset.range m := Finset.mem_range.mpr hj₀
  have hm1 : j₁ ∈ (Finset.range m).erase j₀ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hj₁⟩
  have h1 := Finset.add_sum_erase (Finset.range m) g₁ hm0
  have h2 := Finset.add_sum_erase (Finset.range m) g₂ hm0
  have h1' := Finset.add_sum_erase ((Finset.range m).erase j₀) g₁ hm1
  have h2' := Finset.add_sum_erase ((Finset.range m).erase j₀) g₂ hm1
  have hrest :
      ∑ j ∈ ((Finset.range m).erase j₀).erase j₁, g₁ j =
        ∑ j ∈ ((Finset.range m).erase j₀).erase j₁, g₂ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj_n1, hj_e0⟩ := Finset.mem_erase.mp hj
    obtain ⟨hj_n0, hj_m⟩ := Finset.mem_erase.mp hj_e0
    exact h j (Finset.mem_range.mp hj_m) hj_n0 hj_n1
  omega

private lemma isPosGen_step_mod8_1 {n c : ℕ} (hn : n % 8 = 1) :
    isPosGen (n + 8) c = isPosGen n c := by
  have hn' : (n + 8) % 8 = 1 := by omega
  simp [isPosGen, hn, hn']

private lemma isPosGen_step_mod8_3 {n c : ℕ} (hn : n % 8 = 3) :
    isPosGen (n + 8) c = isPosGen n c := by
  have hn' : (n + 8) % 8 = 3 := by omega
  simp [isPosGen, hn, hn']

private lemma isPosGen_step_mod8_5 {n c : ℕ} (hn : n % 8 = 5) (hn29 : 29 ≤ n)
    (hc0 : c ≠ (n - 21) / 2) (hc1 : c ≠ (n + 8 - 21) / 2) :
    isPosGen (n + 8) c = isPosGen n c := by
  have hn' : (n + 8) % 8 = 5 := by omega
  have hsub : n + 8 - 21 = n - 13 := by omega
  have ha : (c == (n - 21) / 2) = false := beq_false_of_ne hc0
  have hb : (c == (n - 13) / 2) = false := beq_false_of_ne (by omega)
  simp only [isPosGen, hn, hn', hsub, ha, hb, Bool.or_false]

private lemma isPosGen_step_mod8_7 {n c : ℕ} (hn : n % 8 = 7) (hn23 : 23 ≤ n)
    (hc0 : c ≠ (n - 15) / 2) (hc1 : c ≠ (n + 8 - 15) / 2) :
    isPosGen (n + 8) c = isPosGen n c := by
  have hn' : (n + 8) % 8 = 7 := by omega
  have hsub : n + 8 - 15 = n - 7 := by omega
  have ha : (c == (n - 15) / 2) = false := beq_false_of_ne hc0
  have hb : (c == (n - 7) / 2) = false := beq_false_of_ne (by omega)
  simp only [isPosGen, hn, hn', hsub, ha, hb, Bool.or_false]

private lemma termB_mod8_5_ne {m c : ℕ} (hm : m % 8 = 5) (hneq : c ≠ (m - 21) / 2)
    (hbig : 9 < c) :
    termB m c = if c % 4 == 1 || c % 4 == 2 then (c : ℤ) else -(c : ℤ) := by
  have hc9 : ¬ c ≤ 9 := by omega
  have hb : (c == (m - 21) / 2) = false := beq_false_of_ne hneq
  simp [termB, isPosGen, hm, hc9, hb]

private lemma termB_mod8_5_small_ne {m c : ℕ} (hm : m % 8 = 5) (hneq : c ≠ (m - 21) / 2)
    (h9 : c ≤ 9) (hc5 : c ≠ 5) (hc6 : c ≠ 6) (hc7 : c ≠ 7) (hc9 : c ≠ 9) :
    termB m c = -(c : ℤ) := by
  have hb : (c == (m - 21) / 2) = false := beq_false_of_ne hneq
  simp [termB, isPosGen, hm, h9, hc5, hc6, hc7, hc9, hb]

private lemma termB_mod8_7_ne {m c : ℕ} (hm : m % 8 = 7) (hneq : c ≠ (m - 15) / 2)
    (hbig : 9 < c) :
    termB m c = if c % 4 == 2 || c % 4 == 3 then (c : ℤ) else -(c : ℤ) := by
  have hc9 : ¬ c ≤ 9 := by omega
  have hb : (c == (m - 15) / 2) = false := beq_false_of_ne hneq
  simp [termB, isPosGen, hm, hc9, hb]

private lemma termB_mod8_7_small_ne {m c : ℕ} (hm : m % 8 = 7) (hneq : c ≠ (m - 15) / 2)
    (h9 : c ≤ 9) (hc1 : c ≠ 1) (hc5 : c ≠ 5) (hc6 : c ≠ 6) (hc7 : c ≠ 7) :
    termB m c = -(c : ℤ) := by
  have hb : (c == (m - 15) / 2) = false := beq_false_of_ne hneq
  simp [termB, isPosGen, hm, h9, hc1, hc5, hc6, hc7, hb]

private lemma midB_sum_succ4 {f : ℕ} (hf : 5 ≤ f) :
    (midB (f + 4)).sum =
      ((List.range (f - 5)).map fun j ↦ termB (2 * f + 3 + 8) (j + 4)).sum +
        (termB (2 * f + 3 + 8) (f - 1) + termB (2 * f + 3 + 8) f +
          termB (2 * f + 3 + 8) (f + 1) + termB (2 * f + 3 + 8) (f + 2)) := by
  have hn_step : 2 * (f + 4) + 3 = 2 * f + 3 + 8 := by omega
  have hr : f + 4 - 5 = (f - 5) + 4 := by omega
  dsimp [midB]
  rw [hn_step, hr, List.range_add, List.map_append, List.sum_append]
  congr 1
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]
  have h1 : f - 5 + 0 + 4 = f - 1 := by omega
  have h2 : f - 5 + 1 + 4 = f := by omega
  have h3 : f - 5 + 2 + 4 = f + 1 := by omega
  have h4 : f - 5 + 3 + 4 = f + 2 := by omega
  rw [h1, h2, h3, h4]

private lemma blockB_sum_formula (f : ℕ) :
    (oddCircBlockB f).sum =
      -(f - 1 : ℤ) + termB (2 * f + 3) 1 + (midB f).sum + (-(f : ℤ) + 5) := by
  simp only [oddCircBlockB, List.sum_append, List.sum_cons, List.sum_nil]
  ring

private lemma blockB_sum_succ4_formula (f : ℕ) :
    (oddCircBlockB (f + 4)).sum =
      -(f + 3 : ℤ) + termB (2 * f + 3 + 8) 1 + (midB (f + 4)).sum + (-(f : ℤ) + 1) := by
  have hn_step : 2 * (f + 4) + 3 = 2 * f + 3 + 8 := by omega
  have hf4 : ((f + 4 : ℕ) : ℤ) = (f : ℤ) + 4 := by omega
  simp only [oddCircBlockB, List.sum_append, List.sum_cons, List.sum_nil, hn_step, hf4]
  ring

private lemma blockB_sum_step_r0 {f : ℕ} (hf : 10 ≤ f) (hf4 : f % 4 = 0) :
    (oddCircBlockB (f + 4)).sum = (oddCircBlockB f).sum - 8 := by
  have hn8 : (2 * f + 3) % 8 = 3 := by omega
  have hn8' : (2 * f + 3 + 8) % 8 = 3 := by omega
  have h1 : termB (2 * f + 3 + 8) 1 = termB (2 * f + 3) 1 := by
    simp [termB, isPosGen_step_mod8_3 hn8]
  have hpref :
      ((List.range (f - 5)).map fun j ↦ termB (2 * f + 3 + 8) (j + 4)).sum = (midB f).sum := by
    dsimp [midB]
    rw [list_sum_map_range, list_sum_map_range]
    exact sum_range_eq_of_eq (f - 5) _ _ fun j _ ↦ by
      simp [termB, isPosGen_step_mod8_3 hn8]
  have ha : termB (2 * f + 3 + 8) (f - 1) = (f : ℤ) - 1 := by
    have hc10 : ¬ f - 1 ≤ 9 := by omega
    have hmod : (f - 1) % 4 = 3 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]; omega
  have hb : termB (2 * f + 3 + 8) f = -(f : ℤ) := by
    have hc10 : ¬ f ≤ 9 := by omega
    have hmod : f % 4 = 0 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]
  have hc : termB (2 * f + 3 + 8) (f + 1) = -((f : ℤ) + 1) := by
    have hc10 : ¬ f + 1 ≤ 9 := by omega
    have hmod : (f + 1) % 4 = 1 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]
  have hd : termB (2 * f + 3 + 8) (f + 2) = (f : ℤ) + 2 := by
    have hc10 : ¬ f + 2 ≤ 9 := by omega
    have hmod : (f + 2) % 4 = 2 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]
  rw [blockB_sum_succ4_formula, blockB_sum_formula f, midB_sum_succ4 (by omega),
    h1, hpref, ha, hb, hc, hd]
  omega

private lemma blockB_sum_step_r1 {f : ℕ} (hf : 10 ≤ f) (hf4 : f % 4 = 1) :
    (oddCircBlockB (f + 4)).sum = (oddCircBlockB f).sum := by
  let n := 2 * f + 3
  have hn_eq : n = 2 * f + 3 := rfl
  have hf13 : 13 ≤ f := by omega
  have hn8 : n % 8 = 5 := by dsimp [n]; omega
  have hn8' : (n + 8) % 8 = 5 := by omega
  have hn29 : 29 ≤ n := by dsimp [n]; omega
  have h1 : termB (n + 8) 1 = termB n 1 := by
    have ha : (1 : ℕ) ≠ (n - 21) / 2 := by rw [hn_eq]; omega
    have hb : (1 : ℕ) ≠ (n + 8 - 21) / 2 := by rw [hn_eq]; omega
    simp [termB, isPosGen_step_mod8_5 hn8 hn29 ha hb]
  have hpref :
      ((List.range (f - 5)).map fun j ↦ termB (n + 8) (j + 4)).sum = (midB f).sum + 8 := by
    dsimp [midB]
    change ((List.range (f - 5)).map fun j ↦ termB (n + 8) (j + 4)).sum =
      ((List.range (f - 5)).map fun j ↦ termB n (j + 4)).sum + 8
    rw [list_sum_map_range, list_sum_map_range]
    have hdiff := sum_range_two_diff (f - 5) (f - 13) (f - 9) (by omega) (by omega) (by omega)
      (fun j ↦ termB (n + 8) (j + 4)) (fun j ↦ termB n (j + 4)) fun j hj hj0 hj1 ↦ by
        have ha : j + 4 ≠ (n - 21) / 2 := by rw [hn_eq]; omega
        have hb : j + 4 ≠ (n + 8 - 21) / 2 := by rw [hn_eq]; omega
        simp [termB, isPosGen_step_mod8_5 hn8 hn29 ha hb]
    have hj0_new : termB (n + 8) (f - 13 + 4) = -((f - 9 : ℕ) : ℤ) := by
      rw [show f - 13 + 4 = f - 9 by omega]
      by_cases h9 : f - 9 ≤ 9
      · exact termB_mod8_5_small_ne hn8' (by rw [hn_eq]; omega) h9
          (by omega) (by omega) (by omega) (by omega)
      · rw [termB_mod8_5_ne hn8' (by rw [hn_eq]; omega) (by omega)]
        simp [show (f - 9) % 4 = 0 by omega]
    have hj0_old : termB n (f - 13 + 4) = ((f - 9 : ℕ) : ℤ) := by
      rw [show f - 13 + 4 = f - 9 by omega]
      have heq_iso : f - 9 = (n - 21) / 2 := by rw [hn_eq]; omega
      simp [termB, isPosGen, hn8, heq_iso]
    have hj1_new : termB (n + 8) (f - 9 + 4) = ((f - 5 : ℕ) : ℤ) := by
      rw [show f - 9 + 4 = f - 5 by omega]
      have heq_iso : f - 5 = (n + 8 - 21) / 2 := by rw [hn_eq]; omega
      simp [termB, isPosGen, hn8', heq_iso]
    have hj1_old : termB n (f - 9 + 4) = -((f - 5 : ℕ) : ℤ) := by
      rw [show f - 9 + 4 = f - 5 by omega]
      by_cases h9 : f - 5 ≤ 9
      · exact termB_mod8_5_small_ne hn8 (by rw [hn_eq]; omega) h9
          (by omega) (by omega) (by omega) (by omega)
      · rw [termB_mod8_5_ne hn8 (by rw [hn_eq]; omega) (by omega)]
        simp [show (f - 5) % 4 = 0 by omega]
    rw [hdiff, hj0_new, hj0_old, hj1_new, hj1_old]
    omega
  have ha : termB (n + 8) (f - 1) = -((f : ℤ) - 1) := by
    rw [termB_mod8_5_ne hn8' (by rw [hn_eq]; omega) (by omega)]
    simp [show (f - 1) % 4 = 0 by omega]; omega
  have hb : termB (n + 8) f = (f : ℤ) := by
    rw [termB_mod8_5_ne hn8' (by rw [hn_eq]; omega) (by omega)]
    simp [show f % 4 = 1 by omega]
  have hc : termB (n + 8) (f + 1) = (f : ℤ) + 1 := by
    rw [termB_mod8_5_ne hn8' (by rw [hn_eq]; omega) (by omega)]
    simp [show (f + 1) % 4 = 2 by omega]
  have hd : termB (n + 8) (f + 2) = -((f : ℤ) + 2) := by
    rw [termB_mod8_5_ne hn8' (by rw [hn_eq]; omega) (by omega)]
    simp [show (f + 2) % 4 = 3 by omega]
  rw [blockB_sum_succ4_formula, blockB_sum_formula f, midB_sum_succ4 (by omega)]
  change -(f + 3 : ℤ) + termB (n + 8) 1 +
      (((List.range (f - 5)).map fun j ↦ termB (n + 8) (j + 4)).sum +
        (termB (n + 8) (f - 1) + termB (n + 8) f + termB (n + 8) (f + 1) +
          termB (n + 8) (f + 2))) + (-(f : ℤ) + 1) =
    -(f - 1 : ℤ) + termB n 1 + (midB f).sum + (-(f : ℤ) + 5)
  rw [h1, hpref, ha, hb, hc, hd]
  omega

private lemma blockB_sum_step_r2 {f : ℕ} (hf : 10 ≤ f) (hf4 : f % 4 = 2) :
    (oddCircBlockB (f + 4)).sum = (oddCircBlockB f).sum := by
  let n := 2 * f + 3
  have hn_eq : n = 2 * f + 3 := rfl
  have hn8 : n % 8 = 7 := by dsimp [n]; omega
  have hn8' : (n + 8) % 8 = 7 := by omega
  have hn23 : 23 ≤ n := by dsimp [n]; omega
  have h1 : termB (n + 8) 1 = termB n 1 := by
    have ha : (1 : ℕ) ≠ (n - 15) / 2 := by rw [hn_eq]; omega
    have hb : (1 : ℕ) ≠ (n + 8 - 15) / 2 := by rw [hn_eq]; omega
    simp [termB, isPosGen_step_mod8_7 hn8 hn23 ha hb]
  have hpref :
      ((List.range (f - 5)).map fun j ↦ termB (n + 8) (j + 4)).sum = (midB f).sum + 8 := by
    dsimp [midB]
    change ((List.range (f - 5)).map fun j ↦ termB (n + 8) (j + 4)).sum =
      ((List.range (f - 5)).map fun j ↦ termB n (j + 4)).sum + 8
    rw [list_sum_map_range, list_sum_map_range]
    have hdiff := sum_range_two_diff (f - 5) (f - 10) (f - 6) (by omega) (by omega) (by omega)
      (fun j ↦ termB (n + 8) (j + 4)) (fun j ↦ termB n (j + 4)) fun j hj hj0 hj1 ↦ by
        have ha : j + 4 ≠ (n - 15) / 2 := by rw [hn_eq]; omega
        have hb : j + 4 ≠ (n + 8 - 15) / 2 := by rw [hn_eq]; omega
        simp [termB, isPosGen_step_mod8_7 hn8 hn23 ha hb]
    have hj0_new : termB (n + 8) (f - 10 + 4) = -((f - 6 : ℕ) : ℤ) := by
      rw [show f - 10 + 4 = f - 6 by omega]
      by_cases h9 : f - 6 ≤ 9
      · exact termB_mod8_7_small_ne hn8' (by rw [hn_eq]; omega) h9
          (by omega) (by omega) (by omega) (by omega)
      · rw [termB_mod8_7_ne hn8' (by rw [hn_eq]; omega) (by omega)]
        simp [show (f - 6) % 4 = 0 by omega]
    have hj0_old : termB n (f - 10 + 4) = ((f - 6 : ℕ) : ℤ) := by
      rw [show f - 10 + 4 = f - 6 by omega]
      have heq_iso : f - 6 = (n - 15) / 2 := by rw [hn_eq]; omega
      simp [termB, isPosGen, hn8, heq_iso]
    have hj1_new : termB (n + 8) (f - 6 + 4) = ((f - 2 : ℕ) : ℤ) := by
      rw [show f - 6 + 4 = f - 2 by omega]
      have heq_iso : f - 2 = (n + 8 - 15) / 2 := by rw [hn_eq]; omega
      simp [termB, isPosGen, hn8', heq_iso]
    have hj1_old : termB n (f - 6 + 4) = -((f - 2 : ℕ) : ℤ) := by
      rw [show f - 6 + 4 = f - 2 by omega]
      by_cases h9 : f - 2 ≤ 9
      · exact termB_mod8_7_small_ne hn8 (by rw [hn_eq]; omega) h9
          (by omega) (by omega) (by omega) (by omega)
      · rw [termB_mod8_7_ne hn8 (by rw [hn_eq]; omega) (by omega)]
        simp [show (f - 2) % 4 = 0 by omega]
    rw [hdiff, hj0_new, hj0_old, hj1_new, hj1_old]
    omega
  have ha : termB (n + 8) (f - 1) = -((f : ℤ) - 1) := by
    by_cases h9 : f - 1 ≤ 9
    · have := termB_mod8_7_small_ne hn8' (by rw [hn_eq]; omega) h9
        (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [termB_mod8_7_ne hn8' (by rw [hn_eq]; omega) (by omega)]
      simp [show (f - 1) % 4 = 1 by omega]; omega
  have hb : termB (n + 8) f = (f : ℤ) := by
    rw [termB_mod8_7_ne hn8' (by rw [hn_eq]; omega) (by omega)]
    simp [show f % 4 = 2 by omega]
  have hc : termB (n + 8) (f + 1) = (f : ℤ) + 1 := by
    rw [termB_mod8_7_ne hn8' (by rw [hn_eq]; omega) (by omega)]
    simp [show (f + 1) % 4 = 3 by omega]
  have hd : termB (n + 8) (f + 2) = -((f : ℤ) + 2) := by
    rw [termB_mod8_7_ne hn8' (by rw [hn_eq]; omega) (by omega)]
    simp [show (f + 2) % 4 = 0 by omega]
  rw [blockB_sum_succ4_formula, blockB_sum_formula f, midB_sum_succ4 (by omega)]
  change -(f + 3 : ℤ) + termB (n + 8) 1 +
      (((List.range (f - 5)).map fun j ↦ termB (n + 8) (j + 4)).sum +
        (termB (n + 8) (f - 1) + termB (n + 8) f + termB (n + 8) (f + 1) +
          termB (n + 8) (f + 2))) + (-(f : ℤ) + 1) =
    -(f - 1 : ℤ) + termB n 1 + (midB f).sum + (-(f : ℤ) + 5)
  rw [h1, hpref, ha, hb, hc, hd]
  omega

private lemma blockB_sum_step_r3 {f : ℕ} (hf : 10 ≤ f) (hf4 : f % 4 = 3) :
    (oddCircBlockB (f + 4)).sum = (oddCircBlockB f).sum - 8 := by
  have hn8 : (2 * f + 3) % 8 = 1 := by omega
  have hn8' : (2 * f + 3 + 8) % 8 = 1 := by omega
  have h1 : termB (2 * f + 3 + 8) 1 = termB (2 * f + 3) 1 := by
    simp [termB, isPosGen_step_mod8_1 hn8]
  have hpref :
      ((List.range (f - 5)).map fun j ↦ termB (2 * f + 3 + 8) (j + 4)).sum = (midB f).sum := by
    dsimp [midB]
    rw [list_sum_map_range, list_sum_map_range]
    exact sum_range_eq_of_eq (f - 5) _ _ fun j _ ↦ by
      simp [termB, isPosGen_step_mod8_1 hn8]
  have ha : termB (2 * f + 3 + 8) (f - 1) = (f : ℤ) - 1 := by
    have hc10 : ¬ f - 1 ≤ 9 := by omega
    have hmod : (f - 1) % 4 = 2 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]; omega
  have hb : termB (2 * f + 3 + 8) f = -(f : ℤ) := by
    have hc10 : ¬ f ≤ 9 := by omega
    have hmod : f % 4 = 3 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]
  have hc : termB (2 * f + 3 + 8) (f + 1) = -((f : ℤ) + 1) := by
    have hc10 : ¬ f + 1 ≤ 9 := by omega
    have hmod : (f + 1) % 4 = 0 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]
  have hd : termB (2 * f + 3 + 8) (f + 2) = (f : ℤ) + 2 := by
    have hc10 : ¬ f + 2 ≤ 9 := by omega
    have hmod : (f + 2) % 4 = 1 := by omega
    simp [termB, isPosGen, hn8', hc10, hmod]
  rw [blockB_sum_succ4_formula, blockB_sum_formula f, midB_sum_succ4 (by omega),
    h1, hpref, ha, hb, hc, hd]
  omega

private lemma blockB_sum_step {f : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockB (f + 4)).sum =
      if (2 * f + 3) % 8 = 1 ∨ (2 * f + 3) % 8 = 3 then (oddCircBlockB f).sum - 8
      else (oddCircBlockB f).sum := by
  have hf_mod : f % 4 = 0 ∨ f % 4 = 1 ∨ f % 4 = 2 ∨ f % 4 = 3 := by omega
  rcases hf_mod with hf4 | hf4 | hf4 | hf4
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by omega)) h]
    exact blockB_sum_step_r0 hf hf4
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact blockB_sum_step_r1 hf hf4
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact blockB_sum_step_r2 hf hf4
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by omega)) h]
    exact blockB_sum_step_r3 hf hf4

private lemma blockB_sum_eq {f : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockB f).sum =
      if (2 * f + 3) % 8 = 1 ∨ (2 * f + 3) % 8 = 3 then
        1 - ((2 * f + 3 : ℕ) : ℤ)
      else 1 := by
  induction f using Nat.strong_induction_on with
  | ind f ih =>
    rcases le_or_gt f 13 with hle | hgt
    · interval_cases f <;> decide
    · have hf' : 10 ≤ f - 4 := by omega
      have heq : f = (f - 4) + 4 := by omega
      rw [heq, blockB_sum_step hf', ih (f - 4) (by omega) hf']
      have hmod : (2 * (f - 4) + 3) % 8 = (2 * ((f - 4) + 4) + 3) % 8 := by omega
      split_ifs <;> omega

private lemma blockB_sum_zmod {f : ℕ} (hf : 10 ≤ f) :
    ((oddCircBlockB f).sum : ZMod (2 * f + 3)) = 1 := by
  have hs := blockB_sum_eq hf
  split_ifs at hs
  · rw [hs]
    simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast, ZMod.natCast_self, sub_zero]
  · rw [hs]; simp

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst hl; rfl

private lemma getElem_append_right_of_eq {α : Type*} {l₁ l₂ : List α} {n p : ℕ}
    (hlen : l₁.length = n) (hnp : n ≤ p) (hp : p < (l₁ ++ l₂).length)
    (hp' : p - n < l₂.length) :
    (l₁ ++ l₂)[p]'hp = l₂[p - n]'hp' := by
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

/-- Every `k ∈ {1, ..., f}` occurs up to sign at some index `j < f` of `oddCircBlockB f`. -/
theorem oddCircBlockB_mem_abs {f : ℕ} (hf : 10 ≤ f) {k : ℕ} (hk1 : 1 ≤ k) (hkf : k ≤ f) :
    ∃ (j : ℕ) (hj : j < f),
      (oddCircBlockB f)[j]'(by rw [oddCircBlockB_length (by omega)]; exact hj) = (k : ℤ) ∨
        (oddCircBlockB f)[j]'(by rw [oddCircBlockB_length (by omega)]; exact hj) = -(k : ℤ) := by
  have hlen : (oddCircBlockB f).length = f := oddCircBlockB_length (by omega)
  have hlen_pre : ([-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ midB f).length = f - 3 := by
    simp [midB_length]; omega
  have hmid : ∀ j (hj : j < f - 5),
      (oddCircBlockB f)[j + 2]'(by rw [hlen]; omega) = termB (2 * f + 3) (j + 4) := fun j hj ↦ by
    have hcon := list_getElem_congr
      (show oddCircBlockB f =
        [-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ (midB f ++ [-(f : ℤ), 2, 3]) by
        simp [oddCircBlockB]) (j + 2)
      (by rw [hlen]; omega) (by simp [midB_length]; omega)
    rw [hcon, List.getElem_append_right (by simp)]
    have hpre : [-(f - 1 : ℤ), termB (2 * f + 3) 1].length = 2 := rfl
    simp only [hpre, Nat.add_sub_cancel]
    rw [List.getElem_append_left (by rw [midB_length]; exact hj)]
    simp [midB]
  rcases eq_or_ne k (f - 1) with hk_eq | hk_f1
  · refine ⟨0, by omega, Or.inr ?_⟩
    have h0 : (oddCircBlockB f)[0]'(by rw [hlen]; omega) = -(f - 1 : ℤ) := rfl
    rw [h0, hk_eq]
    omega
  rcases eq_or_ne k 1 with rfl | hk_1
  · refine ⟨1, by omega, ?_⟩
    have hb1 : (oddCircBlockB f)[1]'(by rw [hlen]; omega) = termB (2 * f + 3) 1 := rfl
    rw [hb1]
    dsimp [termB]
    split_ifs <;> simp
  rcases eq_or_ne k f with hk_eq | hk_f
  · refine ⟨f - 3, by omega, Or.inr ?_⟩
    have hpre : oddCircBlockB f =
        ([-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ midB f) ++ [-(f : ℤ), 2, 3] := rfl
    have hcon := list_getElem_congr hpre (f - 3)
      (by rw [hlen]; omega) (by rw [List.length_append, hlen_pre]; simp)
    rw [hcon, getElem_append_right_of_eq hlen_pre le_rfl _ (by simp)]
    simp only [Nat.sub_self]; rw [hk_eq]
    rfl
  rcases eq_or_ne k 2 with rfl | hk_2
  · refine ⟨f - 2, by omega, Or.inl ?_⟩
    have hpre : oddCircBlockB f =
        ([-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ midB f) ++ [-(f : ℤ), 2, 3] := rfl
    have hcon := list_getElem_congr hpre (f - 2)
      (by rw [hlen]; omega) (by rw [List.length_append, hlen_pre]; simp; omega)
    rw [hcon, getElem_append_right_of_eq hlen_pre (by omega) _ (by simp; omega)]
    have hidx : f - 2 - (f - 3) = 1 := by omega
    simp only [hidx]; rfl
  rcases eq_or_ne k 3 with rfl | hk_3
  · refine ⟨f - 1, by omega, Or.inl ?_⟩
    have hpre : oddCircBlockB f =
        ([-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ midB f) ++ [-(f : ℤ), 2, 3] := rfl
    have hcon := list_getElem_congr hpre (f - 1)
      (by rw [hlen]; omega) (by rw [List.length_append, hlen_pre]; simp; omega)
    rw [hcon, getElem_append_right_of_eq hlen_pre (by omega) _ (by simp; omega)]
    have hidx : f - 1 - (f - 3) = 2 := by omega
    simp only [hidx]; rfl
  have hk4 : 4 ≤ k ∧ k ≤ f - 2 := by omega
  refine ⟨k - 2, by omega, ?_⟩
  have hidx_eq : (oddCircBlockB f)[k - 2]'(by rw [hlen]; omega) =
      (oddCircBlockB f)[(k - 4) + 2]'(by rw [hlen]; omega) := by
    congr 1; omega
  rw [hidx_eq, hmid (k - 4) (by omega), show k - 4 + 4 = k by omega]
  dsimp [termB]
  split_ifs <;> simp

/-! ### `walkFromSteps` and block-concatenation helpers -/

/-- Build a walk in `consecutiveCirculant n f` starting at `u` from an integer step list `ds`. -/
def walkFromSteps {n f : ℕ} (u : ZMod n) :
    (ds : List ℤ) → (∀ d ∈ ds, (consecutiveCirculant n f).Adj 0 (d : ZMod n)) →
    (consecutiveCirculant n f).Walk u (u + (ds.sum : ZMod n))
  | [], _ => Walk.copy Walk.nil rfl (by simp)
  | d :: ds, h =>
    have h0 : (consecutiveCirculant n f).Adj u (u + (d : ZMod n)) := by
      have h0d := h d (.head _)
      rw [consecutiveCirculant_adj] at h0d ⊢
      refine ⟨fun heq ↦ h0d.1 (by linear_combination heq), ?_⟩
      simpa using h0d.2
    have rest := walkFromSteps (u + (d : ZMod n)) ds (fun x hx ↦ h x (.tail _ hx))
    Walk.copy (Walk.cons h0 rest) rfl (by simp [add_assoc])

/-- Length of `walkFromSteps u ds h` equals `ds.length`. -/
theorem walkFromSteps_length {n f : ℕ} (u : ZMod n) (ds : List ℤ)
    (h : ∀ d ∈ ds, (consecutiveCirculant n f).Adj 0 (d : ZMod n)) :
    (walkFromSteps u ds h).length = ds.length := by
  induction ds generalizing u with
  | nil => rw [walkFromSteps, Walk.length_copy]; rfl
  | cons d ds ih =>
    rw [walkFromSteps, Walk.length_copy, Walk.length_cons, List.length_cons,
      ih (u + (d : ZMod n)) _]

/-- Vertex `k` of `walkFromSteps u ds h` is `u + (ds.take k).sum`. -/
theorem walkFromSteps_getVert {n f : ℕ} (u : ZMod n) (ds : List ℤ)
    (h : ∀ d ∈ ds, (consecutiveCirculant n f).Adj 0 (d : ZMod n)) (k : ℕ) :
    (walkFromSteps u ds h).getVert k = u + ((ds.take k).sum : ZMod n) := by
  induction ds generalizing u k with
  | nil =>
    rw [walkFromSteps, Walk.getVert_copy]; simp
  | cons d ds ih =>
    cases k with
    | zero => rw [walkFromSteps, Walk.getVert_copy]; simp
    | succ k' =>
      rw [walkFromSteps, Walk.getVert_copy, Walk.getVert_cons_succ, ih (u + (d : ZMod n)) _ k']
      simp only [List.take_succ_cons, List.sum_cons, Int.cast_add]
      ring

/-- Edge `i` of `walkFromSteps u ds h` connects the `i`-th partial sum to `ds[i]` further on. -/
theorem walkFromSteps_getElem_edges {n f : ℕ} (u : ZMod n) (ds : List ℤ)
    (h : ∀ d ∈ ds, (consecutiveCirculant n f).Adj 0 (d : ZMod n))
    (i : ℕ) (hi : i < (walkFromSteps u ds h).edges.length) :
    (walkFromSteps u ds h).edges[i]'hi =
      s(u + ((ds.take i).sum : ZMod n),
        u + ((ds.take i).sum : ZMod n) + ((ds[i]'(by
          rw [Walk.length_edges, walkFromSteps_length] at hi; exact hi) : ℤ) : ZMod n)) := by
  have hi_len : i < (walkFromSteps u ds h).length := by rwa [Walk.length_edges] at hi
  rw [Walk.getElem_edges, walkFromSteps_getVert, walkFromSteps_getVert]
  have hi_ds : i < ds.length := by rwa [walkFromSteps_length] at hi_len
  rw [List.take_add_one, List.getElem?_eq_getElem hi_ds, Option.toList_some, List.sum_append,
    List.sum_singleton, Int.cast_add]
  congr 1
  ring

/-- Any integer step `d` with `1 ≤ d.natAbs ≤ f` gives an edge from `0` in
`consecutiveCirculant (2 * f + 3) f`. -/
theorem consec_adj_of_natAbs {f : ℕ} (hf : 1 ≤ f) {d : ℤ}
    (h1 : 1 ≤ d.natAbs) (hf2 : d.natAbs ≤ f) :
    (consecutiveCirculant (2 * f + 3) f).Adj 0 (d : ZMod (2 * f + 3)) := by
  rw [consecutiveCirculant_adj]
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  have hne : (0 : ZMod (2 * f + 3)) ≠ (d : ZMod (2 * f + 3)) := by
    rcases Int.natAbs_eq d with hd | hd <;> rw [hd]
    · simpa using
        (zmod_nat_ne_odd (a := d.natAbs) (b := 0) (by omega) (by omega) (by omega)).symm
    · intro heq
      have h0 : ((d.natAbs : ℕ) : ZMod (2 * f + 3)) = ((0 : ℕ) : ZMod (2 * f + 3)) := by
        have h' : (-(d.natAbs : ZMod (2 * f + 3))) = 0 := by simpa using heq.symm
        simpa using neg_eq_zero.mp h'
      exact zmod_nat_ne_odd (a := d.natAbs) (b := 0) (by omega) (by omega) (by omega) h0
  refine ⟨hne, d.natAbs, h1, hf2, ?_⟩
  rcases Int.natAbs_eq d with hd | hd <;> rw [hd]
  · exact Or.inr (Or.inr (Or.inl (by simp)))
  · exact Or.inr (Or.inr (Or.inr (by simp)))

/-- Length of `m` concatenated blocks of uniform length `f`. -/
theorem flatten_range_length {α : Type*} (m f : ℕ) (blk : ℕ → List α)
    (hlen : ∀ b < m, (blk b).length = f) :
    ((List.range m).map blk).flatten.length = m * f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append,
      ih (fun b hb ↦ hlen b (Nat.lt_succ_of_lt hb)), hlen m (Nat.lt_succ_self m)]
    ring

/-- Prefix of length `b * f + p` (`p ≤ f`) of concatenated length-`f` blocks. -/
theorem flatten_range_take {α : Type*} (m f : ℕ) (blk : ℕ → List α)
    (hlen : ∀ b < m, (blk b).length = f) {b p : ℕ} (hb : b < m) (hp : p ≤ f) :
    ((List.range m).map blk).flatten.take (b * f + p) =
      ((List.range b).map blk).flatten ++ (blk b).take p := by
  induction m generalizing b with
  | zero => exact absurd hb (Nat.not_lt_zero _)
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hbm | rfl
    · have hle : b * f + p ≤ ((List.range m).map blk).flatten.length := by
        rw [flatten_range_length m f blk (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk))]
        have : b + 1 ≤ m := hbm
        nlinarith
      rw [List.take_append_of_le_length hle]
      exact ih (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk)) hbm
    · have hlen_b : ((List.range b).map blk).flatten.length = b * f :=
        flatten_range_length b f blk (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk))
      rw [List.take_append, List.take_of_length_le (by omega), hlen_b, Nat.add_sub_cancel_left]

/-- Entry at index `b * f + p` (`p < f`) of concatenated length-`f` blocks. -/
theorem flatten_range_getElem {α : Type*} (m f : ℕ) (blk : ℕ → List α)
    (hlen : ∀ b < m, (blk b).length = f) {b p : ℕ} (hb : b < m) (hp : p < f) :
    ((List.range m).map blk).flatten[b * f + p]'(by
      rw [flatten_range_length m f blk hlen]
      nlinarith) = (blk b)[p]'(by rw [hlen b hb]; exact hp) := by
  induction m generalizing b with
  | zero => exact absurd hb (Nat.not_lt_zero _)
  | succ m ih =>
    have hsplit : ((List.range (m + 1)).map blk).flatten =
        ((List.range m).map blk).flatten ++ blk m := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
    have hcon := list_getElem_congr hsplit (b * f + p)
      (by rw [flatten_range_length (m + 1) f blk hlen]; nlinarith)
      (by
        rw [List.length_append, flatten_range_length m f blk
          (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk)), hlen m (Nat.lt_succ_self m)]
        nlinarith)
    rw [hcon]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hbm | rfl
    · have hlt : b * f + p < ((List.range m).map blk).flatten.length := by
        rw [flatten_range_length m f blk (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk))]
        have : b + 1 ≤ m := hbm
        nlinarith
      rw [List.getElem_append_left hlt]
      exact ih (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk)) hbm
    · have hlen_b : ((List.range b).map blk).flatten.length = b * f :=
        flatten_range_length b f blk (fun k hk ↦ hlen k (Nat.lt_succ_of_lt hk))
      rw [List.getElem_append_right (by omega)]
      have hidx : b * f + p - ((List.range b).map blk).flatten.length = p := by omega
      simp_rw [hidx]

private lemma flatten_range_sum (m : ℕ) (blk : ℕ → List ℤ) :
    ((List.range m).map blk).flatten.sum = ∑ b ∈ Finset.range m, (blk b).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.sum_append, Finset.sum_range_succ, ih]

/-! ### Table `table:331` blocks for `C₂` and prefix/entry lemmas -/

/-- Block `b` (0-indexed) of circuit `C₂` from Table `table:331` for `n = 2 * f + 3`. -/
def oddCircBlockC2 (f b : ℕ) : List ℤ :=
  let n := 2 * f + 3
  let t1 := termB n 1
  let mid := midB f
  if b = 0 then [2, t1] ++ mid ++ [-(f : ℤ), 2, 3]
  else if b ≤ f + 5 then oddCircBlockB f
  else if b ≤ f + 7 then [-(f - 1 : ℤ), t1] ++ mid ++ [-(f - 1 : ℤ), 2, 2]
  else if b ≤ 2 * f - 1 then [-(f - 1 : ℤ), t1] ++ mid ++ [-(f : ℤ), 3, 2]
  else if b = 2 * f then [-(f - 1 : ℤ), t1] ++ mid ++ [-(f : ℤ), 3, 3]
  else if b = 2 * f + 1 then [-(f : ℤ), t1] ++ mid ++ [-(f : ℤ), 3, 3]
  else [-(f : ℤ), t1] ++ mid ++ [-(f : ℤ), 3, -(f - 1 : ℤ)]

/-- `oddCircBlockC2 f b` has length `f` when `10 ≤ f`. -/
theorem oddCircBlockC2_length {f : ℕ} (hf : 10 ≤ f) (b : ℕ) :
    (oddCircBlockC2 f b).length = f := by
  dsimp [oddCircBlockC2]
  split_ifs <;> simp [oddCircBlockB, midB_length] <;> omega

/-- Every entry `d` of `oddCircBlockC2 f b` satisfies `1 ≤ d.natAbs ≤ f`. -/
theorem oddCircBlockC2_mem_natAbs {f : ℕ} (hf : 10 ≤ f) (b : ℕ) {d : ℤ}
    (hd : d ∈ oddCircBlockC2 f b) : 1 ≤ d.natAbs ∧ d.natAbs ≤ f := by
  have hblock : ∀ x ∈ oddCircBlockB f, 1 ≤ x.natAbs ∧ x.natAbs ≤ f := by
    intro x hx
    simp only [oddCircBlockB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl) | hx) | (rfl | rfl | rfl)
    · constructor <;> omega
    · rw [termB_natAbs]; omega
    · simp only [midB, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [termB_natAbs]; omega
    · constructor <;> omega
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hmid : ∀ x ∈ midB f, 1 ≤ x.natAbs ∧ x.natAbs ≤ f := fun x hx ↦
    hblock x (by simp [oddCircBlockB, hx])
  dsimp [oddCircBlockC2] at hd
  split_ifs at hd
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | hx | rfl | rfl | rfl <;>
      first | exact ⟨by omega, by omega⟩ | (rw [termB_natAbs]; omega) | exact hmid _ hx
  · exact hblock d hd
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | hx | rfl | rfl | rfl <;>
      first | exact ⟨by omega, by omega⟩ | (rw [termB_natAbs]; omega) | exact hmid _ hx
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | hx | rfl | rfl | rfl <;>
      first | exact ⟨by omega, by omega⟩ | (rw [termB_natAbs]; omega) | exact hmid _ hx
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | hx | rfl | rfl | rfl <;>
      first | exact ⟨by omega, by omega⟩ | (rw [termB_natAbs]; omega) | exact hmid _ hx
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | hx | rfl | rfl | rfl <;>
      first | exact ⟨by omega, by omega⟩ | (rw [termB_natAbs]; omega) | exact hmid _ hx
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | hx | rfl | rfl | rfl <;>
      first | exact ⟨by omega, by omega⟩ | (rw [termB_natAbs]; omega) | exact hmid _ hx

/-- Every entry `d` of `oddCircBlockB f` satisfies `1 ≤ d.natAbs ≤ f`. -/
theorem oddCircBlockB_mem_natAbs {f : ℕ} (hf : 10 ≤ f) {d : ℤ} (hd : d ∈ oddCircBlockB f) :
    1 ≤ d.natAbs ∧ d.natAbs ≤ f := by
  have heq : oddCircBlockB f = oddCircBlockC2 f 1 := by
    simp only [oddCircBlockC2, one_ne_zero, ↓reduceIte, show (1 : ℕ) ≤ f + 5 by omega]
  exact oddCircBlockC2_mem_natAbs hf 1 (heq ▸ hd)

private lemma blk_sum_zmod_form {f : ℕ} (hf : 10 ≤ f) (a x y z : ℤ) :
    ((a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z])).sum : ZMod (2 * f + 3)) =
      (a : ZMod (2 * f + 3)) + (x : ZMod (2 * f + 3)) + (y : ZMod (2 * f + 3)) +
        (z : ZMod (2 * f + 3)) + (2 * (f : ZMod (2 * f + 3)) - 5) := by
  have hsumB := blockB_sum_formula f
  have hdiff : (a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z])).sum =
      (oddCircBlockB f).sum + a + (f - 1 : ℤ) + x + y + z + (f : ℤ) - 5 := by
    simp only [List.sum_cons, List.sum_append, List.sum_nil]
    rw [hsumB]
    ring
  have hcast := congrArg (Int.cast (R := ZMod (2 * f + 3))) hdiff
  rw [hcast]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
    blockB_sum_zmod hf]
  ring

private lemma blkC2_sum_zmod {f : ℕ} (hf : 10 ≤ f) (b : ℕ) :
    ((oddCircBlockC2 f b).sum : ZMod (2 * f + 3)) =
      if b = 0 then ((f + 2 : ℕ) : ZMod (2 * f + 3))
      else if b ≤ 2 * f - 1 then 1
      else if b = 2 * f then 2
      else if b = 2 * f + 1 then 1
      else -((f + 1 : ℕ) : ZMod (2 * f + 3)) := by
  dsimp [oddCircBlockC2]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [↓reduceIte]
    rw [blk_sum_zmod_form hf]
    push_cast; ring
  · by_cases hbf5 : b ≤ f + 5
    · simp only [hb0, hbf5, ↓reduceIte, show b ≤ 2 * f - 1 by omega]
      exact blockB_sum_zmod hf
    · by_cases hbf7 : b ≤ f + 7
      · simp only [hb0, hbf5, hbf7, ↓reduceIte, show b ≤ 2 * f - 1 by omega]
        rw [blk_sum_zmod_form hf]
        push_cast; ring
      · by_cases hbf2 : b ≤ 2 * f - 1
        · simp only [hb0, hbf5, hbf7, hbf2, ↓reduceIte]
          rw [blk_sum_zmod_form hf]
          push_cast; ring
        · rcases eq_or_ne b (2 * f) with rfl | hb2f
          · simp only [hb0, hbf5, hbf7, hbf2, ↓reduceIte]
            rw [blk_sum_zmod_form hf]
            push_cast; ring
          · rcases eq_or_ne b (2 * f + 1) with rfl | hb2f1
            · simp only [hb0, hbf5, hbf7, hbf2, hb2f, ↓reduceIte]
              rw [blk_sum_zmod_form hf]
              push_cast; ring
            · simp only [hb0, hbf5, hbf7, hbf2, hb2f, hb2f1, ↓reduceIte]
              rw [blk_sum_zmod_form hf]
              push_cast; ring

/-- Starting vertex in `ZMod (2 * f + 3)` of block `b` in circuit `C₂`. -/
theorem oddCircSum_blkC2_prefix_zmod {f : ℕ} (hf : 10 ≤ f) (b : ℕ) (hb : b ≤ 2 * f + 3) :
    (((List.range b).map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) =
      if b = 0 then 0
      else if b ≤ 2 * f then ((b + f + 1 : ℕ) : ZMod (2 * f + 3))
      else if b = 2 * f + 1 then ((f : ℕ) : ZMod (2 * f + 3))
      else if b = 2 * f + 2 then ((f + 1 : ℕ) : ZMod (2 * f + 3))
      else 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.sum_append, Int.cast_add, ih (by omega), blkC2_sum_zmod hf b]
    have h0 : ((2 * f + 3 : ℕ) : ZMod (2 * f + 3)) = 0 := ZMod.natCast_self _
    rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
    · simp only [↓reduceIte, zero_add, one_ne_zero, show 1 ≤ 2 * f by omega]
      push_cast; ring
    · by_cases hb2f1 : b ≤ 2 * f - 1
      · have hb1 : b ≠ 0 := by omega
        have hb2 : b ≤ 2 * f := by omega
        have hb3 : b + 1 ≠ 0 := by omega
        have hb4 : b + 1 ≤ 2 * f := by omega
        simp only [hb1, hb2, hb2f1, hb3, hb4, ↓reduceIte]
        push_cast; ring
      · rcases eq_or_ne b (2 * f) with rfl | hb2f
        · have h1 : 2 * f ≠ 0 := by omega
          have h2 : ¬ 2 * f ≤ 2 * f - 1 := by omega
          have h3 : 2 * f + 1 ≠ 0 := by omega
          have h4 : ¬ 2 * f + 1 ≤ 2 * f := by omega
          simp only [h1, le_refl, h2, h3, h4, ↓reduceIte]
          push_cast at h0 ⊢
          linear_combination h0
        · rcases eq_or_ne b (2 * f + 1) with rfl | hb2f_1
          · have h1 : 2 * f + 1 ≠ 0 := by omega
            have h2 : ¬ 2 * f + 1 ≤ 2 * f := by omega
            have h3 : ¬ 2 * f + 1 ≤ 2 * f - 1 := by omega
            have h4 : 2 * f + 1 ≠ 2 * f := by omega
            have h5 : 2 * f + 1 + 1 ≠ 0 := by omega
            have h6 : ¬ 2 * f + 1 + 1 ≤ 2 * f := by omega
            have h7 : 2 * f + 1 + 1 ≠ 2 * f + 1 := by omega
            simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
            push_cast; ring
          · have hb2f_2 : b = 2 * f + 2 := by omega
            subst hb2f_2
            have h1 : 2 * f + 2 ≠ 0 := by omega
            have h2 : ¬ 2 * f + 2 ≤ 2 * f := by omega
            have h3 : ¬ 2 * f + 2 ≤ 2 * f - 1 := by omega
            have h4 : 2 * f + 2 ≠ 2 * f := by omega
            have h5 : 2 * f + 2 ≠ 2 * f + 1 := by omega
            have h6 : 2 * f + 2 + 1 ≠ 0 := by omega
            have h7 : ¬ 2 * f + 2 + 1 ≤ 2 * f := by omega
            have h8 : 2 * f + 2 + 1 ≠ 2 * f + 1 := by omega
            have h9 : 2 * f + 2 + 1 ≠ 2 * f + 2 := by omega
            simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
            push_cast; ring

/-- Starting vertex in `ZMod (2 * f + 3)` of block `b` in circuit `C₁`. -/
theorem oddCircSum_blockB_prefix_zmod {f : ℕ} (hf : 10 ≤ f) (b : ℕ) :
    (((List.range b).map (fun _ ↦ oddCircBlockB f)).flatten.sum : ZMod (2 * f + 3)) =
      (b : ZMod (2 * f + 3)) := by
  rw [flatten_range_sum]
  simp [blockB_sum_zmod hf]

/-- Prefix-sum difference between `oddCircBlockC2 f b` and `oddCircBlockB f` for `1 ≤ p ≤ f - 3`.
-/
theorem oddCirc_take_mid_eq {f b p : ℕ} (hf : 10 ≤ f) (hb : b < 2 * f + 3)
    (hp1 : 1 ≤ p) (hp_mid : p ≤ f - 3) :
    ((oddCircBlockC2 f b).take p).sum - ((oddCircBlockB f).take p).sum =
      if b = 0 then (f + 1 : ℤ)
      else if b ≤ 2 * f then 0
      else -1 := by
  have hp_sub : p = (p - 1) + 1 := by omega
  have hmid_take_gen : ∀ a x y z : ℤ,
      (([a, termB (2 * f + 3) 1] ++ midB f ++ [x, y, z]).take p).sum =
        a + (([termB (2 * f + 3) 1] ++ midB f).take (p - 1)).sum := by
    intro a x y z
    have hcons : [a, termB (2 * f + 3) 1] ++ midB f ++ [x, y, z] =
        a :: (([termB (2 * f + 3) 1] ++ midB f) ++ [x, y, z]) := by simp
    conv_lhs => rw [hp_sub, hcons, List.take_succ_cons, List.sum_cons]
    congr 1
    have hlen : ([termB (2 * f + 3) 1] ++ midB f).length = f - 4 := by
      simp [midB_length]; omega
    rw [List.take_append_of_le_length (by omega)]
  have hB : ((oddCircBlockB f).take p).sum =
      -(f - 1 : ℤ) + (([termB (2 * f + 3) 1] ++ midB f).take (p - 1)).sum :=
    hmid_take_gen _ _ _ _
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [oddCircBlockC2, ↓reduceIte]
    rw [hmid_take_gen, hB]; omega
  · by_cases hbf5 : b ≤ f + 5
    · simp only [oddCircBlockC2, hb0, hbf5, ↓reduceIte, show b ≤ 2 * f by omega, sub_self]
    · by_cases hbf7 : b ≤ f + 7
      · simp only [oddCircBlockC2, hb0, hbf5, hbf7, ↓reduceIte, show b ≤ 2 * f by omega]
        rw [hmid_take_gen, hB]; omega
      · by_cases hbf2 : b ≤ 2 * f - 1
        · simp only [oddCircBlockC2, hb0, hbf5, hbf7, hbf2, ↓reduceIte, show b ≤ 2 * f by omega]
          rw [hmid_take_gen, hB]; omega
        · rcases eq_or_ne b (2 * f) with rfl | hb2f
          · simp only [oddCircBlockC2, hb0, hbf5, hbf7, hbf2, ↓reduceIte, le_refl]
            rw [hmid_take_gen, hB]; omega
          · rcases eq_or_ne b (2 * f + 1) with rfl | hb2f1
            · simp only [oddCircBlockC2, hb0, hbf5, hbf7, hbf2, hb2f, ↓reduceIte,
                show ¬ 2 * f + 1 ≤ 2 * f by omega]
              rw [hmid_take_gen, hB]; omega
            · simp only [oddCircBlockC2, hb0, hbf5, hbf7, hbf2, hb2f, hb2f1, ↓reduceIte,
                show ¬ b ≤ 2 * f by omega]
              rw [hmid_take_gen, hB]; omega

/-- Entry `p < f` of `oddCircBlockC2 f b`. -/
theorem oddCircBlockC2_getElem {f b p : ℕ} (hf : 10 ≤ f) (hp : p < f) :
    (oddCircBlockC2 f b)[p]'(by rw [oddCircBlockC2_length hf]; exact hp) =
      if p = 0 then
        (if b = 0 then 2 else if b ≤ 2 * f then -(f - 1 : ℤ) else -(f : ℤ))
      else if p ≤ f - 4 then
        (oddCircBlockB f)[p]'(by rw [oddCircBlockB_length (by omega)]; exact hp)
      else if p = f - 3 then
        (if b = f + 6 ∨ b = f + 7 then -(f - 1 : ℤ) else -(f : ℤ))
      else if p = f - 2 then
        (if b ≤ f + 7 then 2 else 3)
      else
        (if b ≤ f + 5 then 3
         else if b ≤ 2 * f - 1 then 2
         else if b ≤ 2 * f + 1 then 3
         else -(f - 1 : ℤ)) := by
  have hlenB : (oddCircBlockB f).length = f := oddCircBlockB_length (by omega)
  have hget : ∀ (a x y z : ℤ)
      (hl : (a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z])).length = f),
      (a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z]))[p]'(by rw [hl]; exact hp) =
        if p = 0 then a
        else if p ≤ f - 4 then
          (oddCircBlockB f)[p]'(by rw [hlenB]; exact hp)
        else if p = f - 3 then x
        else if p = f - 2 then y
        else z := by
    intro a x y z hl
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · by_cases hpm : p ≤ f - 4
      · simp only [hp0, ↓reduceIte, hpm]
        have hcons1 : a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z]) =
            [a, termB (2 * f + 3) 1] ++ (midB f ++ [x, y, z]) := rfl
        have hconsB : oddCircBlockB f =
            [-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ (midB f ++ [-(f : ℤ), 2, 3]) := rfl
        have hlen1 : ([a, termB (2 * f + 3) 1] : List ℤ).length = 2 := rfl
        have hlenB1 : ([-(f - 1 : ℤ), termB (2 * f + 3) 1] : List ℤ).length = 2 := rfl
        rcases eq_or_ne p 1 with rfl | hp1
        · rfl
        · have hp2 : 2 ≤ p := by omega
          have hcon1 := list_getElem_congr hcons1 p (by rw [hl]; exact hp)
            (by rw [← hcons1, hl]; exact hp)
          have hconB := list_getElem_congr hconsB p (by rw [hlenB]; exact hp)
            (by rw [← hconsB, hlenB]; exact hp)
          have hp_mid : p - 2 < (midB f).length := by rw [midB_length]; omega
          rw [hcon1, hconB,
            getElem_append_right_of_eq hlen1 hp2 _ (by simp; omega),
            getElem_append_right_of_eq hlenB1 hp2 _ (by simp; omega),
            List.getElem_append_left hp_mid, List.getElem_append_left hp_mid]
      · have hcons1 : a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z]) =
            ([a, termB (2 * f + 3) 1] ++ midB f) ++ [x, y, z] := by simp
        have hlen1 : ([a, termB (2 * f + 3) 1] ++ midB f).length = f - 3 := by
          simp [midB_length]; omega
        have hcon1 := list_getElem_congr hcons1 p (by rw [hl]; exact hp)
          (by rw [← hcons1, hl]; exact hp)
        rw [hcon1, getElem_append_right_of_eq hlen1 (by omega) _ (by simp; omega)]
        simp only [hp0, ↓reduceIte, hpm]
        rcases eq_or_ne p (f - 3) with rfl | hp3
        · simp
        · rcases eq_or_ne p (f - 2) with rfl | hp2
          · simp only [hp3, ↓reduceIte, show f - 2 - (f - 3) = 1 by omega]; rfl
          · have hpf : p = f - 1 := by omega
            subst hpf
            simp only [hp3, hp2, ↓reduceIte, show f - 1 - (f - 3) = 2 by omega]; rfl
  have hlen_std : ∀ a x y z : ℤ,
      (a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z])).length = f := fun _ _ _ _ ↦ by
    simp [midB_length]; omega
  let a := if b = 0 then (2 : ℤ) else if b ≤ 2 * f then -(f - 1 : ℤ) else -(f : ℤ)
  let x := if b = f + 6 ∨ b = f + 7 then -(f - 1 : ℤ) else -(f : ℤ)
  let y := if b ≤ f + 7 then (2 : ℤ) else 3
  let z := if b ≤ f + 5 then (3 : ℤ) else if b ≤ 2 * f - 1 then 2
    else if b ≤ 2 * f + 1 then 3 else -(f - 1 : ℤ)
  have hC2_eq : oddCircBlockC2 f b = a :: termB (2 * f + 3) 1 :: (midB f ++ [x, y, z]) := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp only [oddCircBlockC2, a, x, y, z, ↓reduceIte, show ¬ (0 = f + 6 ∨ 0 = f + 7) by omega,
        show (0 : ℕ) ≤ f + 7 by omega, show (0 : ℕ) ≤ f + 5 by omega]
      rfl
    · by_cases hbf5 : b ≤ f + 5
      · simp only [oddCircBlockC2, oddCircBlockB, a, x, y, z, hb0, hbf5, ↓reduceIte,
          show b ≤ 2 * f by omega, show ¬ (b = f + 6 ∨ b = f + 7) by omega,
          show b ≤ f + 7 by omega]
        rfl
      · by_cases hbf7 : b ≤ f + 7
        · have hb67 : b = f + 6 ∨ b = f + 7 := by omega
          simp only [oddCircBlockC2, a, x, y, z, hb0, hbf5, hbf7, hb67, ↓reduceIte,
            show b ≤ 2 * f by omega, show b ≤ 2 * f - 1 by omega]
          rfl
        · by_cases hbf2 : b ≤ 2 * f - 1
          · simp only [oddCircBlockC2, a, x, y, z, hb0, hbf5, hbf7, hbf2, ↓reduceIte,
              show b ≤ 2 * f by omega, show ¬ (b = f + 6 ∨ b = f + 7) by omega]
            rfl
          · rcases eq_or_ne b (2 * f) with rfl | hb2f
            · simp only [oddCircBlockC2, a, x, y, z, hb0, hbf5, hbf7, hbf2, ↓reduceIte, le_refl,
                show ¬ (2 * f = f + 6 ∨ 2 * f = f + 7) by omega, show 2 * f ≤ 2 * f + 1 by omega]
              rfl
            · rcases eq_or_ne b (2 * f + 1) with rfl | hb2f1
              · simp only [oddCircBlockC2, a, x, y, z, hb0, hbf5, hbf7, hbf2, hb2f, ↓reduceIte,
                  show ¬ 2 * f + 1 ≤ 2 * f by omega,
                  show ¬ (2 * f + 1 = f + 6 ∨ 2 * f + 1 = f + 7) by omega, le_refl]
                rfl
              · simp only [oddCircBlockC2, a, x, y, z, hb0, hbf5, hbf7, hbf2, hb2f, hb2f1,
                  ↓reduceIte, show ¬ b ≤ 2 * f by omega, show ¬ (b = f + 6 ∨ b = f + 7) by omega,
                  show ¬ b ≤ 2 * f + 1 by omega]
                rfl
  rw [list_getElem_congr hC2_eq p (by rw [oddCircBlockC2_length hf]; exact hp)
    (by rw [hlen_std]; exact hp)]
  exact hget a x y z (hlen_std a x y z)

/-- Endpoint-and-tail normal form for entry `p < f` of `oddCircBlockB f`. -/
theorem oddCircBlockB_getElem_ends {f p : ℕ} (hf : 10 ≤ f) (hp : p < f) :
    (oddCircBlockB f)[p]'(by rw [oddCircBlockB_length (by omega)]; exact hp) =
      if p = 0 then -(f - 1 : ℤ)
      else if p ≤ f - 4 then
        (oddCircBlockB f)[p]'(by rw [oddCircBlockB_length (by omega)]; exact hp)
      else if p = f - 3 then -(f : ℤ)
      else if p = f - 2 then 2
      else 3 := by
  have heq : oddCircBlockB f = oddCircBlockC2 f 1 := by
    simp only [oddCircBlockC2, one_ne_zero, ↓reduceIte, show (1 : ℕ) ≤ f + 5 by omega]
  have hcon := list_getElem_congr heq p (by rw [oddCircBlockB_length (by omega)]; exact hp)
    (by rw [oddCircBlockC2_length hf]; exact hp)
  have hg := oddCircBlockC2_getElem (b := 1) hf hp
  simp only [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≤ 2 * f by omega,
    show ¬ (1 = f + 6 ∨ 1 = f + 7) by omega, show (1 : ℕ) ≤ f + 7 by omega,
    show (1 : ℕ) ≤ f + 5 by omega, ↓reduceIte] at hg
  exact hcon.trans hg

/-- Modular sum of the first `f - 3` entries of `oddCircBlockB f` in `ZMod (2 * f + 3)`. -/
theorem oddCircBlockB_take_f3_zmod {f : ℕ} (hf : 10 ≤ f) :
    (((oddCircBlockB f).take (f - 3)).sum : ZMod (2 * f + 3)) =
      ((f : ℕ) : ZMod (2 * f + 3)) - 4 := by
  have hsum :
      (oddCircBlockB f).sum = ((oddCircBlockB f).take (f - 3)).sum + (-(f : ℤ) + 2 + 3) := by
    have hpre : oddCircBlockB f = ((oddCircBlockB f).take (f - 3)) ++ [-(f : ℤ), 2, 3] := by
      have hdef : oddCircBlockB f =
          ([-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ midB f) ++ [-(f : ℤ), 2, 3] := rfl
      have hlen1 : ([-(f - 1 : ℤ), termB (2 * f + 3) 1] ++ midB f).length = f - 3 := by
        simp [midB_length]; omega
      conv_lhs => rw [hdef]
      rw [hdef, List.take_append_of_le_length hlen1.ge, ← hlen1, List.take_length]
    conv_lhs => rw [hpre, List.sum_append]
    simp; ring
  have hz := congrArg (Int.cast (R := ZMod (2 * f + 3))) hsum
  rw [blockB_sum_zmod hf] at hz
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat] at hz
  linear_combination -hz

end OddCirculantBlocks

end Papers.arxiv_2304_11021
