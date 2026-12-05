module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_03817.AHATCounting
import Papers.arxiv_2310_03817.TransformerCombinators
import Papers.arxiv_2310_03817.UHATExpressivity

/-!
# AHAT Expressivity: Theorem 2 (`LTL(C, +) ⊆ AHAT`)

This module proves unconditionally under standard Lean axioms:

- `ltlcp_ahat_accepted`: **Theorem 2** (`\label{thm:terms}`, `main.tex:592-597`), showing that
  every `LTL(C, +)`-definable language over a finite alphabet is accepted by an Average Hard
  Attention Transformer (`AHAT`).

Building on the AHAT combinators and `countBothAHAT` gadget in `AHATCounting.lean`, this module
constructs:
1. Quadratic lookup attention (`2 j c_i - j^2`) + `min(1, n - c_i)` case-split to compute
   `Θ(←#φ)` and `Θ(→#φ)` (`lookupPredLayerAHAT`, `applyCountPredAHAT`, `main.tex:737-747`);
2. Structural induction over all `LTLCP` connectives (`ltlcp_ahat_poswise`) yielding Theorem 2
   (`ltlcp_ahat_accepted`).

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

/-! ### 1. Counting-Predicate AHAT (`Θ(←#φ)` and `Θ(→#φ)`, `main.tex:737-747`) -/

/-- Quadratic lookup layer (`main.tex:738-740`): on `ℝ^(d₀ + 1)` with `0 ↦ j`, `5 ↦ j^2`, and
count `c_i ∈ {0, ..., n}` at coord `d₀`, attends uniquely to `j_i = min(n - 1, c_i)` and appends
`v j_i predIdx` at coord `d₀ + 1`. -/
private noncomputable def lookupPredLayerAHAT {d₀ : ℕ} (predIdx : Fin d₀) :
    AHATLayer (d₀ + 1) (d₀ + 2) :=
  let A : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦ if r.val = 0 ∧ k.val = d₀ then 2 else 0)
      (fun r ↦ if r.val = 1 then -1 else 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 0 then 1
        else if r.val = 1 ∧ k.val = 5 then 1
        else 0)
      (fun _ ↦ 0)
  let C : (EuclideanSpace ℝ (Fin (d₀ + 1)) × EuclideanSpace ℝ (Fin (d₀ + 1))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkPairAffineMap
      (fun r k ↦ if r.val < d₀ + 1 ∧ k.val = r.val then 1 else 0)
      (fun r k ↦ if r.val = d₀ + 1 ∧ k.val = predIdx.val then 1 else 0)
      (fun _ ↦ 0)
  .standard false A B C

private theorem eval_lookupPredLayerAHAT {d₀ n : ℕ} (hd₀ : 6 ≤ d₀) (hn : 0 < n)
    (predIdx : Fin d₀) (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (hpos : ∀ j : Fin n, v j ⟨0, by omega⟩ = (j.val : ℝ))
    (hsq : ∀ j : Fin n, v j ⟨5, by omega⟩ = (j.val : ℝ) ^ 2)
    (i : Fin n) (c : Fin (n + 1)) (hc : v i ⟨d₀, Nat.lt_succ_self d₀⟩ = (c.val : ℝ)) :
    eTake (d := d₀ + 1) (r := 1) ((lookupPredLayerAHAT predIdx).eval v i) = v i ∧
    (lookupPredLayerAHAT predIdx).eval v i ⟨d₀ + 1, Nat.lt_succ_self _⟩ =
      v ⟨min (n - 1) c.val, by omega⟩ (Fin.castAdd 1 predIdx) := by
  let A : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦ if r.val = 0 ∧ k.val = d₀ then 2 else 0)
      (fun r ↦ if r.val = 1 then -1 else 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 0 then 1
        else if r.val = 1 ∧ k.val = 5 then 1
        else 0)
      (fun _ ↦ 0)
  have hscore : ∀ j : Fin n, inner ℝ (A (v i)) (B (v j)) =
      (c.val : ℝ) ^ 2 - ((c.val : ℝ) - (j.val : ℝ)) ^ 2 := by
    intro j
    rw [inner_eq_sum]
    have hA : ∀ r : Fin (d₀ + 1), A (v i) r =
        if r.val = 0 then 2 * (c.val : ℝ)
        else if r.val = 1 then -1
        else 0 := by
      intro r
      simp only [A, mkAffineMap_apply]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1))]
        · simp [hc]
        · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro hd; exact absurd (Finset.mem_univ _) hd
      · by_cases h1 : r.val = 1
        · simp [h1]
        · simp [h0, h1]
    have hB : ∀ r : Fin (d₀ + 1), B (v j) r =
        if r.val = 0 then (j.val : ℝ)
        else if r.val = 1 then (j.val : ℝ) ^ 2
        else 0 := by
      intro r
      simp only [B, mkAffineMap_apply, add_zero]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d₀ + 1))]
        · simp only [↓reduceIte, one_mul]; exact hpos j
        · intro k _ hk; have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro h0'; exact absurd (Finset.mem_univ _) h0'
      · by_cases h1 : r.val = 1
        · simp only [h1, true_and, show (1 : ℕ) ≠ 0 by omega, false_and, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin (d₀ + 1))]
          · simp only [↓reduceIte, one_mul]; exact hsq j
          · intro k _ hk; have hne : k.val ≠ 5 := fun h ↦ hk (Fin.ext h); simp [hne]
          · intro h5; exact absurd (Finset.mem_univ _) h5
        · simp [h0, h1]
    let r0 : Fin (d₀ + 1) := ⟨0, by omega⟩
    let r1 : Fin (d₀ + 1) := ⟨1, by omega⟩
    have hsum : (∑ r : Fin (d₀ + 1), A (v i) r * B (v j) r) =
        A (v i) r0 * B (v j) r0 + A (v i) r1 * B (v j) r1 := by
      rw [← Finset.sum_subset (s₁ := {r0, r1}) (Finset.subset_univ _)]
      · have h01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
        rw [Finset.sum_pair h01]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h ↦ hr.2 (Fin.ext h)
        simp [hA r, h0, h1]
    rw [hsum, hA r0, hB r0, hA r1, hB r1]
    simp only [r0, r1, ↓reduceIte, one_ne_zero]
    ring
  let j₀ : Fin n := ⟨min (n - 1) c.val, by omega⟩
  have hev : (lookupPredLayerAHAT predIdx).eval v i =
      mkPairAffineMap
        (fun r k : Fin _ ↦ if r.val < d₀ + 1 ∧ k.val = r.val then 1 else 0)
        (fun r k : Fin _ ↦ if r.val = d₀ + 1 ∧ k.val = predIdx.val then 1 else 0)
        (fun _ ↦ 0) (v i, v j₀) := by
    rw [lookupPredLayerAHAT, AHATLayer.eval_standard_singleton _ _ _ v i j₀]
    intro j hj
    rw [hscore j, hscore j₀]
    have hne : j.val ≠ j₀.val := fun h ↦ hj (Fin.ext h)
    by_cases hcle : c.val ≤ n - 1
    · have hj₀_eq : j₀.val = c.val := min_eq_right hcle
      rw [hj₀_eq, sub_self, zero_pow two_ne_zero, sub_zero]
      have hneR : (c.val : ℝ) - (j.val : ℝ) ≠ 0 := by
        intro h
        exact hne ((Nat.cast_injective (sub_eq_zero.mp h)).symm.trans hj₀_eq.symm)
      have hsq_pos : 0 < ((c.val : ℝ) - (j.val : ℝ)) ^ 2 := sq_pos_of_ne_zero hneR
      linarith
    · have hcn : c.val = n := by have := c.isLt; omega
      have hj₀_eq : j₀.val = n - 1 := min_eq_left (by omega)
      have h1 : (1 : ℝ) = (c.val : ℝ) - (j₀.val : ℝ) := by
        rw [hcn, hj₀_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      have h2 : (2 : ℝ) ≤ (c.val : ℝ) - (j.val : ℝ) := by
        have hlt : j.val + 2 ≤ n := by have := j.isLt; omega
        have hltR : (j.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hlt
        rw [hcn]; linarith
      nlinarith
  constructor
  · apply eVec_ext
    intro a
    rw [eTake_apply, hev, mkPairAffineMap_apply]
    simp only [Fin.val_castAdd, a.isLt, true_and, show a.val ≠ d₀ + 1 by omega, false_and,
      ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [hev, mkPairAffineMap_apply]
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
      true_and, add_zero]
    rw [Finset.sum_eq_single (Fin.castAdd 1 predIdx)]
    · simp [j₀]
    · intro k _ hk; have hne : k.val ≠ predIdx.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hp; exact absurd (Finset.mem_univ _) hp

/-- AHAT evaluating `Θ(c_i)` (`main.tex:737-747`): given base coords `0..d₀-1` (with `0 ↦ i`,
`1 ↦ 1/(i+1)`, `5 ↦ i^2`, `predIdx ↦ θ_n(i)`, `predLastIdx ↦ θ_n(n)`) and count `c_i : Fin (n+1)`
at coord `d₀`, preserves `0..d₀-1` and writes `𝕀{θ_n(c_i) = true}` at coord `d₀`. -/
private noncomputable def applyCountPredAHAT {d₀ : ℕ} (hd₀ : 6 ≤ d₀)
    (predIdx predLastIdx : Fin d₀) : AHAT (d₀ + 1) (d₀ + 1) :=
  let s1 : AHAT (d₀ + 1) (d₀ + 2) := .cons (lookupPredLayerAHAT predIdx) .nil
  let s2 : AHAT (d₀ + 2) (d₀ + 3) :=
    applyGadgetAHAT ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] getLastValAHAT
  let prepDiff : EuclideanSpace ℝ (Fin (d₀ + 3)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 4)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ + 2 ∧ k.val = r.val then 1
        else if r.val = d₀ + 2 ∧ k.val = d₀ + 2 then 1
        else if r.val = d₀ + 2 ∧ k.val = d₀ then -1
        else 0)
      (fun r ↦ if r.val = d₀ + 2 ∨ r.val = d₀ + 3 then 1 else 0)
  let s4 : AHAT (d₀ + 4) (d₀ + 5) :=
    applyGadgetAHAT ![⟨d₀ + 3, by omega⟩, ⟨d₀ + 2, by omega⟩] minTwoAHAT
  let s5 : AHAT (d₀ + 5) (d₀ + 6) :=
    applyGadgetAHAT ![⟨d₀ + 4, by omega⟩] notBitAHAT
  let s6 : AHAT (d₀ + 6) (d₀ + 7) :=
    applyGadgetAHAT ![⟨d₀ + 4, by omega⟩, ⟨d₀ + 1, by omega⟩] minTwoAHAT
  let s7 : AHAT (d₀ + 7) (d₀ + 8) :=
    applyGadgetAHAT ![⟨d₀ + 5, by omega⟩, ⟨predLastIdx.val, by omega⟩] minTwoAHAT
  let finish : EuclideanSpace ℝ (Fin (d₀ + 8)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ ∧ k.val = r.val then 1
        else if r.val = d₀ ∧ (k.val = d₀ + 6 ∨ k.val = d₀ + 7) then 1
        else 0)
      (fun _ ↦ 0)
  s1.comp (s2.comp ((AHAT.ofAffine prepDiff).comp
    (s4.comp (s5.comp (s6.comp (s7.comp (AHAT.ofAffine finish)))))))

private theorem eval_applyCountPredAHAT {d₀ n : ℕ} (hd₀ : 6 ≤ d₀) (hn : 0 < n)
    (Θ : UnaryNumPred) (predIdx predLastIdx : Fin d₀)
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (hpos : ∀ j : Fin n, v j ⟨0, by omega⟩ = (j.val : ℝ))
    (hinv : ∀ j : Fin n, v j ⟨1, by omega⟩ = 1 / ((j.val : ℝ) + 1))
    (hsq : ∀ j : Fin n, v j ⟨5, by omega⟩ = (j.val : ℝ) ^ 2)
    (hpred : ∀ j : Fin n, v j (Fin.castAdd 1 predIdx) =
      if Θ.eval n hn j.castSucc = true then 1 else 0)
    (hpredLast : ∀ j : Fin n, v j (Fin.castAdd 1 predLastIdx) =
      if Θ.eval n hn ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0)
    (i : Fin n) (c : Fin (n + 1)) (hc : v i ⟨d₀, Nat.lt_succ_self d₀⟩ = (c.val : ℝ)) :
    eTake (d := d₀) (r := 1) ((applyCountPredAHAT hd₀ predIdx predLastIdx).eval v i) =
      eTake (d := d₀) (r := 1) (v i) ∧
    (applyCountPredAHAT hd₀ predIdx predLastIdx).eval v i ⟨d₀, Nat.lt_succ_self d₀⟩ =
      if Θ.eval n hn c = true then 1 else 0 := by
  let v1 := (AHAT.cons (lookupPredLayerAHAT predIdx) .nil).eval v
  let v2 :=
    (applyGadgetAHAT ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] getLastValAHAT).eval v1
  let prepDiff : EuclideanSpace ℝ (Fin (d₀ + 3)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 4)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ + 2 ∧ k.val = r.val then 1
        else if r.val = d₀ + 2 ∧ k.val = d₀ + 2 then 1
        else if r.val = d₀ + 2 ∧ k.val = d₀ then -1
        else 0)
      (fun r ↦ if r.val = d₀ + 2 ∨ r.val = d₀ + 3 then 1 else 0)
  let v3 := (AHAT.ofAffine prepDiff).eval v2
  let v4 := (applyGadgetAHAT ![⟨d₀ + 3, by omega⟩, ⟨d₀ + 2, by omega⟩] minTwoAHAT).eval v3
  let v5 := (applyGadgetAHAT ![⟨d₀ + 4, by omega⟩] notBitAHAT).eval v4
  let v6 := (applyGadgetAHAT ![⟨d₀ + 4, by omega⟩, ⟨d₀ + 1, by omega⟩] minTwoAHAT).eval v5
  let v7 := (applyGadgetAHAT ![⟨d₀ + 5, by omega⟩, ⟨predLastIdx.val, by omega⟩] minTwoAHAT).eval v6
  let finish : EuclideanSpace ℝ (Fin (d₀ + 8)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ ∧ k.val = r.val then 1
        else if r.val = d₀ ∧ (k.val = d₀ + 6 ∨ k.val = d₀ + 7) then 1
        else 0)
      (fun _ ↦ 0)
  have hv1_take : ∀ j : Fin n, eTake (d := d₀ + 1) (r := 1) (v1 j) = v j := by
    intro j
    apply eVec_ext
    intro a
    rw [eTake_apply]
    simp only [v1, AHAT.eval_cons, AHAT.eval_nil, lookupPredLayerAHAT, AHATLayer.eval_standard,
      mkPairAffineMap_apply, Fin.val_castAdd, a.isLt, true_and, show a.val ≠ d₀ + 1 by omega,
      false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hv1_lookup : v1 i ⟨d₀ + 1, Nat.lt_succ_self _⟩ =
      if Θ.eval n hn (⟨min (n - 1) c.val, by omega⟩ : Fin n).castSucc = true then 1 else 0 := by
    have h := (eval_lookupPredLayerAHAT hd₀ hn predIdx v hpos hsq i c hc).2
    simpa [v1, hpred] using h
  have hv2_take : eTake (d := d₀ + 2) (r := 1) (v2 i) = v1 i := (eval_applyGadgetAHAT _ _ v1 i).1
  have hv2_n1 : v2 i ⟨d₀ + 2, Nat.lt_succ_self _⟩ = ((n - 1 : ℕ) : ℝ) := by
    rw [(eval_applyGadgetAHAT _ _ v1 i).2, eval_getLastValAHAT hn]
    · simp only [eVec_apply, Matrix.cons_val_zero]
      exact (eTake_coord (hv1_take ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) 0 (by omega)).trans
        (hpos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    · intro j
      simp only [eVec_apply, Matrix.cons_val_two]
      exact (eTake_coord (hv1_take j) 1 (by omega)).trans (hinv j)
  have hv3_lt : ∀ (r : Fin (d₀ + 2)), v3 i ⟨r.val, by omega⟩ = v1 i r := by
    intro r
    simp only [v3, AHAT.eval_ofAffine, prepDiff, mkAffineMap_apply, r.isLt, true_and,
      show r.val ≠ d₀ + 2 by omega, show r.val ≠ d₀ + 3 by omega, false_and, or_self,
      ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single (Fin.castAdd 1 r)]
    · simp only [Fin.val_castAdd, ↓reduceIte, one_mul]
      exact eTake_coord hv2_take r.val r.isLt
    · intro k _ hk; have hne : k.val ≠ r.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  have hv3_diff : v3 i ⟨d₀ + 2, by omega⟩ = (n : ℝ) - (c.val : ℝ) := by
    simp only [v3, AHAT.eval_ofAffine, prepDiff, mkAffineMap_apply, lt_irrefl, false_and,
      true_and, true_or, ↓reduceIte]
    let k1 : Fin (d₀ + 3) := ⟨d₀, by omega⟩
    let k2 : Fin (d₀ + 3) := ⟨d₀ + 2, by omega⟩
    have hne : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
    have hsum : (∑ k : Fin (d₀ + 3),
        (if k.val = d₀ + 2 then (1 : ℝ) else if k.val = d₀ then -1 else 0) * v2 i k) =
        v2 i k2 - v2 i k1 := by
      rw [← Finset.sum_subset (s₁ := {k1, k2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; simp [k1, k2]; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.val ≠ d₀ := fun h ↦ hk.1 (Fin.ext h)
        have h2 : k.val ≠ d₀ + 2 := fun h ↦ hk.2 (Fin.ext h)
        simp [h1, h2]
    rw [hsum, hv2_n1]
    have hk1 : v2 i k1 = (c.val : ℝ) :=
      (eTake_coord hv2_take d₀ (by omega)).trans
        ((eTake_coord (hv1_take i) d₀ (Nat.lt_succ_self d₀)).trans hc)
    rw [hk1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hv3_one : v3 i ⟨d₀ + 3, by omega⟩ = 1 := by
    simp [v3, prepDiff, show ¬ d₀ + 3 < d₀ + 2 by omega]
  have hv4_take : eTake (d := d₀ + 4) (r := 1) (v4 i) = v3 i := (eval_applyGadgetAHAT _ _ v3 i).1
  have hv4_ind : v4 i ⟨d₀ + 4, Nat.lt_succ_self _⟩ = if c.val ≤ n - 1 then 1 else 0 := by
    rw [(eval_applyGadgetAHAT _ _ v3 i).2, eval_minTwoAHAT]
    simp only [eVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hv3_one, hv3_diff]
    by_cases hle : c.val ≤ n - 1
    · simp only [hle, ↓reduceIte]
      have hge1 : (1 : ℝ) ≤ (n : ℝ) - (c.val : ℝ) := by
        have hnat : c.val + 1 ≤ n := by omega
        have hR : (c.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      exact min_eq_left hge1
    · simp only [hle, ↓reduceIte]
      have hcn : c.val = n := by have := c.isLt; omega
      rw [hcn, sub_self]
      exact min_eq_right zero_le_one
  have hv5_take : eTake (d := d₀ + 5) (r := 1) (v5 i) = v4 i := (eval_applyGadgetAHAT _ _ v4 i).1
  have hv5_nind : v5 i ⟨d₀ + 5, Nat.lt_succ_self _⟩ = if c.val ≤ n - 1 then 0 else 1 := by
    rw [(eval_applyGadgetAHAT _ _ v4 i).2, eval_notBitAHAT]
    simp only [eVec_apply, Matrix.cons_val_zero, hv4_ind]
    split_ifs <;> norm_num
  have hv6_take : eTake (d := d₀ + 6) (r := 1) (v6 i) = v5 i := (eval_applyGadgetAHAT _ _ v5 i).1
  have hv6_term1 : v6 i ⟨d₀ + 6, Nat.lt_succ_self _⟩ =
      if c.val ≤ n - 1 then
        (if Θ.eval n hn (⟨min (n - 1) c.val, by omega⟩ : Fin n).castSucc = true then 1 else 0)
      else 0 := by
    rw [(eval_applyGadgetAHAT _ _ v5 i).2, eval_minTwoAHAT]
    simp only [eVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h4 : v5 i ⟨d₀ + 4, by omega⟩ = if c.val ≤ n - 1 then 1 else 0 :=
      (eTake_coord hv5_take (d₀ + 4) (Nat.lt_succ_self _)).trans hv4_ind
    have h1 : v5 i ⟨d₀ + 1, by omega⟩ =
        if Θ.eval n hn (⟨min (n - 1) c.val, by omega⟩ : Fin n).castSucc = true then 1 else 0 :=
      (eTake_coord hv5_take (d₀ + 1) (by omega)).trans
        ((eTake_coord hv4_take (d₀ + 1) (by omega)).trans
          ((hv3_lt ⟨d₀ + 1, Nat.lt_succ_self _⟩).trans hv1_lookup))
    rw [h4, h1]
    split_ifs <;> norm_num
  have hv7_take : eTake (d := d₀ + 7) (r := 1) (v7 i) = v6 i := (eval_applyGadgetAHAT _ _ v6 i).1
  have hv7_term2 : v7 i ⟨d₀ + 7, Nat.lt_succ_self _⟩ =
      if c.val ≤ n - 1 then 0
      else (if Θ.eval n hn ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) := by
    rw [(eval_applyGadgetAHAT _ _ v6 i).2, eval_minTwoAHAT]
    simp only [eVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h5 : v6 i ⟨d₀ + 5, by omega⟩ = if c.val ≤ n - 1 then 0 else 1 :=
      (eTake_coord hv6_take (d₀ + 5) (Nat.lt_succ_self _)).trans hv5_nind
    have hlast : v6 i ⟨predLastIdx.val, by omega⟩ =
        if Θ.eval n hn ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0 :=
      (eTake_coord hv6_take predLastIdx.val (by omega)).trans
        ((eTake_coord hv5_take predLastIdx.val (by omega)).trans
          ((eTake_coord hv4_take predLastIdx.val (by omega)).trans
            ((hv3_lt ⟨predLastIdx.val, by omega⟩).trans
              ((eTake_coord (hv1_take i) predLastIdx.val (by omega)).trans (hpredLast i)))))
    rw [h5, hlast]
    split_ifs <;> norm_num
  have hfin_eq : (applyCountPredAHAT hd₀ predIdx predLastIdx).eval v i = finish (v7 i) := by
    simp only [applyCountPredAHAT, AHAT.eval_comp, AHAT.eval_ofAffine, v7, v6, v5, v4, v3, v2, v1,
      prepDiff, finish]
  constructor
  · apply eVec_ext
    intro a
    rw [eTake_apply, eTake_apply, hfin_eq]
    simp only [finish, mkAffineMap_apply, Fin.val_castAdd, a.isLt, true_and,
      show a.val ≠ d₀ by omega, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin (d₀ + 8))]
    · simp only [↓reduceIte, one_mul]
      exact (eTake_coord hv7_take a.val (by omega)).trans
        ((eTake_coord hv6_take a.val (by omega)).trans
          ((eTake_coord hv5_take a.val (by omega)).trans
            ((eTake_coord hv4_take a.val (by omega)).trans
              ((hv3_lt ⟨a.val, by omega⟩).trans
                (eTake_coord (hv1_take i) a.val (by omega))))))
    · intro k _ hk; have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · rw [hfin_eq]
    simp only [finish, mkAffineMap_apply, lt_irrefl, false_and, ↓reduceIte, true_and, add_zero]
    let k1 : Fin (d₀ + 8) := ⟨d₀ + 6, by omega⟩
    let k2 : Fin (d₀ + 8) := ⟨d₀ + 7, by omega⟩
    have hne : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
    have hsum : (∑ k : Fin (d₀ + 8),
        (if k.val = d₀ + 6 ∨ k.val = d₀ + 7 then (1 : ℝ) else 0) * v7 i k) =
        v7 i k1 + v7 i k2 := by
      rw [← Finset.sum_subset (s₁ := {k1, k2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; simp [k1, k2]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.val ≠ d₀ + 6 := fun h ↦ hk.1 (Fin.ext h)
        have h2 : k.val ≠ d₀ + 7 := fun h ↦ hk.2 (Fin.ext h)
        simp [h1, h2]
    rw [hsum]
    have hk1 : v7 i k1 = v6 i ⟨d₀ + 6, Nat.lt_succ_self _⟩ :=
      eTake_coord hv7_take (d₀ + 6) (Nat.lt_succ_self _)
    rw [hk1, hv6_term1, hv7_term2]
    by_cases hle : c.val ≤ n - 1
    · simp only [hle, ↓reduceIte, add_zero]
      have heq : (⟨min (n - 1) c.val, by omega⟩ : Fin n).castSucc = c := by
        ext; simp [min_eq_right hle]
      rw [heq]
    · simp only [hle, ↓reduceIte, zero_add]
      have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = c := by
        apply Fin.ext; dsimp only; have := c.isLt; omega
      rw [heq]

/-! ### 2. Structural Induction on `LTL(C, +)` and Theorem 2 -/

/-- Collect all `UnaryNumPred`s occurring in an `LTLCP` formula. -/
private def ltlcpPreds {α : Type*} : LTLCP α → List UnaryNumPred
  | .letter _ => []
  | .numPred Θ => [Θ]
  | .bot => []
  | .not φ => ltlcpPreds φ
  | .or φ ψ => ltlcpPreds φ ++ ltlcpPreds ψ
  | .next φ => ltlcpPreds φ
  | .untilOp φ ψ => ltlcpPreds φ ++ ltlcpPreds ψ
  | .countLeftPred Θ φ => Θ :: ltlcpPreds φ
  | .countRightPred Θ φ => Θ :: ltlcpPreds φ
  | .linearIneq k _ φs _ ψs =>
      (List.ofFn fun r : Fin k ↦ ltlcpPreds (φs r)).flatten ++
      (List.ofFn fun r : Fin k ↦ ltlcpPreds (ψs r)).flatten

/-- Classical `{0, 1}` indicator for an arbitrary proposition. -/
private noncomputable def propBit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem propBit_eq (P : Prop) [Decidable P] :
    propBit P = if P then 1 else 0 := by
  classical
  simp only [propBit]
  split_ifs <;> rfl

/-- Position-wise AHAT simulation of every `LTLCP α` formula over a fixed base encoding `Ps`
containing all unary numerical predicates of `φ`. -/
private theorem ltlcp_ahat_poswise {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (φ : LTLCP α) (hPs : ∀ Θ ∈ ltlcpPreds φ, Θ ∈ Ps) :
    let d₀ := 6 + m + 2 * Ps.length
    ∃ T : AHAT d₀ (d₀ + 1), ∀ (w : List α) (hw : w ≠ []) (i : Fin w.length),
      eTake (d := d₀) (r := 1) (T.eval (ahatBaseSeq eα Ps w) i) = ahatBaseSeq eα Ps w i ∧
      T.eval (ahatBaseSeq eα Ps w) i ⟨d₀, Nat.lt_succ_self d₀⟩ =
        propBit (LTLCP.Sat w hw φ i) := by
  intro d₀
  classical
  simp only [propBit_eq]
  have hd₀ : 6 ≤ d₀ := by omega
  induction φ with
  | letter a =>
    let idx : Fin d₀ := ⟨6 + (eα a).val, by have := (eα a).isLt; omega⟩
    let T : AHAT d₀ (d₀ + 1) :=
      AHAT.ofAffine (selectAffine fun j : Fin (d₀ + 1) ↦ if h : j.val < d₀ then ⟨j.val, h⟩ else idx)
    refine ⟨T, fun w hw i ↦ ⟨?_, ?_⟩⟩
    · apply eVec_ext
      intro k
      simp [T, eTake_apply, k.isLt]
    · simp only [T, AHAT.eval_ofAffine, selectAffine_apply, lt_irrefl, ↓reduceDIte, idx,
        LTLCP.sat_letter]
      exact ahatBaseSeq_letter eα Ps w a i
  | numPred Θ =>
    have hmem : Θ ∈ Ps := hPs Θ (by simp [ltlcpPreds])
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
    let idx : Fin d₀ := ⟨6 + m + 2 * r, by omega⟩
    let T : AHAT d₀ (d₀ + 1) :=
      AHAT.ofAffine (selectAffine fun j : Fin (d₀ + 1) ↦ if h : j.val < d₀ then ⟨j.val, h⟩ else idx)
    refine ⟨T, fun w hw i ↦ ⟨?_, ?_⟩⟩
    · apply eVec_ext
      intro k
      simp [T, eTake_apply, k.isLt]
    · simp only [T, AHAT.eval_ofAffine, selectAffine_apply, lt_irrefl, ↓reduceDIte, idx,
        LTLCP.sat_numPred]
      simpa [hr_eq] using ahatBaseSeq_pred eα Ps w hw ⟨r, hr_lt⟩ i
  | bot =>
    let T : AHAT d₀ (d₀ + 1) :=
      AHAT.ofAffine (mkAffineMap
        (fun j k : Fin _ ↦ if j.val < d₀ ∧ k.val = j.val then 1 else 0) (fun _ ↦ 0))
    refine ⟨T, fun w hw i ↦ ⟨?_, ?_⟩⟩
    · apply eVec_ext
      intro k
      simp only [T, AHAT.eval_ofAffine, eTake_apply, mkAffineMap_apply, Fin.val_castAdd, k.isLt,
        true_and, add_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; have hne : b.val ≠ k.val := fun h ↦ hb (Fin.ext h); simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp [T, LTLCP.sat_bot]
  | not φ ih =>
    obtain ⟨Tφ, hTφ⟩ := ih hPs
    let T : AHAT d₀ (d₀ + 1) :=
      Tφ.comp ((applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] notBitAHAT).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀ + 1, Nat.lt_succ_self _⟩)))
    refine ⟨T, fun w hw i ↦ ?_⟩
    have hstep1 := eval_applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] notBitAHAT
      (Tφ.eval (ahatBaseSeq eα Ps w)) i
    have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, Nat.lt_succ_self _⟩
      ((applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] notBitAHAT).eval
        (Tφ.eval (ahatBaseSeq eα Ps w)) i)
    refine ⟨?_, ?_⟩
    · simp only [T, AHAT.eval_comp, AHAT.eval_ofAffine]
      rw [hkeep.1]
      apply eVec_ext
      intro a
      rw [eTake_apply]
      exact (eTake_coord hstep1.1 a.val (by omega)).trans (eTake_coord (hTφ w hw i).1 a.val a.isLt)
    · simp only [T, AHAT.eval_comp, AHAT.eval_ofAffine]
      rw [hkeep.2, hstep1.2, eval_notBitAHAT]
      simp only [eVec_apply, Matrix.cons_val_zero, (hTφ w hw i).2, LTLCP.sat_not]
      split_ifs <;> norm_num
  | or φ ψ ihφ ihψ =>
    obtain ⟨Tφ, hTφ⟩ := ihφ fun Θ h ↦ hPs Θ (by simp [ltlcpPreds, h])
    obtain ⟨Tψ, hTψ⟩ := ihψ fun Θ h ↦ hPs Θ (by simp [ltlcpPreds, h])
    let T : AHAT d₀ (d₀ + 1) :=
      Tφ.comp ((runSubAHAT (r := 1) Tψ).comp
        ((applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitAHAT).comp
          (AHAT.ofAffine (keepBaseCoord d₀ 3 ⟨d₀ + 2, Nat.lt_succ_self _⟩))))
    refine ⟨T, fun w hw i ↦ ?_⟩
    have happ : Tφ.eval (ahatBaseSeq eα Ps w) =
        fun j ↦ eAppend (ahatBaseSeq eα Ps w j)
          (eVec fun _ : Fin 1 ↦ Tφ.eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩) := by
      funext j
      apply eVec_ext
      intro k
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · rw [eAppend_castAdd]
        exact eTake_coord (hTφ w hw j).1 a.val a.isLt
      · fin_cases b; rw [eAppend_natAdd]; simp only [eVec_apply]
        exact congrArg (Tφ.eval (ahatBaseSeq eα Ps w) j) (by ext; simp)
    have hrun := eval_runSubAHAT (r := 1) Tψ (ahatBaseSeq eα Ps w)
      (fun j ↦ eVec fun _ : Fin 1 ↦ Tφ.eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩)
      (fun j ↦ (hTψ w hw j).1) i
    set v2 := (runSubAHAT (r := 1) Tψ).eval (Tφ.eval (ahatBaseSeq eα Ps w))
    have hv2_take : eTake (d := d₀ + 1) (r := 1) (v2 i) = Tφ.eval (ahatBaseSeq eα Ps w) i := by
      dsimp only [v2]
      conv_lhs => rw [happ]
      rw [hrun.1]
      exact (congrFun happ i).symm
    have hv2_last : v2 i ⟨d₀ + 1, Nat.lt_succ_self _⟩ =
        if LTLCP.Sat w hw ψ i then 1 else 0 := by
      dsimp only [v2]
      conv_lhs => rw [happ]
      rw [hrun.2, (hTψ w hw i).2]
    have hgad := eval_applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitAHAT v2 i
    have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 3) ⟨d₀ + 2, Nat.lt_succ_self _⟩
      ((applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitAHAT).eval v2 i)
    refine ⟨?_, ?_⟩
    · simp only [T, AHAT.eval_comp, AHAT.eval_ofAffine]
      rw [hkeep.1]
      apply eVec_ext
      intro a
      rw [eTake_apply]
      exact (eTake_coord hgad.1 a.val (by omega)).trans
        ((eTake_coord hv2_take a.val (by omega)).trans (eTake_coord (hTφ w hw i).1 a.val a.isLt))
    · simp only [T, AHAT.eval_comp, AHAT.eval_ofAffine]
      rw [hkeep.2, hgad.2, eval_orBitAHAT]
      have hφi : v2 i ⟨d₀, by omega⟩ = if LTLCP.Sat w hw φ i then 1 else 0 :=
        (eTake_coord hv2_take d₀ (Nat.lt_succ_self d₀)).trans (hTφ w hw i).2
      simp only [eVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hφi, hv2_last, LTLCP.sat_or]
      by_cases h1 : LTLCP.Sat w hw φ i <;> by_cases h2 : LTLCP.Sat w hw ψ i <;>
        simp [h1, h2]
  | next φ ih =>
    obtain ⟨Tφ, hTφ⟩ := ih hPs
    let T : AHAT d₀ (d₀ + 1) :=
      Tφ.comp ((AHAT.cons nextShiftLayerAHAT .nil).comp
        ((applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosAHAT).comp
          (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀ + 1, Nat.lt_succ_self _⟩))))
    refine ⟨T, fun w hw i ↦ ?_⟩
    have hn : 0 < w.length := List.length_pos_of_ne_nil hw
    set v1 := Tφ.eval (ahatBaseSeq eα Ps w)
    have hv1_base : ∀ j (k : Fin d₀), v1 j ⟨k.val, by omega⟩ = ahatBaseSeq eα Ps w j k :=
      fun j k ↦ eTake_coord (hTφ w hw j).1 k.val k.isLt
    have hv1_sign : ∀ j, v1 j ⟨2, by omega⟩ = (-1 : ℝ) ^ j.val :=
      fun j ↦ (hv1_base j ⟨2, by omega⟩).trans (ahatBaseSeq_sign eα Ps w j)
    have hv1_cos : ∀ j, v1 j ⟨3, by omega⟩ = Real.cos (uhatAngle j.val) :=
      fun j ↦ (hv1_base j ⟨3, by omega⟩).trans (ahatBaseSeq_cos eα Ps w j)
    have hv1_sin : ∀ j, v1 j ⟨4, by omega⟩ = Real.sin (uhatAngle j.val) :=
      fun j ↦ (hv1_base j ⟨4, by omega⟩).trans (ahatBaseSeq_sin eα Ps w j)
    have hshift := eval_nextShiftLayerAHAT hd₀ v1 hv1_sign hv1_cos hv1_sin i
    set v2 := nextShiftLayerAHAT.eval v1
    have hv2_base : ∀ j (k : Fin d₀), v2 j ⟨k.val, by omega⟩ = ahatBaseSeq eα Ps w j k := by
      intro j k
      have hsh := (eval_nextShiftLayerAHAT hd₀ v1 hv1_sign hv1_cos hv1_sin j).1
      exact (eTake_coord hsh k.val k.isLt).trans (by rw [eTake_apply]; exact hv1_base j k)
    have hb0 : ∀ j, 0 ≤ v1 j ⟨d₀, Nat.lt_succ_self d₀⟩ := fun j ↦ by
      rw [(hTφ w hw j).2]; split_ifs <;> norm_num
    have hb1 : ∀ j, v1 j ⟨d₀, Nat.lt_succ_self d₀⟩ ≤ 1 := fun j ↦ by
      rw [(hTφ w hw j).2]; split_ifs <;> norm_num
    have hgad := eval_applyGadgetAHAT
      ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosAHAT v2 i
    have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, Nat.lt_succ_self _⟩
      ((applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosAHAT).eval v2 i)
    refine ⟨?_, ?_⟩
    · simp only [T, AHAT.eval_comp, AHAT.eval_cons, AHAT.eval_nil, AHAT.eval_ofAffine]
      rw [hkeep.1]
      apply eVec_ext
      intro a
      rw [eTake_apply]
      exact (eTake_coord hgad.1 a.val (by omega)).trans (hv2_base i a)
    · simp only [T, AHAT.eval_comp, AHAT.eval_cons, AHAT.eval_nil, AHAT.eval_ofAffine]
      rw [hkeep.2, hgad.2, eval_lastPosAHAT hn]
      · simp only [eVec_apply, Matrix.cons_val_zero, LTLCP.sat_next]
        by_cases hi : i.val + 1 < w.length
        · simp only [hi, ↓reduceIte, exists_true_left]
          rw [hshift.2 hi, (hTφ w hw ⟨i.val + 1, hi⟩).2]
        · simp [hi]
      · intro j
        simp only [eVec_apply, Matrix.cons_val_zero]
        exact (eval_nextShiftLayerAHAT_bounds v1 hb0 hb1 j).1
      · intro j
        simp only [eVec_apply, Matrix.cons_val_zero]
        exact (eval_nextShiftLayerAHAT_bounds v1 hb0 hb1 j).2
      · intro j
        simp only [eVec_apply, Matrix.cons_val_one]
        exact (hv2_base j ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w j)
      · intro j
        simp only [eVec_apply, Matrix.cons_val_two]
        exact (hv2_base j ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w j)
  | untilOp φ ψ ihφ ihψ =>
    obtain ⟨Tφ, hTφ⟩ := ihφ fun Θ h ↦ hPs Θ (by simp [ltlcpPreds, h])
    obtain ⟨Tψ, hTψ⟩ := ihψ fun Θ h ↦ hPs Θ (by simp [ltlcpPreds, h])
    let Tnotφ : AHAT d₀ (d₀ + 1) :=
      Tφ.comp ((applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] notBitAHAT).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀ + 1, Nat.lt_succ_self _⟩)))
    let Tχ : AHAT d₀ (d₀ + 1) :=
      Tnotφ.comp ((runSubAHAT (r := 1) Tψ).comp
        ((applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitAHAT).comp
          ((applyGadgetAHAT ![⟨d₀ + 2, Nat.lt_succ_self _⟩] notBitAHAT).comp
            (AHAT.ofAffine (keepBaseCoord d₀ 4 ⟨d₀ + 3, Nat.lt_succ_self _⟩)))))
    have hTχ : ∀ (w : List α) (hw : w ≠ []) (j : Fin w.length),
        eTake (d := d₀) (r := 1) (Tχ.eval (ahatBaseSeq eα Ps w) j) = ahatBaseSeq eα Ps w j ∧
        Tχ.eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩ =
          if LTLCP.Sat w hw φ j ∧ ¬ LTLCP.Sat w hw ψ j then 1 else 0 := by
      intro w hw j
      have hnotφ : ∀ k : Fin w.length,
          eTake (d := d₀) (r := 1) (Tnotφ.eval (ahatBaseSeq eα Ps w) k) = ahatBaseSeq eα Ps w k ∧
          Tnotφ.eval (ahatBaseSeq eα Ps w) k ⟨d₀, Nat.lt_succ_self d₀⟩ =
            if ¬ LTLCP.Sat w hw φ k then 1 else 0 := by
        intro k
        have h1 := eval_applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] notBitAHAT
          (Tφ.eval (ahatBaseSeq eα Ps w)) k
        have hk := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, Nat.lt_succ_self _⟩
          ((applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] notBitAHAT).eval
            (Tφ.eval (ahatBaseSeq eα Ps w)) k)
        refine ⟨?_, ?_⟩
        · simp only [Tnotφ, AHAT.eval_comp, AHAT.eval_ofAffine]; rw [hk.1]
          apply eVec_ext; intro a; rw [eTake_apply]
          exact (eTake_coord h1.1 a.val (by omega)).trans (eTake_coord (hTφ w hw k).1 a.val a.isLt)
        · simp only [Tnotφ, AHAT.eval_comp, AHAT.eval_ofAffine]
          rw [hk.2, h1.2, eval_notBitAHAT]
          simp only [eVec_apply, Matrix.cons_val_zero, (hTφ w hw k).2]
          split_ifs <;> norm_num
      have happ : Tnotφ.eval (ahatBaseSeq eα Ps w) =
          fun k ↦ eAppend (ahatBaseSeq eα Ps w k)
            (eVec fun _ : Fin 1 ↦
              Tnotφ.eval (ahatBaseSeq eα Ps w) k ⟨d₀, Nat.lt_succ_self d₀⟩) := by
        funext k; apply eVec_ext; intro m
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
        · rw [eAppend_castAdd]; exact eTake_coord (hnotφ k).1 a.val a.isLt
        · fin_cases b; rw [eAppend_natAdd]; simp only [eVec_apply]
          exact congrArg (Tnotφ.eval (ahatBaseSeq eα Ps w) k) (by ext; simp)
      have hrun := eval_runSubAHAT (r := 1) Tψ (ahatBaseSeq eα Ps w)
        (fun k ↦ eVec fun _ : Fin 1 ↦ Tnotφ.eval (ahatBaseSeq eα Ps w) k ⟨d₀, Nat.lt_succ_self d₀⟩)
        (fun k ↦ (hTψ w hw k).1) j
      set u2 := (runSubAHAT (r := 1) Tψ).eval (Tnotφ.eval (ahatBaseSeq eα Ps w))
      have hu2_take : eTake (d := d₀ + 1) (r := 1) (u2 j) = Tnotφ.eval (ahatBaseSeq eα Ps w) j := by
        dsimp only [u2]
        conv_lhs => rw [happ]
        rw [hrun.1]
        exact (congrFun happ j).symm
      have hu2_last : u2 j ⟨d₀ + 1, Nat.lt_succ_self _⟩ =
          if LTLCP.Sat w hw ψ j then 1 else 0 := by
        dsimp only [u2]
        conv_lhs => rw [happ]
        rw [hrun.2, (hTψ w hw j).2]
      have hor := eval_applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitAHAT u2 j
      set u3 := (applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitAHAT).eval u2
      have hnot2 := eval_applyGadgetAHAT ![⟨d₀ + 2, Nat.lt_succ_self _⟩] notBitAHAT u3 j
      have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 4) ⟨d₀ + 3, Nat.lt_succ_self _⟩
        ((applyGadgetAHAT ![⟨d₀ + 2, Nat.lt_succ_self _⟩] notBitAHAT).eval u3 j)
      refine ⟨?_, ?_⟩
      · simp only [Tχ, AHAT.eval_comp, AHAT.eval_ofAffine]; rw [hkeep.1]
        apply eVec_ext; intro a; rw [eTake_apply]
        exact (eTake_coord hnot2.1 a.val (by omega)).trans
          ((eTake_coord hor.1 a.val (by omega)).trans
            ((eTake_coord hu2_take a.val (by omega)).trans
              (eTake_coord (hnotφ j).1 a.val a.isLt)))
      · simp only [Tχ, AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hkeep.2, hnot2.2, eval_notBitAHAT]
        simp only [eVec_apply, Matrix.cons_val_zero, u3, hor.2, eval_orBitAHAT,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hu2_d0 : u2 j ⟨d₀, by omega⟩ = if ¬ LTLCP.Sat w hw φ j then 1 else 0 :=
          (eTake_coord hu2_take d₀ (Nat.lt_succ_self d₀)).trans (hnotφ j).2
        rw [hu2_d0, hu2_last]
        by_cases h1 : LTLCP.Sat w hw φ j <;> by_cases h2 : LTLCP.Sat w hw ψ j <;>
          simp [h1, h2]
    let Tχ' : AHAT d₀ (d₀ + 1) :=
      Tχ.comp ((applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosAHAT).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀ + 1, Nat.lt_succ_self _⟩)))
    let T : AHAT d₀ (d₀ + 1) :=
      Tψ.comp ((runSubAHAT (r := 1) Tχ').comp (.cons untilAttnLayerAHAT .nil))
    refine ⟨T, fun w hw i ↦ ?_⟩
    have hn : 0 < w.length := List.length_pos_of_ne_nil hw
    have hTχ' : ∀ k : Fin w.length,
        eTake (d := d₀) (r := 1) (Tχ'.eval (ahatBaseSeq eα Ps w) k) = ahatBaseSeq eα Ps w k ∧
        Tχ'.eval (ahatBaseSeq eα Ps w) k ⟨d₀, Nat.lt_succ_self d₀⟩ =
          if k.val + 1 < w.length ∧ LTLCP.Sat w hw φ k ∧ ¬ LTLCP.Sat w hw ψ k then 1 else 0 := by
      intro k
      set vχ := Tχ.eval (ahatBaseSeq eα Ps w)
      have hvχ_base : ∀ j (a : Fin d₀), vχ j ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w j a :=
        fun j a ↦ eTake_coord (hTχ w hw j).1 a.val a.isLt
      have hgad := eval_applyGadgetAHAT
        ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosAHAT vχ k
      have hk := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, Nat.lt_succ_self _⟩
        ((applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosAHAT).eval vχ k)
      refine ⟨?_, ?_⟩
      · simp only [Tχ', AHAT.eval_comp, AHAT.eval_ofAffine]; rw [hk.1]
        apply eVec_ext; intro a; rw [eTake_apply]
        exact (eTake_coord hgad.1 a.val (by omega)).trans (hvχ_base k a)
      · simp only [Tχ', AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hk.2, hgad.2, eval_lastPosAHAT hn]
        · simp only [eVec_apply, Matrix.cons_val_zero, vχ, (hTχ w hw k).2]
          by_cases hlt : k.val + 1 < w.length <;>
            by_cases h1 : LTLCP.Sat w hw φ k <;> by_cases h2 : LTLCP.Sat w hw ψ k <;>
            simp [hlt, h1, h2]
        · intro j; simp only [eVec_apply, Matrix.cons_val_zero, vχ, (hTχ w hw j).2]
          split_ifs <;> norm_num
        · intro j; simp only [eVec_apply, Matrix.cons_val_zero, vχ, (hTχ w hw j).2]
          split_ifs <;> norm_num
        · intro j; simp only [eVec_apply, Matrix.cons_val_one]
          exact (hvχ_base j ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w j)
        · intro j; simp only [eVec_apply, Matrix.cons_val_two]
          exact (hvχ_base j ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w j)
    have happ : Tψ.eval (ahatBaseSeq eα Ps w) =
        fun k ↦ eAppend (ahatBaseSeq eα Ps w k)
          (eVec fun _ : Fin 1 ↦ Tψ.eval (ahatBaseSeq eα Ps w) k ⟨d₀, Nat.lt_succ_self d₀⟩) := by
      funext k; apply eVec_ext; intro m
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
      · rw [eAppend_castAdd]; exact eTake_coord (hTψ w hw k).1 a.val a.isLt
      · fin_cases b; rw [eAppend_natAdd]; simp only [eVec_apply]
        exact congrArg (Tψ.eval (ahatBaseSeq eα Ps w) k) (by ext; simp)
    set v2 := (runSubAHAT (r := 1) Tχ').eval (Tψ.eval (ahatBaseSeq eα Ps w))
    have hv2_take : ∀ k, eTake (d := d₀ + 1) (r := 1) (v2 k) = Tψ.eval (ahatBaseSeq eα Ps w) k :=
      fun k ↦ by
        have h := (eval_runSubAHAT (r := 1) Tχ' (ahatBaseSeq eα Ps w)
          (fun j ↦ eVec fun _ : Fin 1 ↦ Tψ.eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩)
          (fun j ↦ (hTχ' j).1) k).1
        dsimp only [v2]
        conv_lhs => rw [happ]
        rw [h]
        exact (congrFun happ k).symm
    have hv2_last : ∀ k : Fin w.length, v2 k ⟨d₀ + 1, Nat.lt_succ_self _⟩ =
        if k.val + 1 < w.length ∧ LTLCP.Sat w hw φ k ∧ ¬ LTLCP.Sat w hw ψ k then 1 else 0 :=
      fun k ↦ by
        have h := (eval_runSubAHAT (r := 1) Tχ' (ahatBaseSeq eα Ps w)
          (fun j ↦ eVec fun _ : Fin 1 ↦ Tψ.eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩)
          (fun j ↦ (hTχ' j).1) k).2
        dsimp only [v2]
        conv_lhs => rw [happ]
        rw [h, (hTχ' k).2]
    have hv2_base : ∀ k (a : Fin d₀), v2 k ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w k a :=
      fun k a ↦ (eTake_coord (hv2_take k) a.val (by omega)).trans
        (eTake_coord (hTψ w hw k).1 a.val a.isLt)
    have hb : ∀ k : Fin w.length,
        v2 k ⟨d₀ + 1, Nat.lt_succ_self _⟩ = 0 ∨ v2 k ⟨d₀ + 1, Nat.lt_succ_self _⟩ = 1 := by
      intro k; rw [hv2_last k]; split_ifs <;> simp
    have hlast0 :
        v2 ⟨w.length - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨d₀ + 1, Nat.lt_succ_self _⟩ = 0 := by
      rw [hv2_last]
      have hnot : ¬ (w.length - 1 + 1 < w.length) := by omega
      simp [hnot]
    obtain ⟨j₀, hij₀, hj₀, hmin⟩ :=
      exists_min_zero_ge hn (fun k ↦ v2 k ⟨d₀ + 1, Nat.lt_succ_self _⟩) hb hlast0 i
    have hcos : ∀ k, v2 k ⟨3, by omega⟩ = Real.cos (uhatAngle k.val) :=
      fun k ↦ (hv2_base k ⟨3, by omega⟩).trans (ahatBaseSeq_cos eα Ps w k)
    have hsin : ∀ k, v2 k ⟨4, by omega⟩ = Real.sin (uhatAngle k.val) :=
      fun k ↦ (hv2_base k ⟨4, by omega⟩).trans (ahatBaseSeq_sin eα Ps w k)
    have hatt := eval_untilAttnLayerAHAT hd₀ v2 hcos hsin hb i j₀ hij₀ hj₀ hmin
    refine ⟨?_, ?_⟩
    · simp only [T, AHAT.eval_comp, AHAT.eval_cons, AHAT.eval_nil]
      rw [hatt.1]
      apply eVec_ext; intro a; rw [eTake_apply]; exact hv2_base i a
    · simp only [T, AHAT.eval_comp, AHAT.eval_cons, AHAT.eval_nil]
      rw [hatt.2]
      have hv2_ψ : v2 j₀ ⟨d₀, by omega⟩ = if LTLCP.Sat w hw ψ j₀ then 1 else 0 :=
        (eTake_coord (hv2_take j₀) d₀ (Nat.lt_succ_self d₀)).trans (hTψ w hw j₀).2
      rw [hv2_ψ]
      have h0 : ¬ (j₀.val + 1 < w.length ∧ LTLCP.Sat w hw φ j₀ ∧ ¬ LTLCP.Sat w hw ψ j₀) := by
        intro hc
        rw [hv2_last j₀] at hj₀
        simp only [hc] at hj₀
        norm_num at hj₀
      have hmin' : ∀ k : Fin w.length, i ≤ k → k < j₀ →
          k.val + 1 < w.length ∧ LTLCP.Sat w hw φ k ∧ ¬ LTLCP.Sat w hw ψ k := by
        intro k hik hkj
        have hk1 := hmin k hik hkj
        rw [hv2_last k] at hk1
        by_contra hnc
        simp only [hnc, ↓reduceIte] at hk1
        norm_num at hk1
      have hiff := until_iff_at_first_zero (LTLCP.Sat w hw φ) (LTLCP.Sat w hw ψ) i j₀ hij₀ h0 hmin'
      rw [LTLCP.sat_untilOp, hiff]
  | countLeftPred Θ φ ih =>
    have hΘ : Θ ∈ Ps := hPs Θ (by simp [ltlcpPreds])
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hΘ
    obtain ⟨Tφ, hTφ⟩ := ih fun Θ' h ↦ hPs Θ' (by simp [ltlcpPreds, h])
    let predIdx : Fin d₀ := ⟨6 + m + 2 * r, by omega⟩
    let predLastIdx : Fin d₀ := ⟨6 + m + 2 * r + 1, by omega⟩
    let Tcount : AHAT d₀ (d₀ + 1) :=
      Tφ.comp ((countBothAHAT hd₀).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀, by omega⟩)))
    let T : AHAT d₀ (d₀ + 1) :=
      Tcount.comp (applyCountPredAHAT hd₀ predIdx predLastIdx)
    refine ⟨T, fun w hw i ↦ ?_⟩
    have hn : 0 < w.length := List.length_pos_of_ne_nil hw
    set v1 := Tφ.eval (ahatBaseSeq eα Ps w)
    have hv1_base : ∀ j (a : Fin d₀), v1 j ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w j a :=
      fun j a ↦ eTake_coord (hTφ w hw j).1 a.val a.isLt
    have hv1_pos : ∀ j, v1 j ⟨0, by omega⟩ = (j.val : ℝ) :=
      fun j ↦ (hv1_base j ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w j)
    have hv1_inv : ∀ j, v1 j ⟨1, by omega⟩ = 1 / ((j.val : ℝ) + 1) :=
      fun j ↦ (hv1_base j ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w j)
    have hv1_sq : ∀ j, v1 j ⟨5, by omega⟩ = (j.val : ℝ) ^ 2 :=
      fun j ↦ (hv1_base j ⟨5, by omega⟩).trans (ahatBaseSeq_sq eα Ps w j)
    set vc := Tcount.eval (ahatBaseSeq eα Ps w)
    have hvc : ∀ j : Fin w.length,
        eTake (d := d₀) (r := 1) (vc j) = ahatBaseSeq eα Ps w j ∧
        vc j ⟨d₀, Nat.lt_succ_self d₀⟩ = ((countLeftFin (LTLCP.Sat w hw φ) j).val : ℝ) := by
      intro j
      have hcb := eval_countBothAHAT hd₀ hn v1 (LTLCP.Sat w hw φ) hv1_pos hv1_inv hv1_sq
        (fun k ↦ (hTφ w hw k).2) j
      have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀, by omega⟩
        ((countBothAHAT hd₀).eval v1 j)
      refine ⟨?_, ?_⟩
      · simp only [vc, Tcount, AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hkeep.1, hcb.1]
        exact (hTφ w hw j).1
      · simp only [vc, Tcount, AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hkeep.2, hcb.2.1]
    have hvc_base : ∀ j (a : Fin d₀), vc j ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w j a :=
      fun j a ↦ eTake_coord (hvc j).1 a.val a.isLt
    have hpred : ∀ j, vc j (Fin.castAdd 1 predIdx) =
        if Θ.eval w.length hn j.castSucc = true then 1 else 0 := fun j ↦ by
      rw [show Fin.castAdd 1 predIdx = ⟨predIdx.val, by omega⟩ from rfl, hvc_base j predIdx]
      simpa [predIdx, hr_eq] using ahatBaseSeq_pred eα Ps w hw ⟨r, hr_lt⟩ j
    have hpredLast : ∀ j, vc j (Fin.castAdd 1 predLastIdx) =
        if Θ.eval w.length hn ⟨w.length, Nat.lt_succ_self w.length⟩ = true then 1 else 0 :=
      fun j ↦ by
        rw [show Fin.castAdd 1 predLastIdx = ⟨predLastIdx.val, by omega⟩ from rfl,
          hvc_base j predLastIdx]
        simpa [predLastIdx, hr_eq] using ahatBaseSeq_predLast eα Ps w hw ⟨r, hr_lt⟩ j
    have hres := eval_applyCountPredAHAT hd₀ hn Θ predIdx predLastIdx vc
      (fun j ↦ (hvc_base j ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w j))
      (fun j ↦ (hvc_base j ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w j))
      (fun j ↦ (hvc_base j ⟨5, by omega⟩).trans (ahatBaseSeq_sq eα Ps w j))
      hpred hpredLast i (countLeftFin (LTLCP.Sat w hw φ) i) (hvc i).2
    refine ⟨?_, ?_⟩
    · simp only [T, AHAT.eval_comp]; rw [hres.1, (hvc i).1]
    · simp only [T, AHAT.eval_comp, LTLCP.sat_countLeftPred]; exact hres.2
  | countRightPred Θ φ ih =>
    have hΘ : Θ ∈ Ps := hPs Θ (by simp [ltlcpPreds])
    obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hΘ
    obtain ⟨Tφ, hTφ⟩ := ih fun Θ' h ↦ hPs Θ' (by simp [ltlcpPreds, h])
    let predIdx : Fin d₀ := ⟨6 + m + 2 * r, by omega⟩
    let predLastIdx : Fin d₀ := ⟨6 + m + 2 * r + 1, by omega⟩
    let Tcount : AHAT d₀ (d₀ + 1) :=
      Tφ.comp ((countBothAHAT hd₀).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀ + 1, Nat.lt_succ_self _⟩)))
    let T : AHAT d₀ (d₀ + 1) :=
      Tcount.comp (applyCountPredAHAT hd₀ predIdx predLastIdx)
    refine ⟨T, fun w hw i ↦ ?_⟩
    have hn : 0 < w.length := List.length_pos_of_ne_nil hw
    set v1 := Tφ.eval (ahatBaseSeq eα Ps w)
    have hv1_base : ∀ j (a : Fin d₀), v1 j ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w j a :=
      fun j a ↦ eTake_coord (hTφ w hw j).1 a.val a.isLt
    have hv1_pos : ∀ j, v1 j ⟨0, by omega⟩ = (j.val : ℝ) :=
      fun j ↦ (hv1_base j ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w j)
    have hv1_inv : ∀ j, v1 j ⟨1, by omega⟩ = 1 / ((j.val : ℝ) + 1) :=
      fun j ↦ (hv1_base j ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w j)
    have hv1_sq : ∀ j, v1 j ⟨5, by omega⟩ = (j.val : ℝ) ^ 2 :=
      fun j ↦ (hv1_base j ⟨5, by omega⟩).trans (ahatBaseSeq_sq eα Ps w j)
    set vc := Tcount.eval (ahatBaseSeq eα Ps w)
    have hvc : ∀ j : Fin w.length,
        eTake (d := d₀) (r := 1) (vc j) = ahatBaseSeq eα Ps w j ∧
        vc j ⟨d₀, Nat.lt_succ_self d₀⟩ = ((countRightFin (LTLCP.Sat w hw φ) j).val : ℝ) := by
      intro j
      have hcb := eval_countBothAHAT hd₀ hn v1 (LTLCP.Sat w hw φ) hv1_pos hv1_inv hv1_sq
        (fun k ↦ (hTφ w hw k).2) j
      have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, Nat.lt_succ_self _⟩
        ((countBothAHAT hd₀).eval v1 j)
      refine ⟨?_, ?_⟩
      · simp only [vc, Tcount, AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hkeep.1, hcb.1]
        exact (hTφ w hw j).1
      · simp only [vc, Tcount, AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hkeep.2, hcb.2.2]
    have hvc_base : ∀ j (a : Fin d₀), vc j ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w j a :=
      fun j a ↦ eTake_coord (hvc j).1 a.val a.isLt
    have hpred : ∀ j, vc j (Fin.castAdd 1 predIdx) =
        if Θ.eval w.length hn j.castSucc = true then 1 else 0 := fun j ↦ by
      rw [show Fin.castAdd 1 predIdx = ⟨predIdx.val, by omega⟩ from rfl, hvc_base j predIdx]
      simpa [predIdx, hr_eq] using ahatBaseSeq_pred eα Ps w hw ⟨r, hr_lt⟩ j
    have hpredLast : ∀ j, vc j (Fin.castAdd 1 predLastIdx) =
        if Θ.eval w.length hn ⟨w.length, Nat.lt_succ_self w.length⟩ = true then 1 else 0 :=
      fun j ↦ by
        rw [show Fin.castAdd 1 predLastIdx = ⟨predLastIdx.val, by omega⟩ from rfl,
          hvc_base j predLastIdx]
        simpa [predLastIdx, hr_eq] using ahatBaseSeq_predLast eα Ps w hw ⟨r, hr_lt⟩ j
    have hres := eval_applyCountPredAHAT hd₀ hn Θ predIdx predLastIdx vc
      (fun j ↦ (hvc_base j ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w j))
      (fun j ↦ (hvc_base j ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w j))
      (fun j ↦ (hvc_base j ⟨5, by omega⟩).trans (ahatBaseSeq_sq eα Ps w j))
      hpred hpredLast i (countRightFin (LTLCP.Sat w hw φ) i) (hvc i).2
    refine ⟨?_, ?_⟩
    · simp only [T, AHAT.eval_comp]; rw [hres.1, (hvc i).1]
    · simp only [T, AHAT.eval_comp, LTLCP.sat_countRightPred]; exact hres.2
  | linearIneq k c φs d ψs ihφ ihψ =>
    have hφ_all : ∀ r : Fin k, ∃ T : AHAT d₀ (d₀ + 1),
        ∀ (w : List α) (hw : w ≠ []) (i : Fin w.length),
          eTake (d := d₀) (r := 1) (T.eval (ahatBaseSeq eα Ps w) i) = ahatBaseSeq eα Ps w i ∧
          T.eval (ahatBaseSeq eα Ps w) i ⟨d₀, Nat.lt_succ_self d₀⟩ =
            if LTLCP.Sat w hw (φs r) i then 1 else 0 := fun r ↦
      ihφ r fun Θ h ↦ hPs Θ (by
        simp only [ltlcpPreds, List.mem_append, List.mem_flatten, List.mem_ofFn]
        exact Or.inl ⟨ltlcpPreds (φs r), ⟨r, rfl⟩, h⟩)
    have hψ_all : ∀ r : Fin k, ∃ T : AHAT d₀ (d₀ + 1),
        ∀ (w : List α) (hw : w ≠ []) (i : Fin w.length),
          eTake (d := d₀) (r := 1) (T.eval (ahatBaseSeq eα Ps w) i) = ahatBaseSeq eα Ps w i ∧
          T.eval (ahatBaseSeq eα Ps w) i ⟨d₀, Nat.lt_succ_self d₀⟩ =
            if LTLCP.Sat w hw (ψs r) i then 1 else 0 := fun r ↦
      ihψ r fun Θ h ↦ hPs Θ (by
        simp only [ltlcpPreds, List.mem_append, List.mem_flatten, List.mem_ofFn]
        exact Or.inr ⟨ltlcpPreds (ψs r), ⟨r, rfl⟩, h⟩)
    let Tleft : Fin k → AHAT d₀ (d₀ + 1) := fun r ↦
      (hφ_all r).choose.comp ((countBothAHAT hd₀).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀, by omega⟩)))
    let Tright : Fin k → AHAT d₀ (d₀ + 1) := fun r ↦
      (hψ_all r).choose.comp ((countBothAHAT hd₀).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀ + 1, Nat.lt_succ_self _⟩)))
    let TsumL : AHAT d₀ (d₀ + 1) := linearCombAHAT (fun r ↦ (c r : ℝ)) Tleft
    let TsumR : AHAT d₀ (d₀ + 1) := linearCombAHAT (fun r ↦ (d r : ℝ)) Tright
    let TsumAll : AHAT d₀ (d₀ + 1) :=
      linearCombAHAT (k := 2) (fun _ ↦ (1 : ℝ)) ![TsumL, TsumR]
    let T : AHAT d₀ (d₀ + 1) :=
      TsumAll.comp ((applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] nonnegIntIndicatorAHAT).comp
        (AHAT.ofAffine (keepBaseCoord d₀ 2 ⟨d₀ + 1, Nat.lt_succ_self _⟩)))
    refine ⟨T, fun w hw i ↦ ?_⟩
    have hn : 0 < w.length := List.length_pos_of_ne_nil hw
    have hTleft : ∀ (r : Fin k) (j : Fin w.length),
        eTake (d := d₀) (r := 1) ((Tleft r).eval (ahatBaseSeq eα Ps w) j) = ahatBaseSeq eα Ps w j ∧
        (Tleft r).eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩ =
          ((countLeftFin (LTLCP.Sat w hw (φs r)) j).val : ℝ) := by
      intro r j
      set v1 := (hφ_all r).choose.eval (ahatBaseSeq eα Ps w)
      have hv1_base : ∀ t (a : Fin d₀), v1 t ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w t a :=
        fun t a ↦ eTake_coord ((hφ_all r).choose_spec w hw t).1 a.val a.isLt
      have hcb := eval_countBothAHAT hd₀ hn v1 (LTLCP.Sat w hw (φs r))
        (fun t ↦ (hv1_base t ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w t))
        (fun t ↦ (hv1_base t ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w t))
        (fun t ↦ (hv1_base t ⟨5, by omega⟩).trans (ahatBaseSeq_sq eα Ps w t))
        (fun t ↦ ((hφ_all r).choose_spec w hw t).2) j
      have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀, by omega⟩
        ((countBothAHAT hd₀).eval v1 j)
      refine ⟨?_, ?_⟩
      · simp only [Tleft, AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hkeep.1, hcb.1]
        exact ((hφ_all r).choose_spec w hw j).1
      · simp only [Tleft, AHAT.eval_comp, AHAT.eval_ofAffine]; rw [hkeep.2, hcb.2.1]
    have hTright : ∀ (r : Fin k) (j : Fin w.length),
        eTake (d := d₀) (r := 1) ((Tright r).eval (ahatBaseSeq eα Ps w) j) = ahatBaseSeq eα Ps w j ∧
        (Tright r).eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩ =
          ((countRightFin (LTLCP.Sat w hw (ψs r)) j).val : ℝ) := by
      intro r j
      set v1 := (hψ_all r).choose.eval (ahatBaseSeq eα Ps w)
      have hv1_base : ∀ t (a : Fin d₀), v1 t ⟨a.val, by omega⟩ = ahatBaseSeq eα Ps w t a :=
        fun t a ↦ eTake_coord ((hψ_all r).choose_spec w hw t).1 a.val a.isLt
      have hcb := eval_countBothAHAT hd₀ hn v1 (LTLCP.Sat w hw (ψs r))
        (fun t ↦ (hv1_base t ⟨0, by omega⟩).trans (ahatBaseSeq_pos eα Ps w t))
        (fun t ↦ (hv1_base t ⟨1, by omega⟩).trans (ahatBaseSeq_inv eα Ps w t))
        (fun t ↦ (hv1_base t ⟨5, by omega⟩).trans (ahatBaseSeq_sq eα Ps w t))
        (fun t ↦ ((hψ_all r).choose_spec w hw t).2) j
      have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, Nat.lt_succ_self _⟩
        ((countBothAHAT hd₀).eval v1 j)
      refine ⟨?_, ?_⟩
      · simp only [Tright, AHAT.eval_comp, AHAT.eval_ofAffine]
        rw [hkeep.1, hcb.1]
        exact ((hψ_all r).choose_spec w hw j).1
      · simp only [Tright, AHAT.eval_comp, AHAT.eval_ofAffine]; rw [hkeep.2, hcb.2.2]
    have hL : ∀ j,
        eTake (d := d₀) (r := 1) (TsumL.eval (ahatBaseSeq eα Ps w) j) = ahatBaseSeq eα Ps w j ∧
        TsumL.eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩ =
          ∑ r : Fin k, (c r : ℝ) * ((countLeftFin (LTLCP.Sat w hw (φs r)) j).val : ℝ) := by
      intro j
      obtain ⟨h1, h2⟩ := eval_linearCombAHAT (fun r ↦ (c r : ℝ)) Tleft (ahatBaseSeq eα Ps w)
        (fun r t ↦ (hTleft r t).1) j
      refine ⟨h1, h2.trans (Finset.sum_congr rfl fun r _ ↦ by rw [(hTleft r j).2])⟩
    have hR : ∀ j,
        eTake (d := d₀) (r := 1) (TsumR.eval (ahatBaseSeq eα Ps w) j) = ahatBaseSeq eα Ps w j ∧
        TsumR.eval (ahatBaseSeq eα Ps w) j ⟨d₀, Nat.lt_succ_self d₀⟩ =
          ∑ r : Fin k, (d r : ℝ) * ((countRightFin (LTLCP.Sat w hw (ψs r)) j).val : ℝ) := by
      intro j
      obtain ⟨h1, h2⟩ := eval_linearCombAHAT (fun r ↦ (d r : ℝ)) Tright (ahatBaseSeq eα Ps w)
        (fun r t ↦ (hTright r t).1) j
      refine ⟨h1, h2.trans (Finset.sum_congr rfl fun r _ ↦ by rw [(hTright r j).2])⟩
    have hAll := eval_linearCombAHAT (k := 2) (fun _ ↦ (1 : ℝ)) ![TsumL, TsumR]
      (ahatBaseSeq eα Ps w) (fun r j ↦ by
        fin_cases r
        · exact (hL j).1
        · exact (hR j).1) i
    let zInt : ℤ :=
      (∑ r : Fin k, c r * ((countLeftFin (LTLCP.Sat w hw (φs r)) i).val : ℤ)) +
      (∑ r : Fin k, d r * ((countRightFin (LTLCP.Sat w hw (ψs r)) i).val : ℤ))
    have hAll_val :
        TsumAll.eval (ahatBaseSeq eα Ps w) i ⟨d₀, Nat.lt_succ_self d₀⟩ = (zInt : ℝ) := by
      rw [hAll.2, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
        (hL i).2, (hR i).2, zInt, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hgad := eval_applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] nonnegIntIndicatorAHAT
      (TsumAll.eval (ahatBaseSeq eα Ps w)) i
    have hkeep := keepBaseCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, Nat.lt_succ_self _⟩
      ((applyGadgetAHAT ![⟨d₀, Nat.lt_succ_self d₀⟩] nonnegIntIndicatorAHAT).eval
        (TsumAll.eval (ahatBaseSeq eα Ps w)) i)
    refine ⟨?_, ?_⟩
    · simp only [T, AHAT.eval_comp, AHAT.eval_ofAffine]; rw [hkeep.1]
      apply eVec_ext; intro a; rw [eTake_apply]
      exact (eTake_coord hgad.1 a.val (by omega)).trans (eTake_coord hAll.1 a.val a.isLt)
    · simp only [T, AHAT.eval_comp, AHAT.eval_ofAffine]
      rw [hkeep.2, hgad.2]
      have hind := eval_nonnegIntIndicatorAHAT
        (fun r ↦ eVec fun s : Fin 1 ↦
          TsumAll.eval (ahatBaseSeq eα Ps w) r (![⟨d₀, Nat.lt_succ_self d₀⟩] s))
        i zInt (by simp [hAll_val])
      simpa [LTLCP.sat_linearIneq, zInt] using hind

/-- **Theorem 2 (`\label{thm:terms}`, `main.tex:592-597`)**: Let `α` be a finite alphabet and `φ`
an `LTL(C, +)` formula over `α`. There is an Average Hard Attention Transformer (`AHAT`) that
accepts `L(φ)`. -/
theorem ltlcp_ahat_accepted {α : Type*} [Finite α] (φ : LTLCP α) :
    IsAHATLanguage φ.lang := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let Ps : List UnaryNumPred := ltlcpPreds φ
  let d₀ := 6 + Fintype.card α + 2 * Ps.length
  obtain ⟨T0, hT0⟩ := ltlcp_ahat_poswise eα Ps φ (fun _ h ↦ h)
  simp only [propBit_eq] at hT0
  let readoutAff : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap (fun _ k ↦ if k.val = d₀ then 2 else 0) (fun _ ↦ -1)
  let T : AHAT d₀ 1 := T0.comp (AHAT.ofAffine readoutAff)
  rw [isAHATLanguage_iff]
  refine ⟨d₀, 1, T, AHAT.accepts_iff.mpr
    ⟨ahatTokenEmb eα Ps.length, ahatPosEnc (Fintype.card α) Ps, eVec ![1], fun w hw ↦ ?_⟩⟩
  have heval : T.evalWord (ahatTokenEmb eα Ps.length) (ahatPosEnc (Fintype.card α) Ps) (eVec ![1])
      w hw =
      2 * (T0.eval (ahatBaseSeq eα Ps w) ⟨0, List.length_pos_of_ne_nil hw⟩
        ⟨d₀, Nat.lt_succ_self d₀⟩) - 1 := by
    rw [AHAT.evalWord_eq, ahatBaseSeq_eq]
    simp only [T, AHAT.eval_comp, AHAT.eval_ofAffine, inner_eq_sum, Fin.sum_univ_one, eVec_apply,
      Matrix.cons_val_zero, one_mul, readoutAff, mkAffineMap_apply]
    rw [Finset.sum_eq_single (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1))]
    · simp; ring
    · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hd; exact absurd (Finset.mem_univ _) hd
  rw [heval, (hT0 w hw ⟨0, List.length_pos_of_ne_nil hw⟩).2, mem_ltlcpLang_iff]
  constructor
  · rintro ⟨_, hsat⟩
    simp [hsat]
  · intro hnot
    have hnsat : ¬ LTLCP.Sat w hw φ ⟨0, List.length_pos_of_ne_nil hw⟩ := fun hs ↦ hnot ⟨hw, hs⟩
    simp [hnsat]

end Papers.arxiv_2310_03817
