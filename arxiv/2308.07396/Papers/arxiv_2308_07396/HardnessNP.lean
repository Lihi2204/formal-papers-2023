module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessPolyhedron
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\mathrm{NP}$ Membership for Degenerate Alpha-Tree Existence

Proves polynomial-bounded completeness and unconditional membership
`degenerateAlphaTreeLanguage_inNP : InNP encodeRatNetworkInput degenerateAlphaTreeLanguage`,
corresponding to the $\mathrm{NP}$-membership half of Theorem 4.2 (`thm:rep_prop_hard`) of
Brandenberg and Stursberg, *Extremal solutions for Network Flow with Differential Constraints -- A
Generalization of Spanning Trees* (`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.alphaTreeNonExtremalVerifier_complete`: existence of a conforming
  alpha-tree and non-extremal feasible differential flow yields a polynomial-size witness
  accepted by `alphaTreeNonExtremalVerifier`.
- `Papers.arxiv_2308_07396.degenerateAlphaTreeLanguage_inNP`: unconditional membership of
  `degenerateAlphaTreeLanguage` in `Computability.InNP encodeRatNetworkInput`.

## Source correspondence

First half of the proof of `thm:rep_prop_hard` in Section 4.2 of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_07396

open Computability Matrix

/-! ### 1. Witness Size Bounds and Polyhedral Completeness -/

section MainNP

private lemma length_encodeBinaryNat_le_of_lt_pow {x M : ℕ} (hx : x < 2 ^ M) :
    (encodeBinaryNat x).length ≤ M := by
  induction M generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ M ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hlen : (encodeBinaryNat x).length = (encodeBinaryNat (x / 2)).length + 1 := by
        rw [encodeBinaryNat_def, encodeBinaryNat_def]
        rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
        · rw [show 2 * k / 2 = k by omega, Nat.bit0_bits k (by omega), List.length_cons]
        · rw [show (2 * k + 1) / 2 = k by omega, Nat.bit1_bits k, List.length_cons]
      rw [hlen]
      exact Nat.succ_le_succ (ih (by omega))

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    calc (n + 1) * n.factorial ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ (n + 1) * (n + 1) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := by ring

private lemma nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

private lemma length_encodeBinaryNatList_bound (ds : List ℕ) (B : ℕ)
    (hB : ∀ x ∈ ds, (encodeBinaryNat x).length ≤ B) :
    (encodeBinaryNatList ds).length ≤ ds.length * (2 * B + 2) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hfm : ((encodeBinaryNat d).flatMap fun b ↦ [true, b]).length =
        2 * (encodeBinaryNat d).length := by
      induction encodeBinaryNat d with
      | nil => rfl
      | cons _ _ ih' => simp; omega
    have h1 := hB d (List.mem_cons_self ..)
    have h2 := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm,
      show ([false, false] : List Bool).length = 2 by rfl, List.length_cons,
      Nat.add_mul, one_mul]
    omega

private lemma flatMap_eq_len_getElem {α : Type*} (l : List α) (f : α → List ℕ) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf x (List.mem_cons_self ..), ih fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)]
    ring

private lemma flatMap_getElem_of_const_len {α : Type*} (l : List α) (f : α → List ℕ) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) (i : ℕ) (hi : i < l.length)
    (j : ℕ) (hj : j < c) :
    (l.flatMap f)[i * c + j]'(by
      rw [flatMap_eq_len_getElem l f c hf]
      nlinarith) = (f (l[i]'hi))[j]'(by rw [hf _ (List.getElem_mem hi)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf x (List.mem_cons_self ..)]; exact hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlenx : (f x).length = c := hf x (List.mem_cons_self ..)
      have hi' : i' < xs.length := by simp only [List.length_cons] at hi; omega
      have hlt' : i' * c + j < (xs.flatMap f).length := by
        rw [flatMap_eq_len_getElem xs f c fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)]
        nlinarith
      rw [List.getElem_append_right (by rw [hlenx]; nlinarith)]
      have hidx : (i' + 1) * c + j - (f x).length = i' * c + j := by
        rw [hlenx, Nat.succ_mul]; omega
      simp_rw [hidx]
      exact ih (fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)) i' hi'

/-- Completeness of `alphaTreeNonExtremalVerifier` with polynomial witness length. -/
theorem alphaTreeNonExtremalVerifier_complete (G : RatNetworkInput)
    (hG : G ∈ degenerateAlphaTreeLanguage) :
    ∃ w : List Bool,
      w.length ≤ (Polynomial.C 2000 * (Polynomial.X + Polynomial.C 1) ^ 3).eval
        (encodeRatNetworkInput G).length ∧
      alphaTreeNonExtremalVerifier (G, w) = true := by
  classical
  rcases hG with ⟨F, f, hf_mem, hF_tree, hconf, hnot_ext⟩
  obtain ⟨sideE, sideV, q₁, q₂, hq_ne, hq₁_fits, hq₂_fits, hq_bd⟩ :=
    nonExtremal_exists_two_rat_potentials G F f hf_mem hconf hnot_ext
  obtain ⟨α, dist, hα_inj, hα_inc, hF_size, hdist0, hdistStep⟩ :=
    exists_dist_of_isAlphaTree G hF_tree
  let inEF_tok := (List.finRange G.numE).map fun e ↦ if e ∈ F.edgeSet then 1 else 0
  let sideE_tok := (List.finRange G.numE).map fun e ↦ if sideE e then 1 else 0
  let inVF_tok := (List.finRange G.numV).map fun v ↦ if v ∈ F.vertexSet then 1 else 0
  let sideV_tok := (List.finRange G.numV).map fun v ↦ if sideV v then 1 else 0
  let alpha_tok := (List.finRange G.numV).map fun v ↦
    if h : v ∈ F.vertexSet then (α ⟨v, h⟩).1 else 0
  let dist_tok := (List.finRange G.numV).map fun v ↦ dist v
  let pot_tok (q : Fin G.numV → ℚ) := (List.finRange G.numV).flatMap fun u ↦ ratTokens (q u)
  let toks : List ℕ :=
    inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok ++ dist_tok ++
    pot_tok q₁ ++ pot_tok q₂
  let w : List Bool := encodeBinaryNatList toks
  refine ⟨w, ?_, ?_⟩
  · -- Polynomial length bound
    let L := (encodeRatNetworkInput G).length
    let K : ℕ := 2 ^ (4 * L)
    let B : ℕ := 4 * ((2 * G.numV).factorial * K ^ (2 * G.numV)) ^ 4
    have htok_len : toks.length = 2 * G.numE + 10 * G.numV := by
      have hp1 : (pot_tok q₁).length = G.numV * 3 := by
        simpa [pot_tok] using flatMap_eq_len_getElem (List.finRange G.numV)
          (fun u ↦ ratTokens (q₁ u)) 3 fun u _ ↦ ratTokens_length (q₁ u)
      have hp2 : (pot_tok q₂).length = G.numV * 3 := by
        simpa [pot_tok] using flatMap_eq_len_getElem (List.finRange G.numV)
          (fun u ↦ ratTokens (q₂ u)) 3 fun u _ ↦ ratTokens_length (q₂ u)
      simp only [toks, List.length_append, inEF_tok, sideE_tok, inVF_tok, sideV_tok,
        alpha_tok, dist_tok, List.length_map, List.length_finRange, hp1, hp2]
      ring
    have hnV_le : G.numV ≤ L := (numV_and_numE_le_length_encodeRatNetworkInput G).1
    have hnE_le : G.numE ≤ L := (numV_and_numE_le_length_encodeRatNetworkInput G).2
    have hq_num_le : B < 2 ^ (48 * L ^ 2 + 3) := by
      have hfac : (2 * G.numV).factorial ≤ 2 ^ (4 * L ^ 2) := by
        calc (2 * G.numV).factorial ≤ (2 * G.numV) ^ (2 * G.numV) := factorial_le_pow_self _
          _ ≤ (2 ^ (2 * G.numV)) ^ (2 * G.numV) :=
              Nat.pow_le_pow_left (nat_le_two_pow_self _) _
          _ = 2 ^ (4 * G.numV * G.numV) := by rw [← pow_mul]; ring_nf
          _ ≤ 2 ^ (4 * L ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      have hKpow : K ^ (2 * G.numV) ≤ 2 ^ (8 * L ^ 2) := by
        calc K ^ (2 * G.numV) = 2 ^ (4 * L * (2 * G.numV)) := by dsimp [K]; rw [← pow_mul]
          _ ≤ 2 ^ (8 * L ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      have hprod : ((2 * G.numV).factorial * K ^ (2 * G.numV)) ^ 4 ≤ 2 ^ (48 * L ^ 2) := by
        calc ((2 * G.numV).factorial * K ^ (2 * G.numV)) ^ 4
            ≤ (2 ^ (4 * L ^ 2) * 2 ^ (8 * L ^ 2)) ^ 4 :=
              Nat.pow_le_pow_left (Nat.mul_le_mul hfac hKpow) 4
          _ = 2 ^ (48 * L ^ 2) := by rw [← pow_add, ← pow_mul]; ring_nf
      calc B = 4 * ((2 * G.numV).factorial * K ^ (2 * G.numV)) ^ 4 := rfl
        _ ≤ 4 * 2 ^ (48 * L ^ 2) := Nat.mul_le_mul_left 4 hprod
        _ = 2 ^ (48 * L ^ 2 + 2) := by rw [pow_add, mul_comm (2 ^ (48 * L ^ 2))]; norm_num
        _ < 2 ^ (48 * L ^ 2 + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hsmall_lt (x : ℕ) (hx : x ≤ max L 1) : x < 2 ^ (48 * L ^ 2 + 3) := by
      calc x ≤ max L 1 := hx
        _ ≤ 2 ^ (max L 1) := nat_le_two_pow_self _
        _ < 2 ^ (48 * L ^ 2 + 3) := Nat.pow_lt_pow_right (by decide) (by
            have : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L; omega)
    have htok_bd : ∀ t ∈ toks, (encodeBinaryNat t).length ≤ 48 * L ^ 2 + 3 := by
      intro t ht
      refine length_encodeBinaryNat_le_of_lt_pow ?_
      simp only [toks, List.mem_append, inEF_tok, sideE_tok, inVF_tok, sideV_tok, alpha_tok,
        dist_tok, pot_tok, List.mem_map, List.mem_finRange, List.mem_flatMap, true_and] at ht
      rcases ht with (((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨v, hv⟩) |
          ⟨v, rfl⟩) | ⟨u, htu⟩) | ⟨u, htu⟩)
      · split_ifs <;> exact hsmall_lt _ (by omega)
      · split_ifs <;> exact hsmall_lt _ (by omega)
      · split_ifs <;> exact hsmall_lt _ (by omega)
      · split_ifs <;> exact hsmall_lt _ (by omega)
      · rw [← hv]; split_ifs
        · exact hsmall_lt _
            (le_trans (Nat.le_of_lt ((α ⟨v, _⟩).isLt.trans_le hnE_le)) (le_max_left _ _))
        · exact hsmall_lt _ (by omega)
      · by_cases hv0 : v = ⟨0, G.numV_pos⟩
        · subst hv0; rw [hdist0]; exact hsmall_lt _ (by omega)
        · exact hsmall_lt _ (le_trans (Nat.le_of_lt ((hdistStep v hv0).2.1.trans_le hnV_le))
            (le_max_left _ _))
      · rw [ratTokens_def] at htu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htu
        rcases htu with rfl | rfl | rfl
        · split_ifs <;> exact hsmall_lt _ (by omega)
        · exact (hq_bd u).1.trans_lt hq_num_le
        · exact (hq_bd u).2.1.trans_lt hq_num_le
      · rw [ratTokens_def] at htu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htu
        rcases htu with rfl | rfl | rfl
        · split_ifs <;> exact hsmall_lt _ (by omega)
        · exact (hq_bd u).2.2.1.trans_lt hq_num_le
        · exact (hq_bd u).2.2.2.trans_lt hq_num_le
    have hlen_w := length_encodeBinaryNatList_bound toks (48 * L ^ 2 + 3) htok_bd
    rw [htok_len] at hlen_w
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    nlinarith
  · -- Verifier accepts `w`
    have hget_tok : ∀ k, evalBits (wTokBits w k) = toks.getD k 0 := fun k ↦ by
      rw [wTokBits_def, nthBinTokenBits_encodeBinaryNatList, evalBits_encodeBinaryNat]
    have hslice_inEF (e : Fin G.numE) :
        toks.getD e.1 0 = if e ∈ F.edgeSet then 1 else 0 := by
      have he : e.1 < inEF_tok.length := by simp [inEF_tok, e.isLt]
      rw [List.getD_eq_getElem?_getD]
      simp only [toks, List.append_assoc]
      rw [List.getElem?_append_left he, List.getElem?_eq_getElem he, Option.getD_some]
      simp [inEF_tok]
    have hslice_sideE (e : Fin G.numE) :
        toks.getD (G.numE + e.1) 0 = if sideE e then 1 else 0 := by
      have hlen1 : inEF_tok.length = G.numE := by simp [inEF_tok]
      have he : e.1 < sideE_tok.length := by simp [sideE_tok, e.isLt]
      rw [List.getD_eq_getElem?_getD]
      simp only [toks, List.append_assoc]
      rw [List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_append_left he, List.getElem?_eq_getElem he, Option.getD_some]
      simp [sideE_tok]
    have hslice_inVF (v : Fin G.numV) :
        toks.getD (2 * G.numE + v.1) 0 = if v ∈ F.vertexSet then 1 else 0 := by
      have hlen1 : (inEF_tok ++ sideE_tok).length = 2 * G.numE := by
        simp [inEF_tok, sideE_tok]; ring
      have hv : v.1 < inVF_tok.length := by simp [inVF_tok, v.isLt]
      rw [List.getD_eq_getElem?_getD]
      have h1 : toks = (inEF_tok ++ sideE_tok) ++ (inVF_tok ++ sideV_tok ++ alpha_tok ++
          dist_tok ++ pot_tok q₁ ++ pot_tok q₂) := by
        simp only [toks, List.append_assoc]
      rw [h1, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hv, List.getElem?_eq_getElem hv, Option.getD_some]
      simp [inVF_tok]
    have hslice_sideV (v : Fin G.numV) :
        toks.getD (2 * G.numE + G.numV + v.1) 0 = if sideV v then 1 else 0 := by
      have hlen1 : (inEF_tok ++ sideE_tok ++ inVF_tok).length = 2 * G.numE + G.numV := by
        simp [inEF_tok, sideE_tok, inVF_tok]; ring
      have hv : v.1 < sideV_tok.length := by simp [sideV_tok, v.isLt]
      rw [List.getD_eq_getElem?_getD]
      have h1 : toks = (inEF_tok ++ sideE_tok ++ inVF_tok) ++ (sideV_tok ++ alpha_tok ++
          dist_tok ++ pot_tok q₁ ++ pot_tok q₂) := by
        simp only [toks, List.append_assoc]
      rw [h1, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hv, List.getElem?_eq_getElem hv, Option.getD_some]
      simp [sideV_tok]
    have hslice_alpha (v : Fin G.numV) :
        toks.getD (2 * G.numE + 2 * G.numV + v.1) 0 =
          if h : v ∈ F.vertexSet then (α ⟨v, h⟩).1 else 0 := by
      have hlen1 : (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok).length =
          2 * G.numE + 2 * G.numV := by
        simp [inEF_tok, sideE_tok, inVF_tok, sideV_tok]; ring
      have hv : v.1 < alpha_tok.length := by simp [alpha_tok, v.isLt]
      rw [List.getD_eq_getElem?_getD]
      have h1 : toks = (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok) ++ (alpha_tok ++
          dist_tok ++ pot_tok q₁ ++ pot_tok q₂) := by
        simp only [toks, List.append_assoc]
      rw [h1, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hv, List.getElem?_eq_getElem hv, Option.getD_some]
      simp [alpha_tok]
    have hslice_dist (v : Fin G.numV) :
        toks.getD (2 * G.numE + 3 * G.numV + v.1) 0 = dist v := by
      have hlen1 : (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok).length =
          2 * G.numE + 3 * G.numV := by
        simp [inEF_tok, sideE_tok, inVF_tok, sideV_tok, alpha_tok]; ring
      have hv : v.1 < dist_tok.length := by simp [dist_tok, v.isLt]
      rw [List.getD_eq_getElem?_getD]
      have h1 : toks = (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok) ++
          (dist_tok ++ pot_tok q₁ ++ pot_tok q₂) := by
        simp only [toks, List.append_assoc]
      rw [h1, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left hv, List.getElem?_eq_getElem hv, Option.getD_some]
      simp [dist_tok]
    have hslice_pot (which : Bool) (u : Fin G.numV) (j : ℕ) (hj : j < 3) :
        toks.getD (potBase G.numV G.numE which + 3 * u.1 + j) 0 =
          (ratTokens (if which then q₂ u else q₁ u)).getD j 0 := by
      have hpot1 : (pot_tok q₁).length = G.numV * 3 := by
        simpa [pot_tok] using flatMap_eq_len_getElem (List.finRange G.numV)
          (fun u ↦ ratTokens (q₁ u)) 3 fun u _ ↦ ratTokens_length (q₁ u)
      have hpot2 : (pot_tok q₂).length = G.numV * 3 := by
        simpa [pot_tok] using flatMap_eq_len_getElem (List.finRange G.numV)
          (fun u ↦ ratTokens (q₂ u)) 3 fun u _ ↦ ratTokens_length (q₂ u)
      have hpre :
          (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok ++ dist_tok).length =
          2 * G.numE + 4 * G.numV := by
        simp [inEF_tok, sideE_tok, inVF_tok, sideV_tok, alpha_tok, dist_tok]; ring
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      cases which
      · have h1 : toks =
            (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok ++ dist_tok) ++
            (pot_tok q₁ ++ pot_tok q₂) := by simp only [toks, List.append_assoc]
        have hidx_ge :
            (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok ++ dist_tok).length ≤
              potBase G.numV G.numE false + 3 * u.1 + j := by
          rw [hpre, potBase_def]; simp; omega
        have hlt : 3 * u.1 + j < (pot_tok q₁).length := by rw [hpot1]; have := u.isLt; omega
        rw [h1, List.getElem?_append_right hidx_ge, hpre,
          show potBase G.numV G.numE false + 3 * u.1 + j - (2 * G.numE + 4 * G.numV) =
            3 * u.1 + j by rw [potBase_def]; simp; omega,
          List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (by rw [ratTokens_length]; exact hj)]
        simp only [Option.getD_some, pot_tok]
        have heq := flatMap_getElem_of_const_len (List.finRange G.numV)
          (fun u ↦ ratTokens (q₁ u)) 3 (fun u _ ↦ ratTokens_length (q₁ u)) u.1 (by simp) j hj
        simpa [mul_comm, List.getElem_finRange] using heq
      · have h1 : toks =
            (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok ++ dist_tok ++
              pot_tok q₁) ++ pot_tok q₂ := by simp only [toks, List.append_assoc]
        have hlen_p :
            (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok ++ dist_tok ++
              pot_tok q₁).length = 2 * G.numE + 7 * G.numV := by
          rw [List.length_append, hpre, hpot1]; ring
        have hidx_ge :
            (inEF_tok ++ sideE_tok ++ inVF_tok ++ sideV_tok ++ alpha_tok ++ dist_tok ++
              pot_tok q₁).length ≤ potBase G.numV G.numE true + 3 * u.1 + j := by
          rw [hlen_p, potBase_def]; simp; omega
        have hlt : 3 * u.1 + j < (pot_tok q₂).length := by rw [hpot2]; have := u.isLt; omega
        rw [h1, List.getElem?_append_right hidx_ge, hlen_p,
          show potBase G.numV G.numE true + 3 * u.1 + j - (2 * G.numE + 7 * G.numV) =
            3 * u.1 + j by rw [potBase_def]; simp; omega,
          List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (by rw [ratTokens_length]; exact hj)]
        simp only [Option.getD_some, pot_tok]
        have heq := flatMap_getElem_of_const_len (List.finRange G.numV)
          (fun u ↦ ratTokens (q₂ u)) 3 (fun u _ ↦ ratTokens_length (q₂ u)) u.1 (by simp) j hj
        simpa [mul_comm, List.getElem_finRange] using heq
    have hqRat_eq (which : Bool) (u : Fin G.numV) :
        qRatOfW G w which u = if which then q₂ u else q₁ u := by
      have h0 := hslice_pot which u 0 (by omega)
      simp only [add_zero] at h0
      rw [qRatOfW_def, eqBits_eq_decide, hget_tok, hget_tok, hget_tok, h0,
        hslice_pot which u 1 (by omega), hslice_pot which u 2 (by omega), ratTokens_def]
      simpa [evalBits_cons, evalBits_nil] using rat_of_ratTokens (if which then q₂ u else q₁ u)
    have hden_pos (which : Bool) (u : Fin G.numV) :
        1 ≤ evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 2)) := by
      rw [hget_tok, hslice_pot which u 2 (by omega), ratTokens_def]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact (if which then q₂ u else q₁ u).den_pos
    have hpot_chk (which : Bool) : checkPotentialBits G w which = true := by
      have hfits : RatPotentialFits G F sideE sideV
          (fun u ↦ ((if which then q₂ u else q₁ u : ℚ) : ℝ)) := by
        cases which
        · exact hq₁_fits
        · exact hq₂_fits
      have hreal := (RatPotentialFits_def G F sideE sideV _).mp hfits
      have hf_eq : (G.toNetwork.elasticityMatrixᵀ *ᵥ fun u ↦ (qRatOfW G w which u : ℝ)) =
          G.toNetwork.elasticityMatrixᵀ *ᵥ fun u ↦
            ((if which then q₂ u else q₁ u : ℚ) : ℝ) := by
        congr 1; ext u; rw [hqRat_eq]
      let f' := G.toNetwork.elasticityMatrixᵀ *ᵥ fun u ↦ (qRatOfW G w which u : ℝ)
      have hf'_mem : f' ∈ G.toNetwork.diffFlowPolytope := by
        dsimp only [f']; rw [hf_eq]; exact hreal.2.1
      rcases (Network.mem_diffFlowPolytope_iff G.toNetwork f').mp hf'_mem with ⟨_, hvf, hef⟩
      have hdTotal_pos : 1 ≤ gDENat G * gDVNat G w which :=
        Nat.mul_pos (gDENat_pos G) (Finset.prod_pos fun u _ ↦ hden_pos which u)
      have hdE := evalBits_gDTotalBits G w which
      rw [checkPotentialBits_def]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
      refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
      · have hf_scale : (evalSigned (gFScaledBits G w which e) : ℝ) /
            ((gDENat G * gDVNat G w which : ℕ) : ℝ) = f' ⟨e, he⟩ := by
          have hq := congrArg (Rat.cast : ℚ → ℝ)
            (evalSigned_gFScaledBits G w which ⟨e, he⟩ (hden_pos which))
          have hdp : ((gDENat G * gDVNat G w which : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdTotal_pos)
          rw [div_eq_iff hdp, mul_comm (f' ⟨e, he⟩)]
          dsimp only [f']
          rw [Network.elasticityMatrix_transpose_mulVec_apply,
            RatNetworkInput.toNetwork_b, RatNetworkInput.toNetwork_dst,
            RatNetworkInput.toNetwork_src]
          simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast] using hq
        have htok_eq' (j : ℕ) (hj : j < 13) :
            gTokBits G (2 + 13 * e + j) = encodeBinaryNat ((edgeTokens G ⟨e, he⟩).getD j 0) := by
          rw [gTokBits_eq_encodeBinaryNat, ratNetworkTokens_get_edge_slice G ⟨e, he⟩ j hj]
        have hFL : (withBotRatTokens (G.fLower ⟨e, he⟩)).getD 0 0 =
              (edgeTokens G ⟨e, he⟩).getD 5 0 ∧
            (withBotRatTokens (G.fLower ⟨e, he⟩)).getD 1 0 =
              (edgeTokens G ⟨e, he⟩).getD 6 0 ∧
            (withBotRatTokens (G.fLower ⟨e, he⟩)).getD 2 0 =
              (edgeTokens G ⟨e, he⟩).getD 7 0 ∧
            (withBotRatTokens (G.fLower ⟨e, he⟩)).getD 3 0 =
              (edgeTokens G ⟨e, he⟩).getD 8 0 := by
          rw [edgeTokens_def]
          cases hfl : G.fLower ⟨e, he⟩ <;> cases hfu : G.fUpper ⟨e, he⟩ <;>
            simp [ratTokens_def]
        have hFU : (withTopRatTokens (G.fUpper ⟨e, he⟩)).getD 0 0 =
              (edgeTokens G ⟨e, he⟩).getD 9 0 ∧
            (withTopRatTokens (G.fUpper ⟨e, he⟩)).getD 1 0 =
              (edgeTokens G ⟨e, he⟩).getD 10 0 ∧
            (withTopRatTokens (G.fUpper ⟨e, he⟩)).getD 2 0 =
              (edgeTokens G ⟨e, he⟩).getD 11 0 ∧
            (withTopRatTokens (G.fUpper ⟨e, he⟩)).getD 3 0 =
              (edgeTokens G ⟨e, he⟩).getD 12 0 := by
          rw [edgeTokens_def]
          cases hfl : G.fLower ⟨e, he⟩ <;> cases hfu : G.fUpper ⟨e, he⟩ <;>
            simp [ratTokens_def]
        have hbrL := withBotRat_tokens_bridge (gFScaledBits G w which e)
          (gDENat G * gDVNat G w which) hdTotal_pos (G.fLower ⟨e, he⟩)
        have hbrU := withTopRat_tokens_bridge (gFScaledBits G w which e)
          (gDENat G * gDVNat G w which) hdTotal_pos (G.fUpper ⟨e, he⟩)
        rw [checkPotentialEdge_def]
        simp only [Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have heL := (hef ⟨e, he⟩).1
          rw [RatNetworkInput.toNetwork_fLower, ← hf_scale] at heL
          have h1 := hbrL.1.mpr heL
          rw [hFL.1, hFL.2.1, hFL.2.2.1, hFL.2.2.2, ← htok_eq' 5 (by omega),
            ← htok_eq' 6 (by omega), ← htok_eq' 7 (by omega), ← htok_eq' 8 (by omega),
            ← checkLowerBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)] at h1
          exact h1
        · have heU := (hef ⟨e, he⟩).2
          rw [RatNetworkInput.toNetwork_fUpper, ← hf_scale] at heU
          have h1 := hbrU.1.mpr heU
          rw [hFU.1, hFU.2.1, hFU.2.2.1, hFU.2.2.2, ← htok_eq' 9 (by omega),
            ← htok_eq' 10 (by omega), ← htok_eq' 11 (by omega), ← htok_eq' 12 (by omega),
            ← checkUpperBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)] at h1
          exact h1
        · by_cases hm : ⟨e, he⟩ ∈ F.edgeSet
          · have hmem : eqBits (wTokBits w e) [true] = true := by
              rw [eqBits_eq_decide, hget_tok, hslice_inEF ⟨e, he⟩]
              simp [hm]
            have hteq := hreal.2.2.1 ⟨e, he⟩ hm
            have hf'_eq : f' ⟨e, he⟩ =
                (G.toNetwork.elasticityMatrixᵀ *ᵥ fun u ↦
                  ((if which then q₂ u else q₁ u : ℚ) : ℝ)) ⟨e, he⟩ :=
              congrFun hf_eq ⟨e, he⟩
            by_cases hs : sideE ⟨e, he⟩ = true
            · have hs_bit : eqBits (wTokBits w (G.numE + e)) [true] = true := by
                rw [eqBits_eq_decide, hget_tok, hslice_sideE ⟨e, he⟩]; simp [hs]
              simp only [hmem, Bool.not_true, Bool.false_or, hs_bit, Bool.false_eq_true,
                ↓reduceIte]
              simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                RatNetworkInput.toNetwork_fUpper] at hteq
              rw [← hf'_eq, ← hf_scale] at hteq
              have ht1 := hbrU.2.mpr hteq
              rw [hFU.1, hFU.2.1, hFU.2.2.1, hFU.2.2.2, ← htok_eq' 9 (by omega),
                ← htok_eq' 10 (by omega), ← htok_eq' 11 (by omega),
                ← htok_eq' 12 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)] at ht1
              exact ht1
            · have hsf : sideE ⟨e, he⟩ = false := Bool.eq_false_iff.mpr hs
              have hs_bit : eqBits (wTokBits w (G.numE + e)) [true] = false := by
                rw [eqBits_eq_decide, hget_tok, hslice_sideE ⟨e, he⟩]; simp [hsf]
              simp only [hmem, Bool.not_true, Bool.false_or, hs_bit, Bool.not_false, ↓reduceIte]
              simp only [hsf, Bool.not_false, ↓reduceIte,
                RatNetworkInput.toNetwork_fLower] at hteq
              rw [← hf'_eq, ← hf_scale] at hteq
              have ht0 := hbrL.2.mpr hteq
              rw [hFL.1, hFL.2.1, hFL.2.2.1, hFL.2.2.2, ← htok_eq' 5 (by omega),
                ← htok_eq' 6 (by omega), ← htok_eq' 7 (by omega),
                ← htok_eq' 8 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)] at ht0
              exact ht0
          · have hmem : eqBits (wTokBits w e) [true] = false := by
              rw [eqBits_eq_decide, hget_tok, hslice_inEF ⟨e, he⟩]; simp [hm]
            simp [hmem]
      · have hbal_scale : (evalSigned (gBalScaledBits G w which v) : ℝ) /
            ((gDENat G * gDVNat G w which : ℕ) : ℝ) =
            -(G.toNetwork.incidenceMatrix *ᵥ f') ⟨v, hv⟩ := by
          have hq := evalSigned_gBalScaledBits G w which ⟨v, hv⟩ (hden_pos which)
          have hdp : ((gDENat G * gDVNat G w which : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdTotal_pos)
          rw [div_eq_iff hdp, mul_comm]
          exact hq
        have htok_eq' (j : ℕ) (hj : j < 8) :
            gTokBits G (2 + 13 * G.numE + 8 * v + j) =
              encodeBinaryNat ((vertexTokens G ⟨v, hv⟩).getD j 0) := by
          rw [gTokBits_eq_encodeBinaryNat, ratNetworkTokens_get_vertex_slice G ⟨v, hv⟩ j hj]
        have hPL : (withBotRatTokens (G.pLower ⟨v, hv⟩)).getD 0 0 =
              (vertexTokens G ⟨v, hv⟩).getD 0 0 ∧
            (withBotRatTokens (G.pLower ⟨v, hv⟩)).getD 1 0 =
              (vertexTokens G ⟨v, hv⟩).getD 1 0 ∧
            (withBotRatTokens (G.pLower ⟨v, hv⟩)).getD 2 0 =
              (vertexTokens G ⟨v, hv⟩).getD 2 0 ∧
            (withBotRatTokens (G.pLower ⟨v, hv⟩)).getD 3 0 =
              (vertexTokens G ⟨v, hv⟩).getD 3 0 := by
          rw [vertexTokens_def]
          cases hpl : G.pLower ⟨v, hv⟩ <;> cases hpu : G.pUpper ⟨v, hv⟩ <;>
            simp [ratTokens_def]
        have hPU : (withTopRatTokens (G.pUpper ⟨v, hv⟩)).getD 0 0 =
              (vertexTokens G ⟨v, hv⟩).getD 4 0 ∧
            (withTopRatTokens (G.pUpper ⟨v, hv⟩)).getD 1 0 =
              (vertexTokens G ⟨v, hv⟩).getD 5 0 ∧
            (withTopRatTokens (G.pUpper ⟨v, hv⟩)).getD 2 0 =
              (vertexTokens G ⟨v, hv⟩).getD 6 0 ∧
            (withTopRatTokens (G.pUpper ⟨v, hv⟩)).getD 3 0 =
              (vertexTokens G ⟨v, hv⟩).getD 7 0 := by
          rw [vertexTokens_def]
          cases hpl : G.pLower ⟨v, hv⟩ <;> cases hpu : G.pUpper ⟨v, hv⟩ <;>
            simp [ratTokens_def]
        have hbrL := withBotRat_tokens_bridge (gBalScaledBits G w which v)
          (gDENat G * gDVNat G w which) hdTotal_pos (G.pLower ⟨v, hv⟩)
        have hbrU := withTopRat_tokens_bridge (gBalScaledBits G w which v)
          (gDENat G * gDVNat G w which) hdTotal_pos (G.pUpper ⟨v, hv⟩)
        rw [checkPotentialVert_def]
        simp only [Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hvL := (hvf ⟨v, hv⟩).1
          rw [RatNetworkInput.toNetwork_pLower, ← hbal_scale] at hvL
          have h1 := hbrL.1.mpr hvL
          rw [hPL.1, hPL.2.1, hPL.2.2.1, hPL.2.2.2, ← htok_eq' 0 (by omega),
            ← htok_eq' 1 (by omega), ← htok_eq' 2 (by omega), ← htok_eq' 3 (by omega),
            ← checkLowerBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)] at h1
          exact h1
        · have hvU := (hvf ⟨v, hv⟩).2
          rw [RatNetworkInput.toNetwork_pUpper, ← hbal_scale] at hvU
          have h1 := hbrU.1.mpr hvU
          rw [hPU.1, hPU.2.1, hPU.2.2.1, hPU.2.2.2, ← htok_eq' 4 (by omega),
            ← htok_eq' 5 (by omega), ← htok_eq' 6 (by omega), ← htok_eq' 7 (by omega),
            ← checkUpperBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)] at h1
          exact h1
        · by_cases hm : ⟨v, hv⟩ ∈ F.vertexSet
          · have hmem : eqBits (wTokBits w (2 * G.numE + v)) [true] = true := by
              rw [eqBits_eq_decide, hget_tok, hslice_inVF ⟨v, hv⟩]; simp [hm]
            have hteq := hreal.2.2.2 ⟨v, hv⟩ hm
            have hbal_eq : -(G.toNetwork.incidenceMatrix *ᵥ f') ⟨v, hv⟩ =
                -(G.toNetwork.incidenceMatrix *ᵥ
                  (G.toNetwork.elasticityMatrixᵀ *ᵥ fun u ↦
                    ((if which then q₂ u else q₁ u : ℚ) : ℝ))) ⟨v, hv⟩ := by
              dsimp only [f']; rw [hf_eq]
            by_cases hs : sideV ⟨v, hv⟩ = true
            · have hs_bit : eqBits (wTokBits w (2 * G.numE + G.numV + v)) [true] = true := by
                rw [eqBits_eq_decide, hget_tok, hslice_sideV ⟨v, hv⟩]; simp [hs]
              simp only [hmem, Bool.not_true, Bool.false_or, hs_bit, Bool.false_eq_true,
                ↓reduceIte]
              simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                RatNetworkInput.toNetwork_pUpper] at hteq
              rw [← hbal_eq, ← hbal_scale] at hteq
              have ht1 := hbrU.2.mpr hteq
              rw [hPU.1, hPU.2.1, hPU.2.2.1, hPU.2.2.2, ← htok_eq' 4 (by omega),
                ← htok_eq' 5 (by omega), ← htok_eq' 6 (by omega),
                ← htok_eq' 7 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)] at ht1
              exact ht1
            · have hsf : sideV ⟨v, hv⟩ = false := Bool.eq_false_iff.mpr hs
              have hs_bit : eqBits (wTokBits w (2 * G.numE + G.numV + v)) [true] = false := by
                rw [eqBits_eq_decide, hget_tok, hslice_sideV ⟨v, hv⟩]; simp [hsf]
              simp only [hmem, Bool.not_true, Bool.false_or, hs_bit, Bool.not_false, ↓reduceIte]
              simp only [hsf, Bool.not_false, ↓reduceIte,
                RatNetworkInput.toNetwork_pLower] at hteq
              rw [← hbal_eq, ← hbal_scale] at hteq
              have ht0 := hbrL.2.mpr hteq
              rw [hPL.1, hPL.2.1, hPL.2.2.1, hPL.2.2.2, ← htok_eq' 0 (by omega),
                ← htok_eq' 1 (by omega), ← htok_eq' 2 (by omega),
                ← htok_eq' 3 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)] at ht0
              exact ht0
          · have hmem : eqBits (wTokBits w (2 * G.numE + v)) [true] = false := by
              rw [eqBits_eq_decide, hget_tok, hslice_inVF ⟨v, hv⟩]; simp [hm]
            simp [hmem]
    rw [alphaTreeNonExtremalVerifier_def]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
      List.any_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩, ?_⟩, fun v hv ↦ ?_⟩, ?_⟩, ?_⟩,
      hpot_chk false⟩, hpot_chk true⟩
    · simp only [cmpBits_eq_decide, hget_tok, hslice_inEF ⟨e, he⟩, hslice_sideE ⟨e, he⟩,
        evalBits_cons, Bool.toNat_true, evalBits_nil, mul_zero, add_zero, decide_eq_true_eq]
      constructor <;> split_ifs <;> omega
    · have hs0 := hslice_pot false ⟨v, hv⟩ 0 (by omega)
      have ht0 := hslice_pot true ⟨v, hv⟩ 0 (by omega)
      simp only [add_zero] at hs0 ht0
      simp only [cmpBits_eq_decide, hget_tok, hslice_inVF ⟨v, hv⟩, hslice_sideV ⟨v, hv⟩,
        hs0, hslice_pot false ⟨v, hv⟩ 2 (by omega), ht0, hslice_pot true ⟨v, hv⟩ 2 (by omega),
        ratTokens_def, evalBits_cons, Bool.toNat_true, evalBits_nil, mul_zero, add_zero,
        List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, (q₁ ⟨v, hv⟩).den_pos⟩, ?_⟩, (q₂ ⟨v, hv⟩).den_pos⟩ <;>
        split_ifs <;> omega
    · have h1 := ((RatPotentialFits_def G F sideE sideV _).mp hq₁_fits).1
      have h2 := ((RatPotentialFits_def G F sideE sideV _).mp hq₂_fits).1
      have hq10 : q₁ ⟨0, G.numV_pos⟩ = 0 := Rat.cast_injective (h1.trans Rat.cast_zero.symm)
      have hq20 : q₂ ⟨0, G.numV_pos⟩ = 0 := Rat.cast_injective (h2.trans Rat.cast_zero.symm)
      have h0₁ := hslice_pot false ⟨0, G.numV_pos⟩ 1 (by omega)
      have h0₂ := hslice_pot true ⟨0, G.numV_pos⟩ 1 (by omega)
      simp only [mul_zero, add_zero] at h0₁ h0₂
      rw [eqBits_eq_decide, eqBits_eq_decide, hget_tok, hget_tok, h0₁, h0₂, hq10, hq20]
      simp_rw [ratTokens_def]
      simp [evalBits_nil]
    · obtain ⟨v, hv_ne⟩ : ∃ v : Fin G.numV, q₁ v ≠ q₂ v := by
        by_contra hall; push Not at hall; exact hq_ne (funext hall)
      refine ⟨v.1, v.isLt, ?_⟩
      have hs0 := hslice_pot false v 0 (by omega)
      have ht0 := hslice_pot true v 0 (by omega)
      simp only [add_zero] at hs0 ht0
      rw [Bool.not_eq_true', sEq_eq_decide, evalSigned_sMul, evalSigned_sMul,
        evalSigned_sFromBit, evalSigned_sFromBit, decide_eq_false_iff_not]
      simp only [evalSigned_def, evalBits_nil, Nat.cast_zero, sub_zero, eqBits_eq_decide,
        hget_tok, hs0, hslice_pot false v 1 (by omega), hslice_pot false v 2 (by omega),
        ht0, hslice_pot true v 1 (by omega), hslice_pot true v 2 (by omega), ratTokens_def,
        evalBits_cons, Bool.toNat_true, mul_zero, add_zero, List.getD_cons_zero,
        List.getD_cons_succ, decide_eq_true_eq]
      intro hmul
      apply hv_ne
      have hd1 : ((q₁ v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q₁ v).den_pos)
      have hd2 : ((q₂ v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q₂ v).den_pos)
      rw [← rat_of_ratTokens (q₁ v), ← rat_of_ratTokens (q₂ v), div_eq_div_iff hd1 hd2]
      exact_mod_cast hmul
    · simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
        List.mem_range]
      by_cases hvF : ⟨v, hv⟩ ∈ F.vertexSet
      · right
        refine ⟨⟨(α ⟨⟨v, hv⟩, hvF⟩).1, (α ⟨⟨v, hv⟩, hvF⟩).isLt, ⟨⟨?_, ?_⟩, ?_⟩⟩, fun v' hv' ↦ ?_⟩
        · rw [eqBits_eq_decide, hget_tok, hslice_alpha ⟨v, hv⟩, evalBits_encodeBinaryNat]
          simp [hvF]
        · have hnot := (hα_inc ⟨⟨v, hv⟩, hvF⟩).1
          rw [eqBits_eq_decide, hget_tok, hslice_inEF _]
          simp [hnot]
        · rcases (hα_inc ⟨⟨v, hv⟩, hvF⟩).2 with hs | hd
          · left
            have h0 := ratNetworkTokens_get_edge_slice G (α ⟨⟨v, hv⟩, hvF⟩) 0 (by omega)
            simp only [add_zero] at h0
            rw [eqBits_eq_decide, evalBits_gTokBits, h0, evalBits_encodeBinaryNat, edgeTokens_def]
            simpa using congrArg Fin.val hs
          · right
            rw [eqBits_eq_decide, evalBits_gTokBits,
              ratNetworkTokens_get_edge_slice G _ 1 (by omega),
              evalBits_encodeBinaryNat, edgeTokens_def]
            simpa using congrArg Fin.val hd
        · by_cases hv'eq : v' = v
          · left; left; simp [hv'eq]
          · by_cases hv'F : ⟨v', hv'⟩ ∈ F.vertexSet
            · right
              rw [Bool.not_eq_true', eqBits_eq_decide, hget_tok, hget_tok,
                hslice_alpha ⟨v, hv⟩, hslice_alpha ⟨v', hv'⟩, decide_eq_false_iff_not]
              simp only [hvF, hv'F, ↓reduceDIte]
              intro hα_eq
              exact hv'eq (congrArg Fin.val (congrArg Subtype.val
                (hα_inj (Fin.ext hα_eq))).symm)
            · left; right
              rw [Bool.not_eq_true', eqBits_eq_decide, hget_tok, hslice_inVF ⟨v', hv'⟩]
              simp [hv'F]
      · left
        rw [Bool.not_eq_true', eqBits_eq_decide, hget_tok, hslice_inVF ⟨v, hv⟩]
        simp [hvF]
    · have hlenE : ∀ m (hm : m ≤ G.numE),
          ((List.range m).filter fun e ↦ eqBits (wTokBits w e) [true]).length =
          ∑ i ∈ Finset.range m, if h : i < G.numE then
            if (⟨i, h⟩ : Fin G.numE) ∈ F.edgeSet then 1 else 0 else 0 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
            Finset.sum_range_succ]
          simp only [show m < G.numE by omega, ↓reduceDIte]
          have hbit : eqBits (wTokBits w m) [true] =
              if (⟨m, hm⟩ : Fin G.numE) ∈ F.edgeSet then true else false := by
            rw [eqBits_eq_decide, hget_tok, hslice_inEF ⟨m, hm⟩]; split_ifs <;> decide
          by_cases hmem : (⟨m, hm⟩ : Fin G.numE) ∈ F.edgeSet <;> simp [hmem, hbit]
      have hlenV : ∀ m (hm : m ≤ G.numV),
          ((List.range m).filter fun v ↦
              eqBits (wTokBits w (2 * G.numE + v)) [true]).length =
          ∑ i ∈ Finset.range m, if h : i < G.numV then
            if (⟨i, h⟩ : Fin G.numV) ∈ F.vertexSet then 1 else 0 else 0 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
            Finset.sum_range_succ]
          simp only [show m < G.numV by omega, ↓reduceDIte]
          have hbit : eqBits (wTokBits w (2 * G.numE + m)) [true] =
              if (⟨m, hm⟩ : Fin G.numV) ∈ F.vertexSet then true else false := by
            rw [eqBits_eq_decide, hget_tok, hslice_inVF ⟨m, hm⟩]; split_ifs <;> decide
          by_cases hmem : (⟨m, hm⟩ : Fin G.numV) ∈ F.vertexSet <;> simp [hmem, hbit]
      rw [hlenE G.numE le_rfl, hlenV G.numV le_rfl]
      have hcE' : (∑ i ∈ Finset.range G.numE, if h : i < G.numE then
            if (⟨i, h⟩ : Fin G.numE) ∈ F.edgeSet then 1 else 0 else 0) = F.edgeSet.card := by
        rw [← Fin.sum_univ_eq_sum_range _ G.numE]
        simp
      have hcV' : (∑ i ∈ Finset.range G.numV, if h : i < G.numV then
            if (⟨i, h⟩ : Fin G.numV) ∈ F.vertexSet then 1 else 0 else 0) = F.vertexSet.card := by
        rw [← Fin.sum_univ_eq_sum_range _ G.numV]
        simp
      rw [hcE', hcV', ← AlphaForest.size_def, hF_size]
      have := G.numV_pos; omega
    · constructor
      · have h0d := hslice_dist ⟨0, G.numV_pos⟩
        simp only [add_zero] at h0d
        rw [eqBits_eq_decide, hget_tok, h0d, hdist0, evalBits_nil]
        rfl
      · intro v hv
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
          decide_eq_true_eq]
        by_cases hv0 : v = 0
        · left; exact hv0
        · right
          have hv_ne : (⟨v, hv⟩ : Fin G.numV) ≠ ⟨0, G.numV_pos⟩ := fun h ↦
            hv0 (congrArg Fin.val h)
          obtain ⟨hpos, hlt, e, heS, u, hend, hdu⟩ := hdistStep ⟨v, hv⟩ hv_ne
          refine ⟨⟨?_, ?_⟩, e.1, e.isLt, ?_, u.1, u.isLt, ?_, ?_⟩
          · rw [cmpBits_eq_decide, hget_tok, hslice_dist ⟨v, hv⟩, evalBits_cons, evalBits_nil]
            exact decide_eq_true hpos
          · rw [Bool.not_eq_true', cmpBits_eq_decide, hget_tok, hslice_dist ⟨v, hv⟩,
              evalBits_encodeBinaryNat, decide_eq_false_iff_not]
            omega
          · rcases Finset.mem_union.mp heS with heF | heA
            · left; rw [eqBits_eq_decide, hget_tok, hslice_inEF e]; simp [heF]
            · right
              rcases Finset.mem_image.mp heA with ⟨⟨v', hv'F⟩, _, hαv'⟩
              refine ⟨v'.1, v'.isLt, ?_, ?_⟩
              · rw [eqBits_eq_decide, hget_tok, hslice_inVF v']; simp [hv'F]
              · rw [eqBits_eq_decide, hget_tok, hslice_alpha v', evalBits_encodeBinaryNat]
                simp [hv'F, hαv']
          · have h0 := ratNetworkTokens_get_edge_slice G e 0 (by omega)
            simp only [add_zero] at h0
            rcases hend with ⟨hs, hd⟩ | ⟨hd, hs⟩
            · left; constructor
              · rw [eqBits_eq_decide, evalBits_gTokBits, h0, evalBits_encodeBinaryNat,
                  edgeTokens_def]
                simp [hs]
              · rw [eqBits_eq_decide, evalBits_gTokBits,
                  ratNetworkTokens_get_edge_slice G e 1 (by omega),
                  evalBits_encodeBinaryNat, edgeTokens_def]
                simp [hd]
            · right; constructor
              · rw [eqBits_eq_decide, evalBits_gTokBits,
                  ratNetworkTokens_get_edge_slice G e 1 (by omega),
                  evalBits_encodeBinaryNat, edgeTokens_def]
                simp [hd]
              · rw [eqBits_eq_decide, evalBits_gTokBits, h0, evalBits_encodeBinaryNat,
                  edgeTokens_def]
                simp [hs]
          · rw [eqBits_eq_decide, evalBits_addBits, hget_tok, hget_tok, hslice_dist u,
              hslice_dist ⟨v, hv⟩, evalBits_cons, evalBits_nil]
            simpa using decide_eq_true hdu

/-- Theorem 4.2 (`thm:rep_prop_hard`, $\mathrm{NP}$-membership): deciding whether a rational
network admits an alpha-tree and a conforming non-extremal feasible differential flow belongs
unconditionally to `Computability.InNP encodeRatNetworkInput`. -/
theorem degenerateAlphaTreeLanguage_inNP :
    InNP encodeRatNetworkInput degenerateAlphaTreeLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.C 2000 * (Polynomial.X + Polynomial.C 1) ^ 3,
    alphaTreeNonExtremalVerifier, computableInPolyTime_alphaTreeNonExtremalVerifier, fun G ↦ ?_⟩
  exact ⟨fun hG ↦ alphaTreeNonExtremalVerifier_complete G hG,
    fun ⟨_, _, hV⟩ ↦ alphaTreeNonExtremalVerifier_sound hV⟩

end MainNP

end Papers.arxiv_2308_07396

