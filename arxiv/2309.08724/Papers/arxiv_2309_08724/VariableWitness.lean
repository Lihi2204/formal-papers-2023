module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Truthe, "Merging two Hierarchies of
   Internal Contextual Grammars with Subregular Selection", arXiv:2309.08724,
   https://arxiv.org/abs/2309.08724, DOI: https://doi.org/10.4204/EPTCS.388.12. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08724.Defs
public import PaperLib.Computability.Automata.Subregular.ResourceSeparations

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Witness Language for Nonterminal-Bounded Selection: Lemma 3.4

This module formalizes **Lemma 3.4 (`ic_comp_l4`)** (`\label{ic-comp-l4}`, `ic-hier-comp-rev.tex`
lines 855–891) of `arXiv:2309.08724`: over `V = {a, b}`, for every `n ≥ 1`,
`L_n = {a^{p_0} b ⋯ a^{p_n} b a^{p_0} b ⋯ a^{p_n} | p_i ≥ 1}` belongs to
`(cIC(COMM) ∩ cIC(ORD) ∩ cIC(RL_{n+1}^V)) \ cIC(RL_n^V)`.
-/

public section

open scoped Computability
open PaperLib

namespace Papers.arxiv_2309_08724

/-! ## Lemma 3.4 -/

/-- Two-letter alphabet `V = {a, b}` of Lemma 3.4 (`ic-hier-comp-rev.tex`, line 856). -/
inductive AlphaAB : Type
  | a | b
deriving DecidableEq, Repr

namespace AlphaAB

instance instFintype : Fintype AlphaAB where
  elems := {.a, .b}
  complete x := by cases x <;> simp

end AlphaAB

section Lemma34

/-- Joins a list of block lengths `[p_0, p_1, ..., p_m]` into `a^{p_0} b a^{p_1} b ... a^{p_m}`. -/
def joinBlocksA : List ℕ → List AlphaAB
  | [] => []
  | [p] => List.replicate p .a
  | p :: q :: ps => List.replicate p .a ++ [.b] ++ joinBlocksA (q :: ps)

/-- Witness language
`L_n = {a^{p_0} b a^{p_1} b ⋯ a^{p_n} b a^{p_0} b a^{p_1} b ⋯ a^{p_n} | p_i ≥ 1}` of Lemma 3.4
(`ic-hier-comp-rev.tex`, lines 856–858). -/
def langL4 (n : ℕ) : Language AlphaAB :=
  { w | ∃ ps : List ℕ, ps.length = n + 1 ∧ (∀ p ∈ ps, 1 ≤ p) ∧ w = joinBlocksA (ps ++ ps) }

/-- Splits a word `w : List AlphaAB` at `.b` into the lengths of its maximal `.a`-runs; always
returns a nonempty list of length `w.count .b + 1`. -/
def aLengths : List AlphaAB → List ℕ
  | [] => [0]
  | .a :: w =>
    match aLengths w with
    | [] => [1]
    | k :: ks => (k + 1) :: ks
  | .b :: w => 0 :: aLengths w

private lemma aLengths_ne_nil (w : List AlphaAB) : aLengths w ≠ [] := by
  cases w with
  | nil => simp [aLengths]
  | cons c w =>
    cases c
    · simp only [aLengths]; split <;> simp
    · simp [aLengths]

private lemma length_aLengths (w : List AlphaAB) : (aLengths w).length = w.count .b + 1 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c
    · simp only [aLengths, List.count_cons_of_ne (by decide : AlphaAB.a ≠ .b)]
      rcases h : aLengths w with _ | ⟨k, ks⟩
      · exact absurd h (aLengths_ne_nil w)
      · rw [h] at ih; simpa using ih
    · simp [aLengths, ih]

private lemma aLengths_replicate_a_append (p : ℕ) (w : List AlphaAB) :
    aLengths (List.replicate p .a ++ w) =
      match aLengths w with
      | [] => [p]
      | k :: ks => (p + k) :: ks := by
  induction p with
  | zero =>
    rcases h : aLengths w with _ | ⟨k, ks⟩
    · exact absurd h (aLengths_ne_nil w)
    · simp [h]
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, aLengths, ih]
    rcases h : aLengths w with _ | ⟨k, ks⟩
    · exact absurd h (aLengths_ne_nil w)
    · simp [Nat.succ_add]

private lemma aLengths_joinBlocksA : ∀ {ps : List ℕ}, ps ≠ [] → aLengths (joinBlocksA ps) = ps
  | [], h => absurd rfl h
  | [p], _ => by
    have h := aLengths_replicate_a_append p []
    simpa [joinBlocksA, aLengths] using h
  | p :: q :: ps, _ => by
    simp only [joinBlocksA]
    rw [List.append_assoc, aLengths_replicate_a_append]
    simp only [List.singleton_append, aLengths, aLengths_joinBlocksA (List.cons_ne_nil q ps),
      Nat.add_zero]

private lemma joinBlocksA_aLengths (w : List AlphaAB) : joinBlocksA (aLengths w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c
    · simp only [aLengths]
      rcases h : aLengths w with _ | ⟨k, _ | ⟨m, ks⟩⟩
      · exact absurd h (aLengths_ne_nil w)
      · rw [h] at ih; simp only [joinBlocksA] at ih ⊢
        rw [List.replicate_succ, ih]
      · rw [h] at ih; simp only [joinBlocksA] at ih ⊢
        rw [List.replicate_succ, List.cons_append, List.cons_append, ih]
    · rcases h : aLengths w with _ | ⟨k, ks⟩
      · exact absurd h (aLengths_ne_nil w)
      · rw [aLengths, h]
        rw [h] at ih
        simp [joinBlocksA, ih]

private lemma mem_langL4_iff_aLengths {n : ℕ} (w : List AlphaAB) :
    w ∈ langL4 n ↔
      ∃ ps : List ℕ, ps.length = n + 1 ∧ (∀ p ∈ ps, 1 ≤ p) ∧ aLengths w = ps ++ ps := by
  constructor
  · rintro ⟨ps, hlen, hpos, rfl⟩
    refine ⟨ps, hlen, hpos, aLengths_joinBlocksA ?_⟩
    intro hemp
    have := congrArg List.length hemp
    simp [hlen] at this
  · rintro ⟨ps, hlen, hpos, ha⟩
    exact ⟨ps, hlen, hpos, by rw [← joinBlocksA_aLengths w, ha]⟩

/-- Concatenation law for `aLengths (u ++ v)`. -/
private lemma aLengths_append (u v : List AlphaAB) :
    ∃ pre : List ℕ, ∃ last_u first_v : ℕ, ∃ post : List ℕ,
      aLengths u = pre ++ [last_u] ∧
      aLengths v = first_v :: post ∧
      aLengths (u ++ v) = pre ++ [last_u + first_v] ++ post := by
  induction u with
  | nil =>
    rcases hv : aLengths v with _ | ⟨fv, pv⟩
    · exact absurd hv (aLengths_ne_nil v)
    · exact ⟨[], 0, fv, pv, rfl, rfl, by simp [hv]⟩
  | cons c u ih =>
    obtain ⟨pre, lu, fv, post, hu, hv, huv⟩ := ih
    cases c
    · cases pre with
      | nil =>
        simp only [List.nil_append] at hu huv
        exact ⟨[], lu + 1, fv, post, by simp [aLengths, hu], hv,
          by simp [aLengths, huv, Nat.add_right_comm lu 1 fv]⟩
      | cons p₀ pre' =>
        simp only [List.cons_append] at hu huv
        exact ⟨(p₀ + 1) :: pre', lu, fv, post, by simp [aLengths, hu], hv,
          by simp [aLengths, huv]⟩
    · exact ⟨0 :: pre, lu, fv, post, by simp [aLengths, hu], hv, by simp [aLengths, huv]⟩

/-- Wrapping `(a^p, a^q)` around `x₂` inside `x₁ ++ x₂ ++ x₃` adds `p` at block index `x₁.count .b`
and adds `q` at block index `x₁.count .b + x₂.count .b`. -/
private lemma aLengths_wrap_a (x₁ x₂ x₃ : List AlphaAB) (p q : ℕ) :
    (aLengths (x₁ ++ List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃)).length =
      (aLengths (x₁ ++ x₂ ++ x₃)).length ∧
    ∀ idx : ℕ, idx < (aLengths (x₁ ++ x₂ ++ x₃)).length →
      (aLengths (x₁ ++ List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃))[idx]? =
        some ((aLengths (x₁ ++ x₂ ++ x₃))[idx]! +
          ((if idx = x₁.count .b then p else 0) +
           (if idx = x₁.count .b + x₂.count .b then q else 0))) := by
  have hlen : (aLengths (x₁ ++ List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃)).length =
      (aLengths (x₁ ++ x₂ ++ x₃)).length := by
    simp only [length_aLengths, List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq,
      ↓reduceIte]
    omega
  refine ⟨hlen, ?_⟩
  obtain ⟨pre₁, r₁, f₂₃, post₂₃, hx₁, hx₂₃, h123⟩ := aLengths_append x₁ (x₂ ++ x₃)
  have hpre1_len : pre₁.length = x₁.count .b := by
    have := congrArg List.length hx₁
    rw [length_aLengths, List.length_append, List.length_singleton] at this; omega
  by_cases h0 : x₂.count .b = 0
  · -- `x₂ = List.replicate x₂.length .a`!
    have hx₂_rep : x₂ = List.replicate x₂.length .a := by
      refine List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ ?_⟩
      cases c
      · rfl
      · exact absurd (List.count_pos_iff.mpr hc) (by omega)
    have hmid_rep : List.replicate p .a ++ x₂ ++ List.replicate q .a =
        List.replicate (p + q + x₂.length) .a := by
      nth_rw 1 [hx₂_rep]
      rw [← List.replicate_add, ← List.replicate_add]
      congr 1; omega
    rcases hx₃ : aLengths x₃ with _ | ⟨f₃, post₃⟩
    · exact absurd hx₃ (aLengths_ne_nil x₃)
    have hx₂₃' : aLengths (x₂ ++ x₃) = (x₂.length + f₃) :: post₃ := by
      nth_rw 1 [hx₂_rep]
      rw [aLengths_replicate_a_append, hx₃]
    rw [hx₂₃'] at hx₂₃
    obtain ⟨rfl, rfl⟩ := List.cons.inj hx₂₃
    obtain ⟨pre₁', r₁', fm, postm, hx₁', hmx₃, hfull⟩ :=
      aLengths_append x₁ ((List.replicate p .a ++ x₂ ++ List.replicate q .a) ++ x₃)
    have hmx₃' : aLengths ((List.replicate p .a ++ x₂ ++ List.replicate q .a) ++ x₃) =
        (p + q + x₂.length + f₃) :: post₃ := by
      rw [hmid_rep, aLengths_replicate_a_append, hx₃]
    rw [hmx₃'] at hmx₃
    obtain ⟨rfl, rfl⟩ := List.cons.inj hmx₃
    have hpre_eq : pre₁' = pre₁ := List.append_inj_left' (hx₁'.symm.trans hx₁) (by simp)
    have hr₁_eq : r₁' = r₁ :=
      (List.cons.inj (List.append_inj_right' (hx₁'.symm.trans hx₁) (by simp))).1
    subst pre₁' r₁'
    have hwrap_eq : x₁ ++ List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃ =
        x₁ ++ ((List.replicate p .a ++ x₂ ++ List.replicate q .a) ++ x₃) := by
      simp [List.append_assoc]
    intro idx hidx
    rw [hwrap_eq, hfull, List.append_assoc x₁ x₂ x₃, h123, h0, Nat.add_zero]
    by_cases hlt : idx < pre₁.length
    · have hi1 : idx < (pre₁ ++ [r₁ + (p + q + x₂.length + f₃)]).length := by simp; omega
      have hi2 : idx < (pre₁ ++ [r₁ + (x₂.length + f₃)]).length := by simp; omega
      rw [List.getElem?_append_left hi1, List.getElem?_append_left hlt,
        List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi2,
        List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      have hne : idx ≠ x₁.count .b := by omega
      simp [hne]
    · by_cases heq : idx = pre₁.length
      · subst heq
        rw [List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl, Nat.sub_self]
        simp only [List.getElem?_singleton, Option.getD_some, hpre1_len, ↓reduceIte]
        congr 1; omega
      · have hgt : pre₁.length + 1 ≤ idx := by omega
        rw [List.getElem?_append_right (by simp; omega),
          List.getElem!_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega)]
        have hlt_post : idx - (pre₁.length + 1) < post₃.length := by
          rw [List.append_assoc, h123] at hidx
          simp only [List.length_append, List.length_singleton] at hidx; omega
        simp only [List.length_append, List.length_singleton,
          List.getElem?_eq_getElem hlt_post, Option.getD_some]
        have hne : idx ≠ x₁.count .b := by omega
        simp [hne]
  · -- `1 ≤ x₂.count .b`, so `aLengths x₂ = m₀ :: mid ++ [m_last]`!
    have hx₂_len : 2 ≤ (aLengths x₂).length := by rw [length_aLengths]; omega
    rcases hx₂_hd : aLengths x₂ with _ | ⟨m₀, rest₂⟩
    · simp [hx₂_hd] at hx₂_len
    have hrest_ne : rest₂ ≠ [] := by intro hr; simp [hx₂_hd, hr] at hx₂_len
    obtain ⟨mid, m_last, hrest_eq⟩ := List.eq_nil_or_concat rest₂ |>.resolve_left hrest_ne
    rw [List.concat_eq_append] at hrest_eq
    subst hrest_eq
    have hmid_len : mid.length + 1 = x₂.count .b := by
      have := length_aLengths x₂
      simp [hx₂_hd] at this; omega
    obtain ⟨pre₂, lu₂, f₃, post₃, hx₂_sp, hx₃, hx₂_x₃⟩ := aLengths_append x₂ x₃
    have hpre₂_eq : pre₂ = m₀ :: mid ∧ lu₂ = m_last := by
      have hcomb : pre₂ ++ [lu₂] = (m₀ :: mid) ++ [m_last] := hx₂_sp.symm.trans hx₂_hd
      exact ⟨List.append_inj_left' hcomb (by simp),
        by simpa using List.append_inj_right' hcomb (by simp)⟩
    rcases hpre₂_eq with ⟨hpre₂_1, hpre₂_2⟩
    subst pre₂ lu₂
    have h123_exp : aLengths (x₁ ++ x₂ ++ x₃) =
        pre₁ ++ [r₁ + m₀] ++ mid ++ [m_last + f₃] ++ post₃ := by
      rw [List.append_assoc x₁ x₂ x₃]
      rw [hx₂_x₃] at hx₂₃
      simp only [List.cons_append] at hx₂₃
      obtain ⟨hf_eq, hp_eq'⟩ := List.cons.inj hx₂₃
      subst f₂₃ post₂₃
      simpa [List.append_assoc] using h123
    -- Now compute `aLengths (x₁ ++ a^p ++ x₂ ++ a^q ++ x₃)`:
    have hap_x2_x3 : aLengths (List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃) =
        (p + m₀) :: mid ++ [m_last + (q + f₃)] ++ post₃ := by
      have hqx₃ : aLengths (List.replicate q .a ++ x₃) = (q + f₃) :: post₃ := by
        rw [aLengths_replicate_a_append, hx₃]
      obtain ⟨pre_q, lu_q, fq, post_q, h1, h2, h3⟩ :=
        aLengths_append x₂ (List.replicate q .a ++ x₃)
      have hp_eq : pre_q = m₀ :: mid ∧ lu_q = m_last := by
        have hc : pre_q ++ [lu_q] = (m₀ :: mid) ++ [m_last] := h1.symm.trans hx₂_hd
        exact ⟨List.append_inj_left' hc (by simp),
          by simpa using List.append_inj_right' hc (by simp)⟩
      rcases hp_eq with ⟨hp_eq1, hp_eq2⟩
      subst pre_q lu_q
      rw [hqx₃] at h2
      obtain ⟨hfq, hpostq⟩ := List.cons.inj h2
      subst fq post_q
      have hpx₂qx₃ : List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃ =
          List.replicate p .a ++ (x₂ ++ (List.replicate q .a ++ x₃)) := by
        simp [List.append_assoc]
      rw [hpx₂qx₃, aLengths_replicate_a_append, h3]
      simp [List.append_assoc]
    obtain ⟨pre₁', r₁', fm, postm, hx₁', hm_all, hfull⟩ :=
      aLengths_append x₁ (List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃)
    have hpre₁'_eq : pre₁' = pre₁ ∧ r₁' = r₁ := by
      have hc : pre₁' ++ [r₁'] = pre₁ ++ [r₁] := hx₁'.symm.trans hx₁
      exact ⟨List.append_inj_left' hc (by simp),
        by simpa using List.append_inj_right' hc (by simp)⟩
    rcases hpre₁'_eq with ⟨hp1_1, hp1_2⟩
    subst pre₁' r₁'
    rw [hap_x2_x3] at hm_all
    simp only [List.cons_append] at hm_all
    obtain ⟨hfm, hpostm⟩ := List.cons.inj hm_all
    subst fm postm
    have hfull_exp : aLengths (x₁ ++ List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃) =
        pre₁ ++ [r₁ + (p + m₀)] ++ mid ++ [m_last + (q + f₃)] ++ post₃ := by
      rw [show x₁ ++ List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃ =
          x₁ ++ (List.replicate p .a ++ x₂ ++ List.replicate q .a ++ x₃) from
          by simp [List.append_assoc]]
      simpa [List.append_assoc] using hfull
    intro idx hidx
    rw [hfull_exp, h123_exp]
    have hne_both : x₁.count .b ≠ x₁.count .b + x₂.count .b := by omega
    by_cases hi1 : idx < pre₁.length
    · rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_left hi1, List.getElem!_eq_getElem?_getD,
        List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1]
      have hne1 : idx ≠ x₁.count .b := by omega
      have hne2 : idx ≠ x₁.count .b + x₂.count .b := by omega
      simp [hne1, hne2]
    · by_cases hi_eq1 : idx = pre₁.length
      · subst hi_eq1
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem!_eq_getElem?_getD,
          List.append_assoc, List.append_assoc, List.append_assoc,
          List.getElem?_append_right le_rfl, Nat.sub_self]
        have hne2 : pre₁.length ≠ x₁.count .b + x₂.count .b := by omega
        simp only [List.singleton_append, List.getElem?_cons_zero, Option.getD_some,
          hpre1_len, hne_both, ↓reduceIte]
        congr 1; omega
      · by_cases hi2 : idx < pre₁.length + 1 + mid.length
        · have hlt_mid : idx - (pre₁.length + 1) < mid.length := by omega
          have hget_mid : ∀ x y : ℕ,
              (pre₁ ++ [x] ++ mid ++ [y] ++ post₃)[idx]? =
                some mid[idx - (pre₁.length + 1)] := fun x y ↦ by
            rw [List.append_assoc (pre₁ ++ [x]), List.append_assoc (pre₁ ++ [x]),
              List.append_assoc mid, List.getElem?_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton]
            rw [List.getElem?_append_left hlt_mid, List.getElem?_eq_getElem hlt_mid]
          rw [hget_mid, List.getElem!_eq_getElem?_getD, hget_mid]
          have hne1 : idx ≠ x₁.count .b := by omega
          have hne2 : idx ≠ x₁.count .b + x₂.count .b := by omega
          simp [hne1, hne2]
        · by_cases hi_eq2 : idx = pre₁.length + 1 + mid.length
          · have hget_end : ∀ x y : ℕ,
                (pre₁ ++ [x] ++ mid ++ [y] ++ post₃)[idx]? = some y := fun x y ↦ by
              subst hi_eq2
              rw [List.append_assoc (pre₁ ++ [x] ++ mid),
                List.getElem?_append_right (by simp; omega),
                show pre₁.length + 1 + mid.length - (pre₁ ++ [x] ++ mid).length = 0 from
                  by simp; omega]
              simp
            rw [hget_end, List.getElem!_eq_getElem?_getD, hget_end]
            have hne1 : idx ≠ x₁.count .b := by omega
            have heq2 : idx = x₁.count .b + x₂.count .b := by omega
            simp only [Option.getD_some]
            rw [ite_eq_right hne1, ite_eq_left heq2]
            congr 1; omega
          · have hlt3 : idx - (pre₁.length + 1 + mid.length + 1) < post₃.length := by
              rw [h123_exp] at hidx
              simp only [List.length_append, List.length_singleton] at hidx
              omega
            have hget3 : ∀ x y : ℕ,
                (pre₁ ++ [x] ++ mid ++ [y] ++ post₃)[idx]? =
                  some post₃[idx - (pre₁.length + 1 + mid.length + 1)] := fun x y ↦ by
              rw [List.getElem?_append_right (by simp; omega)]
              have hsub : idx - (pre₁ ++ [x] ++ mid ++ [y]).length =
                  idx - (pre₁.length + 1 + mid.length + 1) := by simp; omega
              simp only [hsub, List.getElem?_eq_getElem hlt3]
            rw [hget3, List.getElem!_eq_getElem?_getD, hget3]
            have hne1 : idx ≠ x₁.count .b := by omega
            have hne2 : idx ≠ x₁.count .b + x₂.count .b := by omega
            simp [hne1, hne2]

private def alphaABEquivBool : AlphaAB ≃ Bool where
  toFun | .a => false | .b => true
  invFun | false => .a | true => .b
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

private lemma langL4_mem_comm_ord_rlV_succ {n : ℕ} (hn : 1 ≤ n) :
    (cIC .comm).mem AlphaAB (langL4 n) ∧
    (cIC .ord).mem AlphaAB (langL4 n) ∧
    (cIC (.rlV (n + 1))).mem AlphaAB (langL4 n) := by
  classical
  -- Full selection language `S_n = { w | w.count .b = n + 1 }` over `Finset.univ`
  let U : Finset AlphaAB := Finset.univ
  let toB : { x : AlphaAB // x ∈ U } → Bool := fun x ↦ alphaABEquivBool x.1
  let fromB : Bool → { x : AlphaAB // x ∈ U } :=
    fun b ↦ ⟨alphaABEquivBool.symm b, Finset.mem_univ _⟩
  let eqvB : { x : AlphaAB // x ∈ U } ≃ Bool :=
    { toFun := toB, invFun := fromB,
      left_inv := fun x ↦ Subtype.ext (alphaABEquivBool.symm_apply_apply x.1),
      right_inv := fun b ↦ alphaABEquivBool.apply_symm_apply b }
  let Sn : Language { x : AlphaAB // x ∈ U } :=
    { u | (u.map toB).count true = n + 1 }
  -- `Sn` is `IsOrdered` and `IsCommutative`
  have hSn_comm : Language.IsCommutative Sn := fun x y hx hp ↦ by
    change (y.map toB).count true = n + 1
    change (x.map toB).count true = n + 1 at hx
    rw [← (hp.map toB).count_eq]
    exact hx
  have hSn_ord : Language.IsOrdered Sn := by
    let M : DFA { x : AlphaAB // x ∈ U } (Fin (n + 3)) :=
      { step := fun q x ↦ if toB x then ⟨min (q.val + 1) (n + 2), by omega⟩ else q
        start := 0
        accept := {⟨n + 1, by omega⟩} }
    have hev : ∀ u : List { x : AlphaAB // x ∈ U },
        M.eval u = ⟨min ((u.map toB).count true) (n + 2), by omega⟩ := by
      intro u; induction u using List.reverseRecOn with
      | nil => apply Fin.ext; simp [M, DFA.eval]
      | append_singleton u x ih =>
        rw [DFA.eval_append_singleton, ih]
        apply Fin.ext
        rcases h : toB x <;> simp [M, h, List.count_append]
    refine Language.isOrdered_iff.mpr ⟨Fin (n + 3), inferInstance, inferInstance, M, ?_, ?_⟩
    · ext u
      rw [DFA.mem_accepts, hev]
      change (⟨min ((u.map toB).count true) (n + 2), _⟩ : Fin (n + 3)) = ⟨n + 1, _⟩ ↔
        (u.map toB).count true = n + 1
      simp only [Fin.ext_iff]; omega
    · intro x q₁ q₂ hq
      rcases h : toB x
      · simpa [M, h] using hq
      · simp only [M, h, ↓reduceIte, Fin.le_iff_val_le_val] at hq ⊢; omega
  -- Restricted `(n + 1)`-nonterminal selection language `S'_n = b (a^* b)^n`:
  let aU : { x : AlphaAB // x ∈ U } := ⟨.a, Finset.mem_univ _⟩
  let bU : { x : AlphaAB // x ∈ U } := ⟨.b, Finset.mem_univ _⟩
  let rInit : RightLinearRule { x : AlphaAB // x ∈ U } (Fin (n + 1)) :=
    ⟨0, [bU], some ⟨1, by omega⟩⟩
  let rLoops : Finset (RightLinearRule { x : AlphaAB // x ∈ U } (Fin (n + 1))) :=
    (Finset.univ : Finset (Fin n)).image fun k ↦ ⟨k.succ, [aU], some k.succ⟩
  let rSteps : Finset (RightLinearRule { x : AlphaAB // x ∈ U } (Fin (n + 1))) :=
    (Finset.univ : Finset (Fin n)).image fun k ↦
      if _ : k.val + 1 < n then
        ⟨k.succ, [bU], some ⟨k.val + 2, by omega⟩⟩
      else
        ⟨k.succ, [bU], none⟩
  let G_rl : RightLinearGrammar { x : AlphaAB // x ∈ U } :=
    ⟨Fin (n + 1), inferInstance, 0, insert rInit (rLoops ∪ rSteps)⟩
  have hG_rl_sub : G_rl.language ≤ Sn := by
    intro u hu
    change (u.map toB).count true = n + 1
    suffices ∀ (q : G_rl.NT) (u : List { x : AlphaAB // x ∈ U }),
        G_rl.Generates q u → (u.map toB).count true = n + 1 - (q : Fin (n + 1)).val from
      by simpa using this (0 : Fin (n + 1)) u hu
    intro q u hg
    induction hg with
    | @term q u hr =>
      rcases Finset.mem_insert.mp hr with h1 | h2
      · cases congrArg RightLinearRule.rhs h1
      · rcases Finset.mem_union.mp h2 with hl | hs
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hl
          cases congrArg RightLinearRule.rhs hk
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hs
          by_cases hlt : k.val + 1 < n
          · simp only [hlt, ↓reduceDIte] at hk; cases congrArg RightLinearRule.rhs hk
          · simp only [hlt, ↓reduceDIte] at hk
            have hq : k.succ = q := congrArg RightLinearRule.lhs hk
            have hu : [bU] = u := congrArg RightLinearRule.prefixWord hk
            subst hq hu
            change ([bU].map toB).count true = n + 1 - (k.val + 1)
            have hk_lt := k.isLt
            have h1 : ([bU].map toB).count true = 1 := rfl
            rw [h1]; omega
    | @nonterm q q' p w hr _ ih =>
      rcases Finset.mem_insert.mp hr with h1 | h2
      · dsimp only [rInit] at h1
        have hq : q = 0 := congrArg RightLinearRule.lhs h1
        have hp : p = [bU] := congrArg RightLinearRule.prefixWord h1
        have hq' : q' = (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) :=
          Option.some.inj (congrArg RightLinearRule.rhs h1)
        subst hq hp hq'
        change (true :: List.map toB w).count true = n + 1 - 0
        change (List.map toB w).count true = n + 1 - 1 at ih
        rw [List.count_cons_self]
        omega
      · rcases Finset.mem_union.mp h2 with hl | hs
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hl
          have hq : k.succ = q := congrArg RightLinearRule.lhs hk
          have hp : [aU] = p := congrArg RightLinearRule.prefixWord hk
          have hq' : k.succ = q' := Option.some.inj (congrArg RightLinearRule.rhs hk)
          subst hq hp hq'
          simpa [List.map_append, List.count_append, toB, aU, alphaABEquivBool] using ih
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hs
          by_cases hlt : k.val + 1 < n
          · simp only [hlt, ↓reduceDIte] at hk
            have hq : k.succ = q := congrArg RightLinearRule.lhs hk
            have hp : [bU] = p := congrArg RightLinearRule.prefixWord hk
            have hq' : (⟨k.val + 2, Nat.succ_lt_succ hlt⟩ : Fin (n + 1)) = q' :=
              Option.some.inj (congrArg RightLinearRule.rhs hk)
            subst hq hp hq'
            change (true :: List.map toB w).count true = n + 1 - (k.val + 1)
            change (List.map toB w).count true = n + 1 - (k.val + 2) at ih
            rw [List.count_cons_self]
            omega
          · simp only [hlt, ↓reduceDIte] at hk; cases congrArg RightLinearRule.rhs hk
  -- Every word `[.b] ++ joinBlocksA mid ++ [.b]` with `mid.length = n` is generated by `G_rl`!
  have hG_rl_gen : ∀ (mid : List ℕ), mid.length = n →
      ([.b] ++ joinBlocksA mid ++ [.b]) ∈
        (SelectionPair.mk U G_rl.language ⟨G_rl, by simp [G_rl], rfl⟩
          {([.a], [.a])} (fun _ h ↦ by
            rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide)) :
          SelectionPair AlphaAB (.rlV (n + 1))).liftLang := by
    intro mid hmid
    have hloop : ∀ (k : Fin n) (m : ℕ), G_rl.Reaches k.succ (List.replicate m aU) k.succ := by
      intro k m; induction m with
      | zero => exact RightLinearGrammar.Reaches.refl _
      | succ m ihm =>
        rw [List.replicate_succ, ← List.singleton_append]
        refine RightLinearGrammar.Reaches.step ?_ ihm
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
    -- Prove by induction from the right of `mid`:
    have hfrom : ∀ (r : ℕ) (k : Fin n) (ms : List ℕ),
        ms.length = r + 1 → k.val + r + 1 = n →
        ∃ u : List { x : AlphaAB // x ∈ U },
          G_rl.Generates k.succ u ∧ u.map Subtype.val = joinBlocksA ms ++ [.b] := by
      intro r
      induction r with
      | zero =>
        intro k ms hms hkn
        rcases ms with _ | ⟨m, _ | _⟩
        · simp at hms
        swap
        · simp at hms
        have hnot : ¬ k.val + 1 < n := by omega
        have hterm : G_rl.Generates k.succ [bU] := by
          refine RightLinearGrammar.Generates.term (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩)))
          simp [hnot]
        exact ⟨List.replicate m aU ++ [bU], (hloop k m).trans_generates hterm,
          by simp [joinBlocksA, List.map_replicate, aU, bU]⟩
      | succ r ihr =>
        intro k ms hms hkn
        rcases ms with _ | ⟨m, _ | ⟨m₂, ms'⟩⟩
        · simp at hms
        · simp at hms
        have hlt : k.val + 1 < n := by omega
        let k' : Fin n := ⟨k.val + 1, hlt⟩
        obtain ⟨u', hu'_gen, hu'_map⟩ :=
          ihr k' (m₂ :: ms') (by simpa using hms) (by simp [k']; omega)
        have hstep : (⟨k.succ, [bU], some k'.succ⟩ :
            RightLinearRule { x : AlphaAB // x ∈ U } (Fin (n + 1))) ∈ G_rl.rules := by
          refine Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩))
          simp [hlt, k']
        refine ⟨List.replicate m aU ++ ([bU] ++ u'),
          (hloop k m).trans_generates (RightLinearGrammar.Generates.nonterm hstep hu'_gen), ?_⟩
        simp [joinBlocksA, List.map_replicate, hu'_map, aU, bU, List.append_assoc]
    obtain ⟨u', hu'_gen, hu'_map⟩ :=
      hfrom (n - 1) ⟨0, hn⟩ mid (by omega) (by simp; omega)
    refine ⟨[bU] ++ u', RightLinearGrammar.Generates.nonterm (Finset.mem_insert_self _ _) hu'_gen,
      ?_⟩
    simp [hu'_map, bU]
  -- Define the three grammars sharing the axiom `ax₀ := joinBlocksA (replicate (2*(n+1)) 1)`
  let ax₀ : List AlphaAB := joinBlocksA (List.replicate (n + 1) 1 ++ List.replicate (n + 1) 1)
  let G_ord : ContextualGrammar AlphaAB .ord :=
    { pairs := [{ subalphabet := U, selLang := Sn, sel_mem := hSn_ord,
                  contexts := {([.a], [.a])},
                  contexts_nonempty := fun _ h ↦ by
                    rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }]
      axioms := {ax₀} }
  let G_comm : ContextualGrammar AlphaAB .comm :=
    { pairs := [{ subalphabet := U, selLang := Sn, sel_mem := ⟨hSn_ord.isRegular, hSn_comm⟩,
                  contexts := {([.a], [.a])},
                  contexts_nonempty := fun _ h ↦ by
                    rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }]
      axioms := {ax₀} }
  let G_V : ContextualGrammar AlphaAB (.rlV (n + 1)) :=
    { pairs := [{ subalphabet := U, selLang := G_rl.language,
                  sel_mem := ⟨G_rl, by simp [G_rl], rfl⟩,
                  contexts := {([.a], [.a])},
                  contexts_nonempty := fun _ h ↦ by
                    rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }]
      axioms := {ax₀} }
  -- Soundness of `G_ord`:
  have hord_sound : G_ord.internalLanguage ≤ langL4 n := by
    rintro z ⟨x, hx, hder⟩
    simp only [G_ord, Finset.mem_singleton] at hx; subst hx
    have hax_mem : ax₀ ∈ langL4 n :=
      ⟨List.replicate (n + 1) 1, by simp, fun p hp ↦ (List.mem_replicate.mp hp).2 ▸ le_rfl, rfl⟩
    induction hder with
    | refl => exact hax_mem
    | @tail w y _ hstep ih =>
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩ := hstep
      simp only [G_ord, List.mem_singleton] at hsp; subst hsp
      simp only [Finset.mem_singleton] at huv; subst huv
      obtain ⟨u, hu, rfl⟩ := hx₂
      have hx₂_b : (u.map Subtype.val).count .b = n + 1 := by
        have hcnt : (u.map toB).count true = n + 1 := hu
        have heq_cnt : ∀ l : List { x : AlphaAB // x ∈ U },
            (l.map Subtype.val).count .b = (l.map toB).count true := by
          intro l; induction l with
          | nil => rfl
          | cons c ls ihl =>
            rcases c with ⟨ca, _⟩
            cases ca
            · change (AlphaAB.a :: ls.map Subtype.val).count .b =
                (false :: ls.map toB).count true
              rw [List.count_cons, List.count_cons, ihl]; rfl
            · change (AlphaAB.b :: ls.map Subtype.val).count .b =
                (true :: ls.map toB).count true
              rw [List.count_cons, List.count_cons, ihl]; rfl
        rw [heq_cnt, hcnt]
      set x₂w := u.map Subtype.val
      obtain ⟨ps, hps_len, hps_pos, hw_al⟩ := (mem_langL4_iff_aLengths _).mp ih
      obtain ⟨hlen_eq, hget_eq⟩ := aLengths_wrap_a x₁ x₂w x₃ 1 1
      have htot_b : (x₁ ++ x₂w ++ x₃).count .b = 2 * n + 1 := by
        have := length_aLengths (x₁ ++ x₂w ++ x₃)
        rw [hw_al, List.length_append, hps_len] at this; omega
      have hi_lt : x₁.count .b < n + 1 := by
        simp only [List.count_append, hx₂_b] at htot_b; omega
      let i0 := x₁.count .b
      let ps' := ps.set i0 (ps[i0]! + 1)
      refine (mem_langL4_iff_aLengths _).mpr ⟨ps', by simp [ps', hps_len], ?_, ?_⟩
      · intro p hp
        rcases List.mem_or_eq_of_mem_set hp with hp0 | rfl
        · exact hps_pos p hp0
        · omega
      · have hlen_ps' : (aLengths (x₁ ++ [.a] ++ x₂w ++ [.a] ++ x₃)).length =
            (ps' ++ ps').length := by
          change (aLengths (x₁ ++ List.replicate 1 .a ++ x₂w ++ List.replicate 1 .a ++ x₃)).length =
            (ps' ++ ps').length
          rw [hlen_eq, hw_al, List.length_append, List.length_append]
          simp [ps', hps_len]
        apply List.ext_getElem hlen_ps'
        intro idx hidx1 hidx2
        have hidx_w : idx < (aLengths (x₁ ++ x₂w ++ x₃)).length := hlen_eq ▸ hidx1
        have h1 := Option.some.inj
          ((List.getElem?_eq_getElem hidx1).symm.trans (hget_eq idx hidx_w))
        rw [h1, hw_al, hx₂_b]
        have hget_ps : (ps ++ ps)[idx]! = ps[idx % (n + 1)]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
          by_cases hlt1 : idx < n + 1
          · rw [List.getElem?_append_left (by omega), Nat.mod_eq_of_lt hlt1]
          · have hlt2 : idx - (n + 1) < n + 1 := by
              simp only [List.length_append, ps', List.length_set, hps_len] at hidx2; omega
            rw [List.getElem?_append_right (by omega), hps_len]
            have hmod : idx % (n + 1) = idx - (n + 1) := by
              conv_lhs => rw [show idx = (n + 1) + (idx - (n + 1)) from by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
            rw [hmod]
        rw [hget_ps]
        have hi0_ps : i0 < ps.length := by dsimp only [i0]; omega
        have hpsi0 : ps[i0]! = ps[i0] := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi0_ps, Option.getD_some]
        by_cases hlt1 : idx < n + 1
        · have hlt_ps1 : idx < ps.length := by omega
          have hpsi1 : ps[idx]! = ps[idx] := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_ps1, Option.getD_some]
          rw [List.getElem_append_left (by simp [ps', hps_len]; omega)]
          simp only [Nat.mod_eq_of_lt hlt1, ps', List.getElem_set, hpsi1, hpsi0]
          have hne2 : idx ≠ i0 + (n + 1) := by omega
          by_cases heq1 : i0 = idx
          · rw [ite_eq_left heq1, ite_eq_left heq1.symm, ite_eq_right hne2]
            have hval_eq : ps[i0] = ps[idx] := by congr 1
            omega
          · have hne1 : idx ≠ i0 := Ne.symm heq1
            rw [ite_eq_right heq1, ite_eq_right hne1, ite_eq_right hne2]
            omega
        · have hlt2 : idx - (n + 1) < n + 1 := by
            simp only [List.length_append, ps', List.length_set, hps_len] at hidx2; omega
          have hlt_ps2 : idx - (n + 1) < ps.length := by omega
          have hpsi2 : ps[idx - (n + 1)]! = ps[idx - (n + 1)] := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_ps2, Option.getD_some]
          rw [List.getElem_append_right (by simp [ps', hps_len]; omega)]
          have hsub_len : ps'.length = n + 1 := by simp [ps', hps_len]
          simp only [hsub_len]
          have hmod : idx % (n + 1) = idx - (n + 1) := by
            conv_lhs => rw [show idx = (n + 1) + (idx - (n + 1)) from by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
          rw [hmod]
          simp only [ps', List.getElem_set, hpsi2, hpsi0]
          have hne1 : idx ≠ i0 := by omega
          by_cases heq2 : i0 = idx - (n + 1)
          · have heq2' : idx = i0 + (n + 1) := by omega
            rw [ite_eq_left heq2, ite_eq_right hne1, ite_eq_left heq2']
            have hval_eq : ps[i0] = ps[idx - (n + 1)] := by congr 1
            omega
          · have hne2 : idx ≠ i0 + (n + 1) := by omega
            rw [ite_eq_right heq2, ite_eq_right hne1, ite_eq_right hne2]
            omega
  -- Completeness of `G_V`: every word in `langL4 n` is generated by `G_V`!
  have hsum0 : ∀ l : List ℕ, l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
    intro l; induction l with
    | nil => simp
    | cons a l ihl => simp [List.sum_cons, ihl]
  have hV_complete : langL4 n ≤ G_V.internalLanguage := by
    suffices ∀ (S : ℕ) (ps : List ℕ), ps.length = n + 1 → (∀ p ∈ ps, 1 ≤ p) →
        (ps.map (· - 1)).sum = S → joinBlocksA (ps ++ ps) ∈ G_V.internalLanguage by
      rintro w ⟨ps, hlen, hpos, rfl⟩
      exact this _ ps hlen hpos rfl
    intro S
    induction S with
    | zero =>
      intro ps hlen hpos hsum
      have hall1 : ps = List.replicate (n + 1) 1 := by
        refine List.eq_replicate_iff.mpr ⟨hlen, fun p hp ↦ ?_⟩
        have h0 : p - 1 = 0 := (hsum0 _).mp hsum (p - 1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have h1 := hpos p hp
        omega
      rw [hall1]
      exact G_V.axiom_mem_internalLanguage (by simp [G_V, ax₀])
    | succ S ih =>
      intro ps hlen hpos hsum
      -- Find an index `i < ps.length` with `2 ≤ ps[i]`
      have hex : ∃ i : Fin ps.length, 2 ≤ ps[i] := by
        by_contra hnot; push Not at hnot
        have h0 : (ps.map (· - 1)).sum = 0 := by
          rw [hsum0]
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          have hlt2 : ps[i] < 2 := hnot ⟨i, hi⟩
          omega
        omega
      obtain ⟨⟨i, hi⟩, hge2⟩ := hex
      let val_i := ps[i]
      have hval_ge2 : 2 ≤ val_i := hge2
      let ps' := ps.set i (val_i - 1)
      have hps'_len : ps'.length = n + 1 := by simp [ps', hlen]
      have hps'_pos : ∀ p ∈ ps', 1 ≤ p := by
        intro p hp
        rcases List.mem_or_eq_of_mem_set hp with hp0 | rfl
        · exact hpos p hp0
        · omega
      have hps'_sum : (ps'.map (· - 1)).sum = S := by
        -- Split `ps` at `i`: `ps = ps.take i ++ val_i :: ps.drop (i + 1)`
        have hsp1 : ps = ps.take i ++ val_i :: ps.drop (i + 1) :=
          (List.take_append_drop i ps).symm.trans
            (congrArg (ps.take i ++ ·) (List.drop_eq_getElem_cons hi))
        have hsp2 : ps' = ps.take i ++ (val_i - 1) :: ps.drop (i + 1) := by
          have hset_len : ∀ (l₁ l₂ : List ℕ) (x y idx : ℕ), l₁.length = idx →
              (l₁ ++ x :: l₂).set idx y = l₁ ++ y :: l₂ := by
            rintro l₁ l₂ x y _ rfl
            induction l₁ with
            | nil => rfl
            | cons a l₁ ihl => simp [List.cons_append, List.set_cons_succ, ihl]
          dsimp only [ps']
          conv_lhs => rw [hsp1]
          exact hset_len _ _ _ _ _ (List.length_take_of_le (Nat.le_of_lt hi))
        have hs1 := congrArg (fun l : List ℕ ↦ (l.map (· - 1)).sum) hsp1
        have hs2 := congrArg (fun l : List ℕ ↦ (l.map (· - 1)).sum) hsp2
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hs1 hs2
        omega
      have hprev := ih ps' hps'_len hps'_pos hps'_sum
      -- Decompose `w' := joinBlocksA (ps' ++ ps')` at block `i` and block `i + n + 1`:
      let full' := ps' ++ ps'
      let preL := full'.take (i + 1)
      let midL := (full'.drop (i + 1)).take n
      let postL := full'.drop (i + 1 + n)
      have hmid_len : midL.length = n := by
        simp [midL, full', hps'_len]; omega
      let x₁ := joinBlocksA preL
      let x₂ := [.b] ++ joinBlocksA midL ++ [.b]
      let x₃ := joinBlocksA postL
      have hx₁_al : aLengths x₁ = preL := by
        refine aLengths_joinBlocksA ?_
        intro h
        have := congrArg List.length h
        simp [preL, full', hps'_len] at this
      have hx₃_al : aLengths x₃ = postL := by
        refine aLengths_joinBlocksA ?_
        intro h
        have := congrArg List.length h
        simp [postL, full', hps'_len] at this; omega
      have hx₂_al : aLengths x₂ = 0 :: midL ++ [0] := by
        have hmid_ne : midL ≠ [] := fun h ↦ by simp [h] at hmid_len; omega
        obtain ⟨pre_m, lm, fb, pb, hm1, hm2, hm3⟩ := aLengths_append (joinBlocksA midL) [.b]
        have hjb : aLengths (joinBlocksA midL) = midL := aLengths_joinBlocksA hmid_ne
        have hbm : aLengths [.b] = [0, 0] := rfl
        rw [hbm] at hm2
        obtain ⟨rfl, rfl⟩ := List.cons.inj hm2
        have hmid_eq : pre_m ++ [lm] = midL := hm1.symm.trans hjb
        have hx₂_cons : x₂ = .b :: (joinBlocksA midL ++ [.b]) := by
          simp [x₂, List.append_assoc]
        rw [hx₂_cons]
        change 0 :: aLengths (joinBlocksA midL ++ [.b]) = 0 :: midL ++ [0]
        rw [hm3, Nat.add_zero, hmid_eq, List.cons_append]
      -- Verify `aLengths (x₁ ++ x₂ ++ x₃) = full'`, hence `x₁ ++ x₂ ++ x₃ = joinBlocksA full'`!
      have hw'_eq : joinBlocksA full' = x₁ ++ x₂ ++ x₃ := by
        rw [← joinBlocksA_aLengths (x₁ ++ x₂ ++ x₃)]
        congr 1
        obtain ⟨p1, l1, f23, post23, ha1, ha23, h123⟩ := aLengths_append x₁ (x₂ ++ x₃)
        obtain ⟨p2, l2, f3, post3, ha2, ha3, h23⟩ := aLengths_append x₂ x₃
        have hp2 : p2 = 0 :: midL ∧ l2 = 0 := by
          have hc : p2 ++ [l2] = (0 :: midL) ++ [0] := ha2.symm.trans hx₂_al
          exact ⟨List.append_inj_left' hc (by simp),
            by simpa using List.append_inj_right' hc (by simp)⟩
        obtain ⟨rfl, rfl⟩ := hp2
        rw [hx₃_al] at ha3
        rw [h23] at ha23
        simp only [List.cons_append, Nat.zero_add] at ha23
        obtain ⟨rfl, rfl⟩ := List.cons.inj ha23
        have hp1_full : preL = p1 ++ [l1] := hx₁_al.symm.trans ha1
        have hpost_full : postL = f3 :: post3 := ha3
        rw [List.append_assoc x₁ x₂ x₃, h123, Nat.add_zero]
        have hrhs : p1 ++ [l1] ++ (midL ++ [f3] ++ post3) =
            (p1 ++ [l1]) ++ (midL ++ (f3 :: post3)) := by simp [List.append_assoc]
        rw [hrhs, ← hp1_full, ← hpost_full]
        dsimp only [preL, midL, postL]
        have hdrop_eq : List.drop (i + 1 + n) full' = List.drop n (List.drop (i + 1) full') := by
          rw [List.drop_drop]
        rw [hdrop_eq, List.take_append_drop, List.take_append_drop]
      -- And `x₁ ++ [.a] ++ x₂ ++ [.a] ++ x₃ = joinBlocksA (ps ++ ps)`!
      have hx₁_b : x₁.count .b = i := by
        have := length_aLengths x₁
        rw [hx₁_al] at this
        simp only [preL, full', List.length_take] at this
        have hi_lt : i + 1 ≤ (ps' ++ ps').length := by simp [hps'_len]; omega
        omega
      have hx₂_b : x₂.count .b = n + 1 := by
        have := length_aLengths x₂
        rw [hx₂_al] at this
        simp [hmid_len] at this; omega
      obtain ⟨hlen_wrap, hget_wrap⟩ := aLengths_wrap_a x₁ x₂ x₃ 1 1
      have hw_wrap : x₁ ++ [.a] ++ x₂ ++ [.a] ++ x₃ = joinBlocksA (ps ++ ps) := by
        rw [← joinBlocksA_aLengths (x₁ ++ [AlphaAB.a] ++ x₂ ++ [AlphaAB.a] ++ x₃)]
        congr 1
        have hal_w' : aLengths (x₁ ++ x₂ ++ x₃) = ps' ++ ps' := by
          rw [← hw'_eq]
          refine aLengths_joinBlocksA ?_
          intro h
          have := congrArg List.length h
          simp [full', hps'_len] at this
        apply List.ext_getElem
        · change (aLengths (x₁ ++ List.replicate 1 .a ++ x₂ ++ List.replicate 1 .a ++ x₃)).length =
            (ps ++ ps).length
          rw [hlen_wrap, hal_w']; simp [hps'_len, hlen]
        · intro idx hidx1 hidx2
          have hidx1' :
              idx < (aLengths (x₁ ++ List.replicate 1 .a ++ x₂ ++
                List.replicate 1 .a ++ x₃)).length := hidx1
          change (aLengths (x₁ ++ List.replicate 1 .a ++ x₂ ++ List.replicate 1 .a ++ x₃))[idx] =
            (ps ++ ps)[idx]
          have hidx_w' : idx < (aLengths (x₁ ++ x₂ ++ x₃)).length := hlen_wrap ▸ hidx1'
          have h1 := Option.some.inj
            ((List.getElem?_eq_getElem hidx1').symm.trans (hget_wrap idx hidx_w'))
          rw [h1, hal_w', hx₁_b, hx₂_b]
          by_cases hlt1 : idx < n + 1
          · rw [List.getElem_append_left (by omega), List.getElem!_eq_getElem?_getD,
              List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)]
            simp only [Option.getD_some, ps', List.getElem_set]
            have hne2 : idx ≠ i + (n + 1) := by omega
            by_cases heq1 : i = idx
            · rw [ite_eq_left heq1, ite_eq_left heq1.symm, ite_eq_right hne2]
              have hvi : val_i = ps[idx] := by subst heq1; rfl
              omega
            · have hne1 : idx ≠ i := Ne.symm heq1
              rw [ite_eq_right heq1, ite_eq_right hne1, ite_eq_right hne2]
              omega
          · have hlt2 : idx - (n + 1) < n + 1 := by
              simp only [List.length_append, hlen] at hidx2; omega
            have hlt_ps2 : idx - (n + 1) < ps.length := by omega
            have hrhs_eq : (ps ++ ps)[idx] = ps[idx - (n + 1)] := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
                List.getElem?_append_right (by omega), hlen]
            have hlhs_eq : (ps' ++ ps')[idx]! = ps'[idx - (n + 1)]'(by omega) := by
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega)]
              conv_lhs => rw [hps'_len]
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            rw [hrhs_eq, hlhs_eq]
            simp only [ps', List.getElem_set]
            have hne1 : idx ≠ i := by omega
            by_cases heq2 : i = idx - (n + 1)
            · have heq2' : idx = i + (n + 1) := by omega
              rw [ite_eq_left heq2, ite_eq_right hne1, ite_eq_left heq2']
              have hvi : val_i = ps[idx - (n + 1)] := by
                dsimp only [val_i]; simp only [heq2]
              omega
            · have hne2 : idx ≠ i + (n + 1) := by omega
              rw [ite_eq_right heq2, ite_eq_right hne1, ite_eq_right hne2]
              omega
      refine G_V.step_mem_internalLanguage hprev ?_
      exact ⟨G_V.pairs[0]'(by simp [G_V]), by simp [G_V], x₁, x₂, x₃, ([.a], [.a]),
        by simp [G_V], hw'_eq, hG_rl_gen midL hmid_len, hw_wrap.symm⟩
  -- Chain `langL4 n ≤ G_V.internalLanguage ≤ G_ord.internalLanguage = G_comm.internalLanguage ≤
  -- langL4 n`!
  have hV_le_ord : G_V.internalLanguage ≤ G_ord.internalLanguage := by
    rintro z ⟨x, hx, hder⟩
    refine ⟨x, hx, ?_⟩
    induction hder with
    | refl => exact .refl
    | tail _ hs ih =>
      refine ih.tail ?_
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, ⟨u, hu, rfl⟩, rfl⟩ := hs
      simp only [G_V, List.mem_singleton] at hsp; subst hsp
      exact ⟨G_ord.pairs[0]'(by simp [G_ord]), by simp [G_ord], x₁, u.map Subtype.val, x₃,
        uv, huv, rfl, ⟨u, hG_rl_sub hu, rfl⟩, rfl⟩
  have hord_eq_comm : G_ord.internalLanguage = G_comm.internalLanguage := by
    have hstep : ∀ x y, G_ord.InternalStep x y ↔ G_comm.InternalStep x y := by
      intro x y
      rw [ContextualGrammar.internalStep_iff, ContextualGrammar.internalStep_iff]
      simp only [G_ord, G_comm, List.mem_singleton]
      exact ⟨fun ⟨_, rfl, r⟩ ↦ ⟨_, rfl, r⟩, fun ⟨_, rfl, r⟩ ↦ ⟨_, rfl, r⟩⟩
    ext z
    rw [ContextualGrammar.mem_internalLanguage_iff, ContextualGrammar.mem_internalLanguage_iff]
    exact exists_congr fun x ↦ and_congr Iff.rfl (ContextualGrammar.internalDerives_congr hstep x z)
  have hG_V_eq : G_V.internalLanguage = langL4 n :=
    le_antisymm (hV_le_ord.trans hord_sound) hV_complete
  have hG_ord_eq : G_ord.internalLanguage = langL4 n :=
    le_antisymm hord_sound (hV_complete.trans hV_le_ord)
  exact ⟨⟨G_comm, hord_eq_comm ▸ hG_ord_eq⟩, ⟨G_ord, hG_ord_eq⟩, ⟨G_V, hG_V_eq⟩⟩

/-- Lifting a right-linear grammar with `≤ n` nonterminals along any alphabet map `f : T → T'`. -/
private lemma hasRightLinearVarBound_map {T T' : Type*} (f : T → T') {n : ℕ}
    {L : Language T} (h : Language.HasRightLinearVarBound n L) :
    Language.HasRightLinearVarBound n (Language.map f L) := by
  classical
  obtain ⟨G, hcard, rfl⟩ := h
  let mapRule : RightLinearRule T G.NT → RightLinearRule T' G.NT :=
    fun r ↦ ⟨r.lhs, r.prefixWord.map f, r.rhs⟩
  let G' : RightLinearGrammar T' := ⟨G.NT, G.fintypeNT, G.initial, G.rules.image mapRule⟩
  refine ⟨G', hcard, ?_⟩
  ext w'
  rw [RightLinearGrammar.mem_language_iff]
  constructor
  · intro hg'
    have hinv : ∀ (A : G'.NT) (w' : List T'), G'.Generates A w' →
        ∃ w, G.Generates A w ∧ w.map f = w' := by
      intro A w' hg; induction hg with
      | @term A w' hr =>
        obtain ⟨⟨lhs, p, rhs⟩, hrG, heq⟩ := Finset.mem_image.mp hr
        dsimp only [mapRule] at heq
        have h1 : lhs = A := congrArg RightLinearRule.lhs heq
        have h2 : p.map f = w' := congrArg RightLinearRule.prefixWord heq
        have h3 : rhs = none := congrArg RightLinearRule.rhs heq
        subst h1 h3
        exact ⟨p, RightLinearGrammar.Generates.term hrG, h2⟩
      | @nonterm A B p' u' hr _ ih =>
        obtain ⟨⟨lhs, p, rhs⟩, hrG, heq⟩ := Finset.mem_image.mp hr
        dsimp only [mapRule] at heq
        have h1 : lhs = A := congrArg RightLinearRule.lhs heq
        have h2 : p.map f = p' := congrArg RightLinearRule.prefixWord heq
        have h3 : rhs = some B := congrArg RightLinearRule.rhs heq
        subst h1 h3
        obtain ⟨u, huG, hu⟩ := ih
        exact ⟨p ++ u, RightLinearGrammar.Generates.nonterm hrG huG, by simp [h2, hu]⟩
    obtain ⟨w, hwG, rfl⟩ := hinv G.initial w' hg'
    exact ⟨w, hwG, rfl⟩
  · rintro ⟨w, hwG, rfl⟩
    have hfwd : ∀ (A : G.NT) (w : List T), G.Generates A w → G'.Generates A (w.map f) := by
      intro A w hg; induction hg with
      | term hr => exact RightLinearGrammar.Generates.term (Finset.mem_image.mpr ⟨_, hr, rfl⟩)
      | nonterm hr _ ih =>
        rw [List.map_append]
        exact RightLinearGrammar.Generates.nonterm (Finset.mem_image.mpr ⟨_, hr, rfl⟩) ih
    exact hfwd G.initial w hwG

/-- Prefix analysis along `[a^α] ++ ([.b] ++ a^P)^n ++ [.b] ++ a^β` for Lemma 3.4: a split inside
the `k`-th interior `a^P` block (`α + k*(P+1) + 2 ≤ u.length ≤ α + k*(P+1) + P`) gives `u` with
`k + 1` `.b`s, `aLengths u = α :: replicate k P ++ [s_end]` (`s_end ≥ 1`), and `aLengths v =
r_start :: replicate (n - 1 - k) P ++ [β]` (`r_start ≥ 1`). -/
private lemma split_interior_block_L4 {P n α β k : ℕ} (hk : k < n) {u v : List AlphaAB}
    (huv : List.replicate α .a ++
      List.repeatWord ([.b] ++ List.replicate P .a) n ++ [.b] ++ List.replicate β .a = u ++ v)
    (hlo : α + k * (P + 1) + 2 ≤ u.length)
    (hhi : u.length ≤ α + k * (P + 1) + P) :
    u.count .b = k + 1 ∧
    (∃ s_end r_start : ℕ, 1 ≤ s_end ∧ 1 ≤ r_start ∧
      aLengths u = [α] ++ List.replicate k P ++ [s_end] ∧
      aLengths v = [r_start] ++ List.replicate (n - 1 - k) P ++ [β]) := by
  let s_end := u.length - (α + k * (P + 1) + 1)
  let r_start := P - s_end
  have hs_pos : 1 ≤ s_end := by omega
  have hr_pos : 1 ≤ r_start := by omega
  have hsr : s_end + r_start = P := by omega
  -- Split `repeatWord ([.b] ++ a^P) n` into `k`, `1`, and `n - 1 - k`:
  have hn_split : n = k + (1 + (n - 1 - k)) := by omega
  have hrep_split : List.repeatWord ([AlphaAB.b] ++ List.replicate P .a) n =
      List.repeatWord ([.b] ++ List.replicate P .a) k ++
        ([.b] ++ List.replicate s_end .a) ++
        (List.replicate r_start .a ++
          List.repeatWord ([.b] ++ List.replicate P .a) (n - 1 - k)) := by
    have hmid1 : List.repeatWord ([AlphaAB.b] ++ List.replicate P .a) 1 =
        ([.b] ++ List.replicate s_end .a) ++ List.replicate r_start .a := by
      rw [List.repeatWord_one, ← hsr, List.replicate_add, List.append_assoc]
    conv_lhs => rw [hn_split, List.repeatWord_add, List.repeatWord_add, hmid1]
    simp only [List.append_assoc]
  let u₀ := List.replicate α AlphaAB.a ++
    List.repeatWord ([.b] ++ List.replicate P .a) k ++ ([.b] ++ List.replicate s_end .a)
  let v₀ := List.replicate r_start AlphaAB.a ++
    List.repeatWord ([.b] ++ List.replicate P .a) (n - 1 - k) ++ [.b] ++ List.replicate β .a
  have htot_eq : u ++ v = u₀ ++ v₀ := by
    rw [← huv, hrep_split]; simp [u₀, v₀, List.append_assoc]
  have hu₀_len : u₀.length = u.length := by
    simp only [u₀, List.length_append, List.length_replicate, List.length_repeatWord,
      List.length_singleton]
    have : (1 + P) = P + 1 := by omega
    rw [this]; omega
  obtain ⟨hu_eq, hv_eq⟩ := List.append_inj htot_eq hu₀_len.symm
  -- Compute `u₀.count .b`, `aLengths u₀`, and `aLengths v₀`!
  have hcnt_rep : ∀ m : ℕ, (List.repeatWord ([AlphaAB.b] ++ List.replicate P .a) m).count .b =
    m := by
    intro m; induction m with
    | zero => simp [List.repeatWord_zero]
    | succ m ihm =>
      rw [List.repeatWord_succ, List.count_append, ihm]
      simp [List.count_replicate]; omega
  have hu_b : u.count .b = k + 1 := by
    rw [hu_eq]
    simp only [u₀, List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq,
      ↓reduceIte, hcnt_rep, List.count_singleton_self]
    omega
  have hal_rep_end : ∀ (m first last : ℕ),
      aLengths (List.replicate first AlphaAB.a ++
        List.repeatWord ([AlphaAB.b] ++ List.replicate P AlphaAB.a) m ++
        ([AlphaAB.b] ++ List.replicate last AlphaAB.a)) =
      [first] ++ List.replicate m P ++ [last] := by
    intro m
    induction m with
    | zero =>
      intro first last
      simp only [List.repeatWord_zero, List.append_nil, List.replicate_zero]
      rw [aLengths_replicate_a_append]
      simp only [List.singleton_append, aLengths]
      have hlast := aLengths_replicate_a_append last []
      simp only [List.append_nil, aLengths] at hlast
      simp [hlast]
    | succ m ihm =>
      intro first last
      have hrw : List.replicate first AlphaAB.a ++
          List.repeatWord ([.b] ++ List.replicate P .a) (m + 1) ++
          ([.b] ++ List.replicate last .a) =
        List.replicate first .a ++ ([.b] ++
          (List.replicate P .a ++ List.repeatWord ([.b] ++ List.replicate P .a) m ++
            ([.b] ++ List.replicate last .a))) := by
        rw [List.repeatWord_succ]; simp [List.append_assoc]
      rw [hrw, aLengths_replicate_a_append, List.singleton_append]
      dsimp only [aLengths]
      rw [ihm P last, List.replicate_succ]
      simp
  exact ⟨hu_b, s_end, r_start, hs_pos, hr_pos,
    by rw [hu_eq]; exact hal_rep_end k α s_end,
    by rw [hv_eq]; simpa [v₀, List.append_assoc] using hal_rep_end (n - 1 - k) r_start β⟩

private lemma langL4_notMem_cIC_rlV {n : ℕ} (hn : 1 ≤ n) :
    ¬ (cIC (.rlV n)).mem AlphaAB (langL4 n) := by
  classical
  rintro ⟨G'', hG''⟩
  have hlift_rlV : ∀ sp ∈ G''.pairs, Language.HasRightLinearVarBound n sp.liftLang :=
    fun sp _ ↦ hasRightLinearVarBound_map Subtype.val sp.sel_mem
  let M_ctx := max G''.maxAxiomLen G''.maxContextLen
  let M_rl := (G''.pairs.attach.map fun ⟨sp,
    hsp⟩ ↦ (hlift_rlV sp hsp).choose.maxRuleLen).foldr max 0
  have hM_rl_ge : ∀ (sp : SelectionPair AlphaAB (.rlV n)) (hsp : sp ∈ G''.pairs),
      (hlift_rlV sp hsp).choose.maxRuleLen ≤ M_rl := by
    intro sp hsp
    have hle_foldr : ∀ (ns : List ℕ) (m : ℕ), m ∈ ns → m ≤ ns.foldr max 0 := by
      intro ns m hm; induction ns with
      | nil => cases hm
      | cons a ns ih =>
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact le_max_left _ _
        · exact (ih hm').trans (le_max_right _ _)
    exact hle_foldr _ _ (List.mem_map.mpr ⟨⟨sp, hsp⟩, List.mem_attach _ _, rfl⟩)
  let P : ℕ := M_rl + M_ctx + 2
  have hP_ge2 : 2 ≤ P := by omega
  let ps_P := List.replicate (n + 1) P
  let w_P := joinBlocksA (ps_P ++ ps_P)
  have hw_P_mem : w_P ∈ G''.internalLanguage :=
    hG''.symm ▸ ⟨ps_P, by simp [ps_P], fun p hp ↦ (List.mem_replicate.mp hp).2 ▸ by omega, rfl⟩
  have hw_P_al : aLengths w_P = List.replicate (2 * (n + 1)) P := by
    dsimp only [w_P, ps_P]
    rw [← List.replicate_add (n + 1) (n + 1) P,
      show n + 1 + (n + 1) = 2 * (n + 1) by omega]
    exact aLengths_joinBlocksA (by simp)
  have hw_P_len_gt : M_ctx < w_P.length := by
    have hb_cnt : w_P.count .b = 2 * n + 1 := by
      have := length_aLengths w_P
      rw [hw_P_al, List.length_replicate] at this; omega
    have hge_b : w_P.count .b ≤ w_P.length := List.count_le_length
    -- Even better: `(aLengths w_P).sum ≤ w_P.length`, or `P ≤ w_P.length`:
    have hP_le : P ≤ w_P.length := by
      have hhead : ps_P ++ ps_P = P :: P :: List.replicate (2 * n) P := by
        rw [← List.replicate_add]
        have h2 : 2 * (n + 1) = (2 * n) + 2 := by omega
        rw [show n + 1 + (n + 1) = 2 * (n + 1) from by omega, h2, List.replicate_succ,
          List.replicate_succ]
      simp [w_P, hhead, joinBlocksA]
    omega
  have hw_P_not_ax : w_P ∉ G''.axioms := fun hax ↦ by
    have := G''.length_le_maxAxiomLen hax
    have hMa : G''.maxAxiomLen ≤ M_ctx := le_max_left _ _
    omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hw_P_eq⟩ :=
    G''.exists_prev_of_mem_internalLanguage hw_P_mem hw_P_not_ax
  obtain ⟨ps', hps'_len, hps'_pos, hw'_al⟩ := (mem_langL4_iff_aLengths _).mp (hG'' ▸ hw'_mem)
  -- `.b`-counts of `w'` and `w_P` are both `2n + 1`, so `u = a^p` and `v = a^q`!
  have hw'_b : (x₁ ++ x₂ ++ x₃).count .b = 2 * n + 1 := by
    have := length_aLengths (x₁ ++ x₂ ++ x₃)
    rw [hw'_al, List.length_append, hps'_len] at this; omega
  have hw_P_b : w_P.count .b = 2 * n + 1 := by
    have := length_aLengths w_P
    rw [hw_P_al, List.length_replicate] at this; omega
  have huv_b : u.count .b = 0 ∧ v.count .b = 0 := by
    have hsum : w_P.count .b = (x₁ ++ x₂ ++ x₃).count .b + u.count .b + v.count .b := by
      rw [hw_P_eq]; simp [List.count_append]; omega
    omega
  have hu_rep : u = List.replicate u.length AlphaAB.a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ by
      cases c
      · rfl
      · exact absurd (List.count_pos_iff.mpr hc) (by omega)⟩
  have hv_rep : v = List.replicate v.length AlphaAB.a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ by
      cases c
      · rfl
      · exact absurd (List.count_pos_iff.mpr hc) (by omega)⟩
  let p := u.length
  let q := v.length
  have hpq_pos : 1 ≤ p + q := by
    rcases sp.contexts_nonempty (u, v) huv with hne | hne
    · exact Nat.le_trans (List.length_pos_iff.mpr hne) (Nat.le_add_right _ _)
    · exact Nat.le_trans (List.length_pos_iff.mpr hne) (Nat.le_add_left _ _)
  obtain ⟨hlen_wrap, hget_wrap⟩ := aLengths_wrap_a x₁ x₂ x₃ p q
  rw [← hu_rep, ← hv_rep, ← hw_P_eq] at hlen_wrap hget_wrap
  -- Deduce `x₂.count .b = n + 1` and `p = q ≥ 1` and every entry of `ps'` outside `i₀` equals `P`!
  let i₀ := x₁.count .b
  let j₀ := x₁.count .b + x₂.count .b
  have hj₀_lt : j₀ < 2 * (n + 1) := by
    simp only [List.count_append] at hw'_b; omega
  have hval_at : ∀ idx < 2 * (n + 1),
      (ps' ++ ps')[idx]! + (if idx = i₀ then p else 0) + (if idx = j₀ then q else 0) = P := by
    intro idx hidx
    have hidx_w' : idx < (aLengths (x₁ ++ x₂ ++ x₃)).length := by
      rw [hw'_al, List.length_append, hps'_len]; omega
    have h1 := hget_wrap idx hidx_w'
    have hP_idx : (aLengths w_P)[idx]? = some P := by
      rw [hw_P_al, List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
    rw [hP_idx, hw'_al] at h1
    have h2 := Option.some.inj h1.symm
    rw [← Nat.add_assoc] at h2
    exact h2
  have hper : ∀ idx < n + 1, (ps' ++ ps')[idx]! = (ps' ++ ps')[idx + (n + 1)]! := by
    intro idx hidx
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      hps'_len, Nat.add_sub_cancel]
  have hx₂_b_eq : x₂.count .b = n + 1 ∧ p = q ∧ 1 ≤ p := by
    have hi₀_lt : i₀ < n + 1 := by
      by_contra hge
      have hi' : (ps' ++ ps')[i₀ - (n + 1)]! = P := by
        have h := hval_at (i₀ - (n + 1)) (by omega)
        have hne1 : i₀ - (n + 1) ≠ i₀ := by omega
        have hne2 : i₀ - (n + 1) ≠ j₀ := by omega
        simp only [hne1, hne2, ↓reduceIte, Nat.add_zero] at h; exact h
      have hj' : (ps' ++ ps')[j₀ - (n + 1)]! = P := by
        have h := hval_at (j₀ - (n + 1)) (by omega)
        have hne1 : j₀ - (n + 1) ≠ i₀ := by omega
        have hne2 : j₀ - (n + 1) ≠ j₀ := by omega
        simp only [hne1, hne2, ↓reduceIte, Nat.add_zero] at h; exact h
      have hi_eq := (hper (i₀ - (n + 1)) (by omega)).symm.trans hi'
      have hj_eq := (hper (j₀ - (n + 1)) (by omega)).symm.trans hj'
      rw [show i₀ - (n + 1) + (n + 1) = i₀ from by omega] at hi_eq
      rw [show j₀ - (n + 1) + (n + 1) = j₀ from by omega] at hj_eq
      have hvi := hval_at i₀ (by omega)
      have hvj := hval_at j₀ (by omega)
      by_cases hij : i₀ = j₀
      · simp only [hij, ↓reduceIte] at hvi
        rw [hij] at hi_eq
        omega
      · simp only [hij, Ne.symm hij, ↓reduceIte, Nat.add_zero] at hvi hvj
        omega
    by_cases hjeq : j₀ = i₀ + (n + 1)
    · have hvi := hval_at i₀ (by omega)
      have hvj := hval_at j₀ (by omega)
      have hne1 : i₀ ≠ j₀ := by omega
      simp only [hne1, Ne.symm hne1, ↓reduceIte, Nat.add_zero] at hvi hvj
      have hp_eq := hper i₀ hi₀_lt
      rw [← hjeq] at hp_eq
      dsimp only [i₀, j₀] at hjeq
      exact ⟨by omega, by omega, by omega⟩
    · exfalso
      have hi_part := hval_at (i₀ + (n + 1)) (by omega)
      have hne_i1 : i₀ + (n + 1) ≠ i₀ := by omega
      have hne_i2 : i₀ + (n + 1) ≠ j₀ := Ne.symm hjeq
      simp only [hne_i1, hne_i2, ↓reduceIte, Nat.add_zero] at hi_part
      have hi_val := (hper i₀ hi₀_lt).trans hi_part
      have hvi := hval_at i₀ (by omega)
      by_cases hij0 : i₀ = j₀
      · simp only [hij0, ↓reduceIte] at hvi
        rw [hij0] at hi_val
        omega
      · simp only [↓reduceIte, hij0, hi_val, Nat.add_zero] at hvi
        have hp0 : p = 0 := by omega
        have hq_pos : 1 ≤ q := by omega
        by_cases hj_lt : j₀ < n + 1
        · have hj_part := hval_at (j₀ + (n + 1)) (by omega)
          have h1 : j₀ + (n + 1) ≠ i₀ := by omega
          have h2 : j₀ + (n + 1) ≠ j₀ := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_zero] at hj_part
          have hj_val := (hper j₀ hj_lt).trans hj_part
          have hvj := hval_at j₀ (by omega)
          simp only [Ne.symm hij0, ↓reduceIte, hj_val] at hvj; omega
        · have hj_part := hval_at (j₀ - (n + 1)) (by omega)
          have h1 : j₀ - (n + 1) ≠ i₀ := by omega
          have h2 : j₀ - (n + 1) ≠ j₀ := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_zero] at hj_part
          have hj_val := (hper (j₀ - (n + 1)) (by omega)).symm.trans hj_part
          rw [show j₀ - (n + 1) + (n + 1) = j₀ from by omega] at hj_val
          have hvj := hval_at j₀ (by omega)
          simp only [Ne.symm hij0, ↓reduceIte, hj_val] at hvj; omega
  obtain ⟨hx₂_b, hp_eq_q, hp_pos⟩ := hx₂_b_eq
  -- Every interior `.a`-block of `x₂` equals `P`!
  have hx₂_shape : ∃ α β : ℕ,
      x₂ = List.replicate α .a ++
        List.repeatWord ([.b] ++ List.replicate P .a) n ++ [.b] ++ List.replicate β .a := by
    have hx₂_al_len : (aLengths x₂).length = n + 2 := by rw [length_aLengths, hx₂_b]
    rcases hx₂_hd : aLengths x₂ with _ | ⟨α, rest₂⟩
    · simp [hx₂_hd] at hx₂_al_len
    have hrest_ne : rest₂ ≠ [] := by intro hr; simp [hx₂_hd, hr] at hx₂_al_len
    obtain ⟨mid₂, β, hrest_eq⟩ := List.eq_nil_or_concat rest₂ |>.resolve_left hrest_ne
    rw [List.concat_eq_append] at hrest_eq; subst hrest_eq
    have hmid₂_len : mid₂.length = n := by simp [hx₂_hd] at hx₂_al_len; omega
    -- Show `mid₂ = List.replicate n P` via `aLengths_append`!
    obtain ⟨pre₁, r₁, f23, post23, hx₁_a, hx₂₃_a, h123⟩ := aLengths_append x₁ (x₂ ++ x₃)
    obtain ⟨pre₂, lu₂, f3, post3, hx₂_a, _, h23⟩ := aLengths_append x₂ x₃
    have hpre₂ : pre₂ = α :: mid₂ ∧ lu₂ = β := by
      have hc : pre₂ ++ [lu₂] = (α :: mid₂) ++ [β] := hx₂_a.symm.trans hx₂_hd
      exact ⟨List.append_inj_left' hc (by simp),
        by simpa using List.append_inj_right' hc (by simp)⟩
    rcases hpre₂ with ⟨hpre₂_1, hpre₂_2⟩
    subst pre₂ lu₂
    rw [h23] at hx₂₃_a
    simp only [List.cons_append] at hx₂₃_a
    obtain ⟨hf23, hpost23⟩ := List.cons.inj hx₂₃_a
    subst f23 post23
    have hpre₁_len : pre₁.length = i₀ := by
      have := congrArg List.length hx₁_a
      rw [length_aLengths, List.length_append, List.length_singleton] at this; omega
    have hw'_exp : ps' ++ ps' = pre₁ ++ [r₁ + α] ++ mid₂ ++ [β + f3] ++ post3 := by
      rw [← hw'_al, List.append_assoc x₁ x₂ x₃]; simpa [List.append_assoc] using h123
    have hmid₂_eq : mid₂ = List.replicate n P := by
      refine List.eq_replicate_iff.mpr ⟨hmid₂_len, fun val hval ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hval
      let idx := i₀ + 1 + k
      have hidx_lt : idx < 2 * (n + 1) := by
        have hi0 : i₀ < n + 1 := by omega
        omega
      have hv := hval_at idx hidx_lt
      have hne1 : idx ≠ i₀ := by omega
      have hne2 : idx ≠ j₀ := by dsimp only [j₀]; rw [hx₂_b]; omega
      simp only [hne1, hne2, ↓reduceIte, Nat.add_zero] at hv
      rw [hw'_exp, List.getElem!_eq_getElem?_getD] at hv
      rw [List.append_assoc (pre₁ ++ [r₁ + α]), List.append_assoc (pre₁ ++ [r₁ + α]),
        List.append_assoc mid₂,
        List.getElem?_append_right (by simp [hpre₁_len]; omega)] at hv
      have hsub : idx - (pre₁ ++ [r₁ + α]).length = k := by simp [idx, hpre₁_len]
      rw [hsub, List.getElem?_append_left hk, List.getElem?_eq_getElem hk] at hv
      simpa using hv
    subst mid₂
    -- Compare `aLengths` of both sides to get equality!
    refine ⟨α, β, ?_⟩
    rw [← joinBlocksA_aLengths x₂, hx₂_hd]
    have hrhs_al : aLengths (List.replicate α AlphaAB.a ++
        List.repeatWord ([AlphaAB.b] ++ List.replicate P AlphaAB.a) n ++ [AlphaAB.b] ++
        List.replicate β AlphaAB.a) =
        α :: (List.replicate n P ++ [β]) := by
      have hal_rep : ∀ (m first : ℕ),
          aLengths (List.replicate first AlphaAB.a ++
            List.repeatWord ([AlphaAB.b] ++ List.replicate P AlphaAB.a) m ++ [AlphaAB.b] ++
            List.replicate β AlphaAB.a) =
          first :: (List.replicate m P ++ [β]) := by
        intro m; induction m with
        | zero =>
          intro first
          simp only [List.repeatWord_zero, List.append_nil, List.replicate_zero]
          rw [List.append_assoc (List.replicate first AlphaAB.a), aLengths_replicate_a_append]
          have hβ := aLengths_replicate_a_append β []
          simp only [List.append_nil, aLengths] at hβ
          simp [aLengths, hβ]
        | succ m ihm =>
          intro first
          have hrw : List.replicate first AlphaAB.a ++
              List.repeatWord ([.b] ++ List.replicate P .a) (m + 1) ++ [.b] ++
              List.replicate β .a =
            List.replicate first .a ++ ([.b] ++
              (List.replicate P .a ++ List.repeatWord ([.b] ++ List.replicate P .a) m ++
                [.b] ++ List.replicate β .a)) := by
            rw [List.repeatWord_succ]; simp [List.append_assoc]
          rw [hrw, aLengths_replicate_a_append, List.singleton_append]
          dsimp only [aLengths]
          rw [ihm P, List.replicate_succ]
          simp
      exact hal_rep n α
    rw [← hrhs_al, joinBlocksA_aLengths]
  obtain ⟨α, β, hx₂_eq⟩ := hx₂_shape
  -- Now apply `exists_cut_in_interval` on `H_sp` (`Fintype.card H_sp.NT ≤ n`)!
  let H := (hlift_rlV sp hsp).choose
  have hH_card : Fintype.card H.NT ≤ n := (hlift_rlV sp hsp).choose_spec.1
  have hH_lang : H.language = sp.liftLang := (hlift_rlV sp hsp).choose_spec.2
  have hH_max : H.maxRuleLen ≤ M_rl := hM_rl_ge sp hsp
  have hx₂_H : H.Generates H.initial x₂ := by
    rw [← RightLinearGrammar.mem_language_iff, hH_lang]; exact hx₂
  have hcuts : ∀ k : Fin n, ∃ (B : H.NT) (uk vk : List AlphaAB),
      x₂ = uk ++ vk ∧ α + k.val * (P + 1) + 2 ≤ uk.length ∧
      uk.length ≤ α + k.val * (P + 1) + P ∧
      H.Reaches H.initial uk B ∧ H.Generates B vk := fun k ↦ by
    have hlen_gt : α + k.val * (P + 1) + 2 + H.maxRuleLen < x₂.length := by
      rw [hx₂_eq]
      simp only [List.length_append, List.length_replicate, List.length_repeatWord,
        List.length_singleton]
      have hk_le : (k.val + 1) * (1 + P) ≤ n * (1 + P) := Nat.mul_le_mul_right _ k.isLt
      rw [Nat.add_mul, Nat.one_mul] at hk_le
      have hcomm_k : k.val * (P + 1) = k.val * (1 + P) := by rw [Nat.add_comm P 1]
      omega
    obtain ⟨B, uk, vk, heq, hlo, hhi, hr, hg⟩ :=
      H.exists_cut_in_interval hx₂_H
        (a := α + k.val * (P + 1) + 2) (b := α + k.val * (P + 1) + 2 + H.maxRuleLen)
        (by omega) hlen_gt
    exact ⟨B, uk, vk, heq, hlo, by omega, hr, hg⟩
  choose Bp up vp hxp hlop hhip hreachp hgenp using hcuts
  let B : Fin (n + 1) → H.NT := fun i ↦
    if h0 : i.val = 0 then H.initial else Bp ⟨i.val - 1, by omega⟩
  obtain ⟨i, j, hne, hBij⟩ := Fintype.exists_ne_map_eq_of_card_lt B (by simp; omega)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm hBij.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_iff.mpr hne).symm)
  have hy₂_exists : ∃ y₂ ∈ sp.liftLang, ∃ m₀ m_last : ℕ, ∃ mid_y : List ℕ,
      1 ≤ mid_y.length + 1 ∧ mid_y.length + 1 ≤ n ∧
      (∀ r ∈ mid_y, 1 ≤ r) ∧ aLengths y₂ = [m₀] ++ mid_y ++ [m_last] := by
    have hj_pos : 0 < j.val := by omega
    let kj : Fin n := ⟨j.val - 1, by omega⟩
    have hBj : B j = Bp kj := by
      dsimp only [B]; exact dite_eq_right (by omega)
    obtain ⟨_, s_j, r_j, _, hrj_pos, _, hal_vj⟩ :=
      split_interior_block_L4 kj.isLt (hx₂_eq.symm.trans (hxp kj)) (hlop kj) (hhip kj)
    by_cases hi0 : i.val = 0
    · have hBi : B i = H.initial := by
        dsimp only [B]; exact dite_eq_left hi0
      have hy_gen : H.Generates H.initial (vp kj) := by
        rw [← hBi, hBij, hBj]; exact hgenp kj
      have hy_lift : vp kj ∈ sp.liftLang := by
        rw [← hH_lang, RightLinearGrammar.mem_language_iff]; exact hy_gen
      refine ⟨vp kj, hy_lift, r_j, β, List.replicate (n - 1 - kj.val) P,
        Nat.succ_pos _, by simp [kj]; omega,
        fun r hr ↦ (List.mem_replicate.mp hr).2 ▸ by omega, hal_vj⟩
    · let ki : Fin n := ⟨i.val - 1, by omega⟩
      have hBi : B i = Bp ki := by
        dsimp only [B]; exact dite_eq_right hi0
      obtain ⟨_, s_i, _, hsi_pos, _, hal_ui, _⟩ :=
        split_interior_block_L4 ki.isLt (hx₂_eq.symm.trans (hxp ki)) (hlop ki) (hhip ki)
      have hy_gen : H.Generates H.initial (up ki ++ vp kj) :=
        (hreachp ki).trans_generates (by rw [← hBi, hBij, hBj]; exact hgenp kj)
      have hy_lift : up ki ++ vp kj ∈ sp.liftLang := by
        rw [← hH_lang, RightLinearGrammar.mem_language_iff]; exact hy_gen
      obtain ⟨pre_u, lu_u, fv_v, post_v, hu_sp, hv_sp, huv_al⟩ := aLengths_append (up ki) (vp kj)
      have hpu : pre_u = [α] ++ List.replicate ki.val P ∧ lu_u = s_i := by
        have hc : pre_u ++ [lu_u] = ([α] ++ List.replicate ki.val P) ++ [s_i] :=
          hu_sp.symm.trans hal_ui
        exact ⟨List.append_inj_left' hc (by simp),
          by simpa using List.append_inj_right' hc (by simp)⟩
      rcases hpu with ⟨hpu1, hpu2⟩
      subst pre_u lu_u
      have hpv : fv_v = r_j ∧ post_v = List.replicate (n - 1 - kj.val) P ++ [β] := by
        have hc : fv_v :: post_v = r_j :: (List.replicate (n - 1 - kj.val) P ++ [β]) :=
          hv_sp.symm.trans hal_vj
        exact List.cons.inj hc
      rcases hpv with ⟨hpv1, hpv2⟩
      subst fv_v post_v
      let mid_y := List.replicate ki.val P ++ [s_i + r_j] ++ List.replicate (n - 1 - kj.val) P
      refine ⟨up ki ++ vp kj, hy_lift, α, β, mid_y, Nat.succ_pos _, ?_, ?_, ?_⟩
      · simp only [mid_y, List.length_append, List.length_replicate, List.length_singleton,
          ki, kj]; omega
      · intro r hr
        simp only [mid_y, List.mem_append, List.mem_replicate, List.mem_singleton] at hr
        rcases hr with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
      · simpa [mid_y, List.append_assoc] using huv_al
  obtain ⟨y₂, hy₂_lift, m₀, m_last, mid_y, hm_lo, hm_hi, hmid_pos, hy₂_al⟩ := hy₂_exists
  -- Embed `y₂` into `w_host ∈ langL4 n` and pump with `(u, v) = (a^p, a^p)` (`p ≥ 1`)!
  let m := mid_y.length + 1
  let ps_host : List ℕ := [m₀ + 1] ++ mid_y ++ [m_last + 1] ++ List.replicate (n - m) 1
  have hps_host_len : ps_host.length = n + 1 := by
    simp only [ps_host, List.length_append, List.length_singleton, List.length_replicate]
    omega
  have hps_host_pos : ∀ r ∈ ps_host, 1 ≤ r := by
    intro r hr
    simp only [ps_host, List.mem_append, List.mem_singleton, List.mem_replicate] at hr
    rcases hr with ((rfl | hmid) | rfl) | ⟨_, rfl⟩
    · omega
    · exact hmid_pos r hmid
    · omega
    · exact le_rfl
  let x₁' : List AlphaAB := [.a]
  let tail_blocks : List ℕ := List.replicate (n - m) 1 ++ ps_host
  have htail_ne : tail_blocks ≠ [] := by
    intro h; have := congrArg List.length h
    simp [tail_blocks, hps_host_len] at this
  let x₃_fix : List AlphaAB := [.a, .b] ++ joinBlocksA tail_blocks
  have hx₃_fix_al : aLengths x₃_fix = 1 :: tail_blocks := by
    simp only [x₃_fix, List.cons_append, List.nil_append, aLengths]
    rw [aLengths_joinBlocksA htail_ne]
  have hw_host_al : aLengths (x₁' ++ y₂ ++ x₃_fix) = ps_host ++ ps_host := by
    obtain ⟨pu1, lu1, fv2, pv2, h1, h2, h12⟩ := aLengths_append x₁' y₂
    have hx₁'_al : aLengths x₁' = [1] := rfl
    have hp1 : pu1 = [] ∧ lu1 = 1 := by
      have hc : pu1 ++ [lu1] = [] ++ [1] := h1.symm.trans hx₁'_al
      exact ⟨List.append_inj_left' hc (by simp), by simpa using List.append_inj_right' hc (by simp)⟩
    rcases hp1 with ⟨hp1_1, hp1_2⟩
    subst pu1 lu1
    simp only [List.singleton_append] at hy₂_al
    rw [hy₂_al] at h2
    obtain ⟨hfv2, hpv2⟩ := List.cons.inj h2
    subst fv2 pv2
    obtain ⟨pu2, lu2, fv3, pv3, h3, h4, h123⟩ := aLengths_append (x₁' ++ y₂) x₃_fix
    have hp2 : pu2 = (1 + m₀) :: mid_y ∧ lu2 = m_last := by
      have hc : pu2 ++ [lu2] = ((1 + m₀) :: mid_y) ++ [m_last] :=
        h3.symm.trans (by simpa [List.append_assoc] using h12)
      exact ⟨List.append_inj_left' hc (by simp), by simpa using List.append_inj_right' hc (by simp)⟩
    rcases hp2 with ⟨hp2_1, hp2_2⟩
    subst pu2 lu2
    rw [hx₃_fix_al] at h4
    obtain ⟨hfv3, hpv3⟩ := List.cons.inj h4
    subst fv3 pv3
    rw [h123]
    simp [ps_host, tail_blocks, Nat.add_comm 1 m₀, List.append_assoc]
  have hw_host_mem : x₁' ++ y₂ ++ x₃_fix ∈ G''.internalLanguage :=
    hG''.symm ▸ (mem_langL4_iff_aLengths _).mpr ⟨ps_host, hps_host_len, hps_host_pos, hw_host_al⟩
  have hctx_pp : (List.replicate p .a, List.replicate p .a) ∈ sp.contexts := by
    have hv_p : v = List.replicate p .a := by
      rw [hv_rep]; dsimp only [p, q] at hp_eq_q ⊢; rw [← hp_eq_q]
    have hu_p : u = List.replicate p .a := hu_rep
    rw [hu_p, hv_p] at huv
    exact huv
  have hw_bad_mem :
      x₁' ++ List.replicate p .a ++ y₂ ++ List.replicate p .a ++ x₃_fix ∈ langL4 n := by
    rw [← hG'']
    exact G''.step_mem_internalLanguage hw_host_mem
      ⟨sp, hsp, x₁', y₂, x₃_fix, (List.replicate p .a, List.replicate p .a),
        hctx_pp, rfl, hy₂_lift, rfl⟩
  obtain ⟨ps_bad, hbad_len, _, hbad_al⟩ := (mem_langL4_iff_aLengths _).mp hw_bad_mem
  obtain ⟨hlen_bad, hget_bad⟩ := aLengths_wrap_a x₁' y₂ x₃_fix p p
  have hx₁'_b : x₁'.count .b = 0 := rfl
  have hy₂_b : y₂.count .b = m := by
    have := length_aLengths y₂
    rw [hy₂_al] at this; simp at this; dsimp only [m]; omega
  -- Compare index `0` and index `n + 1` in `aLengths w_bad = ps_bad ++ ps_bad`!
  have h0_bad := hget_bad 0 (by rw [hw_host_al, List.length_append, hps_host_len]; omega)
  have hn1_bad := hget_bad (n + 1) (by rw [hw_host_al, List.length_append, hps_host_len]; omega)
  rw [hbad_al, hw_host_al, hx₁'_b, hy₂_b] at h0_bad hn1_bad
  have h0_eq : (ps_bad ++ ps_bad)[0]? = some (m₀ + 1 + p) := by
    have hm_ne : 0 ≠ m := by omega
    simpa [hm_ne, ps_host] using h0_bad
  have hn1_eq : (ps_bad ++ ps_bad)[n + 1]? = some (m₀ + 1) := by
    have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ m := by omega
    have hhost_n1 : (ps_host ++ ps_host)[n + 1]! = m₀ + 1 := by
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hps_host_len]), hps_host_len, Nat.sub_self]
      simp [ps_host]
    rw [hhost_n1] at hn1_bad
    simpa [h1, h2] using hn1_bad
  have hper_bad : (ps_bad ++ ps_bad)[0]? = (ps_bad ++ ps_bad)[n + 1]? := by
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      hbad_len, Nat.sub_self]
  have hcontra := Option.some.inj (h0_eq.symm.trans (hper_bad.trans hn1_eq))
  omega

/-- **Lemma 3.4 (`\label{ic-comp-l4}`, `ic-hier-comp-rev.tex` lines 855–860)**:
for every `n ≥ 1`, `langL4 n ∈ (cIC(COMM) ∩ cIC(ORD)) \ cIC(RL_n^V)` (and moreover
`langL4 n ∈ cIC(RL_{n+1}^V)`). -/
theorem ic_comp_l4 {n : ℕ} (hn : 1 ≤ n) :
    (cIC .comm).mem AlphaAB (langL4 n) ∧
    (cIC .ord).mem AlphaAB (langL4 n) ∧
    (cIC (.rlV (n + 1))).mem AlphaAB (langL4 n) ∧
    ¬ (cIC (.rlV n)).mem AlphaAB (langL4 n) := by
  obtain ⟨hc, ho, hv⟩ := langL4_mem_comm_ord_rlV_succ hn
  exact ⟨hc, ho, hv, langL4_notMem_cIC_rlV hn⟩

end Lemma34

end Papers.arxiv_2309_08724
