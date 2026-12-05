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

import Mathlib.Data.Fintype.Pi

/-!
# Witness Languages for Automaton-State-Bounded Selection: Lemmas 3.5 and 3.6

This module formalizes **Lemma 3.5 (`ic_comp_l6`)** and **Lemma 3.6 (`ic_comp_l7`)**
(`\label{ic-comp-l6}`, `ic-hier-comp-rev.tex` lines 893–942) of
`arXiv:2309.08724`:

* **Lemma 3.5 (`ic_comp_l6`)**: for every `n ≥ 2`, over `Fin n`,
  `L_n = {a_1 ⋯ a_n}^+ ∪ V_n^{n-1}` satisfies `L_n ∈ cIC(FIN) \ cIC(REG_n^Z)`.
* **Lemma 3.6 (`ic_comp_l7`)**: for every `n ≥ 2`, over `Fin n`,
  `L_n = V_n^{≤ n-1} ∪ ⋃_{k ≥ 1} V_n^{kn}` satisfies
  `L_n ∈ (cIC(COMM) ∩ cIC(REG_{n+1}^Z)) \ cIC(REG_n^Z)`.
-/

public section

open scoped Computability
open PaperLib

namespace Papers.arxiv_2309_08724

/-! ## Lemmas 3.5 & 3.6 (`\label{ic-comp-l6}` and `\label{ic-comp-l7}`) -/

section Lemmas35And36

private lemma finite_length_eq (α : Type*) [Finite α] (k : ℕ) :
    ({ w : List α | w.length = k } : Set (List α)).Finite := by
  cases nonempty_fintype α
  refine (Set.finite_univ.image (List.ofFn : (Fin k → α) → List α)).subset ?_
  intro w hw
  change w.length = k at hw
  subst hw
  exact ⟨fun i ↦ w[i], Set.mem_univ _, List.ofFn_getElem⟩

private lemma finite_length_le (α : Type*) [Finite α] (m : ℕ) :
    ({ w : List α | w.length ≤ m } : Set (List α)).Finite := by
  induction m with
  | zero =>
    refine (Set.finite_singleton ([] : List α)).subset ?_
    intro w hw
    change w.length ≤ 0 at hw
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  | succ m ih =>
    refine (ih.union (finite_length_eq α (m + 1))).subset ?_
    intro w hw
    change w.length ≤ m + 1 at hw
    exact Nat.of_le_succ hw

/-- Shared pumping obstruction for Lemmas 3.5 and 3.6: over `Fin n` (`n ≥ 2`), if `L` contains all
words of length `n - 1`, every word in `L` of length `≥ n` has length divisible by `n`, and `L`
contains arbitrarily long words, then `L ∉ cIC(REG_n^Z)`. -/
private lemma not_mem_cIC_regZ_of_mod_len {n : ℕ} (hn : 2 ≤ n) {L : Language (Fin n)}
    (hshort : ∀ w : List (Fin n), w.length = n - 1 → w ∈ L)
    (hdvd : ∀ w ∈ L, n ≤ w.length → n ∣ w.length)
    (hunb : ∀ K : ℕ, ∃ w ∈ L, K ≤ w.length) :
    ¬ (cIC (.regZ n)).mem (Fin n) L := by
  rintro ⟨G', hG'⟩
  obtain ⟨z, hzL, hz_len⟩ := hunb (max (G'.maxAxiomLen + 1) (n + G'.maxContextLen))
  have hz_mem : z ∈ G'.internalLanguage := hG'.symm ▸ hzL
  have hz_not_ax : z ∉ G'.axioms := fun hax ↦ by
    have := G'.length_le_maxAxiomLen hax
    have : G'.maxAxiomLen + 1 ≤ max (G'.maxAxiomLen + 1) (n + G'.maxContextLen) := le_max_left _ _
    omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hz_eq⟩ :=
    G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
  have huv_le : u.length + v.length ≤ G'.maxContextLen := G'.context_length_le_maxContextLen hsp huv
  have huv_pos : 1 ≤ u.length + v.length := by
    rcases sp.contexts_nonempty (u, v) huv with hu | hv
    · exact Nat.le_trans (List.length_pos_iff.mpr hu) (Nat.le_add_right _ _)
    · exact Nat.le_trans (List.length_pos_iff.mpr hv) (Nat.le_add_left _ _)
  have hlen_sum : z.length = (x₁ ++ x₂ ++ x₃).length + (u.length + v.length) := by
    rw [hz_eq]; simp only [List.length_append]; omega
  have hw'_ge_n : n ≤ (x₁ ++ x₂ ++ x₃).length := by
    have : n + G'.maxContextLen ≤ max (G'.maxAxiomLen + 1) (n + G'.maxContextLen) :=
      le_max_right _ _
    omega
  have hz_dvd : n ∣ z.length := hdvd z hzL (by omega)
  have hw'_dvd : n ∣ (x₁ ++ x₂ ++ x₃).length := hdvd _ (hG' ▸ hw'_mem) hw'_ge_n
  have huv_dvd : n ∣ u.length + v.length :=
    (Nat.dvd_add_right hw'_dvd).mp (hlen_sum ▸ hz_dvd)
  have huv_ge_n : n ≤ u.length + v.length := Nat.le_of_dvd (by omega) huv_dvd
  -- `sp.selLang ∈ regZ n` is nonempty (`hx₂`), so it contains a word `y` of length `< n`.
  obtain ⟨u_sel, hu_sel, _⟩ := hx₂
  obtain ⟨y, hy_sel, hy_lt⟩ := sp.sel_mem.exists_length_lt hu_sel
  let s := y.map Subtype.val
  have hs_lift : s ∈ sp.liftLang := ⟨y, hy_sel, rfl⟩
  have hs_le : s.length ≤ n - 1 := by simp [s]; omega
  let pad := List.replicate (n - 1 - s.length) (⟨0, by omega⟩ : Fin n)
  let w₀ := s ++ pad
  have hw₀_len : w₀.length = n - 1 := by simp [w₀, pad]; omega
  have hw₀_mem : w₀ ∈ G'.internalLanguage := hG'.symm ▸ hshort w₀ hw₀_len
  have hy_bad_mem : u ++ s ++ v ++ pad ∈ L := by
    rw [← hG']
    exact G'.step_mem_internalLanguage hw₀_mem
      ⟨sp, hsp, [], s, pad, (u, v), huv, by simp [w₀], hs_lift, by simp [List.append_assoc]⟩
  have hy_bad_len : (u ++ s ++ v ++ pad).length = (u.length + v.length) + (n - 1) := by
    have := hw₀_len
    simp only [w₀, List.length_append] at this ⊢
    omega
  have hy_bad_dvd : n ∣ (u.length + v.length) + (n - 1) :=
    hy_bad_len ▸ hdvd _ hy_bad_mem (by omega)
  have hdvd_n1 : n ∣ n - 1 := (Nat.dvd_add_right huv_dvd).mp hy_bad_dvd
  have hle_bad := Nat.le_of_dvd (by omega) hdvd_n1
  omega

/-- Witness language `L_n = {a_1 a_2 ⋯ a_n}^+ ∪ V_n^{n-1}` of Lemma 3.5 (`ic-hier-comp-rev.tex`,
line 909). -/
def langL6 (n : ℕ) : Language (Fin n) :=
  { w | (∃ k ≥ 1, w = List.repeatWord (List.finRange n) k) ∨ w.length = n - 1 }

private lemma finRange_split_in_repeatWord {n k : ℕ} (hn : 1 ≤ n) {x₁ x₃ : List (Fin n)}
    (heq : x₁ ++ List.finRange n ++ x₃ = List.repeatWord (List.finRange n) k) :
    x₁ ++ [] ++ List.finRange n ++ List.finRange n ++ x₃ =
      List.repeatWord (List.finRange n) (k + 1) := by
  -- Every index where `0 : Fin n` occurs in `repeatWord (finRange n) k` is a multiple of `n`!
  have hzero_at : ∀ (m idx : ℕ) (h : idx < (List.repeatWord (List.finRange n) m).length),
      (List.repeatWord (List.finRange n) m)[idx] = ⟨0, hn⟩ → n ∣ idx := by
    intro m; induction m with
    | zero => intro idx h; simp at h
    | succ m ihm =>
      intro idx h h0
      simp only [List.repeatWord_succ] at h h0
      by_cases hlt : idx < n
      · rw [List.getElem_append_left (by simpa using hlt)] at h0
        have hidx0 : idx = 0 := by simpa using congrArg Fin.val h0
        rw [hidx0]; exact Nat.dvd_zero n
      · rw [List.getElem_append_right (by simpa using hlt)] at h0
        have hd := ihm (idx - n) (by simp at h ⊢; omega) (by simpa using h0)
        obtain ⟨q, hq⟩ := hd
        exact ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
  have hx₁_dvd : n ∣ x₁.length := by
    have hlt : x₁.length < (List.repeatWord (List.finRange n) k).length := by
      rw [← heq]; simp; omega
    apply hzero_at k x₁.length hlt
    have hget := congrArg (fun l : List (Fin n) ↦ l[x₁.length]?) heq
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (by simp; omega)] at hget
    rw [List.getElem?_eq_getElem hlt] at hget
    have h0 : (List.finRange n)[0]? = some ⟨0, hn⟩ := by
      rw [List.getElem?_eq_getElem (by simp; omega)]; simp
    exact Option.some.inj (hget.symm.trans h0)
  obtain ⟨q, hq⟩ := hx₁_dvd
  have hk_ge : q + 1 ≤ k := by
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_finRange, List.length_repeatWord, hq] at hlen
    have : (q + 1) * n ≤ k * n := by rw [Nat.succ_mul, Nat.mul_comm q n]; omega
    exact Nat.le_of_mul_le_mul_right this hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
  have hrw : List.repeatWord (List.finRange n) (q + 1 + r) =
      List.repeatWord (List.finRange n) q ++ List.finRange n ++
        List.repeatWord (List.finRange n) r := by
    rw [List.repeatWord_add, List.repeatWord_succ']
  rw [hrw] at heq
  obtain ⟨hx₁_r, hx₃_eq⟩ := List.append_inj
    (show (x₁ ++ List.finRange n) ++ x₃ =
      (List.repeatWord (List.finRange n) q ++ List.finRange n) ++
        List.repeatWord (List.finRange n) r from by simpa [List.append_assoc] using heq)
    (by simp [List.length_repeatWord, hq, Nat.mul_comm])
  have hx₁_eq : x₁ = List.repeatWord (List.finRange n) q :=
    List.append_inj_left' hx₁_r rfl
  subst hx₁_eq hx₃_eq
  rw [show q + 1 + r + 1 = q + 2 + r from by omega, List.repeatWord_add,
    show q + 2 = q + 1 + 1 from rfl, List.repeatWord_succ', List.repeatWord_succ']
  simp [List.append_assoc]

/-- **Lemma 3.5 (`\label{ic-comp-l6}`, `ic-hier-comp-rev.tex` lines 907–913)**:
for every `n ≥ 2`, `langL6 n ∈ cIC(FIN) \ cIC(REG_n^Z)`. -/
theorem ic_comp_l6 {n : ℕ} (hn : 2 ≤ n) :
    (cIC .fin).mem (Fin n) (langL6 n) ∧
    ¬ (cIC (.regZ n)).mem (Fin n) (langL6 n) := by
  classical
  refine ⟨?_, ?_⟩
  · let w_n : List { x : Fin n // x ∈ (Finset.univ : Finset (Fin n)) } :=
      (List.finRange n).map fun x ↦ ⟨x, Finset.mem_univ x⟩
    let sp6 : SelectionPair (Fin n) .fin :=
      { subalphabet := Finset.univ
        selLang := {w_n}
        sel_mem := Set.finite_singleton w_n
        contexts := {([], List.finRange n)}
        contexts_nonempty := fun _ h ↦ by
          rw [Finset.mem_singleton] at h; subst h; right
          intro hemp; have := congrArg List.length hemp; simp at this; omega }
    let G : ContextualGrammar (Fin n) .fin :=
      { pairs := [sp6]
        axioms := insert (List.finRange n) (finite_length_eq (Fin n) (n - 1)).toFinset }
    refine ⟨G, ?_⟩
    apply le_antisymm
    · rintro z ⟨x, hx, hder⟩
      have hx_mem : x ∈ langL6 n := by
        rcases Finset.mem_insert.mp hx with rfl | hlen
        · exact Or.inl ⟨1, le_rfl, by simp⟩
        · exact Or.inr ((finite_length_eq (Fin n) (n - 1)).mem_toFinset.mp hlen)
      clear hx
      induction hder with
      | refl => exact hx_mem
      | @tail w y _ hstep ih =>
        obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩ := hstep
        simp only [G, List.mem_singleton] at hsp; subst hsp
        simp only [sp6, Finset.mem_singleton] at huv; subst huv
        obtain ⟨u, hu, rfl⟩ := hx₂
        change u = w_n at hu; subst hu
        have hw_n_map : w_n.map Subtype.val = List.finRange n := by
          simp [w_n, Function.comp_def]
        rw [hw_n_map] at ih ⊢
        rcases ih with ⟨k, hk, heq⟩ | hlen
        · exact Or.inl ⟨k + 1, by omega, finRange_split_in_repeatWord (by omega) heq⟩
        · simp only [List.length_append, List.length_finRange] at hlen; omega
    · rintro w (⟨k, hk, rfl⟩ | hlen)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk
        rw [Nat.add_comm 1 m]
        induction m with
        | zero =>
          rw [Nat.zero_add, List.repeatWord_one]
          exact G.axiom_mem_internalLanguage (Finset.mem_insert_self _ _)
        | succ m ihm =>
          refine G.step_mem_internalLanguage ihm ?_
          refine ⟨sp6, List.mem_singleton_self _, List.repeatWord (List.finRange n) m,
            List.finRange n, [], ([], List.finRange n), Finset.mem_singleton_self _,
            by rw [List.repeatWord_succ']; simp,
            ⟨w_n, rfl, by simp [w_n, Function.comp_def]⟩, ?_⟩
          rw [show m + 1 + 1 = (m + 1) + 1 from rfl, List.repeatWord_succ', List.repeatWord_succ']
          simp [List.append_assoc]
      · exact G.axiom_mem_internalLanguage (Finset.mem_insert_of_mem
          ((finite_length_eq (Fin n) (n - 1)).mem_toFinset.mpr hlen))
  · refine not_mem_cIC_regZ_of_mod_len hn (fun _ hw ↦ Or.inr hw) ?_ ?_
    · rintro w (⟨k, _, rfl⟩ | hlen) hw_ge
      · exact ⟨k, by simp [List.length_repeatWord, mul_comm]⟩
      · omega
    · intro K
      refine ⟨List.repeatWord (List.finRange n) (K + 1),
        Or.inl ⟨K + 1, by omega, rfl⟩, ?_⟩
      simp only [List.length_repeatWord, List.length_finRange]
      exact le_trans (by omega : K ≤ (K + 1) * 1) (Nat.mul_le_mul_left _ (by omega))

/-- Witness language `L_n = V_n^{≤ n-1} ∪ ⋃_{k ≥ 1} V_n^{kn}` of Lemma 3.6 (`ic-hier-comp-rev.tex`,
line 926). -/
def langL7 (n : ℕ) : Language (Fin n) :=
  { w | w.length ≤ n - 1 ∨ ∃ k ≥ 1, w.length = k * n }

/-- **Lemma 3.6 (`\label{ic-comp-l7}`, `ic-hier-comp-rev.tex` lines 924–930)**:
for every `n ≥ 2`, `langL7 n ∈ cIC(COMM) \ cIC(REG_n^Z)` (and moreover
`langL7 n ∈ cIC(REG_{n+1}^Z)`). -/
theorem ic_comp_l7 {n : ℕ} (hn : 2 ≤ n) :
    (cIC .comm).mem (Fin n) (langL7 n) ∧
    (cIC (.regZ (n + 1))).mem (Fin n) (langL7 n) ∧
    ¬ (cIC (.regZ n)).mem (Fin n) (langL7 n) := by
  classical
  let U : Finset (Fin n) := Finset.univ
  let ctxSet : Finset (List (Fin n) × List (Fin n)) :=
    (finite_length_eq (Fin n) n).toFinset.image fun w ↦ ([], w)
  have hctx_ne : ∀ uv ∈ ctxSet, uv.1 ≠ [] ∨ uv.2 ≠ [] := by
    intro uv huv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp huv
    right; intro hemp
    have hlen : w.length = n := (finite_length_eq (Fin n) n).mem_toFinset.mp hw
    subst hemp; simp at hlen; omega
  let axSet : Finset (List (Fin n)) :=
    (finite_length_le (Fin n) n).toFinset
  -- Selection language `S_comm = { u | u.length = n }`
  let S_comm : Language { x : Fin n // x ∈ U } := { u | u.length = n }
  have hS_comm_fin : (S_comm : Set _).Finite := finite_length_eq _ n
  have hS_comm_mem : LanguageFamily.comm.mem { x : Fin n // x ∈ U } S_comm :=
    ⟨(Language.HasRightLinearVarBound.of_finite hS_comm_fin).isRegular,
      fun x y hx hp ↦ by
        change y.length = n
        change x.length = n at hx
        rw [← hp.length_eq]; exact hx⟩
  -- Selection language `S_Z = { u | 1 ≤ u.length ∧ n ∣ u.length }` via `(n + 1)`-state DFA
  let M_Z : DFA { x : Fin n // x ∈ U } (Fin (n + 1)) :=
    { step := fun q _ ↦
        if _ : q.val = n then ⟨1, by omega⟩
        else ⟨q.val + 1, by have := q.isLt; omega⟩
      start := 0
      accept := {⟨n, Nat.lt_succ_self n⟩} }
  have hM_Z : ∀ u : List { x : Fin n // x ∈ U },
      u ∈ M_Z.accepts ↔ 1 ≤ u.length ∧ n ∣ u.length := by
    intro u
    rw [DFA.mem_accepts]
    have hev : ∀ v : List { x : Fin n // x ∈ U }, v ≠ [] →
        (M_Z.eval v).val = (v.length - 1) % n + 1 := by
      intro v; induction v using List.reverseRecOn with
      | nil => intro h; exact absurd rfl h
      | append_singleton v a ih =>
        intro _
        rw [DFA.eval_append_singleton]
        cases v with
        | nil =>
          dsimp only [M_Z, DFA.eval, DFA.evalFrom]
          split_ifs <;> simp
        | cons b v' =>
          have hv_ne : b :: v' ≠ [] := List.cons_ne_nil b v'
          have ihv := ih hv_ne
          have hv_pos : 1 ≤ (b :: v').length := by simp
          change (if _ : (M_Z.eval (b :: v')).val = n then (⟨1, _⟩ : Fin (n + 1))
            else ⟨(M_Z.eval (b :: v')).val + 1, _⟩).val =
            (((b :: v') ++ [a]).length - 1) % n + 1
          split_ifs with hqn
          · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
            have hmod : ((b :: v').length - 1) % n = n - 1 := by omega
            have hdvd_len : n ∣ (b :: v').length := by
              have h1 : (b :: v').length = ((b :: v').length - 1) + 1 := by omega
              rw [h1, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, hmod]
              have hnn : n - 1 + 1 = n := by omega
              rw [hnn, Nat.mod_self]
            obtain ⟨q, hq⟩ := hdvd_len
            rw [hq, Nat.mul_mod_right]
          · simp only [ihv, List.length_append, List.length_singleton, Nat.add_sub_cancel]
            have hlt : ((b :: v').length - 1) % n + 1 < n := by
              have := Nat.mod_lt ((b :: v').length - 1) (by omega : 0 < n)
              omega
            have h1 : (b :: v').length % n = ((b :: v').length - 1) % n + 1 := by
              conv_lhs => rw [show (b :: v').length = ((b :: v').length - 1) + 1 from by omega]
              rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
            omega
    cases u with
    | nil => simp [M_Z, DFA.eval, Fin.ext_iff]; omega
    | cons a u' =>
      change M_Z.eval (a :: u') = ⟨n, _⟩ ↔ _
      rw [Fin.ext_iff, hev (a :: u') (List.cons_ne_nil a u')]
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hpos : 1 ≤ u'.length + 1 := Nat.succ_pos _
      simp only [hpos, true_and]
      constructor
      · intro h
        have hm : u'.length % n = n - 1 := by omega
        rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, hm, show n - 1 + 1 = n from by omega,
          Nat.mod_self]
      · intro hdvd
        obtain ⟨k, hk⟩ := hdvd
        have hstep_mul : n * k = n * (k - 1) + n := by
          cases k with
          | zero => simp at hk
          | succ k' => simp [Nat.mul_succ]
        have hu' : u'.length = n * (k - 1) + (n - 1) := by omega
        rw [hu', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
  let sp_comm : SelectionPair (Fin n) .comm :=
    { subalphabet := U, selLang := S_comm, sel_mem := hS_comm_mem,
      contexts := ctxSet, contexts_nonempty := hctx_ne }
  let sp_Z : SelectionPair (Fin n) (.regZ (n + 1)) :=
    { subalphabet := U, selLang := M_Z.accepts,
      sel_mem := Language.hasDFAStateBound_iff.mpr
        ⟨Fin (n + 1), inferInstance, M_Z, by simp, rfl⟩,
      contexts := ctxSet, contexts_nonempty := hctx_ne }
  let G_comm : ContextualGrammar (Fin n) .comm := ⟨[sp_comm], axSet⟩
  let G_Z : ContextualGrammar (Fin n) (.regZ (n + 1)) := ⟨[sp_Z], axSet⟩
  -- Soundness of `G_Z`:
  have hZ_sound : G_Z.internalLanguage ≤ langL7 n := by
    rintro z ⟨x, hx, hder⟩
    have hx_mem : x ∈ langL7 n := by
      have hle : x.length ≤ n := (finite_length_le (Fin n) n).mem_toFinset.mp hx
      by_cases hlt : x.length ≤ n - 1
      · exact Or.inl hlt
      · exact Or.inr ⟨1, le_rfl, by omega⟩
    clear hx
    induction hder with
    | refl => exact hx_mem
    | @tail w y _ hstep ih =>
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, ⟨u, hu, rfl⟩, rfl⟩ := hstep
      simp only [G_Z, List.mem_singleton] at hsp; subst hsp
      obtain ⟨v_ctx, hv_ctx, rfl⟩ := Finset.mem_image.mp huv
      have hv_len : v_ctx.length = n := (finite_length_eq (Fin n) n).mem_toFinset.mp hv_ctx
      obtain ⟨hu_pos, hu_dvd⟩ := (hM_Z u).mp hu
      have hu_ge_n : n ≤ u.length := Nat.le_of_dvd hu_pos hu_dvd
      have hw_ge_n : n ≤ (x₁ ++ u.map Subtype.val ++ x₃).length := by simp; omega
      rcases ih with hshort | ⟨k, hk, hlen⟩
      · omega
      · right
        refine ⟨k + 1, by omega, ?_⟩
        simp only [List.length_append, List.length_nil, hv_len] at hlen ⊢
        rw [Nat.succ_mul]; omega
  -- Completeness of `G_comm`:
  have hcomm_complete : langL7 n ≤ G_comm.internalLanguage := by
    rintro w (hshort | ⟨k, hk, hlen⟩)
    · exact G_comm.axiom_mem_internalLanguage
        ((finite_length_le (Fin n) n).mem_toFinset.mpr (by change w.length ≤ n; omega))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      rw [Nat.add_comm 1 m] at hlen
      induction m generalizing w with
      | zero =>
        exact G_comm.axiom_mem_internalLanguage
          ((finite_length_le (Fin n) n).mem_toFinset.mpr
            (by change w.length ≤ n; simp at hlen; omega))
      | succ m ihm =>
        rw [Nat.succ_mul] at hlen
        let w' := w.take ((m + 1) * n)
        let v_ctx := w.drop ((m + 1) * n)
        have hw'_len : w'.length = (m + 1) * n := List.length_take_of_le (by omega)
        have hv_len : v_ctx.length = n := by simp [v_ctx, hlen]
        have hw'_mem := ihm hw'_len
        let x₁ := w'.take (m * n)
        let x₂ := w'.drop (m * n)
        have hx₂_len : x₂.length = n := by simp [x₂, hw'_len, Nat.succ_mul]
        refine G_comm.step_mem_internalLanguage hw'_mem ?_
        refine ⟨sp_comm, List.mem_singleton_self _, x₁, x₂, [], ([], v_ctx),
          Finset.mem_image.mpr ⟨v_ctx,
            (finite_length_eq (Fin n) n).mem_toFinset.mpr hv_len, rfl⟩,
          by simp [x₁, x₂, List.take_append_drop],
          ⟨x₂.map fun c ↦ ⟨c, Finset.mem_univ c⟩, by change _ = n; simp [hx₂_len],
            by simp [Function.comp_def]⟩, ?_⟩
        simp [x₁, x₂, w', v_ctx, List.take_append_drop]
  have hcomm_le_Z : G_comm.internalLanguage ≤ G_Z.internalLanguage := by
    rintro z ⟨x, hx, hder⟩
    refine ⟨x, hx, ?_⟩
    induction hder with
    | refl => exact .refl
    | tail _ hs ih =>
      refine ih.tail ?_
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, ⟨u, hu, rfl⟩, rfl⟩ := hs
      simp only [G_comm, List.mem_singleton] at hsp; subst hsp
      change u.length = n at hu
      exact ⟨sp_Z, List.mem_singleton_self _, x₁, u.map Subtype.val, x₃, uv, huv, rfl,
        ⟨u, (hM_Z u).mpr ⟨by omega, ⟨1, by omega⟩⟩, rfl⟩, rfl⟩
  have hG_comm_eq : G_comm.internalLanguage = langL7 n :=
    le_antisymm (hcomm_le_Z.trans hZ_sound) hcomm_complete
  have hG_Z_eq : G_Z.internalLanguage = langL7 n :=
    le_antisymm hZ_sound (hcomm_complete.trans hcomm_le_Z)
  refine ⟨⟨G_comm, hG_comm_eq⟩, ⟨G_Z, hG_Z_eq⟩, ?_⟩
  refine not_mem_cIC_regZ_of_mod_len hn (fun _ hw ↦ Or.inl (le_of_eq hw)) ?_ ?_
  · rintro w (hshort | ⟨k, _, hlen⟩) hw_ge
    · omega
    · exact ⟨k, by rw [hlen, mul_comm]⟩
  · intro K
    refine ⟨List.replicate ((K + 1) * n) ⟨0, by omega⟩,
      Or.inr ⟨K + 1, by omega, by simp⟩, ?_⟩
    simp only [List.length_replicate]
    exact le_trans (by omega : K ≤ (K + 1) * 1) (Nat.mul_le_mul_left _ (by omega))

end Lemmas35And36

end Papers.arxiv_2309_08724
