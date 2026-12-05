module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Boigelot, Pascal Fontaine, Baptiste
   Vergain, "First-Order Quantification over Automata", arXiv:2306.04210,
   https://arxiv.org/abs/2306.04210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04210.Automata
public import Papers.arxiv_2306_04210.Logic
public import Papers.arxiv_2306_04210.Construction
import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Semantics.LTS.Execution
import Cslib.Foundations.Semantics.LTS.HasTau
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Correctness Proofs (Section 4.6: Repaired Theorem 1, Theorem 2, and Language Equality)

This module formalizes Section 4.6 (`main.tex:901-1119`) of Boigelot, Fontaine, and Vergain
(`arXiv:2306.04210`).

As shown by the explicit finite `ε`-free counterexample in `Counterexample.lean`, the paper's
literal Theorem 1 fails for the literal construction `universalAutomaton` because `langU` is not
closed under concatenation and the union over target cycle states `r ∈ Q` sits inside the widget
`ω`-power. Moving the choice of cycle-state assignment `f : Q → Q` outside the widget `ω`-power
(`repairedUniversalAutomaton`) yields a sound, direct finite-state universal quantification
construction satisfying both directions and exact language equality.

## Main results

* `Papers.arxiv_2306_04210.theorem_one_repaired`: soundness of `repairedUniversalAutomaton` for
  all accepted words (and `theorem_one_repaired_ultimatelyPeriodic` for ultimately periodic words).
* `Papers.arxiv_2306_04210.theorem_two_repaired`: completeness of `repairedUniversalAutomaton`
  for ultimately periodic words under the standing valid-encoding assumption `AtMostOneOnTape A i`.
* `Papers.arxiv_2306_04210.theorem_two_literal`: completeness of the paper's literal
  `universalAutomaton` (Theorem 2, `main.tex:1002-1013`), obtained as a direct corollary.
* `Papers.arxiv_2306_04210.repairedUniversalAutomaton_language_eq`: full language equality
  `L(A''_repaired) = L_{∀ x_i φ}` for every finite-state Büchi `ε`-automaton `A` accepting `L_φ`.
-/

public section

namespace Papers.arxiv_2306_04210

open Cslib Cslib.Automata Cslib.ωSequence Filter Set
open scoped Cslib.LTS Computability

section ListAndCycleHelpers

private lemma length_reduceOption_le' {α : Type*} (l : List (Option α)) :
    l.reduceOption.length ≤ l.length := by
  simpa [List.reduceOption] using List.length_filterMap_le id l

private lemma length_replicate_flatten {α : Type*} (p : ℕ) (u : List α) :
    (List.replicate p u).flatten.length = p * u.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]

private lemma replicate_flatten_ne_nil {α : Type*} {p : ℕ} {u : List α} (hp : 0 < p)
    (hu : u ≠ []) : (List.replicate p u).flatten ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [length_replicate_flatten, List.length_nil] at hlen
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
  exact Nat.ne_of_gt (Nat.mul_pos hp hu_pos) hlen

private lemma replicate_add_flatten {α : Type*} (a b : ℕ) (u : List α) :
    (List.replicate (a + b) u).flatten =
      (List.replicate a u).flatten ++ (List.replicate b u).flatten := by
  rw [List.replicate_add, List.flatten_append]

private lemma getElem_replicate_flatten {α : Type*} (u : List α) (hu_pos : 0 < u.length)
    (q k : ℕ) (hk : k < (List.replicate q u).flatten.length) :
    (List.replicate q u).flatten[k] = u[k % u.length]'(Nat.mod_lt k hu_pos) := by
  induction q generalizing k with
  | zero => simp at hk
  | succ q ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hk ⊢
    by_cases hku : k < u.length
    · rw [List.getElem_append_left hku]
      congr 1
      exact (Nat.mod_eq_of_lt hku).symm
    · push Not at hku
      rw [List.getElem_append_right hku]
      have hk' : k - u.length < (List.replicate q u).flatten.length := by
        simp only [List.length_append] at hk
        omega
      rw [ih (k - u.length) hk']
      congr 1
      have hsub : k - u.length + u.length = k := Nat.sub_add_cancel hku
      conv_rhs => rw [← hsub, Nat.add_mod_right]

private lemma extract_omegaRepeat_block {α : Type*} (u : List α) (hu : u ≠ []) (a b : ℕ)
    (_hab : a ≤ b) :
    (omegaRepeat u hu).extract (a * u.length) (b * u.length) =
      (List.replicate (b - a) u).flatten := by
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
  have hlen : (List.replicate (b - a) u).flatten.length = (b - a) * u.length :=
    length_replicate_flatten (b - a) u
  apply List.ext_getElem
  · rw [length_extract, hlen, Nat.sub_mul]
  · intro j hj1 hj2
    have hj1' : j < b * u.length - a * u.length := by rwa [length_extract] at hj1
    rw [get_extract hj1', omegaRepeat_get, getElem_replicate_flatten u hu_pos (b - a) j hj2]
    congr 1
    rw [Nat.add_comm (a * u.length) j, Nat.add_mul_mod_self_right]

private lemma pairLang_append {State Symbol : Type*} {M : εBuchi State Symbol}
    {q₁ q₂ q₃ : State} {u v : List Symbol}
    (h₁ : u ∈ M.pairLang q₁ q₂) (h₂ : v ∈ M.pairLang q₂ q₃) :
    u ++ v ∈ M.pairLang q₁ q₃ := by
  obtain ⟨ν₁, rfl, hm₁⟩ := (M.mem_pairLang_iff q₁ q₂ u).mp h₁
  obtain ⟨ν₂, rfl, hm₂⟩ := (M.mem_pairLang_iff q₂ q₃ v).mp h₂
  exact (M.mem_pairLang_iff q₁ q₃ _).mpr
    ⟨ν₁ ++ ν₂, List.reduceOption_append ν₁ ν₂, hm₁.comp _ hm₂⟩

private lemma pairLang_replicate {State Symbol : Type*} {M : εBuchi State Symbol}
    {q : State} {u : List Symbol} (h : u ∈ M.pairLang q q) (p : ℕ) :
    (List.replicate p u).flatten ∈ M.pairLang q q := by
  induction p with
  | zero =>
    exact (M.mem_pairLang_iff q q []).mpr ⟨[], rfl, .refl⟩
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact pairLang_append h ih

private lemma pairProjLang_append {Q : Type*} {k l : ℕ}
    {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q₁ q₂ q₃ : Q} {u v : List (TapeSymbol k l)}
    (h₁ : u ∈ pairProjLang A i q₁ q₂) (h₂ : v ∈ pairProjLang A i q₂ q₃) :
    u ++ v ∈ pairProjLang A i q₁ q₃ := by
  obtain ⟨ν₁, hm₁, rfl⟩ := (mem_pairProjLang_iff A i q₁ q₂ u).mp h₁
  obtain ⟨ν₂, hm₂, rfl⟩ := (mem_pairProjLang_iff A i q₂ q₃ v).mp h₂
  refine (mem_pairProjLang_iff A i q₁ q₃ _).mpr ⟨ν₁ ++ ν₂, hm₁.comp _ hm₂, ?_⟩
  rw [List.reduceOption_append, List.map_append]

private lemma pairProjLang_replicate {Q : Type*} {k l : ℕ}
    {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q : Q} {u : List (TapeSymbol k l)} (h : u ∈ pairProjLang A i q q) (p : ℕ) :
    (List.replicate p u).flatten ∈ pairProjLang A i q q := by
  induction p with
  | zero =>
    exact (mem_pairProjLang_iff A i q q []).mpr ⟨[], .refl, rfl⟩
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact pairProjLang_append h ih

private lemma cycleLang_append {Q : Type*} {k l : ℕ}
    {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q : Q} {u v : List (TapeSymbol k l)}
    (h₁ : u ∈ cycleLang A i q) (h₂ : v ∈ cycleLang A i q) :
    u ++ v ∈ cycleLang A i q := by
  obtain ⟨hne₁, qF, hqF, ν₁, ν₂, hm₁, hm₂, rfl⟩ := (mem_cycleLang_iff A i q u).mp h₁
  obtain ⟨_, _, _, μ₁, μ₂, hn₁, hn₂, rfl⟩ := (mem_cycleLang_iff A i q v).mp h₂
  refine (mem_cycleLang_iff A i q _).mpr
    ⟨by simp [hne₁], qF, hqF, ν₁, ν₂ ++ (μ₁ ++ μ₂), hm₁, hm₂.comp _ (hn₁.comp _ hn₂), ?_⟩
  simp [List.reduceOption_append, List.map_append, List.append_assoc]

private lemma cycleLang_replicate {Q : Type*} {k l : ℕ}
    {A : εBuchi Q (TapeSymbol (k + 1) l)} {i : Fin (k + 1)}
    {q : Q} {u : List (TapeSymbol k l)} (h : u ∈ cycleLang A i q) {p : ℕ} (hp : 0 < p) :
    (List.replicate p u).flatten ∈ cycleLang A i q := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  clear hp
  induction p' with
  | zero => simpa using h
  | succ p' ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact cycleLang_append h ih

/-- Flattening a sequence of paired lists equals flattening the concatenated pairs. -/
private lemma flatten_pair_blocks {α : Type*} [Inhabited α] (a b : ℕ → List α)
    (ha : ∀ r, 0 < (a r).length) (hb : ∀ r, 0 < (b r).length) :
    (ωSequence.mk fun m ↦ if m % 2 = 0 then a (m / 2) else b (m / 2)).flatten =
      (ωSequence.mk fun r ↦ a r ++ b r).flatten := by
  let S₁ : ωSequence (List α) := ωSequence.mk fun m ↦ if m % 2 = 0 then a (m / 2) else b (m / 2)
  let S₂ : ωSequence (List α) := ωSequence.mk fun r ↦ a r ++ b r
  have hpos₁ : ∀ m, 0 < (S₁ m).length := fun m ↦ by
    dsimp [S₁]
    split_ifs
    · exact ha (m / 2)
    · exact hb (m / 2)
  have hpos₂ : ∀ r, 0 < (S₂ r).length := fun r ↦ by
    dsimp [S₂]
    rw [List.length_append]
    have := ha r
    omega
  have hcum_even : ∀ r, S₁.cumLen (2 * r) = S₂.cumLen r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, cumLen_succ, cumLen_succ, cumLen_succ, ih]
      have h1 : S₁ (2 * r) = a r := by
        change (if (2 * r) % 2 = 0 then a ((2 * r) / 2) else b ((2 * r) / 2)) = a r
        simp
      have h2 : S₁ (2 * r + 1) = b r := by
        change (if (2 * r + 1) % 2 = 0 then a ((2 * r + 1) / 2) else b ((2 * r + 1) / 2)) = b r
        have hmod : (2 * r + 1) % 2 = 1 := by omega
        have hdiv : (2 * r + 1) / 2 = r := by omega
        simp [hmod, hdiv]
      rw [h1, h2]
      dsimp [S₂]
      rw [List.length_append, Nat.add_assoc]
  ext n
  let r := Nat.segment S₂.cumLen n
  have hlo : S₂.cumLen r ≤ n :=
    Nat.segment_lower_bound (cumLen_strictMono hpos₂) cumLen_zero n
  have hhi : n < S₂.cumLen (r + 1) :=
    Nat.segment_upper_bound (cumLen_strictMono hpos₂) cumLen_zero n
  rw [cumLen_succ] at hhi
  have hsub : S₂.cumLen r + (n - S₂.cumLen r) = n := Nat.add_sub_cancel' hlo
  have hlt_ab : n - S₂.cumLen r < (a r ++ b r).length := by
    change n - S₂.cumLen r < (S₂ r).length
    omega
  have hrhs : S₂.flatten n = (a r ++ b r)[n - S₂.cumLen r]'hlt_ab := by
    conv_lhs => rw [← hsub]
    exact flatten_get_add S₂ hlt_ab hpos₂
  rw [hrhs]
  by_cases hlt_a : n - S₂.cumLen r < (a r).length
  · rw [List.getElem_append_left hlt_a]
    have h1 : S₁ (2 * r) = a r := by
      change (if (2 * r) % 2 = 0 then a ((2 * r) / 2) else b ((2 * r) / 2)) = a r
      simp
    have hlt₁ : n - S₂.cumLen r < (S₁ (2 * r)).length := by rw [h1]; exact hlt_a
    have hsub₁ : S₁.cumLen (2 * r) + (n - S₂.cumLen r) = n := by rw [hcum_even r]; exact hsub
    have hlhs : S₁.flatten n = (S₁ (2 * r))[n - S₂.cumLen r]'hlt₁ := by
      conv_lhs => rw [← hsub₁]
      exact flatten_get_add S₁ hlt₁ hpos₁
    rw [hlhs]
    simp [h1]
  · push Not at hlt_a
    rw [List.getElem_append_right hlt_a]
    have h1 : S₁ (2 * r) = a r := by
      change (if (2 * r) % 2 = 0 then a ((2 * r) / 2) else b ((2 * r) / 2)) = a r
      simp
    have h2 : S₁ (2 * r + 1) = b r := by
      change (if (2 * r + 1) % 2 = 0 then a ((2 * r + 1) / 2) else b ((2 * r + 1) / 2)) = b r
      have hmod : (2 * r + 1) % 2 = 1 := by omega
      have hdiv : (2 * r + 1) / 2 = r := by omega
      simp [hmod, hdiv]
    have hcum_odd : S₁.cumLen (2 * r + 1) = S₂.cumLen r + (a r).length := by
      rw [cumLen_succ, hcum_even r, h1]
    have hlt_b : n - S₂.cumLen r - (a r).length < (b r).length := by
      rw [List.length_append] at hlt_ab
      omega
    have hlt₁ : n - S₂.cumLen r - (a r).length < (S₁ (2 * r + 1)).length := by
      rw [h2]; exact hlt_b
    have hsub₂ : S₁.cumLen (2 * r + 1) + (n - S₂.cumLen r - (a r).length) = n := by
      rw [hcum_odd]
      omega
    have hlhs : S₁.flatten n = (S₁ (2 * r + 1))[n - S₂.cumLen r - (a r).length]'hlt₁ := by
      conv_lhs => rw [← hsub₂]
      exact flatten_get_add S₁ hlt₁ hpos₁
    rw [hlhs]
    simp [h2]

/-- Building an accepting run of `A` from a sequence of accepting cycles `r_st →* qF k →* r_st`
whose projected words are nonempty `us k`. -/
private lemma exists_acceptingRunFrom_of_cycles {Q : Type*} {k l : ℕ}
    (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (r_st : Q)
    (us : ωSequence (List (TapeSymbol k l))) (hcyc : ∀ m, us m ∈ cycleLang A i r_st) :
    ∃ w : ωSequence (TapeSymbol (k + 1) l),
      w.map (projectFO i) = us.flatten ∧ w ∈ A.languageFrom r_st := by
  have h_ex : ∀ m, ∃ (qF : Q) (ν₁ ν₂ : List (Option (TapeSymbol (k + 1) l))),
      qF ∈ A.accept ∧ A.MTr r_st ν₁ qF ∧ A.MTr qF ν₂ r_st ∧
      (ν₁ ++ ν₂).reduceOption.map (projectFO i) = us m ∧ us m ≠ [] := by
    intro m
    obtain ⟨hne, qF, hqF, ν₁, ν₂, hm₁, hm₂, hred⟩ := (mem_cycleLang_iff A i r_st (us m)).mp (hcyc m)
    exact ⟨qF, ν₁, ν₂, hqF, hm₁, hm₂, hred, hne⟩
  choose qF ν₁ ν₂ hqF hm₁ hm₂ hred hus_ne using h_ex
  let νSeq : ωSequence (List (Option (TapeSymbol (k + 1) l))) := ωSequence.mk fun m ↦ ν₁ m ++ ν₂ m
  let wSeq : ωSequence (List (TapeSymbol (k + 1) l)) := ωSequence.mk fun m ↦ (νSeq m).reduceOption
  have hwSeq_ne : ∀ m, wSeq m ≠ [] := fun m h ↦ by
    have := hred m
    change (wSeq m).map (projectFO i) = us m at this
    rw [h, List.map_nil] at this
    exact hus_ne m this.symm
  have hνSeq_pos : ∀ m, 0 < (νSeq m).length := fun m ↦ by
    have h1 : 0 < (wSeq m).length := List.length_pos_iff.mpr (hwSeq_ne m)
    have h2 : (wSeq m).length ≤ (νSeq m).length := length_reduceOption_le' (νSeq m)
    omega
  have hproj_flat : wSeq.flatten.map (projectFO i) = us.flatten := by
    have hpos_w : ∀ m, 0 < (wSeq m).length := fun m ↦ List.length_pos_iff.mpr (hwSeq_ne m)
    have hpos_u : ∀ m, 0 < (us m).length := fun m ↦ List.length_pos_iff.mpr (hus_ne m)
    have hlen_eq : ∀ m, (wSeq m).length = (us m).length := fun m ↦ by
      have := congrArg List.length (hred m)
      simpa [wSeq, νSeq] using this
    have hcum_eq : ∀ m, wSeq.cumLen m = us.cumLen m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => simp [cumLen_succ, ih, hlen_eq m]
    apply ωSequence.ext
    intro n
    let m := Nat.segment us.cumLen n
    have hlo : us.cumLen m ≤ n :=
      Nat.segment_lower_bound (cumLen_strictMono hpos_u) cumLen_zero n
    have hhi : n < us.cumLen (m + 1) :=
      Nat.segment_upper_bound (cumLen_strictMono hpos_u) cumLen_zero n
    rw [cumLen_succ] at hhi
    have hsub : us.cumLen m + (n - us.cumLen m) = n := Nat.add_sub_cancel' hlo
    have hlt_u : n - us.cumLen m < (us m).length := by omega
    have hlt_w : n - us.cumLen m < (wSeq m).length := by rw [hlen_eq m]; exact hlt_u
    have hu_n : us.flatten n = (us m)[n - us.cumLen m]'hlt_u := by
      conv_lhs => rw [← hsub]
      exact flatten_get_add us hlt_u hpos_u
    have hsub_w : wSeq.cumLen m + (n - us.cumLen m) = n := by rw [hcum_eq m]; exact hsub
    have hw_n : wSeq.flatten n = (wSeq m)[n - us.cumLen m]'hlt_w := by
      conv_lhs => rw [← hsub_w]
      exact flatten_get_add wSeq hlt_w hpos_w
    simp only [get_map, hw_n, hu_n]
    have hm_eq := hred m
    change (wSeq m).map (projectFO i) = us m at hm_eq
    have hget := congrArg (fun l ↦ l[n - us.cumLen m]?) hm_eq
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt_w, List.getElem?_eq_getElem hlt_u] at hget
    exact Option.some.inj hget
  refine ⟨wSeq.flatten, hproj_flat, ?_⟩
  rw [εBuchi.mem_languageFrom_iff]
  by_cases hr_acc : r_st ∈ A.accept
  · obtain ⟨ss, hω, hcum⟩ :=
      LTS.OmegaExecution.flatten_mTr (lts := A.toLTS) (ts := ωSequence.const r_st) (μls := νSeq)
        (fun m ↦ (hm₁ m).comp _ (hm₂ m)) hνSeq_pos
    refine ⟨ss, νSeq.flatten, ⟨hcum 0, hω, readsWord_flatten (fun _ ↦ rfl) hwSeq_ne⟩, ?_⟩
    rw [frequently_iff_strictMono]
    exact ⟨νSeq.cumLen, cumLen_strictMono hνSeq_pos, fun m ↦ by rw [hcum m]; exact hr_acc⟩
  · have hν₁_pos : ∀ m, 0 < (ν₁ m).length := fun m ↦ by
      by_contra h
      have h0 : ν₁ m = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hm := hm₁ m
      rw [h0] at hm
      exact hr_acc (hm.nil_eq _ ▸ hqF m)
    have hν₂_pos : ∀ m, 0 < (ν₂ m).length := fun m ↦ by
      by_contra h
      have h0 : ν₂ m = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hm := hm₂ m
      rw [h0] at hm
      exact hr_acc ((hm.nil_eq _).symm ▸ hqF m)
    let ts : ωSequence Q := ωSequence.mk fun m ↦ if m % 2 = 0 then r_st else qF (m / 2)
    let blocks : ωSequence (List (Option (TapeSymbol (k + 1) l))) :=
      ωSequence.mk fun m ↦ if m % 2 = 0 then ν₁ (m / 2) else ν₂ (m / 2)
    have hblocks_pos : ∀ m, 0 < (blocks m).length := fun m ↦ by
      dsimp [blocks]
      split_ifs
      · exact hν₁_pos (m / 2)
      · exact hν₂_pos (m / 2)
    have hblocks_mtr : ∀ m, A.MTr (ts m) (blocks m) (ts (m + 1)) := fun m ↦ by
      dsimp [ts, blocks]
      by_cases heven : m % 2 = 0
      · have hodd : (m + 1) % 2 ≠ 0 := by omega
        have hdiv : (m + 1) / 2 = m / 2 := by omega
        simp only [heven, hodd, ↓reduceIte, hdiv]
        exact hm₁ (m / 2)
      · have heven' : (m + 1) % 2 = 0 := by omega
        simp only [heven, heven', ↓reduceIte]
        exact hm₂ (m / 2)
    obtain ⟨ss, hω, hcum⟩ :=
      LTS.OmegaExecution.flatten_mTr (lts := A.toLTS) (ts := ts) (μls := blocks)
        hblocks_mtr hblocks_pos
    have hflat_eq : blocks.flatten = νSeq.flatten :=
      flatten_pair_blocks ν₁ ν₂ hν₁_pos hν₂_pos
    refine ⟨ss, blocks.flatten, ⟨by simpa [ts] using hcum 0, hω, ?_⟩, ?_⟩
    · rw [hflat_eq]
      exact readsWord_flatten (fun _ ↦ rfl) hwSeq_ne
    · rw [frequently_iff_strictMono]
      refine ⟨fun r ↦ blocks.cumLen (2 * r + 1), ?_, fun r ↦ ?_⟩
      · exact (cumLen_strictMono hblocks_pos).comp (fun a b hab ↦ by omega)
      · rw [hcum (2 * r + 1)]
        change (if (2 * r + 1) % 2 = 0 then r_st else qF ((2 * r + 1) / 2)) ∈ A.accept
        have hdiv : (2 * r + 1) / 2 = r := by omega
        simp [hdiv, hqF r]

/-- Taking the first `m` blocks of `us` and appending `us.drop m` recovers `us.flatten`. -/
private lemma take_flatten_append_drop_flatten {α : Type*} [Inhabited α]
    (us : ωSequence (List α)) (hne : ∀ r, us r ≠ []) (m : ℕ) :
    (us.take m).flatten ++ω (us.drop m).flatten = us.flatten := by
  have hpos : ∀ r, 0 < (us r).length := fun r ↦ List.length_pos_iff.mpr (hne r)
  have htake_len_all : ∀ k, (us.take k).flatten.length = us.cumLen k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [take_succ', List.flatten_append, List.flatten_singleton, List.length_append, ih,
        cumLen_succ]
  have htake_len : (us.take m).flatten.length = us.cumLen m := htake_len_all m
  have hpos_drop : ∀ r, 0 < ((us.drop m) r).length := fun r ↦ by
    rw [get_drop]; exact hpos (m + r)
  have hcum_drop : ∀ r, (us.drop m).cumLen r + us.cumLen m = us.cumLen (m + r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [cumLen_succ, show m + (r + 1) = (m + r) + 1 by omega, cumLen_succ]
      simp only [get_drop]
      omega
  ext n
  by_cases hn : n < us.cumLen m
  · rw [get_append_left _ _ _ (by rw [htake_len]; exact hn)]
    let r := Nat.segment us.cumLen n
    have hlo : us.cumLen r ≤ n := Nat.segment_lower_bound (cumLen_strictMono hpos) cumLen_zero n
    have hhi : n < us.cumLen (r + 1) :=
      Nat.segment_upper_bound (cumLen_strictMono hpos) cumLen_zero n
    have hr_lt : r < m := by
      by_contra hge
      push Not at hge
      have hle : us.cumLen m ≤ us.cumLen r := (cumLen_strictMono hpos).monotone hge
      omega
    rw [cumLen_succ] at hhi
    have hsub : us.cumLen r + (n - us.cumLen r) = n := Nat.add_sub_cancel' hlo
    have hlt_r : n - us.cumLen r < (us r).length := by omega
    have hrhs : us.flatten n = (us r)[n - us.cumLen r]'hlt_r := by
      conv_lhs => rw [← hsub]
      exact flatten_get_add us hlt_r hpos
    rw [hrhs]
    have hsplit : us.take m = us.take r ++ us r :: (us.extract (r + 1) m) := by
      have h1 : m = (r + 1) + (m - (r + 1)) := by omega
      conv_lhs => rw [h1, take_add]
      rw [take_succ', List.append_assoc]
      rfl
    have htake_r_len : (us.take r).flatten.length = us.cumLen r := htake_len_all r
    have htake_eq : ((us.take m).flatten)[n]'(by rw [htake_len]; exact hn) =
        ((us.take r).flatten ++ (us r ++ (us.extract (r + 1) m).flatten))[n]'(by
          rw [← List.flatten_cons, ← List.flatten_append, ← hsplit, htake_len]; exact hn) := by
      congr 1
      rw [hsplit, List.flatten_append, List.flatten_cons]
    have hle_take : (us.take r).flatten.length ≤ n := by rw [htake_r_len]; exact hlo
    rw [htake_eq, List.getElem_append_right hle_take]
    have hsub_eq : n - (us.take r).flatten.length = n - us.cumLen r := by rw [htake_r_len]
    simp only [hsub_eq]
    exact List.getElem_append_left hlt_r
  · push Not at hn
    rw [get_append_right' (by rw [htake_len]; exact hn), htake_len]
    let d := n - us.cumLen m
    let r := Nat.segment (us.drop m).cumLen d
    have hlo : (us.drop m).cumLen r ≤ d :=
      Nat.segment_lower_bound (cumLen_strictMono hpos_drop) cumLen_zero d
    have hhi : d < (us.drop m).cumLen (r + 1) :=
      Nat.segment_upper_bound (cumLen_strictMono hpos_drop) cumLen_zero d
    rw [cumLen_succ] at hhi
    have hsub_d : (us.drop m).cumLen r + (d - (us.drop m).cumLen r) = d := Nat.add_sub_cancel' hlo
    have hlt_r : d - (us.drop m).cumLen r < ((us.drop m) r).length := by omega
    have hlhs : (us.drop m).flatten d = ((us.drop m) r)[d - (us.drop m).cumLen r]'hlt_r := by
      conv_lhs => rw [← hsub_d]
      exact flatten_get_add (us.drop m) hlt_r hpos_drop
    have hsub_n : us.cumLen (m + r) + (d - (us.drop m).cumLen r) = n := by
      rw [← hcum_drop r]
      omega
    have hlt_mr : d - (us.drop m).cumLen r < (us (m + r)).length := by
      simpa [get_drop] using hlt_r
    have hrhs : us.flatten n = (us (m + r))[d - (us.drop m).cumLen r]'hlt_mr := by
      conv_lhs => rw [← hsub_n]
      exact flatten_get_add us hlt_mr hpos
    rw [hlhs, hrhs]
    simp [get_drop]

end ListAndCycleHelpers

section RepairedTheoremOne

variable {Q : Type*} {k l : ℕ}

/-- Repaired Theorem 1 (general form, valid for every accepted word `w''`, not only ultimately
periodic ones): for any finite-state `A`, every word `w'' ∈ L(A''_repaired)` and every `n : ℕ`,
`A` has an accepting run reading a word `w` with `Π_{≠ i}(w) = w''` and `(w n).1 i = true`. -/
theorem theorem_one_repaired [Finite Q] (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (w'' : ωSequence (TapeSymbol k l))
    (hw'' : w'' ∈ (repairedUniversalAutomaton A i).language) (n : ℕ) :
    HasRunAt A i n w'' := by
  rw [mem_repairedUniversalAutomaton_language_iff] at hw''
  rcases hw'' with ⟨q', _, f, q'₀, hq'₀, u₁, hu₁, w₂, hw₂, rfl⟩
  obtain ⟨us, rfl, hus⟩ := ωLanguage.mem_omegaPow.mp hw₂
  have hus_ne : ∀ r, us r ≠ [] := fun r ↦ (hus r).2
  have hus_mem : ∀ r, us r ∈ repairedLangU' A i q' f := fun r ↦ (hus r).1
  -- Compose `q'₀ →* q'` reading `u₁` with `n + 1` loops `q' →* q'` reading `us 0, ..., us n`
  let M := n + 1
  have hpref_pair : ∀ m, u₁ ++ (us.take m).flatten ∈ (subsetAutomaton A i).pairLang q'₀ q' := by
    intro m
    induction m with
    | zero => simpa using hu₁
    | succ m ih =>
      rw [take_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc]
      have hloop : us m ∈ (subsetAutomaton A i).pairLang q' q' :=
        ((mem_repairedLangU'_iff A i q' f (us m)).mp (hus_mem m)).1
      exact pairLang_append ih hloop
  obtain ⟨νs'_pref, hred'_pref, hmtr'_pref⟩ :=
    ((subsetAutomaton A i).mem_pairLang_iff q'₀ q' _).mp (hpref_pair M)
  have hlen_take_ge : ∀ m, m ≤ (us.take m).flatten.length := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [take_succ', List.flatten_append, List.flatten_singleton, List.length_append]
      have hpos : 0 < (us m).length := List.length_pos_iff.mpr (hus_ne m)
      omega
  have hn_lt : n < νs'_pref.reduceOption.length := by
    rw [hred'_pref, List.length_append]
    have := hlen_take_ge M
    omega
  -- Lift the prefix path in `A'` to a path `q₀ →* qend` in `A` with bit `i = true` at `n`
  obtain ⟨q₀, hq₀_in, qend, hqend_in, νs_pref, hA_pref, hproj_pref, hlen_pref, hbit_pref⟩ :=
    subsetAutomaton_mTr_lift hmtr'_pref hn_lt
  have hq₀_start : q₀ ∈ A.start := (mem_subsetAutomaton_start_iff.mp hq'₀) hq₀_in
  -- Bridge from `qend` to `f qend` reading a lift of `us M`
  have hbridge_mem : us M ∈ pairProjLang A i qend (f qend) :=
    (((mem_repairedLangU'_iff A i q' f (us M)).mp (hus_mem M)).2 qend hqend_in).1
  obtain ⟨ν_bridge, hA_bridge, hproj_bridge⟩ :=
    (mem_pairProjLang_iff A i qend (f qend) (us M)).mp hbridge_mem
  -- Accepting cycles at `f qend` reading lifts of `us (M + 1 + r)`
  have hcyc_drop : ∀ r, (us.drop (M + 1)) r ∈ cycleLang A i (f qend) := fun r ↦ by
    rw [get_drop]
    exact (((mem_repairedLangU'_iff A i q' f (us (M + 1 + r))).mp (hus_mem (M + 1 + r))).2
      qend hqend_in).2
  obtain ⟨w_tail, hproj_tail, hw_tail_acc⟩ :=
    exists_acceptingRunFrom_of_cycles A i (f qend) (us.drop (M + 1)) hcyc_drop
  obtain ⟨ss_tail, μs_tail, hrun_tail⟩ := (A.mem_languageFrom_iff _ _).mp hw_tail_acc
  -- Prepend `νs_pref ++ ν_bridge` to the accepting run from `f qend`
  have hpref_bridge_pair : (νs_pref ++ ν_bridge).reduceOption ∈ A.pairLang q₀ (f qend) :=
    (A.mem_pairLang_iff q₀ (f qend) _).mpr ⟨νs_pref ++ ν_bridge, rfl, hA_pref.comp _ hA_bridge⟩
  obtain ⟨ss_full, μs_full, hrun_full⟩ :=
    εBuchi.AcceptingRunFrom.prepend hpref_bridge_pair hrun_tail
  let w_full : ωSequence (TapeSymbol (k + 1) l) := (νs_pref ++ ν_bridge).reduceOption ++ω w_tail
  rw [hasRunAt_iff]
  refine ⟨w_full, ?_, ?_, (A.mem_language_iff_exists_start w_full).mpr
    ⟨q₀, hq₀_start, (A.mem_languageFrom_iff q₀ w_full).mpr ⟨ss_full, μs_full, hrun_full⟩⟩⟩
  · -- Check `w_full.map (projectFO i) = u₁ ++ω us.flatten`
    dsimp [w_full]
    rw [map_append_ωSequence, List.reduceOption_append, List.map_append, hproj_pref, hred'_pref,
      hproj_bridge, hproj_tail]
    have htake_succ : (us.take M).flatten ++ us M = (us.take (M + 1)).flatten := by
      rw [take_succ' (s := us) M, List.flatten_append, List.flatten_singleton]
    rw [List.append_assoc, htake_succ]
    have hassoc : (u₁ ++ (us.take (M + 1)).flatten) ++ω (us.drop (M + 1)).flatten =
        u₁ ++ω ((us.take (M + 1)).flatten ++ω (us.drop (M + 1)).flatten) := by
      apply ωSequence.ext; intro t
      by_cases ht1 : t < u₁.length
      · rw [get_append_left _ _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left ht1, get_append_left _ _ _ ht1]
      · push Not at ht1; rw [get_append_right' ht1]
        by_cases ht2 : t < (u₁ ++ (us.take (M + 1)).flatten).length
        · rw [get_append_left _ _ _ ht2, List.getElem_append_right ht1,
            get_append_left _ _ _ (by rw [List.length_append] at ht2; omega)]
        · push Not at ht2; rw [get_append_right' ht2, List.length_append]
          rw [List.length_append] at ht2; rw [get_append_right' (by omega), Nat.sub_sub]
    rw [hassoc, take_flatten_append_drop_flatten us hus_ne (M + 1)]
  · -- Check `(w_full n).1 i = true`
    have hlt_full : n < (νs_pref ++ ν_bridge).reduceOption.length := by
      rw [List.reduceOption_append, List.length_append]
      omega
    dsimp [w_full]
    rw [get_append_left _ _ _ hlt_full]
    have heq : (νs_pref ++ ν_bridge).reduceOption[n]'hlt_full =
        νs_pref.reduceOption[n]'hlen_pref := by
      simp only [List.reduceOption_append]
      exact List.getElem_append_left hlen_pref
    rw [heq]
    exact hbit_pref

/-- Repaired Theorem 1 specialized to ultimately periodic words (`main.tex:917-928`). -/
theorem theorem_one_repaired_ultimatelyPeriodic [Finite Q]
    (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (w'' : ωSequence (TapeSymbol k l)) (_hup : IsUltimatelyPeriodic w'')
    (hw'' : w'' ∈ (repairedUniversalAutomaton A i).language) (n : ℕ) :
    HasRunAt A i n w'' :=
  theorem_one_repaired A i w'' hw'' n

end RepairedTheoremOne

section TheoremTwoAndEquality

variable {Q : Type*} {k l : ℕ}

/-- All transitions strictly between consecutive visible positions in a `ReadsWord` stream are
`none` (`ε`), yielding `A.τSTr` between the corresponding states. -/
private lemma tauSTr_of_no_some_between {State Symbol : Type*} {A : εBuchi State Symbol}
    {ss : ωSequence State} {μs : ωSequence (Option Symbol)}
    (htrans : A.OmegaExecution ss μs) {a b : ℕ} (hab : a ≤ b)
    (hnone : ∀ t, a ≤ t → t < b → μs t = none) :
    A.τSTr (ss a) (ss b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ b hab ih =>
    have hprev := ih (fun t ht1 ht2 ↦ hnone t ht1 (Nat.lt_succ_of_lt ht2))
    have hstep : A.Tr (ss b) none (ss (b + 1)) := by
      have h := htrans b
      rwa [hnone b hab (Nat.lt_succ_self b)] at h
    exact .tail hprev hstep

/-- Block-aligned lasso and cycle-rotation lemma: given a finite-state `A`, a nonempty word `u₂`,
and an accepting run of `A` from `q` reading a lift of `u₂^ω`, there exist `m`, `p > 0`, and
states `cyc_st : ℕ → Q` such that for every `P ≥ m`,
`u₂^P ∈ pairProjLang A i q (cyc_st ((P - m) % p))` and for every `d < p`,
`u₂^p ∈ cycleLang A i (cyc_st d)`. -/
private lemma exists_block_lasso_rotatable [Finite Q]
    (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1)) (q : Q)
    (u₂ : List (TapeSymbol k l)) (hu₂ : u₂ ≠ [])
    (w : ωSequence (TapeSymbol (k + 1) l)) (hproj : w.map (projectFO i) = omegaRepeat u₂ hu₂)
    (hw : w ∈ A.languageFrom q) :
    ∃ (m p : ℕ) (cyc_st : ℕ → Q), 0 < p ∧
      (∀ P, m ≤ P → (List.replicate P u₂).flatten ∈ pairProjLang A i q (cyc_st ((P - m) % p))) ∧
      (∀ d < p, (List.replicate p u₂).flatten ∈ cycleLang A i (cyc_st d)) := by
  obtain ⟨ss, μs, ⟨hss0, htrans, ⟨idx, hmono, hval, hrange⟩⟩, hacc⟩ :=
    (A.mem_languageFrom_iff q w).mp hw
  have hreads : ReadsWord μs w := ⟨idx, hmono, hval, hrange⟩
  let L := u₂.length
  have hL_pos : 0 < L := List.length_pos_iff.mpr hu₂
  -- Pick a strictly increasing sequence of block indices `b t` with an accepting visit between
  -- `idx (b t * L)` and `idx (b (t + 1) * L)`
  have hstep_b : ∀ b₀ : ℕ, ∃ b₁ : ℕ, b₀ < b₁ ∧
      ∃ a : ℕ, idx (b₀ * L) ≤ a ∧ a ≤ idx (b₁ * L) ∧ ss a ∈ A.accept := by
    intro b₀
    obtain ⟨a, ha_ge, ha_acc⟩ := (frequently_atTop.mp hacc) (idx (b₀ * L))
    let b₁ := max (b₀ + 1) (a + 1)
    have hb_gt : b₀ < b₁ := lt_of_lt_of_le (Nat.lt_succ_self b₀) (le_max_left _ _)
    have ha_le : a ≤ idx (b₁ * L) := by
      have h1 : a ≤ b₁ := le_trans (Nat.le_succ a) (le_max_right _ _)
      have h2 : b₁ ≤ b₁ * L := Nat.le_mul_of_pos_right b₁ hL_pos
      exact le_trans (le_trans h1 h2) (hmono.id_le (b₁ * L))
    exact ⟨b₁, hb_gt, a, ha_ge, ha_le, ha_acc⟩
  let nextB (b₀ : ℕ) : ℕ := (hstep_b b₀).choose
  have hnextB_gt : ∀ b₀, b₀ < nextB b₀ := fun b₀ ↦ (hstep_b b₀).choose_spec.1
  have hnextB_acc : ∀ b₀, ∃ a, idx (b₀ * L) ≤ a ∧ a ≤ idx (nextB b₀ * L) ∧ ss a ∈ A.accept :=
    fun b₀ ↦ (hstep_b b₀).choose_spec.2
  let bSeq : ℕ → ℕ := Nat.rec 0 (fun _ b ↦ nextB b)
  have hbSeq_mono : StrictMono bSeq := strictMono_nat_of_lt_succ fun t ↦ hnextB_gt (bSeq t)
  have hbSeq_acc : ∀ t, ∃ a, idx (bSeq t * L) ≤ a ∧ a ≤ idx (bSeq (t + 1) * L) ∧ ss a ∈ A.accept :=
    fun t ↦ hnextB_acc (bSeq t)
  -- Pigeonhole on `t ↦ ss (idx (bSeq t * L))`
  obtain ⟨t₁, t₂, hne, hst_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun t : ℕ ↦ ss (idx (bSeq t * L)))
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ hne.symm hst_eq.symm (by omega)
  let m := bSeq t₁
  let p := bSeq t₂ - bSeq t₁
  have hp_pos : 0 < p := Nat.sub_pos_of_lt (hbSeq_mono hlt)
  have hmp_eq : m + p = bSeq t₂ := Nat.add_sub_cancel' (le_of_lt (hbSeq_mono hlt))
  -- Accepting visit `a_acc` inside the cycle `[idx (m * L), idx ((m + p) * L)]`
  obtain ⟨a_acc, ha_lo, ha_hi1, ha_acc⟩ := hbSeq_acc t₁
  have ha_hi : a_acc ≤ idx ((m + p) * L) := by
    rw [hmp_eq]
    have hle : bSeq (t₁ + 1) ≤ bSeq t₂ := hbSeq_mono.monotone (Nat.succ_le_of_lt hlt)
    exact le_trans ha_hi1 (hmono.monotone (Nat.mul_le_mul_right L hle))
  -- Segment helper: projecting `μs.extract (idx (c₁ * L)) (idx (c₂ * L))` yields `u₂^(c₂ - c₁)`
  have hseg_proj : ∀ c₁ c₂ (hc : c₁ ≤ c₂),
      (μs.extract (idx (c₁ * L)) (idx (c₂ * L))).reduceOption.map (projectFO i) =
        (List.replicate (c₂ - c₁) u₂).flatten := by
    intro c₁ c₂ hc
    have hle_idx : idx (c₁ * L) ≤ idx (c₂ * L) := hmono.monotone (Nat.mul_le_mul_right L hc)
    rw [hreads.extract_reduceOption hle_idx,
      reduceOption_take_idx_length hmono hval hrange (c₁ * L),
      reduceOption_take_idx_length hmono hval hrange (c₂ * L)]
    have hmap_ext : (w.extract (c₁ * L) (c₂ * L)).map (projectFO i) =
        (w.map (projectFO i)).extract (c₁ * L) (c₂ * L) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      have hj1' : j < c₂ * L - c₁ * L := by
        simp only [List.length_map, length_extract] at hj1
        exact hj1
      have hj2' : j < c₂ * L - c₁ * L := by
        simp only [length_extract] at hj2
        exact hj2
      rw [List.getElem_map, get_extract hj1', get_extract hj2', get_map]
    rw [hmap_ext, hproj]
    exact extract_omegaRepeat_block u₂ hu₂ c₁ c₂ hc
  let cyc_st : ℕ → Q := fun d ↦ ss (idx ((m + d) * L))
  have hcyc_st_0 : cyc_st 0 = ss (idx (m * L)) := by simp [cyc_st]
  have hcyc_st_p : ss (idx ((m + p) * L)) = cyc_st 0 := by
    rw [hcyc_st_0, hmp_eq]
    exact hst_eq.symm
  -- Walk `q →* cyc_st 0` in `m` blocks
  have hq_to_r : (List.replicate m u₂).flatten ∈ pairProjLang A i q (cyc_st 0) := by
    rw [mem_pairProjLang_iff]
    refine ⟨μs.take (idx (m * L)), ?_, ?_⟩
    · have hm := htrans.extract_mTr (Nat.zero_le (idx (m * L)))
      rw [extract_eq_take, hss0] at hm
      exact hm
    · have htake : μs.take (idx (m * L)) =
          μs.take (idx (0 * L)) ++ μs.extract (idx (0 * L)) (idx (m * L)) := by
        have hle := hmono.monotone (Nat.zero_le (m * L))
        have hadd : idx (m * L) = idx 0 + (idx (m * L) - idx 0) := by omega
        simp only [Nat.zero_mul]
        conv_lhs => rw [hadd, take_add]
        rfl
      rw [htake, List.reduceOption_append, List.map_append]
      have h0_red : (μs.take (idx (0 * L))).reduceOption = [] := by
        apply List.eq_nil_of_length_eq_zero
        simpa using reduceOption_take_idx_length hmono hval hrange 0
      rw [h0_red, List.map_nil, List.nil_append]
      simpa using hseg_proj 0 m (Nat.zero_le m)
  -- Walk `cyc_st 0 →* cyc_st d` in `d` blocks (for `d ≤ p`)
  have hr_to_d : ∀ d ≤ p,
      (List.replicate d u₂).flatten ∈ pairProjLang A i (cyc_st 0) (cyc_st d) := by
    intro d _
    rw [mem_pairProjLang_iff]
    refine ⟨μs.extract (idx (m * L)) (idx ((m + d) * L)), ?_, ?_⟩
    · exact htrans.extract_mTr (hmono.monotone (Nat.mul_le_mul_right L (Nat.le_add_right m d)))
    · simpa [Nat.add_sub_cancel_left] using hseg_proj m (m + d) (Nat.le_add_right m d)
  -- Walk `cyc_st 0 →* cyc_st 0` in `p` blocks
  have hr_loop : (List.replicate p u₂).flatten ∈ pairProjLang A i (cyc_st 0) (cyc_st 0) := by
    have h := hr_to_d p le_rfl
    change (List.replicate p u₂).flatten ∈ pairProjLang A i (cyc_st 0) (ss (idx ((m + p) * L))) at h
    rwa [hcyc_st_p] at h
  refine ⟨m, p, cyc_st, hp_pos, ?_, ?_⟩
  · -- Prefix of length `P ≥ m` lands at `cyc_st ((P - m) % p)`
    intro P hPm
    let q_div := (P - m) / p
    let r_rem := (P - m) % p
    have hP_eq : P = m + q_div * p + r_rem := by
      have hdiv := Nat.div_add_mod' (P - m) p
      dsimp only [q_div, r_rem]
      omega
    have hrep_split : (List.replicate P u₂).flatten =
        (List.replicate m u₂).flatten ++
          ((List.replicate q_div (List.replicate p u₂).flatten).flatten ++
            (List.replicate r_rem u₂).flatten) := by
      have hmul : (List.replicate q_div (List.replicate p u₂).flatten).flatten =
          (List.replicate (q_div * p) u₂).flatten := by
        induction q_div with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm (k * p) p,
            replicate_add_flatten]
      rw [hmul, ← replicate_add_flatten, ← replicate_add_flatten, ← Nat.add_assoc, ← hP_eq]
    rw [hrep_split]
    exact pairProjLang_append hq_to_r
      (pairProjLang_append (pairProjLang_replicate hr_loop q_div)
        (hr_to_d r_rem (le_of_lt (Nat.mod_lt _ hp_pos))))
  · -- Rotated accepting cycle of `p` blocks starting and ending at `cyc_st d`
    intro d hd
    rw [mem_cycleLang_iff]
    refine ⟨replicate_flatten_ne_nil hp_pos hu₂, ss a_acc, ha_acc, ?_⟩
    have hle_md : idx (m * L) ≤ idx ((m + d) * L) :=
      hmono.monotone (Nat.mul_le_mul_right L (Nat.le_add_right m d))
    have hle_dp : idx ((m + d) * L) ≤ idx ((m + p) * L) :=
      hmono.monotone (Nat.mul_le_mul_right L (Nat.add_le_add_left (le_of_lt hd) m))
    by_cases ha_le_d : a_acc ≤ idx ((m + d) * L)
    · -- Path: `cyc_st d → cyc_st 0 → ss a_acc → cyc_st d`
      let ν_tail := μs.extract (idx ((m + d) * L)) (idx ((m + p) * L))
      let ν_a1 := μs.extract (idx (m * L)) a_acc
      let ν_a2 := μs.extract a_acc (idx ((m + d) * L))
      have hm_tail : A.MTr (cyc_st d) ν_tail (cyc_st 0) := by
        have h := htrans.extract_mTr hle_dp
        rwa [hcyc_st_p] at h
      have hm_a1 : A.MTr (cyc_st 0) ν_a1 (ss a_acc) := htrans.extract_mTr ha_lo
      have hm_a2 : A.MTr (ss a_acc) ν_a2 (cyc_st d) := htrans.extract_mTr ha_le_d
      refine ⟨ν_tail ++ ν_a1, ν_a2, hm_tail.comp _ hm_a1, hm_a2, ?_⟩
      have ha_join : ν_a1 ++ ν_a2 = μs.extract (idx (m * L)) (idx ((m + d) * L)) := by
        dsimp [ν_a1, ν_a2]
        exact extract_append_extract μs ha_lo ha_le_d
      rw [List.append_assoc, ha_join, List.reduceOption_append, List.map_append,
        hseg_proj (m + d) (m + p) (Nat.add_le_add_left (le_of_lt hd) m),
        hseg_proj m (m + d) (Nat.le_add_right m d), ← replicate_add_flatten]
      congr 2
      omega
    · -- Path: `cyc_st d → ss a_acc → cyc_st 0 → cyc_st d`
      push Not at ha_le_d
      let ν_a1 := μs.extract (idx ((m + d) * L)) a_acc
      let ν_a2 := μs.extract a_acc (idx ((m + p) * L))
      let ν_head := μs.extract (idx (m * L)) (idx ((m + d) * L))
      have hm_a1 : A.MTr (cyc_st d) ν_a1 (ss a_acc) := htrans.extract_mTr (le_of_lt ha_le_d)
      have hm_a2 : A.MTr (ss a_acc) ν_a2 (cyc_st 0) := by
        have h := htrans.extract_mTr ha_hi
        rwa [hcyc_st_p] at h
      have hm_head : A.MTr (cyc_st 0) ν_head (cyc_st d) := htrans.extract_mTr hle_md
      refine ⟨ν_a1, ν_a2 ++ ν_head, hm_a1, hm_a2.comp _ hm_head, ?_⟩
      have ha_join : ν_a1 ++ ν_a2 = μs.extract (idx ((m + d) * L)) (idx ((m + p) * L)) := by
        dsimp [ν_a1, ν_a2]
        exact extract_append_extract μs (le_of_lt ha_le_d) ha_hi
      rw [← List.append_assoc, ha_join, List.reduceOption_append, List.map_append,
        hseg_proj (m + d) (m + p) (Nat.add_le_add_left (le_of_lt hd) m),
        hseg_proj m (m + d) (Nat.le_add_right m d), ← replicate_add_flatten]
      congr 2
      omega

/-- Constructing a lassoed accepting run for `w_0` (with `x_i = true` only at position `0`)
that revisits a fixed accepting state `f₀ ∈ A.accept` at every periodic position `j₀ + s * δ₀`,
where `j₀ ≥ max |x| 1` and `δ₀ > 0` is a multiple of `|y|`. -/
private lemma exists_lasso_run_zero [Finite Q]
    (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (huniq : AtMostOneOnTape A i)
    (x y : List (TapeSymbol k l)) (hy : y ≠ [])
    (h0 : HasRunAt A i 0 (x ++ω omegaRepeat y hy)) :
    ∃ (w₀ : ωSequence (TapeSymbol (k + 1) l)) (ss₀ : ωSequence Q)
      (μs₀ : ωSequence (Option (TapeSymbol (k + 1) l))) (idx₀ : ℕ → ℕ)
      (f₀ : Q) (j₀ δ₀ : ℕ),
      A.AcceptingRun w₀ ss₀ μs₀ ∧
      w₀.map (projectFO i) = x ++ω omegaRepeat y hy ∧
      (w₀ 0).1 i = true ∧
      StrictMono idx₀ ∧ (∀ m, μs₀ (idx₀ m) = some (w₀ m)) ∧
      (∀ m, (μs₀ m).isSome → m ∈ Set.range idx₀) ∧
      f₀ ∈ A.accept ∧ x.length ≤ j₀ ∧ 1 ≤ j₀ ∧ 0 < δ₀ ∧ y.length ∣ δ₀ ∧
      ∀ s : ℕ, A.τSTr (ss₀ (idx₀ (j₀ + s * δ₀ - 1) + 1)) f₀ ∧
        A.τSTr f₀ (ss₀ (idx₀ (j₀ + s * δ₀))) ∧
        w₀.drop (j₀ + s * δ₀) ∈ A.languageFrom f₀ := by
  rw [hasRunAt_iff] at h0
  obtain ⟨w₀, hproj₀, hbit₀, hw₀_lang⟩ := h0
  obtain ⟨ss, μs, hss0_start, ⟨_, htrans, ⟨idx, hmono, hval, hrange⟩⟩, hacc⟩ :=
    (A.mem_language_iff w₀).mp hw₀_lang
  have hreads : ReadsWord μs w₀ := ⟨idx, hmono, hval, hrange⟩
  have hy_pos : 0 < y.length := List.length_pos_iff.mpr hy
  let c (t : ℕ) : ℕ := (μs.take t).reduceOption.length
  have hc_idx : ∀ m, c (idx m) = m := fun m ↦ reduceOption_take_idx_length hmono hval hrange m
  have hc_mono : Monotone c := fun a b hab ↦ by
    have hsplit : μs.take b = μs.take a ++ μs.extract a b := by
      have hadd : b = a + (b - a) := by omega
      conv_lhs => rw [hadd, take_add]
      rfl
    dsimp [c]
    rw [hsplit, List.reduceOption_append, List.length_append]
    exact Nat.le_add_right _ _
  -- Build strictly increasing sequence of accepting times `tSeq r` with `c (tSeq r)` strictly
  -- increasing and `≥ max x.length 1`
  have hbase_ex : ∃ t, idx (max x.length 1) ≤ t ∧ ss t ∈ A.accept :=
    (frequently_atTop.mp hacc) (idx (max x.length 1))
  have hstep_ex : ∀ t : ℕ, ∃ t' : ℕ, idx (c t + 1) ≤ t' ∧ ss t' ∈ A.accept := fun t ↦
    (frequently_atTop.mp hacc) (idx (c t + 1))
  let tSeq : ℕ → ℕ := Nat.rec hbase_ex.choose (fun _ t ↦ (hstep_ex t).choose)
  have htSeq_acc : ∀ r, ss (tSeq r) ∈ A.accept := fun r ↦ by
    cases r with
    | zero => exact hbase_ex.choose_spec.2
    | succ r => exact (hstep_ex (tSeq r)).choose_spec.2
  have hc_base : max x.length 1 ≤ c (tSeq 0) := by
    have h1 := hc_mono hbase_ex.choose_spec.1
    rwa [hc_idx] at h1
  have hc_strict : StrictMono (fun r ↦ c (tSeq r)) :=
    strictMono_nat_of_lt_succ fun r ↦ by
      have h1 := hc_mono (hstep_ex (tSeq r)).choose_spec.1
      rw [hc_idx] at h1
      change c (tSeq r) < c (hstep_ex (tSeq r)).choose
      omega
  have htSeq_mono : StrictMono tSeq :=
    strictMono_nat_of_lt_succ fun r ↦ by
      by_contra hge
      push Not at hge
      have hle := hc_mono hge
      have hlt : c (tSeq r) < c (tSeq (r + 1)) := hc_strict (Nat.lt_succ_self r)
      omega
  -- Pigeonhole on `(ss (tSeq r), (c (tSeq r) - x.length) % y.length)`
  obtain ⟨r₁, r₂, hne, hpair_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun r : ℕ ↦ (ss (tSeq r), (⟨(c (tSeq r) - x.length) % y.length, Nat.mod_lt _ hy_pos⟩ :
      Fin y.length)))
  wlog hr_lt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ hne.symm hpair_eq.symm (by omega)
  have hf_eq : ss (tSeq r₁) = ss (tSeq r₂) := congrArg Prod.fst hpair_eq
  have hmod_eq : (c (tSeq r₁) - x.length) % y.length = (c (tSeq r₂) - x.length) % y.length :=
    congrArg (fun p ↦ p.2.1) hpair_eq
  let k₁ := tSeq r₁
  let k₂ := tSeq r₂
  let f₀ := ss k₁
  let j₀ := c k₁
  let δ₀ := c k₂ - c k₁
  have hk_lt : k₁ < k₂ := htSeq_mono hr_lt
  have hj₀_ge_max : max x.length 1 ≤ j₀ := le_trans hc_base (hc_strict.monotone (Nat.zero_le r₁))
  have hj₀_x : x.length ≤ j₀ := le_trans (le_max_left _ _) hj₀_ge_max
  have hj₀_1 : 1 ≤ j₀ := le_trans (le_max_right _ _) hj₀_ge_max
  have hδ₀_pos : 0 < δ₀ := Nat.sub_pos_of_lt (hc_strict hr_lt)
  have hy_dvd_δ₀ : y.length ∣ δ₀ := by
    have hle1 : c k₁ - x.length ≤ c k₂ - x.length :=
      Nat.sub_le_sub_right (le_of_lt (hc_strict hr_lt)) _
    have hsub : (c k₂ - x.length) - (c k₁ - x.length) = δ₀ := by omega
    rw [← hsub]
    exact (Nat.modEq_iff_dvd' hle1).mp hmod_eq
  -- Show `w₀` is periodic with period `δ₀` from position `j₀` onward
  have hw₀_per : ∀ m, j₀ ≤ m → w₀ (m + δ₀) = w₀ m := by
    intro m hm
    have hbit1 : (w₀ m).1 i = false := by
      cases hb : (w₀ m).1 i
      · rfl
      · have h0m := atMostOneOnTape_iff.mp huniq w₀ hw₀_lang m 0 hb hbit₀
        omega
    have hbit2 : (w₀ (m + δ₀)).1 i = false := by
      cases hb : (w₀ (m + δ₀)).1 i
      · rfl
      · have h0m := atMostOneOnTape_iff.mp huniq w₀ hw₀_lang (m + δ₀) 0 hb hbit₀
        omega
    have hproj_eq : projectFO i (w₀ (m + δ₀)) = projectFO i (w₀ m) := by
      have h1 : projectFO i (w₀ (m + δ₀)) = (x ++ω omegaRepeat y hy) (m + δ₀) := by
        rw [← hproj₀]; rfl
      have h2 : projectFO i (w₀ m) = (x ++ω omegaRepeat y hy) m := by
        rw [← hproj₀]; rfl
      rw [h1, h2, get_append_right' (by omega), get_append_right' (by omega),
        omegaRepeat_get, omegaRepeat_get]
      congr 1
      obtain ⟨q_div, hq_div⟩ := hy_dvd_δ₀
      have hsub : m + δ₀ - x.length = (m - x.length) + q_div * y.length := by
        rw [hq_div, Nat.mul_comm]; omega
      rw [hsub, Nat.add_mul_mod_self_right]
    rw [← insertFOSymbol_projectFO i (w₀ (m + δ₀)), ← insertFOSymbol_projectFO i (w₀ m),
      hbit1, hbit2, hproj_eq]
  -- Construct the lassoed run `(ss₀, μs₀)` using prefix `0..k₁` and repeating cycle `k₁..k₂`
  let ν_pref := μs.take k₁
  let ν_cyc := μs.extract k₁ k₂
  have hν_cyc_red : ν_cyc.reduceOption = w₀.extract j₀ (j₀ + δ₀) := by
    have h := hreads.extract_reduceOption (le_of_lt hk_lt)
    have hck2 : c k₂ = j₀ + δ₀ := by dsimp [j₀, δ₀]; omega
    simpa [ν_cyc, c, j₀, hck2] using h
  have hν_cyc_ne : ν_cyc.reduceOption ≠ [] := by
    rw [hν_cyc_red, ne_eq, extract_eq_nil_iff]
    omega
  have hν_cyc_pos : 0 < ν_cyc.length := by
    have h1 : 0 < ν_cyc.reduceOption.length := List.length_pos_iff.mpr hν_cyc_ne
    have h2 := length_reduceOption_le' ν_cyc
    omega
  have hm_pref : A.MTr (ss 0) ν_pref f₀ := by
    have h := htrans.extract_mTr (Nat.zero_le k₁)
    rwa [extract_eq_take] at h
  have hm_cyc : A.MTr f₀ ν_cyc f₀ := by
    have h := htrans.extract_mTr (le_of_lt hk_lt)
    rwa [← hf_eq] at h
  obtain ⟨ss_cyc, hω_cyc, hcum_cyc⟩ :=
    LTS.OmegaExecution.flatten_mTr (lts := A.toLTS) (ts := ωSequence.const f₀)
      (μls := ωSequence.const ν_cyc) (fun _ ↦ hm_cyc) (fun _ ↦ hν_cyc_pos)
  let μs_cyc : ωSequence (Option (TapeSymbol (k + 1) l)) := (ωSequence.const ν_cyc).flatten
  have hreads_cyc : ReadsWord μs_cyc (omegaRepeat ν_cyc.reduceOption hν_cyc_ne) := by
    rw [omegaRepeat_eq_const_flatten]
    exact readsWord_flatten (νs := ωSequence.const ν_cyc) (us := ωSequence.const ν_cyc.reduceOption)
      (fun _ ↦ rfl) (fun _ ↦ hν_cyc_ne)
  have hw₀_eq_lasso : ν_pref.reduceOption ++ω omegaRepeat ν_cyc.reduceOption hν_cyc_ne = w₀ := by
    have hpref_red : ν_pref.reduceOption = w₀.take j₀ := (hreads.drop_at k₁).2
    have hcyc_ne' : w₀.extract j₀ (j₀ + δ₀) ≠ [] := hν_cyc_red ▸ hν_cyc_ne
    have hrep_eq : omegaRepeat ν_cyc.reduceOption hν_cyc_ne =
        omegaRepeat (w₀.extract j₀ (j₀ + δ₀)) hcyc_ne' := by
      apply ωSequence.ext
      intro r
      simp [omegaRepeat_get, hν_cyc_red]
    rw [hpref_red, hrep_eq]
    apply ωSequence.ext
    intro m
    by_cases hm : m < j₀
    · rw [get_append_left _ _ _ (by rw [length_take]; exact hm), take_get]
    · push Not at hm
      rw [get_append_right' (by rw [length_take]; exact hm), length_take, omegaRepeat_get]
      have hlen_e : (w₀.extract j₀ (j₀ + δ₀)).length = δ₀ := by simp
      have hmod_lt : (m - j₀) % (w₀.extract j₀ (j₀ + δ₀)).length < j₀ + δ₀ - j₀ := by
        rw [hlen_e]
        exact lt_of_lt_of_eq (Nat.mod_lt _ hδ₀_pos) (Nat.add_sub_cancel_left j₀ δ₀).symm
      rw [get_extract hmod_lt, hlen_e]
      have hper_mul : ∀ q_k, w₀ (j₀ + (m - j₀) % δ₀ + q_k * δ₀) = w₀ (j₀ + (m - j₀) % δ₀) := by
        intro q_k
        induction q_k with
        | zero => simp
        | succ q_k ih =>
          calc w₀ (j₀ + (m - j₀) % δ₀ + (q_k + 1) * δ₀)
            _ = w₀ (j₀ + (m - j₀) % δ₀ + q_k * δ₀ + δ₀) := by congr 1; ring
            _ = w₀ (j₀ + (m - j₀) % δ₀ + q_k * δ₀) := hw₀_per _ (by omega)
            _ = w₀ (j₀ + (m - j₀) % δ₀) := ih
      have hm_eq : m = j₀ + (m - j₀) % δ₀ + ((m - j₀) / δ₀) * δ₀ := by
        have := Nat.div_add_mod' (m - j₀) δ₀
        omega
      conv_rhs => rw [hm_eq]
      exact (hper_mul ((m - j₀) / δ₀)).symm
  obtain ⟨ss₀, hω₀, hss₀_0, _, hdrop₀⟩ :=
    LTS.OmegaExecution.append hm_pref hω_cyc (by simpa using hcum_cyc 0)
  let μs₀ := ν_pref ++ω μs_cyc
  have hreads₀ : ReadsWord μs₀ w₀ := by
    rw [← hw₀_eq_lasso]
    exact hreads_cyc.append
  rcases hreads₀ with ⟨idx₀, hmono₀, hval₀, hrange₀⟩
  have hreads₀' : ReadsWord μs₀ w₀ := ⟨idx₀, hmono₀, hval₀, hrange₀⟩
  have hcum_const : ∀ s, (ωSequence.const ν_cyc).cumLen s = s * ν_cyc.length := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => simp [cumLen_succ, ih, Nat.succ_mul]
  have hss₀_at : ∀ s, ss₀ (ν_pref.length + s * ν_cyc.length) = f₀ := fun s ↦ by
    have h1 := congrArg (fun f ↦ f (s * ν_cyc.length)) hdrop₀
    simp only [get_drop] at h1
    rw [h1, ← hcum_const s]
    exact hcum_cyc s
  have hacc₀ : ∃ᶠ t in atTop, ss₀ t ∈ A.accept := by
    rw [frequently_iff_strictMono]
    refine ⟨fun s ↦ ν_pref.length + s * ν_cyc.length, fun a b hab ↦ ?_, fun s ↦ ?_⟩
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hν_cyc_pos) _
    · rw [hss₀_at s]; exact htSeq_acc r₁
  have htake_at : ∀ s, (μs₀.take (ν_pref.length + s * ν_cyc.length)).reduceOption.length =
      j₀ + s * δ₀ := by
    intro s
    have hsplit : μs₀.take (ν_pref.length + s * ν_cyc.length) =
        ν_pref ++ μs_cyc.take (s * ν_cyc.length) := by
      apply List.ext_getElem
      · simp
      · intro r hr1 hr2
        rw [take_get _ _ _ hr1]
        dsimp [μs₀]
        by_cases hlt : r < ν_pref.length
        · rw [get_append_left _ _ _ hlt, List.getElem_append_left hlt]
        · push Not at hlt
          rw [get_append_right' hlt, List.getElem_append_right hlt]
          have hr' : r - ν_pref.length < (μs_cyc.take (s * ν_cyc.length)).length := by
            rw [List.length_append] at hr2; omega
          exact (take_get _ _ _ hr').symm
    rw [hsplit, List.reduceOption_append, List.length_append]
    have hpref_len : ν_pref.reduceOption.length = j₀ := rfl
    rw [hpref_len]
    congr 1
    have htake_cyc : μs_cyc.take (s * ν_cyc.length) = (List.replicate s ν_cyc).flatten := by
      apply List.ext_getElem
      · rw [length_take, length_replicate_flatten]
      · intro r hr1 hr2
        rw [take_get _ _ _ hr1]
        rw [length_take] at hr1
        have hdiv_lt : r / ν_cyc.length < s := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hmod_lt : r % ν_cyc.length < ν_cyc.length := Nat.mod_lt r hν_cyc_pos
        have hr_eq : (ωSequence.const ν_cyc).cumLen (r / ν_cyc.length) + r % ν_cyc.length = r := by
          rw [hcum_const, Nat.div_add_mod']
        have hflat_r : μs_cyc r = ν_cyc[r % ν_cyc.length]'hmod_lt := by
          conv_lhs => rw [← hr_eq]
          exact flatten_get_add (ωSequence.const ν_cyc) hmod_lt (fun _ ↦ hν_cyc_pos)
        rw [hflat_r]
        exact (getElem_replicate_flatten ν_cyc hν_cyc_pos s r hr2).symm
    rw [htake_cyc]
    have hred_rep : ∀ q, ((List.replicate q ν_cyc).flatten).reduceOption.length = q * δ₀ := by
      intro q
      induction q with
      | zero => simp [List.reduceOption]
      | succ q ih =>
        rw [List.replicate_succ, List.flatten_cons, List.reduceOption_append, List.length_append,
          hν_cyc_red, length_extract, Nat.add_sub_cancel_left, ih, Nat.succ_mul, Nat.add_comm]
    exact hred_rep s
  refine ⟨w₀, ss₀, μs₀, idx₀, f₀, j₀, δ₀,
    ⟨hss₀_0.symm ▸ hss0_start, ⟨rfl, hω₀, hreads₀'⟩, hacc₀⟩,
    hproj₀, hbit₀, hmono₀, hval₀, hrange₀, htSeq_acc r₁, hj₀_x, hj₀_1, hδ₀_pos, hy_dvd_δ₀, ?_⟩
  intro s
  let pos := ν_pref.length + s * ν_cyc.length
  let ts := j₀ + s * δ₀
  have hts_pos : 0 < ts := by dsimp [ts]; omega
  have htake_pos : (μs₀.take pos).reduceOption.length = ts := htake_at s
  have hpos_ge : idx₀ (ts - 1) + 1 ≤ pos := by
    by_contra hlt
    push Not at hlt
    have hle : pos ≤ idx₀ (ts - 1) := by omega
    have hc_le : (μs₀.take pos).reduceOption.length ≤
        (μs₀.take (idx₀ (ts - 1))).reduceOption.length := by
      have hsplit : μs₀.take (idx₀ (ts - 1)) = μs₀.take pos ++ μs₀.extract pos (idx₀ (ts - 1)) := by
        have hadd : idx₀ (ts - 1) = pos + (idx₀ (ts - 1) - pos) := by omega
        conv_lhs => rw [hadd, take_add]
        rfl
      rw [hsplit, List.reduceOption_append, List.length_append]
      exact Nat.le_add_right _ _
    rw [htake_pos, reduceOption_take_idx_length hmono₀ hval₀ hrange₀ (ts - 1)] at hc_le
    omega
  have hpos_le : pos ≤ idx₀ ts := by
    by_contra hgt
    push Not at hgt
    have hle : idx₀ ts + 1 ≤ pos := by omega
    have hc_le :
        (μs₀.take (idx₀ ts + 1)).reduceOption.length ≤ (μs₀.take pos).reduceOption.length := by
      have hsplit : μs₀.take pos = μs₀.take (idx₀ ts + 1) ++ μs₀.extract (idx₀ ts + 1) pos := by
        have hadd : pos = (idx₀ ts + 1) + (pos - (idx₀ ts + 1)) := by omega
        conv_lhs => rw [hadd, take_add]
        rfl
      rw [hsplit, List.reduceOption_append, List.length_append]
      exact Nat.le_add_right _ _
    have hsucc_len : (μs₀.take (idx₀ ts + 1)).reduceOption.length = ts + 1 := by
      rw [take_succ', List.reduceOption_append, hval₀ ts]
      have h1 : [some (w₀ ts)].reduceOption = [w₀ ts] := rfl
      rw [h1, List.length_append, List.length_singleton,
        reduceOption_take_idx_length hmono₀ hval₀ hrange₀ ts]
    rw [hsucc_len, htake_pos] at hc_le
    omega
  have hnone_between : ∀ t, idx₀ (ts - 1) + 1 ≤ t → t < idx₀ ts → μs₀ t = none := by
    intro t ht1 ht2
    cases hm : μs₀ t with
    | none => rfl
    | some a =>
      obtain ⟨r, hr⟩ := hrange₀ t (by rw [hm]; rfl)
      have hr_lt : r < ts := hmono₀.lt_iff_lt.mp (by omega)
      have hr_gt : ts - 1 < r := hmono₀.lt_iff_lt.mp (by omega)
      omega
  refine ⟨?_, ?_, ?_⟩
  · have h := tauSTr_of_no_some_between hω₀ hpos_ge
      (fun t ht1 ht2 ↦ hnone_between t ht1 (lt_of_lt_of_le ht2 hpos_le))
    rwa [hss₀_at s] at h
  · have h := tauSTr_of_no_some_between hω₀ hpos_le
      (fun t ht1 ht2 ↦ hnone_between t (le_trans hpos_ge ht1) ht2)
    rwa [hss₀_at s] at h
  · rw [εBuchi.mem_languageFrom_iff]
    have hdrop_reads := (hreads₀'.drop_at pos).1
    rw [htake_pos] at hdrop_reads
    refine ⟨ss₀.drop pos, μs₀.drop pos,
      ⟨by rw [get_drop, Nat.add_zero]; exact hss₀_at s,
        fun r ↦ by simpa [Nat.add_assoc] using hω₀ (pos + r), hdrop_reads⟩,
      (drop_frequently_iff_frequently pos).mpr hacc₀⟩

/-- Repaired Theorem 2 (`main.tex:1002-1013`): if `A` is finite-state and satisfies the standing
valid-encoding condition `AtMostOneOnTape A i`, and `w''` is an ultimately periodic word such that
`HasRunAt A i n w''` holds for every `n : ℕ`, then `w'' ∈ L(A''_repaired)`. -/
theorem theorem_two_repaired [Finite Q] (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (huniq : AtMostOneOnTape A i) (w'' : ωSequence (TapeSymbol k l))
    (hup : IsUltimatelyPeriodic w'') (hall : ∀ n, HasRunAt A i n w'') :
    w'' ∈ (repairedUniversalAutomaton A i).language := by
  classical
  rw [isUltimatelyPeriodic_iff] at hup
  rcases hup with ⟨x, y, hy, rfl⟩
  -- Extract the lassoed run for `n = 0` and arbitrary accepting runs for `n ≥ 1`
  obtain ⟨w₀, ss₀, μs₀, idx₀, f₀, j₀, δ₀, hrun₀, hproj₀, hbit₀, hmono₀, hval₀, hrange₀,
    hf₀_acc, hj₀_x, hj₀_1, hδ₀_pos, hy_dvd_δ₀, hlasso₀⟩ :=
    exists_lasso_run_zero A i huniq x y hy (hall 0)
  have hrun_n : ∀ n : ℕ, ∃ (w : ωSequence (TapeSymbol (k + 1) l)) (ss : ωSequence Q)
      (μs : ωSequence (Option (TapeSymbol (k + 1) l))) (idx : ℕ → ℕ),
      A.AcceptingRun w ss μs ∧ w.map (projectFO i) = x ++ω omegaRepeat y hy ∧ (w n).1 i = true ∧
      StrictMono idx ∧ (∀ m, μs (idx m) = some (w m)) ∧
      (∀ m, (μs m).isSome → m ∈ Set.range idx) := fun n ↦ by
    obtain ⟨w, hproj, hbit, hw_lang⟩ := (hasRunAt_iff A i n _).mp (hall n)
    obtain ⟨ss, μs, hrun⟩ := (A.mem_language_iff w).mp hw_lang
    rcases hrun.2.1.reads with ⟨idx, hmono, hval, hrange⟩
    exact ⟨w, ss, μs, idx, hrun, hproj, hbit, hmono, hval, hrange⟩
  choose w_raw ss_raw μs_raw idx_raw hrun_raw hproj_raw hbit_raw hmono_raw hval_raw hrange_raw
    using hrun_n
  -- Combine `n = 0` (lassoed) with `n ≥ 1` (raw)
  let wF (n : ℕ) := if n = 0 then w₀ else w_raw n
  let ssF (n : ℕ) := if n = 0 then ss₀ else ss_raw n
  let μsF (n : ℕ) := if n = 0 then μs₀ else μs_raw n
  let idxF (n : ℕ) := if n = 0 then idx₀ else idx_raw n
  have hrunF : ∀ n, A.AcceptingRun (wF n) (ssF n) (μsF n) := fun n ↦ by
    dsimp [wF, ssF, μsF]; split_ifs <;> [exact hrun₀; exact hrun_raw n]
  have hprojF : ∀ n, (wF n).map (projectFO i) = x ++ω omegaRepeat y hy := fun n ↦ by
    dsimp [wF]; split_ifs <;> [exact hproj₀; exact hproj_raw n]
  have hbitF : ∀ n, (wF n n).1 i = true := fun n ↦ by
    dsimp [wF]
    split_ifs with h
    · subst h; exact hbit₀
    · exact hbit_raw n
  have hmonoF : ∀ n, StrictMono (idxF n) := fun n ↦ by
    dsimp [idxF]; split_ifs <;> [exact hmono₀; exact hmono_raw n]
  have hvalF : ∀ n m, μsF n (idxF n m) = some (wF n m) := fun n m ↦ by
    dsimp [wF, μsF, idxF]; split_ifs <;> [exact hval₀ m; exact hval_raw n m]
  have hrangeF : ∀ n m, (μsF n m).isSome → m ∈ Set.range (idxF n) := fun n m ↦ by
    dsimp [μsF, idxF]; split_ifs <;> [exact hrange₀ m; exact hrange_raw n m]
  have hwF_lang : ∀ n, wF n ∈ A.language := fun n ↦
    (A.mem_language_iff (wF n)).mpr ⟨ssF n, μsF n, hrunF n⟩
  have hbit_unique : ∀ n m, (wF n m).1 i = true → n = m := fun n m hm ↦
    atMostOneOnTape_iff.mp huniq (wF n) (hwF_lang n) n m (hbitF n) hm
  -- Define subset trajectory `S_start`, `S_pre m`, `S_post m` in `subsetAutomaton A i`
  let qPre (n m : ℕ) : Q := ssF n (idxF n m)
  let qPost (n m : ℕ) : Q := ssF n (idxF n m + 1)
  let S_start : NonemptySubset Q := ⟨Set.range (fun n ↦ ssF n 0), ⟨ssF 0 0, 0, rfl⟩⟩
  let S_pre (m : ℕ) : NonemptySubset Q := ⟨Set.range (fun n ↦ qPre n m), ⟨qPre 0 m, 0, rfl⟩⟩
  let S_post (m : ℕ) : NonemptySubset Q := ⟨Set.range (fun n ↦ qPost n m), ⟨qPost 0 m, 0, rfl⟩⟩
  have hS_start_mem : S_start ∈ (subsetAutomaton A i).start := by
    rw [mem_subsetAutomaton_start_iff]
    rintro q ⟨n, rfl⟩
    exact (hrunF n).1
  -- `ε`-reachability between consecutive visible steps
  have htau_init : ∀ n, A.τSTr (ssF n 0) (qPre n 0) := fun n ↦ by
    apply tauSTr_of_no_some_between (hrunF n).2.1.trans (Nat.zero_le _)
    intro t _ ht
    cases hm : μsF n t with
    | none => rfl
    | some _ =>
      obtain ⟨r, hr⟩ := hrangeF n t (by rw [hm]; rfl)
      have := (hmonoF n).monotone (Nat.zero_le r)
      omega
  have htau_step : ∀ n m, A.τSTr (qPost n m) (qPre n (m + 1)) := fun n m ↦ by
    apply tauSTr_of_no_some_between (hrunF n).2.1.trans
      (Nat.succ_le_of_lt (hmonoF n (Nat.lt_succ_self m)))
    intro t ht1 ht2
    cases hm : μsF n t with
    | none => rfl
    | some _ =>
      obtain ⟨r, hr⟩ := hrangeF n t (by rw [hm]; rfl)
      have h1 : m < r := (hmonoF n).lt_iff_lt.mp (by omega)
      have h2 : r < m + 1 := (hmonoF n).lt_iff_lt.mp (by rw [hr]; exact ht2)
      omega
  -- Single visible step `S_pre m --(some (w'' m))--> S_post m` in `A'`
  have hstep_vis : ∀ m, (subsetAutomaton A i).Tr (S_pre m)
      (some ((x ++ω omegaRepeat y hy) m)) (S_post m) := fun m ↦ by
    rw [subsetAutomaton_tr_some_iff]
    let T : Set (Q × TapeSymbol (k + 1) l × Q) :=
      Set.range fun n ↦ (qPre n m, wF n m, qPost n m)
    refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      have htr := (hrunF n).2.1.trans (idxF n m)
      rwa [hvalF n m] at htr
    · ext q
      simp [S_pre, T]
    · ext q
      simp [S_post, T]
    · rintro _ ⟨n, rfl⟩
      have h := congrArg (fun f ↦ f m) (hprojF n)
      simpa using h
    · refine ⟨(qPre m m, wF m m, qPost m m), ⟨⟨m, rfl⟩, hbitF m⟩, ?_⟩
      rintro t ⟨⟨n, rfl⟩, hbit⟩
      have hnm : n = m := hbit_unique n m hbit
      subst hnm
      rfl
  -- Path from `S_start` to `S_pre m` reading `(x ++ω omegaRepeat y hy).take m`
  have hpath_to_post : ∀ m, (x ++ω omegaRepeat y hy).take (m + 1) ∈
      (subsetAutomaton A i).pairLang S_start (S_post m) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨ν₀, hred₀, hm₀⟩ := subsetAutomaton_eps_mTr (A := A) (i := i)
        (S₁ := S_start) (S₂ := S_pre 0)
        (fun q ⟨n, hn⟩ ↦ ⟨qPre n 0, ⟨n, rfl⟩, hn ▸ htau_init n⟩)
        (fun q ⟨n, hn⟩ ↦ ⟨ssF n 0, ⟨n, rfl⟩, hn ▸ htau_init n⟩)
      rw [εBuchi.mem_pairLang_iff]
      refine ⟨ν₀ ++ [some ((x ++ω omegaRepeat y hy) 0)], ?_, hm₀.stepR _ (hstep_vis 0)⟩
      rw [List.reduceOption_append, hred₀, List.nil_append, take_succ', take_zero, List.nil_append]
      rfl
    | succ m ih =>
      obtain ⟨ν_eps, hred_eps, hm_eps⟩ := subsetAutomaton_eps_mTr (A := A) (i := i)
        (S₁ := S_post m) (S₂ := S_pre (m + 1))
        (fun q ⟨n, hn⟩ ↦ ⟨qPre n (m + 1), ⟨n, rfl⟩, hn ▸ htau_step n m⟩)
        (fun q ⟨n, hn⟩ ↦ ⟨qPost n m, ⟨n, rfl⟩, hn ▸ htau_step n m⟩)
      have hstep_pair : [(x ++ω omegaRepeat y hy) (m + 1)] ∈
          (subsetAutomaton A i).pairLang (S_post m) (S_post (m + 1)) := by
        rw [εBuchi.mem_pairLang_iff]
        refine ⟨ν_eps ++ [some ((x ++ω omegaRepeat y hy) (m + 1))], ?_,
          hm_eps.stepR _ (hstep_vis (m + 1))⟩
        rw [List.reduceOption_append, hred_eps, List.nil_append]
        rfl
      rw [take_succ']
      exact pairLang_append ih hstep_pair
  -- Segment path from `S_pre a` to `S_post (b - 1)` for `a < b`
  have hpath_seg : ∀ a b, a < b → (x ++ω omegaRepeat y hy).extract a b ∈
      (subsetAutomaton A i).pairLang (S_pre a) (S_post (b - 1)) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      rw [εBuchi.mem_pairLang_iff]
      refine ⟨[some ((x ++ω omegaRepeat y hy) a)], ?_, .stepL (hstep_vis a) .refl⟩
      have hext : (x ++ω omegaRepeat y hy).extract a (a + 1) = [(x ++ω omegaRepeat y hy) a] := by
        apply List.ext_getElem (by simp)
        intro r hr1 _
        have hr0 : r = 0 := by simp at hr1; omega
        subst hr0
        simp [get_extract]
      rw [hext]
      rfl
    | succ b hab ih =>
      obtain ⟨ν_eps, hred_eps, hm_eps⟩ := subsetAutomaton_eps_mTr (A := A) (i := i)
        (S₁ := S_post (b - 1)) (S₂ := S_pre b)
        (fun q ⟨n, hn⟩ ↦ ⟨qPre n b, ⟨n, rfl⟩, by
          have h := htau_step n (b - 1)
          rw [show b - 1 + 1 = b by omega] at h
          exact hn ▸ h⟩)
        (fun q ⟨n, hn⟩ ↦ ⟨qPost n (b - 1), ⟨n, rfl⟩, by
          have h := htau_step n (b - 1)
          rw [show b - 1 + 1 = b by omega] at h
          exact hn ▸ h⟩)
      have hstep_pair : [(x ++ω omegaRepeat y hy) b] ∈
          (subsetAutomaton A i).pairLang (S_post (b - 1)) (S_post b) := by
        rw [εBuchi.mem_pairLang_iff]
        refine ⟨ν_eps ++ [some ((x ++ω omegaRepeat y hy) b)], ?_, hm_eps.stepR _ (hstep_vis b)⟩
        rw [List.reduceOption_append, hred_eps, List.nil_append]
        rfl
      have hext_split : (x ++ω omegaRepeat y hy).extract a (b + 1) =
          (x ++ω omegaRepeat y hy).extract a b ++ [(x ++ω omegaRepeat y hy) b] := by
        have h1 := extract_append_extract (x ++ω omegaRepeat y hy) (le_of_lt hab) (Nat.le_succ b)
        rw [← h1]
        congr 1
        apply List.ext_getElem (by simp)
        intro r hr1 _
        have hr0 : r = 0 := by simp at hr1; omega
        subst hr0
        simp [get_extract]
      rw [hext_split, show b + 1 - 1 = b by omega]
      exact pairLang_append ih hstep_pair
  -- Define `S_mid s = insert f₀ (S_pre (j₀ + s * δ₀))`, bridging via `f₀`
  let ts (s : ℕ) : ℕ := j₀ + s * δ₀
  let S_mid (s : ℕ) : NonemptySubset Q := ⟨insert f₀ (S_pre (ts s)).val, ⟨f₀, Set.mem_insert _ _⟩⟩
  have hpost_to_mid : ∀ s, [] ∈ (subsetAutomaton A i).pairLang (S_post (ts s - 1)) (S_mid s) := by
    intro s
    have hts_pos : 0 < ts s := by dsimp [ts]; omega
    obtain ⟨ν, hred, hm⟩ := subsetAutomaton_eps_mTr (A := A) (i := i)
      (S₁ := S_post (ts s - 1)) (S₂ := S_mid s)
      (fun q ⟨n, hn⟩ ↦ ⟨qPre n (ts s), Set.mem_insert_of_mem _ ⟨n, rfl⟩, by
        have h := htau_step n (ts s - 1)
        rw [show ts s - 1 + 1 = ts s by omega] at h
        exact hn ▸ h⟩)
      (fun q hq ↦ by
        rcases Set.mem_insert_iff.mp hq with rfl | ⟨n, rfl⟩
        · exact ⟨qPost 0 (ts s - 1), ⟨0, rfl⟩, (hlasso₀ s).1⟩
        · exact ⟨qPost n (ts s - 1), ⟨n, rfl⟩, by
            have h := htau_step n (ts s - 1)
            rw [show ts s - 1 + 1 = ts s by omega] at h
            exact h⟩)
    exact (subsetAutomaton A i).mem_pairLang_iff _ _ _ |>.mpr ⟨ν, hred, hm⟩
  have hmid_to_pre : ∀ s, [] ∈ (subsetAutomaton A i).pairLang (S_mid s) (S_pre (ts s)) := by
    intro s
    obtain ⟨ν, hred, hm⟩ := subsetAutomaton_eps_mTr (A := A) (i := i)
      (S₁ := S_mid s) (S₂ := S_pre (ts s))
      (fun q hq ↦ by
        rcases Set.mem_insert_iff.mp hq with rfl | hq_pre
        · exact ⟨qPre 0 (ts s), ⟨0, rfl⟩, (hlasso₀ s).2.1⟩
        · exact ⟨q, hq_pre, .refl⟩)
      (fun q hq ↦ ⟨q, Set.mem_insert_of_mem _ hq, .refl⟩)
    exact (subsetAutomaton A i).mem_pairLang_iff _ _ _ |>.mpr ⟨ν, hred, hm⟩
  -- Pigeonhole on `S_mid s`
  obtain ⟨s₁, s₂, hs_ne, hS_mid_eq⟩ := Finite.exists_ne_map_eq_of_infinite S_mid
  wlog hs_lt : s₁ < s₂ generalizing s₁ s₂
  · exact this s₂ s₁ hs_ne.symm hS_mid_eq.symm (by omega)
  let q' := S_mid s₁
  let u₁ := (x ++ω omegaRepeat y hy).take (ts s₁)
  let u₂ := (x ++ω omegaRepeat y hy).extract (ts s₁) (ts s₂)
  have hts_lt : ts s₁ < ts s₂ := by
    dsimp [ts]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hs_lt hδ₀_pos) _
  have hu₂_ne : u₂ ≠ [] := by
    rw [ne_eq, extract_eq_nil_iff]
    omega
  have hu₂_len : u₂.length = (s₂ - s₁) * δ₀ := by
    dsimp [u₂, ts]
    rw [length_extract]
    have hmul : s₂ * δ₀ - s₁ * δ₀ = (s₂ - s₁) * δ₀ := (Nat.sub_mul s₂ s₁ δ₀).symm
    omega
  have hy_dvd_u₂ : y.length ∣ u₂.length := by
    rw [hu₂_len]
    exact dvd_mul_of_dvd_right hy_dvd_δ₀ _
  have hw''_decomp : x ++ω omegaRepeat y hy = u₁ ++ω omegaRepeat u₂ hu₂_ne := by
    apply ωSequence.ext; intro m
    by_cases hm : m < ts s₁
    · symm
      rw [get_append_left m u₁ _ (by dsimp [u₁]; rw [length_take]; exact hm)]
      exact take_get _ _ _ _
    · push Not at hm
      have hlen₁ : u₁.length = ts s₁ := length_take _ _
      have hts1_ge_x : x.length ≤ ts s₁ := by dsimp [ts]; omega
      conv_lhs => rw [get_append_right' (by omega), omegaRepeat_get]
      conv_rhs => rw [get_append_right' (by omega), hlen₁, omegaRepeat_get]
      have hmod_lt : (m - ts s₁) % u₂.length < ts s₂ - ts s₁ := by
        have hlu2 : u₂.length = ts s₂ - ts s₁ := length_extract
        exact hlu2 ▸ Nat.mod_lt _ (List.length_pos_iff.mpr hu₂_ne)
      dsimp only [u₂]; rw [get_extract hmod_lt]
      conv_rhs => rw [get_append_right' (by omega), omegaRepeat_get]
      congr 1
      obtain ⟨q_u2, hq_u2⟩ := hy_dvd_u₂
      have hdiv_add : m - ts s₁ = ((m - ts s₁) / u₂.length) * u₂.length + (m - ts s₁) % u₂.length :=
        (Nat.div_add_mod' (m - ts s₁) u₂.length).symm
      have hsub_eq : m - x.length = (ts s₁ + (m - ts s₁) % u₂.length - x.length) +
          (((m - ts s₁) / u₂.length) * q_u2) * y.length := by
        have h1 : ((m - ts s₁) / u₂.length) * u₂.length =
            (((m - ts s₁) / u₂.length) * q_u2) * y.length := by rw [hq_u2]; ring
        omega
      rw [hsub_eq, Nat.add_mul_mod_self_right]
  have hdrop_u₂ : (x ++ω omegaRepeat y hy).drop (ts s₁) = omegaRepeat u₂ hu₂_ne := by
    apply ωSequence.ext; intro r
    rw [get_drop, hw''_decomp, ← length_take (ts s₁) (x ++ω omegaRepeat y hy), get_append_right]
  -- Verify `u₁ ∈ A'.pairLang S_start q'` and `u₂ ∈ A'.pairLang q' q'`
  have hu₁_pair : u₁ ∈ (subsetAutomaton A i).pairLang S_start q' := by
    have hts1_pos : 0 < ts s₁ := by dsimp [ts]; omega
    have h1 := hpath_to_post (ts s₁ - 1)
    rw [show ts s₁ - 1 + 1 = ts s₁ by omega] at h1
    simpa [u₁] using pairLang_append h1 (hpost_to_mid s₁)
  have hu₂_pair : u₂ ∈ (subsetAutomaton A i).pairLang q' q' := by
    have h1 := pairLang_append (hmid_to_pre s₁) (hpath_seg (ts s₁) (ts s₂) hts_lt)
    have h2 := pairLang_append h1 (hpost_to_mid s₂)
    rw [List.nil_append, List.append_nil, ← hS_mid_eq] at h2
    exact h2
  -- For every `q ∈ q'.val`, build a rotatable block lasso on `u₂`
  have hq_lasso : ∀ q : q'.val, ∃ (m p : ℕ) (cyc_st : ℕ → Q), 0 < p ∧
      (∀ P, m ≤ P → (List.replicate P u₂).flatten ∈ pairProjLang A i q.1 (cyc_st ((P - m) % p))) ∧
      (∀ d < p, (List.replicate p u₂).flatten ∈ cycleLang A i (cyc_st d)) := by
    rintro ⟨q, hq⟩
    rcases Set.mem_insert_iff.mp hq with hqf | ⟨n, rfl⟩
    · subst hqf
      refine exists_block_lasso_rotatable A i q u₂ hu₂_ne (w₀.drop (ts s₁)) ?_ (hlasso₀ s₁).2.2
      have hmd : (w₀.drop (ts s₁)).map (projectFO i) = (w₀.map (projectFO i)).drop (ts s₁) := rfl
      rw [hmd, hproj₀, hdrop_u₂]
    · refine exists_block_lasso_rotatable A i (qPre n (ts s₁)) u₂ hu₂_ne
        ((wF n).drop (ts s₁)) ?_ ?_
      · have hmd : ((wF n).drop (ts s₁)).map (projectFO i) =
            ((wF n).map (projectFO i)).drop (ts s₁) := rfl
        rw [hmd, hprojF n, hdrop_u₂]
      · rw [εBuchi.mem_languageFrom_iff]
        have hreads_n : ReadsWord (μsF n) (wF n) := ⟨idxF n, hmonoF n, hvalF n, hrangeF n⟩
        have hdrop_n := (hreads_n.drop_at (idxF n (ts s₁))).1
        rw [reduceOption_take_idx_length (hmonoF n) (hvalF n) (hrangeF n) (ts s₁)] at hdrop_n
        refine ⟨(ssF n).drop (idxF n (ts s₁)), (μsF n).drop (idxF n (ts s₁)),
          ⟨by simp [qPre], fun r ↦ by
              simpa [Nat.add_assoc] using (hrunF n).2.1.trans (idxF n (ts s₁) + r),
            hdrop_n⟩, (drop_frequently_iff_frequently _).mpr (hrunF n).2.2⟩
  choose m_of p_of cyc_st_of hp_pos_of hpref_of hcyc_of using hq_lasso
  -- Pick a common block multiple `P > 0` with `m_of q ≤ P` and `p_of q ∣ P` for all `q ∈ q'.val`
  have : Fintype q'.val := Fintype.ofFinite q'.val
  let L_prod : ℕ := Finset.univ.prod (fun q : q'.val ↦ p_of q)
  have hL_pos : 0 < L_prod := Finset.prod_pos fun q _ ↦ hp_pos_of q
  have hL_dvd : ∀ q : q'.val, p_of q ∣ L_prod := fun q ↦
    Finset.dvd_prod_of_mem (fun q : q'.val ↦ p_of q) (Finset.mem_univ q)
  let M_max : ℕ := Finset.univ.sup (fun q : q'.val ↦ m_of q)
  let P : ℕ := (M_max + 1) * L_prod
  have hP_pos : 0 < P := Nat.mul_pos (Nat.succ_pos M_max) hL_pos
  have hP_ge : ∀ q : q'.val, m_of q ≤ P := fun q ↦ by
    have hm_le : m_of q ≤ M_max := Finset.le_sup (f := fun q : q'.val ↦ m_of q) (Finset.mem_univ q)
    have h1 : M_max + 1 ≤ P := Nat.le_mul_of_pos_right (M_max + 1) hL_pos
    omega
  have hP_dvd : ∀ q : q'.val, p_of q ∣ P := fun q ↦ dvd_mul_of_dvd_right (hL_dvd q) (M_max + 1)
  -- Define the fixed cycle-state map `f : Q → Q`
  let f : Q → Q := fun q ↦
    if hq : q ∈ q'.val then cyc_st_of ⟨q, hq⟩ ((P - m_of ⟨q, hq⟩) % p_of ⟨q, hq⟩) else q
  -- Show `(List.replicate P u₂).flatten ∈ repairedLangU' A i q' f`
  have hrep_mem : (List.replicate P u₂).flatten ∈ repairedLangU' A i q' f := by
    rw [mem_repairedLangU'_iff]
    refine ⟨pairLang_replicate hu₂_pair P, fun q hq ↦ ?_⟩
    have hf_eq : f q = cyc_st_of ⟨q, hq⟩ ((P - m_of ⟨q, hq⟩) % p_of ⟨q, hq⟩) := by
      simp [f, hq]
    rw [hf_eq]
    refine ⟨hpref_of ⟨q, hq⟩ P (hP_ge ⟨q, hq⟩), ?_⟩
    obtain ⟨k_mul, hk_mul⟩ := hP_dvd ⟨q, hq⟩
    have hk_pos : 0 < k_mul := by
      by_contra h0
      have hk0 : k_mul = 0 := by omega
      rw [hk0, mul_zero] at hk_mul
      omega
    have hcyc_base := hcyc_of ⟨q, hq⟩ ((P - m_of ⟨q, hq⟩) % p_of ⟨q, hq⟩)
      (Nat.mod_lt _ (hp_pos_of ⟨q, hq⟩))
    have hcyc_rep := cycleLang_replicate hcyc_base hk_pos
    have hrep_eq : (List.replicate k_mul (List.replicate (p_of ⟨q, hq⟩) u₂).flatten).flatten =
        (List.replicate P u₂).flatten := by
      rw [hk_mul, Nat.mul_comm]
      clear hk_mul hk_pos hcyc_rep
      induction k_mul with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul,
          Nat.add_comm (k * p_of ⟨q, hq⟩), replicate_add_flatten]
    rwa [hrep_eq] at hcyc_rep
  -- Conclude `x ++ω omegaRepeat y hy ∈ (repairedUniversalAutomaton A i).language`
  rw [mem_repairedUniversalAutomaton_language_iff]
  refine ⟨q', ⟨f₀, Set.mem_insert _ _, hf₀_acc⟩, f, S_start, hS_start_mem, u₁, hu₁_pair,
    omegaRepeat u₂ hu₂_ne, ?_, hw''_decomp.symm⟩
  rw [← omegaRepeat_replicate_flatten u₂ hu₂_ne hP_pos, omegaRepeat_eq_const_flatten]
  exact ωLanguage.mem_omegaPow.mpr ⟨ωSequence.const (List.replicate P u₂).flatten, rfl,
    fun _ ↦ ⟨hrep_mem, replicate_flatten_ne_nil hP_pos hu₂_ne⟩⟩

/-- Literal Theorem 2 (`main.tex:1002-1013`): for the paper's literal automaton
`universalAutomaton`, every ultimately periodic word satisfying `HasRunAt A i n w''` for all `n`
is accepted (under the standing valid-encoding assumption `AtMostOneOnTape A i`). -/
theorem theorem_two_literal [Finite Q] (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (huniq : AtMostOneOnTape A i) (w'' : ωSequence (TapeSymbol k l))
    (hup : IsUltimatelyPeriodic w'') (hall : ∀ n, HasRunAt A i n w'') :
    w'' ∈ (universalAutomaton A i).language :=
  repairedUniversalAutomaton_language_le_universalAutomaton A i
    (theorem_two_repaired A i huniq w'' hup hall)

/-- Main language equality theorem (`main.tex:797-798, 903-915`, repaired): for any relational
structure `S`, formula `φ`, and finite-state Büchi `ε`-automaton `A` recognizing `L_φ`, the
repaired universal-quantification automaton `repairedUniversalAutomaton A i` recognizes exactly
`L_{∀ x_i φ}`. -/
theorem repairedUniversalAutomaton_language_eq {ι : Type*} (S : RelStructure ι)
    [Finite Q] (A : εBuchi Q (TapeSymbol (k + 1) l)) (i : Fin (k + 1))
    (φ : Formula S.arity (k + 1) l) (hA : A.language = modelLang S φ) :
    (repairedUniversalAutomaton A i).language = modelLang S (.forallFO i φ) := by
  have hvalid_A : A.language ≤ validEncodingLang (k + 1) l := by
    rw [hA]
    exact modelLang_le_validEncodingLang S φ
  have huniq : AtMostOneOnTape A i := atMostOneOnTape_of_le_valid hvalid_A i
  have hreg_lhs : (repairedUniversalAutomaton A i).language.IsRegular := by
    have : Finite (AttachedState (NonemptySubset Q) (AcceptingSubset A × (Q → Q))
        (fun p ↦ NonemptySubset Q × (p.1.1.val → Q × (Q × Bool × Bool)))) := by
      infer_instance
    exact εBuchi.language_isRegular (repairedUniversalAutomaton A i)
  have hreg_rhs : (modelLang S (.forallFO i φ)).IsRegular := by
    have hreg_φ : (modelLang S φ).IsRegular := hA ▸ εBuchi.language_isRegular A
    have hreg_not : (modelLang S (.not φ)).IsRegular := by
      rw [modelLang_not]
      exact hreg_φ.compl.inf (validEncodingLang_isRegular (k + 1) l)
    have hreg_ex : (modelLang S (.existsFO i (.not φ))).IsRegular := by
      rw [modelLang_existsFO]
      exact omegaLanguage_isRegular_map hreg_not (projectFO i)
    rw [modelLang_forallFO_compl]
    exact hreg_ex.compl.inf (validEncodingLang_isRegular k l)
  apply eq_of_ultimatelyPeriodic_iff hreg_lhs hreg_rhs
  intro w'' hup
  have hiff_all : w'' ∈ modelLang S (.forallFO i φ) ↔ ∀ n, HasRunAt A i n w'' := by
    rw [modelLang_forallFO_eq_iInf]
    simp only [ωLanguage.mem_iInf, mem_modelSliceLang_iff, hasRunAt_iff, hA]
    constructor
    · intro hall n
      obtain ⟨I, hmem, rfl⟩ := hall n
      refine ⟨encodeInterp (I.insertFO i n), map_projectFO_encodeInterp_insertFO I i n, ?_, hmem⟩
      simp
    · intro hall n
      obtain ⟨w, hproj, hbit, hw⟩ := hall n
      obtain ⟨I', hsat, rfl⟩ := (mem_modelLang_iff S φ).mp hw
      have hfo : I'.fo i = n := by
        simp only [encodeInterp_fo, decide_eq_true_eq] at hbit
        exact hbit.symm
      refine ⟨I'.removeFO i, ?_, ?_⟩
      · rw [← hfo, Interp.insertFO_removeFO]
        exact (mem_modelLang_iff S φ).mpr ⟨I', hsat, rfl⟩
      · rw [← hproj, ← map_projectFO_encodeInterp_insertFO (I'.removeFO i) i (I'.fo i),
          Interp.insertFO_removeFO]
  rw [hiff_all]
  exact ⟨fun hw ↦ theorem_one_repaired A i w'' hw,
    fun hall ↦ theorem_two_repaired A i huniq w'' hup hall⟩

end TheoremTwoAndEquality

end Papers.arxiv_2306_04210
