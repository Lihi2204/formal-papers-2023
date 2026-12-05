module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.Complexity
public import Papers.arxiv_2309_12059.MatchingPolyTime
import Papers.arxiv_2309_12059.ForkGadget
import Papers.arxiv_2309_12059.TriangleGadget
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Bipartite matching soundness and triangle-tripath `C_q^k` lower bound (Section 10)

This module proves the bipartite-matching properties (`Proposition 10.2`, `Proposition 10.3`,
`Theorem 10.4`) and the lower bound against the greedy fixpoint algorithm `C_q^k` for any
two-way deterministic query admitting a nice triangle-tripath (`Theorem 10.1`).

## Main results

* `prop_matching_under_approx`: `Proposition 10.2` (`main.tex:1101-1104`).
* `thm_triangle_query_ptime`: `Proposition 10.3` (`main.tex:1111-1114`).
* `cor_clique_query_is_ptime`: `Theorem 10.4` (`main.tex:1122-1124`).
* `thm_triangle_tripath_lower_bound_of_nice`: `Theorem 10.1` (`main.tex:1053-1056`) given a nice
  triangle-tripath over `ℕ`.
-/

public section

namespace Papers.arxiv_2309_12059

open Cslib.Complexity

/-! ### Bipartite matching under-approximation and clique-databases (`Prop 10.2`, `10.3`, `10.4`) -/

/-- `Proposition 10.2` (`main.tex:1101-1104`): `¬Matching q D` is always an under-approximation of
`Certain q D`. -/
theorem prop_matching_under_approx {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {D : Database α S.arity} (h : ¬Matching q D) : Certain q D := by
  classical
  by_contra hnc
  apply h
  rw [certain_iff] at hnc
  push Not at hnc
  rcases hnc with ⟨r, hr, hnosol⟩
  have hr_sub := (isRepair_iff.mp hr).1
  have hr_cov := (isRepair_iff.mp hr).2.2
  have hpick_ex : ∀ κ : {k // k ∈ blockKeys S D},
      ∃ a : {x : Fact α S.arity // x ∈ D}, a.1 ∈ r ∧ bkey S a.1 = κ.1 := by
    intro ⟨κ, hκ⟩
    rcases Finset.mem_image.mp hκ with ⟨d, hdD, rfl⟩
    obtain ⟨a, ha_r, hkeq⟩ := hr_cov d hdD
    exact ⟨⟨a, hr_sub ha_r⟩, ha_r, hkeq.symm⟩
  let pick : {k // k ∈ blockKeys S D} → {x : Fact α S.arity // x ∈ D} :=
    fun κ => (hpick_ex κ).choose
  have hpick_r : ∀ κ, (pick κ).1 ∈ r := fun κ => (hpick_ex κ).choose_spec.1
  have hpick_k : ∀ κ, bkey S (pick κ).1 = κ.1 := fun κ => (hpick_ex κ).choose_spec.2
  refine ⟨fun κ => cliqueSet q D (pick κ), ?_, fun κ => ⟨pick κ, hpick_k κ, rfl, ?_⟩⟩
  · intro κ₁ κ₂ hfeq
    dsimp only at hfeq
    by_contra hne
    have hkeq_ne : ¬KeyEq S (pick κ₁).1 (pick κ₂).1 := fun hkeq =>
      hne (Subtype.ext (by rw [← hpick_k κ₁, ← hpick_k κ₂]; exact hkeq))
    have ha_ne : (pick κ₁).1 ≠ (pick κ₂).1 := fun heq => hkeq_ne (congrArg (bkey S) heq)
    by_cases hqc : IsQuasiClique q D ((SolGraph q D).connectedComponentMk (pick κ₁))
    · have ha2_mem : (pick κ₂).1 ∈ cliqueSet q D (pick κ₁) :=
        hfeq ▸ mem_cliqueSet_self (pick κ₂)
      obtain ⟨hb, hcc⟩ := (mem_cliqueSet_iff_of_isQuasiClique hqc).mp ha2_mem
      have hunord : MatchesUnord q (pick κ₁).1 (pick κ₂).1 :=
        hqc (pick κ₁) (pick κ₂) rfl hcc hkeq_ne
      rcases hunord with hm | hm
      · exact hnosol ⟨(pick κ₁).1, hpick_r κ₁, (pick κ₂).1, hpick_r κ₂, hm⟩
      · exact hnosol ⟨(pick κ₂).1, hpick_r κ₂, (pick κ₁).1, hpick_r κ₁, hm⟩
    · have ha2_mem : (pick κ₂).1 ∈ cliqueSet q D (pick κ₁) :=
        hfeq ▸ mem_cliqueSet_self (pick κ₂)
      rw [cliqueSet_eq_singleton_of_not_isQuasiClique hqc, Finset.mem_singleton] at ha2_mem
      exact ha_ne ha2_mem.symm
  · intro hself
    exact hnosol ⟨(pick κ).1, hpick_r κ, (pick κ).1, hpick_r κ, hself⟩

/-- `Proposition 10.3` (`main.tex:1111-1114`): on a clique-database `D`, `¬Matching q D` coincides
with `Certain q D`. -/
theorem thm_triangle_query_ptime {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {D : Database α S.arity} (hcl : IsCliqueDatabase q D) :
    ¬Matching q D ↔ Certain q D := by
  classical
  refine ⟨prop_matching_under_approx, fun hcert hm => ?_⟩
  rcases hm with ⟨f, hf_inj, hpick⟩
  let a : {κ // κ ∈ blockKeys S D} → {x : Fact α S.arity // x ∈ D} :=
    fun κ => (hpick κ).choose
  have ha_k : ∀ κ, bkey S (a κ).1 = κ.1 := fun κ => (hpick κ).choose_spec.1
  have ha_f : ∀ κ, f κ = cliqueSet q D (a κ) := fun κ => (hpick κ).choose_spec.2.1
  have ha_ns : ∀ κ, ¬MatchesPair q (a κ).1 (a κ).1 := fun κ => (hpick κ).choose_spec.2.2
  let r : Database α S.arity := Finset.univ.image fun κ => (a κ).1
  have hr : IsRepair S D r := by
    rw [isRepair_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨κ, -, rfl⟩
      exact (a κ).2
    · intro x hx y hy hkeq
      rcases Finset.mem_image.mp hx with ⟨κ₁, -, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨κ₂, -, rfl⟩
      have hκ : κ₁ = κ₂ := Subtype.ext (by rw [← ha_k κ₁, ← ha_k κ₂]; exact hkeq)
      subst hκ; rfl
    · intro d hd
      let κ : {k // k ∈ blockKeys S D} := ⟨bkey S d, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
      exact ⟨(a κ).1, Finset.mem_image.mpr ⟨κ, Finset.mem_univ _, rfl⟩, (ha_k κ).symm⟩
  rcases hcert r hr with ⟨x, hx, y, hy, hxy⟩
  rcases Finset.mem_image.mp hx with ⟨κ₁, -, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨κ₂, -, rfl⟩
  by_cases hκ : κ₁ = κ₂
  · subst hκ; exact ha_ns κ₁ hxy
  · have hne_a : a κ₁ ≠ a κ₂ := fun heq =>
      hκ (Subtype.ext ((ha_k κ₁).symm.trans
        ((congrArg (fun u => bkey S u.1) heq).trans (ha_k κ₂))))
    have hadj : (SolGraph q D).Adj (a κ₁) (a κ₂) := ⟨hne_a, Or.inl hxy⟩
    have hcc : (SolGraph q D).connectedComponentMk (a κ₁) =
        (SolGraph q D).connectedComponentMk (a κ₂) :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    have hfeq : f κ₁ = f κ₂ := by
      rw [ha_f κ₁, ha_f κ₂]
      exact cliqueSet_eq_of_isQuasiClique_eq (hcl _) hcc
    exact hκ (hf_inj hfeq)

/-- `Theorem 10.4` (`main.tex:1122-1124`): if `q` is a clique-query, then
`CertainLang q = (MatchingLang q)ᶜ`, and thus `CertainLang q ∈ P`. -/
theorem cor_clique_query_is_ptime {S : Schema} {q : Query S} (hcl : IsCliqueQuery q) :
    CertainLang q = (MatchingLang q)ᶜ ∧ CertainLang q ∈ P (encDB S.arity) := by
  have heq : CertainLang q = (MatchingLang q)ᶜ := by
    ext L
    exact (thm_triangle_query_ptime (hcl L.toFinset)).symm
  exact ⟨heq, heq ▸ compl_mem_P (matching_mem_P q)⟩

/-! ### Solution-free partial repairs and `¬CertK q k (triGridDB ...).toFinset` -/

private def cellPick0 {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (σ : ℕ → ℕ) : List (Fact ℕ S.arity) :=
  [σ ∘ T.u₀] ++
  (T.stem.tail.map fun p => σ ∘ p.1) ++
  ((T.leftBranch.take (T.leftBranch.length - 1)).map fun p => σ ∘ p.1) ++
  ((T.rightBranch.take (T.rightBranch.length - 1)).map fun p => σ ∘ p.1)

private def cellPick1 {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (σ : ℕ → ℕ) : List (Fact ℕ S.arity) :=
  (T.stem.tail.map fun p => σ ∘ p.2) ++
  (T.leftBranch.map fun p => σ ∘ p.2) ++
  ((T.rightBranch.take (T.rightBranch.length - 1)).map fun p => σ ∘ p.1)

private def cellPick2 {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (σ : ℕ → ℕ) : List (Fact ℕ S.arity) :=
  (T.stem.tail.map fun p => σ ∘ p.2) ++
  ((T.leftBranch.take (T.leftBranch.length - 1)).map fun p => σ ∘ p.1) ++
  (T.rightBranch.map fun p => σ ∘ p.2)

private def chainPick {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ k : ℕ) (iStar : Fin (k + 2)) (j : Fin (k + 1)) : List (Fact ℕ S.arity) :=
  let cells := (List.finRange (k + 2)).flatMap fun i =>
    let σ := triSubst x y z c₀ c₁ c₂ i.1 j.1
    if i.1 < iStar.1 then
      if i.1 % 2 = 0 then cellPick1 T σ else cellPick0 T σ
    else if i = iStar then
      cellPick2 T σ
    else
      if i.1 % 2 = 0 then cellPick0 T σ else cellPick1 T σ
  let dL := dummyFact S 0 0 j.1 (triSubst x y z c₀ c₁ c₂ 0 j.1 ∘ T.u₀)
  let σR := triSubst x y z c₀ c₁ c₂ (k + 1) j.1
  let dR := if (k + 1) % 2 = 0 then dummyFact S 1 (k + 1) j.1 (σR ∘ T.u₁)
    else dummyFact S 1 (k + 1) j.1 (σR ∘ T.u₀)
  dL :: dR :: cells

private def gridRepair {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ k : ℕ) (f : Fin (k + 1) → Fin (k + 2)) : Database ℕ S.arity :=
  ((List.finRange (k + 1)).flatMap fun j => chainPick T x y z c₀ c₁ c₂ k (f j) j).toFinset

private theorem cellPick_nosol {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (mode : Fin 3) (σ : ℕ → ℕ)
    {a₀ b₀ : Fact ℕ S.arity}
    (ha : σ ∘ a₀ ∈ match mode with | 0 => cellPick0 T σ | 1 => cellPick1 T σ | 2 => cellPick2 T σ)
    (hb : σ ∘ b₀ ∈ match mode with | 0 => cellPick0 T σ | 1 => cellPick1 T σ | 2 => cellPick2 T σ)
    (hσ : Function.Injective σ) :
    (a₀, b₀) ∉ T.enforcedPairs ∧ ¬(a₀ = T.f ∧ b₀ = T.d) ∧ ¬(a₀ = T.d ∧ b₀ = T.f) := by
  have hcomp_inj : ∀ u v : Fact ℕ S.arity, σ ∘ u = σ ∘ v → u = v := fun u v h =>
    funext fun p => hσ (congrFun h p)
  have hmem_map : ∀ {L : List (Fact ℕ S.arity × Fact ℕ S.arity)} {g : _ → Fact ℕ S.arity}
      {u : Fact ℕ S.arity}, σ ∘ u ∈ L.map (fun p => σ ∘ g p) → ∃ p ∈ L, u = g p := by
    intro L g u h
    rcases List.mem_map.mp h with ⟨p, hp, heq⟩
    exact ⟨p, hp, (hcomp_inj _ _ heq).symm⟩
  have hslot_spec : ∀ u,
      σ ∘ u ∈ (match mode with | 0 => cellPick0 T σ | 1 => cellPick1 T σ | 2 => cellPick2 T σ) →
      ∃ s : Fin 3 × ℕ, slotKey T s = some (bkey S u) ∧
        (mode = 0 →
          (∀ i (hi : i < T.stem.length), 0 < i → s = (0, i) → u ≠ (T.stem[i]'hi).2) ∧
          (∀ i (hi : i < T.leftBranch.length), s = (1, i) → u ≠ (T.leftBranch[i]'hi).2) ∧
          (∀ i (hi : i < T.rightBranch.length), s = (2, i) → u ≠ (T.rightBranch[i]'hi).2)) ∧
        (mode = 1 →
          (∀ i (hi : i < T.stem.length), s = (0, i) → u ≠ (T.stem[i]'hi).1) ∧
          (∀ i (hi : i + 1 < T.leftBranch.length), s = (1, i) →
            u ≠ (T.leftBranch[i]'(by omega)).1) ∧
          (∀ i (hi : i < T.rightBranch.length), s = (2, i) → u ≠ (T.rightBranch[i]'hi).2)) ∧
        (mode = 2 →
          (∀ i (hi : i < T.stem.length), s = (0, i) → u ≠ (T.stem[i]'hi).1) ∧
          (∀ i (hi : i < T.leftBranch.length), s = (1, i) → u ≠ (T.leftBranch[i]'hi).2) ∧
          (∀ i (hi : i + 1 < T.rightBranch.length), s = (2, i) →
            u ≠ (T.rightBranch[i]'(by omega)).1)) := by
    intro u hu
    fin_cases mode
    · unfold cellPick0 at hu; simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with ((h0 | hs) | hL) | hR
      · have rfl_u := hcomp_inj _ _ h0; subst rfl_u
        refine ⟨(0, 0), slotKey_stem T (by have := T.stem_len; omega),
          fun _ => ⟨fun _ _ hp h => by simp at h; omega, fun _ _ h => by simp at h,
            fun _ _ h => by simp at h⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_map hs
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_tail] at hk; rw [List.getElem_tail]
        refine ⟨(0, k + 1), slotKey_stem T (by omega),
          fun _ => ⟨fun i hi _ h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.stem_blocks (k + 1) hi (by omega)).2,
            fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_map hL
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_take] at hk; rw [List.getElem_take]
        have hk1 : k + 1 < T.leftBranch.length := by omega
        refine ⟨(1, k), (T.left_blocks k (by omega) hk1).1.symm ▸ slotKey_left T (by omega),
          fun _ => ⟨fun _ _ _ h => by simp at h,
            fun i _ h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.left_blocks k (by omega) hk1).2,
            fun _ _ h => by simp at h⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_map hR
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_take] at hk; rw [List.getElem_take]
        have hk1 : k + 1 < T.rightBranch.length := by omega
        refine ⟨(2, k), (T.right_blocks k (by omega) hk1).1.symm ▸ slotKey_right T (by omega),
          fun _ => ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h,
            fun i _ h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.right_blocks k (by omega) hk1).2⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · unfold cellPick1 at hu; simp only [List.mem_append] at hu
      rcases hu with (hs | hL) | hR
      · obtain ⟨p, hp, rfl⟩ := hmem_map hs
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_tail] at hk; rw [List.getElem_tail]
        have hk1 : k + 1 < T.stem.length := by omega
        refine ⟨(0, k + 1), (T.stem_blocks (k + 1) hk1 (by omega)).1 ▸ slotKey_stem T hk1,
          fun h => absurd h (by decide),
          fun _ => ⟨fun i _ h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.stem_blocks (k + 1) hk1 (by omega)).2.symm,
            fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩,
          fun h => absurd h (by decide)⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_map hL
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        refine ⟨(1, k), slotKey_left T hk, fun h => absurd h (by decide),
          fun _ => ⟨fun _ _ h => by simp at h,
            fun i hi h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.left_blocks k hk hi).2.symm,
            fun _ _ h => by simp at h⟩,
          fun h => absurd h (by decide)⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_map hR
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_take] at hk; rw [List.getElem_take]
        have hk1 : k + 1 < T.rightBranch.length := by omega
        refine ⟨(2, k), (T.right_blocks k (by omega) hk1).1.symm ▸ slotKey_right T (by omega),
          fun h => absurd h (by decide),
          fun _ => ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h,
            fun i _ h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.right_blocks k (by omega) hk1).2⟩,
          fun h => absurd h (by decide)⟩
    · unfold cellPick2 at hu; simp only [List.mem_append] at hu
      rcases hu with (hs | hL) | hR
      · obtain ⟨p, hp, rfl⟩ := hmem_map hs
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_tail] at hk; rw [List.getElem_tail]
        have hk1 : k + 1 < T.stem.length := by omega
        refine ⟨(0, k + 1), (T.stem_blocks (k + 1) hk1 (by omega)).1 ▸ slotKey_stem T hk1,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨fun i _ h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.stem_blocks (k + 1) hk1 (by omega)).2.symm,
            fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_map hL
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.length_take] at hk; rw [List.getElem_take]
        have hk1 : k + 1 < T.leftBranch.length := by omega
        refine ⟨(1, k), (T.left_blocks k (by omega) hk1).1.symm ▸ slotKey_left T (by omega),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨fun _ _ h => by simp at h,
            fun i _ h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.left_blocks k (by omega) hk1).2,
            fun _ _ h => by simp at h⟩⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_map hR
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        refine ⟨(2, k), slotKey_right T hk,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h,
            fun i hi h => by
              simp only [Prod.mk.injEq, true_and] at h; subst h
              exact (T.right_blocks k hk hi).2.symm⟩⟩
  obtain ⟨sa, hsa, ha0, ha1, ha2⟩ := hslot_spec a₀ ha
  obtain ⟨sb, hsb, hb0, hb1, hb2⟩ := hslot_spec b₀ hb
  have hkill_s1 : ∀ {u s}, slotKey T s = some (bkey S u) →
      (∀ i (hi : i < T.stem.length), s = (0, i) → u ≠ (T.stem[i]'hi).1) →
      ∀ i (hi : i < T.stem.length), u ≠ (T.stem[i]'hi).1 :=
    fun hs hforb i hi heq => hforb i hi (slotKey_inj T hs (heq ▸ slotKey_stem T hi)) heq
  have hkill_s2 : ∀ {u s}, slotKey T s = some (bkey S u) →
      (∀ i (hi : i < T.stem.length), 0 < i → s = (0, i) → u ≠ (T.stem[i]'hi).2) →
      ∀ i (hi : i < T.stem.length), 0 < i → u ≠ (T.stem[i]'hi).2 :=
    fun hs hforb i hi hp heq =>
      hforb i hi hp (slotKey_inj T hs (heq ▸ (T.stem_blocks i hi hp).1 ▸ slotKey_stem T hi)) heq
  have hkill_l1 : ∀ {u s}, slotKey T s = some (bkey S u) →
      (∀ i (hi : i + 1 < T.leftBranch.length), s = (1, i) →
        u ≠ (T.leftBranch[i]'(by omega)).1) →
      ∀ i (hi : i + 1 < T.leftBranch.length), u ≠ (T.leftBranch[i]'(by omega)).1 :=
    fun hs hforb i hi heq => hforb i hi
      (slotKey_inj T hs (heq ▸ (T.left_blocks i (by omega) hi).1.symm ▸ slotKey_left T (by omega)))
      heq
  have hkill_l2 : ∀ {u s}, slotKey T s = some (bkey S u) →
      (∀ i (hi : i < T.leftBranch.length), s = (1, i) → u ≠ (T.leftBranch[i]'hi).2) →
      ∀ i (hi : i < T.leftBranch.length), u ≠ (T.leftBranch[i]'hi).2 :=
    fun hs hforb i hi heq => hforb i hi (slotKey_inj T hs (heq ▸ slotKey_left T hi)) heq
  have hkill_r1 : ∀ {u s}, slotKey T s = some (bkey S u) →
      (∀ i (hi : i + 1 < T.rightBranch.length), s = (2, i) →
        u ≠ (T.rightBranch[i]'(by omega)).1) →
      ∀ i (hi : i + 1 < T.rightBranch.length), u ≠ (T.rightBranch[i]'(by omega)).1 :=
    fun hs hforb i hi heq => hforb i hi
      (slotKey_inj T hs
        (heq ▸ (T.right_blocks i (by omega) hi).1.symm ▸ slotKey_right T (by omega))) heq
  have hkill_r2 : ∀ {u s}, slotKey T s = some (bkey S u) →
      (∀ i (hi : i < T.rightBranch.length), s = (2, i) → u ≠ (T.rightBranch[i]'hi).2) →
      ∀ i (hi : i < T.rightBranch.length), u ≠ (T.rightBranch[i]'hi).2 :=
    fun hs hforb i hi heq => hforb i hi (slotKey_inj T hs (heq ▸ slotKey_right T hi)) heq
  have hS_pos : T.stem.length - 1 < T.stem.length := by have := T.stem_len; omega
  have hL0 : 0 < T.leftBranch.length := by have := T.left_len; omega
  have hR0 : 0 < T.rightBranch.length := by have := T.right_len; omega
  fin_cases mode
  · refine ⟨fun henf => ?_,
      fun ⟨h1, _⟩ => hkill_r2 hsa (ha0 rfl).2.2 0 hR0 h1,
      fun ⟨h1, _⟩ => hkill_l2 hsa (ha0 rfl).2.1 0 hL0 h1⟩
    rcases T.mem_enforcedPairs_iff.mp henf with
      ⟨i, hlt, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨i, hlt, ⟨_, h2⟩ | ⟨h1, _⟩⟩ |
      ⟨i, hlt, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hkill_s2 hsb (hb0 rfl).1 (i + 1) hlt (by omega) h2
    · exact hkill_s2 hsa (ha0 rfl).1 (i + 1) hlt (by omega) h1
    · exact hkill_l2 hsb (hb0 rfl).2.1 (i + 1) hlt h2
    · exact hkill_l2 hsa (ha0 rfl).2.1 (i + 1) hlt h1
    · exact hkill_r2 hsb (hb0 rfl).2.2 (i + 1) hlt h2
    · exact hkill_r2 hsa (ha0 rfl).2.2 (i + 1) hlt h1
    · exact hkill_l2 hsa (ha0 rfl).2.1 0 hL0 h1
    · exact hkill_l2 hsb (hb0 rfl).2.1 0 hL0 h2
    · exact hkill_r2 hsb (hb0 rfl).2.2 0 hR0 h2
    · exact hkill_r2 hsa (ha0 rfl).2.2 0 hR0 h1
  · refine ⟨fun henf => ?_,
      fun ⟨h1, _⟩ => hkill_r2 hsa (ha1 rfl).2.2 0 hR0 h1,
      fun ⟨_, h2⟩ => hkill_r2 hsb (hb1 rfl).2.2 0 hR0 h2⟩
    rcases T.mem_enforcedPairs_iff.mp henf with
      ⟨i, hlt, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨i, hlt, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
      ⟨i, hlt, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hkill_s1 hsa (ha1 rfl).1 i (by omega) h1
    · exact hkill_s1 hsb (hb1 rfl).1 i (by omega) h2
    · exact hkill_l1 hsa (ha1 rfl).2.1 i hlt h1
    · exact hkill_l1 hsb (hb1 rfl).2.1 i hlt h2
    · exact hkill_r2 hsb (hb1 rfl).2.2 (i + 1) hlt h2
    · exact hkill_r2 hsa (ha1 rfl).2.2 (i + 1) hlt h1
    · exact hkill_s1 hsb (hb1 rfl).1 (T.stem.length - 1) hS_pos h2
    · exact hkill_s1 hsa (ha1 rfl).1 (T.stem.length - 1) hS_pos h1
    · exact hkill_r2 hsb (hb1 rfl).2.2 0 hR0 h2
    · exact hkill_r2 hsa (ha1 rfl).2.2 0 hR0 h1
  · refine ⟨fun henf => ?_,
      fun ⟨_, h2⟩ => hkill_l2 hsb (hb2 rfl).2.1 0 hL0 h2,
      fun ⟨h1, _⟩ => hkill_l2 hsa (ha2 rfl).2.1 0 hL0 h1⟩
    rcases T.mem_enforcedPairs_iff.mp henf with
      ⟨i, hlt, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨i, hlt, ⟨_, h2⟩ | ⟨h1, _⟩⟩ |
      ⟨i, hlt, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hkill_s1 hsa (ha2 rfl).1 i (by omega) h1
    · exact hkill_s1 hsb (hb2 rfl).1 i (by omega) h2
    · exact hkill_l2 hsb (hb2 rfl).2.1 (i + 1) hlt h2
    · exact hkill_l2 hsa (ha2 rfl).2.1 (i + 1) hlt h1
    · exact hkill_r1 hsa (ha2 rfl).2.2 i hlt h1
    · exact hkill_r1 hsb (hb2 rfl).2.2 i hlt h2
    · exact hkill_l2 hsa (ha2 rfl).2.1 0 hL0 h1
    · exact hkill_l2 hsb (hb2 rfl).2.1 0 hL0 h2
    · exact hkill_s1 hsa (ha2 rfl).1 (T.stem.length - 1) hS_pos h1
    · exact hkill_s1 hsb (hb2 rfl).1 (T.stem.length - 1) hS_pos h2

private theorem cellPick_subset_tripath {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (mode : Fin 3) (σ : ℕ → ℕ) {a : Fact ℕ S.arity}
    (ha : a ∈ match mode with | 0 => cellPick0 T σ | 1 => cellPick1 T σ | 2 => cellPick2 T σ) :
    ∃ a₀ ∈ T.toDatabase, a = σ ∘ a₀ := by
  fin_cases mode
  · unfold cellPick0 at ha; simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
    rcases ha with ((rfl | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact ⟨T.u₀, T.u₀_mem_toDatabase, rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      rw [List.length_tail] at hk; rw [List.getElem_tail]
      exact ⟨_, stem_fst_mem_toDatabase T (by omega), rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      rw [List.length_take] at hk; rw [List.getElem_take]
      exact ⟨_, left_fst_mem_toDatabase T (by omega), rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      rw [List.length_take] at hk; rw [List.getElem_take]
      exact ⟨_, right_fst_mem_toDatabase T (by omega), rfl⟩
  · unfold cellPick1 at ha; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      rw [List.length_tail] at hk; rw [List.getElem_tail]
      exact ⟨_, stem_snd_mem_toDatabase T (by omega) (by omega), rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      exact ⟨_, left_snd_mem_toDatabase T hk, rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      rw [List.length_take] at hk; rw [List.getElem_take]
      exact ⟨_, right_fst_mem_toDatabase T (by omega), rfl⟩
  · unfold cellPick2 at ha; simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      rw [List.length_tail] at hk; rw [List.getElem_tail]
      exact ⟨_, stem_snd_mem_toDatabase T (by omega) (by omega), rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      rw [List.length_take] at hk; rw [List.getElem_take]
      exact ⟨_, left_fst_mem_toDatabase T (by omega), rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      exact ⟨_, right_snd_mem_toDatabase T hk, rfl⟩

private theorem cellPick_covers_nonterm {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (mode : Fin 3) (σ : ℕ → ℕ) {a₀ : Fact ℕ S.arity} (ha₀ : a₀ ∈ T.toDatabase)
    (h0 : a₀ ≠ T.u₀) (h1 : a₀ ≠ T.u₁) (h2 : a₀ ≠ T.u₂) :
    ∃ u ∈ match mode with | 0 => cellPick0 T σ | 1 => cellPick1 T σ | 2 => cellPick2 T σ,
      KeyEq S u (σ ∘ a₀) := by
  have hcomp_keq : ∀ {u v : Fact ℕ S.arity}, KeyEq S u v → KeyEq S (σ ∘ u) (σ ∘ v) := by
    intro u v h; funext p; exact congrArg σ (congrFun h p)
  rcases classify_tripath_fact T ha₀ with
    rfl | ⟨i, hi, hpi, hst⟩ | ⟨i, hi, hL⟩ | rfl | ⟨i, hi, hR⟩ | rfl
  · exact absurd rfl h0
  · have hkeq_st := (T.stem_blocks i hi hpi).1
    have hidx : i - 1 < T.stem.tail.length := by rw [List.length_tail]; omega
    have hget : T.stem.tail[i - 1]'hidx = T.stem[i]'hi := by
      rw [List.getElem_tail]; congr 1; omega
    fin_cases mode
    · refine ⟨σ ∘ (T.stem[i]'hi).1, ?_, ?_⟩
      · unfold cellPick0
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.getElem_mem hidx, by rw [hget]⟩)))
      · rcases hst with rfl | rfl
        · rfl
        · exact hcomp_keq hkeq_st
    · refine ⟨σ ∘ (T.stem[i]'hi).2, ?_, ?_⟩
      · unfold cellPick1
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, List.getElem_mem hidx, by rw [hget]⟩))
      · rcases hst with rfl | rfl
        · exact hcomp_keq hkeq_st.symm
        · rfl
    · refine ⟨σ ∘ (T.stem[i]'hi).2, ?_, ?_⟩
      · unfold cellPick2
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, List.getElem_mem hidx, by rw [hget]⟩))
      · rcases hst with rfl | rfl
        · exact hcomp_keq hkeq_st.symm
        · rfl
  · have hkeq_L := (T.left_blocks i (by omega) hi).1
    have htk : i < (T.leftBranch.take (T.leftBranch.length - 1)).length := by
      rw [List.length_take]; omega
    have hget : (T.leftBranch.take (T.leftBranch.length - 1))[i]'htk = T.leftBranch[i]'(by omega) :=
      List.getElem_take
    fin_cases mode
    · refine ⟨σ ∘ (T.leftBranch[i]'(by omega)).1, ?_, ?_⟩
      · unfold cellPick0
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.getElem_mem htk, by rw [hget]⟩))
      · rcases hL with rfl | rfl
        · rfl
        · exact hcomp_keq hkeq_L
    · refine ⟨σ ∘ (T.leftBranch[i]'(by omega)).2, ?_, ?_⟩
      · unfold cellPick1
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
      · rcases hL with rfl | rfl
        · exact hcomp_keq hkeq_L.symm
        · rfl
    · refine ⟨σ ∘ (T.leftBranch[i]'(by omega)).1, ?_, ?_⟩
      · unfold cellPick2
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.getElem_mem htk, by rw [hget]⟩))
      · rcases hL with rfl | rfl
        · rfl
        · exact hcomp_keq hkeq_L
  · exact absurd rfl h1
  · have hkeq_R := (T.right_blocks i (by omega) hi).1
    have htk : i < (T.rightBranch.take (T.rightBranch.length - 1)).length := by
      rw [List.length_take]; omega
    have hget : (T.rightBranch.take (T.rightBranch.length - 1))[i]'htk =
        T.rightBranch[i]'(by omega) := List.getElem_take
    fin_cases mode
    · refine ⟨σ ∘ (T.rightBranch[i]'(by omega)).1, ?_, ?_⟩
      · unfold cellPick0
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.getElem_mem htk, by rw [hget]⟩)
      · rcases hR with rfl | rfl
        · rfl
        · exact hcomp_keq hkeq_R
    · refine ⟨σ ∘ (T.rightBranch[i]'(by omega)).1, ?_, ?_⟩
      · unfold cellPick1
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.getElem_mem htk, by rw [hget]⟩)
      · rcases hR with rfl | rfl
        · rfl
        · exact hcomp_keq hkeq_R
    · refine ⟨σ ∘ (T.rightBranch[i]'(by omega)).2, ?_, ?_⟩
      · unfold cellPick2
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
      · rcases hR with rfl | rfl
        · exact hcomp_keq hkeq_R.symm
        · rfl
  · exact absurd rfl h2

private theorem triGridDB_not_certK {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hy0 : y ∉ key S T.u₀) (hy1 : y ∉ key S T.u₁) (hy2 : y ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hsn : T.SolutionNice)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    (hc0 : c₀ ∈ key S T.u₀) (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1 : c₁ ∈ key S T.u₁) (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2 : c₂ ∈ key S T.u₂) (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    (k : ℕ) :
    ¬CertK q k (triGridDB T x y z c₀ c₁ c₂ k).toFinset := by
  obtain ⟨hL2, hR2, hu01, hu02, hu12, -⟩ := tripath_keys_distinct_of_nice T hx_d hz_f hx0 hx1 hx2
    hy0 hy1 hy2 hz0 hz1 hz2 hc0 hc0_u hc1 hc1_u hc2
  let D := (triGridDB T x y z c₀ c₁ c₂ k).toFinset
  -- Helper mode selection matching `chainPick`.
  let cellMode (iStar i : Fin (k + 2)) : Fin 3 :=
    if i.1 < iStar.1 then (if i.1 % 2 = 0 then 1 else 0)
    else if i = iStar then 2
    else (if i.1 % 2 = 0 then 0 else 1)
  have hchainPick_eq : ∀ iStar j a, a ∈ chainPick T x y z c₀ c₁ c₂ k iStar j ↔
      a = dummyFact S 0 0 j.1 (triSubst x y z c₀ c₁ c₂ 0 j.1 ∘ T.u₀) ∨
      a = (if (k + 1) % 2 = 0 then
            dummyFact S 1 (k + 1) j.1 (triSubst x y z c₀ c₁ c₂ (k + 1) j.1 ∘ T.u₁)
          else dummyFact S 1 (k + 1) j.1 (triSubst x y z c₀ c₁ c₂ (k + 1) j.1 ∘ T.u₀)) ∨
      ∃ i : Fin (k + 2), a ∈ match cellMode iStar i with
        | 0 => cellPick0 T (triSubst x y z c₀ c₁ c₂ i.1 j.1)
        | 1 => cellPick1 T (triSubst x y z c₀ c₁ c₂ i.1 j.1)
        | 2 => cellPick2 T (triSubst x y z c₀ c₁ c₂ i.1 j.1) := by
    intro iStar j a
    unfold chainPick
    simp only [List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro (rfl | rfl | ⟨i, hi⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · right; right; refine ⟨i, ?_⟩
        dsimp only [cellMode]; split_ifs at hi ⊢ <;> exact hi
    · rintro (rfl | rfl | ⟨i, hi⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · right; right; refine ⟨i, ?_⟩
        dsimp only [cellMode] at hi; split_ifs at hi ⊢ <;> exact hi
  have hrep_sub : ∀ f, gridRepair T x y z c₀ c₁ c₂ k f ⊆ D := by
    intro f a ha
    rw [gridRepair, List.mem_toFinset, List.mem_flatMap] at ha
    rcases ha with ⟨j, -, ha_ch⟩
    rw [mem_triGridDB_iff]
    rcases (hchainPick_eq (f j) j a).mp ha_ch with rfl | rfl | ⟨i, hi⟩
    · refine ⟨⟨0, by omega⟩, j, ?_⟩
      exact (mem_triCellFacts_iff T x y z c₀ c₁ c₂ k ⟨0, by omega⟩ j _).mpr
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine ⟨⟨k + 1, by omega⟩, j, ?_⟩
      exact (mem_triCellFacts_iff T x y z c₀ c₁ c₂ k ⟨k + 1, by omega⟩ j _).mpr
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · refine ⟨i, j, ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := cellPick_subset_tripath T (cellMode (f j) i) _ hi
      exact (mem_triCellFacts_iff T x y z c₀ c₁ c₂ k i j _).mpr
        (Or.inl ⟨a₀, mem_toDatabase_iff_tripathAllFacts.mp ha₀, rfl⟩)
  have hrep_chain : ∀ iStar j a, a ∈ chainPick T x y z c₀ c₁ c₂ k iStar j → factChain a = j.1 := by
    intro iStar j a ha
    rcases (hchainPick_eq iStar j a).mp ha with rfl | rfl | ⟨i, hi⟩
    · exact factChain_dummy htwd T.u₀
    · split_ifs
      · exact factChain_dummy htwd T.u₁
      · exact factChain_dummy htwd T.u₀
    · obtain ⟨a₀, ha₀, rfl⟩ := cellPick_subset_tripath T (cellMode iStar i) _ hi
      exact factChain_copy htwd hL2 hR2 hcond3 ha₀
  have hrep_nosol : ∀ f, ¬Satisfies q (gridRepair T x y z c₀ c₁ c₂ k f) := by
    intro f ⟨a, ha_r, b, hb_r, hsol⟩
    have ha_D := hrep_sub f ha_r; have hb_D := hrep_sub f hb_r
    rw [gridRepair, List.mem_toFinset, List.mem_flatMap] at ha_r hb_r
    rcases ha_r with ⟨j₁, -, ha_ch⟩; rcases hb_r with ⟨j₂, -, hb_ch⟩
    rcases (hchainPick_eq (f j₁) j₁ a).mp ha_ch with rfl | rfl | ⟨i₁, hi₁⟩
    · exact tri_dummy_no_sol_left htwd hb_D hsol
    · split_ifs at hsol <;> exact tri_dummy_no_sol_left htwd hb_D hsol
    · rcases (hchainPick_eq (f j₂) j₂ b).mp hb_ch with rfl | rfl | ⟨i₂, hi₂⟩
      · exact tri_dummy_no_sol_right htwd ha_D hsol
      · split_ifs at hsol <;> exact tri_dummy_no_sol_right htwd ha_D hsol
      · obtain ⟨a₀, ha₀, rfl⟩ := cellPick_subset_tripath T (cellMode (f j₁) i₁) _ hi₁
        obtain ⟨b₀, hb₀, rfl⟩ := cellPick_subset_tripath T (cellMode (f j₂) i₂) _ hi₂
        obtain ⟨rfl, rfl, hcase⟩ := tri_cross_copy_same_cell htwd hx_d hz_f hx0 hx1 hx2
          hz0 hz1 hz2 hsn hcond3 ha₀ hb₀ hsol
        have hσ_inj : Function.Injective (triSubst x y z c₀ c₁ c₂ i₁.1 j₁.1) := by
          intro w₁ w₂ h
          have := congrArg (triProj x y z c₀ c₁ c₂) h
          simpa [triProj_triSubst] using this
        have hno := cellPick_nosol T (cellMode (f j₁) i₁) _ hi₁ hi₂ hσ_inj
        rcases hcase with henf | hfd | hdf
        · exact hno.1 henf
        · exact hno.2.1 hfd
        · exact hno.2.2 hdf
  -- Coverage characterization of `gridRepair f`: every block is covered except `Block_A(i_skip)`
  -- for `i_skip ∉ Set.range f`.
  have hrep_cov_or_A : ∀ (f : Fin (k + 1) → Fin (k + 2)) (κ : Fin S.keyArity → ℕ),
      κ ∈ blockKeys S D →
      (∃ u ∈ blockByKey S D κ, u ∈ gridRepair T x y z c₀ c₁ c₂ k f) ∨
      (∃ i_skip : Fin (k + 2), i_skip ∉ Set.range f ∧
        ∀ j : Fin (k + 1), triSubst x y z c₀ c₁ c₂ i_skip.1 j.1 ∘ T.u₂ ∈ blockByKey S D κ) := by
    intro f κ hκ
    have hmem_rep : ∀ (j : Fin (k + 1)) (u : Fact ℕ S.arity),
        u ∈ chainPick T x y z c₀ c₁ c₂ k (f j) j → u ∈ gridRepair T x y z c₀ c₁ c₂ k f := by
      intro j u hu
      rw [gridRepair, List.mem_toFinset, List.mem_flatMap]
      exact ⟨j, List.mem_finRange j, hu⟩
    have hmem_cell : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)) (u : Fact ℕ S.arity),
        u ∈ (match cellMode (f j) i with
          | 0 => cellPick0 T (triSubst x y z c₀ c₁ c₂ i.1 j.1)
          | 1 => cellPick1 T (triSubst x y z c₀ c₁ c₂ i.1 j.1)
          | 2 => cellPick2 T (triSubst x y z c₀ c₁ c₂ i.1 j.1)) →
        u ∈ gridRepair T x y z c₀ c₁ c₂ k f := fun i j u hu =>
      hmem_rep j u ((hchainPick_eq (f j) j u).mpr (Or.inr (Or.inr ⟨i, hu⟩)))
    have hcov_of : ∀ {κ' : Fin S.keyArity → ℕ} (u : Fact ℕ S.arity),
        u ∈ gridRepair T x y z c₀ c₁ c₂ k f →
        bkey S u = κ' → ∃ u ∈ blockByKey S D κ', u ∈ gridRepair T x y z c₀ c₁ c₂ k f :=
      fun u hu hk => ⟨u, Finset.mem_filter.mpr ⟨hrep_sub f hu, hk⟩, hu⟩
    have hu0_in_pick0 : ∀ σ, σ ∘ T.u₀ ∈ cellPick0 T σ := fun σ => by simp [cellPick0]
    have hu1_in_pick1 : ∀ σ, σ ∘ T.u₁ ∈ cellPick1 T σ := fun σ => by
      unfold cellPick1
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.getElem_mem (by have := T.left_len; omega), rfl⟩))
    have hu2_in_pick2 : ∀ σ, σ ∘ T.u₂ ∈ cellPick2 T σ := fun σ => by
      unfold cellPick2
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.getElem_mem (by have := T.right_len; omega), rfl⟩)
    -- Reduce `κ` to a copy fact `σ(i, j) ∘ a₀` (dummies share keys with `u₀`/`u₁`).
    rcases Finset.mem_image.mp hκ with ⟨d, hdD, rfl⟩
    rcases (mem_triGridDB_iff T x y z c₀ c₁ c₂ k d).mp hdD with ⟨i, j, hd_c⟩
    have hred : ∃ a₀ ∈ T.toDatabase, bkey S d = bkey S (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ a₀) := by
      rcases (mem_triCellFacts_iff T x y z c₀ c₁ c₂ k i j d).mp hd_c with
        ⟨a₀, ha₀, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨a₀, mem_toDatabase_iff_tripathAllFacts.mpr ha₀, rfl⟩
      · exact ⟨T.u₀, T.u₀_mem_toDatabase, bkey_dummyFact_eq S _ _ _ _⟩
      · split_ifs
        · exact ⟨T.u₁, T.u₁_mem_toDatabase, bkey_dummyFact_eq S _ _ _ _⟩
        · exact ⟨T.u₀, T.u₀_mem_toDatabase, bkey_dummyFact_eq S _ _ _ _⟩
    rcases hred with ⟨a₀, ha₀, hdk⟩
    rw [hdk]
    by_cases ha0 : a₀ = T.u₀
    · subst ha0; left
      by_cases hi0 : i.1 = 0
      · refine hcov_of _ (hmem_rep j _ ((hchainPick_eq (f j) j _).mpr (Or.inl rfl))) ?_
        rw [hi0]; exact bkey_dummyFact_eq S _ _ _ _
      · by_cases hev : i.1 % 2 = 0
        · -- `i` even, `i > 0`: glued with `i - 1` (odd)!
          let ip : Fin (k + 2) := ⟨i.1 - 1, by omega⟩
          have hkeq_adj : KeyEq S (triSubst x y z c₀ c₁ c₂ ip.1 j.1 ∘ T.u₀)
              (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₀) :=
            tri_bkey_u₀_eq hx0 hy0 hz0 hc1_u hc2_u hu01 hu02 (by dsimp only [ip]; omega)
          by_cases hlt : i.1 < (f j).1
          · have hmode : cellMode (f j) ip = 0 := by
              simp only [cellMode, ip]; split_ifs <;> omega
            exact hcov_of _ (hmem_cell ip j _ (by rw [hmode]; exact hu0_in_pick0 _)) hkeq_adj
          · by_cases heq : i = f j
            · have hmode : cellMode (f j) ip = 0 := by
                simp only [cellMode, ip]; subst heq; split_ifs <;> omega
              exact hcov_of _ (hmem_cell ip j _ (by rw [hmode]; exact hu0_in_pick0 _)) hkeq_adj
            · have hmode : cellMode (f j) i = 0 := by
                simp only [cellMode, hlt, heq, hev, ↓reduceIte]
              exact hcov_of _ (hmem_cell i j _ (by rw [hmode]; exact hu0_in_pick0 _)) rfl
        · -- `i` odd: either `i = k + 1` (right boundary dummy!) or glued with `i + 1` (even)!
          by_cases hik : i.1 = k + 1
          · have hodd : ¬((k + 1) % 2 = 0) := hik ▸ hev
            refine hcov_of _ (hmem_rep j _ ((hchainPick_eq (f j) j _).mpr (Or.inr (Or.inl rfl)))) ?_
            rw [hik]; simp only [hodd, ↓reduceIte]; exact bkey_dummyFact_eq S _ _ _ _
          · let inxt : Fin (k + 2) := ⟨i.1 + 1, by omega⟩
            have hkeq_adj : KeyEq S (triSubst x y z c₀ c₁ c₂ inxt.1 j.1 ∘ T.u₀)
                (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₀) :=
              tri_bkey_u₀_eq hx0 hy0 hz0 hc1_u hc2_u hu01 hu02 (by dsimp only [inxt]; omega)
            by_cases hlt : i.1 < (f j).1
            · have hmode : cellMode (f j) i = 0 := by
                simp only [cellMode, hlt, hev, ↓reduceIte]
              exact hcov_of _ (hmem_cell i j _ (by rw [hmode]; exact hu0_in_pick0 _)) rfl
            · have hmode : cellMode (f j) inxt = 0 := by
                have h1 : ¬(inxt.1 < (f j).1) := by dsimp only [inxt]; omega
                have h2 : inxt ≠ f j := fun h => by
                  have := congrArg Fin.val h; dsimp only [inxt] at this; omega
                have h3 : inxt.1 % 2 = 0 := by dsimp only [inxt]; omega
                simp only [cellMode, h1, h2, h3, ↓reduceIte]
              exact hcov_of _ (hmem_cell inxt j _ (by rw [hmode]; exact hu0_in_pick0 _)) hkeq_adj
    · by_cases ha1 : a₀ = T.u₁
      · subst ha1; left
        by_cases hev : i.1 % 2 = 0
        · -- `i` even: either `i = k + 1` (right boundary dummy!) or glued with `i + 1` (odd)!
          by_cases hik : i.1 = k + 1
          · have hevk : (k + 1) % 2 = 0 := hik ▸ hev
            refine hcov_of _ (hmem_rep j _ ((hchainPick_eq (f j) j _).mpr (Or.inr (Or.inl rfl)))) ?_
            rw [hik]; simp only [hevk, ↓reduceIte]; exact bkey_dummyFact_eq S _ _ _ _
          · let inxt : Fin (k + 2) := ⟨i.1 + 1, by omega⟩
            have hkeq_adj : KeyEq S (triSubst x y z c₀ c₁ c₂ inxt.1 j.1 ∘ T.u₁)
                (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₁) :=
              tri_bkey_u₁_eq hx1 hy1 hz1 hc0_u hc2_u hu01.symm hu12 (by dsimp only [inxt]; omega)
            by_cases hlt : i.1 < (f j).1
            · have hmode : cellMode (f j) i = 1 := by
                simp only [cellMode, hlt, hev, ↓reduceIte]
              exact hcov_of _ (hmem_cell i j _ (by rw [hmode]; exact hu1_in_pick1 _)) rfl
            · have hmode : cellMode (f j) inxt = 1 := by
                have h1 : ¬(inxt.1 < (f j).1) := by dsimp only [inxt]; omega
                have h2 : inxt ≠ f j := fun h => by
                  have := congrArg Fin.val h; dsimp only [inxt] at this; omega
                have h3 : ¬(inxt.1 % 2 = 0) := by dsimp only [inxt]; omega
                simp only [cellMode, h1, h2, h3, ↓reduceIte]
              exact hcov_of _ (hmem_cell inxt j _ (by rw [hmode]; exact hu1_in_pick1 _)) hkeq_adj
        · -- `i` odd: glued with `i - 1` (even)!
          let ip : Fin (k + 2) := ⟨i.1 - 1, by omega⟩
          have hkeq_adj : KeyEq S (triSubst x y z c₀ c₁ c₂ ip.1 j.1 ∘ T.u₁)
              (triSubst x y z c₀ c₁ c₂ i.1 j.1 ∘ T.u₁) :=
            tri_bkey_u₁_eq hx1 hy1 hz1 hc0_u hc2_u hu01.symm hu12 (by dsimp only [ip]; omega)
          by_cases hlt : i.1 < (f j).1
          · have hmode : cellMode (f j) ip = 1 := by
              simp only [cellMode, ip]; split_ifs <;> omega
            exact hcov_of _ (hmem_cell ip j _ (by rw [hmode]; exact hu1_in_pick1 _)) hkeq_adj
          · by_cases heq : i = f j
            · have hmode : cellMode (f j) ip = 1 := by
                simp only [cellMode, ip]; subst heq; split_ifs <;> omega
              exact hcov_of _ (hmem_cell ip j _ (by rw [hmode]; exact hu1_in_pick1 _)) hkeq_adj
            · have hmode : cellMode (f j) i = 1 := by
                simp only [cellMode, hlt, heq, hev, ↓reduceIte]
              exact hcov_of _ (hmem_cell i j _ (by rw [hmode]; exact hu1_in_pick1 _)) rfl
      · by_cases ha2 : a₀ = T.u₂
        · subst ha2
          by_cases hin : i ∈ Set.range f
          · left
            rcases hin with ⟨j₀, hj₀⟩
            have hmode : cellMode (f j₀) i = 2 := by
              simp only [cellMode, hj₀, Nat.lt_irrefl, ↓reduceIte]
            refine hcov_of _ (hmem_cell i j₀ _ (by rw [hmode]; exact hu2_in_pick2 _)) ?_
            exact tri_bkey_u₂_eq hx2 hy2 hz2 hc0_u hc1_u hu02.symm hu12.symm i.1 j₀.1 j.1
          · right
            refine ⟨i, hin, fun j₀ => Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
            · rw [mem_triGridDB_iff]
              exact ⟨i, j₀, (mem_triCellFacts_iff T x y z c₀ c₁ c₂ k i j₀ _).mpr
                (Or.inl ⟨T.u₂, mem_toDatabase_iff_tripathAllFacts.mp T.u₂_mem_toDatabase, rfl⟩)⟩
            · exact tri_bkey_u₂_eq hx2 hy2 hz2 hc0_u hc1_u hu02.symm hu12.symm i.1 j₀.1 j.1
        · left
          obtain ⟨u, hu, hkeq⟩ := cellPick_covers_nonterm T (cellMode (f j) i) _ ha₀ ha0 ha1 ha2
          exact hcov_of u (hmem_cell i j u hu) hkeq
  -- Invariant `Good K` on `DeltaK`: `K` embeds into some `gridRepair f` with injective `f`!
  let Good (K : Database ℕ S.arity) : Prop :=
    ∃ f : Fin (k + 1) → Fin (k + 2), Function.Injective f ∧ K ⊆ gridRepair T x y z c₀ c₁ c₂ k f
  have hnot_good : ∀ K, DeltaK q k D K → ¬Good K := by
    intro K hK
    induction hK with
    | base _ hsat =>
      rintro ⟨f, -, hKf⟩
      rcases hsat with ⟨a, ha, b, hb, hab⟩
      exact hrep_nosol f ⟨a, hKf ha, b, hKf hb, hab⟩
    | @step K κ g hKs hκ hsub _ ih =>
      rintro ⟨f, hf_inj, hKf⟩
      rcases hrep_cov_or_A f κ hκ with ⟨u, huB, hu_r⟩ | ⟨i_skip, hi_not, hu2_in⟩
      · exact ih u huB ⟨f, hf_inj, (hsub u huB).trans (Finset.insert_subset hu_r hKf)⟩
      · -- Pick a chain `jStar` untouched by `K` (possible since `K.card ≤ k < k + 1`)!
        have hcard_lt : (K.image factChain).card <
            (Finset.univ.image (Fin.val : Fin (k + 1) → ℕ)).card := by
          have h1 : (K.image factChain).card ≤ K.card := Finset.card_image_le
          have h2 : K.card ≤ k := hKs.2.1
          have h3 : (Finset.univ.image (Fin.val : Fin (k + 1) → ℕ)).card = k + 1 := by
            rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_fin]
          omega
        obtain ⟨jVal, hjVal_in, hjVal_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        rcases Finset.mem_image.mp hjVal_in with ⟨jStar, -, rfl⟩
        let f' : Fin (k + 1) → Fin (k + 2) := Function.update f jStar i_skip
        have hf'_inj : Function.Injective f' := by
          intro j₁ j₂ h
          by_cases h1 : j₁ = jStar <;> by_cases h2 : j₂ = jStar
          · exact h1.trans h2.symm
          · subst h1
            simp only [f', Function.update_self, Function.update_of_ne h2] at h
            exact absurd ⟨j₂, h.symm⟩ hi_not
          · subst h2
            simp only [f', Function.update_self, Function.update_of_ne h1] at h
            exact absurd ⟨j₁, h⟩ hi_not
          · simp only [f', Function.update_of_ne h1, Function.update_of_ne h2] at h
            exact hf_inj h
        let u := triSubst x y z c₀ c₁ c₂ i_skip.1 jStar.1 ∘ T.u₂
        have huB : u ∈ blockByKey S D κ := hu2_in jStar
        have hu_r' : u ∈ gridRepair T x y z c₀ c₁ c₂ k f' := by
          rw [gridRepair, List.mem_toFinset, List.mem_flatMap]
          refine ⟨jStar, List.mem_finRange jStar, (hchainPick_eq (f' jStar) jStar u).mpr ?_⟩
          right; right; refine ⟨i_skip, ?_⟩
          have hm : cellMode (f' jStar) i_skip = 2 := by
            simp only [cellMode, f', Function.update_self, Nat.lt_irrefl, ↓reduceIte]
          rw [hm]; unfold cellPick2
          exact List.mem_append_right _
            (List.mem_map.mpr ⟨_, List.getElem_mem (by have := T.right_len; omega), rfl⟩)
        have hKf' : K ⊆ gridRepair T x y z c₀ c₁ c₂ k f' := by
          intro a haK
          have ha_r := hKf haK
          rw [gridRepair, List.mem_toFinset, List.mem_flatMap] at ha_r ⊢
          rcases ha_r with ⟨j, hj, ha_ch⟩
          have hj_ne : j ≠ jStar := fun heq => by
            subst heq
            have hfc := hrep_chain (f j) j a ha_ch
            exact hjVal_not (Finset.mem_image.mpr ⟨a, haK, hfc⟩)
          refine ⟨j, hj, ?_⟩
          simpa only [f', Function.update_of_ne hj_ne] using ha_ch
        exact ih u huB ⟨f', hf'_inj, (hsub u huB).trans (Finset.insert_subset hu_r' hKf')⟩
  intro hcert
  exact hnot_good ∅ hcert ⟨Fin.castSucc, Fin.castSucc_injective _, Finset.empty_subset _⟩

/-- `Theorem 10.1` (given a nice triangle-tripath over `ℕ`, `main.tex:1053-1056`): for every `k`,
`CertainLang q ≠ CertKLang q k`. -/
theorem thm_triangle_tripath_lower_bound_of_nice {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    (T : Tripath (α := ℕ) q) (hnice : T.Nice) (htri : T.IsTriangleTripath) (k : ℕ) :
    CertainLang q ≠ CertKLang q k := by
  rcases hnice with ⟨x, hx_d, y, -, z, hz_f, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2,
    hsn, hcond3, ⟨c₀, hc0, hc0_u⟩, ⟨c₁, hc1, hc1_u⟩, ⟨c₂, hc2, hc2_u⟩⟩
  intro heq
  have hcert : triGridDB T x y z c₀ c₁ c₂ k ∈ CertainLang q :=
    triGridDB_certain htri hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 hcond3
      hc0 hc0_u hc1 hc1_u hc2 hc2_u k
  have hnc : triGridDB T x y z c₀ c₁ c₂ k ∉ CertKLang q k :=
    triGridDB_not_certK htwd hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 hsn hcond3
      hc0 hc0_u hc1 hc1_u hc2 hc2_u k
  exact hnc (heq ▸ hcert)

end Papers.arxiv_2309_12059
