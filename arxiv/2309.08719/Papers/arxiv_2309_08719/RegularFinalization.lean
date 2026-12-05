module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08719.Defs

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Regular Finalization of Context-Free Grammars

This module proves Lemma 1 (`lm:context-free`, `main.tex:193-305`) and Theorem 2
(`theorem:regular`, `main.tex:306-314`) of Kožár, Křivka, and Meduna,
*"Final Sentential Forms"* (`arXiv:2309.08719`):

## Main results

* `Papers.arxiv_2309_08719.lemma_contextFree`: for any CFG $G$, subalphabet $W \subseteq V$,
  and regular language $F \subseteq W^*$, the finalized language $L(G, F)$ is context-free.
* `Papers.arxiv_2309_08719.isCFReg_iff_isContextFree`: $L \in \mathbf{CF_{REG}} \iff
  L \in \mathbf{CF}$.
* `Papers.arxiv_2309_08719.theorem_cfReg_eq_cf`: $\mathbf{CF_{REG}} = \mathbf{CF}$.
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Bounded-length CFG derivations -/

section DerivesIn

variable {T : Type*} {g : ContextFreeGrammar T}

/-- `DerivesIn g n u v` asserts that `g` derives `v` from `u` in exactly `n` direct steps. -/
private inductive DerivesIn (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | refl (u) : DerivesIn g 0 u u
  | step {n u v w} : g.Produces u v → DerivesIn g n v w → DerivesIn g (n + 1) u w

private theorem DerivesIn.to_derives {n : ℕ} {u v : List (Symbol T g.NT)}
    (h : DerivesIn g n u v) : g.Derives u v := by
  induction h with
  | refl => exact .refl _
  | step hp _ ih => exact hp.trans_derives ih

private theorem DerivesIn.trans {n₁ n₂ : ℕ} {u v w : List (Symbol T g.NT)}
    (h₁ : DerivesIn g n₁ u v) (h₂ : DerivesIn g n₂ v w) : DerivesIn g (n₁ + n₂) u w := by
  induction h₁ with
  | refl => simpa using h₂
  | step hp _ ih =>
    rw [Nat.add_right_comm]
    exact .step hp (ih h₂)

private theorem exists_derivesIn_of_derives {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    ∃ n, DerivesIn g n u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head hp _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .step hp hn⟩

private theorem DerivesIn.append_left {n : ℕ} {u v : List (Symbol T g.NT)}
    (h : DerivesIn g n u v) (p : List (Symbol T g.NT)) : DerivesIn g n (p ++ u) (p ++ v) := by
  induction h with
  | refl => exact .refl _
  | step hp _ ih => exact .step (hp.append_left p) ih

private theorem DerivesIn.append_right {n : ℕ} {u v : List (Symbol T g.NT)}
    (h : DerivesIn g n u v) (p : List (Symbol T g.NT)) : DerivesIn g n (u ++ p) (v ++ p) := by
  induction h with
  | refl => exact .refl _
  | step hp _ ih => exact .step (hp.append_right p) ih

private theorem DerivesIn.append {n₁ n₂ : ℕ} {u v x y : List (Symbol T g.NT)}
    (h₁ : DerivesIn g n₁ u x) (h₂ : DerivesIn g n₂ v y) :
    DerivesIn g (n₁ + n₂) (u ++ v) (x ++ y) :=
  (h₁.append_right v).trans (h₂.append_left x)

private theorem DerivesIn.append_split {n : ℕ} {u v w : List (Symbol T g.NT)}
    (h : DerivesIn g n (u ++ v) w) :
    ∃ n₁ n₂ x y, n₁ + n₂ = n ∧ DerivesIn g n₁ u x ∧ DerivesIn g n₂ v y ∧ w = x ++ y := by
  induction n generalizing u v w with
  | zero =>
    cases h
    exact ⟨0, 0, u, v, rfl, .refl _, .refl _, rfl⟩
  | succ n ih =>
    cases h with
    | step hp hd =>
      rcases hp with ⟨r, hr, hrw⟩
      rcases hrw.exists_parts with ⟨p, q, hpq, rfl⟩
      rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at hpq
      rcases hpq with ⟨c, rfl, rfl⟩ | ⟨_ | ⟨d, c⟩, rfl, hc⟩
      · have hd' : DerivesIn g n (u ++ (c ++ r.output ++ q)) w := by
          simpa [List.append_assoc] using hd
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, rfl⟩ := ih hd'
        have hstep : g.Produces (c ++ [.nonterminal r.input] ++ q) (c ++ r.output ++ q) :=
          ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r c q⟩
        exact ⟨n₁, n₂ + 1, x, y, by omega, hx, .step (by simpa using hstep) hy, rfl⟩
      · rw [List.nil_append] at hc
        subst hc
        have hd' : DerivesIn g n (p ++ (r.output ++ q)) w := by
          simpa [List.append_assoc] using hd
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, rfl⟩ := ih hd'
        have hstep : g.Produces ([.nonterminal r.input] ++ q) (r.output ++ q) := by
          have hrw' : r.Rewrites ([.nonterminal r.input] ++ q) (r.output ++ q) := by
            simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
          exact ⟨r, hr, hrw'⟩
        exact ⟨n₁, n₂ + 1, x, y, by omega, by simpa using hx, .step hstep hy, rfl⟩
      · rw [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hd' : DerivesIn g n ((p ++ r.output ++ c) ++ v) w := by
          simpa [List.append_assoc] using hd
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, rfl⟩ := ih hd'
        have hstep : g.Produces (p ++ [.nonterminal r.input] ++ c) (p ++ r.output ++ c) :=
          ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p c⟩
        exact ⟨n₁ + 1, n₂, x, y, by omega, .step (by simpa using hstep) hx, hy, rfl⟩

private theorem DerivesIn.list_split {n : ℕ} {xs : List (Symbol T g.NT)} {w : List (Symbol T g.NT)}
    (h : DerivesIn g n xs w) :
    ∃ (ns : List ℕ) (ys : List (List (Symbol T g.NT)))
      (hns : ns.length = xs.length) (hys : ys.length = xs.length),
      ns.sum = n ∧
      (∀ i (hi : i < xs.length),
        DerivesIn g (ns[i]'(hns.symm ▸ hi)) [xs[i]] (ys[i]'(hys.symm ▸ hi))) ∧
      w = ys.flatten := by
  induction xs generalizing n w with
  | nil =>
    cases h with
    | refl => exact ⟨[], [], rfl, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim, rfl⟩
    | step hp _ =>
      obtain ⟨r, -, hr⟩ := hp.exists_nonterminal_input_mem
      simp at hr
  | cons a xs ih =>
    have h' : DerivesIn g n ([a] ++ xs) w := h
    obtain ⟨n₁, n₂, y₁, y₂, hsum, hy₁, hy₂, rfl⟩ := h'.append_split
    obtain ⟨ns, ys, hns, hys, hnsum, hder, rfl⟩ := ih hy₂
    refine ⟨n₁ :: ns, y₁ :: ys, by simp [hns], by simp [hys], by simp [hnsum, hsum], ?_, rfl⟩
    intro i hi
    cases i with
    | zero => simpa using hy₁
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simpa using hder i hi'

private theorem le_sum_of_mem {n : ℕ} {ns : List ℕ} (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons a ns ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := ih h'; simp; omega

private theorem derives_flatten_of_forall {xs : List (Symbol T g.NT)}
    {ys : List (List (Symbol T g.NT))} (hlen : ys.length = xs.length)
    (hder : ∀ i (hi : i < xs.length), g.Derives [xs[i]] (ys[i]'(by omega))) :
    g.Derives xs ys.flatten := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .refl []
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ys.length = xs.length := by simpa using hlen
      have hhead : g.Derives [a] y := hder 0 (Nat.zero_lt_succ _)
      have htail : g.Derives xs ys.flatten := ih hlen' fun i hi =>
        hder (i + 1) (Nat.succ_lt_succ hi)
      simpa using hhead.append htail

end DerivesIn

/-! ### Active symbols of a CFG -/

private noncomputable def activeSyms {T : Type*} (g : ContextFreeGrammar T) :
    Finset (Symbol T g.NT) := by
  classical
  exact insert (.nonterminal g.initial)
    (g.rules.image (fun r => .nonterminal r.input) ∪
      g.rules.biUnion (fun r => r.output.toFinset))

private theorem init_mem_activeSyms {T : Type*} (g : ContextFreeGrammar T) :
    Symbol.nonterminal g.initial ∈ activeSyms g := by
  classical
  simp [activeSyms]

private theorem rule_input_mem_activeSyms {T : Type*} {g : ContextFreeGrammar T}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    Symbol.nonterminal r.input ∈ activeSyms g := by
  classical
  simp only [activeSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨r, hr, rfl⟩)

private theorem rule_output_mem_activeSyms {T : Type*} {g : ContextFreeGrammar T}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {s : Symbol T g.NT} (hs : s ∈ r.output) :
    s ∈ activeSyms g := by
  classical
  simp only [activeSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    List.mem_toFinset]
  exact Or.inr (Or.inr ⟨r, hr, hs⟩)

/-! ### Bar-Hillel triple CFG for regular finalization -/

/-- Lemma 1 (`lm:context-free`, `main.tex:193-305`): if $G$ is a CFG, $W \subseteq V$, and
$F \subseteq W^*$ is regular, then the finalized language $L(G, F)$ is context-free. -/
theorem lemma_contextFree {T : Type*} (g : ContextFreeGrammar T)
    (W : Set (Symbol T g.NT)) (F : Language W) (hF : F.IsRegular) :
    (finalizedLanguage g W F).IsContextFree := by
  classical
  rcases hF with ⟨σ, _, M, rfl⟩
  let A : Finset (Symbol T g.NT) := activeSyms g
  let e : ↥A ≃ Fin A.card := A.equivFin
  let symOf : Fin A.card → Symbol T g.NT := fun k => (e.symm k).1
  let idxOf : ∀ s : Symbol T g.NT, s ∈ A → Fin A.card := fun s hs => e ⟨s, hs⟩
  have hsymOf_idxOf : ∀ (s : Symbol T g.NT) (hs : s ∈ A), symOf (idxOf s hs) = s := by
    intro s hs; simp [symOf, idxOf]
  have hidxOf_symOf : ∀ (k : Fin A.card) (hk : symOf k ∈ A), idxOf (symOf k) hk = k := by
    intro k hk
    change e ⟨(e.symm k).1, hk⟩ = k
    simp
  -- Nonterminals of the product CFG H: `none` is start ⟨q_s S Q_F⟩, `some (p, k, q)` is ⟨p X q⟩.
  let NT_H := Option (σ × Fin A.card × σ)
  let initK : Fin A.card := idxOf (.nonterminal g.initial) (init_mem_activeSyms g)
  -- Rule (0): start → ⟨M.start, S, qf⟩ for qf ∈ M.accept
  let rules0 : Finset (ContextFreeRule T NT_H) :=
    ((Finset.univ : Finset σ).filter (· ∈ M.accept)).image fun qf =>
      ⟨none, [.nonterminal (some (M.start, initK, qf))]⟩
  -- Rule (1): for each rule r ∈ g.rules and state sequence qs : Fin (r.output.length + 1) → σ
  let rules1 : Finset (ContextFreeRule T NT_H) :=
    g.rules.attach.biUnion fun ⟨r, hr⟩ =>
      let kA : Fin A.card := idxOf (.nonterminal r.input) (rule_input_mem_activeSyms hr)
      (Finset.univ : Finset (Fin (r.output.length + 1) → σ)).image fun qs =>
        ⟨some (qs 0, kA, qs (Fin.last r.output.length)),
          List.ofFn fun i : Fin r.output.length =>
            .nonterminal (some (qs i.castSucc,
              idxOf r.output[i] (rule_output_mem_activeSyms hr (List.getElem_mem i.isLt)),
              qs i.succ))⟩
  -- Rule (2): terminal t ∉ W
  let rules2 : Finset (ContextFreeRule T NT_H) :=
    (Finset.univ : Finset (σ × Fin A.card)).biUnion fun ⟨q, k⟩ =>
      match symOf k with
      | .terminal t => if Symbol.terminal t ∈ W then ∅ else {⟨some (q, k, q), [.terminal t]⟩}
      | .nonterminal _ => ∅
  -- Rule (3): terminal t ∈ W
  let rules3 : Finset (ContextFreeRule T NT_H) :=
    (Finset.univ : Finset (σ × Fin A.card)).biUnion fun ⟨p, k⟩ =>
      match symOf k with
      | .terminal t =>
        if ht : Symbol.terminal t ∈ W then
          {⟨some (p, k, M.step p ⟨.terminal t, ht⟩), [.terminal t]⟩}
        else ∅
      | .nonterminal _ => ∅
  -- Rule (4): nonterminal B ∈ W (finalize early and erase)
  let rules4 : Finset (ContextFreeRule T NT_H) :=
    (Finset.univ : Finset (σ × Fin A.card)).biUnion fun ⟨p, k⟩ =>
      match symOf k with
      | .nonterminal B =>
        if hB : Symbol.nonterminal B ∈ W then
          {⟨some (p, k, M.step p ⟨.nonterminal B, hB⟩), []⟩}
        else ∅
      | .terminal _ => ∅
  let H : ContextFreeGrammar T :=
    { NT := NT_H
      initial := none
      rules := rules0 ∪ (rules1 ∪ (rules2 ∪ (rules3 ∪ rules4))) }
  -- Helper: classify derivations from `some (p, k, q)` to terminal words.
  have htriple_fwd : ∀ (n : ℕ) (p q : σ) (k : Fin A.card) (u : List T),
      DerivesIn H n [.nonterminal (some (p, k, q))] (u.map Symbol.terminal) →
        ∃ y : List (Symbol T g.NT),
          g.Derives [symOf k] y ∧
          weakIdNonW W y = [] ∧
          M.evalFrom p (weakId W y) = q ∧
          weakIdT y = u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p q k u hd
      generalize hw : u.map Symbol.terminal = w at hd
      cases hd with
      | refl =>
        exfalso
        have hmem : Symbol.nonterminal (some (p, k, q)) ∈
            u.map (Symbol.terminal (N := NT_H)) := by
          rw [hw]; simp
        simp at hmem
      | @step m _ v _ hprod hrest =>
        subst hw
        obtain ⟨rH, hrH, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
        simp only [H, Finset.mem_union] at hrH
        rcases hrH with h0 | h1 | h2 | h3 | h4
        · -- rules0: input is `none`, impossible
          simp only [rules0, Finset.mem_image] at h0
          rcases h0 with ⟨qf, -, rfl⟩
          simp at hrin
        · -- rules1: simulate a rule of g
          simp only [rules1, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_image, Finset.mem_univ] at h1
          rcases h1 with ⟨r, hr, qs, rfl⟩
          cases hrin
          obtain ⟨ns, ys, hns, hys, hnsum, hder_i, hflat⟩ := hrest.list_split
          rw [List.length_ofFn] at hns hys
          have hys_term : ∀ i (hi : i < r.output.length),
              ∃ ui : List T, ys[i]'(by omega) = ui.map Symbol.terminal := by
            intro i hi
            have hsub : ∀ s ∈ ys[i]'(by omega), ∃ t : T, s = Symbol.terminal t := by
              intro s hs
              have hmem : s ∈ ys.flatten := List.mem_flatten.mpr ⟨ys[i]'(by omega),
                List.getElem_mem _, hs⟩
              rw [← hflat] at hmem
              rcases List.mem_map.mp hmem with ⟨t, -, rfl⟩
              exact ⟨t, rfl⟩
            refine ⟨weakIdT (ys[i]'(by omega)), ?_⟩
            exact exists_map_terminal_of_forall_not_nonterminal fun A hA => by
              rcases hsub _ hA with ⟨t, ht⟩; cases ht
          have hchild : ∀ i : Fin r.output.length,
              ∃ (yi : List (Symbol T g.NT)) (ui : List T),
                ys[i.1]'(by omega) = ui.map Symbol.terminal ∧
                g.Derives [r.output[i.1]] yi ∧
                weakIdNonW W yi = [] ∧
                M.evalFrom (qs i.castSucc) (weakId W yi) = qs i.succ ∧
                weakIdT yi = ui := by
            intro i
            obtain ⟨ui, hui⟩ := hys_term i.1 i.isLt
            have hni_lt : ns[i.1]'(by omega) < m + 1 := by
              have hle : ns[i.1]'(by omega) ≤ ns.sum := le_sum_of_mem (List.getElem_mem _)
              omega
            have hdi := hder_i i.1 (by simp)
            simp only [List.getElem_ofFn, hui] at hdi
            obtain ⟨yi, hgy, hnw, hev, ht⟩ := ih _ hni_lt _ _ _ ui hdi
            rw [hsymOf_idxOf] at hgy
            exact ⟨yi, ui, hui, hgy, hnw, hev, ht⟩
          choose yFn uFn hys_eq hgy hnw hev ht using hchild
          let yAll : List (List (Symbol T g.NT)) := List.ofFn yFn
          refine ⟨yAll.flatten, ?_, ?_, ?_, ?_⟩
          · rw [hsymOf_idxOf]
            have hstep : g.Produces [.nonterminal r.input] r.output :=
              ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
            refine hstep.trans_derives (derives_flatten_of_forall (by simp [yAll]) fun i hi => ?_)
            simpa [yAll] using hgy ⟨i, hi⟩
          · have hnw_all : ∀ j (hj : j ≤ r.output.length),
                weakIdNonW W ((yAll.take j).flatten) = [] := by
              intro j hj
              induction j with
              | zero => simp
              | succ j ihj =>
                rw [List.take_succ_eq_append_getElem (by simp [yAll]; omega),
                  List.flatten_append, weakIdNonW_append, ihj (by omega)]
                simp [yAll, hnw ⟨j, hj⟩]
            have hfin := hnw_all r.output.length le_rfl
            rwa [List.take_of_length_le (by simp [yAll])] at hfin
          · have hev_all : ∀ j (hj : j ≤ r.output.length),
                M.evalFrom (qs 0) (weakId W ((yAll.take j).flatten)) = qs ⟨j, by omega⟩ := by
              intro j hj
              induction j with
              | zero => simp
              | succ j ihj =>
                rw [List.take_succ_eq_append_getElem (by simp [yAll]; omega),
                  List.flatten_append, weakId_append, DFA.evalFrom_of_append, ihj (by omega)]
                simpa [yAll] using hev ⟨j, hj⟩
            have hfin := hev_all r.output.length le_rfl
            rw [List.take_of_length_le (by simp [yAll])] at hfin
            exact hfin
          · have hu_eq : u.map (Symbol.terminal (N := NT_H)) =
                ((List.ofFn uFn).flatten).map Symbol.terminal := by
              rw [hflat, List.map_flatten]
              congr 1
              apply List.ext_getElem
              · simp [hys]
              · intro i hi₁ hi₂
                simp only [List.getElem_map, List.getElem_ofFn]
                exact hys_eq ⟨i, by omega⟩
            have hu_flat : u = (List.ofFn uFn).flatten :=
              List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hu_eq
            rw [hu_flat]
            have ht_all : ∀ j (hj : j ≤ r.output.length),
                weakIdT ((yAll.take j).flatten) = ((List.ofFn uFn).take j).flatten := by
              intro j hj
              induction j with
              | zero => simp
              | succ j ihj =>
                rw [List.take_succ_eq_append_getElem (by simp [yAll]; omega),
                  List.take_succ_eq_append_getElem (by simp; omega),
                  List.flatten_append, List.flatten_append, weakIdT_append, ihj (by omega)]
                simp [yAll, ht ⟨j, hj⟩]
            have hfin := ht_all r.output.length le_rfl
            rwa [List.take_of_length_le (by simp [yAll]),
              List.take_of_length_le (by simp)] at hfin
        · -- rules2: terminal t ∉ W
          simp only [rules2, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
          rcases h2 with ⟨⟨q', k'⟩, hr2⟩
          cases hsk : symOf k' with
          | nonterminal _ => simp [hsk] at hr2
          | terminal t =>
            simp only [hsk] at hr2
            split_ifs at hr2 with ht
            · simp at hr2
            · simp only [Finset.mem_singleton] at hr2
              subst hr2
              cases hrin
              have hu : u = [t] := by
                have hd' : H.Derives ([t].map Symbol.terminal) (u.map Symbol.terminal) := by
                  simpa using hrest.to_derives
                have heq := ContextFreeGrammar.derives_map_terminal_iff.mp hd'
                exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq
              subst hu
              exact ⟨[.terminal t], by rw [hsk], by simp,
                by simp [weakId_cons_of_notMem ht], by simp⟩
        · -- rules3: terminal t ∈ W
          simp only [rules3, Finset.mem_biUnion, Finset.mem_univ, true_and] at h3
          rcases h3 with ⟨⟨p', k'⟩, hr3⟩
          cases hsk : symOf k' with
          | nonterminal _ => simp [hsk] at hr3
          | terminal t =>
            simp only [hsk] at hr3
            split_ifs at hr3 with ht
            · simp only [Finset.mem_singleton] at hr3
              subst hr3
              cases hrin
              have hu : u = [t] := by
                have hd' : H.Derives ([t].map Symbol.terminal) (u.map Symbol.terminal) := by
                  simpa using hrest.to_derives
                have heq := ContextFreeGrammar.derives_map_terminal_iff.mp hd'
                exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq
              subst hu
              exact ⟨[.terminal t], by rw [hsk], by simp,
                by simp [weakId_cons_of_mem ht], by simp⟩
            · simp at hr3
        · -- rules4: nonterminal B ∈ W
          simp only [rules4, Finset.mem_biUnion, Finset.mem_univ, true_and] at h4
          rcases h4 with ⟨⟨p', k'⟩, hr4⟩
          cases hsk : symOf k' with
          | terminal _ => simp [hsk] at hr4
          | nonterminal B =>
            simp only [hsk] at hr4
            split_ifs at hr4 with hB
            · simp only [Finset.mem_singleton] at hr4
              subst hr4
              cases hrin
              have hu : u = [] := by
                have hd' : H.Derives (([] : List T).map Symbol.terminal)
                    (u.map Symbol.terminal) := by simpa using hrest.to_derives
                have heq := ContextFreeGrammar.derives_map_terminal_iff.mp hd'
                exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq
              subst hu
              exact ⟨[.nonterminal B], by rw [hsk],
                by simp [weakIdNonW_cons_nonterminal_of_mem hB],
                by simp [weakId_cons_of_mem hB], by simp⟩
            · simp at hr4
  have htriple_bwd : ∀ (n : ℕ) (p : σ) (k : Fin A.card) (y : List (Symbol T g.NT)),
      DerivesIn g n [symOf k] y → weakIdNonW W y = [] →
        H.Derives [.nonterminal (some (p, k, M.evalFrom p (weakId W y)))]
          ((weakIdT y).map Symbol.terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p k y hd hnw
      cases hd with
      | refl =>
        cases hsk : symOf k with
        | terminal t =>
          by_cases ht : Symbol.terminal t ∈ W
          · have hmem : (⟨some (p, k, M.step p ⟨.terminal t, ht⟩), [.terminal t]⟩ :
                ContextFreeRule T NT_H) ∈ H.rules := by
              simp only [H, Finset.mem_union]
              right; right; right; left
              simp only [rules3, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨(p, k), by simp [hsk, ht]⟩
            have hstep : H.Produces [.nonterminal (some (p, k, M.step p ⟨.terminal t, ht⟩))]
                [.terminal t] :=
              ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
            simpa [hsk, weakId_cons_of_mem ht] using hstep.single
          · have hmem : (⟨some (p, k, p), [.terminal t]⟩ :
                ContextFreeRule T NT_H) ∈ H.rules := by
              simp only [H, Finset.mem_union]
              right; right; left
              simp only [rules2, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨(p, k), by simp [hsk, ht]⟩
            have hstep : H.Produces [.nonterminal (some (p, k, p))] [.terminal t] :=
              ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
            simpa [hsk, weakId_cons_of_notMem ht] using hstep.single
        | nonterminal B =>
          rw [hsk] at hnw
          have hB : Symbol.nonterminal B ∈ W :=
            (weakIdNonW_eq_nil_iff.mp hnw) B List.mem_cons_self
          have hmem : (⟨some (p, k, M.step p ⟨.nonterminal B, hB⟩), []⟩ :
              ContextFreeRule T NT_H) ∈ H.rules := by
            simp only [H, Finset.mem_union]
            right; right; right; right
            simp only [rules4, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨(p, k), by simp [hsk, hB]⟩
          have hstep : H.Produces [.nonterminal (some (p, k, M.step p ⟨.nonterminal B, hB⟩))] [] :=
            ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
          simpa [hsk, weakId_cons_of_mem hB] using hstep.single
      | @step m _ v _ hprod hrest =>
        cases hsk : symOf k with
        | terminal t =>
          rw [hsk] at hprod
          obtain ⟨r, -, hr⟩ := hprod.exists_nonterminal_input_mem
          simp at hr
        | nonterminal B =>
          rw [hsk] at hprod
          obtain ⟨r, hr, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
          subst hrin
          obtain ⟨ns, ys, hns, hys, hnsum, hder_i, rfl⟩ := hrest.list_split
          have hk_eq : k = idxOf (.nonterminal r.input) (rule_input_mem_activeSyms hr) := by
            have := hidxOf_symOf k (by rw [hsk]; exact rule_input_mem_activeSyms hr)
            simpa [hsk] using this.symm
          let qs : Fin (r.output.length + 1) → σ := fun j =>
            M.evalFrom p (weakId W ((ys.take j.1).flatten))
          have hqs0 : qs 0 = p := by simp [qs]
          have hqslast : qs (Fin.last r.output.length) = M.evalFrom p (weakId W ys.flatten) := by
            simp only [qs, Fin.last]
            rw [List.take_of_length_le (by omega)]
          have hqs_step : ∀ i : Fin r.output.length,
              M.evalFrom (qs i.castSucc) (weakId W (ys[i.1]'(by omega))) = qs i.succ := by
            intro i
            simp only [qs, Fin.val_castSucc, Fin.val_succ]
            rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append,
              List.flatten_singleton, weakId_append, DFA.evalFrom_of_append]
          let rhs : List (Symbol T NT_H) :=
            List.ofFn fun i : Fin r.output.length =>
              .nonterminal (some (qs i.castSucc,
                idxOf r.output[i] (rule_output_mem_activeSyms hr (List.getElem_mem i.isLt)),
                qs i.succ))
          have hmem : (⟨some (p, k, M.evalFrom p (weakId W ys.flatten)), rhs⟩ :
              ContextFreeRule T NT_H) ∈ H.rules := by
            rw [hk_eq, ← hqslast, ← hqs0]
            simp only [H, Finset.mem_union]
            right; left
            simp only [rules1, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_image, Finset.mem_univ]
            exact ⟨r, hr, qs, rfl⟩
          have hstep : H.Produces [.nonterminal (some (p, k, M.evalFrom p (weakId W ys.flatten)))]
              rhs := ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
          have hnw_i : ∀ i : Fin r.output.length, weakIdNonW W (ys[i.1]'(by omega)) = [] := by
            intro i
            rw [weakIdNonW_eq_nil_iff] at hnw ⊢
            intro C hC
            exact hnw C (List.mem_flatten.mpr ⟨ys[i.1]'(by omega), List.getElem_mem _, hC⟩)
          have htail : H.Derives rhs ((weakIdT ys.flatten).map Symbol.terminal) := by
            let ts : List (List (Symbol T NT_H)) :=
              List.ofFn fun i : Fin r.output.length =>
                (weakIdT (ys[i.1]'(by omega))).map Symbol.terminal
            have hflat_eq : ts.flatten = (weakIdT ys.flatten).map Symbol.terminal := by
              have haux : ∀ j (hj : j ≤ r.output.length),
                  (ts.take j).flatten = (weakIdT ((ys.take j).flatten)).map Symbol.terminal := by
                intro j hj
                induction j with
                | zero => simp
                | succ j ihj =>
                  rw [List.take_succ_eq_append_getElem (by simp [ts]; omega),
                    List.take_succ_eq_append_getElem (by omega),
                    List.flatten_append, List.flatten_append, weakIdT_append, List.map_append,
                    ihj (by omega)]
                  simp [ts]
              have hfin := haux r.output.length le_rfl
              rwa [List.take_of_length_le (by simp [ts]),
                List.take_of_length_le (by omega)] at hfin
            rw [← hflat_eq]
            refine derives_flatten_of_forall (by simp [ts, rhs]) fun i hi => ?_
            have hi' : i < r.output.length := by simpa [rhs] using hi
            have hni_lt : ns[i]'(by omega) < m + 1 := by
              have hle : ns[i]'(by omega) ≤ ns.sum := le_sum_of_mem (List.getElem_mem _)
              omega
            let ki := idxOf r.output[i] (rule_output_mem_activeSyms hr (List.getElem_mem hi'))
            have hdi : DerivesIn g (ns[i]'(by omega)) [symOf ki] (ys[i]'(by omega)) := by
              rw [hsymOf_idxOf]
              exact hder_i i hi'
            have hsub := ih _ hni_lt (qs ⟨i, by omega⟩) ki (ys[i]'(by omega)) hdi (hnw_i ⟨i, hi'⟩)
            have hqs_eq := hqs_step ⟨i, hi'⟩
            simp only [Fin.castSucc_mk, Fin.succ_mk] at hqs_eq
            rw [hqs_eq] at hsub
            simpa [rhs, ts, ki] using hsub
          exact hstep.trans_derives htail
  -- Assemble L(H) = finalizedLanguage g W M.accepts.
  refine ⟨H, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff, mem_finalizedLanguage_iff]
  constructor
  · intro hd
    rcases hd.eq_or_head with heq | ⟨v, hprod, hrest⟩
    · exfalso
      have hmem : Symbol.nonterminal (none : NT_H) ∈ w.map Symbol.terminal := by
        rw [← heq]; simp [H]
      simp at hmem
    · obtain ⟨rH, hrH, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
      simp only [H, Finset.mem_union] at hrH
      rcases hrH with h0 | h1 | h2 | h3 | h4
      · simp only [rules0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h0
        rcases h0 with ⟨qf, hqf, rfl⟩
        obtain ⟨n, hn⟩ := exists_derivesIn_of_derives hrest
        obtain ⟨y, hgy, hnw, hev, ht⟩ := htriple_fwd n M.start qf initK w hn
        rw [hsymOf_idxOf] at hgy
        refine ⟨y, hgy, ?_, hnw, ht⟩
        rw [DFA.mem_accepts, DFA.eval, hev]
        exact hqf
      · simp only [rules1, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_image, Finset.mem_univ] at h1
        rcases h1 with ⟨r, hr, qs, rfl⟩
        cases hrin
      · simp only [rules2, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
        rcases h2 with ⟨⟨q', k'⟩, hr2⟩
        cases hsk : symOf k' with
        | nonterminal _ => simp [hsk] at hr2
        | terminal t =>
          simp only [hsk] at hr2
          split_ifs at hr2 with ht
          · simp at hr2
          · simp only [Finset.mem_singleton] at hr2
            rw [hr2] at hrin; simp [H] at hrin
      · simp only [rules3, Finset.mem_biUnion, Finset.mem_univ, true_and] at h3
        rcases h3 with ⟨⟨p', k'⟩, hr3⟩
        cases hsk : symOf k' with
        | nonterminal _ => simp [hsk] at hr3
        | terminal t =>
          simp only [hsk] at hr3
          split_ifs at hr3 with ht
          · simp only [Finset.mem_singleton] at hr3
            rw [hr3] at hrin; simp [H] at hrin
          · simp at hr3
      · simp only [rules4, Finset.mem_biUnion, Finset.mem_univ, true_and] at h4
        rcases h4 with ⟨⟨p', k'⟩, hr4⟩
        cases hsk : symOf k' with
        | terminal _ => simp [hsk] at hr4
        | nonterminal B =>
          simp only [hsk] at hr4
          split_ifs at hr4 with hB
          · simp only [Finset.mem_singleton] at hr4
            rw [hr4] at hrin; simp [H] at hrin
          · simp at hr4
  · rintro ⟨y, hgy, hacc, hnw, rfl⟩
    obtain ⟨n, hn⟩ := exists_derivesIn_of_derives hgy
    have hn' : DerivesIn g n [symOf initK] y := by simpa [initK, hsymOf_idxOf] using hn
    have htail := htriple_bwd n M.start initK y hn' hnw
    have hqf : M.evalFrom M.start (weakId W y) ∈ M.accept := hacc
    have hmem0 : (⟨none, [.nonterminal (some (M.start, initK,
        M.evalFrom M.start (weakId W y)))]⟩ : ContextFreeRule T NT_H) ∈ H.rules := by
      simp only [H, Finset.mem_union]
      left
      simp only [rules0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, hqf, rfl⟩
    have hstep0 : H.Produces [.nonterminal H.initial]
        [.nonterminal (some (M.start, initK, M.evalFrom M.start (weakId W y)))] :=
      ⟨_, hmem0, ContextFreeRule.Rewrites.input_output⟩
    exact hstep0.trans_derives htail

/-- Every context-free language belongs to $\mathbf{CF_{REG}}$ (using $W = T$ and $F = T^*$). -/
theorem isCFReg_of_isContextFree {T : Type*} {L : Language T} (h : L.IsContextFree) :
    IsCFReg L := by
  rcases h with ⟨g, rfl⟩
  let W : Set (Symbol T g.NT) := Set.range Symbol.terminal
  have htop : (⊤ : Language W).IsRegular :=
    ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩, by
      ext x
      simp only [DFA.mem_accepts, DFA.eval, Set.mem_univ, true_iff]
      exact Set.mem_univ x⟩
  rw [isCFReg_iff]
  refine ⟨g, W, ⊤, htop, ?_⟩
  ext w
  rw [mem_finalizedLanguage_iff, ContextFreeGrammar.mem_language_iff]
  constructor
  · rintro ⟨y, hgy, -, hnw, rfl⟩
    have hnt : ∀ A : g.NT, Symbol.nonterminal A ∉ y := by
      intro A hA
      have hmemW := (weakIdNonW_eq_nil_iff.mp hnw) A hA
      rcases hmemW with ⟨t, ht⟩
      cases ht
    have hy := exists_map_terminal_of_forall_not_nonterminal hnt
    simpa [ContextFreeGrammar.Generates, ← hy] using hgy
  · intro hgen
    refine ⟨w.map Symbol.terminal, hgen, trivial, ?_, weakIdT_map_terminal w⟩
    rw [weakIdNonW_eq_nil_iff]
    intro A hA
    simp at hA

/-- Theorem 2 (`theorem:regular`, `main.tex:306-314`), pointwise form:
$L \in \mathbf{CF_{REG}} \iff L \in \mathbf{CF}$. -/
theorem isCFReg_iff_isContextFree {T : Type*} {L : Language T} :
    IsCFReg L ↔ L.IsContextFree :=
  ⟨fun h => by
    rcases isCFReg_iff.mp h with ⟨g, W, F, hF, rfl⟩
    exact lemma_contextFree g W F hF,
   isCFReg_of_isContextFree⟩

/-- Theorem 2 (`theorem:regular`, `main.tex:306-314`): $\mathbf{CF_{REG}} = \mathbf{CF}$. -/
theorem theorem_cfReg_eq_cf (T : Type*) :
    {L : Language T | IsCFReg L} = {L : Language T | L.IsContextFree} := by
  ext L
  exact isCFReg_iff_isContextFree

end Papers.arxiv_2309_08719
