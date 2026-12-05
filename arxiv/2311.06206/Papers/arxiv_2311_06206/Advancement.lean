module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2311_06206.Lattice

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Solitary Predicates with the Efficient Advancement Property (Section 6)

This module formalizes the core theory and algorithms of Section 6 of Vijay K. Garg and Robert P.
Streit, *Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`, `main.tex:732-962`;
see `AdvancementExamples.lean` for the Stable Marriage and Shapley–Scarf Housing Allocation
applications):

* **Definition 6 (`IsForbidden`, `HasEfficientAdvancement`, `main.tex:740-754`)**:
  We formalize forbidden indices, the lattice-linearity characterization
  (`isLatticeLinear_iff_forall_exists_forbidden`), the inter-chain forbiddenness propagation lemma
  (`IsForbidden.of_le_nextElem`, `coord_advanceSet_of_not_forbidden`), and a counterexample
  (`literal_efficientAdvancement_counterexample`) showing that the literal existential quantifier
  `∃ i ∈ A(G)` at `main.tex:745` does not suffice for Algorithm 3 (`main.tex:750-751, 787` require
  `∀ i ∈ A(G), forbidden(i, G, B)`).
* **Algorithm 3 (`Solitary`, `fig:alg-solitary`, `main.tex:783-791`)** and
  **Theorem `thm:singalg1` (`main.tex:761-764`)**:
  Combinatorial soundness, completeness, and least-element guarantee (`solitaryDetect_correct`),
  together with genuine Turing-machine polynomial-time complexity in `Cslib.Complexity.P`
  (`PolyTimeAdvancementFamily.detectProblem_mem_P`).
* **Theorem 8 (`main.tex:803-815`)**:
  For any lattice-linear predicate `B`, `leastPredicate P B` is solitary and detectable iff `B` is
  detectable (`isSolitary_leastPredicate`, `exists_leastPredicate_iff_of_isLatticeLinear`).
* **Definition 7 (Dual Efficient Advancement, `main.tex:919-930`)** and
  **Algorithm 4 (`Solitary2`, `fig:alg-solitary2`, `main.tex:933-947`)**:
  Dual forbiddenness, join-closure characterization, and bidirectional search correctness with
  the `min (level G_min) (posetCard - level Z_max)` round bound (`solitary2Detect_correct`).
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib.Complexity Turing.MultiTapeTM

/-! ## Definition 6: Forbidden Indices, Lattice-Linearity & Quantifier Counterexample -/

/-- **Forbidden index (`main.tex:746-747`)**: index `i` is *forbidden* in ideal `G` with respect to
predicate `B` iff every `H ≥ G` agreeing with `G` on coordinate `i` falsifies `B`. -/
@[expose] def IsForbidden {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (i : Fin n) (G : P.Ideal) : Prop :=
  ∀ H : P.Ideal, G ≤ H → P.coord H i = P.coord G i → ¬ B H

/-- Negation characterization of `IsForbidden`: index `i` is not forbidden at `G` iff some `H ≥ G`
with `H[i] = G[i]` satisfies `B`. -/
theorem not_isForbidden_iff {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {i : Fin n} {G : P.Ideal} :
    ¬ IsForbidden P B i G ↔ ∃ H : P.Ideal, G ≤ H ∧ P.coord H i = P.coord G i ∧ B H := by
  unfold IsForbidden
  push Not
  rfl

theorem IsForbidden.coord_lt_of_le {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {i : Fin n} {G H : P.Ideal} (hforb : IsForbidden P B i G) (hGH : G ≤ H) (hBH : B H) :
    P.coord G i < P.coord H i :=
  lt_of_le_of_ne (P.coord_mono hGH i) fun heq => hforb H hGH heq.symm hBH

/-- Inter-chain propagation of forbiddenness: if chain `j` is forbidden at `G` and element `x ∉ G`
on chain `i` precedes `P.nextElem G j`, then chain `i` is also forbidden at `G`. This lemma drives
the `maxChainLen` parallel round bound in Section 7 (`thm:antimono`). -/
theorem IsForbidden.of_le_nextElem {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {i j : Fin n} {G : P.Ideal} (hj : P.coord G j < P.chainLen j)
    (hforb : IsForbidden P B j G) {x : P.Elem} (hxG : x ∉ G) (hxi : P.chain x = i)
    (hle : x ≤ P.nextElem G j hj) : IsForbidden P B i G := by
  intro H hGH hcoord hBH
  have hltj : P.coord G j < P.coord H j := hforb.coord_lt_of_le hGH hBH
  have hnextH : P.nextElem G j hj ∈ H := P.nextElem_mem_of_coord_lt hj hltj
  have hxH : x ∈ H := H.lower hle hnextH
  have hlti : P.coord G i < P.coord H i := by
    classical
    rw [P.coord_eq_card_filter, P.coord_eq_card_filter]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro y hy
      simp only [Finset.mem_filter, P.mem_toFinset] at hy ⊢
      exact ⟨hGH hy.1, hy.2⟩
    · intro heq
      have hx_in : x ∈ (P.toFinset H).filter fun y => P.chain y = i :=
        Finset.mem_filter.2 ⟨P.mem_toFinset.2 hxH, hxi⟩
      rw [← heq] at hx_in
      exact hxG (P.mem_toFinset.1 (Finset.mem_filter.1 hx_in).1)
  omega

/-- Advancing on a set `J` of forbidden chains never changes the coordinate of any non-forbidden
chain `i`, even in the presence of arbitrary inter-chain poset dependencies. -/
theorem coord_advanceSet_of_not_forbidden {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {G : P.Ideal} {J : Finset (Fin n)} (hJ : ∀ j ∈ J, P.coord G j < P.chainLen j)
    (hforb : ∀ j ∈ J, IsForbidden P B j G) {i : Fin n} (hnot : ¬ IsForbidden P B i G) :
    P.coord (P.advanceSet G J hJ) i = P.coord G i := by
  classical
  have hEq : ((P.toFinset (P.advanceSet G J hJ)).filter fun x => P.chain x = i) =
      ((P.toFinset G).filter fun x => P.chain x = i) := by
    ext x
    simp only [Finset.mem_filter, P.mem_toFinset, P.mem_advanceSet_iff]
    constructor
    · rintro ⟨hxG | ⟨j, hj, hle⟩, hxi⟩
      · exact ⟨hxG, hxi⟩
      · by_cases hxG' : x ∈ G
        · exact ⟨hxG', hxi⟩
        · exact absurd (IsForbidden.of_le_nextElem (hJ j hj) (hforb j hj) hxG' hxi hle) hnot
    · rintro ⟨hxG, hxi⟩
      exact ⟨Or.inl hxG, hxi⟩
  rw [P.coord_eq_card_filter, P.coord_eq_card_filter, hEq]

/-- Literal Efficient Advancement formula from `main.tex:745`: requires only `∃ i ∈ A G` to be
forbidden. -/
@[expose] def HasLiteralEfficientAdvancement {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) : Prop :=
  ∀ G : P.Ideal, ¬ B G → ∃ i ∈ A G, IsForbidden P B i G

/-- **Definition 6 (Efficient Advancement Property, `main.tex:740-751`)**: whenever `¬ B G`,
`A G` returns a nonempty set of indices, *every* one of which is forbidden in `G` with respect to
`B` (matching the prose at `main.tex:750-751` and Algorithm 3 at `main.tex:787`). -/
@[expose] def HasEfficientAdvancement {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) : Prop :=
  ∀ G : P.Ideal, ¬ B G → (A G).Nonempty ∧ ∀ i ∈ A G, IsForbidden P B i G

/-- Counterexample (`main.tex:745` vs. `main.tex:750-751`): on `boolLattice 2` with the solitary
predicate `B(G) ↔ G = {0}`, the operator `A(G) = {0, 1}` satisfies the literal existential formula
`HasLiteralEfficientAdvancement`, yet advancing on all `i ∈ A(⊥)` jumps directly to `⊤`, skipping
the unique solution `{0}`. -/
theorem literal_efficientAdvancement_counterexample :
    let P := ChainPoset.boolLattice 2
    let e := ChainPoset.boolLatticeEquivFinset 2
    let target := e.symm {0}
    let B : P.Ideal → Prop := fun G => G = target
    let A : P.Ideal → Finset (Fin 2) := fun _ => {0, 1}
    IsSolitary P B ∧
    HasLiteralEfficientAdvancement P B A ∧
    ¬ HasEfficientAdvancement P B A ∧
    (∃ hadv : ∀ i ∈ A ⊥, P.coord ⊥ i < P.chainLen i,
      ¬ (P.advanceSet ⊥ (A ⊥) hadv ≤ target)) := by
  classical
  dsimp only
  let P := ChainPoset.boolLattice 2
  let e := ChainPoset.boolLatticeEquivFinset 2
  let target := e.symm {0}
  have hlen : ∀ i : Fin 2, P.chainLen i = 1 := fun i => ChainPoset.productChains_chainLen _ i
  have ht0 : P.coord target 0 = 1 := by
    rw [← ChainPoset.mem_boolLatticeEquivFinset_iff]
    change (0 : Fin 2) ∈ e (e.symm {0})
    rw [OrderIso.apply_symm_apply]
    simp
  have ht1 : P.coord target 1 = 0 := by
    have hnot : (1 : Fin 2) ∉ e target := by
      change (1 : Fin 2) ∉ e (e.symm {0})
      rw [OrderIso.apply_symm_apply]
      decide
    rw [ChainPoset.mem_boolLatticeEquivFinset_iff] at hnot
    have hle : P.coord target 1 ≤ P.chainLen 1 := P.coord_le_chainLen target 1
    have h1 : P.chainLen 1 = 1 := hlen 1
    change P.coord target 1 ≠ 1 at hnot
    omega
  refine ⟨fun G H hG hH => hG.trans hH.symm, ?_, ?_, ?_⟩
  · intro G hnot
    by_cases h0 : P.coord G 0 = 0
    · refine ⟨0, by simp, fun H _ hcoord hEq => ?_⟩
      subst hEq
      change P.coord target 0 = P.coord G 0 at hcoord
      omega
    · refine ⟨1, by simp, fun H _ hcoord hEq => ?_⟩
      subst hEq
      change P.coord target 1 = P.coord G 1 at hcoord
      have hG0 : P.coord G 0 = 1 := by
        have hle := P.coord_le_chainLen G 0
        have h1 := hlen 0
        omega
      have hG1 : P.coord G 1 = 0 := by omega
      have heqG : G = target := P.ext_coord fun i => by
        fin_cases i
        · exact hG0.trans ht0.symm
        · exact hG1.trans ht1.symm
      exact hnot heqG
  · intro hAll
    have hnotBot : ¬ (⊥ = target) := fun h => by
      have hc0 : P.coord ⊥ 0 = 0 := P.coord_bot 0
      rw [h] at hc0
      omega
    have hforb1 : IsForbidden P (· = target) 1 ⊥ := (hAll ⊥ hnotBot).2 1 (by simp)
    exact hforb1 target bot_le (by rw [ht1, P.coord_bot]) rfl
  · have hadv : ∀ i ∈ ({0, 1} : Finset (Fin 2)), P.coord ⊥ i < P.chainLen i := fun i _ => by
      rw [P.coord_bot, hlen i]
      omega
    refine ⟨hadv, fun hle => ?_⟩
    have h1 : P.coord ⊥ 1 < P.coord (P.advanceSet ⊥ {0, 1} hadv) 1 :=
      P.coord_lt_advanceSet ⊥ {0, 1} hadv (by simp)
    have h2 : P.coord (P.advanceSet ⊥ {0, 1} hadv) 1 ≤ P.coord target 1 := P.coord_mono hle 1
    omega

/-- **Lattice-Linear Predicate (`main.tex:796, 811`)**: a predicate `B` on `P.Ideal` is
*lattice-linear* (closed under finite meets) iff `B G ∧ B H → B (G ⊓ H)`. -/
@[expose] def IsLatticeLinear {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop) : Prop :=
  ∀ G H : P.Ideal, B G → B H → B (G ⊓ H)

/-- **Characterization of Lattice-Linearity (Garg 2020, `main.tex:796`)**: when `0 < n`, `B` is
closed under meets iff every state falsifying `B` has at least one forbidden index. -/
theorem isLatticeLinear_iff_forall_exists_forbidden {n : ℕ} (hn : 0 < n)
    (P : ChainPoset n) (B : P.Ideal → Prop) :
    IsLatticeLinear P B ↔ ∀ G : P.Ideal, ¬ B G → ∃ i : Fin n, IsForbidden P B i G := by
  classical
  constructor
  · intro hll G hnotB
    by_contra hno
    push Not at hno
    have hex : ∀ i : Fin n, ∃ H : P.Ideal, G ≤ H ∧ P.coord H i = P.coord G i ∧ B H := by
      intro i
      have hi := hno i
      unfold IsForbidden at hi
      push Not at hi
      exact hi
    choose f hf using hex
    have hinf_B : ∀ (S : Finset (Fin n)) (hne : S.Nonempty), B (S.inf' hne f) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hne; exact absurd rfl hne.ne_empty
      | @insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · simpa using (hf a).2.2
        · rw [Finset.inf'_insert hsne]
          exact hll _ _ (hf a).2.2 (ih hsne)
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let M : P.Ideal := Finset.univ.inf' huniv_ne f
    have hBM : B M := hinf_B Finset.univ huniv_ne
    have hGM : G ≤ M := Finset.le_inf' huniv_ne _ fun i _ => (hf i).1
    have hMG : M ≤ G := (P.le_iff_coord_le).2 fun i => by
      have hMi : M ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
      exact (P.coord_mono hMi i).trans_eq (hf i).2.1
    exact hnotB ((le_antisymm hGM hMG) ▸ hBM)
  · intro hforb G H hBG hBH
    by_contra hnot
    obtain ⟨i, hi⟩ := hforb (G ⊓ H) hnot
    have hmin := P.coord_inf G H i
    rcases le_total (P.coord G i) (P.coord H i) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact hi G inf_le_left hmin.symm hBG
    · rw [min_eq_right hle] at hmin
      exact hi H inf_le_right hmin.symm hBH

/-! ## Algorithm 3 (`Solitary`) & Theorem 7 (`thm:singalg1`, `main.tex:761-791`) -/

/-- One parallel round of Algorithm 3 (`Solitary`, `fig:alg-solitary`, `main.tex:783-791`):
returns `some G` if `B G` holds, `none` if some index `i ∈ A G` cannot be advanced, and otherwise
advances `G` on all `i ∈ A G` in parallel. -/
noncomputable def solitaryStep {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) (G : P.Ideal) : Option P.Ideal := by
  classical
  by_cases hB : B G
  · exact some G
  · by_cases hadv : ∀ i ∈ A G, P.coord G i < P.chainLen i
    · exact some (P.advanceSet G (A G) hadv)
    · exact none

/-- **Algorithm 3 (`Solitary`, `fig:alg-solitary`, `main.tex:783-791`)**: starting from `some ⊥`,
execute `r` parallel rounds of `solitaryStep` and return `some G` if the final state is `some G`
with `B G`, else `none` (`false`). -/
noncomputable def solitaryDetect {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) (r : ℕ) : Option P.Ideal := by
  classical
  let stepOpt : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A)
  match stepOpt^[r] (some ⊥) with
  | some G => exact if B G then some G else none
  | none => exact none

theorem solitaryStep_of_pred {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} {G : P.Ideal} (hB : B G) :
    solitaryStep P B A G = some G := by
  classical
  unfold solitaryStep
  simp [hB]

theorem solitaryStep_of_not_pred_of_lt {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} {G : P.Ideal} (hB : ¬ B G)
    (hlt : ∀ i ∈ A G, P.coord G i < P.chainLen i) :
    solitaryStep P B A G = some (P.advanceSet G (A G) hlt) := by
  classical
  unfold solitaryStep
  split_ifs
  rfl

theorem solitaryStep_of_not_pred_of_not_lt {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} {G : P.Ideal} (hB : ¬ B G)
    (hnotlt : ¬ ∀ i ∈ A G, P.coord G i < P.chainLen i) :
    solitaryStep P B A G = none := by
  classical
  unfold solitaryStep
  split_ifs
  rfl

theorem solitaryDetect_eq_some_iff {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} {r : ℕ} {G : P.Ideal} :
    solitaryDetect P B A r = some G ↔
      (fun o : Option P.Ideal => o.bind (solitaryStep P B A))^[r] (some ⊥) = some G ∧ B G := by
  classical
  let stepOpt : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A)
  have hdef : solitaryDetect P B A r =
      match stepOpt^[r] (some ⊥) with
      | some H => if B H then some H else none
      | none => none := rfl
  rw [hdef]
  cases h : stepOpt^[r] (some ⊥) with
  | none => simp
  | some H =>
    dsimp only
    by_cases hBH : B H
    · simp only [hBH, ↓reduceIte, Option.some.injEq]
      exact ⟨fun hHG => ⟨hHG, hHG ▸ hBH⟩, fun h' => h'.1⟩
    · simp only [hBH, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hHG hBG
      cases hHG
      exact hBH hBG

theorem solitaryDetect_isSome_iff {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} {r : ℕ} :
    (solitaryDetect P B A r).isSome ↔
      ∃ G : P.Ideal,
        (fun o : Option P.Ideal => o.bind (solitaryStep P B A))^[r] (some ⊥) = some G ∧ B G := by
  rw [Option.isSome_iff_exists]
  simp only [solitaryDetect_eq_some_iff]

/-- Loop invariant for Algorithm 3 (`Solitary`): at every round `k`, if the state is `some G`,
then `G ≤ H` for every satisfying `H` and either `B G` or `k ≤ level G`; if the state is `none`,
then `B` is undetectable. -/
theorem solitaryStep_iterate_inv {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hadvProp : HasEfficientAdvancement P B A) (k : ℕ) :
    let stepOpt : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A)
    match stepOpt^[k] (some ⊥) with
    | some G => (∀ H : P.Ideal, B H → G ≤ H) ∧ (B G ∨ k ≤ P.level G)
    | none => ¬ Detectable P B := by
  classical
  let stepOpt : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A)
  change match stepOpt^[k] (some ⊥) with
    | some G => (∀ H : P.Ideal, B H → G ≤ H) ∧ (B G ∨ k ≤ P.level G)
    | none => ¬ Detectable P B
  induction k with
  | zero =>
    exact ⟨fun _ _ => bot_le, Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases hst : stepOpt^[k] (some ⊥) with
    | none =>
      rw [hst] at ih
      simpa [stepOpt] using ih
    | some G =>
      rw [hst] at ih
      rcases ih with ⟨hleAll, hprog⟩
      dsimp only [stepOpt, Option.bind_some]
      unfold solitaryStep
      split_ifs with hB hadv
      · exact ⟨hleAll, Or.inl hB⟩
      · obtain ⟨hneA, hforbA⟩ := hadvProp G hB
        refine ⟨fun H hBH => ?_, ?_⟩
        · exact P.advanceSet_le_of_le_of_forall_lt hadv (hleAll H hBH) fun i hi =>
            (hforbA i hi).coord_lt_of_le (hleAll H hBH) hBH
        · rcases hprog with hBG | hk
          · exact absurd hBG hB
          · right
            have hlt := P.level_lt_level (P.lt_advanceSet G (A G) hadv hneA)
            omega
      · rintro ⟨H, hBH⟩
        apply hadv
        intro i hi
        have hlt := ((hadvProp G hB).2 i hi).coord_lt_of_le (hleAll H hBH) hBH
        exact lt_of_lt_of_le hlt (P.coord_le_chainLen H i)

/-- **Theorem `thm:singalg1` (Combinatorial Soundness, Completeness & Least-Element Guarantee,
`main.tex:761-791`)**: under `HasEfficientAdvancement P B A`, Algorithm 3 terminates within
`≤ |P|` steps, detects `B` accurately, and whenever `B` is detectable returns the unique least
element satisfying `B` (and hence the unique solution when `B` is solitary). -/
theorem solitaryDetect_correct {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hadvProp : HasEfficientAdvancement P B A) :
    ((solitaryDetect P B A P.posetCard).isSome ↔ Detectable P B) ∧
    (∀ G, solitaryDetect P B A P.posetCard = some G → B G ∧ ∀ H : P.Ideal, B H → G ≤ H) := by
  classical
  have hinv := solitaryStep_iterate_inv hadvProp P.posetCard
  dsimp only at hinv
  let stepOpt : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A)
  have hdet_eq : solitaryDetect P B A P.posetCard =
      match stepOpt^[P.posetCard] (some ⊥) with
      | some G => if B G then some G else none
      | none => none := rfl
  cases hst : stepOpt^[P.posetCard] (some ⊥) with
  | none =>
    rw [hst] at hinv
    rw [hdet_eq, hst]
    exact ⟨by simp [hinv], fun _ h => by cases h⟩
  | some G =>
    rw [hst] at hinv
    rcases hinv with ⟨hleAll, hprog⟩
    rw [hdet_eq, hst]
    dsimp only
    have hBG_iff : B G ↔ Detectable P B := by
      constructor
      · intro hBG; exact ⟨G, hBG⟩
      · rintro ⟨H, hBH⟩
        rcases hprog with hBG | hlev
        · exact hBG
        · have htop : G = ⊤ :=
            P.eq_top_of_level_eq_posetCard (le_antisymm (P.level_le_posetCard G) hlev)
          have hHtop : H = ⊤ := le_antisymm le_top (htop ▸ hleAll H hBH)
          exact (htop.trans hHtop.symm) ▸ hBH
    split_ifs with hBG
    · exact ⟨by simp [hBG_iff.1 hBG], fun G' hEq => by cases hEq; exact ⟨hBG, hleAll⟩⟩
    · exact ⟨by simp [mt hBG_iff.2 hBG], fun _ h => by cases h⟩

/-! ## Polynomial-Time Complexity (Theorem `thm:singalg1` in `Cslib.Complexity.P`) -/

/-- A uniform family of predicate detection problems equipped with a polynomial-time efficient
advancement oracle (`main.tex:761-764`). -/
structure PolyTimeAdvancementFamily (I : Type) (enc : I ↪ List Bool) where
  /-- Number of chains `n(x)` for instance `x`. -/
  numChains : I → ℕ
  /-- Chain-decomposed poset `P(x)`. -/
  poset : (x : I) → ChainPoset (numChains x)
  /-- Predicate `B_x` on `L(x)`. -/
  pred : (x : I) → (poset x).Ideal → Prop
  /-- Polynomial-time constructor of the initial coordinate vector `[0, ..., 0]`. -/
  initState : I → List ℕ
  /-- `initState` is computable in polynomial time. -/
  initState_polyTime : ComputableInPolyTime initState enc (encList encNat)
  /-- `initState x` is the coordinate vector of `⊥`. -/
  initState_eq : ∀ x, initState x = List.ofFn fun i : Fin (numChains x) => (poset x).coord ⊥ i
  /-- Polynomial-time predicate checker `B_x(G)` on coordinate vectors. -/
  predCheck : I × List ℕ → Bool
  /-- `predCheck` is computable in polynomial time. -/
  predCheck_polyTime : ComputableInPolyTime predCheck (encPair enc (encList encNat)) encBool
  /-- `predCheck` agrees with `pred x G` on valid coordinate vectors. -/
  predCheck_eq : ∀ x (G : (poset x).Ideal),
    predCheck (x, List.ofFn fun i => (poset x).coord G i) = true ↔ pred x G
  /-- Polynomial-time advancement operator returning the next coordinate vector (or `none` if
  some forbidden index cannot be advanced). -/
  advStep : I × List ℕ → Option (List ℕ)
  /-- `advStep` is computable in polynomial time. -/
  advStep_polyTime :
    ComputableInPolyTime advStep (encPair enc (encList encNat)) (encOption (encList encNat))
  /-- Efficient advancement soundness and progress specification: whenever `¬ B_x(G)`,
  either `advStep` returns `some v'` advancing on a nonempty set `J` of forbidden advanceable
  indices, or it returns `none` certifying a forbidden non-advanceable index. -/
  advStep_spec : ∀ x (G : (poset x).Ideal), ¬ pred x G →
    (∃ (J : Finset (Fin (numChains x)))
        (hJ : ∀ i ∈ J, (poset x).coord G i < (poset x).chainLen i),
      J.Nonempty ∧ (∀ i ∈ J, IsForbidden (poset x) (pred x) i G) ∧
      advStep (x, List.ofFn fun j => (poset x).coord G j) =
        some (List.ofFn fun j => (poset x).coord ((poset x).advanceSet G J hJ) j)) ∨
    (advStep (x, List.ofFn fun j => (poset x).coord G j) = none ∧
      ∃ i : Fin (numChains x),
        (poset x).coord G i = (poset x).chainLen i ∧ IsForbidden (poset x) (pred x) i G)
  /-- Unary polynomial bound on `|P(x)|`. -/
  maxSteps : I → ℕ
  /-- `maxSteps` is computable in polynomial time in unary. -/
  maxSteps_polyTime : ComputableInPolyTime maxSteps enc encUnary
  /-- `maxSteps x` bounds the poset cardinality `|P(x)|`. -/
  posetCard_le : ∀ x, (poset x).posetCard ≤ maxSteps x

namespace PolyTimeAdvancementFamily

/-- The decision problem associated with a `PolyTimeAdvancementFamily`: decide `B_x(L_x)`. -/
@[expose] def DetectProblem {I : Type} {enc : I ↪ List Bool}
    (F : PolyTimeAdvancementFamily I enc) : Set I :=
  {x | Detectable (F.poset x) (F.pred x)}

private theorem length_encNat_le_self (k : ℕ) : (encNat k).length ≤ k := by
  induction k using Nat.binaryRec with
  | zero => change (Nat.bits 0).length ≤ 0; simp
  | bit b n ih =>
    change (Nat.bits (Nat.bit b n)).length ≤ Nat.bit b n
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all), List.length_cons]
      have hih : (Nat.bits n).length ≤ n := ih
      cases b with
      | false =>
        have hn : n ≠ 0 := fun hn => h ⟨hn, rfl⟩
        simp only [Nat.bit_false]; omega
      | true => simp only [Nat.bit_true]; omega

private theorem length_encList_nat_le_of_all_le {l : List ℕ} {B : ℕ}
    (hle : ∀ a ∈ l, a ≤ B) : (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ha : a ≤ B := hle a (by simp)
    have hrest := ih (fun b hb => hle b (by simp [hb]))
    have hnat : (encNat a).length ≤ a := length_encNat_le_self a
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- **Theorem `thm:singalg1` (`main.tex:761-764`)**: Every predicate family with a polynomial-time
efficient advancement oracle is decidable in polynomial time (`Cslib.Complexity.P`). -/
theorem detectProblem_mem_P {I : Type} {enc : I ↪ List Bool}
    (F : PolyTimeAdvancementFamily I enc) : F.DetectProblem ∈ P enc := by
  let step : I → Option (List ℕ) → Option (List ℕ) := fun x o =>
    match o with
    | none => none
    | some v => if F.predCheck (x, v) then some v else F.advStep (x, v)
  have hstep : ComputableInPolyTime (fun p : I × Option (List ℕ) => step p.1 p.2)
      (encPair enc (encOption (encList encNat))) (encOption (encList encNat)) := by
    have hsome : ComputableInPolyTime
        (fun q : I × List ℕ => if F.predCheck q then some q.2 else F.advStep q)
        (encPair enc (encList encNat)) (encOption (encList encNat)) :=
      ComputableInPolyTime.ite' F.predCheck_polyTime
        ((ComputableInPolyTime.optionSome (encList encNat)).comp
          (ComputableInPolyTime.snd enc (encList encNat)))
        F.advStep_polyTime
    have hnone : ComputableInPolyTime (fun _ : I => (none : Option (List ℕ)))
        enc (encOption (encList encNat)) := ComputableInPolyTime.const none
    have hmatch : (fun p : I × Option (List ℕ) => step p.1 p.2) =
        fun p => Option.elim p.2 none (fun v => if F.predCheck (p.1, v) then some v
          else F.advStep (p.1, v)) := by
      funext ⟨x, o⟩; cases o <;> rfl
    rw [hmatch]
    exact ComputableInPolyTime.optionElimWithInput (ComputableInPolyTime.snd enc _)
      (hnone.comp (ComputableInPolyTime.fst enc _))
      (hsome.comp ((ComputableInPolyTime.fst enc _).comp (ComputableInPolyTime.fst _ _) |>.prod
        (ComputableInPolyTime.snd _ _)))
  let initOpt : I → Option (List ℕ) := fun x => some (F.initState x)
  have hinitOpt : ComputableInPolyTime initOpt enc (encOption (encList encNat)) :=
    (ComputableInPolyTime.optionSome (encList encNat)).comp F.initState_polyTime
  let inv : I → ℕ → Option (List ℕ) → Prop := fun x k o =>
    match o with
    | none => ¬ Detectable (F.poset x) (F.pred x)
    | some v =>
        ∃ G : (F.poset x).Ideal,
          v = (List.ofFn fun i => (F.poset x).coord G i) ∧
          (∀ H : (F.poset x).Ideal, F.pred x H → G ≤ H) ∧
          (F.pred x G ∨ k ≤ (F.poset x).level G)
  have hnum_poly : PolyBounded (fun x => (enc x).length) F.numChains := by
    refine F.initState_polyTime.polyBounded_length.mono fun x => ?_
    have hlen : F.numChains x = (F.initState x).length := by
      rw [F.initState_eq x, List.length_ofFn]
    rw [hlen]
    exact length_le_length_encList encNat (F.initState x)
  have hmax_poly : PolyBounded (fun x => (enc x).length) F.maxSteps :=
    F.maxSteps_polyTime.polyBounded
  let size : I → ℕ := fun x => F.numChains x * (2 * F.maxSteps x + 1) + 2
  have hsize : PolyBounded (fun x => (enc x).length) size := by
    have h1 : PolyBounded (fun x => (enc x).length) (fun x => 2 * F.maxSteps x + 1) :=
      ((PolyBounded.const 2).mul hmax_poly).add (PolyBounded.const 1)
    exact (hnum_poly.mul h1).add (PolyBounded.const 2)
  have hiter := ComputableInPolyTime.iterateWith_spec (par := id) (count := F.maxSteps)
    (init := initOpt) (step := step) ComputableInPolyTime.id' F.maxSteps_polyTime
    hinitOpt hstep inv
    (fun x => ⟨⊥, F.initState_eq x, fun _ _ => bot_le, Or.inr (Nat.zero_le _)⟩)
    (fun x k o _ hinv => by
      cases o with
      | none => exact hinv
      | some v =>
        rcases hinv with ⟨G, rfl, hleAll, hprog⟩
        dsimp only [step, id]
        split_ifs with hcheck
        · exact ⟨G, rfl, hleAll, Or.inl ((F.predCheck_eq x G).1 hcheck)⟩
        · have hnotB : ¬ F.pred x G := fun h => hcheck ((F.predCheck_eq x G).2 h)
          rcases F.advStep_spec x G hnotB with
            ⟨J, hJ, hneJ, hforbJ, hstepEq⟩ | ⟨hstepNone, i, hmax_i, hforb_i⟩
          · rw [hstepEq]
            refine ⟨(F.poset x).advanceSet G J hJ, rfl, fun H hBH => ?_, ?_⟩
            · exact (F.poset x).advanceSet_le_of_le_of_forall_lt hJ (hleAll H hBH) fun j hj =>
                (hforbJ j hj).coord_lt_of_le (hleAll H hBH) hBH
            · rcases hprog with hBG | hk
              · exact absurd hBG hnotB
              · right
                have hlt := (F.poset x).level_lt_level ((F.poset x).lt_advanceSet G J hJ hneJ)
                omega
          · rw [hstepNone]
            rintro ⟨H, hBH⟩
            have hlt := hforb_i.coord_lt_of_le (hleAll H hBH) hBH
            have hle := (F.poset x).coord_le_chainLen H i
            omega)
    hsize
    (fun x _ o _ hinv => by
      cases o with
      | none =>
        rw [encOption_none]
        simp only [List.length_nil]
        exact Nat.zero_le _
      | some v =>
        rcases hinv with ⟨G, rfl, -, -⟩
        have hbound : ∀ a ∈ (List.ofFn fun i => (F.poset x).coord G i), a ≤ F.maxSteps x := by
          intro a ha
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
          have h1 : (F.poset x).coord G i ≤ (F.poset x).level G := by
            rw [← (F.poset x).sum_coord_eq_level]
            exact Finset.single_le_sum (f := fun j => (F.poset x).coord G j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact h1.trans (((F.poset x).level_le_posetCard G).trans (F.posetCard_le x))
        have hlen := length_encList_nat_le_of_all_le hbound
        rw [encOption_some, List.length_cons]
        simp only [List.length_ofFn] at hlen
        dsimp only [size]
        omega)
  let decider : I → Bool := fun x =>
    Option.elim ((step x)^[F.maxSteps x] (initOpt x)) false fun v => F.predCheck (x, v)
  have hdec : ComputableInPolyTime decider enc encBool :=
    ComputableInPolyTime.optionElimWithInput hiter.1 (ComputableInPolyTime.const false)
      F.predCheck_polyTime
  refine mem_P.2 ⟨decider, hdec, fun x => ?_⟩
  have hinv := hiter.2 x
  dsimp only [decider, id] at hinv ⊢
  cases hfinal : (step x)^[F.maxSteps x] (initOpt x) with
  | none =>
    rw [hfinal] at hinv
    simp only [Option.elim_none, Bool.false_eq_true, DetectProblem]
    exact iff_false_intro hinv
  | some v =>
    rw [hfinal] at hinv
    rcases hinv with ⟨G, rfl, hleAll, hprog⟩
    simp only [Option.elim_some, F.predCheck_eq x G, DetectProblem]
    constructor
    · rintro ⟨H, hBH⟩
      rcases hprog with hBG | hlev
      · exact hBG
      · have htop : G = ⊤ :=
          (F.poset x).eq_top_of_level_eq_posetCard
            (le_antisymm ((F.poset x).level_le_posetCard G) ((F.posetCard_le x).trans hlev))
        have hHtop : H = ⊤ := le_antisymm le_top (htop ▸ hleAll H hBH)
        exact (htop.trans hHtop.symm) ▸ hBH
    · intro hBG
      exact ⟨G, hBG⟩

end PolyTimeAdvancementFamily

/-! ## Theorem 8: Least-Element Solitary Predicate (`main.tex:803-815`) -/

/-- **Least-element predicate `B'` (`main.tex:804-805`)**:
`B'(G) ↔ B(G) ∧ ∀ H, B(H) → G ≤ H`. -/
@[expose] def leastPredicate {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop) : P.Ideal → Prop :=
  fun G => B G ∧ ∀ H : P.Ideal, B H → G ≤ H

/-- Semantic characterization of `leastPredicate`. -/
theorem leastPredicate_iff {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop} {G : P.Ideal} :
    leastPredicate P B G ↔ B G ∧ ∀ H : P.Ideal, B H → G ≤ H :=
  Iff.rfl

/-- **Theorem 8 (`main.tex:803-815`, Part 1)**: For any predicate `B`, `leastPredicate P B` is
always solitary. -/
theorem isSolitary_leastPredicate {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop) :
    IsSolitary P (leastPredicate P B) :=
  fun _ _ hG hH => le_antisymm (hG.2 _ hH.1) (hH.2 _ hG.1)

/-- **Theorem 8 (`main.tex:803-815`, Part 2)**: When `B` is lattice-linear (closed under meets),
`leastPredicate P B` is detectable iff `B` is detectable, and when `B` is detectable there is a
unique least satisfying element `G_min` with `leastPredicate P B G ↔ G = G_min`. -/
theorem exists_leastPredicate_iff_of_isLatticeLinear {n : ℕ} {P : ChainPoset n}
    {B : P.Ideal → Prop} (hll : IsLatticeLinear P B) :
    Detectable P (leastPredicate P B) ↔ Detectable P B := by
  classical
  constructor
  · rintro ⟨G, hBG, -⟩; exact ⟨G, hBG⟩
  · rintro ⟨G₀, hBG₀⟩
    let S : Finset P.Ideal := Finset.univ.filter B
    have hSne : S.Nonempty := ⟨G₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hBG₀⟩⟩
    have hinf_B : ∀ (T : Finset P.Ideal) (hTne : T.Nonempty), (∀ x ∈ T, B x) →
        B (T.inf' hTne id) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro hne _; exact absurd rfl hne.ne_empty
      | @insert a t ha ih =>
        intro _ hall
        rcases t.eq_empty_or_nonempty with rfl | htne
        · simpa using hall a (Finset.mem_singleton_self a)
        · rw [Finset.inf'_insert htne]
          exact hll _ _ (hall a (Finset.mem_insert_self a t))
            (ih htne fun x hx => hall x (Finset.mem_insert_of_mem hx))
    refine ⟨S.inf' hSne id, hinf_B S hSne fun x hx => (Finset.mem_filter.1 hx).2, fun H hBH => ?_⟩
    exact Finset.inf'_le id (Finset.mem_filter.2 ⟨Finset.mem_univ _, hBH⟩)

/-- Algorithm 3 (`solitaryDetect`) applied to a predicate `B` with efficient advancement directly
computes the unique state satisfying `leastPredicate P B` (`main.tex:858-860`). -/
theorem solitaryDetect_satisfies_leastPredicate {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hadvProp : HasEfficientAdvancement P B A)
    {G : P.Ideal} (hEq : solitaryDetect P B A P.posetCard = some G) :
    leastPredicate P B G :=
  (solitaryDetect_correct hadvProp).2 G hEq

/-! ## Definition 7 (Dual Efficient Advancement) & Algorithm 4 (`Solitary2`, `main.tex:919-962`) -/

/-- **Dual forbidden index (`main.tex:924-925`)**: index `i` is *dual-forbidden* in `G` iff every
`H ≤ G` agreeing with `G` on coordinate `i` falsifies `B`. -/
@[expose] def IsDualForbidden {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (i : Fin n) (G : P.Ideal) : Prop :=
  ∀ H : P.Ideal, H ≤ G → P.coord H i = P.coord G i → ¬ B H

theorem IsDualForbidden.coord_lt_of_le {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {i : Fin n} {G H : P.Ideal} (hforb : IsDualForbidden P B i G) (hHG : H ≤ G) (hBH : B H) :
    P.coord H i < P.coord G i :=
  lt_of_le_of_ne (P.coord_mono hHG i) fun heq => hforb H hHG heq hBH

/-- **Definition 7 (Dual of Efficient Advancement Property, `main.tex:919-930`)**: sharpened to
universal quantification over `A₂ G` matching Algorithm 4 (`main.tex:941`). -/
@[expose] def HasDualEfficientAdvancement {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A₂ : P.Ideal → Finset (Fin n)) : Prop :=
  ∀ G : P.Ideal, ¬ B G → (A₂ G).Nonempty ∧ ∀ i ∈ A₂ G, IsDualForbidden P B i G

/-- **Dual Lattice-Linearity (Join-Closure, `main.tex:912-913, 956`)**: `B` is closed under joins.
-/
@[expose] def IsDualLatticeLinear {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop) : Prop :=
  ∀ G H : P.Ideal, B G → B H → B (G ⊔ H)

/-- Join-closure characterization (`main.tex:912-913`): when `0 < n`, `B` is closed under joins iff
every state falsifying `B` has at least one dual-forbidden index. -/
theorem isDualLatticeLinear_iff_forall_exists_dualForbidden {n : ℕ} (hn : 0 < n)
    (P : ChainPoset n) (B : P.Ideal → Prop) :
    IsDualLatticeLinear P B ↔ ∀ G : P.Ideal, ¬ B G → ∃ i : Fin n, IsDualForbidden P B i G := by
  classical
  constructor
  · intro hdll G hnotB
    by_contra hno
    push Not at hno
    have hex : ∀ i : Fin n, ∃ H : P.Ideal, H ≤ G ∧ P.coord H i = P.coord G i ∧ B H := by
      intro i
      have hi := hno i
      unfold IsDualForbidden at hi
      push Not at hi
      exact hi
    choose f hf using hex
    have hsup_B : ∀ (S : Finset (Fin n)) (hne : S.Nonempty), B (S.sup' hne f) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hne; exact absurd rfl hne.ne_empty
      | @insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · simpa using (hf a).2.2
        · rw [Finset.sup'_insert hsne]
          exact hdll _ _ (hf a).2.2 (ih hsne)
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let M : P.Ideal := Finset.univ.sup' huniv_ne f
    have hBM : B M := hsup_B Finset.univ huniv_ne
    have hMG : M ≤ G := Finset.sup'_le huniv_ne _ fun i _ => (hf i).1
    have hGM : G ≤ M := (P.le_iff_coord_le).2 fun i => by
      have hiM : f i ≤ M := Finset.le_sup' f (Finset.mem_univ i)
      exact (hf i).2.1.symm.le.trans (P.coord_mono hiM i)
    exact hnotB ((le_antisymm hGM hMG) ▸ hBM)
  · intro hforb G H hBG hBH
    by_contra hnot
    obtain ⟨i, hi⟩ := hforb (G ⊔ H) hnot
    have hmax := P.coord_sup G H i
    rcases le_total (P.coord G i) (P.coord H i) with hle | hle
    · rw [max_eq_right hle] at hmax
      exact hi H le_sup_right hmax.symm hBH
    · rw [max_eq_left hle] at hmax
      exact hi G le_sup_left hmax.symm hBG

/-- One parallel retreat round from the top of the lattice (`main.tex:941-943`). -/
noncomputable def dualSolitaryStep {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A₂ : P.Ideal → Finset (Fin n)) (Z : P.Ideal) : Option P.Ideal := by
  classical
  by_cases hB : B Z
  · exact some Z
  · by_cases hret : ∀ j ∈ A₂ Z, 0 < P.coord Z j
    · exact some (P.retreatSet Z (A₂ Z) hret)
    · exact none

/-- Loop invariant for top-down dual advancement. -/
theorem dualSolitaryStep_iterate_inv {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A₂ : P.Ideal → Finset (Fin n)} (hdualProp : HasDualEfficientAdvancement P B A₂) (k : ℕ) :
    let stepOpt : Option P.Ideal → Option P.Ideal := fun o => o.bind (dualSolitaryStep P B A₂)
    match stepOpt^[k] (some ⊤) with
    | some Z => (∀ H : P.Ideal, B H → H ≤ Z) ∧ (B Z ∨ P.level Z + k ≤ P.posetCard)
    | none => ¬ Detectable P B := by
  classical
  let stepOpt : Option P.Ideal → Option P.Ideal := fun o => o.bind (dualSolitaryStep P B A₂)
  change match stepOpt^[k] (some ⊤) with
    | some Z => (∀ H : P.Ideal, B H → H ≤ Z) ∧ (B Z ∨ P.level Z + k ≤ P.posetCard)
    | none => ¬ Detectable P B
  induction k with
  | zero =>
    exact ⟨fun _ _ => le_top, Or.inr (by rw [P.level_top, Nat.add_zero])⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases hst : stepOpt^[k] (some ⊤) with
    | none =>
      rw [hst] at ih
      simpa [stepOpt] using ih
    | some Z =>
      rw [hst] at ih
      rcases ih with ⟨hgeAll, hprog⟩
      dsimp only [stepOpt, Option.bind_some]
      unfold dualSolitaryStep
      split_ifs with hB hret
      · exact ⟨hgeAll, Or.inl hB⟩
      · obtain ⟨hneA, hforbA⟩ := hdualProp Z hB
        refine ⟨fun H hBH => ?_, ?_⟩
        · exact P.le_retreatSet_of_le_of_forall_lt hret (hgeAll H hBH) fun j hj =>
            (hforbA j hj).coord_lt_of_le (hgeAll H hBH) hBH
        · rcases hprog with hBZ | hk
          · exact absurd hBZ hB
          · right
            have hlt := P.level_lt_level (P.retreatSet_lt Z (A₂ Z) hret hneA)
            omega
      · rintro ⟨H, hBH⟩
        apply hret
        intro j hj
        have hlt := ((hdualProp Z hB).2 j hj).coord_lt_of_le (hgeAll H hBH) hBH
        omega

/-- **Algorithm 4 (`Solitary2`, `fig:alg-solitary2`, `main.tex:933-947`)**: runs bottom-up
advancement from `⊥` and top-down dual advancement from `⊤` in lockstep for `r` rounds, returning
a satisfying state as soon as either side reaches one. -/
noncomputable def solitary2Detect {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A₁ A₂ : P.Ideal → Finset (Fin n)) (r : ℕ) : Option P.Ideal := by
  classical
  let stepUp : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A₁)
  let stepDn : Option P.Ideal → Option P.Ideal := fun o => o.bind (dualSolitaryStep P B A₂)
  match stepUp^[r] (some ⊥), stepDn^[r] (some ⊤) with
  | some G, some Z => exact if B G then some G else if B Z then some Z else none
  | some G, none => exact if B G then some G else none
  | none, some Z => exact if B Z then some Z else none
  | none, none => exact none

/-- **Correctness & Bidirectional Distance Bound of Algorithm 4 (`Solitary2`,
`main.tex:933-961`)**:
1. At `r = P.posetCard`, `solitary2Detect` accurately detects `B` and returns a satisfying state.
2. Whenever `B` is detectable with least solution `G_min` and greatest solution `Z_max`,
   `solitary2Detect` already finds a satisfying state within
   `r = min (P.level G_min) (P.posetCard - P.level Z_max)` rounds! -/
theorem solitary2Detect_correct {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A₁ A₂ : P.Ideal → Finset (Fin n)}
    (hadvProp : HasEfficientAdvancement P B A₁)
    (hdualProp : HasDualEfficientAdvancement P B A₂) :
    (∀ r G, solitary2Detect P B A₁ A₂ r = some G → B G) ∧
    ((solitary2Detect P B A₁ A₂ P.posetCard).isSome ↔ Detectable P B) ∧
    (∀ G_min Z_max : P.Ideal, B G_min → B Z_max →
      (solitary2Detect P B A₁ A₂ (min (P.level G_min) (P.posetCard - P.level Z_max))).isSome) := by
  classical
  let stepUp : Option P.Ideal → Option P.Ideal := fun o => o.bind (solitaryStep P B A₁)
  let stepDn : Option P.Ideal → Option P.Ideal := fun o => o.bind (dualSolitaryStep P B A₂)
  have h2def : ∀ r, solitary2Detect P B A₁ A₂ r =
      match stepUp^[r] (some ⊥), stepDn^[r] (some ⊤) with
      | some G, some Z => if B G then some G else if B Z then some Z else none
      | some G, none => if B G then some G else none
      | none, some Z => if B Z then some Z else none
      | none, none => none := fun _ => rfl
  have hsound : ∀ r G, solitary2Detect P B A₁ A₂ r = some G → B G := by
    intro r G hEq
    rw [h2def] at hEq
    cases h1 : stepUp^[r] (some ⊥) <;> cases h2 : stepDn^[r] (some ⊤) <;>
      rw [h1, h2] at hEq <;> dsimp only at hEq
    · cases hEq
    · split_ifs at hEq with hB
      · cases hEq; exact hB
    · split_ifs at hEq with hB
      · cases hEq; exact hB
    · split_ifs at hEq with hB1 hB2
      · cases hEq; exact hB1
      · cases hEq; exact hB2
  have hbidir : ∀ G_min Z_max : P.Ideal, B G_min → B Z_max →
      (solitary2Detect P B A₁ A₂ (min (P.level G_min) (P.posetCard - P.level Z_max))).isSome := by
    intro G_min Z_max hBG hBZ
    set r := min (P.level G_min) (P.posetCard - P.level Z_max)
    have hUp := solitaryStep_iterate_inv hadvProp r
    have hDn := dualSolitaryStep_iterate_inv hdualProp r
    dsimp only at hUp hDn
    cases h1 : stepUp^[r] (some ⊥) with
    | none =>
      rw [h1] at hUp
      exact absurd ⟨G_min, hBG⟩ hUp
    | some G =>
      cases h2 : stepDn^[r] (some ⊤) with
      | none =>
        rw [h2] at hDn
        exact absurd ⟨Z_max, hBZ⟩ hDn
      | some Z =>
        rw [h1] at hUp
        rw [h2] at hDn
        have hBG_or_BZ : B G ∨ B Z := by
          rcases le_total (P.level G_min) (P.posetCard - P.level Z_max) with hle | hle
          · have hr : r = P.level G_min := min_eq_left hle
            rcases hUp.2 with hB1 | hlev
            · exact Or.inl hB1
            · have hG_le : G ≤ G_min := hUp.1 G_min hBG
              have hlev_le : P.level G ≤ P.level G_min := P.level_mono hG_le
              have heq : G = G_min := P.eq_of_le_of_level_eq hG_le (by omega)
              exact Or.inl (heq ▸ hBG)
          · have hr : r = P.posetCard - P.level Z_max := min_eq_right hle
            rcases hDn.2 with hB2 | hlev
            · exact Or.inr hB2
            · have hZ_ge : Z_max ≤ Z := hDn.1 Z_max hBZ
              have hlev_ge : P.level Z_max ≤ P.level Z := P.level_mono hZ_ge
              have hmax_le : P.level Z_max ≤ P.posetCard := P.level_le_posetCard Z_max
              have heq : Z_max = Z := P.eq_of_le_of_level_eq hZ_ge (by omega)
              exact Or.inr (heq ▸ hBZ)
        rw [h2def, h1, h2]
        dsimp only
        rcases hBG_or_BZ with hB1 | hB2
        · simp [hB1]
        · by_cases hB1 : B G
          · simp [hB1]
          · simp [hB1, hB2]
  refine ⟨hsound, ?_, hbidir⟩
  constructor
  · intro hsome
    obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨G, hsound _ G hG⟩
  · rintro ⟨H, hBH⟩
    have hUp := solitaryStep_iterate_inv hadvProp P.posetCard
    dsimp only at hUp
    cases h1 : stepUp^[P.posetCard] (some ⊥) with
    | none =>
      rw [h1] at hUp
      exact absurd ⟨H, hBH⟩ hUp
    | some G =>
      rw [h1] at hUp
      have hBG : B G := by
        rcases hUp.2 with hB1 | hlev
        · exact hB1
        · have htop : G = ⊤ :=
            P.eq_top_of_level_eq_posetCard (le_antisymm (P.level_le_posetCard G) hlev)
          have hHtop : H = ⊤ := le_antisymm le_top (htop ▸ hUp.1 H hBH)
          exact (htop.trans hHtop.symm) ▸ hBH
      rw [h2def, h1]
      cases h2 : stepDn^[P.posetCard] (some ⊤) <;> dsimp only <;> simp [hBG]

end Papers.arxiv_2311_06206
