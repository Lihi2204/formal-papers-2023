module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.Linearization
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Deterministic Tree Automata, Finite-Color Ramsey, and Computable `TAHom` Graph Analysis

This module develops the self-contained automata-theoretic infrastructure needed to prove
regularity characterization and decidability for unambiguous `TAHom` (`TAHomRegularity.lean`)
under standard Lean axioms:

* Complete bottom-up deterministic tree automata (`DTA`) and subset determinization
  (`exists_dta_of_isRegular`).
* Infinite-pigeonhole Ramsey theorem for monochromatic 4-cliques (`ramsey_fin_color_four`).
* Computable finite fixed-point constructions for `TAHom`:
  - `TAHom.nonemptyStates` (`q ∈ U.nonemptyStates ↔ (U.stateLanguage q).Nonempty`),
  - `TAHom.coAccessibleStates` (`q ∈ U.coAccessibleStates ↔ ∃` accepting run visiting `q`),
  - `TAHom.reachPlus` and `TAHom.infiniteStates`
    (`q ∈ U.infiniteStates ↔ (U.stateLanguage q).Infinite`),
  - Exact height bound `height_le_of_not_mem_infiniteStates`: if `q ∉ U.infiniteStates`, then
    every `t ∈ U.stateLanguage q` satisfies `t.height ≤ Fintype.card Q * U.maxLhsHeight`.
* Computable regularity decision procedure `TAHom.decideRegularity : Bool` and the sufficiency
  direction `language_linearize_eq_of_decideRegularity`.

## Main definitions

* `Papers.arxiv_2309_02761.DTA`
* `Papers.arxiv_2309_02761.TAHom.nonemptyStates`
* `Papers.arxiv_2309_02761.TAHom.coAccessibleStates`
* `Papers.arxiv_2309_02761.TAHom.infiniteStates`
* `Papers.arxiv_2309_02761.TAHom.decideRegularity`

## Main results

* `Papers.arxiv_2309_02761.exists_dta_of_isRegular`
* `Papers.arxiv_2309_02761.ramsey_fin_color_four`
* `Papers.arxiv_2309_02761.TAHom.mem_nonemptyStates_iff`
* `Papers.arxiv_2309_02761.TAHom.mem_coAccessibleStates_iff`
* `Papers.arxiv_2309_02761.TAHom.mem_infiniteStates_iff`
* `Papers.arxiv_2309_02761.TAHom.language_linearize_eq_of_decideRegularity`
* `Papers.arxiv_2309_02761.TAHom.isRegular_of_decideRegularity`

## References

* G. Godoy, O. Giménez, L. Ramos, C. Àlvarez, *The HOM problem is decidable*, J. ACM 60(4)
  (2013), Section 7.
* Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*,
  EPTCS 386 (AFL 2023), `arXiv:2309.02761`, Section 3.
-/

namespace Papers.arxiv_2309_02761

public section

universe u v

/-! ### Complete Bottom-Up Deterministic Tree Automata (`DTA`) & Subset Determinization -/

/-- A complete deterministic bottom-up tree automaton over ranked alphabet `(Γ, rk)` and state
type `P`. -/
structure DTA {Γ : Type u} (rk : Γ → ℕ) (P : Type v) where
  /-- Deterministic bottom-up transition function. -/
  delta : (σ : Γ) → (Fin (rk σ) → P) → P
  /-- Finite set of accepting states. -/
  final : Finset P

namespace DTA

variable {Γ : Type u} {rk : Γ → ℕ} {P : Type v}

/-- Bottom-up state reached by `B` on a ground tree `t`. -/
@[expose]
def eval (B : DTA rk P) : GroundTree rk → P
  | .var e => Empty.elim e
  | .node σ ch => B.delta σ fun i ↦ B.eval (ch i)

theorem eval_node (B : DTA rk P) (σ : Γ) (ch : Fin (rk σ) → GroundTree rk) :
    B.eval (.node σ ch) = B.delta σ fun i ↦ B.eval (ch i) := rfl

/-- Tree language recognized by `B`. -/
def language (B : DTA rk P) : Set (GroundTree rk) :=
  { t | B.eval t ∈ B.final }

theorem mem_language_iff (B : DTA rk P) (t : GroundTree rk) :
    t ∈ B.language ↔ B.eval t ∈ B.final := Iff.rfl

/-- Replacing a subtree by another tree with the same `DTA` state preserves the root state. -/
theorem eval_substPos (B : DTA rk P) :
    ∀ (t : GroundTree rk) (p : Pos) (u₁ u₂ : GroundTree rk),
      B.eval u₁ = B.eval u₂ → B.eval (t.substPos p u₁) = B.eval (t.substPos p u₂)
  | .var e, _, _, _, _ => Empty.elim e
  | .node σ ch, [], _, _, h => by simp [RankedTree.substPos_nil, h]
  | .node σ ch, a :: rest, u₁, u₂, h => by
    simp only [RankedTree.substPos_node_cons, eval]
    refine congrArg (B.delta σ) (funext fun i ↦ ?_)
    by_cases hi : i.val = a
    · simp only [hi, ↓reduceIte]; exact eval_substPos B (ch i) rest u₁ u₂ h
    · simp only [hi, ↓reduceIte]

/-- Replacing a subtree at `p ∈ t.pos` by a tree with the same `DTA` state as `t.subtree p`
preserves `B.eval t`. -/
theorem eval_substPos_of_subtree_eq (B : DTA rk P) {t u : GroundTree rk} {p : Pos}
    {s : GroundTree rk} (hsub : t.subtree p = some s) (heval : B.eval u = B.eval s) :
    B.eval (t.substPos p u) = B.eval t := by
  have h1 := eval_substPos B t p u s heval
  rwa [RankedTree.substPos_subtree_self hsub] at h1

end DTA

private theorem substAtVarsDep_eq_of_eq_tg {Γ : Type u} {rk : Γ → ℕ} {Z : Type*}
    {t₁ t₂ : RankedTree rk Z} (heq : t₁ = t₂)
    (f₁ : (p : Pos) → p ∈ t₁.posVar → GroundTree rk)
    (f₂ : (p : Pos) → p ∈ t₂.posVar → GroundTree rk)
    (h : ∀ p h₁ h₂, f₁ p h₁ = f₂ p h₂) :
    t₁.substAtVarsDep f₁ = t₂.substAtVarsDep f₂ := by
  subst heq
  exact RankedTree.substAtVarsDep_congr fun p hp ↦ h p hp hp

/-- Subset determinization: every regular tree language is recognized by a complete bottom-up
deterministic tree automaton over a finite state type `Finset (Fin n)`. -/
theorem exists_dta_of_isRegular {Γ : Type u} {rk : Γ → ℕ}
    {L : Set (GroundTree rk)} (hreg : IsRegular L) :
    ∃ (n : ℕ) (B : DTA rk (Finset (Fin n))), B.language = L := by
  classical
  obtain ⟨n, U, hTA, rfl⟩ := (isRegular_iff L).mp hreg
  let B : DTA rk (Finset (Fin n)) :=
    { delta := fun σ ps ↦ Finset.univ.filter fun q ↦
        ∃ r ∈ U.rules, r.target = q ∧
          ∃ qs : Fin (rk σ) → Fin n,
            r.lhs = RankedTree.node σ (fun i ↦ RankedTree.var (qs i)) ∧
            ∀ i, qs i ∈ ps i
      final := Finset.univ.filter fun S ↦ (S ∩ U.final).Nonempty }
  have heval : ∀ (t : GroundTree rk) (q : Fin n), q ∈ B.eval t ↔ t ∈ U.stateLanguage q := by
    intro t
    induction t with
    | var e => exact Empty.elim e
    | node σ ch ih =>
      intro q
      simp only [DTA.eval, B, Finset.mem_filter, Finset.mem_univ, true_and,
        TAHom.mem_stateLanguage_iff]
      constructor
      · rintro ⟨r, hr, htg, qs, hlhs, hqs⟩
        have hch : ∀ i : Fin (rk σ),
            ∃ ρi : PreRun rk (Fin n),
              PreRun.IsValidRun U.rules ρi ∧ ρi.yield = ch i ∧ ρi.target = qs i :=
          fun i ↦ (TAHom.mem_stateLanguage_iff U (qs i) (ch i)).mp ((ih i (qs i)).mp (hqs i))
        have hpos : r.lhs.posVar = Finset.univ.image fun i : Fin (rk σ) ↦ [i.val] := by
          rw [hlhs, RankedTree.posVar_node]
          ext p
          simp only [RankedTree.posVar_var, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨i, _, hq, heq⟩ ↦ ⟨i, hq ▸ heq⟩, fun ⟨i, heq⟩ ↦ ⟨i, [], rfl, heq⟩⟩
        have hsub_ex : ∀ p (hp : p ∈ r.lhs.posVar),
            ∃ i : Fin (rk σ), p = [i.val] := by
          intro p hp
          rw [hpos] at hp
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
          exact ⟨i, hi.symm⟩
        let sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk (Fin n) :=
          fun p hp ↦ (hch (hsub_ex p hp).choose).choose
        refine ⟨PreRun.mk r sub, ?_, ?_, htg⟩
        · rw [PreRun.isValidRun_mk]
          refine ⟨hr, ?_, ?_, fun p hp ↦ (hch (hsub_ex p hp).choose).choose_spec.1⟩
          · intro p hp
            let i := (hsub_ex p hp).choose
            have hi : p = [i.val] := (hsub_ex p hp).choose_spec
            have hvar : r.lhs.varAt p = some (qs i) := by
              rw [hlhs, hi, RankedTree.varAt_node_cons]
              simp only [i.isLt, ↓reduceDIte, RankedTree.varAt_var_nil]
            rw [hvar, (hch i).choose_spec.2.2]
          · intro p₁ _ p₂ _ hrel
            have h12 : p₁ = p₂ :=
              (Rule.isLinear_iff r).mp ((TAHom.isTA_iff U).mp hTA r hr).1 (p₁, p₂) hrel
            subst h12; rfl
        · rw [PreRun.yield_mk]
          have hdep : r.lhs.substAtVarsDep (fun p hp ↦ (sub p hp).yield) =
              (RankedTree.node σ fun i ↦ RankedTree.var (qs i)).substAtVarsDep
                (fun p hp ↦ (sub p (hlhs.symm ▸ hp)).yield) :=
            substAtVarsDep_eq_of_eq_tg hlhs _ _ fun _ _ _ ↦ rfl
          rw [hdep, RankedTree.substAtVarsDep_node]
          refine congrArg (RankedTree.node σ) (funext fun i ↦ ?_)
          simp only [RankedTree.substAtVarsDep_var, sub]
          have hi_mem : [i.val] ∈ r.lhs.posVar := hlhs.symm ▸ (by
            rw [RankedTree.posVar_node]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨[], Finset.mem_singleton_self _, rfl⟩⟩)
          have heqi : (hsub_ex [i.val] hi_mem).choose = i := by
            have hspec := (hsub_ex [i.val] hi_mem).choose_spec
            exact Fin.ext (List.cons.inj hspec).1.symm
          rw [heqi]
          exact (hch i).choose_spec.2.1
      · rintro ⟨ρ, hval, hy, htg⟩
        cases ρ with
        | mk r sub =>
          have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hval
          have hd := ((TAHom.isTA_iff U).mp hTA r hmk.1).2
          obtain ⟨σ', qs, hlhs⟩ := (Rule.isDepthOne_iff r).mp hd
          rw [PreRun.yield_mk] at hy
          have hdep : r.lhs.substAtVarsDep (fun p hp ↦ (sub p hp).yield) =
              (RankedTree.node σ' fun i ↦ RankedTree.var (qs i)).substAtVarsDep
                (fun p hp ↦ (sub p (hlhs.symm ▸ hp)).yield) :=
            substAtVarsDep_eq_of_eq_tg hlhs _ _ fun _ _ _ ↦ rfl
          have hy' := hy
          rw [hdep, RankedTree.substAtVarsDep_node] at hy'
          have hσ : σ' = σ := by injection hy'
          subst hσ
          refine ⟨r, hmk.1, htg, qs, hlhs, fun i ↦ ?_⟩
          rw [ih i (qs i), TAHom.mem_stateLanguage_iff]
          have hi_mem : [i.val] ∈ r.lhs.posVar := by
            rw [hlhs, RankedTree.posVar_node]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨[], Finset.mem_singleton_self _, rfl⟩⟩
          have hvi := hmk.2.1 [i.val] hi_mem
          rw [hlhs, RankedTree.varAt_node_cons] at hvi
          simp only [i.isLt, ↓reduceDIte, RankedTree.varAt_var_nil, Option.some.injEq] at hvi
          have hyi : (sub [i.val] hi_mem).yield = ch i := by
            have h1 := RankedTree.subtree_substAtVarsDep_of_mem_posVar (t := r.lhs)
              (f := fun p hp ↦ (sub p hp).yield) hi_mem
            rw [hy, RankedTree.subtree_node_cons] at h1
            simp only [i.isLt, ↓reduceDIte, RankedTree.subtree_nil, Option.some.injEq] at h1
            exact h1.symm
          exact ⟨sub [i.val] hi_mem, hmk.2.2.2 [i.val] hi_mem, hyi, hvi.symm⟩
  refine ⟨n, B, ?_⟩
  ext t
  rw [DTA.mem_language_iff, TAHom.mem_language_iff]
  dsimp only [B]
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨hq_eval, hq_fin⟩ := Finset.mem_inter.mp hq
    exact ⟨q, hq_fin, (heval t q).mp hq_eval⟩
  · rintro ⟨q, hq_fin, hq_lang⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨q, Finset.mem_inter.mpr ⟨(heval t q).mpr hq_lang, hq_fin⟩⟩⟩

/-! ### Infinite Pigeonhole & Monochromatic 4-Clique Ramsey Theorem -/

/-- Infinite pigeonhole principle on `ℕ`: any map from an infinite subset of `ℕ` to a finite type
has an infinite fiber. -/
theorem infinite_pigeonhole {α : Type*} [Finite α] {S : Set ℕ} (hS : S.Infinite) (f : ℕ → α) :
    ∃ c : α, { n ∈ S | f n = c }.Infinite := by
  by_contra hall
  push Not at hall
  have hfin : (⋃ c : α, { n ∈ S | f n = c }).Finite := Set.finite_iUnion hall
  have heq : S = ⋃ c : α, { n ∈ S | f n = c } := by
    ext n; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hn ↦ ⟨f n, hn, rfl⟩, fun ⟨_, hn, _⟩ ↦ hn⟩
  exact hS (heq ▸ hfin)

/-- Infinite Ramsey theorem for monochromatic 4-cliques: every finite coloring of ordered pairs
of natural numbers admits four indices `i₁ < i₂ < i₃ < i₄` with all six pairs identically
colored. -/
theorem ramsey_fin_color_four {α : Type*} [Finite α] (c : ℕ → ℕ → α) :
    ∃ (col : α) (i₁ i₂ i₃ i₄ : ℕ),
      i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
      c i₁ i₂ = col ∧ c i₁ i₃ = col ∧ c i₁ i₄ = col ∧
      c i₂ i₃ = col ∧ c i₂ i₄ = col ∧ c i₃ i₄ = col := by
  classical
  have step : ∀ (S : { T : Set ℕ // T.Infinite }),
      Σ' (a : ℕ) (col : α) (S' : { T : Set ℕ // T.Infinite }),
        a ∈ S.1 ∧ S'.1 ⊆ S.1 ∧ ∀ n ∈ S'.1, a < n ∧ c a n = col := by
    intro ⟨S, hS⟩
    let a : ℕ := hS.nonempty.some
    have ha : a ∈ S := hS.nonempty.some_mem
    have hgt : { n ∈ S | a < n }.Infinite := by
      have hdiff : (S \ Set.Iic a).Infinite := hS.sdiff (Set.finite_Iic a)
      refine hdiff.mono fun n hn ↦ ?_
      obtain ⟨hnS, hnle⟩ := hn
      exact ⟨hnS, by simp only [Set.mem_Iic, not_le] at hnle; exact hnle⟩
    have hpig := infinite_pigeonhole hgt (c a)
    let col : α := hpig.choose
    have hS' : { n ∈ { m ∈ S | a < m } | c a n = col }.Infinite := hpig.choose_spec
    exact ⟨a, col, ⟨_, hS'⟩, ha, fun n hn ↦ hn.1.1, fun n hn ↦ ⟨hn.1.2, hn.2⟩⟩
  let seq : ℕ → { T : Set ℕ // T.Infinite } :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun _ S ↦ (step S).2.2.1
  let a : ℕ → ℕ := fun k ↦ (step (seq k)).1
  let colSeq : ℕ → α := fun k ↦ (step (seq k)).2.1
  have hsub : ∀ k, (seq (k + 1)).1 ⊆ (seq k).1 := fun k ↦ (step (seq k)).2.2.2.2.1
  have hmono : ∀ {u v}, u ≤ v → (seq v).1 ⊆ (seq u).1 := by
    intro u v huv
    induction huv with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hsub _).trans ih
  have ha_mem : ∀ k, a k ∈ (seq k).1 := fun k ↦ (step (seq k)).2.2.2.1
  have hlt_col : ∀ {u v}, u < v → a u < a v ∧ c (a u) (a v) = colSeq u := by
    intro u v huv
    have hv : a v ∈ (seq (u + 1)).1 := hmono huv (ha_mem v)
    exact (step (seq u)).2.2.2.2.2 (a v) hv
  obtain ⟨col, hI⟩ := infinite_pigeonhole Set.infinite_univ colSeq
  have nextGt : ∀ m : ℕ, ∃ u : ℕ, m < u ∧ colSeq u = col := by
    intro m
    have hgt : ({ n ∈ (Set.univ : Set ℕ) | colSeq n = col } \ Set.Iic m).Infinite :=
      hI.sdiff (Set.finite_Iic m)
    obtain ⟨u, hu⟩ := hgt.nonempty
    obtain ⟨⟨_, hu_col⟩, hu_gt⟩ := hu
    simp only [Set.mem_Iic, not_le] at hu_gt
    exact ⟨u, hu_gt, hu_col⟩
  obtain ⟨u₁, _, hc₁⟩ := nextGt 0
  obtain ⟨u₂, h12, hc₂⟩ := nextGt u₁
  obtain ⟨u₃, h23, hc₃⟩ := nextGt u₂
  obtain ⟨u₄, h34, _⟩ := nextGt u₃
  have h13 : u₁ < u₃ := h12.trans h23
  have h14 : u₁ < u₄ := h13.trans h34
  have h24 : u₂ < u₄ := h23.trans h34
  exact ⟨col, a u₁, a u₂, a u₃, a u₄,
    (hlt_col h12).1, (hlt_col h23).1, (hlt_col h34).1,
    (hlt_col h12).2.trans hc₁, (hlt_col h13).2.trans hc₁, (hlt_col h14).2.trans hc₁,
    (hlt_col h23).2.trans hc₂, (hlt_col h24).2.trans hc₂, (hlt_col h34).2.trans hc₃⟩

/-! ### Finite Monotone Fixed Point on `Finset Q` -/

private theorem monotone_finset_fixpoint {Q : Type v} [Fintype Q]
    (F : Finset Q → Finset Q) (hinc : ∀ s, s ⊆ F s) (s₀ : Finset Q) :
    F (F^[Fintype.card Q] s₀) = F^[Fintype.card Q] s₀ := by
  have hex : ∃ k ≤ Fintype.card Q, F (F^[k] s₀) = F^[k] s₀ := by
    by_contra hall
    push Not at hall
    have hcard : ∀ k ≤ Fintype.card Q + 1, k ≤ (F^[k] s₀).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m ≤ Fintype.card Q := Nat.le_of_succ_le_succ hk
        have hlt : F^[m] s₀ ⊂ F (F^[m] s₀) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hinc _, (hall m hm).symm⟩
        have hstep : (F^[m] s₀).card < (F^[m + 1] s₀).card := by
          rw [Function.iterate_succ_apply']
          exact Finset.card_lt_card hlt
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (hm.trans (Nat.le_succ _))) hstep)
    have hbig := hcard (Fintype.card Q + 1) le_rfl
    have hle := Finset.card_le_univ (F^[Fintype.card Q + 1] s₀)
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hstay : ∀ d : ℕ, F^[k + d] s₀ = F^[k] s₀ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hEq := hstay (Fintype.card Q - k)
  rw [Nat.add_sub_of_le hk] at hEq
  rw [hEq, hfix]

/-! ### Computable `TAHom` State-Set Analysis and Exact Height Bound -/

namespace PreRun

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-- All states appearing as the target of some subrun of `ρ`. -/
def visitedStates [DecidableEq Q] : PreRun rk Q → Finset Q
  | .mk r sub => insert r.target (r.lhs.posVar.attach.biUnion fun p ↦ (sub p.1 p.2).visitedStates)

theorem target_mem_visitedStates [DecidableEq Q] :
    ∀ ρ : PreRun rk Q, ρ.target ∈ ρ.visitedStates
  | .mk r sub => by
    rw [visitedStates, target_mk]
    exact Finset.mem_insert_self _ _

theorem mem_visitedStates_mk [DecidableEq Q] (r : Rule rk Q)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) (q : Q) :
    q ∈ (PreRun.mk r sub).visitedStates ↔
      q = r.target ∨ ∃ (p : Pos) (hp : p ∈ r.lhs.posVar), q ∈ (sub p hp).visitedStates := by
  rw [visitedStates]
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]

theorem one_le_ruleDepth : ∀ ρ : PreRun rk Q, 1 ≤ ρ.ruleDepth
  | .mk _ _ => by rw [ruleDepth_mk]; omega

theorem yield_height_le_ruleDepth_mul (R : Finset (Rule rk Q)) (D : ℕ)
    (hD : ∀ r ∈ R, r.lhs.height ≤ D) :
    ∀ ρ : PreRun rk Q, PreRun.IsValidRun R ρ → ρ.yield.height ≤ ρ.ruleDepth * D
  | .mk r sub, hval => by
    have hmk := (PreRun.isValidRun_mk R r sub).mp hval
    rw [yield_mk, ruleDepth_mk]
    have hsub_le : ∀ p (hp : p ∈ r.lhs.posVar),
        (sub p hp).yield.height ≤
          (r.lhs.posVar.attach.sup fun q ↦ (sub q.1 q.2).ruleDepth) * D := by
      intro p hp
      have h1 := yield_height_le_ruleDepth_mul R D hD (sub p hp) (hmk.2.2.2 p hp)
      have h2 : (sub p hp).ruleDepth ≤
          r.lhs.posVar.attach.sup fun q ↦ (sub q.1 q.2).ruleDepth :=
        Finset.le_sup (f := fun q : { q // q ∈ r.lhs.posVar } ↦ (sub q.1 q.2).ruleDepth)
          (Finset.mem_attach _ ⟨p, hp⟩)
      exact h1.trans (Nat.mul_le_mul_right D h2)
    have hbound := RankedTree.height_substAtVarsDep_le r.lhs
      (fun p hp ↦ (sub p hp).yield)
      ((r.lhs.posVar.attach.sup fun q ↦ (sub q.1 q.2).ruleDepth) * D) hsub_le
    calc (r.lhs.substAtVarsDep fun p hp ↦ (sub p hp).yield).height
        ≤ r.lhs.height + (r.lhs.posVar.attach.sup fun q ↦ (sub q.1 q.2).ruleDepth) * D := hbound
      _ ≤ D + (r.lhs.posVar.attach.sup fun q ↦ (sub q.1 q.2).ruleDepth) * D :=
          Nat.add_le_add_right (hD r hmk.1) _
      _ = (1 + r.lhs.posVar.attach.sup fun q ↦ (sub q.1 q.2).ruleDepth) * D := by
          rw [Nat.add_mul, Nat.one_mul]

/-- A root-to-subrun chain of target states in `ρ` (listed from root downward). -/
@[expose]
def HasChain : PreRun rk Q → List Q → Prop
  | .mk r _, [q] => q = r.target
  | .mk r sub, q :: q' :: rest =>
    q = r.target ∧ ∃ (p : Pos) (hp : p ∈ r.lhs.posVar), HasChain (sub p hp) (q' :: rest)
  | _, [] => False

theorem exists_hasChain_length_eq_ruleDepth :
    ∀ ρ : PreRun rk Q, ∃ l : List Q, ρ.HasChain l ∧ l.length = ρ.ruleDepth
  | .mk r sub => by
    rw [ruleDepth]
    by_cases hemp : r.lhs.posVar.attach.Nonempty
    · obtain ⟨⟨p₀, hp₀⟩, _, hmax⟩ := Finset.exists_mem_eq_sup _ hemp
        (fun p : { p // p ∈ r.lhs.posVar } ↦ (sub p.1 p.2).ruleDepth)
      obtain ⟨l, hl, hlen⟩ := exists_hasChain_length_eq_ruleDepth (sub p₀ hp₀)
      cases l with
      | nil =>
        cases hsub : sub p₀ hp₀ with
        | mk _ _ => rw [hsub] at hl; exact False.elim hl
      | cons q' rest =>
        refine ⟨r.target :: q' :: rest, ⟨rfl, p₀, hp₀, hl⟩, ?_⟩
        rw [List.length_cons, hlen, hmax, Nat.add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨[r.target], rfl, ?_⟩
      simp [hemp]

end PreRun

namespace TAHom

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-- Maximum height of a rule left-hand side in `U`. -/
def maxLhsHeight (U : TAHom rk Q) : ℕ :=
  U.rules.sup fun r ↦ r.lhs.height

theorem height_le_maxLhsHeight (U : TAHom rk Q) {r : Rule rk Q} (hr : r ∈ U.rules) :
    r.lhs.height ≤ U.maxLhsHeight :=
  Finset.le_sup (f := fun r : Rule rk Q ↦ r.lhs.height) hr

/-- Helper checking that every variable position of `r.lhs` carries a state in `S`. -/
private def ruleLhsIn [DecidableEq Q] (r : Rule rk Q) (S : Finset Q) : Bool :=
  decide (∀ p ∈ r.lhs.posVar, (r.lhs.varAt p).elim false (fun q ↦ decide (q ∈ S)) = true)

private theorem ruleLhsIn_eq_true_iff [DecidableEq Q] (r : Rule rk Q) (S : Finset Q) :
    ruleLhsIn r S = true ↔ ∀ p ∈ r.lhs.posVar, ∃ q ∈ S, r.lhs.varAt p = some q := by
  simp only [ruleLhsIn, decide_eq_true_eq]
  refine forall₂_congr fun p _ ↦ ?_
  cases r.lhs.varAt p with
  | none => simp
  | some q => simp

/-- One step of the bottom-up nonemptiness fixed point. -/
private def nonemptyStep [DecidableEq Q] (U : TAHom rk Q) (S : Finset Q) : Finset Q :=
  S ∪ (U.rules.filter fun r ↦ ruleLhsIn r S = true).image Rule.target

private theorem yield_runOf_eq_of_equiv {U : TAHom rk Q} {S : Finset Q}
    {r : Rule rk Q} (hr : r ∈ U.rules)
    (hall : ∀ p ∈ r.lhs.posVar, ∃ q ∈ S, r.lhs.varAt p = some q)
    (runOf : (q : Q) → q ∈ S → PreRun rk Q)
    {p₁ p₂ : Pos} (hp₁ : p₁ ∈ r.lhs.posVar) (hp₂ : p₂ ∈ r.lhs.posVar)
    (hrel : (p₁, p₂) ∈ r.equiv) :
    (runOf (hall p₁ hp₁).choose (hall p₁ hp₁).choose_spec.1).yield =
      (runOf (hall p₂ hp₂).choose (hall p₂ hp₂).choose_spec.1).yield := by
  have hv_eq : r.lhs.varAt p₁ = r.lhs.varAt p₂ := U.hom_cond r hr p₁ p₂ hrel
  have hq_eq : (hall p₁ hp₁).choose = (hall p₂ hp₂).choose :=
    Option.some.inj ((hall p₁ hp₁).choose_spec.2.symm.trans
      (hv_eq.trans (hall p₂ hp₂).choose_spec.2))
  have hrun : ∀ {q₁ q₂} (h₁ : q₁ ∈ S) (h₂ : q₂ ∈ S), q₁ = q₂ → runOf q₁ h₁ = runOf q₂ h₂ := by
    rintro q₁ _ h₁ h₂ rfl; rfl
  exact congrArg PreRun.yield
    (hrun (hall p₁ hp₁).choose_spec.1 (hall p₂ hp₂).choose_spec.1 hq_eq)

/-- Computable set of states of `U` with nonempty state language. -/
def nonemptyStates [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) : Finset Q :=
  (nonemptyStep U)^[Fintype.card Q] ∅

private theorem mem_stateLanguage_of_nonemptyStep_iter [DecidableEq Q] (U : TAHom rk Q) :
    ∀ n q, q ∈ (nonemptyStep U)^[n] ∅ → (U.stateLanguage q).Nonempty
  | 0, q, hq => False.elim (Finset.notMem_empty q hq)
  | n + 1, q, hq => by
    rw [Function.iterate_succ_apply'] at hq
    rcases Finset.mem_union.mp hq with hprev | hnew
    · exact mem_stateLanguage_of_nonemptyStep_iter U n q hprev
    · obtain ⟨r, hr_filt, rfl⟩ := Finset.mem_image.mp hnew
      obtain ⟨hr, hlhs⟩ := Finset.mem_filter.mp hr_filt
      have hall := (ruleLhsIn_eq_true_iff r _).mp hlhs
      have hstate_run : ∀ q' ∈ (nonemptyStep U)^[n] ∅,
          ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.target = q' := by
        intro q' hq'
        obtain ⟨t, ht⟩ := mem_stateLanguage_of_nonemptyStep_iter U n q' hq'
        obtain ⟨ρ, hv, _, ht'⟩ := (mem_stateLanguage_iff U q' t).mp ht
        exact ⟨ρ, hv, ht'⟩
      -- Assign each position `p ∈ r.lhs.posVar` a run depending ONLY on its state `q'`,
      -- which automatically satisfies `r.equiv` by `U.hom_cond`!
      let runOf : (q' : Q) → q' ∈ (nonemptyStep U)^[n] ∅ → PreRun rk Q :=
        fun q' hq' ↦ (hstate_run q' hq').choose
      let sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
        runOf (hall p hp).choose (hall p hp).choose_spec.1
      refine ⟨(PreRun.mk r sub).yield, (mem_stateLanguage_iff U r.target _).mpr
        ⟨PreRun.mk r sub, ?_, rfl, rfl⟩⟩
      rw [PreRun.isValidRun_mk]
      refine ⟨hr, ?_, fun _ hp₁ _ hp₂ hrel ↦ yield_runOf_eq_of_equiv hr hall runOf hp₁ hp₂ hrel,
        fun p hp ↦ (hstate_run (hall p hp).choose (hall p hp).choose_spec.1).choose_spec.1⟩
      intro p hp
      exact ((hall p hp).choose_spec.2).trans (congrArg some
        (hstate_run (hall p hp).choose (hall p hp).choose_spec.1).choose_spec.2.symm)

theorem mem_nonemptyStates_iff [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) (q : Q) :
    q ∈ U.nonemptyStates ↔ (U.stateLanguage q).Nonempty := by
  constructor
  · exact mem_stateLanguage_of_nonemptyStep_iter U (Fintype.card Q) q
  · rintro ⟨t, ht⟩
    obtain ⟨ρ, hval, _, htg⟩ := (mem_stateLanguage_iff U q t).mp ht
    have hfix : nonemptyStep U U.nonemptyStates = U.nonemptyStates :=
      monotone_finset_fixpoint (nonemptyStep U) (fun s ↦ Finset.subset_union_left) ∅
    have haux : ∀ ρ₀ : PreRun rk Q, PreRun.IsValidRun U.rules ρ₀ →
        ρ₀.target ∈ U.nonemptyStates := by
      intro ρ₀
      induction ρ₀ with
      | mk r sub ih =>
        intro hv
        have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hv
        rw [PreRun.target_mk, ← hfix]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hmk.1, ?_⟩,
          rfl⟩)
        rw [ruleLhsIn_eq_true_iff]
        intro p hp
        exact ⟨(sub p hp).target, ih p hp (hmk.2.2.2 p hp), hmk.2.1 p hp⟩
    rw [← htg]
    exact haux ρ hval

/-- Plugging a valid run `τ` targeting `q ∈ ρ.visitedStates` into a valid run `ρ` of `U` produces
a valid run with the same root target state (using `U.hom_cond` on `E`-classes). -/
theorem exists_validRun_containing_of_mem_visitedStates [DecidableEq Q] {U : TAHom rk Q} :
    ∀ {ρ : PreRun rk Q}, PreRun.IsValidRun U.rules ρ →
      ∀ {q : Q}, q ∈ ρ.visitedStates →
      ∀ {τ : PreRun rk Q}, PreRun.IsValidRun U.rules τ → τ.target = q →
      ∃ ρ' : PreRun rk Q,
        PreRun.IsValidRun U.rules ρ' ∧ ρ'.target = ρ.target ∧
        (∀ q' ∈ τ.visitedStates, q' ∈ ρ'.visitedStates) := by
  intro ρ
  induction ρ with
  | mk r sub ih =>
    intro hval q hq τ hτ_val hτ_tg
    have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hval
    rw [PreRun.mem_visitedStates_mk] at hq
    rcases hq with rfl | ⟨p₀, hp₀, hq₀⟩
    · exact ⟨τ, hτ_val, hτ_tg, fun _ h ↦ h⟩
    · obtain ⟨τ', hτ'_val, hτ'_tg, hτ'_vis⟩ := ih p₀ hp₀ (hmk.2.2.2 p₀ hp₀) hq₀ hτ_val hτ_tg
      let sub' : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
        if (p₀, p) ∈ r.equiv then τ' else sub p hp
      refine ⟨PreRun.mk r sub', ?_, rfl, ?_⟩
      · rw [PreRun.isValidRun_mk]
        refine ⟨hmk.1, ?_, ?_, ?_⟩
        · intro p hp
          dsimp only [sub']
          by_cases hrel : (p₀, p) ∈ r.equiv
          · simp only [hrel, ↓reduceIte, hτ'_tg]
            exact (U.hom_cond r hmk.1 p₀ p hrel).symm.trans (hmk.2.1 p₀ hp₀)
          · simp only [hrel, ↓reduceIte]; exact hmk.2.1 p hp
        · intro p₁ hp₁ p₂ hp₂ hrel
          dsimp only [sub']
          by_cases h1 : (p₀, p₁) ∈ r.equiv
          · have h2 : (p₀, p₂) ∈ r.equiv := r.equiv_trans p₀ p₁ p₂ h1 hrel
            simp [h1, h2]
          · have h2 : (p₀, p₂) ∉ r.equiv :=
              fun h2 ↦ h1 (r.equiv_trans p₀ p₂ p₁ h2 (r.equiv_symm p₁ p₂ hrel))
            simp only [h1, h2, ↓reduceIte]
            exact hmk.2.2.1 p₁ hp₁ p₂ hp₂ hrel
        · intro p hp
          dsimp only [sub']
          by_cases hrel : (p₀, p) ∈ r.equiv
          · simp [hrel, hτ'_val]
          · simp [hrel, hmk.2.2.2 p hp]
      · intro q' hq'
        rw [PreRun.mem_visitedStates_mk]
        refine Or.inr ⟨p₀, hp₀, ?_⟩
        simp only [sub', r.equiv_refl p₀ hp₀, ↓reduceIte]
        exact hτ'_vis q' hq'

/-- One step of the top-down co-accessibility fixed point. -/
private def coAccStep [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) (S : Finset Q) : Finset Q :=
  S ∪ Finset.univ.filter fun q ↦
    ∃ r ∈ U.rules, r.target ∈ S ∧ ruleLhsIn r U.nonemptyStates = true ∧
      ∃ p ∈ r.lhs.posVar, r.lhs.varAt p = some q

/-- Computable set of co-accessible states of `U` (states visited by some accepting run). -/
def coAccessibleStates [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) : Finset Q :=
  (coAccStep U)^[Fintype.card Q] (U.final ∩ U.nonemptyStates)

private theorem exists_accepting_of_coAccStep_iter [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) :
    ∀ n q, q ∈ (coAccStep U)^[n] (U.final ∩ U.nonemptyStates) →
      ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.target ∈ U.final ∧ q ∈ ρ.visitedStates
  | 0, q, hq => by
    obtain ⟨hfin, hne⟩ := Finset.mem_inter.mp hq
    obtain ⟨t, ht⟩ := (mem_nonemptyStates_iff U q).mp hne
    obtain ⟨ρ, hv, _, htg⟩ := (mem_stateLanguage_iff U q t).mp ht
    exact ⟨ρ, hv, htg ▸ hfin, htg ▸ PreRun.target_mem_visitedStates ρ⟩
  | n + 1, q, hq => by
    rw [Function.iterate_succ_apply'] at hq
    rcases Finset.mem_union.mp hq with hprev | hnew
    · exact exists_accepting_of_coAccStep_iter U n q hprev
    · obtain ⟨_, r, hr, htg_S, hlhs, p₀, hp₀, hvar₀⟩ := Finset.mem_filter.mp hnew
      obtain ⟨ρ_top, hval_top, hfin_top, hvis_top⟩ :=
        exists_accepting_of_coAccStep_iter U n r.target htg_S
      have hall := (ruleLhsIn_eq_true_iff r U.nonemptyStates).mp hlhs
      have hstate_run : ∀ q' ∈ U.nonemptyStates,
          ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.target = q' := by
        intro q' hq'
        obtain ⟨t, ht⟩ := (mem_nonemptyStates_iff U q').mp hq'
        obtain ⟨ρ, hv, _, htg⟩ := (mem_stateLanguage_iff U q' t).mp ht
        exact ⟨ρ, hv, htg⟩
      let runOf : (q' : Q) → q' ∈ U.nonemptyStates → PreRun rk Q :=
        fun q' hq' ↦ (hstate_run q' hq').choose
      let sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
        runOf (hall p hp).choose (hall p hp).choose_spec.1
      have hval_r : PreRun.IsValidRun U.rules (PreRun.mk r sub) := by
        rw [PreRun.isValidRun_mk]
        refine ⟨hr, ?_, fun _ hp₁ _ hp₂ hrel ↦ yield_runOf_eq_of_equiv hr hall runOf hp₁ hp₂ hrel,
          fun p hp ↦ (hstate_run (hall p hp).choose (hall p hp).choose_spec.1).choose_spec.1⟩
        intro p hp
        exact ((hall p hp).choose_spec.2).trans (congrArg some
          (hstate_run (hall p hp).choose (hall p hp).choose_spec.1).choose_spec.2.symm)
      have hq_vis : q ∈ (PreRun.mk r sub).visitedStates := by
        rw [PreRun.mem_visitedStates_mk]
        refine Or.inr ⟨p₀, hp₀, ?_⟩
        have ht : (sub p₀ hp₀).target = q := by
          have h1 := (hstate_run (hall p₀ hp₀).choose (hall p₀ hp₀).choose_spec.1).choose_spec.2
          have h2 : (hall p₀ hp₀).choose = q :=
            Option.some.inj ((hall p₀ hp₀).choose_spec.2.symm.trans hvar₀)
          exact h1.trans h2
        rw [← ht]
        exact PreRun.target_mem_visitedStates _
      obtain ⟨ρ', hval', htg', hvis'⟩ :=
        exists_validRun_containing_of_mem_visitedStates hval_top hvis_top hval_r rfl
      exact ⟨ρ', hval', htg' ▸ hfin_top, hvis' q hq_vis⟩

theorem mem_coAccessibleStates_iff [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) (q : Q) :
    q ∈ U.coAccessibleStates ↔
      ∃ ρ : PreRun rk Q,
        PreRun.IsValidRun U.rules ρ ∧ ρ.target ∈ U.final ∧ q ∈ ρ.visitedStates := by
  constructor
  · exact exists_accepting_of_coAccStep_iter U (Fintype.card Q) q
  · rintro ⟨ρ, hval, hfin, hvis⟩
    have hfix : coAccStep U U.coAccessibleStates = U.coAccessibleStates :=
      monotone_finset_fixpoint (coAccStep U) (fun s ↦ Finset.subset_union_left) _
    have hroot : ρ.target ∈ U.coAccessibleStates := by
      have hsub : U.final ∩ U.nonemptyStates ⊆ U.coAccessibleStates := by
        have hinc : ∀ n, U.final ∩ U.nonemptyStates ⊆
            (coAccStep U)^[n] (U.final ∩ U.nonemptyStates) := by
          intro n
          induction n with
          | zero => exact Finset.Subset.rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact ih.trans Finset.subset_union_left
        exact hinc (Fintype.card Q)
      exact hsub (Finset.mem_inter.mpr ⟨hfin, (mem_nonemptyStates_iff U _).mpr
        ⟨ρ.yield, (mem_stateLanguage_iff U _ _).mpr ⟨ρ, hval, rfl, rfl⟩⟩⟩)
    have haux : ∀ ρ₀ : PreRun rk Q, PreRun.IsValidRun U.rules ρ₀ →
        ρ₀.target ∈ U.coAccessibleStates → ∀ q' ∈ ρ₀.visitedStates, q' ∈ U.coAccessibleStates := by
      intro ρ₀
      induction ρ₀ with
      | mk r sub ih =>
        intro hv htg q' hq'
        have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hv
        rw [PreRun.mem_visitedStates_mk] at hq'
        rcases hq' with rfl | ⟨p, hp, hqp⟩
        · exact htg
        · have hp_co : (sub p hp).target ∈ U.coAccessibleStates := by
            rw [← hfix]
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hmk.1,
              htg, ?_, p, hp, hmk.2.1 p hp⟩)
            rw [ruleLhsIn_eq_true_iff]
            intro p' hp'
            exact ⟨(sub p' hp').target, (mem_nonemptyStates_iff U _).mpr
              ⟨(sub p' hp').yield, (mem_stateLanguage_iff U _ _).mpr
                ⟨sub p' hp', hmk.2.2.2 p' hp', rfl, rfl⟩⟩, hmk.2.1 p' hp'⟩
          exact ih p hp (hmk.2.2.2 p hp) hp_co q' hqp
    exact haux ρ hval hroot q hvis

/-- One-step dependency relation in the nonempty-induced rule graph: `q₂` can be built from `q₁`
using a rule whose all other variable states are nonempty. -/
def stepOne [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) (q₁ : Q) : Finset Q :=
  Finset.univ.filter fun q₂ ↦
    ∃ r ∈ U.rules, r.target = q₂ ∧ ruleLhsIn r U.nonemptyStates = true ∧
      ∃ p ∈ r.lhs.posVar, r.lhs.varAt p = some q₁

private def reachStep [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) (S : Finset Q) : Finset Q :=
  S ∪ S.biUnion (stepOne U)

/-- Computable set of states reachable from `q₁` in `≥ 1` nonempty-rule steps. -/
def reachPlus [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) (q₁ : Q) : Finset Q :=
  (reachStep U)^[Fintype.card Q] (stepOne U q₁)

/-- Computable set of states of `U` with infinite state language. -/
def infiniteStates [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) : Finset Q :=
  Finset.univ.filter fun q ↦
    ∃ q_star ∈ U.nonemptyStates, q_star ∈ U.reachPlus q_star ∧ (q_star = q ∨ q ∈ U.reachPlus q_star)

private theorem height_strict_step_of_mem_stepOne [Fintype Q] [DecidableEq Q] {U : TAHom rk Q}
    {q₁ q₂ : Q} (hstep : q₂ ∈ stepOne U q₁) {t : GroundTree rk} (ht : t ∈ U.stateLanguage q₁) :
    ∃ t' ∈ U.stateLanguage q₂, t.height < t'.height := by
  obtain ⟨_, r, hr, rfl, hlhs, p₀, hp₀, hvar₀⟩ := Finset.mem_filter.mp hstep
  obtain ⟨τ, hτ_val, hτ_y, hτ_tg⟩ := (mem_stateLanguage_iff U q₁ t).mp ht
  have hall := (ruleLhsIn_eq_true_iff r U.nonemptyStates).mp hlhs
  have hstate_run : ∀ q' ∈ U.nonemptyStates,
      ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.target = q' := by
    intro q' hq'
    obtain ⟨t', ht'⟩ := (mem_nonemptyStates_iff U q').mp hq'
    obtain ⟨ρ, hv, _, htg⟩ := (mem_stateLanguage_iff U q' t').mp ht'
    exact ⟨ρ, hv, htg⟩
  let runOf : (q' : Q) → q' ∈ U.nonemptyStates → PreRun rk Q :=
    fun q' hq' ↦ (hstate_run q' hq').choose
  let sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
    if (p₀, p) ∈ r.equiv then τ
    else runOf (hall p hp).choose (hall p hp).choose_spec.1
  have hval_mk : PreRun.IsValidRun U.rules (PreRun.mk r sub) := by
    rw [PreRun.isValidRun_mk]
    refine ⟨hr, ?_, ?_, ?_⟩
    · intro p hp
      dsimp only [sub]
      by_cases hrel : (p₀, p) ∈ r.equiv
      · simp only [hrel, ↓reduceIte, hτ_tg]
        exact (U.hom_cond r hr p₀ p hrel).symm.trans hvar₀
      · simp only [hrel, ↓reduceIte]
        exact ((hall p hp).choose_spec.2).trans (congrArg some
          (hstate_run (hall p hp).choose (hall p hp).choose_spec.1).choose_spec.2.symm)
    · intro p₁ hp₁ p₂ hp₂ hrel
      dsimp only [sub]
      by_cases h1 : (p₀, p₁) ∈ r.equiv
      · have h2 : (p₀, p₂) ∈ r.equiv := r.equiv_trans p₀ p₁ p₂ h1 hrel
        simp [h1, h2]
      · have h2 : (p₀, p₂) ∉ r.equiv :=
          fun h2 ↦ h1 (r.equiv_trans p₀ p₂ p₁ h2 (r.equiv_symm p₁ p₂ hrel))
        simp only [h1, h2, ↓reduceIte]
        exact yield_runOf_eq_of_equiv hr hall runOf hp₁ hp₂ hrel
    · intro p hp
      dsimp only [sub]
      by_cases hrel : (p₀, p) ∈ r.equiv
      · simp [hrel, hτ_val]
      · simp only [hrel, ↓reduceIte]
        exact (hstate_run (hall p hp).choose (hall p hp).choose_spec.1).choose_spec.1
  refine ⟨(PreRun.mk r sub).yield,
    (mem_stateLanguage_iff U r.target _).mpr ⟨PreRun.mk r sub, hval_mk, rfl, rfl⟩, ?_⟩
  have hsub_t : (PreRun.mk r sub).yield.subtree p₀ = some t := by
    rw [PreRun.yield_mk, RankedTree.subtree_substAtVarsDep_of_mem_posVar (t := r.lhs) hp₀]
    simp only [sub, r.equiv_refl p₀ hp₀, ↓reduceIte, hτ_y]
  have hp₀_ne : p₀ ≠ [] := fun hnil ↦ r.nil_notMem_posVar (hnil ▸ hp₀)
  -- Since `p₀ ≠ []`, `t` is a proper subtree of `(PreRun.mk r sub).yield`,
  -- so `t.height < yield.height`.
  have hht_lt : ∀ (u v : GroundTree rk) (p : Pos), p ≠ [] → u.subtree p = some v →
      v.height < u.height := by
    intro u v p hp_ne hsu
    cases u with
    | var e => exact Empty.elim e
    | node σ ch =>
      cases p with
      | nil => exact absurd rfl hp_ne
      | cons a rest =>
        rw [RankedTree.subtree_node_cons] at hsu
        split at hsu
        · rename_i ha
          have hle := RankedTree.height_le_of_subtree_eq_some hsu
          exact Nat.lt_of_le_of_lt hle (RankedTree.height_child_lt σ ch ⟨a, ha⟩)
        · cases hsu
  exact hht_lt _ _ p₀ hp₀_ne hsub_t

private theorem height_strict_of_mem_reachPlus [Fintype Q] [DecidableEq Q] {U : TAHom rk Q} :
    ∀ n {q₁ q₂ : Q}, q₂ ∈ (reachStep U)^[n] (stepOne U q₁) →
      ∀ {t : GroundTree rk}, t ∈ U.stateLanguage q₁ →
      ∃ t' ∈ U.stateLanguage q₂, t.height < t'.height
  | 0, q₁, q₂, hmem, t, ht => height_strict_step_of_mem_stepOne hmem ht
  | n + 1, q₁, q₂, hmem, t, ht => by
    rw [Function.iterate_succ_apply'] at hmem
    rcases Finset.mem_union.mp hmem with hprev | hnew
    · exact height_strict_of_mem_reachPlus n hprev ht
    · obtain ⟨q', hq', hstep⟩ := Finset.mem_biUnion.mp hnew
      obtain ⟨t₁, ht₁, hlt₁⟩ := height_strict_of_mem_reachPlus n hq' ht
      obtain ⟨t₂, ht₂, hlt₂⟩ := height_strict_step_of_mem_stepOne hstep ht₁
      exact ⟨t₂, ht₂, hlt₁.trans hlt₂⟩

theorem reachPlus_step [Fintype Q] [DecidableEq Q] {U : TAHom rk Q} {q₁ q₂ : Q}
    (h : q₂ ∈ stepOne U q₁) : q₂ ∈ U.reachPlus q₁ := by
  have hinc : ∀ n, stepOne U q₁ ⊆ (reachStep U)^[n] (stepOne U q₁) := by
    intro n
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  exact hinc (Fintype.card Q) h

theorem reachPlus_trans [Fintype Q] [DecidableEq Q] {U : TAHom rk Q} {q₁ q₂ q₃ : Q}
    (h12 : q₂ ∈ U.reachPlus q₁) (h23 : q₃ ∈ U.reachPlus q₂) :
    q₃ ∈ U.reachPlus q₁ := by
  have hfix : reachStep U (U.reachPlus q₁) = U.reachPlus q₁ :=
    monotone_finset_fixpoint (reachStep U) (fun s ↦ Finset.subset_union_left) _
  have hstep_cl : ∀ {a b}, a ∈ U.reachPlus q₁ → b ∈ stepOne U a → b ∈ U.reachPlus q₁ := by
    intro a b ha hab
    rw [← hfix]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hab⟩)
  have haux : ∀ n {b}, b ∈ (reachStep U)^[n] (stepOne U q₂) → b ∈ U.reachPlus q₁ := by
    intro n
    induction n with
    | zero => intro b hb; exact hstep_cl h12 hb
    | succ m ih =>
      intro b hb
      rw [Function.iterate_succ_apply'] at hb
      rcases Finset.mem_union.mp hb with hp | hn
      · exact ih hp
      · obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hn
        exact hstep_cl (ih ha) hab
  exact haux (Fintype.card Q) h23

/-- Exact height bound for finite states: if `q ∉ U.infiniteStates`, every tree in
`U.stateLanguage q` has height at most `Fintype.card Q * U.maxLhsHeight`. -/
theorem height_le_of_not_mem_infiniteStates [Fintype Q] [DecidableEq Q]
    (U : TAHom rk Q) {q : Q} (hnot : q ∉ U.infiniteStates)
    {t : GroundTree rk} (ht : t ∈ U.stateLanguage q) :
    t.height ≤ Fintype.card Q * U.maxLhsHeight := by
  obtain ⟨ρ, hval, hy, htg⟩ := (mem_stateLanguage_iff U q t).mp ht
  -- Show `ρ.ruleDepth ≤ Fintype.card Q`; otherwise a chain in `ρ` repeats a state, putting `q`
  -- in `U.infiniteStates`.
  have hchain_props : ∀ (ρ₀ : PreRun rk Q), PreRun.IsValidRun U.rules ρ₀ →
      ∀ (l : List Q), ρ₀.HasChain l →
        (∀ i (hi : i < l.length), l[i] ∈ U.nonemptyStates) ∧
        (∀ i j (hi : i < l.length) (hj : j < l.length), i < j →
          l[i] ∈ U.reachPlus l[j]) ∧
        (∀ hpos : 0 < l.length, l[0] = ρ₀.target) := by
    intro ρ₀
    induction ρ₀ with
    | mk r sub ih =>
      intro hv l hl
      have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hv
      have htg_ne : r.target ∈ U.nonemptyStates :=
        (mem_nonemptyStates_iff U _).mpr
          ⟨(PreRun.mk r sub).yield, (mem_stateLanguage_iff U _ _).mpr
            ⟨PreRun.mk r sub, hv, rfl, rfl⟩⟩
      cases l with
      | nil => cases hl
      | cons q₀ rest =>
        cases rest with
        | nil =>
          have hq₀ : q₀ = r.target := hl
          subst hq₀
          refine ⟨fun i hi ↦ ?_, fun i j hi hj hij ↦ by simp at hi hj; omega, fun _ ↦ rfl⟩
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact htg_ne
        | cons q₁ rest' =>
          obtain ⟨rfl, p, hp, hsub_ch⟩ := hl
          obtain ⟨hne_sub, hreach_sub, hhead_sub⟩ := ih p hp (hmk.2.2.2 p hp) (q₁ :: rest') hsub_ch
          have hq₁_eq : q₁ = (sub p hp).target := hhead_sub (Nat.zero_lt_succ _)
          have hstep_r : r.target ∈ stepOne U q₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hmk.1, rfl, ?_, p, hp,
              by rw [hq₁_eq, hmk.2.1 p hp]⟩
            rw [ruleLhsIn_eq_true_iff]
            intro p' hp'
            exact ⟨(sub p' hp').target, (mem_nonemptyStates_iff U _).mpr
              ⟨(sub p' hp').yield, (mem_stateLanguage_iff U _ _).mpr
                ⟨sub p' hp', hmk.2.2.2 p' hp', rfl, rfl⟩⟩, hmk.2.1 p' hp'⟩
          have hreach_r : r.target ∈ U.reachPlus q₁ := reachPlus_step hstep_r
          refine ⟨fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_, fun _ ↦ rfl⟩
          · cases i with
            | zero => exact htg_ne
            | succ i' => exact hne_sub i' (Nat.lt_of_succ_lt_succ hi)
          · cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                cases j' with
                | zero => exact hreach_r
                | succ j'' =>
                  have h1j := hreach_sub 0 (j'' + 1) (Nat.zero_lt_succ _)
                    (Nat.lt_of_succ_lt_succ hj) (Nat.zero_lt_succ _)
                  exact reachPlus_trans h1j hreach_r
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                exact hreach_sub i' j' (Nat.lt_of_succ_lt_succ hi)
                  (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
  have hdepth : ρ.ruleDepth ≤ Fintype.card Q := by
    by_contra hgt
    push Not at hgt
    obtain ⟨l, hl, hlen⟩ := PreRun.exists_hasChain_length_eq_ruleDepth ρ
    obtain ⟨hne, hreach, hhead⟩ := hchain_props ρ hval l hl
    have hcard_lt : Fintype.card Q < Fintype.card (Fin l.length) := by
      rw [Fintype.card_fin, hlen]; exact hgt
    obtain ⟨a, b, hab_ne, heq_ab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin l.length ↦ l[i.val]) hcard_lt
    have hlt_ex : ∃ (i j : Fin l.length), i.val < j.val ∧ l[i.val] = l[j.val] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt'
      · exact ⟨a, b, hlt, heq_ab⟩
      · exact ⟨b, a, hgt', heq_ab.symm⟩
    obtain ⟨i, j, hij, heq⟩ := hlt_ex
    have hcycle : l[i.val] ∈ U.reachPlus l[i.val] := by
      have h := hreach i.val j.val i.isLt j.isLt hij
      rwa [← heq] at h
    have hto_q : l[i.val] = q ∨ q ∈ U.reachPlus l[i.val] := by
      have h0 : l[0] = q := (hhead (by omega)).trans htg
      by_cases hi0 : i.val = 0
      · left; simpa [hi0] using h0
      · right
        have h0i := hreach 0 i.val (by omega) i.isLt (Nat.pos_of_ne_zero hi0)
        rwa [h0] at h0i
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, l[i.val], hne i.val i.isLt, hcycle, hto_q⟩)
  have hht := PreRun.yield_height_le_ruleDepth_mul U.rules U.maxLhsHeight
    (fun r hr ↦ height_le_maxLhsHeight U hr) ρ hval
  rw [hy] at hht
  exact hht.trans (Nat.mul_le_mul_right _ hdepth)

/-- Exact computable characterization of infinite state languages in a `TAHom`. -/
theorem mem_infiniteStates_iff [Finite Γ] [Fintype Q] [DecidableEq Q]
    (U : TAHom rk Q) (q : Q) :
    q ∈ U.infiniteStates ↔ (U.stateLanguage q).Infinite := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  constructor
  · intro hinf
    obtain ⟨_, q_star, hne, hcyc, hto⟩ := Finset.mem_filter.mp hinf
    obtain ⟨t₀, ht₀⟩ := (mem_nonemptyStates_iff U q_star).mp hne
    have hseq : ∀ n : ℕ, ∃ t ∈ U.stateLanguage q_star, n ≤ t.height := by
      intro n
      induction n with
      | zero => exact ⟨t₀, ht₀, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨tm, htm, hle⟩ := ih
        obtain ⟨tm', htm', hlt⟩ := height_strict_of_mem_reachPlus (Fintype.card Q) hcyc htm
        exact ⟨tm', htm', Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt)⟩
    have hseq_q : ∀ n : ℕ, ∃ t ∈ U.stateLanguage q, n ≤ t.height := by
      intro n
      obtain ⟨t, ht, hle⟩ := hseq n
      rcases hto with rfl | hreach
      · exact ⟨t, ht, hle⟩
      · obtain ⟨t', ht', hlt⟩ := height_strict_of_mem_reachPlus (Fintype.card Q) hreach ht
        exact ⟨t', ht', hle.trans hlt.le⟩
    intro hfin
    let B : ℕ := hfin.toFinset.sup RankedTree.height
    obtain ⟨t, ht, hge⟩ := hseq_q (B + 1)
    have hle : t.height ≤ B := Finset.le_sup (f := RankedTree.height) (hfin.mem_toFinset.mpr ht)
    omega
  · intro hinf
    by_contra hnot
    have hsub : U.stateLanguage q ⊆
        (RankedTree.treesOfHeightLe rk
          (Fintype.card Q * U.maxLhsHeight) : Set (GroundTree rk)) := by
      intro t ht
      rw [Finset.mem_coe, RankedTree.mem_treesOfHeightLe]
      exact height_le_of_not_mem_infiniteStates U hnot ht
    exact hinf ((Finset.finite_toSet _).subset hsub)

/-! ### Computable Regularity Decision Procedure for Unambiguous `TAHom` -/

/-- Computable regularity predicate for an unambiguous `TAHom`: true iff no rule usable in an
accepting run constrains a position labeled by a state with infinite state language. -/
def decideRegularity [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) : Bool :=
  decide (∀ r ∈ U.rules,
    r.target ∈ U.coAccessibleStates →
    ruleLhsIn r U.nonemptyStates = true →
    ∀ p ∈ r.constrainedPos,
      (r.lhs.varAt p).elim false (fun q ↦ decide (q ∉ U.infiniteStates)) = true)

theorem decideRegularity_eq_true_iff [Fintype Q] [DecidableEq Q]
    (U : TAHom rk Q) :
    U.decideRegularity = true ↔
      ∀ r ∈ U.rules, r.target ∈ U.coAccessibleStates →
        (∀ p ∈ r.lhs.posVar, ∃ q ∈ U.nonemptyStates, r.lhs.varAt p = some q) →
        ∀ p ∈ r.constrainedPos, ∃ q ∉ U.infiniteStates, r.lhs.varAt p = some q := by
  simp only [decideRegularity, decide_eq_true_eq, ruleLhsIn_eq_true_iff]
  refine forall₂_congr fun r _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall₂_congr fun p _ ↦ ?_
  cases r.lhs.varAt p with
  | none => simp
  | some q => simp

/-- Sufficiency direction: if `U.decideRegularity = true`, then `U` is already equivalent to its
linearization at height bound `Fintype.card Q * U.maxLhsHeight`. -/
theorem language_linearize_eq_of_decideRegularity [Fintype Γ] [Fintype Q]
    [DecidableEq Γ] [DecidableEq Q] {U : TAHom rk Q} (hdec : U.decideRegularity = true) :
    (U.linearize (Fintype.card Q * U.maxLhsHeight)).language = U.language := by
  let H := Fintype.card Q * U.maxLhsHeight
  refine Set.Subset.antisymm (language_linearize_subset U H) ?_
  have hcond := (decideRegularity_eq_true_iff U).mp hdec
  -- Project any valid run whose root target is co-accessible to a valid run of `U.linearize H`.
  have hproj : ∀ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ →
      ρ.target ∈ U.coAccessibleStates →
      ∃ ρL : PreRun rk Q,
        PreRun.IsValidRun (U.linearize H).rules ρL ∧ ρL.yield = ρ.yield ∧ ρL.target = ρ.target := by
    intro ρ
    induction ρ with
    | mk r sub ih =>
      intro hval hco
      have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hval
      have hall_ne : ∀ p ∈ r.lhs.posVar, ∃ q ∈ U.nonemptyStates, r.lhs.varAt p = some q := by
        intro p hp
        exact ⟨(sub p hp).target, (mem_nonemptyStates_iff U _).mpr
          ⟨(sub p hp).yield, (mem_stateLanguage_iff U _ _).mpr
            ⟨sub p hp, hmk.2.2.2 p hp, rfl, rfl⟩⟩, hmk.2.1 p hp⟩
      let f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk :=
        fun p hp ↦ (sub p (r.constrainedPos_subset_posVar hp)).yield
      have hf_adm : f ∈ linAdmissible U H r := by
        rw [mem_linAdmissible_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨q, hnot_inf, hv⟩ := hcond r hmk.1 hco hall_ne p hp
          have hp_v := r.constrainedPos_subset_posVar hp
          have htg_q : (sub p hp_v).target = q := Option.some.inj ((hmk.2.1 p hp_v).symm.trans hv)
          exact height_le_of_not_mem_infiniteStates U hnot_inf
            ((mem_stateLanguage_iff U q _).mpr ⟨sub p hp_v, hmk.2.2.2 p hp_v, rfl, htg_q⟩)
        · intro p₁ h₁ p₂ h₂ hrel
          exact hmk.2.2.1 p₁ (r.constrainedPos_subset_posVar h₁)
            p₂ (r.constrainedPos_subset_posVar h₂) hrel
        · intro p hp
          have hp_v := r.constrainedPos_subset_posVar hp
          rw [hmk.2.1 p hp_v]
          exact (mem_stateLanguage_iff U _ _).mpr ⟨sub p hp_v, hmk.2.2.2 p hp_v, rfl, rfl⟩
      -- Every unconstrained child also has a co-accessible target.
      have hco_fix : coAccStep U U.coAccessibleStates = U.coAccessibleStates :=
        monotone_finset_fixpoint (coAccStep U) (fun s ↦ Finset.subset_union_left) _
      have hsubL : ∀ p (hp : p ∈ (linRule r f).lhs.posVar),
          ∃ ρLp : PreRun rk Q,
            PreRun.IsValidRun (U.linearize H).rules ρLp ∧
            ρLp.yield =
              (sub p (by rw [linRule_lhs_posVar] at hp; exact (Finset.mem_filter.mp hp).1)).yield ∧
            ρLp.target =
              (sub p (by
                rw [linRule_lhs_posVar] at hp; exact (Finset.mem_filter.mp hp).1)).target := by
        intro p hp
        have hp_v : p ∈ r.lhs.posVar := by
          rw [linRule_lhs_posVar] at hp; exact (Finset.mem_filter.mp hp).1
        have hco_p : (sub p hp_v).target ∈ U.coAccessibleStates := by
          rw [← hco_fix]
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hmk.1,
            hco, (ruleLhsIn_eq_true_iff r U.nonemptyStates).mpr hall_ne, p, hp_v, hmk.2.1 p hp_v⟩)
        exact ih p hp_v (hmk.2.2.2 p hp_v) hco_p
      refine ⟨PreRun.mk (linRule r f) (fun p hp ↦ (hsubL p hp).choose), ?_, ?_,
        by rw [PreRun.target_mk, PreRun.target_mk, linRule_target]⟩
      · rw [PreRun.isValidRun_mk]
        refine ⟨(mem_linearize_rules_iff U H _).mpr ⟨r, hmk.1, f, hf_adm, rfl⟩, ?_, ?_,
          fun p hp ↦ (hsubL p hp).choose_spec.1⟩
        · intro p hp
          have hp_f : p ∈ r.lhs.posVar ∧ p ∉ r.constrainedPos := by
            rw [linRule_lhs_posVar] at hp; exact Finset.mem_filter.mp hp
          rw [linRule_lhs_varAt]
          simp only [hp_f.1, hp_f.2, not_false_eq_true, and_self, ↓reduceIte,
            hmk.2.1 p hp_f.1, (hsubL p hp).choose_spec.2.2]
        · intro p₁ _ p₂ _ hrel
          have h12 : p₁ = p₂ := (Rule.isLinear_iff _).mp (linRule_isLinear r f) (p₁, p₂) hrel
          subst h12; rfl
      · rw [PreRun.yield_mk, PreRun.yield_mk]
        exact yield_linRule_eq r f _ _ (fun _ _ _ ↦ rfl)
          (fun p _ hp' _ ↦ (hsubL p hp').choose_spec.2.1)
  intro t ht
  obtain ⟨ρ, hval, hy, hfin⟩ := (mem_language_iff_exists_run U t).mp ht
  have hco : ρ.target ∈ U.coAccessibleStates :=
    (mem_coAccessibleStates_iff U ρ.target).mpr
      ⟨ρ, hval, hfin, PreRun.target_mem_visitedStates ρ⟩
  obtain ⟨ρL, hvalL, hyL, htgL⟩ := hproj ρ hval hco
  exact (mem_language_iff_exists_run _ t).mpr
    ⟨ρL, hvalL, hyL.trans hy, by rw [linearize_final, htgL]; exact hfin⟩

theorem isRegular_of_decideRegularity [Finite Γ] [Fintype Q] [DecidableEq Q]
    {U : TAHom rk Q} (hdec : U.decideRegularity = true) :
    IsRegular U.language := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  rw [← language_linearize_eq_of_decideRegularity hdec]
  exact isRegular_linearize U (Fintype.card Q * U.maxLhsHeight)

end TAHom

end

end Papers.arxiv_2309_02761
