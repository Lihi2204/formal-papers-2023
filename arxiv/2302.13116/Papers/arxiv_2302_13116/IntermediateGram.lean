module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.IntermediateColor
public import Papers.arxiv_2302_13116.LowerBoundsBase
public import Papers.arxiv_2302_13116.QuasiAperiodic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate VPL Grammars and Lemma `L intermediate N` (Section 5.4)

This module proves Lemma `L intermediate N` (`longversion.tex:5704–5946`) of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Exact language and context-set characterization of the computable vertically visibly pushdown
  grammar $G_e = \mathrm{computeVVPG}\; f\; e\; n$ (`computeVVPG_language`,
  `computeVVPG_contexts_wls_not_ls`).
* Quasi-aperiodicity of $N_e$ (`langNe_isQuasiAperiodicVPL`) via a cyclic boundary-hill
  factorization that repairs the raw uncoloring step of `longversion.tex:5765–5856` when a
  periodic context splits a colored hill at its boundary.
* `lemma_intermediate_N`: for every $e \in \mathcal{Z}$ of a weakly length-synchronous,
  quasi-aperiodic VPL $L$, $N_e$ is an intermediate VPL witnessed by the computable grammar $G_e$.

## Main results

* `computeVVPG_language`, `computeVVPG_contexts_wls_not_ls`
* `langNe_isQuasiAperiodicVPL`, `lemma_intermediate_N`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib

/-! ### Characterization of `computeVVPG` (`longversion.tex:5888–5946`) -/

/-- Unique-nonterminal split helper for sentential forms with one nonterminal. -/
private theorem split_unique_nt {α NT : Type*} {u₁ v₁ u₂ v₂ : List α} {T₁ T₂ : NT}
    (h : u₁.map (@Symbol.terminal α NT) ++ [Symbol.nonterminal T₁] ++
        v₁.map Symbol.terminal =
      u₂.map Symbol.terminal ++ [Symbol.nonterminal T₂] ++ v₂.map Symbol.terminal) :
    u₁ = u₂ ∧ T₁ = T₂ ∧ v₁ = v₂ := by
  have hlen : (u₁.map (@Symbol.terminal α NT)).length =
      (u₂.map (@Symbol.terminal α NT)).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[(u₁.map (@Symbol.terminal α NT)).length]?) h
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.singleton_append, List.getElem?_cons_zero, List.append_assoc,
        List.getElem?_append_left hlt] at hget
      have hmem : Symbol.nonterminal T₁ ∈ u₂.map (@Symbol.terminal α NT) :=
        List.mem_of_getElem? hget.symm
      simp at hmem
    · have hget := congrArg (fun l => l[(u₂.map (@Symbol.terminal α NT)).length]?) h
      rw [List.append_assoc, List.getElem?_append_left hgt, List.append_assoc,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.singleton_append,
        List.getElem?_cons_zero] at hget
      have hmem : Symbol.nonterminal T₂ ∈ u₁.map (@Symbol.terminal α NT) :=
        List.mem_of_getElem? hget
      simp at hmem
  rw [List.append_assoc, List.append_assoc] at h
  have ⟨h1, h2⟩ := List.append_inj h hlen
  have ⟨hT, h3⟩ := List.cons.inj h2
  exact ⟨List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h1,
    Symbol.nonterminal.inj hT,
    List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h3⟩

/-- Soundness of derivations in `computeVVPG f e n`: every sentential derivation from `[NT s]` to
`u ++ [NT t] ++ v` is either empty (`s = t`) or corresponds to `colorContext c` for a context
`c : Context V` with `0 < c.delta` and `s * f.toFunO c = t`. -/
private theorem computeVVPG_derives_sound {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (n : ℕ)
    {s : E.O} {form : List (Symbol (UpsilonAlpha α) E.O)}
    (hder : (computeVVPG f e n).cfg.Derives [Symbol.nonterminal s] form) :
    (∀ u v t, form = u.map Symbol.terminal ++ [Symbol.nonterminal t] ++ v.map Symbol.terminal →
      (u = [] ∧ v = [] ∧ s = t) ∨
      ∃ c : Context V, 0 < c.delta ∧ s * f.toFunO c = t ∧
        u = (colorContext c).left ∧ v = (colorContext c).right) ∧
    (∀ w : List (UpsilonAlpha α), form = w.map Symbol.terminal →
      (w = [] ∧ s = e) ∨
      ∃ c : Context V, 0 < c.delta ∧ s * f.toFunO c = e ∧ w = daggerWord c) := by
  let G : ContextFreeGrammar (UpsilonAlpha α) :=
    { NT := E.O, initial := e, rules := (computeVVPG f e n).cfg.rules }
  change G.Derives [Symbol.nonterminal s] form at hder
  dsimp only [G] at hder
  induction hder with
  | refl =>
    refine ⟨fun u v t h => ?_, fun w h => ?_⟩
    · have h' : ([] : List (UpsilonAlpha α)).map (@Symbol.terminal (UpsilonAlpha α) E.O) ++
          [Symbol.nonterminal s] ++ ([] : List (UpsilonAlpha α)).map Symbol.terminal =
        u.map Symbol.terminal ++ [Symbol.nonterminal t] ++ v.map Symbol.terminal := by
        simpa using h
      obtain ⟨hu, hst, hv⟩ := split_unique_nt h'
      exact Or.inl ⟨hu.symm, hv.symm, hst⟩
    · exfalso
      have hmem : Symbol.nonterminal s ∈ w.map (@Symbol.terminal (UpsilonAlpha α) E.O) := by
        rw [← h]; simp
      simp at hmem
  | @tail b c_form hdb hbc ih =>
    obtain ⟨r, hr, hrw⟩ := hbc
    rw [ContextFreeRule.rewrites_iff] at hrw
    obtain ⟨p, q, hbpq, hcq⟩ := hrw
    have hr_cases : r = ⟨e, []⟩ ∨
        ∃ (t₀ : E.O) (x₁ x₂ y₁ y₂ : WellMatchedWord V) (a b' : α)
          (ha : V.IsCall a) (hb : V.IsRet b'),
          x₁.val.length ≤ n ∧ x₂.val.length ≤ n ∧ y₁.val.length ≤ n ∧ y₂.val.length ≤ n ∧
          let cStep := Context.ofPair x₁ y₁ * Context.ofCallRet ha hb * Context.ofPair x₂ y₂
          r = ⟨t₀, (colorContext cStep).left.map Symbol.terminal ++
            [Symbol.nonterminal (t₀ * f.toFunO cStep)] ++
            (colorContext cStep).right.map Symbol.terminal⟩ := by
      rcases (computeVVPG_mem_rules_iff f e n r).mp hr with rfl |
        ⟨t₀, x₁, x₂, y₁, y₂, a, b', hx₁, hx₂, hy₁, hy₂, rfl⟩
      · exact Or.inl rfl
      · right
        refine ⟨t₀, x₁, x₂, y₁, y₂, a.1, b'.1, a.2, b'.2, hx₁, hx₂, hy₁, hy₂, ?_⟩
        dsimp only
        congr 1
        have hcolL : (colorContext (Context.ofPair x₁ y₁ * Context.ofCallRet a.2 b'.2 *
            Context.ofPair x₂ y₂)).left = tildeWord x₁.val ++ [.orig a.1] ++ tildeWord x₂.val := by
          rw [colorContext_mul, colorContext_mul, colorContext_ofPair, colorContext_ofCallRet,
            colorContext_ofPair]
          simp [List.append_assoc]
        have hcolR : (colorContext (Context.ofPair x₁ y₁ * Context.ofCallRet a.2 b'.2 *
            Context.ofPair x₂ y₂)).right = barWord y₂.val ++ [.orig b'.1] ++ barWord y₁.val := by
          rw [colorContext_mul, colorContext_mul, colorContext_ofPair, colorContext_ofCallRet,
            colorContext_ofPair]
          simp [List.append_assoc]
        rw [hcolL, hcolR]
    let isNT : Symbol (UpsilonAlpha α) E.O → Bool
      | .nonterminal _ => true | .terminal _ => false
    have hfl : ∀ z : List (UpsilonAlpha α),
        (z.map (@Symbol.terminal (UpsilonAlpha α) E.O)).filter isNT = [] := by
      intro z; rw [List.filter_eq_nil_iff]; intro sym hs
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; simp [isNT]
    have hliftTerm : ∀ l : List (Symbol (UpsilonAlpha α) E.O),
        (∀ sym ∈ l, ∃ x, sym = Symbol.terminal x) →
        ∃ z : List (UpsilonAlpha α), l = z.map Symbol.terminal := by
      intro l hall
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons sym ls ihl =>
        obtain ⟨x, rfl⟩ := hall sym List.mem_cons_self
        obtain ⟨z, hz⟩ := ihl fun s hs => hall s (List.mem_cons_of_mem _ hs)
        exact ⟨x :: z, by simp [hz]⟩
    refine ⟨fun u v t hform => ?_, fun w hform => ?_⟩
    · rcases hr_cases with rfl | ⟨t₀, x₁, x₂, y₁, y₂, a, b', ha, hb, _, _, _, _, rfl⟩
      · exfalso
        have hisNT_nt : ∀ x : E.O, isNT (Symbol.nonterminal x) = true := fun _ => rfl
        have hcount : ∀ l : List (Symbol (UpsilonAlpha α) E.O),
            (computeVVPG f e n).cfg.Derives [Symbol.nonterminal s] l →
            (l.filter isNT).length ≤ 1 := by
          intro l hdl
          change G.Derives [Symbol.nonterminal s] l at hdl
          dsimp only [G] at hdl
          induction hdl with
          | refl => simp [isNT]
          | tail _ hstep ihl =>
            obtain ⟨r', hr', hrw'⟩ := hstep
            rw [ContextFreeRule.rewrites_iff] at hrw'
            obtain ⟨p', q', rfl, rfl⟩ := hrw'
            simp only [List.filter_append, List.length_append, List.filter_cons,
              List.filter_nil, hisNT_nt, ↓reduceIte, List.length_cons, List.length_nil] at ihl ⊢
            rcases (computeVVPG f e n).rules_spec r' hr' with hnil | ⟨u', v', T', hout, _, _, _⟩
            · have hro : r'.output = ([] : List (Symbol (UpsilonAlpha α) E.O)) := by
                rw [hnil]; rfl
              rw [hro, List.filter_nil, List.length_nil]; omega
            · let T'' : E.O := T'
              have hout' : r'.output =
                  u'.map (@Symbol.terminal (UpsilonAlpha α) E.O) ++
                  [Symbol.nonterminal T''] ++
                  v'.map (@Symbol.terminal (UpsilonAlpha α) E.O) := hout
              rw [hout']
              have hfilt_out : (u'.map (@Symbol.terminal (UpsilonAlpha α) E.O) ++
                  [Symbol.nonterminal T''] ++
                  v'.map (@Symbol.terminal (UpsilonAlpha α) E.O)).filter isNT =
                  [Symbol.nonterminal T''] := by
                simp only [List.filter_append, hfl, List.nil_append,
                  List.append_nil, List.filter_cons, hisNT_nt, ↓reduceIte, List.filter_nil]
              rw [hfilt_out, List.length_singleton]
              omega
        have hb_cnt := hcount b hdb
        have h1 : (c_form.filter isNT).length = 1 := by
          rw [hform]; simp [isNT, List.filter_append, hfl]
        rw [hcq, List.append_nil] at h1; rw [hbpq] at hb_cnt
        simp [isNT] at h1 hb_cnt
        omega
      · dsimp only at hbpq hcq
        let cStep : Context V :=
          Context.ofPair x₁ y₁ * Context.ofCallRet ha hb * Context.ofPair x₂ y₂
        have hcStep_d : 0 < cStep.delta := by
          rw [Context.delta_mul, Context.delta_mul, Context.delta_eq, Context.delta_eq,
            Context.delta_eq]
          simp only [Context.ofPair_left, Context.ofCallRet_left
            ]
          rw [x₁.prop.heightDelta_eq_zero, x₂.prop.heightDelta_eq_zero, heightDelta_singleton,
            V.letterDelta_call ha]; omega
        have hisNT_nt : ∀ x : E.O, isNT (Symbol.nonterminal x) = true := fun _ => rfl
        have h1 := congrArg (fun l => (l.filter isNT).length) (hcq.symm.trans hform)
        simp only [List.filter_append, List.length_append, hfl, List.filter_cons,
          hisNT_nt, ↓reduceIte, List.filter_nil, List.length_nil, List.length_cons] at h1
        have hp_term := hliftTerm p fun sym hsym => by
          cases sym with
          | terminal x => exact ⟨x, rfl⟩
          | nonterminal _ =>
            have hp_pos : 0 < (p.filter isNT).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hsym, rfl⟩)
            omega
        have hq_term := hliftTerm q fun sym hsym => by
          cases sym with
          | terminal x => exact ⟨x, rfl⟩
          | nonterminal _ =>
            have hq_pos : 0 < (q.filter isNT).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hsym, rfl⟩)
            omega
        obtain ⟨u₀, rfl⟩ := hp_term
        obtain ⟨v₀, rfl⟩ := hq_term
        have hsplit := split_unique_nt
          (u₁ := u₀ ++ (colorContext cStep).left) (v₁ := (colorContext cStep).right ++ v₀)
          (by simpa [cStep, List.map_append, List.append_assoc] using hcq.symm.trans hform)
        obtain ⟨hu_eq, ht_eq, hv_eq⟩ := hsplit
        have hcStep_f : f.toFunO cStep =
            f.toFunO (Context.ofPair x₁ y₁) * f.toFunO (Context.ofCallRet ha hb) *
              f.toFunO (Context.ofPair x₂ y₂) := by
          simp only [cStep, map_mul]
        rw [← hcStep_f] at ht_eq
        rcases ih.1 u₀ v₀ t₀ hbpq with ⟨rfl, rfl, rfl⟩ | ⟨c', hc'd, hfc', rfl, rfl⟩
        · exact Or.inr ⟨cStep, hcStep_d, ht_eq,
            by simpa using hu_eq.symm, by simpa using hv_eq.symm⟩
        · refine Or.inr ⟨c' * cStep, by rw [Context.delta_mul]; omega,
            by rw [map_mul, ← mul_assoc, hfc', ht_eq], ?_, ?_⟩
          · rw [colorContext_mul, Context.mul_left, hu_eq]
          · rw [colorContext_mul, Context.mul_right, hv_eq]
    · rcases hr_cases with rfl | ⟨t₀, x₁, x₂, y₁, y₂, a, b', ha, hb, _, _, _, _, rfl⟩
      · have hp_term := hliftTerm p fun sym hsym => by
          have hmem : sym ∈ w.map (@Symbol.terminal (UpsilonAlpha α) E.O) := by
            rw [← hform, hcq]; simp [hsym]
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem; exact ⟨x, hx.symm⟩
        have hq_term := hliftTerm q fun sym hsym => by
          have hmem : sym ∈ w.map (@Symbol.terminal (UpsilonAlpha α) E.O) := by
            rw [← hform, hcq]; simp [hsym]
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem; exact ⟨x, hx.symm⟩
        obtain ⟨u₀, rfl⟩ := hp_term
        obtain ⟨v₀, rfl⟩ := hq_term
        have hw_eq : u₀ ++ v₀ = w := by
          have h1 : (u₀ ++ v₀).map (@Symbol.terminal (UpsilonAlpha α) E.O) =
              w.map Symbol.terminal := by
            simpa [List.map_append] using hcq.symm.trans hform
          exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h1
        rcases ih.1 u₀ v₀ e hbpq with ⟨rfl, rfl, rfl⟩ | ⟨c', hc'd, hfc', rfl, rfl⟩
        · exact Or.inl ⟨by simpa using hw_eq.symm, rfl⟩
        · exact Or.inr ⟨c', hc'd, hfc', hw_eq.symm⟩
      · exfalso
        dsimp only at hcq
        have hmem : Symbol.nonterminal
            (t₀ * f.toFunO (Context.ofPair x₁ y₁ * Context.ofCallRet ha hb *
              Context.ofPair x₂ y₂)) ∈ w.map (@Symbol.terminal (UpsilonAlpha α) E.O) := by
          rw [← hform, hcq]; simp
        simp at hmem

/-- Completeness of `computeVVPG f e n` on any positive-height `StairFactorization` with hills
bounded by `n`. -/
private theorem computeVVPG_derives_of_stair {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (n : ℕ) :
    ∀ (st : E.O) (s : StairFactorization V),
      0 < s.toContext.delta → s.hillsBoundedBy n →
      (computeVVPG f e n).cfg.Derives [Symbol.nonterminal st]
        ((colorStair s).left.map Symbol.terminal ++
          [Symbol.nonterminal (st * f.toFunO s.toContext)] ++
          (colorStair s).right.map Symbol.terminal) := by
  have hstep_rule : ∀ (st : E.O) (x₁ x₂ y₁ y₂ : WellMatchedWord V) (a b : α)
      (ha : V.IsCall a) (hb : V.IsRet b),
      x₁.val.length ≤ n → x₂.val.length ≤ n → y₁.val.length ≤ n → y₂.val.length ≤ n →
      let cStep := Context.ofPair x₁ y₁ * Context.ofCallRet ha hb * Context.ofPair x₂ y₂
      (computeVVPG f e n).cfg.Produces [Symbol.nonterminal st]
        ((colorContext cStep).left.map Symbol.terminal ++
          [Symbol.nonterminal (st * f.toFunO cStep)] ++
          (colorContext cStep).right.map Symbol.terminal) := by
    intro st x₁ x₂ y₁ y₂ a b ha hb hx₁ hx₂ hy₁ hy₂
    let G : ContextFreeGrammar (UpsilonAlpha α) :=
      { NT := E.O, initial := e, rules := (computeVVPG f e n).cfg.rules }
    change G.Produces _ _
    dsimp only [G]
    let cStep := Context.ofPair x₁ y₁ * Context.ofCallRet ha hb * Context.ofPair x₂ y₂
    have hcolL : (colorContext cStep).left = tildeWord x₁.val ++ [.orig a] ++ tildeWord x₂.val := by
      dsimp only [cStep]
      rw [colorContext_mul, colorContext_mul, colorContext_ofPair, colorContext_ofCallRet,
        colorContext_ofPair]
      simp [List.append_assoc]
    have hcolR : (colorContext cStep).right = barWord y₂.val ++ [.orig b] ++ barWord y₁.val := by
      dsimp only [cStep]
      rw [colorContext_mul, colorContext_mul, colorContext_ofPair, colorContext_ofCallRet,
        colorContext_ofPair]
      simp [List.append_assoc]
    refine ⟨⟨st, (colorContext cStep).left.map Symbol.terminal ++
      [Symbol.nonterminal (st * f.toFunO cStep)] ++
      (colorContext cStep).right.map Symbol.terminal⟩, ?_, ?_⟩
    · refine (computeVVPG_mem_rules_iff f e n _).mpr (Or.inr ?_)
      refine ⟨st, x₁, x₂, y₁, y₂, ⟨a, ha⟩, ⟨b, hb⟩, hx₁, hx₂, hy₁, hy₂, ?_⟩
      congr 1; rw [hcolL, hcolR]
    · exact ContextFreeRule.Rewrites.input_output
  have hlift : ∀ {u v : List (UpsilonAlpha α)} {s₁ s₂ : List (Symbol (UpsilonAlpha α) E.O)},
      (computeVVPG f e n).cfg.Derives s₁ s₂ →
      (computeVVPG f e n).cfg.Derives
        (u.map Symbol.terminal ++ s₁ ++ v.map Symbol.terminal)
        (u.map Symbol.terminal ++ s₂ ++ v.map Symbol.terminal) := by
    intro u v s₁ s₂ hd
    let G : ContextFreeGrammar (UpsilonAlpha α) :=
      { NT := E.O, initial := e, rules := (computeVVPG f e n).cfg.rules }
    change G.Derives _ _ at hd ⊢
    dsimp only [G] at hd ⊢
    induction hd with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨r, hr, hrw⟩ := hstep
      rw [ContextFreeRule.rewrites_iff] at hrw
      obtain ⟨p, q, rfl, rfl⟩ := hrw
      let p' : List (Symbol (UpsilonAlpha α) E.O) := p
      let q' : List (Symbol (UpsilonAlpha α) E.O) := q
      let r' : ContextFreeRule (UpsilonAlpha α) E.O := r
      have h1 : u.map (@Symbol.terminal _ E.O) ++ (p' ++ [Symbol.nonterminal r'.input] ++ q') ++
          v.map Symbol.terminal =
          (u.map Symbol.terminal ++ p') ++ [Symbol.nonterminal r'.input] ++
          (q' ++ v.map Symbol.terminal) := by simp [List.append_assoc]
      have h2 : u.map (@Symbol.terminal _ E.O) ++ (p' ++ r'.output ++ q') ++
          v.map Symbol.terminal =
          (u.map Symbol.terminal ++ p') ++ r'.output ++ (q' ++ v.map Symbol.terminal) := by
        simp [List.append_assoc]
      refine ih.trans (Relation.ReflTransGen.single ⟨r, hr, ?_⟩)
      exact (@ContextFreeRule.rewrites_iff (UpsilonAlpha α) E.O r' _ _).mpr
        ⟨u.map Symbol.terminal ++ p', q' ++ v.map Symbol.terminal, h1, h2⟩
  intro st s
  induction s generalizing st with
  | base x y =>
    intro hd
    rw [StairFactorization.delta_toContext] at hd
    simp at hd
  | step x y a b ha hb rest ih =>
    intro _ ⟨hx, hy, hrest⟩
    cases rest with
    | base x₂ y₂ =>
      have hsingle := hstep_rule st x x₂ y y₂ a b ha hb hx hrest.1 hy hrest.2
      have hctx : Context.ofPair x y * Context.ofCallRet ha hb * Context.ofPair x₂ y₂ =
          (StairFactorization.step x y a b ha hb (.base x₂ y₂)).toContext := by
        simp [mul_assoc]
      dsimp only at hsingle
      rw [hctx, colorStair_eq_colorContext] at hsingle
      exact Relation.ReflTransGen.single hsingle
    | step x₂ y₂ a₂ b₂ ha₂ hb₂ rest' =>
      have h1 : (computeVVPG f e n).cfg.Derives [Symbol.nonterminal st] _ :=
        Relation.ReflTransGen.single
          (hstep_rule st x 1 y 1 a b ha hb hx (Nat.zero_le n) hy (Nat.zero_le n))
      have hd_rest : 0 < (StairFactorization.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest').toContext.delta := by
        rw [StairFactorization.delta_toContext]; simp
        have : 1 ≤ rest'.height := by cases rest' <;> simp
        omega
      let c1 : Context V := Context.ofPair x y * Context.ofCallRet ha hb * Context.ofPair 1 1
      have hc1_eq : c1 = Context.ofPair x y * Context.ofCallRet ha hb := by
        apply Context.ext <;> simp [c1]
      have h2 := hlift (u := (colorContext c1).left) (v := (colorContext c1).right)
        (ih (st * f.toFunO c1) hd_rest hrest)
      have hcomb := h1.trans h2
      have hgoal : (colorContext c1).left.map Symbol.terminal ++
            ((colorStair (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest')).left.map Symbol.terminal ++
              [Symbol.nonterminal (st * f.toFunO c1 *
                f.toFunO (StairFactorization.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest').toContext)] ++
              (colorStair (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest')).right.map Symbol.terminal) ++
            (colorContext c1).right.map Symbol.terminal =
          (colorStair (.step x y a b ha hb (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest'))).left.map
              Symbol.terminal ++
            [Symbol.nonterminal (st * f.toFunO
              (StairFactorization.step x y a b ha hb
                (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest')).toContext)] ++
            (colorStair (.step x y a b ha hb (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest'))).right.map
              Symbol.terminal := by
        have hmul : st * f.toFunO c1 *
            f.toFunO (StairFactorization.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest').toContext =
            st * f.toFunO
              (StairFactorization.step x y a b ha hb
                (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest')).toContext := by
          rw [mul_assoc, ← map_mul, hc1_eq]; rfl
        have hcolL : (colorContext c1).left ++
            (colorStair (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest')).left =
            (colorStair (.step x y a b ha hb (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest'))).left := by
          rw [hc1_eq, colorContext_mul, colorContext_ofPair, colorContext_ofCallRet]
          simp [List.append_assoc]
        have hcolR : (colorStair (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest')).right ++
            (colorContext c1).right =
            (colorStair (.step x y a b ha hb (.step x₂ y₂ a₂ b₂ ha₂ hb₂ rest'))).right := by
          rw [hc1_eq, colorContext_mul, colorContext_ofPair, colorContext_ofCallRet]
          simp [List.append_assoc]
        rw [hmul, ← hcolL, ← hcolR]
        simp [List.map_append, List.append_assoc]
      exact hgoal ▸ hcomb

/-- Under hill bound `n` on positive-height stabilizer contexts, `(computeVVPG f e n).language`
equals `langNeHom f e`. -/
theorem computeVVPG_language {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (n : ℕ)
    (hn : ∀ c : Context V, c ∈ stabCtx f e → 0 < c.delta → (stairFactor c).hillsBoundedBy n) :
    (computeVVPG f e n).language = langNeHom f e := by
  ext w
  constructor
  · intro hw
    rcases (computeVVPG_derives_sound f e n hw).2 w rfl with ⟨rfl, _⟩ | ⟨c, hd, hstab, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hd, hstab, rfl⟩
  · rintro (rfl | ⟨c, hd, hstab, rfl⟩)
    · let G : ContextFreeGrammar (UpsilonAlpha α) :=
        { NT := E.O, initial := e, rules := (computeVVPG f e n).cfg.rules }
      change G.Derives [Symbol.nonterminal e] []
      dsimp only [G]
      refine Relation.ReflTransGen.single
        ⟨⟨e, []⟩, (computeVVPG_mem_rules_iff f e n _).mpr (Or.inl rfl), ?_⟩
      rw [ContextFreeRule.rewrites_iff]
      exact ⟨[], [], by simp, by simp⟩
    · have hbd := hn c hstab hd
      have hder := computeVVPG_derives_of_stair f e n e (stairFactor c)
        (by rw [stairFactor_toContext]; exact hd) hbd
      rw [stairFactor_toContext] at hder
      change (computeVVPG f e n).cfg.Derives [Symbol.nonterminal e]
        ((colorContext c).left.map Symbol.terminal ++
          [Symbol.nonterminal (e * f.toFunO c)] ++
          (colorContext c).right.map Symbol.terminal) at hder
      rw [hstab] at hder
      have hfin : (computeVVPG f e n).cfg.Produces
          ((colorContext c).left.map Symbol.terminal ++ [Symbol.nonterminal e] ++
            (colorContext c).right.map Symbol.terminal)
          ((daggerWord c).map Symbol.terminal) := by
        let G : ContextFreeGrammar (UpsilonAlpha α) :=
          { NT := E.O, initial := e, rules := (computeVVPG f e n).cfg.rules }
        change G.Produces _ _
        dsimp only [G]
        refine ⟨⟨e, []⟩, (computeVVPG_mem_rules_iff f e n _).mpr (Or.inl rfl), ?_⟩
        have hmap : (colorContext c).left.map (@Symbol.terminal _ E.O) ++ [] ++
            (colorContext c).right.map Symbol.terminal = (daggerWord c).map Symbol.terminal := by
          rw [List.append_nil, daggerWord_eq, List.map_append]
        exact (@ContextFreeRule.rewrites_iff (UpsilonAlpha α) E.O ⟨e, []⟩ _ _).mpr
          ⟨(colorContext c).left.map Symbol.terminal, (colorContext c).right.map Symbol.terminal,
            rfl, hmap.symm⟩
      exact hder.trans (Relation.ReflTransGen.single hfin)

/-- Under hill bound `n`, `(computeVVPG f e n).contexts` is weakly length-synchronous if
`stabCtx f e` is, and not length-synchronous if `stabCtx f e` is not
(`longversion.tex:5929–5946`). -/
theorem computeVVPG_contexts_wls_not_ls {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (n : ℕ)
    (hn : ∀ c : Context V, c ∈ stabCtx f e → 0 < c.delta → (stairFactor c).hillsBoundedBy n) :
    (IsWeaklyLengthSynchronousSet (stabCtx f e) →
      IsWeaklyLengthSynchronousSet (computeVVPG f e n).contexts) ∧
    (¬ IsLengthSynchronousSet (stabCtx f e) →
      ¬ IsLengthSynchronousSet (computeVVPG f e n).contexts) := by
  have hctx_pos : ∀ d : Context (upsilonVPAlphabet V), 0 < d.delta →
      (d ∈ (computeVVPG f e n).contexts ↔
        ∃ c : Context V, c ∈ stabCtx f e ∧ 0 < c.delta ∧ d = colorContext c) := by
    intro d hd
    constructor
    · intro hmem
      rcases (computeVVPG_derives_sound f e n hmem).1 d.left d.right e rfl with
        ⟨hl, _, _⟩ | ⟨c, hcd, hstab, hdl, hdr⟩
      · rw [Context.delta_eq, hl, WellMatched.nil.heightDelta_eq_zero] at hd; omega
      · exact ⟨c, hstab, hcd, Context.ext hdl hdr⟩
    · rintro ⟨c, hstab, hcd, rfl⟩
      have hder := computeVVPG_derives_of_stair f e n e (stairFactor c)
        (by rw [stairFactor_toContext]; exact hcd) (hn c hstab hcd)
      rw [stairFactor_toContext] at hder
      change (computeVVPG f e n).cfg.Derives [Symbol.nonterminal e]
        ((colorContext c).left.map Symbol.terminal ++
          [Symbol.nonterminal (e * f.toFunO c)] ++
          (colorContext c).right.map Symbol.terminal) at hder
      rw [hstab] at hder
      exact hder
  constructor
  · intro hwls d₁ hd₁ d₂ hd₂ hpos₁ hpos₂
    obtain ⟨c₁, hc₁, hcd₁, rfl⟩ := (hctx_pos d₁ hpos₁).mp hd₁
    obtain ⟨c₂, hc₂, hcd₂, rfl⟩ := (hctx_pos d₂ hpos₂).mp hd₂
    have h1 := hwls c₁ hc₁ c₂ hc₂ hcd₁ hcd₂
    rw [(colorContext_lengths c₁).1, (colorContext_lengths c₁).2,
      (colorContext_lengths c₂).1, (colorContext_lengths c₂).2]
    constructor
    · intro hL
      have hL' : c₁.left = c₂.left := by
        have hmap : c₁.left.map some = c₂.left.map some := by
          rw [← (colorContext_uncolor c₁).1, ← (colorContext_uncolor c₂).1, hL]
        exact List.map_injective_iff.mpr (Option.some_injective α) hmap
      exact h1.1 hL'
    · intro hR
      have hR' : c₁.right = c₂.right := by
        have hmap : c₁.right.map some = c₂.right.map some := by
          rw [← (colorContext_uncolor c₁).2, ← (colorContext_uncolor c₂).2, hR]
        exact List.map_injective_iff.mpr (Option.some_injective α) hmap
      exact h1.2 hR'
  · intro hnot hls
    apply hnot
    intro c₁ hc₁ c₂ hc₂ hcd₁ hcd₂
    have hd₁ : colorContext c₁ ∈ (computeVVPG f e n).contexts :=
      (hctx_pos _ (by rw [colorContext_delta]; exact hcd₁)).mpr ⟨c₁, hc₁, hcd₁, rfl⟩
    have hd₂ : colorContext c₂ ∈ (computeVVPG f e n).contexts :=
      (hctx_pos _ (by rw [colorContext_delta]; exact hcd₂)).mpr ⟨c₂, hc₂, hcd₂, rfl⟩
    have heq := hls _ hd₁ _ hd₂ (by rw [colorContext_delta]; exact hcd₁)
      (by rw [colorContext_delta]; exact hcd₂)
    rwa [(colorContext_lengths c₁).1, (colorContext_lengths c₁).2,
      (colorContext_lengths c₂).1, (colorContext_lengths c₂).2] at heq

/-! ### Quasi-aperiodicity of `langNe V L e` (`longversion.tex:5711–5867`) -/

/-- Structure of any nontrivial context `c` whose powers `c^m` are all reachable in `langNe V L e`:
`c.left` consists solely of `.tilde _` and `.orig (call)` with at least one call, and `c.right`
consists solely of `.bar _` and `.orig (ret)` with at least one return. -/
private theorem reachable_pow_context_shape {α : Type}
    {V : VPAlphabet α} {L : Language α} {e : (syntacticExtAlgebra V L).O} {n : ℕ}
    (hn : ∀ d : Context V, d ∈ stabCtx (syntacticHom V L) e → 0 < d.delta →
      (stairFactor d).hillsBoundedBy n)
    {c : Context (upsilonVPAlphabet V)} (hne_len : 0 < c.left.length ∨ 0 < c.right.length)
    (hreach_pow : ∀ m : ℕ, 0 < m →
      ∃ (χ : Context (upsilonVPAlphabet V)) (z : WellMatchedWord (upsilonVPAlphabet V)),
        (χ.apply ((c ^ m).apply z)).val ∈ langNe V L e) :
    (∀ x ∈ c.left, (∃ a, x = .tilde a) ∨ (∃ a, x = .orig a ∧ V.IsCall a)) ∧
    (∃ a, .orig a ∈ c.left ∧ V.IsCall a) ∧
    (∀ y ∈ c.right, (∃ b, y = .bar b) ∨ (∃ b, y = .orig b ∧ V.IsRet b)) ∧
    (∃ b, .orig b ∈ c.right ∧ V.IsRet b) := by
  let IsLeftU : UpsilonAlpha α → Prop := fun x =>
    (∃ a, x = .tilde a) ∨ (∃ a, x = .orig a ∧ V.IsCall a)
  let IsRightU : UpsilonAlpha α → Prop := fun x =>
    (∃ b, x = .bar b) ∨ (∃ b, x = .orig b ∧ V.IsRet b)
  -- Helper: any factor `u` occurring in some word of `langNe V L e` has all letters in
  -- `IsLeftU ∪ IsRightU`, never has `IsRightU` before `IsLeftU`, and has no run of `> n` tildes
  -- or `> n` bars.
  have hfactor_props : ∀ {u : List (UpsilonAlpha α)},
      (∃ p q, p ++ u ++ q ∈ langNe V L e) →
      (∀ x ∈ u, IsLeftU x ∨ IsRightU x) ∧
      (∀ p₁ x p₂ y p₃, u = p₁ ++ [x] ++ p₂ ++ [y] ++ p₃ → IsRightU x → IsLeftU y → False) ∧
      ((∀ x ∈ u, ∃ a, x = .tilde a) → u.length ≤ n) ∧
      ((∀ x ∈ u, ∃ b, x = .bar b) → u.length ≤ n) := by
    intro u ⟨p, q, hmem⟩
    rcases hmem with hnil | ⟨d, hdd, hd_stab, hdw⟩
    · have hu0 : u = [] := by
        have := congrArg List.length hnil; simp only [List.length_append, List.length_nil] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hu0
      exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h _ _ => (by
        have := congrArg List.length h; simp at this),
        fun _ => Nat.zero_le n, fun _ => Nat.zero_le n⟩
    · have hchars := colorContext_chars d
      have hbd := hn d hd_stab hdd
      have hnolong := no_long_tilde_or_bar_in_dagger (stairFactor d) hbd
      change (∀ p₁ u₁ q₁, (colorContext d).left = p₁ ++ u₁ ++ q₁ → _ → _) ∧
        (∀ p₁ u₁ q₁, (colorContext d).right = p₁ ++ u₁ ++ q₁ → _ → _) at hnolong
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ (colorContext d).left ++ (colorContext d).right := by
          rw [← daggerWord_eq, ← hdw]; simp [hx]
        rcases List.mem_append.mp hx' with hL | hR
        · exact Or.inl (hchars.1 x hL)
        · exact Or.inr (hchars.2 x hR)
      · intro p₁ x p₂ y p₃ hu hx hy
        have hfull : (p ++ p₁) ++ [x] ++ p₂ ++ [y] ++ (p₃ ++ q) =
            (colorContext d).left ++ (colorContext d).right := by
          simpa [hu, daggerWord_eq, List.append_assoc] using hdw
        have hx_pos : (colorContext d).left.length ≤ (p ++ p₁).length := by
          by_contra hlt
          have hlt' : (p ++ p₁).length < (colorContext d).left.length := by omega
          have hget := congrArg (fun l => l[(p ++ p₁).length]?) hfull
          rw [List.append_assoc, List.append_assoc, List.append_assoc,
            List.getElem?_append_right le_rfl, Nat.sub_self, List.singleton_append,
            List.getElem?_cons_zero, List.getElem?_append_left hlt',
            List.getElem?_eq_getElem hlt'] at hget
          injection hget with hEq
          exact left_right_upsilon_disjoint (hEq ▸ hchars.1 _ (List.getElem_mem _)) hx
        have hy_idx : (colorContext d).left.length ≤ (p ++ p₁ ++ [x] ++ p₂).length := by
          simp only [List.length_append, List.length_singleton] at hx_pos ⊢; omega
        have hy_lt : (p ++ p₁ ++ [x] ++ p₂).length - (colorContext d).left.length <
            (colorContext d).right.length := by
          have htot := congrArg List.length hfull
          simp only [List.length_append, List.length_singleton] at htot hx_pos ⊢; omega
        have hget := congrArg (fun l => l[(p ++ p₁ ++ [x] ++ p₂).length]?) hfull
        have hl : ((p ++ p₁) ++ [x] ++ p₂ ++ [y] ++ (p₃ ++ q))[(p ++ p₁ ++ [x] ++ p₂).length]? =
            some y := by
          have h1 : (p ++ p₁) ++ [x] ++ p₂ ++ [y] ++ (p₃ ++ q) =
              (p ++ p₁ ++ [x] ++ p₂) ++ ([y] ++ (p₃ ++ q)) := by simp [List.append_assoc]
          rw [h1, List.getElem?_append_right le_rfl, Nat.sub_self]; simp
        have hr : ((colorContext d).left ++
            (colorContext d).right)[(p ++ p₁ ++ [x] ++ p₂).length]? =
            some ((colorContext d).right[(p ++ p₁ ++ [x] ++ p₂).length -
              (colorContext d).left.length]'hy_lt) := by
          rw [List.getElem?_append_right hy_idx, List.getElem?_eq_getElem hy_lt]
        rw [hl, hr] at hget
        injection hget with hEq
        exact left_right_upsilon_disjoint hy (hEq ▸ hchars.2 _ (List.getElem_mem _))
      · intro hall
        by_cases hu0 : u = []
        · subst hu0; exact Nat.zero_le n
        · have hle : p.length + u.length ≤ (colorContext d).left.length := by
            by_contra hgt
            have hidx : (p.length + u.length - 1) - (colorContext d).left.length <
                (colorContext d).right.length := by
              have htot := congrArg List.length hdw
              simp only [daggerWord_eq, List.length_append] at htot
              have := List.length_pos_of_ne_nil hu0; omega
            have hget := congrArg (fun l => l[p.length + u.length - 1]?) hdw
            have hl : (p ++ u ++ q)[p.length + u.length - 1]? =
                some (u[u.length - 1]'(by have := List.length_pos_of_ne_nil hu0; omega)) := by
              have := List.length_pos_of_ne_nil hu0
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by omega),
                List.getElem?_eq_getElem (by omega)]
              congr 2; omega
            have hr : (daggerWord d)[p.length + u.length - 1]? =
                some ((colorContext d).right[(p.length + u.length - 1) -
                  (colorContext d).left.length]'hidx) := by
              rw [daggerWord_eq]
              rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem hidx]
            rw [hl, hr] at hget
            injection hget with hEq
            obtain ⟨a, ha⟩ := hall _ (List.getElem_mem _)
            exact left_right_upsilon_disjoint (.inl ⟨a, ha⟩)
              (hEq ▸ hchars.2 _ (List.getElem_mem _))
          have hsp : (colorContext d).left =
              p ++ u ++ (colorContext d).left.drop (p.length + u.length) := by
            have htk := congrArg (List.take (p.length + u.length)) hdw
            rw [show p.length + u.length = (p ++ u).length by simp, List.take_left, daggerWord_eq,
              List.take_append_of_le_length (by simpa using hle)] at htk
            rw [← List.take_append_drop (p ++ u).length (colorContext d).left, ← htk]
            simp [List.length_append]
          exact hnolong.1 p u _ hsp hall
      · intro hall
        by_cases hu0 : u = []
        · subst hu0; exact Nat.zero_le n
        · have hge : (colorContext d).left.length ≤ p.length := by
            by_contra hlt
            have hget := congrArg (fun l => l[p.length]?) hdw
            have hl : (p ++ u ++ q)[p.length]? = some (u[0]'(List.length_pos_of_ne_nil hu0)) := by
              rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_append_left (List.length_pos_of_ne_nil hu0),
                List.getElem?_eq_getElem (List.length_pos_of_ne_nil hu0)]
            have hr : (daggerWord d)[p.length]? =
                some ((colorContext d).left[p.length]'(by omega)) := by
              rw [daggerWord_eq]
              rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            rw [hl, hr] at hget
            injection hget with hEq
            obtain ⟨b, hb⟩ := hall _ (List.getElem_mem _)
            exact left_right_upsilon_disjoint (hEq ▸ hchars.1 _ (List.getElem_mem _)) (.inl ⟨b, hb⟩)
          have hsp : (colorContext d).right =
              p.drop (colorContext d).left.length ++ u ++ q := by
            have hdr := congrArg (List.drop (colorContext d).left.length) hdw
            rw [daggerWord_eq, List.drop_left, List.append_assoc,
              List.drop_append_of_le_length hge, ← List.append_assoc] at hdr
            exact hdr.symm
          exact hnolong.2 _ u q hsp hall
  -- Factor witnesses for `listPow c.left m` and `listPow c.right m`
  have hL_fac : ∀ m : ℕ, 0 < m → ∃ p q, p ++ listPow c.left m ++ q ∈ langNe V L e := by
    intro m hm
    obtain ⟨χ, z, hmem⟩ := hreach_pow m hm
    refine ⟨χ.left, z.val ++ listPow c.right m ++ χ.right, ?_⟩
    simpa [Context.apply_val, context_pow_left, context_pow_right, List.append_assoc] using hmem
  have hR_fac : ∀ m : ℕ, 0 < m → ∃ p q, p ++ listPow c.right m ++ q ∈ langNe V L e := by
    intro m hm
    obtain ⟨χ, z, hmem⟩ := hreach_pow m hm
    refine ⟨χ.left ++ listPow c.left m ++ z.val, χ.right, ?_⟩
    simpa [Context.apply_val, context_pow_left, context_pow_right, List.append_assoc] using hmem
  -- Neither `c.left` nor `c.right` contains both a `Left` and a `Right` letter (else `c^2` fails)
  have hL_pure : (∀ x ∈ c.left, IsLeftU x) ∨ (∀ x ∈ c.left, IsRightU x) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨x, hx, hxnL⟩, ⟨y, hy, hynR⟩⟩ := hboth
    have h1 := (hfactor_props (hL_fac 1 (by omega))).1
    simp only [listPow_one] at h1
    have hxR : IsRightU x := (h1 x hx).resolve_left hxnL
    have hyL : IsLeftU y := (h1 y hy).resolve_right hynR
    obtain ⟨a₁, a₂, ha⟩ := List.append_of_mem hx
    obtain ⟨b₁, b₂, hb⟩ := List.append_of_mem hy
    have h2 : listPow c.left 2 = a₁ ++ [x] ++ (a₂ ++ b₁) ++ [y] ++ b₂ := by
      rw [listPow_succ, listPow_one]
      conv_lhs => arg 1; rw [ha]
      conv_lhs => arg 2; rw [hb]
      simp [List.append_assoc]
    exact (hfactor_props (hL_fac 2 (by omega))).2.1 _ x _ y _ h2 hxR hyL
  have hR_pure : (∀ x ∈ c.right, IsLeftU x) ∨ (∀ x ∈ c.right, IsRightU x) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨x, hx, hxnL⟩, ⟨y, hy, hynR⟩⟩ := hboth
    have h1 := (hfactor_props (hR_fac 1 (by omega))).1
    simp only [listPow_one] at h1
    have hxR : IsRightU x := (h1 x hx).resolve_left hxnL
    have hyL : IsLeftU y := (h1 y hy).resolve_right hynR
    obtain ⟨a₁, a₂, ha⟩ := List.append_of_mem hx
    obtain ⟨b₁, b₂, hb⟩ := List.append_of_mem hy
    have h2 : listPow c.right 2 = a₁ ++ [x] ++ (a₂ ++ b₁) ++ [y] ++ b₂ := by
      rw [listPow_succ, listPow_one]
      conv_lhs => arg 1; rw [ha]
      conv_lhs => arg 2; rw [hb]
      simp [List.append_assoc]
    exact (hfactor_props (hR_fac 2 (by omega))).2.1 _ x _ y _ h2 hxR hyL
  have hpow_mem : ∀ (l : List (UpsilonAlpha α)) (m : ℕ) (z : UpsilonAlpha α),
      z ∈ listPow l m → z ∈ l := by
    intro l m z
    induction m with
    | zero => simp [listPow_zero]
    | succ m ihm =>
      rw [listPow_succ, List.mem_append]
      rintro (h | h)
      · exact h
      · exact ihm h
  -- Rule out `c.left` being nonempty `IsRightU` (by `c.delta ≥ 0` + no `n+1` bars)
  have hL_left : ∀ x ∈ c.left, IsLeftU x := by
    rcases hL_pure with hL | hR
    · exact hL
    · intro x hx
      exfalso
      have hno_ret : ∀ z ∈ c.left, ¬ (upsilonVPAlphabet V).IsRet z := by
        intro z hz hret
        have hhd_neg : heightDelta (upsilonVPAlphabet V) c.left < 0 := by
          obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
          have hnp : ∀ l : List (UpsilonAlpha α), (∀ u ∈ l, IsRightU u) →
              heightDelta (upsilonVPAlphabet V) l ≤ 0 := by
            intro l hl
            induction l with
            | nil => exact WellMatched.nil.heightDelta_eq_zero.le
            | cons u us ihu =>
              rw [heightDelta_cons]
              have hus := ihu fun w hw => hl w (List.mem_cons_of_mem _ hw)
              rcases hl u List.mem_cons_self with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
              · rw [(upsilonVPAlphabet V).letterDelta_int (a := .bar b) rfl]; omega
              · rw [(upsilonVPAlphabet V).letterDelta_ret (a := .orig b) hb]; omega
          rw [hpq, heightDelta_append, heightDelta_cons,
            (upsilonVPAlphabet V).letterDelta_ret hret]
          have hp := hnp p fun u hu => hR u (by rw [hpq]; simp [hu])
          have hq := hnp q fun u hu => hR u (by rw [hpq]; simp [hu])
          omega
        have := c.delta_nonneg; rw [Context.delta_eq] at this; omega
      have hall_bar : ∀ z ∈ listPow c.left (n + 1), ∃ b, z = .bar b := by
        intro z hz
        have hzc : z ∈ c.left := hpow_mem c.left (n + 1) z hz
        rcases hR z hzc with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
        · exact ⟨b, rfl⟩
        · exact absurd hb (hno_ret (.orig b) hzc)
      have hle := (hfactor_props (hL_fac (n + 1) (Nat.succ_pos n))).2.2.2 hall_bar
      rw [listPow_length] at hle
      have hpos : 0 < c.left.length := List.length_pos_of_mem hx
      nlinarith
  -- Rule out `c.right` being nonempty `IsLeftU` (by `heightDelta c.right ≤ 0` + no `n+1` tildes)
  have hR_right : ∀ y ∈ c.right, IsRightU y := by
    rcases hR_pure with hL | hR
    · intro y hy
      exfalso
      have hno_call : ∀ z ∈ c.right, ¬ (upsilonVPAlphabet V).IsCall z := by
        intro z hz hcall
        have hhd_pos : 0 < heightDelta (upsilonVPAlphabet V) c.right := by
          obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
          have hnn : ∀ l : List (UpsilonAlpha α), (∀ u ∈ l, IsLeftU u) →
              0 ≤ heightDelta (upsilonVPAlphabet V) l := by
            intro l hl
            induction l with
            | nil => exact WellMatched.nil.heightDelta_eq_zero.ge
            | cons u us ihu =>
              rw [heightDelta_cons]
              have hus := ihu fun w hw => hl w (List.mem_cons_of_mem _ hw)
              rcases hl u List.mem_cons_self with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
              · rw [(upsilonVPAlphabet V).letterDelta_int (a := .tilde a) rfl]; omega
              · rw [(upsilonVPAlphabet V).letterDelta_call (a := .orig a) ha]; omega
          rw [hpq, heightDelta_append, heightDelta_cons,
            (upsilonVPAlphabet V).letterDelta_call hcall]
          have hp := hnn p fun u hu => hL u (by rw [hpq]; simp [hu])
          have hq := hnn q fun u hu => hL u (by rw [hpq]; simp [hu])
          omega
        have htot := c.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append] at htot
        have := c.delta_nonneg; rw [Context.delta_eq] at this; omega
      have hall_tilde : ∀ z ∈ listPow c.right (n + 1), ∃ a, z = .tilde a := by
        intro z hz
        have hzc : z ∈ c.right := hpow_mem c.right (n + 1) z hz
        rcases hL z hzc with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
        · exact ⟨a, rfl⟩
        · exact absurd ha (hno_call (.orig a) hzc)
      have hle := (hfactor_props (hR_fac (n + 1) (Nat.succ_pos n))).2.2.1 hall_tilde
      rw [listPow_length] at hle
      have hpos : 0 < c.right.length := List.length_pos_of_mem hy
      nlinarith
    · exact hR
  -- Finally `0 < c.delta`: otherwise `c.left` is all `.tilde` and `c.right` is all `.bar`
  have hd_pos : 0 < c.delta := by
    by_contra hle0
    have hd0 : c.delta = 0 := by have := c.delta_nonneg; omega
    have hno_call : ∀ x ∈ c.left, ¬ (upsilonVPAlphabet V).IsCall x := by
      intro x hx hcall
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hx
      have hnn : ∀ l : List (UpsilonAlpha α), (∀ u ∈ l, IsLeftU u) →
          0 ≤ heightDelta (upsilonVPAlphabet V) l := by
        intro l hl
        induction l with
        | nil => exact WellMatched.nil.heightDelta_eq_zero.ge
        | cons u us ihu =>
          rw [heightDelta_cons]
          have hus := ihu fun w hw => hl w (List.mem_cons_of_mem _ hw)
          rcases hl u List.mem_cons_self with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
          · rw [(upsilonVPAlphabet V).letterDelta_int (a := .tilde a) rfl]; omega
          · rw [(upsilonVPAlphabet V).letterDelta_call (a := .orig a) ha]; omega
      have hpos : 0 < heightDelta (upsilonVPAlphabet V) c.left := by
        rw [hpq, heightDelta_append, heightDelta_cons, (upsilonVPAlphabet V).letterDelta_call hcall]
        have hp := hnn p fun u hu => hL_left u (by rw [hpq]; simp [hu])
        have hq := hnn q fun u hu => hL_left u (by rw [hpq]; simp [hu])
        omega
      rw [Context.delta_eq] at hd0; omega
    have hno_ret : ∀ y ∈ c.right, ¬ (upsilonVPAlphabet V).IsRet y := by
      intro y hy hret
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hy
      have hnp : ∀ l : List (UpsilonAlpha α), (∀ u ∈ l, IsRightU u) →
          heightDelta (upsilonVPAlphabet V) l ≤ 0 := by
        intro l hl
        induction l with
        | nil => exact WellMatched.nil.heightDelta_eq_zero.le
        | cons u us ihu =>
          rw [heightDelta_cons]
          have hus := ihu fun w hw => hl w (List.mem_cons_of_mem _ hw)
          rcases hl u List.mem_cons_self with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
          · rw [(upsilonVPAlphabet V).letterDelta_int (a := .bar b) rfl]; omega
          · rw [(upsilonVPAlphabet V).letterDelta_ret (a := .orig b) hb]; omega
      have hneg : heightDelta (upsilonVPAlphabet V) c.right < 0 := by
        rw [hpq, heightDelta_append, heightDelta_cons, (upsilonVPAlphabet V).letterDelta_ret hret]
        have hp := hnp p fun u hu => hR_right u (by rw [hpq]; simp [hu])
        have hq := hnp q fun u hu => hR_right u (by rw [hpq]; simp [hu])
        omega
      have htot := c.wellMatched.heightDelta_eq_zero
      rw [heightDelta_append] at htot; rw [Context.delta_eq] at hd0; omega
    rcases hne_len with hposL | hposR
    · have hall_t : ∀ z ∈ listPow c.left (n + 1), ∃ a, z = .tilde a := by
        intro z hz
        have hzc : z ∈ c.left := hpow_mem c.left (n + 1) z hz
        rcases hL_left z hzc with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
        · exact ⟨a, rfl⟩
        · exact absurd ha (hno_call (.orig a) hzc)
      have hle := (hfactor_props (hL_fac (n + 1) (Nat.succ_pos n))).2.2.1 hall_t
      rw [listPow_length] at hle; nlinarith
    · have hall_b : ∀ z ∈ listPow c.right (n + 1), ∃ b, z = .bar b := by
        intro z hz
        have hzc : z ∈ c.right := hpow_mem c.right (n + 1) z hz
        rcases hR_right z hzc with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
        · exact ⟨b, rfl⟩
        · exact absurd hb (hno_ret (.orig b) hzc)
      have hle := (hfactor_props (hR_fac (n + 1) (Nat.succ_pos n))).2.2.2 hall_b
      rw [listPow_length] at hle; nlinarith
  have hexL : ∃ a, .orig a ∈ c.left ∧ V.IsCall a := by
    obtain ⟨z, hz, hzc⟩ := exists_call_of_heightDelta_pos (by rwa [← Context.delta_eq])
    rcases hL_left z hz with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
    · cases hzc
    · exact ⟨a, hz, ha⟩
  have hexR : ∃ b, .orig b ∈ c.right ∧ V.IsRet b := by
    have htot := c.wellMatched.heightDelta_eq_zero
    rw [heightDelta_append] at htot; rw [Context.delta_eq] at hd_pos
    obtain ⟨z, hz, hzr⟩ :=
      exists_ret_of_heightDelta_neg (V := upsilonVPAlphabet V) (w := c.right) (by omega)
    rcases hR_right z hz with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
    · cases hzr
    · exact ⟨b, hz, hb⟩
  exact ⟨hL_left, hexL, hR_right, hexR⟩

/-- Setwise product wrapper on `Finset M` for obtaining an idempotent power `p ≥ 1` of a pair
`{a, b}` in a finite monoid `M`. -/
@[ext]
private structure FinsetMonoidNe (M : Type*) where
  val : Finset M

private instance instMonoidFinsetNe {M : Type*} [Monoid M] [DecidableEq M] :
    Monoid (FinsetMonoidNe M) where
  one := ⟨{1}⟩
  mul A B := ⟨A.val.biUnion fun a => B.val.image (a * ·)⟩
  one_mul A := by
    apply FinsetMonoidNe.ext; ext x
    change x ∈ ({1} : Finset M).biUnion (fun a => A.val.image (a * ·)) ↔ x ∈ A.val
    simp
  mul_one A := by
    apply FinsetMonoidNe.ext; ext x
    change x ∈ A.val.biUnion (fun a => ({1} : Finset M).image (a * ·)) ↔ x ∈ A.val
    simp
  mul_assoc A B C := by
    apply FinsetMonoidNe.ext; ext x
    change x ∈ (A.val.biUnion fun a => B.val.image (a * ·)).biUnion
        (fun ab => C.val.image (ab * ·)) ↔
      x ∈ A.val.biUnion fun a => (B.val.biUnion fun b => C.val.image (b * ·)).image (a * ·)
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, mul_assoc a b c⟩

private instance instFiniteFinsetNe {M : Type*} [Finite M] : Finite (FinsetMonoidNe M) :=
  Finite.of_injective FinsetMonoidNe.val fun _ _ h => FinsetMonoidNe.ext h

private theorem mem_finsetMonoidNe_pow {α M : Type*} [Monoid M] [DecidableEq M] {V : VPAlphabet α}
    (f : Context V →* M) {Y₀ Y₁ : Context V} {k l : ℕ}
    (h0 : Y₀ ∈ contextOfLengths V k l) (h1 : Y₁ ∈ contextOfLengths V k l)
    (A : FinsetMonoidNe M) (hA : A.val = {f Y₀, f Y₁}) :
    ∀ (m : ℕ) (x : M), x ∈ (A ^ m).val →
      x ∈ f '' contextOfLengths V (m * k) (m * l) := by
  intro m
  induction m with
  | zero =>
    intro x hx
    change x ∈ ({1} : Finset M) at hx
    rw [Finset.mem_singleton] at hx
    exact ⟨1, ⟨by simp, by simp⟩, by rw [map_one, hx]⟩
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    change x ∈ (A ^ m).val.biUnion fun a => A.val.image (a * ·) at hx
    simp only [Finset.mem_biUnion, Finset.mem_image, hA, Finset.mem_insert,
      Finset.mem_singleton] at hx
    obtain ⟨a, ha, b, rfl | rfl, rfl⟩ := hx
    · obtain ⟨c, ⟨hcl, hcr⟩, rfl⟩ := ih a ha
      refine ⟨c * Y₀, ⟨by simp [hcl, h0.1, Nat.succ_mul],
        by simp [hcr, h0.2, Nat.succ_mul, add_comm]⟩, map_mul f c Y₀⟩
    · obtain ⟨c, ⟨hcl, hcr⟩, rfl⟩ := ih a ha
      refine ⟨c * Y₁, ⟨by simp [hcl, h1.1, Nat.succ_mul],
        by simp [hcr, h1.2, Nat.succ_mul, add_comm]⟩, map_mul f c Y₁⟩

/-- First half of Lemma `L intermediate N` (`longversion.tex:5711–5867`): if $L$ is a weakly
length-synchronous, quasi-aperiodic VPL and $e \in O_L$ is $\varphi_L(L)$-reachable, then $N_e$ is
quasi-aperiodic (hence quasi-counterfree). -/
theorem langNe_isQuasiAperiodicVPL {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L) (hqa : IsQuasiAperiodicVPL V L)
    {e : (syntacticExtAlgebra V L).O}
    (hreach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e) :
    IsQuasiAperiodicVPL (upsilonVPAlphabet V) (langNe V L e) := by
  classical
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (SyntacticR V L) := Fintype.ofFinite _
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  let n := extPumpingConst (SyntacticR V L)
  have hn : ∀ d : Context V, d ∈ stabCtx (syntacticHom V L) e → 0 < d.delta →
      (stairFactor d).hillsBoundedBy n :=
    fun d hd hpos => stairFactor_hills_le_of_weaklyLengthSynchronous hwls hreach hd hpos
  let ψN := (syntacticHom (upsilonVPAlphabet V) (langNe V L e)).toFunO
  let ψL := (syntacticHom V L).toFunO
  intro k l G hGsub hGgrp
  by_contra hnt
  push Not at hnt
  obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := hnt
  obtain ⟨g₀, hg₀, hmulG, hidG, hinvG⟩ := hGgrp
  have hex1 : ∃ g₁ ∈ G, g₁ ≠ g₀ := by
    by_cases h : x₁ = g₀
    · exact ⟨x₂, hx₂, fun h2 => hne12 (h.trans h2.symm)⟩
    · exact ⟨x₁, hx₁, h⟩
  obtain ⟨g₁, hg₁, hg₁_ne⟩ := hex1
  -- Every element `g ∈ G` is reachable in `langNe V L e` (else all of `G` equals the unique zero)
  have hG_reach : ∀ g ∈ G, ∀ c : Context (upsilonVPAlphabet V), ψN c = g →
      ∃ (χ : Context (upsilonVPAlphabet V)) (z : WellMatchedWord (upsilonVPAlphabet V)),
        (χ.apply (c.apply z)).val ∈ langNe V L e := by
    intro g hg c hψc
    by_contra hno
    push Not at hno
    have hzero : ∀ g' ∈ G, g' = g := by
      intro g' hg'
      obtain ⟨ginv, hginv, _, hginv_r⟩ := hinvG g hg
      obtain ⟨c', _, hψc'⟩ := hGsub hg'
      obtain ⟨c_inv, _, hψinv⟩ := hGsub hginv
      have hψ_eq : ψN (c' * c_inv * c) = g' := by
        rw [map_mul, map_mul, hψc', hψinv, hψc, mul_assoc, hginv_r, (hidG g' hg').2]
      have hno' : ∀ (χ : Context (upsilonVPAlphabet V)) (z : WellMatchedWord (upsilonVPAlphabet V)),
          (χ.apply (c'.apply z)).val ∉ langNe V L e := by
        intro χ z hz
        have hrel := contextEquiv_iff_syntacticHom_eq.mpr (hψ_eq.trans hψc'.symm) χ z
        have hz' : ((χ * (c' * c_inv * c)).apply z).val ∈ langNe V L e := hrel.mpr (by
          simpa [Context.mul_apply] using hz)
        have hrew : ((χ * (c' * c_inv * c)).apply z).val =
            ((χ * c' * c_inv).apply (c.apply z)).val := by
          simp [Context.mul_apply, mul_assoc]
        exact hno (χ * c' * c_inv) z (hrew ▸ hz')
      have hceq : contextEquiv (upsilonVPAlphabet V) (langNe V L e) c' c := by
        intro χ z
        simp only [Context.mul_apply]
        exact iff_of_false (hno' χ z) (hno χ z)
      exact hψc'.symm.trans ((contextEquiv_iff_syntacticHom_eq.mp hceq).trans hψc)
    exact hg₁_ne ((hzero g₁ hg₁).trans (hzero g₀ hg₀).symm)
  obtain ⟨c₀, ⟨hc₀l, hc₀r⟩, hψc₀⟩ := hGsub hg₀
  obtain ⟨c₁, ⟨hc₁l, hc₁r⟩, hψc₁⟩ := hGsub hg₁
  have hne_kl : 0 < k ∨ 0 < l := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hl0 : l = 0 := by omega
    have h01 : c₀ = c₁ := Context.ext
      ((List.eq_nil_of_length_eq_zero (hc₀l.trans hk0)).trans
        (List.eq_nil_of_length_eq_zero (hc₁l.trans hk0)).symm)
      ((List.eq_nil_of_length_eq_zero (hc₀r.trans hl0)).trans
        (List.eq_nil_of_length_eq_zero (hc₁r.trans hl0)).symm)
    exact hg₁_ne (by rw [← hψc₁, ← h01, hψc₀])
  -- Extract structural shape of `c₀`
  have hshape0 := reachable_pow_context_shape hn
    (by omega : 0 < c₀.left.length ∨ 0 < c₀.right.length)
    fun m hm => hG_reach (g₀ ^ m) (pow_mem_subsemigroup hmulG hg₀ m hm)
      (c₀ ^ m) (by rw [map_pow, hψc₀])
  -- Split `c₀.left = tildeWord p₀ ++ tailL₀` (starting with `.orig a₀`) and
  -- `c₀.right = headR₀ ++ barWord t₀` (ending with `.orig b₀`)
  have hsplitL0 : ∃ (p₀ : List α) (a₀ : α) (restL₀ : List (UpsilonAlpha α)),
      V.IsCall a₀ ∧ c₀.left = tildeWord p₀ ++ (.orig a₀ :: restL₀) := by
    have haux : ∀ l : List (UpsilonAlpha α),
        (∀ x ∈ l, (∃ a, x = .tilde a) ∨ (∃ a, x = .orig a ∧ V.IsCall a)) →
        (∃ a, .orig a ∈ l ∧ V.IsCall a) →
        ∃ (p : List α) (a₀ : α) (rest : List (UpsilonAlpha α)),
          V.IsCall a₀ ∧ l = tildeWord p ++ (.orig a₀ :: rest) := by
      intro l hl hex
      induction l with
      | nil => obtain ⟨_, h, _⟩ := hex; cases h
      | cons z zs ihz =>
        rcases hl z List.mem_cons_self with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
        · have hex' : ∃ a', .orig a' ∈ zs ∧ V.IsCall a' := by
            obtain ⟨a', ha'm, ha'c⟩ := hex
            rcases List.mem_cons.mp ha'm with h | h
            · cases h
            · exact ⟨a', h, ha'c⟩
          obtain ⟨p, a₀, rest, ha₀, hzs⟩ :=
            ihz (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hex'
          exact ⟨a :: p, a₀, rest, ha₀, by simp [tildeWord_eq_map, hzs]⟩
        · exact ⟨[], a, zs, ha, rfl⟩
    exact haux c₀.left hshape0.1 hshape0.2.1
  have hsplitR0 : ∃ (t₀ : List α) (b₀ : α) (restR₀ : List (UpsilonAlpha α)),
      V.IsRet b₀ ∧ c₀.right = (restR₀ ++ [.orig b₀]) ++ barWord t₀ := by
    have haux : ∀ l : List (UpsilonAlpha α),
        (∀ y ∈ l, (∃ b, y = .bar b) ∨ (∃ b, y = .orig b ∧ V.IsRet b)) →
        (∃ b, .orig b ∈ l ∧ V.IsRet b) →
        ∃ (t : List α) (b₀ : α) (rest : List (UpsilonAlpha α)),
          V.IsRet b₀ ∧ l = barWord t ++ (.orig b₀ :: rest) := by
      intro l hl hex
      induction l with
      | nil => obtain ⟨_, h, _⟩ := hex; cases h
      | cons z zs ihz =>
        rcases hl z List.mem_cons_self with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
        · have hex' : ∃ b', .orig b' ∈ zs ∧ V.IsRet b' := by
            obtain ⟨b', hb'm, hb'r⟩ := hex
            rcases List.mem_cons.mp hb'm with h | h
            · cases h
            · exact ⟨b', h, hb'r⟩
          obtain ⟨t, b₀, rest, hb₀, hzs⟩ :=
            ihz (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hex'
          exact ⟨b :: t, b₀, rest, hb₀, by simp [barWord_eq_map, hzs]⟩
        · exact ⟨[], b, zs, hb, rfl⟩
    obtain ⟨t, b₀, rest, hb₀, hrev⟩ := haux c₀.right.reverse
      (fun y hy => hshape0.2.2.1 y (List.mem_reverse.mp hy))
      (let ⟨b, hb, hbr⟩ := hshape0.2.2.2; ⟨b, List.mem_reverse.mpr hb, hbr⟩)
    refine ⟨t.reverse, b₀, rest.reverse, hb₀, ?_⟩
    have h1 := congrArg List.reverse hrev
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons, barWord_eq_map,
      List.append_assoc] at h1
    simpa [barWord_eq_map, List.append_assoc] using h1
  obtain ⟨p₀, a₀, restL₀, ha₀, hc₀L_eq⟩ := hsplitL0
  obtain ⟨t₀, b₀, restR₀, hb₀, hc₀R_eq⟩ := hsplitR0
  let tailL₀ : List (UpsilonAlpha α) := .orig a₀ :: restL₀
  let headR₀ : List (UpsilonAlpha α) := restR₀ ++ [.orig b₀]
  let P : Context (upsilonVPAlphabet V) :=
    Context.ofPair ⟨tildeWord p₀, wellMatched_tildeWord V p₀⟩
      ⟨barWord t₀, wellMatched_barWord V t₀⟩
  have hQ_wm : WellMatched (upsilonVPAlphabet V) (tailL₀ ++ headR₀) := by
    have h1 : WellMatched (upsilonVPAlphabet V)
        (tildeWord p₀ ++ (tailL₀ ++ headR₀) ++ barWord t₀) := by
      have heq : tildeWord p₀ ++ (tailL₀ ++ headR₀) ++ barWord t₀ = c₀.left ++ c₀.right := by
        rw [hc₀L_eq, hc₀R_eq]; simp [tailL₀, headR₀, List.append_assoc]
      exact heq ▸ c₀.wellMatched
    exact (wellMatched_tildeWord V p₀).of_append_left
      ((wellMatched_barWord V t₀).of_append_right h1)
  let Q : Context (upsilonVPAlphabet V) := ⟨tailL₀, headR₀, hQ_wm⟩
  have hPQ : P * Q = c₀ := Context.ext hc₀L_eq.symm hc₀R_eq.symm
  -- Extract `Y₀, Y₁ : Context V` with `colorContext Y_a = Q * c_a * P`
  have extract_Y : ∀ (ca : Context (upsilonVPAlphabet V))
      (ga : (syntacticExtAlgebra (upsilonVPAlphabet V) (langNe V L e)).O),
      ga ∈ G → ψN ca = ga → ca.left.length = k → ca.right.length = l →
      ∃ Ya : Context V, colorContext Ya = Q * ca * P ∧
        Ya.left.length = 2 * k ∧ Ya.right.length = 2 * l := by
    intro ca ga hga hψca hcal hcar
    have hψ_prod : ψN (c₀ * ca * c₀) = ga := by
      rw [map_mul, map_mul, hψc₀, hψca, (hidG ga hga).1, (hidG ga hga).2]
    obtain ⟨χ, z, hmem⟩ := hG_reach ga hga (c₀ * ca * c₀) hψ_prod
    have hne : (χ.apply ((c₀ * ca * c₀).apply z)).val ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [Context.apply_val, Context.mul_left, Context.mul_right, List.length_append,
        List.length_nil] at hlen
      omega
    rcases hmem with h0 | ⟨d, _, _, hdw⟩
    · exact absurd h0 hne
    · have heq : (((χ * P) * (Q * ca * P) * Q).apply z).val = daggerWord d := by
        have hctx : (χ * P) * (Q * ca * P) * Q = χ * (c₀ * ca * c₀) := by
          rw [← hPQ]; simp only [mul_assoc]
        rw [hctx, Context.mul_apply]; exact hdw
      have hBL : ∃ a rL, V.IsCall a ∧ (Q * ca * P).left = .orig a :: rL :=
        ⟨a₀, restL₀ ++ ca.left ++ P.left, ha₀, by simp [Q, tailL₀, List.append_assoc]⟩
      have hBR : ∃ b rR, V.IsRet b ∧ (Q * ca * P).right = rR ++ [.orig b] :=
        ⟨b₀, P.right ++ ca.right ++ restR₀, hb₀, by simp [Q, headR₀, List.append_assoc]⟩
      have hCL : ∃ a rL, V.IsCall a ∧ Q.left = .orig a :: rL := ⟨a₀, restL₀, ha₀, rfl⟩
      have hCR : ∃ b rR, V.IsRet b ∧ Q.right = rR ++ [.orig b] := ⟨b₀, restR₀, hb₀, rfl⟩
      obtain ⟨_, Ya, _, _, _, hcolY, _⟩ := daggerWord_factor_middle heq hBL hBR hCL hCR
      refine ⟨Ya, hcolY, ?_, ?_⟩
      · rw [← (colorContext_lengths Ya).1, hcolY]
        have hPQL : P.left.length + Q.left.length = k := by
          have := congrArg (fun c : Context (upsilonVPAlphabet V) => c.left.length) hPQ
          simpa [Context.mul_left, List.length_append, hc₀l] using this
        simp only [Context.mul_left, List.length_append, hcal]; omega
      · rw [← (colorContext_lengths Ya).2, hcolY]
        have hPQR : Q.right.length + P.right.length = l := by
          have := congrArg (fun c : Context (upsilonVPAlphabet V) => c.right.length) hPQ
          simpa [Context.mul_right, List.length_append, hc₀r] using this
        simp only [Context.mul_right, List.length_append, hcar]; omega
  obtain ⟨Y₀, hcolY₀, hY₀l, hY₀r⟩ := extract_Y c₀ g₀ hg₀ hψc₀ hc₀l hc₀r
  obtain ⟨Y₁, hcolY₁, hY₁l, hY₁r⟩ := extract_Y c₁ g₁ hg₁ hψc₁ hc₁l hc₁r
  -- Find `p ≥ 1` such that `{ψL Y₀, ψL Y₁}^p = {ψL Y₀, ψL Y₁}^(2*p)`
  let A : FinsetMonoidNe (syntacticExtAlgebra V L).O := ⟨{ψL Y₀, ψL Y₁}⟩
  let p := monoidOmega (FinsetMonoidNe (syntacticExtAlgebra V L).O)
  have hp_pos : 0 < p := monoidOmega_pos _
  have hA_idem : A ^ p * A ^ p = A ^ p := pow_monoidOmega_mul_self A
  have hA_pow : ∀ i : ℕ, 0 < i → A ^ (i * p) = A ^ p := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ihi =>
      cases i with
      | zero => simp
      | succ i => rw [Nat.succ_mul, pow_add, ihi (Nat.succ_pos i), hA_idem]
  -- Define `Y := Y₀^(p - 1) * Y₁` and `Z := (c₀ * c₀)^(p - 1) * (c₀ * c₁)`
  let Y : Context V := Y₀ ^ (p - 1) * Y₁
  let Z : Context (upsilonVPAlphabet V) := (c₀ * c₀) ^ (p - 1) * (c₀ * c₁)
  have hZP : Z * P = P * colorContext Y := by
    have hstep0 : ∀ m : ℕ, (c₀ * c₀) ^ m * P = P * colorContext (Y₀ ^ m) := by
      intro m
      induction m with
      | zero => simp [colorContext_one]
      | succ m ihm =>
        rw [pow_succ', mul_assoc, ihm, ← mul_assoc]
        have h1 : c₀ * c₀ * P = P * colorContext Y₀ := by
          rw [hcolY₀, ← hPQ]; simp only [mul_assoc]
        rw [h1, mul_assoc, ← colorContext_mul, ← pow_succ']
    have hstep1 : c₀ * c₁ * P = P * colorContext Y₁ := by
      rw [hcolY₁, ← hPQ]; simp only [mul_assoc]
    calc Z * P = (c₀ * c₀) ^ (p - 1) * (c₀ * c₁ * P) := by simp only [Z, mul_assoc]
      _ = (c₀ * c₀) ^ (p - 1) * P * colorContext Y₁ := by rw [hstep1, mul_assoc]
      _ = P * colorContext (Y₀ ^ (p - 1)) * colorContext Y₁ := by rw [hstep0]
      _ = P * colorContext Y := by rw [mul_assoc, ← colorContext_mul]
  have hZ_pow : ∀ i : ℕ, Z ^ i * c₀ = P * colorContext (Y ^ i) * Q := by
    intro i
    induction i with
    | zero => simp [colorContext_one, hPQ]
    | succ i ihi =>
      calc Z ^ (i + 1) * c₀ = Z * (Z ^ i * c₀) := by rw [pow_succ', mul_assoc]
        _ = Z * (P * colorContext (Y ^ i) * Q) := by rw [ihi]
        _ = (Z * P) * colorContext (Y ^ i) * Q := by simp only [mul_assoc]
        _ = P * (colorContext Y * colorContext (Y ^ i)) * Q := by rw [hZP]; simp only [mul_assoc]
        _ = P * colorContext (Y ^ (i + 1)) * Q := by rw [← colorContext_mul, ← pow_succ']
  have hψZ : ψN Z = g₁ := by
    have hg0_pow : ∀ m : ℕ, (g₀ * g₀) ^ m = g₀ ∨ m = 0 := by
      intro m
      cases m with
      | zero => exact Or.inr rfl
      | succ m =>
        left
        induction m with
        | zero => simpa using (hidG g₀ hg₀).1
        | succ m ihm => rw [pow_succ, ihm, (hidG g₀ hg₀).1, (hidG g₀ hg₀).1]
    dsimp only [Z]
    rw [map_mul, map_pow, map_mul, map_mul, hψc₀, hψc₁, (hidG g₁ hg₁).1]
    rcases hg0_pow (p - 1) with h | h
    · rw [h, (hidG g₁ hg₁).1]
    · rw [h, pow_zero, one_mul]
  have hψY_mem : ∀ i : ℕ, 0 < i →
      ψL Y ^ i ∈ ψL '' contextOfLengths V (p * (2 * k)) (p * (2 * l)) := by
    intro i hi
    have hY_in_Ap : ψL Y ∈ (A ^ p).val := by
      have hY0_in : ∀ m : ℕ, ψL Y₀ ^ m ∈ (A ^ m).val := by
        intro m
        induction m with
        | zero =>
          rw [pow_zero, pow_zero]
          change (1 : (syntacticExtAlgebra V L).O) ∈ ({1} : Finset _); simp
        | succ m ihm =>
          rw [pow_succ, pow_succ]
          change ψL Y₀ ^ m * ψL Y₀ ∈ (A ^ m).val.biUnion fun a => A.val.image (a * ·)
          simp only [Finset.mem_biUnion, Finset.mem_image]
          exact ⟨ψL Y₀ ^ m, ihm, ψL Y₀, by simp [A], rfl⟩
      have hp_eq : p = (p - 1) + 1 := by omega
      rw [hp_eq, pow_succ]
      change ψL (Y₀ ^ (p - 1) * Y₁) ∈ (A ^ (p - 1)).val.biUnion fun a => A.val.image (a * ·)
      simp only [Finset.mem_biUnion, Finset.mem_image, map_mul, map_pow]
      exact ⟨ψL Y₀ ^ (p - 1), hY0_in (p - 1), ψL Y₁, by simp [A], rfl⟩
    have hYi_in : ψL Y ^ i ∈ (A ^ (i * p)).val := by
      clear hi
      induction i with
      | zero =>
        rw [zero_mul, pow_zero, pow_zero]
        change (1 : (syntacticExtAlgebra V L).O) ∈ ({1} : Finset _); simp
      | succ i ihi =>
        rw [Nat.succ_mul, pow_add, pow_succ]
        change ψL Y ^ i * ψL Y ∈ (A ^ (i * p)).val.biUnion fun a => (A ^ p).val.image (a * ·)
        simp only [Finset.mem_biUnion, Finset.mem_image]
        exact ⟨ψL Y ^ i, ihi, ψL Y, hY_in_Ap, rfl⟩
    rw [hA_pow i hi] at hYi_in
    exact mem_finsetMonoidNe_pow ψL ⟨hY₀l, hY₀r⟩ ⟨hY₁l, hY₁r⟩ A rfl p _ hYi_in
  -- Show `ψL Y ^ i ≠ ψL Y ^ (i + 1)` for all `i ≥ 1`
  have hY_pos : 0 < Y.delta := by
    have hY₁_pos : 0 < Y₁.delta := by
      rw [← colorContext_delta, hcolY₁, Context.delta_mul, Context.delta_mul]
      have hQd : 0 < Q.delta := by
        rw [Context.delta_eq]
        have h1 : heightDelta (upsilonVPAlphabet V) (tildeWord p₀) = 0 :=
          (wellMatched_tildeWord V p₀).heightDelta_eq_zero
        have hc0d : 0 < c₀.delta := by
          obtain ⟨a, ha_m, ha_c⟩ := hshape0.2.1
          rw [Context.delta_eq]
          obtain ⟨u₁, u₂, hu⟩ := List.append_of_mem ha_m
          have hnn : ∀ l : List (UpsilonAlpha α),
              (∀ x ∈ l, (∃ a, x = .tilde a) ∨ (∃ a, x = .orig a ∧ V.IsCall a)) →
              0 ≤ heightDelta (upsilonVPAlphabet V) l := by
            intro l hl
            induction l with
            | nil => exact WellMatched.nil.heightDelta_eq_zero.ge
            | cons x xs ihx =>
              rw [heightDelta_cons]
              have hxs := ihx fun w hw => hl w (List.mem_cons_of_mem _ hw)
              rcases hl x List.mem_cons_self with ⟨a', rfl⟩ | ⟨a', rfl, ha'⟩
              · rw [(upsilonVPAlphabet V).letterDelta_int (a := .tilde a') rfl]; omega
              · rw [(upsilonVPAlphabet V).letterDelta_call (a := .orig a') ha']; omega
          rw [hu, heightDelta_append, heightDelta_cons,
            (upsilonVPAlphabet V).letterDelta_call (a := .orig a) ha_c]
          have h1' := hnn u₁ fun w hw => hshape0.1 w (by rw [hu]; simp [hw])
          have h2' := hnn u₂ fun w hw => hshape0.1 w (by rw [hu]; simp [hw])
          omega
        have htot := congrArg Context.delta hPQ
        rw [Context.delta_mul, Context.delta_eq] at htot
        simp only [P, Context.ofPair_left] at htot
        rw [h1] at htot
        rw [← Context.delta_eq]; omega
      have hcd1 := c₁.delta_nonneg
      have hPd := P.delta_nonneg
      omega
    rw [Context.delta_mul, context_pow_delta]
    have hY0 := Y₀.delta_nonneg
    nlinarith
  have hY_start_end : ∀ i : ℕ, 0 < i →
      (∃ a rL, V.IsCall a ∧ (colorContext (Y ^ i)).left = .orig a :: rL) ∧
      (∃ b rR, V.IsRet b ∧ (colorContext (Y ^ i)).right = rR ++ [.orig b]) := by
    have hcolY_start : ∃ a rL, V.IsCall a ∧ (colorContext Y).left = .orig a :: rL := by
      cases hp1 : p - 1 with
      | zero =>
        have hYeq : Y = Y₁ := by simp [Y, hp1]
        rw [hYeq, hcolY₁]
        exact ⟨a₀, restL₀ ++ c₁.left ++ P.left, ha₀, by simp [Q, tailL₀, List.append_assoc]⟩
      | succ m =>
        have hYeq : colorContext Y = colorContext Y₀ * colorContext (Y₀ ^ m * Y₁) := by
          simp only [Y, hp1, pow_succ', mul_assoc, colorContext_mul]
        rw [hYeq, hcolY₀]
        exact ⟨a₀, restL₀ ++ c₀.left ++ P.left ++ (colorContext (Y₀ ^ m * Y₁)).left, ha₀,
          by simp [Q, tailL₀, List.append_assoc]⟩
    have hcolY_end : ∃ b rR, V.IsRet b ∧ (colorContext Y).right = rR ++ [.orig b] := by
      cases hp1 : p - 1 with
      | zero =>
        have hYeq : Y = Y₁ := by simp [Y, hp1]
        rw [hYeq, hcolY₁]
        exact ⟨b₀, P.right ++ c₁.right ++ restR₀, hb₀, by simp [Q, headR₀, List.append_assoc]⟩
      | succ m =>
        have hYeq : colorContext Y = colorContext Y₀ * colorContext (Y₀ ^ m * Y₁) := by
          simp only [Y, hp1, pow_succ', mul_assoc, colorContext_mul]
        rw [hYeq, hcolY₀]
        exact ⟨b₀, (colorContext (Y₀ ^ m * Y₁)).right ++ P.right ++ c₀.right ++ restR₀, hb₀,
          by simp [Q, headR₀, List.append_assoc]⟩
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [pow_succ', colorContext_mul]
      obtain ⟨a, rL, ha, hL⟩ := hcolY_start
      obtain ⟨b, rR, hb, hR⟩ := hcolY_end
      exact ⟨⟨a, rL ++ (colorContext (Y ^ i)).left, ha, by simp [Context.mul_left, hL]⟩,
        ⟨b, (colorContext (Y ^ i)).right ++ rR, hb,
          by simp [Context.mul_right, hR, List.append_assoc]⟩⟩
  have hY_pow_ne : ∀ i : ℕ, 0 < i → ψL Y ^ i ≠ ψL Y ^ (i + 1) := by
    intro i hi hEq
    -- In `G`, `g₁ ^ i ≠ g₁ ^ (i + 1)`
    have hg_ne : ψN (Z ^ i * c₀) ≠ ψN (Z ^ (i + 1) * c₀) := by
      rw [map_mul, map_mul, map_pow, map_pow, hψZ, hψc₀]
      intro hsame
      have hgi : g₁ ^ i ∈ G := pow_mem_subsemigroup hmulG hg₁ i hi
      have hgi1 : g₁ ^ (i + 1) ∈ G := pow_mem_subsemigroup hmulG hg₁ (i + 1) (Nat.succ_pos i)
      rw [(hidG _ hgi).2, (hidG _ hgi1).2] at hsame
      obtain ⟨ginv, hginv, _, hginv_r⟩ := hinvG (g₁ ^ i) hgi
      have h1 := congrArg (ginv * ·) hsame
      rw [hginv_r, pow_succ, ← mul_assoc, hginv_r, (hidG g₁ hg₁).1] at h1
      exact hg₁_ne h1.symm
    have hnot_eq : ¬ contextEquiv (upsilonVPAlphabet V) (langNe V L e)
        (Z ^ i * c₀) (Z ^ (i + 1) * c₀) :=
      fun hc => hg_ne (contextEquiv_iff_syntacticHom_eq.mp hc)
    rw [contextEquiv_iff] at hnot_eq
    push Not at hnot_eq
    obtain ⟨χ, z, hdiff⟩ := hnot_eq
    have hstep_transfer : ∀ {a b : ℕ}, 0 < a → 0 < b → ψL Y ^ a = ψL Y ^ b →
        ((χ * (Z ^ a * c₀)).apply z).val ∈ langNe V L e →
        ((χ * (Z ^ b * c₀)).apply z).val ∈ langNe V L e := by
      intro a b ha_pos hb_pos hψab hmem
      have hne_nil : ((χ * (Z ^ a * c₀)).apply z).val ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        simp only [Context.apply_val, Context.mul_left, Context.mul_right, List.length_append,
          List.length_nil] at hlen
        omega
      rcases hmem with h0 | ⟨d, _, hd_stab, hdw⟩
      · exact absurd h0 hne_nil
      · have heq : (((χ * P) * colorContext (Y ^ a) * Q).apply z).val = daggerWord d := by
          rw [hZ_pow a] at hdw
          simpa [mul_assoc] using hdw
        obtain ⟨hBL, hBR⟩ := hY_start_end a ha_pos
        obtain ⟨dA, dB, dC, rfl, hcA, hcB, hdagC⟩ := daggerWord_factor_middle heq hBL hBR
          ⟨a₀, restL₀, ha₀, rfl⟩ ⟨b₀, restR₀, hb₀, rfl⟩
        have hdB_eq : dB = Y ^ a := colorContext_injective hcB
        subst hdB_eq
        let d' : Context V := dA * Y ^ b * dC
        have hd'_pos : 0 < d'.delta := by
          rw [Context.delta_mul, Context.delta_mul, context_pow_delta]
          have h1 := dA.delta_nonneg; have h2 := dC.delta_nonneg
          have hbz : (0 : ℤ) < b := by exact_mod_cast hb_pos
          nlinarith
        have hd'_stab : e * ψL d' = e := by
          change e * (ψL (dA * Y ^ b * dC)) = e
          simp only [map_mul, map_pow]
          rw [← hψab]
          simpa [map_mul, map_pow] using hd_stab
        refine Or.inr ⟨d', hd'_pos, hd'_stab, ?_⟩
        rw [hZ_pow b]
        have hcol_d' : daggerWord d' =
            (((χ * P) * colorContext (Y ^ b)).apply
              ⟨daggerWord dC, daggerWord_wellMatched dC⟩).val := by
          simp [d', daggerWord_eq, colorContext_mul, hcA, Context.apply_val, Context.mul_left,
            Context.mul_right, List.append_assoc]
        rw [hcol_d']
        simp only [Context.apply_val, Context.mul_left, Context.mul_right, List.append_assoc,
          hdagC]
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hstep_transfer hi (Nat.succ_pos i) hEq h1)
    · exact h1 (hstep_transfer (Nat.succ_pos i) hi hEq.symm h2)
  -- Now `{ψL Y ^ i | i ≥ 1}` lives in `ψL '' contextOfLengths V (p*(2*k)) (p*(2*l))` and is
  -- non-aperiodic, yielding a non-trivial group contradicting `hqa`!
  let a := ψL Y
  let ω := monoidOmega (syntacticExtAlgebra V L).O
  have hω_pos : 0 < ω := monoidOmega_pos _
  have hω_idem : a ^ ω * a ^ ω = a ^ ω := pow_monoidOmega_mul_self a
  have hex_t : ∃ t : ℕ, 0 < t ∧ a ^ (ω + t) = a ^ ω := ⟨ω, hω_pos, by rw [pow_add, hω_idem]⟩
  let t := Nat.find hex_t
  have ht_pos : 0 < t := (Nat.find_spec hex_t).1
  have ht_eq : a ^ (ω + t) = a ^ ω := (Nat.find_spec hex_t).2
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    rw [ht1] at ht_eq
    exact hY_pow_ne ω hω_pos ht_eq.symm
  let H : Set (syntacticExtAlgebra V L).O := { x | ∃ i < t, x = a ^ (ω + i) }
  have hpow_mod : ∀ m : ℕ, a ^ (ω + m) = a ^ (ω + m % t) := by
    intro m
    have hdiv : ∀ q : ℕ, a ^ (ω + q * t + m % t) = a ^ (ω + m % t) := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        calc a ^ (ω + (q + 1) * t + m % t) = a ^ (ω + t) * a ^ (q * t + m % t) := by
              rw [← pow_add]; congr 1; ring
          _ = a ^ ω * a ^ (q * t + m % t) := by rw [ht_eq]
          _ = a ^ (ω + q * t + m % t) := by rw [← pow_add]; congr 1; ring
          _ = a ^ (ω + m % t) := ihq
    have hm := (Nat.div_add_mod m t).symm
    calc a ^ (ω + m) = a ^ (ω + m / t * t + m % t) := by congr 1; rw [Nat.mul_comm]; omega
      _ = a ^ (ω + m % t) := hdiv (m / t)
  have hHgrp : IsGroupSubset H := by
    refine ⟨a ^ ω, ⟨0, ht_pos, by simp⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
      refine ⟨(i + j) % t, Nat.mod_lt _ ht_pos, ?_⟩
      calc a ^ (ω + i) * a ^ (ω + j) = (a ^ ω * a ^ ω) * a ^ (i + j) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        _ = a ^ (ω + (i + j)) := by rw [hω_idem, ← pow_add]
        _ = a ^ (ω + (i + j) % t) := hpow_mod (i + j)
    · rintro _ ⟨i, _, rfl⟩
      constructor
      · rw [← pow_add, show ω + (ω + i) = (ω + ω) + i by omega, pow_add, pow_add, hω_idem,
          ← pow_add]
      · rw [← pow_add, show (ω + i) + ω = (ω + ω) + i by omega, pow_add, pow_add, hω_idem,
          ← pow_add]
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨a ^ (ω + (t - i) % t), ⟨(t - i) % t, Nat.mod_lt _ ht_pos, rfl⟩, ?_, ?_⟩
      · have hmod0 : (i + (t - i) % t) % t = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_sub_of_le (le_of_lt hi), Nat.mod_self]
        rw [← pow_add, show (ω + i) + (ω + (t - i) % t) = (ω + ω) + (i + (t - i) % t) by omega,
          pow_add, pow_add, hω_idem, ← pow_add, hpow_mod, hmod0, add_zero]
      · have hmod0 : ((t - i) % t + i) % t = 0 := by
          rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_sub_of_le (le_of_lt hi), Nat.mod_self]
        rw [← pow_add, show (ω + (t - i) % t) + (ω + i) = (ω + ω) + ((t - i) % t + i) by omega,
          pow_add, pow_add, hω_idem, ← pow_add, hpow_mod, hmod0, add_zero]
  have hHsub : H ⊆ ψL '' contextOfLengths V (p * (2 * k)) (p * (2 * l)) := by
    rintro _ ⟨i, _, rfl⟩
    exact hψY_mem (ω + i) (by omega)
  have htriv := hqa (p * (2 * k)) (p * (2 * l)) H hHsub hHgrp
  have heq01 := htriv ⟨0, ht_pos, rfl⟩ ⟨1, by omega, rfl⟩
  exact hY_pow_ne ω hω_pos (by simpa [a] using heq01)

/-- **Lemma `L intermediate N`** (`longversion.tex:5704`): for every $e \in \mathcal{Z}$ of a
weakly length-synchronous, quasi-aperiodic VPL $L$, presented via any finite computable copy
`(E, f, Fb)` isomorphic to the syntactic $\mathrm{Ext}$-algebra of $L$ (such as
`computedSyntacticExtAlgebra A`), the colored language $N_e$ is an intermediate VPL witnessed by
the computable vertically visibly pushdown grammar `computeVVPG f e (extPumpingConst R)`. -/
theorem lemma_intermediate_N {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] {V : VPAlphabet α} {L : Language α}
    {E : ExtAlgebra R} [FinEnum E.O] [DecidableEq E.O]
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L) (hqa : IsQuasiAperiodicVPL V L)
    (f : FreeExtHom V E) (Fb : R → Bool)
    (iso : ExtAlgHom E (syntacticExtAlgebra V L))
    (_hisoR : Function.Bijective iso.toFunR) (hisoO : Function.Bijective iso.toFunO)
    (hcomp : f.compExt iso = syntacticHom V L)
    (hFb : ∀ x : R, Fb x = true ↔ iso.toFunR x ∈ syntacticAccept V L)
    {e : E.O} (he_reach : IsReachableO E { r | Fb r = true } e)
    (he_not_ls : ¬ IsLengthSynchronousSet (stabCtx f e)) :
    let n := extPumpingConst R
    let G := computeVVPG f e n
    IntermediateVPL (upsilonVPAlphabet V) (langNeHom f e) ∧
    G.language = langNeHom f e ∧
    IsWeaklyLengthSynchronousSet G.contexts ∧
    ¬ IsLengthSynchronousSet G.contexts := by
  classical
  have hstab_eq : ∀ c : Context V, e * f.toFunO c = e ↔
      iso.toFunO e * (syntacticHom V L).toFunO c = iso.toFunO e := by
    intro c
    have hc : (syntacticHom V L).toFunO c = iso.toFunO (f.toFunO c) := by
      rw [← hcomp]; rfl
    rw [hc, ← map_mul]
    exact ⟨fun h => congrArg iso.toFunO h, fun h => hisoO.1 h⟩
  have hNe_eq : langNeHom f e = langNe V L (iso.toFunO e) := by
    ext w
    change (w = [] ∨ ∃ c : Context V, 0 < c.delta ∧ e * f.toFunO c = e ∧ w = daggerWord c) ↔
      (w = [] ∨ ∃ c : Context V, 0 < c.delta ∧
        iso.toFunO e * (syntacticHom V L).toFunO c = iso.toFunO e ∧ w = daggerWord c)
    simp only [hstab_eq]
  have hreach_syn :
      IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) (iso.toFunO e) := by
    obtain ⟨r, c_out, hact⟩ := he_reach
    refine ⟨iso.toFunR r, iso.toFunO c_out, ?_⟩
    rw [iso.map_apply, iso.map_apply]
    exact (hFb _).mp hact
  have hwls_f : IsWeaklyLengthSynchronousHom f { r | Fb r = true } := by
    intro e' he'_reach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    have he'_syn :
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) (iso.toFunO e') := by
      obtain ⟨r, c_out, hact⟩ := he'_reach
      refine ⟨iso.toFunR r, iso.toFunO c_out, ?_⟩
      rw [iso.map_apply, iso.map_apply]
      exact (hFb _).mp hact
    have hidem_syn : iso.toFunO e' * iso.toFunO e' = iso.toFunO e' := by rw [← map_mul, hidem]
    have hc₁' : (syntacticHom V L).toFunO c₁ = iso.toFunO e' := by
      rw [← hcomp]; exact congrArg iso.toFunO hc₁
    have hc₂' : (syntacticHom V L).toFunO c₂ = iso.toFunO e' := by
      rw [← hcomp]; exact congrArg iso.toFunO hc₂
    exact hwls (iso.toFunO e') he'_syn hidem_syn c₁ hc₁' c₂ hc₂' hd₁ hd₂
  have hn : ∀ c : Context V, c ∈ stabCtx f e → 0 < c.delta →
      (stairFactor c).hillsBoundedBy (extPumpingConst R) :=
    fun c hc hd => stairFactor_hills_le_of_weaklyLengthSynchronous hwls_f he_reach hc hd
  have hG_lang := computeVVPG_language f e (extPumpingConst R) hn
  have hstab_wls := (isWeaklyLengthSynchronousHom_iff_stabCtx f { r | Fb r = true }).mp
    hwls_f e he_reach
  obtain ⟨hG_wls, hG_not_ls⟩ := computeVVPG_contexts_wls_not_ls f e (extPumpingConst R) hn
  have hNe_vpl : IsVPL (upsilonVPAlphabet V) (langNeHom f e) :=
    isVPL_langNeHom f e (extPumpingConst R) hn
  have hNe_qa : IsQuasiAperiodicVPL (upsilonVPAlphabet V) (langNeHom f e) := by
    rw [hNe_eq]
    exact langNe_isQuasiAperiodicVPL hvpl hwls hqa hreach_syn
  have hNe_qcf : QuasiCounterfree (upsilonVPAlphabet V) (langNeHom f e) :=
    (quasiCounterfree_iff_isQuasiAperiodicVPL hNe_vpl).mpr hNe_qa
  exact ⟨⟨hNe_vpl, hNe_qcf, computeVVPG f e (extPumpingConst R), hG_lang, hG_wls hstab_wls,
      hG_not_ls he_not_ls⟩,
    hG_lang, hG_wls hstab_wls, hG_not_ls he_not_ls⟩

end Papers.arxiv_2302_13116
