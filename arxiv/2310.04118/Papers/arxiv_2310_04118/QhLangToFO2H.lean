module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.SimpleLangToFO2

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Translation from `qh-MATLANG` to `h-FO^∧_2`

This module formalizes the `qh-MATLANG` to `h-FO^∧_2` expression translation of Section 5.2 and
Appendix A.4 of `arXiv:2310.04118`:
- `MatlangExpr.IsQh.isDiagonal_iff_hasDiagFactor`: syntactic diagonal characterization for
  `qh-MATLANG`.
- `qhLang_to_foTwoH_typed`: typed translation from ANY `qh-MATLANG` expression (including scalar
  multiplication `×`) to a hierarchical conjunction of `simple-FO^∧_2` formulas matching `(α, β)`
  and diagonality.
- `prop_from_qhLang_to_foTwoH` (`prop:from-qhLang-to-foTwoH`): unconditional simulation of every
  `qh-MATLANG` expression by an `h-FO^∧_2` formula over every nontrivial `CommSemiring K`.
-/

namespace Papers.arxiv_2310_04118

public section

section QhLangToFO2H

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Helper: every `qh-MATLANG` expression `e` is semantically equivalent to a simplified
`fc-MATLANG` expression `e'` of the same type and with the exact same `hasDiagFactor` flag. -/
private theorem qh_equiv_simpFc_same_diag {e : MatlangExpr M S} {t : MatType S}
    (hqh : e.IsQh Sch) (ht : e.HasType Sch t) :
    ∃ e' : MatlangExpr M S, e'.IsSimpFc Sch ∧ e'.HasType Sch t ∧
      e'.hasDiagFactor = e.hasDiagFactor ∧
      ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
        e'.evalEntry I i j = e.evalEntry I i j := by
  cases hqh with
  | simple hs => exact ⟨e, hs.toSimpFc, ht, rfl, fun _ _ _ _ _ => rfl⟩
  | colExpand h₁ h₂ hα =>
    exact ⟨_, .hadamard h₁.toSimpFc (.mul_ones_trans h₂.toSimpFc hα), ht, rfl,
      fun _ _ _ _ _ => rfl⟩
  | rowExpand h₁ h₂ hα =>
    cases ht with | hadamard htm ht₂ =>
    cases htm with | mul hto ht₁ =>
    cases hto
    refine ⟨.hadamard (.trans (.mul (.trans _) (.trans (.ones _)))) _,
      .hadamard (.trans (.mul_ones_trans (.trans h₁.toSimpFc) hα)) h₂.toSimpFc,
      .hadamard (.trans (.mul (.trans ht₁) (.trans (.ones hα)))) ht₂, rfl,
      fun K _ I i j => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_hadamard,
      evalEntry_trans_mul_ones_trans_col (.trans ht₁) hα, evalEntry_ones_mul_row ht₁ hα,
      MatlangExpr.evalEntry_trans]
  | bothExpand h₁ h₂ hα hβ =>
    cases ht with | hadamard htm₁ htm₂ =>
    cases htm₁ with | mul hto₁ ht₁ =>
    cases hto₁
    cases htm₂ with | mul ht₂ hto₂ =>
    cases hto₂ with | trans hto₂' =>
    cases hto₂'
    refine ⟨.hadamard (.trans (.mul (.trans _) (.trans (.ones _)))) (.mul _ (.trans (.ones _))),
      .hadamard (.trans (.mul_ones_trans (.trans h₁.toSimpFc) hα))
        (.mul_ones_trans h₂.toSimpFc hβ),
      .hadamard (.trans (.mul (.trans ht₁) (.trans (.ones hα))))
        (.mul ht₂ (.trans (.ones hβ))), rfl,
      fun K _ I i j => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_hadamard,
      evalEntry_trans_mul_ones_trans_col (.trans ht₁) hα, evalEntry_ones_mul_row ht₁ hα,
      MatlangExpr.evalEntry_trans]

/-- Syntactic diagonal characterization for `qh-MATLANG`: over every nontrivial commutative
semiring `K`, a well-typed `qh-MATLANG` expression `e` is diagonal iff `e.hasDiagFactor = true`. -/
public theorem MatlangExpr.IsQh.isDiagonal_iff_hasDiagFactor {K : Type} [CommSemiring K]
    [Nontrivial K] {e : MatlangExpr M S} {t : MatType S}
    (hqh : e.IsQh Sch) (ht : e.HasType Sch t) :
    e.IsDiagonal K Sch ↔ e.hasDiagFactor = true := by
  rcases qh_equiv_simpFc_same_diag hqh ht with ⟨e', hs', ht', hdiag, heq⟩
  rw [← hdiag, ← MatlangExpr.isDiagonal_iff_hasDiagFactor (K := K) hs' ht']
  constructor
  · rintro ⟨α, hα, htα, h0⟩
    have hteq := ht.unique htα
    exact ⟨α, hα, hteq ▸ ht', fun I i j hij => by rw [heq K I i j]; exact h0 I i j hij⟩
  · rintro ⟨α, hα, htα, h0⟩
    have hteq := ht'.unique htα
    exact ⟨α, hα, hteq ▸ ht, fun I i j hij => by rw [← heq K I i j]; exact h0 I i j hij⟩

/-- Off-diagonal entries of a well-typed `qh-MATLANG` expression with `hasDiagFactor = true`
vanish over every `CommSemiring K`. -/
public theorem MatlangExpr.IsQh.evalEntry_eq_zero_of_ne
    {K : Type} [CommSemiring K] {e : MatlangExpr M S} {t : MatType S}
    (hqh : e.IsQh Sch) (ht : e.HasType Sch t) (hd : e.hasDiagFactor = true)
    (I : MatInstance K Sch) {i j : ℕ+} (hne : i ≠ j) :
    e.evalEntry I i j = 0 := by
  rcases qh_equiv_simpFc_same_diag hqh ht with ⟨e', hs', ht', hdiag, heq⟩
  rw [← heq K I i j]
  exact evalEntry_eq_zero_of_ne_of_hasDiagFactor hs' ht' (hdiag.trans hd) I hne

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: check `IsHierFO2` for a nonempty list `fs` of `simple-FO^∧_2` formulas whose `allVars`
are subsets of `{x, y}` and which satisfies the hierarchical condition on `{x, y}`. -/
public theorem isHierFO2_of_list {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    {x y : Var} (hxy : x ≠ y)
    (hsimp : ∀ f ∈ fs, f.IsSimpleFO2)
    (hall : ∀ f ∈ fs, f.allVars ⊆ {x, y})
    (hhier : (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
      (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
      (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars))) :
    (FOFormula.bigAnd fs).IsHierFO2 := by
  have hall_big : (FOFormula.bigAnd fs).allVars ⊆ {x, y} := fun w hw => by
    rcases (FOFormula.mem_bigAnd_allVars hne).mp hw with ⟨f, hf, hwf⟩
    exact hall f hf hwf
  refine ⟨fs, hne, rfl, hsimp, (Finset.card_le_card hall_big).trans (Finset.card_pair hxy).le, ?_⟩
  intro a b ha hb
  have ha' : a ∈ ({x, y} : Finset Var) := hall_big (FOFormula.freeVars_subset_allVars _ ha)
  have hb' : b ∈ ({x, y} : Finset Var) := hall_big (FOFormula.freeVars_subset_allVars _ hb)
  rcases Finset.mem_insert.mp ha' with hax | ha''
  · rw [hax]
    rcases Finset.mem_insert.mp hb' with hbx | hb''
    · rw [hbx]; exact Or.inl fun _ _ h => h
    · rw [Finset.mem_singleton.mp hb'']; exact hhier
  · rw [Finset.mem_singleton.mp ha'']
    rcases Finset.mem_insert.mp hb' with hbx | hb''
    · rw [hbx]
      rcases hhier with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr fun f hf ⟨hy, hx⟩ => h3 f hf ⟨hx, hy⟩)
    · rw [Finset.mem_singleton.mp hb'']; exact Or.inl fun _ _ h => h

/-- Helper: evaluate a list `fs₀` of closed formulas at any valuation `ν` equals its product at
`fun _ => 1`. -/
private theorem closed_list_eval_congr {K : Type*} [CommSemiring K] (db : Database K Voc)
    {fs₀ : List (FOFormula arity C)} (h0 : ∀ f ∈ fs₀, f.freeVars = ∅) (ν : Var → ℕ+) :
    (fs₀.map (fun f => f.eval db ν)).prod =
      (fs₀.map (fun f => f.eval db (fun _ => 1))).prod := by
  congr 1
  refine List.map_congr_left fun f hf => FOFormula.eval_congr db fun w hw => ?_
  rw [h0 f hf] at hw; exact absurd hw (Finset.notMem_empty w)

/-- Typed hierarchical translation from ANY `qh-MATLANG` expression `e : (α, β)` (including scalar
multiplication `×`) to a nonempty list `fs` of `simple-FO^∧_2` formulas whose conjunction
`FOFormula.bigAnd fs` is `IsHierFO2`, `OverVoc Voc`, `allVars ⊆ {x, y}`, and matches the exact
free-variable signature of `(α, β)` and diagonality over every `CommSemiring K`. -/
public theorem qhLang_to_foTwoH_typed (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e : MatlangExpr M S} {α β : SizeSym S}
    (hqh : e.IsQh Sch) (ht : e.HasType Sch (α, β)) :
    ∃ fs : List (FOFormula arity C), fs ≠ [] ∧
      (∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y}) ∧
      ((∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
        (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
        (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars))) ∧
      (α = .one ∧ β = .one →
        (FOFormula.bigAnd fs).freeVars = ∅ ∧
        ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch),
          e.evalEntry I 1 1 = (FOFormula.bigAnd fs).eval (enc.toDatabase I) (fun _ => 1)) ∧
      (α ≠ .one ∧ β = .one →
        (FOFormula.bigAnd fs).freeVars = {x} ∧
        ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
          e.evalEntry I i 1 = (FOFormula.bigAnd fs).eval (enc.toDatabase I) (fun _ => i)) ∧
      (α = .one ∧ β ≠ .one →
        (FOFormula.bigAnd fs).freeVars = {y} ∧
        ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (j : ℕ+),
          e.evalEntry I 1 j = (FOFormula.bigAnd fs).eval (enc.toDatabase I) (fun _ => j)) ∧
      (α ≠ .one ∧ β ≠ .one ∧ e.hasDiagFactor = true →
        (FOFormula.bigAnd fs).freeVars = {x} ∧
        ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
          e.evalEntry I i i = (FOFormula.bigAnd fs).eval (enc.toDatabase I) (fun _ => i)) ∧
      (α ≠ .one ∧ β ≠ .one ∧ e.hasDiagFactor = false →
        (FOFormula.bigAnd fs).freeVars = {x, y} ∧
        ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
          e.evalEntry I i j =
            (FOFormula.bigAnd fs).eval (enc.toDatabase I) (Function.update (fun _ => j) x i)) := by
  have hbig_fv_cons : ∀ (fs₀ : List (FOFormula arity C)) (φ : FOFormula arity C),
      (∀ f ∈ fs₀, f.freeVars = ∅) → (FOFormula.bigAnd (fs₀ ++ [φ])).freeVars = φ.freeVars := by
    intro fs₀ φ h0
    ext w; rw [FOFormula.mem_bigAnd_freeVars (by simp)]
    constructor
    · rintro ⟨f, hf, hwf⟩
      rcases List.mem_append.mp hf with hf₀ | hfφ
      · rw [h0 f hf₀] at hwf; exact absurd hwf (Finset.notMem_empty w)
      · exact (List.mem_singleton.mp hfφ) ▸ hwf
    · intro hw; exact ⟨φ, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
  have hbig_fv_two : ∀ (fs₀ : List (FOFormula arity C)) (φ₁ φ₂ : FOFormula arity C),
      (∀ f ∈ fs₀, f.freeVars = ∅) →
      (FOFormula.bigAnd (fs₀ ++ [φ₁, φ₂])).freeVars = φ₁.freeVars ∪ φ₂.freeVars := by
    intro fs₀ φ₁ φ₂ h0
    ext w; rw [FOFormula.mem_bigAnd_freeVars (by simp)]
    constructor
    · rintro ⟨f, hf, hwf⟩
      rcases List.mem_append.mp hf with hf₀ | hf'
      · rw [h0 f hf₀] at hwf; exact absurd hwf (Finset.notMem_empty w)
      · rcases List.mem_cons.mp hf' with rfl | hf₂
        · exact Finset.mem_union_left _ hwf
        · exact Finset.mem_union_right _ ((List.mem_singleton.mp hf₂) ▸ hwf)
    · intro hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact ⟨φ₁, List.mem_append_right _ (List.mem_cons_self ..), h1⟩
      · exact ⟨φ₂, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), h2⟩
  cases hqh with
  | @simple e₁ hs₁ =>
    rcases simpleLang_to_foSimp_with_closed enc hxy hs₁ ht with
      ⟨fs₀, φ, ⟨hfs₀, hφs, hφov, hφall, h11, hx1, h1y, hd, hm⟩, _⟩
    let fs := fs₀ ++ [φ]
    have hne : fs ≠ [] := by simp [fs]
    have hmem : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact ⟨(hfs₀ f h).1, (hfs₀ f h).2.1, (hfs₀ f h).2.2.1⟩
      · rw [List.mem_singleton.mp h]; exact ⟨hφs, hφov, hφall⟩
    have hhier : (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
        (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
        (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars)) := by
      by_cases hxyφ : x ∈ φ.freeVars ∧ y ∈ φ.freeVars
      · exact Or.inl fun f hf hxf => by
          rcases List.mem_append.mp hf with h | h
          · rw [(hfs₀ f h).2.2.2] at hxf; exact absurd hxf (Finset.notMem_empty x)
          · rw [List.mem_singleton.mp h]; exact hxyφ.2
      · exact Or.inr (Or.inr fun f hf ⟨hxf, hyf⟩ => by
          rcases List.mem_append.mp hf with h | h
          · rw [(hfs₀ f h).2.2.2] at hxf; exact absurd hxf (Finset.notMem_empty x)
          · rw [List.mem_singleton.mp h] at hxf hyf; exact hxyφ ⟨hxf, hyf⟩)
    have hev_fs : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
        (FOFormula.bigAnd fs).eval (enc.toDatabase I) ν =
          (fs₀.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
            φ.eval (enc.toDatabase I) ν := fun K _ I ν => by
      rw [FOFormula.bigAnd_eval (enc.toDatabase I) hne ν]
      simp only [fs, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      rw [closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₀ f hf).2.2.2) ν]
    refine ⟨fs, hne, hmem, hhier, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rcases h11 h with ⟨hfv, hev⟩
      exact ⟨(hbig_fv_cons fs₀ φ fun f hf => (hfs₀ f hf).2.2.2).trans hfv,
        fun K _ I => by rw [hev_fs K I]; exact hev K I⟩
    · intro h; rcases hx1 h with ⟨hfv, _, hev⟩
      exact ⟨(hbig_fv_cons fs₀ φ fun f hf => (hfs₀ f hf).2.2.2).trans hfv,
        fun K _ I i => by rw [hev_fs K I]; exact hev K I i⟩
    · intro h; rcases h1y h with ⟨hfv, _, hev⟩
      exact ⟨(hbig_fv_cons fs₀ φ fun f hf => (hfs₀ f hf).2.2.2).trans hfv,
        fun K _ I j => by rw [hev_fs K I]; exact hev K I j⟩
    · intro h; rcases hd h with ⟨hfv, _, hev⟩
      exact ⟨(hbig_fv_cons fs₀ φ fun f hf => (hfs₀ f hf).2.2.2).trans hfv,
        fun K _ I i => by rw [hev_fs K I]; exact hev K I i⟩
    · intro h; rcases hm h with ⟨hfv, _, hev⟩
      exact ⟨(hbig_fv_cons fs₀ φ fun f hf => (hfs₀ f hf).2.2.2).trans hfv,
        fun K _ I i j => by rw [hev_fs K I]; exact hev K I i j⟩
  | @colExpand e₁ e₂ γ h₁ h₂ hγ =>
    cases ht with | hadamard ht₁ htm =>
    cases htm with | mul ht₂ hto =>
    cases hto with | trans hto' =>
    cases hto'
    rcases simpleLang_to_foSimp_with_closed enc hxy h₁ ht₁ with
      ⟨fs₁, φ₁, ⟨hfs₁, hφ₁s, hφ₁ov, hφ₁all, h111, h1x, h1y, h1d, h1m⟩, _⟩
    rcases simpleLang_to_foSimp_with_closed enc hxy h₂ ht₂ with
      ⟨fs₂, φ₂, ⟨hfs₂, hφ₂s, hφ₂ov, hφ₂all, h211, h2x, _, _, _⟩, _⟩
    let fs₀ := fs₁ ++ fs₂
    have hfs₀ : ∀ f ∈ fs₀, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧ f.freeVars = ∅ :=
      fun f hf => (List.mem_append.mp hf).elim (hfs₁ f) (hfs₂ f)
    let fs := fs₀ ++ [φ₁, φ₂]
    have hne : fs ≠ [] := by simp [fs]
    have hmem : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact ⟨(hfs₀ f h).1, (hfs₀ f h).2.1, (hfs₀ f h).2.2.1⟩
      · rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨hφ₁s, hφ₁ov, hφ₁all⟩
        · rw [List.mem_singleton.mp h']; exact ⟨hφ₂s, hφ₂ov, hφ₂all⟩
    have hφ₂_sub : φ₂.freeVars ⊆ {x} := by
      by_cases hα : α = .one
      · rw [(h211 ⟨hα, rfl⟩).1]; exact Finset.empty_subset _
      · rw [(h2x ⟨hα, rfl⟩).1]
    have hhier : (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
        (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
        (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars)) := by
      by_cases hxy₁ : x ∈ φ₁.freeVars ∧ y ∈ φ₁.freeVars
      · exact Or.inr (Or.inl fun f hf hyf => by
          rcases List.mem_append.mp hf with h | h
          · rw [(hfs₀ f h).2.2.2] at hyf; exact absurd hyf (Finset.notMem_empty y)
          · rcases List.mem_cons.mp h with rfl | h'
            · exact hxy₁.1
            · rw [List.mem_singleton.mp h'] at hyf
              exact absurd (Finset.mem_singleton.mp (hφ₂_sub hyf)) hxy.symm)
      · exact Or.inr (Or.inr fun f hf ⟨hxf, hyf⟩ => by
          rcases List.mem_append.mp hf with h | h
          · rw [(hfs₀ f h).2.2.2] at hxf; exact absurd hxf (Finset.notMem_empty x)
          · rcases List.mem_cons.mp h with rfl | h'
            · exact hxy₁ ⟨hxf, hyf⟩
            · rw [List.mem_singleton.mp h'] at hyf
              exact absurd (Finset.mem_singleton.mp (hφ₂_sub hyf)) hxy.symm)
    have hev_fs : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
        (FOFormula.bigAnd fs).eval (enc.toDatabase I) ν =
          ((fs₁.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
            φ₁.eval (enc.toDatabase I) ν) *
          ((fs₂.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
            φ₂.eval (enc.toDatabase I) ν) := fun K _ I ν => by
      rw [FOFormula.bigAnd_eval (enc.toDatabase I) hne ν]
      simp only [fs, fs₀, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        List.map_nil, List.prod_nil, mul_one]
      rw [closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₁ f hf).2.2.2) ν,
        closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₂ f hf).2.2.2) ν]
      ac_rfl
    have hdiag_eq : (MatlangExpr.hadamard e₁ (.mul e₂ (.trans (.ones β)))).hasDiagFactor =
        e₁.hasDiagFactor := by simp [

          MatlangExpr.hasDiagFactor_mul,
          MatlangExpr.hasDiagFactor_hadamard]
    refine ⟨fs, hne, hmem, hhier, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hα, hβ⟩
      rcases h111 ⟨hα, hβ⟩ with ⟨hfv₁, hev₁⟩
      rcases h211 ⟨hα, rfl⟩ with ⟨hfv₂, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
        fun K _ I => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col ht₂ hγ, hev_fs K I,
        ← hev₁ K I, ← hev₂ K I]
      have h1le : (1 : ℕ+) ≤ I.dim β hγ := one_le
      simp [h1le]
    · rintro ⟨hα, hβ⟩
      rcases h1x ⟨hα, hβ⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h2x ⟨hα, rfl⟩ with ⟨hfv₂, _, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
        fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col ht₂ hγ, hev_fs K I,
        ← hev₁ K I i, ← hev₂ K I i]
      have h1le : (1 : ℕ+) ≤ I.dim β hγ := one_le
      simp [h1le]
    · rintro ⟨hα, hβ⟩
      rcases h1y ⟨hα, hβ⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h211 ⟨hα, rfl⟩ with ⟨hfv₂, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
        fun K _ I j => ?_⟩
      have hφ₂_eq : φ₂.eval (enc.toDatabase I) (fun _ => j) =
          φ₂.eval (enc.toDatabase I) (fun _ => 1) :=
        FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
          rw [hfv₂] at hw; exact absurd hw (Finset.notMem_empty w)
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col ht₂ hγ, hev_fs K I,
        hφ₂_eq, ← hev₁ K I j, ← hev₂ K I]
      by_cases hj : j ≤ I.dim β hγ
      · simp [hj]
      · simp only [hj, ↓reduceIte, mul_zero]
        rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => hj h.2, zero_mul]
    · rintro ⟨hα, hβ, hd⟩
      rw [hdiag_eq] at hd
      rcases h1d ⟨hα, hβ, hd⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h2x ⟨hα, rfl⟩ with ⟨hfv₂, _, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
        fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col ht₂ hγ, hev_fs K I,
        ← hev₁ K I i, ← hev₂ K I i]
      by_cases hi : i ≤ I.dim β hγ
      · simp [hi]
      · simp only [hi, ↓reduceIte, mul_zero]
        rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => hi h.2, zero_mul]
    · rintro ⟨hα, hβ, hd⟩
      rw [hdiag_eq] at hd
      rcases h1m ⟨hα, hβ, hd⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h2x ⟨hα, rfl⟩ with ⟨hfv₂, _, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; ext w; simp,
        fun K _ I i j => ?_⟩
      have hφ₂_eq : φ₂.eval (enc.toDatabase I) (Function.update (fun _ => j) x i) =
          φ₂.eval (enc.toDatabase I) (fun _ => i) :=
        FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
          rw [hfv₂, Finset.mem_singleton] at hw; subst hw; simp
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col ht₂ hγ, hev_fs K I,
        hφ₂_eq, ← hev₁ K I i j, ← hev₂ K I i]
      by_cases hj : j ≤ I.dim β hγ
      · simp [hj]
      · simp only [hj, ↓reduceIte, mul_zero]
        rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => hj h.2, zero_mul]
  | @rowExpand e₁ e₂ γ h₁ h₂ hγ =>
    cases ht with | hadamard htm ht₂ =>
    cases htm with | mul hto ht₁ =>
    cases hto
    rcases simpleLang_to_foSimp_with_closed enc hxy h₁ ht₁ with
      ⟨fs₁, φ₁, ⟨hfs₁, hφ₁s, hφ₁ov, hφ₁all, h111, _, h1y, _, _⟩, _⟩
    rcases simpleLang_to_foSimp_with_closed enc hxy h₂ ht₂ with
      ⟨fs₂, φ₂, ⟨hfs₂, hφ₂s, hφ₂ov, hφ₂all, h211, h2x, h2y, h2d, h2m⟩, _⟩
    let fs₀ := fs₁ ++ fs₂
    have hfs₀ : ∀ f ∈ fs₀, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧ f.freeVars = ∅ :=
      fun f hf => (List.mem_append.mp hf).elim (hfs₁ f) (hfs₂ f)
    have hdiag_eq : (MatlangExpr.hadamard (.mul (.ones α) e₁) e₂).hasDiagFactor =
        e₂.hasDiagFactor := by simp [

          MatlangExpr.hasDiagFactor_mul,
          MatlangExpr.hasDiagFactor_hadamard]
    by_cases hdiag : α ≠ .one ∧ β ≠ .one ∧ e₂.hasDiagFactor = true
    · rcases h1y ⟨rfl, hdiag.2.1⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h2d hdiag with ⟨hfv₂, _, hev₂⟩
      rcases simpleFO2_swap hxy hφ₁s hφ₁ov hφ₁all with ⟨hs₁', hov₁', hall₁', hfv₁', hev₁'⟩
      set φ₁' := φ₁.renameVar (Equiv.swap x y)
      have hfv₁'_eq : φ₁'.freeVars = {x} := by rw [hfv₁', hfv₁]; simp
      let fs := fs₀ ++ [φ₁', φ₂]
      have hne : fs ≠ [] := by simp [fs]
      have hmem : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact ⟨(hfs₀ f h).1, (hfs₀ f h).2.1, (hfs₀ f h).2.2.1⟩
        · rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨hs₁', hov₁', hall₁'⟩
          · rw [List.mem_singleton.mp h']; exact ⟨hφ₂s, hφ₂ov, hφ₂all⟩
      have hhier : (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
          (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
          (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars)) :=
        Or.inr (Or.inr fun f hf ⟨hxf, hyf⟩ => by
          rcases List.mem_append.mp hf with h | h
          · rw [(hfs₀ f h).2.2.2] at hxf; exact absurd hxf (Finset.notMem_empty x)
          · rcases List.mem_cons.mp h with rfl | h'
            · rw [hfv₁'_eq, Finset.mem_singleton] at hyf; exact hxy.symm hyf
            · rw [List.mem_singleton.mp h', hfv₂, Finset.mem_singleton] at hyf; exact hxy.symm hyf)
      refine ⟨fs, hne, hmem, hhier, fun h => absurd h.1 hdiag.1, fun h => absurd h.2 hdiag.2.1,
        fun h => absurd h.1 hdiag.1, ?_,
        fun h => absurd (hdiag_eq.symm.trans h.2.2) (by simp [hdiag.2.2])⟩
      intro _
      refine ⟨by rw [hbig_fv_two fs₀ φ₁' φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁'_eq, hfv₂]; simp,
        fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hγ,
        FOFormula.bigAnd_eval (enc.toDatabase I) hne]
      simp only [fs, fs₀, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        List.map_nil, List.prod_nil, mul_one]
      rw [closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₁ f hf).2.2.2),
        closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₂ f hf).2.2.2),
        hev₁' K (enc.toDatabase I)]
      have heq_prod : (fs₁.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
            (fs₂.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
            (φ₁.eval (enc.toDatabase I) ((fun _ => i) ∘ Equiv.swap x y) *
              φ₂.eval (enc.toDatabase I) (fun _ => i)) =
          e₁.evalEntry I 1 i * e₂.evalEntry I i i := by
        rw [hev₁ K I i, hev₂ K I i]; ac_rfl
      rw [heq_prod]
      by_cases hi : i ≤ I.dim α hγ
      · simp [hi]
      · simp only [hi, ↓reduceIte, zero_mul]
        rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₂ fun h => hi h.1, mul_zero]
    · let fs := fs₀ ++ [φ₁, φ₂]
      have hne : fs ≠ [] := by simp [fs]
      have hmem : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact ⟨(hfs₀ f h).1, (hfs₀ f h).2.1, (hfs₀ f h).2.2.1⟩
        · rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨hφ₁s, hφ₁ov, hφ₁all⟩
          · rw [List.mem_singleton.mp h']; exact ⟨hφ₂s, hφ₂ov, hφ₂all⟩
      have hφ₁_sub : φ₁.freeVars ⊆ {y} := by
        by_cases hβ : β = .one
        · rw [(h111 ⟨rfl, hβ⟩).1]; exact Finset.empty_subset _
        · rw [(h1y ⟨rfl, hβ⟩).1]
      have hhier : (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
          (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
          (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars)) := by
        by_cases hxy₂ : x ∈ φ₂.freeVars ∧ y ∈ φ₂.freeVars
        · exact Or.inl fun f hf hxf => by
            rcases List.mem_append.mp hf with h | h
            · rw [(hfs₀ f h).2.2.2] at hxf; exact absurd hxf (Finset.notMem_empty x)
            · rcases List.mem_cons.mp h with rfl | h'
              · exact absurd (Finset.mem_singleton.mp (hφ₁_sub hxf)) hxy
              · rw [List.mem_singleton.mp h']; exact hxy₂.2
        · exact Or.inr (Or.inr fun f hf ⟨hxf, hyf⟩ => by
            rcases List.mem_append.mp hf with h | h
            · rw [(hfs₀ f h).2.2.2] at hxf; exact absurd hxf (Finset.notMem_empty x)
            · rcases List.mem_cons.mp h with rfl | h'
              · exact absurd (Finset.mem_singleton.mp (hφ₁_sub hxf)) hxy
              · rw [List.mem_singleton.mp h'] at hxf hyf; exact hxy₂ ⟨hxf, hyf⟩)
      have hev_fs : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
          (FOFormula.bigAnd fs).eval (enc.toDatabase I) ν =
            ((fs₁.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
              φ₁.eval (enc.toDatabase I) ν) *
            ((fs₂.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
              φ₂.eval (enc.toDatabase I) ν) := fun K _ I ν => by
        rw [FOFormula.bigAnd_eval (enc.toDatabase I) hne ν]
        simp only [fs, fs₀, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
          List.map_nil, List.prod_nil, mul_one]
        rw [closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₁ f hf).2.2.2) ν,
          closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₂ f hf).2.2.2) ν]
        ac_rfl
      refine ⟨fs, hne, hmem, hhier, ?_, ?_, ?_,
        fun h => absurd ⟨h.1, h.2.1, hdiag_eq ▸ h.2.2⟩ hdiag, ?_⟩
      · rintro ⟨hα, hβ⟩
        rcases h111 ⟨rfl, hβ⟩ with ⟨hfv₁, hev₁⟩
        rcases h211 ⟨hα, hβ⟩ with ⟨hfv₂, hev₂⟩
        refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
          fun K _ I => ?_⟩
        rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hγ, hev_fs K I,
          ← hev₁ K I, ← hev₂ K I]
        have h1le : (1 : ℕ+) ≤ I.dim α hγ := one_le
        simp [h1le]
      · rintro ⟨hα, hβ⟩
        rcases h111 ⟨rfl, hβ⟩ with ⟨hfv₁, hev₁⟩
        rcases h2x ⟨hα, hβ⟩ with ⟨hfv₂, _, hev₂⟩
        refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
          fun K _ I i => ?_⟩
        have hφ₁_eq : φ₁.eval (enc.toDatabase I) (fun _ => i) =
            φ₁.eval (enc.toDatabase I) (fun _ => 1) :=
          FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
            rw [hfv₁] at hw; exact absurd hw (Finset.notMem_empty w)
        rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hγ, hev_fs K I,
          hφ₁_eq, ← hev₁ K I, ← hev₂ K I i]
        by_cases hi : i ≤ I.dim α hγ
        · simp [hi]
        · simp only [hi, ↓reduceIte, zero_mul]
          rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₂ fun h => hi h.1, mul_zero]
      · rintro ⟨hα, hβ⟩
        rcases h1y ⟨rfl, hβ⟩ with ⟨hfv₁, _, hev₁⟩
        rcases h2y ⟨hα, hβ⟩ with ⟨hfv₂, _, hev₂⟩
        refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
          fun K _ I j => ?_⟩
        rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hγ, hev_fs K I,
          ← hev₁ K I j, ← hev₂ K I j]
        have h1le : (1 : ℕ+) ≤ I.dim α hγ := one_le
        simp [h1le]
      · rintro ⟨hα, hβ, hd⟩
        rw [hdiag_eq] at hd
        rcases h1y ⟨rfl, hβ⟩ with ⟨hfv₁, _, hev₁⟩
        rcases h2m ⟨hα, hβ, hd⟩ with ⟨hfv₂, _, hev₂⟩
        refine ⟨by
            rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; ext w; simp,
          fun K _ I i j => ?_⟩
        have hφ₁_eq : φ₁.eval (enc.toDatabase I) (Function.update (fun _ => j) x i) =
            φ₁.eval (enc.toDatabase I) (fun _ => j) :=
          FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
            rw [hfv₁, Finset.mem_singleton] at hw; subst hw; simp [Function.update_of_ne hxy.symm]
        rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hγ, hev_fs K I,
          hφ₁_eq, ← hev₁ K I j, ← hev₂ K I i j]
        by_cases hi : i ≤ I.dim α hγ
        · simp [hi]
        · simp only [hi, ↓reduceIte, zero_mul]
          rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₂ fun h => hi h.1, mul_zero]
  | @bothExpand e₁ e₂ α' β' h₁ h₂ hα' hβ' =>
    cases ht with | hadamard htm₁ htm₂ =>
    cases htm₁ with | mul hto₁ ht₁ =>
    cases hto₁
    cases htm₂ with | mul ht₂ hto₂ =>
    cases hto₂ with | trans hto₂' =>
    cases hto₂'
    rcases simpleLang_to_foSimp_with_closed enc hxy h₁ ht₁ with
      ⟨fs₁, φ₁, ⟨hfs₁, hφ₁s, hφ₁ov, hφ₁all, h111, _, h1y, _, _⟩, _⟩
    rcases simpleLang_to_foSimp_with_closed enc hxy h₂ ht₂ with
      ⟨fs₂, φ₂, ⟨hfs₂, hφ₂s, hφ₂ov, hφ₂all, h211, h2x, _, _, _⟩, _⟩
    let fs₀ := fs₁ ++ fs₂
    have hfs₀ : ∀ f ∈ fs₀, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧ f.freeVars = ∅ :=
      fun f hf => (List.mem_append.mp hf).elim (hfs₁ f) (hfs₂ f)
    let fs := fs₀ ++ [φ₁, φ₂]
    have hne : fs ≠ [] := by simp [fs]
    have hmem : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact ⟨(hfs₀ f h).1, (hfs₀ f h).2.1, (hfs₀ f h).2.2.1⟩
      · rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨hφ₁s, hφ₁ov, hφ₁all⟩
        · rw [List.mem_singleton.mp h']; exact ⟨hφ₂s, hφ₂ov, hφ₂all⟩
    have hφ₁_sub : φ₁.freeVars ⊆ {y} := by
      by_cases hβ : β = .one
      · rw [(h111 ⟨rfl, hβ⟩).1]; exact Finset.empty_subset _
      · rw [(h1y ⟨rfl, hβ⟩).1]
    have hφ₂_sub : φ₂.freeVars ⊆ {x} := by
      by_cases hα : α = .one
      · rw [(h211 ⟨hα, rfl⟩).1]; exact Finset.empty_subset _
      · rw [(h2x ⟨hα, rfl⟩).1]
    have hhier : (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
        (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
        (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars)) :=
      Or.inr (Or.inr fun f hf ⟨hxf, hyf⟩ => by
        rcases List.mem_append.mp hf with h | h
        · rw [(hfs₀ f h).2.2.2] at hxf; exact absurd hxf (Finset.notMem_empty x)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact absurd (Finset.mem_singleton.mp (hφ₁_sub hxf)) hxy
          · rw [List.mem_singleton.mp h'] at hyf
            exact absurd (Finset.mem_singleton.mp (hφ₂_sub hyf)) hxy.symm)
    have hev_fs : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
        (FOFormula.bigAnd fs).eval (enc.toDatabase I) ν =
          ((fs₁.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
            φ₁.eval (enc.toDatabase I) ν) *
          ((fs₂.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
            φ₂.eval (enc.toDatabase I) ν) := fun K _ I ν => by
      rw [FOFormula.bigAnd_eval (enc.toDatabase I) hne ν]
      simp only [fs, fs₀, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        List.map_nil, List.prod_nil, mul_one]
      rw [closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₁ f hf).2.2.2) ν,
        closed_list_eval_congr (enc.toDatabase I) (fun f hf => (hfs₂ f hf).2.2.2) ν]
      ac_rfl
    have hdiag_f : (MatlangExpr.hadamard (.mul (.ones α) e₁)
        (.mul e₂ (.trans (.ones β)))).hasDiagFactor = false := rfl
    refine ⟨fs, hne, hmem, hhier, ?_, ?_, ?_, fun h => absurd h.2.2 (by simp [hdiag_f]), ?_⟩
    · rintro ⟨hα, hβ⟩
      rcases h111 ⟨rfl, hβ⟩ with ⟨hfv₁, hev₁⟩
      rcases h211 ⟨hα, rfl⟩ with ⟨hfv₂, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
        fun K _ I => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hα',
        evalEntry_mul_ones_trans_col ht₂ hβ', hev_fs K I, ← hev₁ K I, ← hev₂ K I]
      have h1a : (1 : ℕ+) ≤ I.dim α hα' := one_le
      have h1b : (1 : ℕ+) ≤ I.dim β hβ' := one_le
      simp [h1a, h1b]
    · rintro ⟨hα, hβ⟩
      rcases h111 ⟨rfl, hβ⟩ with ⟨hfv₁, hev₁⟩
      rcases h2x ⟨hα, rfl⟩ with ⟨hfv₂, _, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
        fun K _ I i => ?_⟩
      have hφ₁_eq : φ₁.eval (enc.toDatabase I) (fun _ => i) =
          φ₁.eval (enc.toDatabase I) (fun _ => 1) :=
        FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
          rw [hfv₁] at hw; exact absurd hw (Finset.notMem_empty w)
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hα',
        evalEntry_mul_ones_trans_col ht₂ hβ', hev_fs K I, hφ₁_eq, ← hev₁ K I, ← hev₂ K I i]
      have h1b : (1 : ℕ+) ≤ I.dim β hβ' := one_le
      by_cases hi : i ≤ I.dim α hα'
      · simp [hi, h1b]
      · simp only [hi, h1b, ↓reduceIte, zero_mul]
        rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₂ fun h => hi h.1, mul_zero]
    · rintro ⟨hα, hβ⟩
      rcases h1y ⟨rfl, hβ⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h211 ⟨hα, rfl⟩ with ⟨hfv₂, hev₂⟩
      refine ⟨by rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]; simp,
        fun K _ I j => ?_⟩
      have hφ₂_eq : φ₂.eval (enc.toDatabase I) (fun _ => j) =
          φ₂.eval (enc.toDatabase I) (fun _ => 1) :=
        FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
          rw [hfv₂] at hw; exact absurd hw (Finset.notMem_empty w)
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hα',
        evalEntry_mul_ones_trans_col ht₂ hβ', hev_fs K I, hφ₂_eq, ← hev₁ K I j, ← hev₂ K I]
      have h1a : (1 : ℕ+) ≤ I.dim α hα' := one_le
      by_cases hj : j ≤ I.dim β hβ'
      · simp [h1a, hj]
      · simp only [h1a, hj, ↓reduceIte, mul_zero]
        rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => hj h.2, zero_mul]
    · rintro ⟨hα, hβ, _⟩
      rcases h1y ⟨rfl, hβ⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h2x ⟨hα, rfl⟩ with ⟨hfv₂, _, hev₂⟩
      refine ⟨by
          rw [hbig_fv_two fs₀ φ₁ φ₂ fun f hf => (hfs₀ f hf).2.2.2, hfv₁, hfv₂]
          ext w; simp [or_comm],
        fun K _ I i j => ?_⟩
      have hφ₁_eq : φ₁.eval (enc.toDatabase I) (Function.update (fun _ => j) x i) =
          φ₁.eval (enc.toDatabase I) (fun _ => j) :=
        FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
          rw [hfv₁, Finset.mem_singleton] at hw; subst hw; simp [Function.update_of_ne hxy.symm]
      have hφ₂_eq : φ₂.eval (enc.toDatabase I) (Function.update (fun _ => j) x i) =
          φ₂.eval (enc.toDatabase I) (fun _ => i) :=
        FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
          rw [hfv₂, Finset.mem_singleton] at hw; subst hw; simp
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_row ht₁ hα',
        evalEntry_mul_ones_trans_col ht₂ hβ', hev_fs K I, hφ₁_eq, hφ₂_eq, ← hev₁ K I j,
        ← hev₂ K I i]
      by_cases hi : i ≤ I.dim α hα'
      · by_cases hj : j ≤ I.dim β hβ'
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceIte, mul_zero]
          rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => hj h.2, zero_mul]
      · simp only [hi, ↓reduceIte, zero_mul]
        rw [MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₂ fun h => hi h.1, mul_zero]

/-- **Proposition (`prop:from-qhLang-to-foTwoH`)**: For every well-typed `qh-MATLANG` expression `e`
(including scalar multiplication `×`) and any two distinct variables `x ≠ y`, there is an `h-FO^∧_2`
formula `ψ` over `Voc` with `allVars ⊆ {x, y}` that simulates `e` w.r.t. `enc` over every
nontrivial commutative semiring `K` (`free(ψ) = {x}` if `e` is diagonal, `free(ψ) = {x, y}`
otherwise). -/
public theorem prop_from_qhLang_to_foTwoH (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e : MatlangExpr M S} {α β : SizeSym S}
    (hqh : e.IsQh Sch) (ht : e.HasType Sch (α, β)) :
    ∃ ψ : FOFormula arity C, ψ.IsHierFO2 ∧ ψ.OverVoc Voc ∧ ψ.allVars ⊆ {x, y} ∧
      ∀ (K : Type) [CommSemiring K] [Nontrivial K], FormulaSimulatesExpr K enc x y e ψ := by
  rcases qhLang_to_foTwoH_typed enc hxy hqh ht with
    ⟨fs, hne, hmem, hhier, h11, hx1, h1y, hd, hm⟩
  have hle_simp : ∀ v ∈ ({x, y} : Finset Var),
      (FOFormula.le (arity := arity) v (.one : ConstSym C)).IsSimpleFO2 ∧
      (FOFormula.le (arity := arity) v (.one : ConstSym C)).OverVoc Voc ∧
      (FOFormula.le (arity := arity) v (.one : ConstSym C)).allVars ⊆ {x, y} := fun v hv =>
    ⟨isSimpleFO2_of_subset_pair hxy (.le v .one) (Finset.singleton_subset_iff.mpr hv),
      Voc.one_mem, Finset.singleton_subset_iff.mpr hv⟩
  by_cases hα : α = .one <;> by_cases hβ : β = .one
  · rcases h11 ⟨hα, hβ⟩ with ⟨hfv, hev⟩
    have hnot_diag : ∀ (K : Type) [CommSemiring K] [Nontrivial K], ¬ e.IsDiagonal K Sch := by
      intro K _ _ ⟨γ, hγ, htγ, _⟩
      exact hγ ((congrArg Prod.fst (ht.unique htγ)).symm.trans hα)
    let fs' := fs ++ [.le x .one, .le y .one]
    have hne' : fs' ≠ [] := by simp [fs']
    have hmem' : ∀ f ∈ fs', f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact hmem f h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact hle_simp x (Finset.mem_insert_self x {y})
        · rw [List.mem_singleton.mp h']
          exact hle_simp y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hhier' : ∀ f ∈ fs', ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := by
      intro f hf ⟨hxf, hyf⟩
      rcases List.mem_append.mp hf with h | h
      · have : x ∈ (FOFormula.bigAnd fs).freeVars :=
          (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hxf⟩
        rw [hfv] at this; exact Finset.notMem_empty x this
      · rcases List.mem_cons.mp h with rfl | h'
        · exact hxy.symm (Finset.mem_singleton.mp hyf)
        · rw [List.mem_singleton.mp h'] at hxf; exact hxy (Finset.mem_singleton.mp hxf)
    have hfv' : (FOFormula.bigAnd fs').freeVars = {x, y} := by
      ext w; rw [FOFormula.mem_bigAnd_freeVars hne']
      constructor
      · rintro ⟨f, hf, hwf⟩
        rcases List.mem_append.mp hf with h | h
        · have : w ∈ (FOFormula.bigAnd fs).freeVars :=
            (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hwf⟩
          rw [hfv] at this; exact absurd this (Finset.notMem_empty w)
        · rcases List.mem_cons.mp h with rfl | h'
          · rw [Finset.mem_singleton.mp hwf]; exact Finset.mem_insert_self x {y}
          · rw [List.mem_singleton.mp h'] at hwf
            rw [Finset.mem_singleton.mp hwf]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      · intro hw; rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]
          exact ⟨.le x .one, List.mem_append_right _ (List.mem_cons_self ..),
            Finset.mem_singleton_self x⟩
        · rw [Finset.mem_singleton.mp hw']
          exact ⟨.le y .one,
            List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
            Finset.mem_singleton_self y⟩
    refine ⟨FOFormula.bigAnd fs',
      isHierFO2_of_list hne' hxy (fun f hf => (hmem' f hf).1) (fun f hf => (hmem' f hf).2.2)
        (Or.inr (Or.inr hhier')),
      (FOFormula.bigAnd_overVoc hne').mpr (fun f hf => (hmem' f hf).2.1),
      fun w hw => by
        rcases (FOFormula.mem_bigAnd_allVars hne').mp hw with ⟨f, hf, hwf⟩
        exact (hmem' f hf).2.2 hwf,
      fun K _ _ => ⟨fun hd' => absurd hd' (hnot_diag K), fun _ => ⟨hfv', fun I i j => ?_⟩⟩⟩
    rw [FOFormula.bigAnd_eval (enc.toDatabase I) hne']
    simp only [fs', List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one, ← FOFormula.bigAnd_eval (enc.toDatabase I) hne]
    simp only [FOFormula.eval_le,
      Voc.one_mem, ↓reduceDIte, Database.constVal_one,
      Function.update_self, Function.update_of_ne hxy.symm]
    rw [FOFormula.eval_congr (enc.toDatabase I) (ν₂ := fun _ => 1) fun w hw => by
      rw [hfv] at hw; exact absurd hw (Finset.notMem_empty w), ← hev K I]
    by_cases h11' : i = 1 ∧ j = 1
    · rcases h11' with ⟨rfl, rfl⟩; simp
    · by_cases hi : i = 1
      · subst hi
        have hj : j ≠ 1 := fun h => h11' ⟨rfl, h⟩
        have hnotj : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
        rw [evalEntry_eq_zero_of_snd_one I ht hβ hj]; simp [hnotj]
      · have hnoti : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
        rw [evalEntry_eq_zero_of_fst_one I ht hα hi]; simp [hnoti]
  · rcases h1y ⟨hα, hβ⟩ with ⟨hfv, hev⟩
    have hnot_diag : ∀ (K : Type) [CommSemiring K] [Nontrivial K], ¬ e.IsDiagonal K Sch := by
      intro K _ _ ⟨γ, hγ, htγ, _⟩
      exact hγ ((congrArg Prod.fst (ht.unique htγ)).symm.trans hα)
    let fs' := fs ++ [.le x .one]
    have hne' : fs' ≠ [] := by simp [fs']
    have hmem' : ∀ f ∈ fs', f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact hmem f h
      · rw [List.mem_singleton.mp h]; exact hle_simp x (Finset.mem_insert_self x {y})
    have hhier' : ∀ f ∈ fs', ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := by
      intro f hf ⟨hxf, hyf⟩
      rcases List.mem_append.mp hf with h | h
      · have : x ∈ (FOFormula.bigAnd fs).freeVars :=
          (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hxf⟩
        rw [hfv, Finset.mem_singleton] at this; exact hxy this
      · rw [List.mem_singleton.mp h] at hyf; exact hxy.symm (Finset.mem_singleton.mp hyf)
    have hfv' : (FOFormula.bigAnd fs').freeVars = {x, y} := by
      ext w; rw [FOFormula.mem_bigAnd_freeVars hne']
      constructor
      · rintro ⟨f, hf, hwf⟩
        rcases List.mem_append.mp hf with h | h
        · have : w ∈ (FOFormula.bigAnd fs).freeVars :=
            (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hwf⟩
          rw [hfv, Finset.mem_singleton] at this
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        · rw [List.mem_singleton.mp h] at hwf
          rw [Finset.mem_singleton.mp hwf]; exact Finset.mem_insert_self x {y}
      · intro hw; rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]
          exact ⟨.le x .one, List.mem_append_right _ (List.mem_singleton_self _),
            Finset.mem_singleton_self x⟩
        · rw [Finset.mem_singleton.mp hw']
          rcases (FOFormula.mem_bigAnd_freeVars hne).mp (hfv ▸ Finset.mem_singleton_self y) with
            ⟨f, hf, hyf⟩
          exact ⟨f, List.mem_append_left _ hf, hyf⟩
    refine ⟨FOFormula.bigAnd fs',
      isHierFO2_of_list hne' hxy (fun f hf => (hmem' f hf).1) (fun f hf => (hmem' f hf).2.2)
        (Or.inr (Or.inr hhier')),
      (FOFormula.bigAnd_overVoc hne').mpr (fun f hf => (hmem' f hf).2.1),
      fun w hw => by
        rcases (FOFormula.mem_bigAnd_allVars hne').mp hw with ⟨f, hf, hwf⟩
        exact (hmem' f hf).2.2 hwf,
      fun K _ _ => ⟨fun hd' => absurd hd' (hnot_diag K), fun _ => ⟨hfv', fun I i j => ?_⟩⟩⟩
    rw [FOFormula.bigAnd_eval (enc.toDatabase I) hne']
    simp only [fs', List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← FOFormula.bigAnd_eval (enc.toDatabase I) hne, FOFormula.eval_le,
        Voc.one_mem, ↓reduceDIte,
      Database.constVal_one, Function.update_self]
    rw [FOFormula.eval_congr (enc.toDatabase I) (ν₂ := fun _ => j) fun w hw => by
      rw [hfv, Finset.mem_singleton] at hw; subst hw; simp [Function.update_of_ne hxy.symm],
      ← hev K I j]
    by_cases hi : i = 1
    · subst hi; simp
    · have hnoti : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
      rw [evalEntry_eq_zero_of_fst_one I ht hα hi]; simp [hnoti]
  · rcases hx1 ⟨hα, hβ⟩ with ⟨hfv, hev⟩
    have hnot_diag : ∀ (K : Type) [CommSemiring K] [Nontrivial K], ¬ e.IsDiagonal K Sch := by
      intro K _ _ ⟨γ, hγ, htγ, _⟩
      exact hγ ((congrArg Prod.snd (ht.unique htγ)).symm.trans hβ)
    let fs' := fs ++ [.le y .one]
    have hne' : fs' ≠ [] := by simp [fs']
    have hmem' : ∀ f ∈ fs', f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact hmem f h
      · rw [List.mem_singleton.mp h]
        exact hle_simp y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hhier' : ∀ f ∈ fs', ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := by
      intro f hf ⟨hxf, hyf⟩
      rcases List.mem_append.mp hf with h | h
      · have : y ∈ (FOFormula.bigAnd fs).freeVars :=
          (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hyf⟩
        rw [hfv, Finset.mem_singleton] at this; exact hxy.symm this
      · rw [List.mem_singleton.mp h] at hxf; exact hxy (Finset.mem_singleton.mp hxf)
    have hfv' : (FOFormula.bigAnd fs').freeVars = {x, y} := by
      ext w; rw [FOFormula.mem_bigAnd_freeVars hne']
      constructor
      · rintro ⟨f, hf, hwf⟩
        rcases List.mem_append.mp hf with h | h
        · have : w ∈ (FOFormula.bigAnd fs).freeVars :=
            (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hwf⟩
          rw [hfv, Finset.mem_singleton] at this
          rw [this]; exact Finset.mem_insert_self x {y}
        · rw [List.mem_singleton.mp h] at hwf
          rw [Finset.mem_singleton.mp hwf]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      · intro hw; rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]
          rcases (FOFormula.mem_bigAnd_freeVars hne).mp (hfv ▸ Finset.mem_singleton_self x) with
            ⟨f, hf, hxf⟩
          exact ⟨f, List.mem_append_left _ hf, hxf⟩
        · rw [Finset.mem_singleton.mp hw']
          exact ⟨.le y .one, List.mem_append_right _ (List.mem_singleton_self _),
            Finset.mem_singleton_self y⟩
    refine ⟨FOFormula.bigAnd fs',
      isHierFO2_of_list hne' hxy (fun f hf => (hmem' f hf).1) (fun f hf => (hmem' f hf).2.2)
        (Or.inr (Or.inr hhier')),
      (FOFormula.bigAnd_overVoc hne').mpr (fun f hf => (hmem' f hf).2.1),
      fun w hw => by
        rcases (FOFormula.mem_bigAnd_allVars hne').mp hw with ⟨f, hf, hwf⟩
        exact (hmem' f hf).2.2 hwf,
      fun K _ _ => ⟨fun hd' => absurd hd' (hnot_diag K), fun _ => ⟨hfv', fun I i j => ?_⟩⟩⟩
    rw [FOFormula.bigAnd_eval (enc.toDatabase I) hne']
    simp only [fs', List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← FOFormula.bigAnd_eval (enc.toDatabase I) hne, FOFormula.eval_le,
        Voc.one_mem, ↓reduceDIte,
      Database.constVal_one, Function.update_of_ne hxy.symm]
    rw [FOFormula.eval_congr (enc.toDatabase I) (ν₂ := fun _ => i) fun w hw => by
      rw [hfv, Finset.mem_singleton] at hw; subst hw; simp, ← hev K I i]
    by_cases hj : j = 1
    · subst hj; simp
    · have hnotj : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
      rw [evalEntry_eq_zero_of_snd_one I ht hβ hj]; simp [hnotj]
  · refine ⟨FOFormula.bigAnd fs,
      isHierFO2_of_list hne hxy (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.2) hhier,
      (FOFormula.bigAnd_overVoc hne).mpr (fun f hf => (hmem f hf).2.1),
      fun w hw => by
        rcases (FOFormula.mem_bigAnd_allVars hne).mp hw with ⟨f, hf, hwf⟩
        exact (hmem f hf).2.2 hwf,
      fun K _ _ => ?_⟩
    cases hdf : e.hasDiagFactor
    · have hnd : ¬ e.IsDiagonal K Sch := by
        rw [hqh.isDiagonal_iff_hasDiagFactor ht]; simp [hdf]
      rcases hm ⟨hα, hβ, hdf⟩ with ⟨hfv, hev⟩
      exact ⟨fun h => absurd h hnd, fun _ => ⟨hfv, fun I i j => hev K I i j⟩⟩
    · have hdi : e.IsDiagonal K Sch := (hqh.isDiagonal_iff_hasDiagFactor ht).mpr hdf
      rcases hd ⟨hα, hβ, hdf⟩ with ⟨hfv, hev⟩
      exact ⟨fun _ => ⟨hfv, fun I i => hev K I i⟩, fun h => absurd hdi h⟩

end QhLangToFO2H

end

end Papers.arxiv_2310_04118
