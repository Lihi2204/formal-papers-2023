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

public import Papers.arxiv_2310_04118.FreeConnexFO2
public import Papers.arxiv_2310_04118.GuardedQP

import Mathlib.Data.Finset.Card

/-!
# Equivalence of `h-FO^∧_2` (`FO^∧_{2,H}`) and Q-Hierarchical Binary CQs

This module formalizes Section 5.1 and Appendix A.5
(`appendix-q-hierarchical-matlang-foTwoH-and-q-hierarchical-cq.tex`) of arXiv:2310.04118:

- `lemma_from_rooted_query_plans_to_foSimp_formulas`: every binary guarded rooted QP `(T, r)` has
  an equivalent `simple-FO^∧_2` (`FOFormula.IsSimpleFO2`) formula.
- `prop_from_query_plans_to_foTwoH_formulas`: every binary guarded QP `(T, N)` with `|var(N)| ≤ 2`
  has an equivalent `h-FO^∧_2` (`FOFormula.IsHierFO2`) formula.
- `lemma_from_foSimple_formulas_to_query_plans`: every `simple-FO^∧_2` formula has an equivalent
  binary guarded rooted QP `(T, r)`.
- `prop_from_foTwoH_formulas_to_query_plans`: every `h-FO^∧_2` formula has an equivalent binary
  guarded QP `(T, N)`.
- `theo_q_hierarchical_binary_cq_equiv_foTwoH`: sharp equivalence between binary all-atom
  q-hierarchical CQs (characterized by guarded QPs via `prop_allAtom_q_hierarchical_iff_guarded_qp`)
  and `h-FO^∧_2` queries over every `CommSemiring K`.
-/

namespace Papers.arxiv_2310_04118

noncomputable section

section Helpers

variable {R C : Type*} {arity : R → ℕ}

public theorem FOFormula.IsSimpleFO2Core.isConj {φ : FOFormula arity C}
    (h : φ.IsSimpleFO2Core) : φ.IsConj := by
  induction h with
  | rel _ => trivial
  | le _ _ => trivial
  | ex _ ih => exact ih
  | and _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

public theorem FOFormula.IsSimpleFO2Core.isBinary {φ : FOFormula arity C}
    (h : φ.IsSimpleFO2Core) : φ.IsBinary := by
  induction h with
  | rel hb => exact hb
  | le _ _ => trivial
  | ex _ ih => exact ih
  | and _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

public theorem FOFormula.IsSimpleFO2Core.renameVar_of_inj {f : Var → Var}
    (hf : Function.Injective f) {φ : FOFormula arity C} (h : φ.IsSimpleFO2Core) :
    (φ.renameVar f).IsSimpleFO2Core := by
  induction h with
  | rel hb => exact .rel hb
  | le _ _ => exact .le _ _
  | ex _ ih => exact .ex ih
  | and _ _ heq ih₁ ih₂ =>
    refine .and ih₁ ih₂ ?_
    rw [FOFormula.renameVar_freeVars_of_inj hf, FOFormula.renameVar_freeVars_of_inj hf, heq]

public theorem FOFormula.IsSimpleFO2Core.exList (ys : List Var) {φ : FOFormula arity C}
    (h : φ.IsSimpleFO2Core) : (FOFormula.exList ys φ).IsSimpleFO2Core := by
  induction ys with
  | nil => exact h
  | cons y rest ih => exact .ex ih

public theorem FOFormula.IsSimpleFO2.isFO2 {φ : FOFormula arity C} (h : φ.IsSimpleFO2) :
    φ.IsFO2 :=
  ⟨h.1.isConj, h.1.isBinary, h.2⟩

public theorem FOFormula.IsSimpleFO2.isHierFO2 {φ : FOFormula arity C} (h : φ.IsSimpleFO2) :
    φ.IsHierFO2 := by
  refine ⟨[φ], List.cons_ne_nil _ _, rfl, fun f hf => ?_, h.2, fun x y hx hy => ?_⟩
  · rw [List.mem_singleton.mp hf]; exact h
  · left; intro f hf _
    rw [List.mem_singleton.mp hf]; exact hy

public theorem FOFormula.bigAnd_freeVars {fs : List (FOFormula arity C)} (hne : fs ≠ []) :
    (FOFormula.bigAnd fs).freeVars = fs.foldr (fun f s => f.freeVars ∪ s) ∅ := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => simp
    | cons g rest' =>
      simp only [FOFormula.bigAnd_cons_cons,
        FOFormula.freeVars_and,
        ih (List.cons_ne_nil g rest'),
        List.foldr_cons]

public theorem FOFormula.bigAnd_allVars {fs : List (FOFormula arity C)} (hne : fs ≠ []) :
    (FOFormula.bigAnd fs).allVars = fs.foldr (fun f s => f.allVars ∪ s) ∅ := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => simp
    | cons g rest' =>
      simp only [FOFormula.bigAnd_cons_cons,
        FOFormula.allVars_and,
        ih (List.cons_ne_nil g rest'),
        List.foldr_cons]

public theorem FOFormula.mem_bigAnd_freeVars {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    {x : Var} :
    x ∈ (FOFormula.bigAnd fs).freeVars ↔ ∃ f ∈ fs, x ∈ f.freeVars := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => simp
    | cons g rest' =>
      simp only [FOFormula.bigAnd_cons_cons,
        FOFormula.freeVars_and,
        Finset.mem_union,
        ih (List.cons_ne_nil g rest'), List.mem_cons, exists_eq_or_imp]

public theorem FOFormula.mem_bigAnd_allVars {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    {x : Var} :
    x ∈ (FOFormula.bigAnd fs).allVars ↔ ∃ f ∈ fs, x ∈ f.allVars := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => simp
    | cons g rest' =>
      simp only [FOFormula.bigAnd_cons_cons,
        FOFormula.allVars_and,
        Finset.mem_union,
        ih (List.cons_ne_nil g rest'), List.mem_cons, exists_eq_or_imp]

public theorem FOFormula.bigAnd_overVoc [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {fs : List (FOFormula arity C)} (hne : fs ≠ []) :
    (FOFormula.bigAnd fs).OverVoc Voc ↔ ∀ f ∈ fs, f.OverVoc Voc := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => simp
    | cons g rest' =>
      simp only [FOFormula.bigAnd_cons_cons,
        FOFormula.OverVoc_and,
        ih (List.cons_ne_nil g rest'),
        List.mem_cons, forall_eq_or_imp]

public theorem FOFormula.bigAnd_isConj {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    (h : ∀ f ∈ fs, f.IsConj) : (FOFormula.bigAnd fs).IsConj := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => exact h f (List.mem_cons_self ..)
    | cons g rest' =>
      exact ⟨h f (List.mem_cons_self ..),
        ih (List.cons_ne_nil g rest') (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

public theorem FOFormula.bigAnd_isBinary {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    (h : ∀ f ∈ fs, f.IsBinary) : (FOFormula.bigAnd fs).IsBinary := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => exact h f (List.mem_cons_self ..)
    | cons g rest' =>
      exact ⟨h f (List.mem_cons_self ..),
        ih (List.cons_ne_nil g rest') (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

public theorem FOFormula.IsHierFO2.isFO2 {φ : FOFormula arity C} (h : φ.IsHierFO2) : φ.IsFO2 := by
  rcases h with ⟨fs, hne, rfl, hsimp, hcard, _⟩
  exact ⟨FOFormula.bigAnd_isConj hne (fun f hf => (hsimp f hf).1.isConj),
    FOFormula.bigAnd_isBinary hne (fun f hf => (hsimp f hf).1.isBinary), hcard⟩

public theorem FOFormula.bigAnd_eval {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    (ν : Var → ℕ+) :
    (FOFormula.bigAnd fs).eval db ν = (fs.map (fun f => f.eval db ν)).prod := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => simp
    | cons g rest' =>
      simp only [FOFormula.bigAnd_cons_cons,
        FOFormula.eval_and,
        List.map_cons, List.prod_cons,
        ih (List.cons_ne_nil g rest')]

public theorem FOFormula.bigAnd_eval_append {K : Type*} [CommSemiring K]
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc)
    {fs₁ fs₂ : List (FOFormula arity C)} (hne₁ : fs₁ ≠ []) (hne₂ : fs₂ ≠ []) (ν : Var → ℕ+) :
    (FOFormula.bigAnd (fs₁ ++ fs₂)).eval db ν =
      (FOFormula.bigAnd fs₁).eval db ν * (FOFormula.bigAnd fs₂).eval db ν := by
  rw [FOFormula.bigAnd_eval db (List.append_ne_nil_of_left_ne_nil hne₁ fs₂),
    FOFormula.bigAnd_eval db hne₁, FOFormula.bigAnd_eval db hne₂, List.map_append, List.prod_append]

end Helpers

section GuardedQPToFO2H

variable {R C : Type*} {arity : R → ℕ}
variable [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Induction step on a full-guarded valid binary `GJTTree`: every such tree is equivalent to a
`simple-FO^∧_2` formula whose variables all lie in `{x, y}`. -/
private theorem fullGuarded_gjt_to_simpleFO2 (t : GJTTree arity C)
    (hval : t.IsValid) (hfg : t.IsFullGuarded) (hbin : t.IsBinary) (hov : t.OverVoc Voc) :
    ∀ {x y : Var}, x ≠ y → t.rootVars ⊆ {x, y} →
      ∃ φ : FOFormula arity C,
        φ.IsSimpleFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧ φ.freeVars = t.rootVars ∧
        ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc t.rootFormula := by
  induction t with
  | leaf a =>
    intro x y hxy hsub
    have hba := hbin a (List.mem_singleton_self a)
    have hcore : a.toFormula.IsSimpleFO2Core := by
      cases a with
      | rel r args => exact .rel hba
      | le z c => exact .le z c
    have hall : a.toFormula.allVars ⊆ {x, y} := by
      cases a <;>
        simpa [CQAtom.toFormula_eq, CQAtom.vars_eq] using hsub
    have hfv : a.toFormula.freeVars = (GJTTree.leaf a).rootVars := by
      cases a <;> simp [CQAtom.toFormula_eq, CQAtom.vars_eq]
    have hova : a.toFormula.OverVoc Voc := by
      have ha := hov a (List.mem_singleton_self a)
      cases a <;> simpa [CQAtom.toFormula_eq, CQAtom.OverVoc_eq] using ha
    refine ⟨a.toFormula, ⟨hcore, (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩,
      hova, hall, hfv, fun K _ => ?_⟩
    have hrf : (GJTTree.leaf a).rootFormula = a.toFormula := by
      simp [GJTTree.rootFormula_eq]
    exact ⟨by rw [hrf], fun _ _ => by rw [hrf]⟩
  | unary vs c ih =>
    intro x y hxy hsub
    have hval_c : c.IsValid := ⟨hval.1.2, hval.2.2⟩
    have hc_card : c.rootVars.card ≤ 2 := c.card_rootVars_le_two hval_c.1 hbin
    rcases exists_var_bijection_fixing hval.1.1 hc_card hsub hxy with ⟨π, hπ_fix, hπ_img⟩
    have hxy' : π.symm x ≠ π.symm y := fun h => hxy (π.symm.injective h)
    have hc_sub : c.rootVars ⊆ {π.symm x, π.symm y} := by
      intro w hw
      have hmem := hπ_img (Finset.mem_image_of_mem π hw)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · have hw' : w = π.symm x := by rw [← h1, Equiv.symm_apply_apply]
        exact hw' ▸ Finset.mem_insert_self ..
      · have h2' := Finset.mem_singleton.mp h2
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
          rw [← h2', Equiv.symm_apply_apply]))
    rcases ih hval_c hfg hbin hov hxy' hc_sub with
      ⟨ψ, hψ_s, hψ_ov, hψ_all, hψ_fv, hψ_eq⟩
    let ys := (c.rootVars \ vs).toList
    let φ := FOFormula.exList (ys.map π) (ψ.renameVar π)
    have hφ_all : φ.allVars ⊆ {x, y} := by
      rw [FOFormula.exList_allVars, FOFormula.renameVar_allVars]
      refine Finset.union_subset ?_ ?_
      · intro w hw
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨u, hu, rfl⟩
        exact hπ_img (Finset.mem_image_of_mem π (Finset.mem_sdiff.mp (Finset.mem_toList.mp hu)).1)
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        rcases Finset.mem_insert.mp (hψ_all hu) with rfl | hu'
        · simp
        · rw [Finset.mem_singleton.mp hu']; simp
    have hφ_fv : φ.freeVars = vs := by
      rw [FOFormula.exList_freeVars, FOFormula.renameVar_freeVars_of_inj π.injective, hψ_fv]
      ext w; simp only [Finset.mem_sdiff, Finset.mem_image, List.mem_toFinset, List.mem_map, ys,
        Finset.mem_toList]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        have huv : u ∈ vs := by
          by_contra hnu; exact hnot ⟨u, ⟨hu, hnu⟩, rfl⟩
        rwa [hπ_fix u huv]
      · intro hw
        refine ⟨⟨w, hval.1.1 hw, hπ_fix w hw⟩, ?_⟩
        rintro ⟨u, ⟨_, hnu⟩, heq⟩
        have huw : u = w := π.injective (heq.trans (hπ_fix w hw).symm)
        exact hnu (huw ▸ hw)
    refine ⟨φ, ⟨(hψ_s.1.renameVar_of_inj π.injective).exList _,
      (Finset.card_le_card hφ_all).trans (Finset.card_pair hxy).le⟩,
      FOFormula.exList_overVoc _ (FOFormula.renameVar_overVoc π hψ_ov),
      hφ_all, hφ_fv, fun K _ => ?_⟩
    have hproj := lemma_child_formula_projection (Voc := Voc) hval K
    have hex_eq : (FOFormula.exList ys ψ).Equiv K Voc (FOFormula.exList ys c.rootFormula) :=
      FOFormula.equiv_exList ys (hψ_eq K)
    refine ⟨by rw [hφ_fv, GJTTree.rootFormula_freeVars hval.1]; rfl, fun db ν => ?_⟩
    have h1 : φ.eval db ν = (FOFormula.exList ys ψ).eval db (ν ∘ π) := by
      dsimp only [φ]
      rw [← FOFormula.renameVar_exList, FOFormula.eval_renameVar_of_bijective db π.bijective]
    have h2 : (FOFormula.exList ys ψ).eval db (ν ∘ π) = (FOFormula.exList ys ψ).eval db ν := by
      refine FOFormula.eval_congr db fun w hw => ?_
      rw [FOFormula.exList_freeVars, hψ_fv] at hw
      have hwv : w ∈ vs := by
        have hmem := Finset.mem_sdiff.mp hw
        by_contra hnot
        exact hmem.2 (List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hmem.1,
          hnot⟩)))
      simp [Function.comp_apply, hπ_fix w hwv]
    rw [h1, h2, hex_eq.2 db ν, ← hproj.2 db ν]
  | binary vs c₁ c₂ ih₁ ih₂ =>
    intro x y hxy hsub
    have hval₁ : c₁.IsValid := ⟨hval.1.2.1, hval.2.2.2.2.1⟩
    have hval₂ : c₂.IsValid := ⟨hval.1.2.2, hval.2.2.2.2.2⟩
    have hbin₁ : c₁.IsBinary := fun a ha => hbin a (List.mem_append_left _ ha)
    have hbin₂ : c₂.IsBinary := fun a ha => hbin a (List.mem_append_right _ ha)
    have hov₁ : c₁.OverVoc Voc := fun a ha => hov a (List.mem_append_left _ ha)
    have hov₂ : c₂.OverVoc Voc := fun a ha => hov a (List.mem_append_right _ ha)
    have heq₁ : c₁.rootVars = vs := hfg.1
    have heq₂ : c₂.rootVars = vs := hfg.2.1
    rcases ih₁ hval₁ hfg.2.2.1 hbin₁ hov₁ hxy (heq₁.symm ▸ hsub) with
      ⟨ψ₁, hs₁, hovf₁, hall₁, hfv₁, hq₁⟩
    rcases ih₂ hval₂ hfg.2.2.2 hbin₂ hov₂ hxy (heq₂.symm ▸ hsub) with
      ⟨ψ₂, hs₂, hovf₂, hall₂, hfv₂, hq₂⟩
    have hall : (FOFormula.and ψ₁ ψ₂).allVars ⊆ {x, y} := Finset.union_subset hall₁ hall₂
    have hfv_eq : ψ₁.freeVars = ψ₂.freeVars := by rw [hfv₁, hfv₂, heq₁, heq₂]
    have hfv : (FOFormula.and ψ₁ ψ₂).freeVars = vs := by
      rw [FOFormula.freeVars_and, hfv₁, hfv₂, heq₁, heq₂, Finset.union_idempotent]
    refine ⟨.and ψ₁ ψ₂, ⟨.and hs₁.1 hs₂.1 hfv_eq,
        (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩,
      ⟨hovf₁, hovf₂⟩, hall, hfv, fun K _ => ?_⟩
    exact FOFormula.equiv_trans (FOFormula.equiv_and (hq₁ K) (hq₂ K))
      (FOFormula.equiv_symm
        (lemma_children_formulas_conjunction (Voc := Voc) hval heq₁.subset heq₂.subset K))

/-- **Lemma (`lemma:from-rooted-query-plans-to-foSimp-formulas`)**: Every binary guarded rooted
query plan `(T, r)` over `Voc` has an equivalent `simple-FO^∧_2` formula over `Voc` whose variables
all lie in any chosen 2-variable set `{x, y} ⊇ var(r)`. -/
public theorem lemma_from_rooted_query_plans_to_foSimp_formulas (t : GJTTree arity C)
    (hval : t.IsValidGuarded) (hbin : t.IsBinary) (hov : t.OverVoc Voc)
    {x y : Var} (hxy : x ≠ y) (hsub : t.rootVars ⊆ {x, y}) :
    ∃ φ : FOFormula arity C,
      φ.IsSimpleFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧ φ.freeVars = t.rootVars ∧
      ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc t.rootFormula := by
  have hval_fg : t.fullGuarded.IsValid :=
    ⟨(t.fullGuarded_isGuarded hval.1).isGuardValid, t.fullGuarded_isConnected hval.1 hval.2⟩
  have hbin_fg : t.fullGuarded.IsBinary := fun a ha => hbin a (t.fullGuarded_atoms ▸ ha)
  have hov_fg : t.fullGuarded.OverVoc Voc := fun a ha => hov a (t.fullGuarded_atoms ▸ ha)
  rcases fullGuarded_gjt_to_simpleFO2 t.fullGuarded hval_fg t.fullGuarded_isFullGuarded
      hbin_fg hov_fg hxy (t.fullGuarded_rootVars ▸ hsub) with ⟨φ, hs, hovf, hall, hfv, heq⟩
  refine ⟨φ, hs, hovf, hall, t.fullGuarded_rootVars ▸ hfv, fun K _ => ?_⟩
  refine FOFormula.equiv_trans (heq K) ?_
  refine ⟨by rw [GJTTree.rootFormula_freeVars hval_fg.1,
      GJTTree.rootFormula_freeVars hval.1.isGuardValid, t.fullGuarded_rootVars], fun db ν => ?_⟩
  simp only [GJTTree.rootFormula_eq, t.fullGuarded_allVars, t.fullGuarded_rootVars,
    t.fullGuarded_atoms]

omit [DecidableEq R] [DecidableEq C] in
/-- Every frontier tree `t` of a guarded `ConnexTree ct` satisfies `ct.toGJT.rootVars ⊆ t.rootVars`,
`t.rootVars ⊆ ct.toGJT.allVars`, and `t.IsGuarded`. -/
public theorem ConnexTree.guarded_frontierTrees_props {ct : ConnexTree arity C}
    (hg : ct.toGJT.IsGuarded) :
    ∀ t ∈ ct.frontierTrees,
      ct.toGJT.rootVars ⊆ t.rootVars ∧ t.rootVars ⊆ ct.toGJT.allVars ∧ t.IsGuarded := by
  induction ct with
  | frontier t =>
    intro u hu
    rw [ConnexTree.frontierTrees_frontier, List.mem_singleton] at hu; subst hu
    exact ⟨Finset.Subset.refl _, GJTTree.rootVars_subset_allVars u, hg⟩
  | unary vs c ih =>
    intro u hu
    rcases ih hg.2 u hu with ⟨hroot, hall, hgu⟩
    exact ⟨hg.1.trans hroot, hall.trans Finset.subset_union_right, hgu⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    intro u hu
    rcases List.mem_append.mp hu with h₁ | h₂
    · rcases ih₁ hg.2.2.1 u h₁ with ⟨hroot, hall, hgu⟩
      exact ⟨hg.1.trans hroot,
        hall.trans (Finset.subset_union_right.trans Finset.subset_union_left), hgu⟩
    · rcases ih₂ hg.2.2.2 u h₂ with ⟨hroot, hall, hgu⟩
      exact ⟨hg.2.1.trans hroot, hall.trans Finset.subset_union_right, hgu⟩

omit [DecidableEq R] [DecidableEq C] in
/-- Core structural dichotomy for guarded binary query plans: if `ct` is a valid guarded
`ConnexTree` with `ct.connexVars ⊆ {x, y}` (`x ≠ y`), then its frontier cannot simultaneously
contain trees with root sets `{x, y}`, `{x}`, and `{y}`. -/
public theorem ConnexTree.guarded_frontier_no_three_types (ct : ConnexTree arity C)
    (hval : ct.IsValidGuarded) {x y : Var} (hxy : x ≠ y) :
    ¬ (∃ t₁ ∈ ct.frontierTrees, ∃ t₂ ∈ ct.frontierTrees, ∃ t₃ ∈ ct.frontierTrees,
        t₁.rootVars = {x, y} ∧ t₂.rootVars = {x} ∧ t₃.rootVars = {y}) := by
  induction ct with
  | frontier t =>
    rintro ⟨t₁, h₁, t₂, h₂, t₃, h₃, _, hr₂, hr₃⟩
    rw [ConnexTree.frontierTrees_frontier, List.mem_singleton] at h₂ h₃
    subst h₂; subst h₃
    have hxy_eq : ({x} : Finset Var) = {y} := hr₂.symm.trans hr₃
    exact hxy (Finset.singleton_injective hxy_eq)
  | unary vs c ih =>
    exact ih ⟨hval.1.2, hval.2.2⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    rintro ⟨t₁, h₁, t₂, h₂, t₃, h₃, hr₁, hr₂, hr₃⟩
    have hg := hval.1
    have hc := hval.2
    have hvs_empty : vs = ∅ := by
      have hsub₂ : vs ⊆ {x} := hr₂ ▸ (ConnexTree.guarded_frontierTrees_props hg t₂ h₂).1
      have hsub₃ : vs ⊆ {y} := hr₃ ▸ (ConnexTree.guarded_frontierTrees_props hg t₃ h₃).1
      ext w; simp only [Finset.notMem_empty, iff_false]
      intro hw
      exact hxy ((Finset.mem_singleton.mp (hsub₂ hw)).symm.trans
        (Finset.mem_singleton.mp (hsub₃ hw)))
    have hdisj : Disjoint c₁.toGJT.allVars c₂.toGJT.allVars := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hwvs : w ∈ vs := hc.2.2.1 (Finset.mem_inter.mpr ⟨hw₁, hw₂⟩)
      rw [hvs_empty] at hwvs; exact Finset.notMem_empty w hwvs
    have hval₁ : c₁.IsValidGuarded := ⟨hg.2.2.1, hc.2.2.2.1⟩
    have hval₂ : c₂.IsValidGuarded := ⟨hg.2.2.2, hc.2.2.2.2⟩
    rcases List.mem_append.mp h₁ with h1₁ | h1₂
    · have hxy_c₁ : {x, y} ⊆ c₁.toGJT.allVars :=
        hr₁ ▸ (ConnexTree.guarded_frontierTrees_props hg.2.2.1 t₁ h1₁).2.1
      have h2₁ : t₂ ∈ c₁.frontierTrees :=
        (List.mem_append.mp h₂).resolve_right fun h2₂ => by
          have hx₂ : x ∈ c₂.toGJT.allVars :=
            (ConnexTree.guarded_frontierTrees_props hg.2.2.2 t₂ h2₂).2.1
              (hr₂ ▸ Finset.mem_singleton_self x)
          exact Finset.disjoint_left.mp hdisj (hxy_c₁ (Finset.mem_insert_self x {y})) hx₂
      have h3₁ : t₃ ∈ c₁.frontierTrees :=
        (List.mem_append.mp h₃).resolve_right fun h3₂ => by
          have hy₂ : y ∈ c₂.toGJT.allVars :=
            (ConnexTree.guarded_frontierTrees_props hg.2.2.2 t₃ h3₂).2.1
              (hr₃ ▸ Finset.mem_singleton_self y)
          exact Finset.disjoint_left.mp hdisj
            (hxy_c₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hy₂
      exact ih₁ hval₁ ⟨t₁, h1₁, t₂, h2₁, t₃, h3₁, hr₁, hr₂, hr₃⟩
    · have hxy_c₂ : {x, y} ⊆ c₂.toGJT.allVars :=
        hr₁ ▸ (ConnexTree.guarded_frontierTrees_props hg.2.2.2 t₁ h1₂).2.1
      have h2₂ : t₂ ∈ c₂.frontierTrees :=
        (List.mem_append.mp h₂).resolve_left fun h2₁ => by
          have hx₁ : x ∈ c₁.toGJT.allVars :=
            (ConnexTree.guarded_frontierTrees_props hg.2.2.1 t₂ h2₁).2.1
              (hr₂ ▸ Finset.mem_singleton_self x)
          exact Finset.disjoint_left.mp hdisj hx₁ (hxy_c₂ (Finset.mem_insert_self x {y}))
      have h3₂ : t₃ ∈ c₂.frontierTrees :=
        (List.mem_append.mp h₃).resolve_left fun h3₁ => by
          have hy₁ : y ∈ c₁.toGJT.allVars :=
            (ConnexTree.guarded_frontierTrees_props hg.2.2.1 t₃ h3₁).2.1
              (hr₃ ▸ Finset.mem_singleton_self y)
          exact Finset.disjoint_left.mp hdisj hy₁
            (hxy_c₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      exact ih₂ hval₂ ⟨t₁, h1₂, t₂, h2₂, t₃, h3₂, hr₁, hr₂, hr₃⟩

/-- Helper: convert a list of guarded valid binary `GJTTree`s with roots in `{x, y}` into a list
of `simple-FO^∧_2` formulas matching each tree's `rootVars` and `rootFormula`. -/
private theorem guarded_gjt_list_to_simpleFO2 (ts : List (GJTTree arity C))
    {x y : Var} (hxy : x ≠ y)
    (hts : ∀ t ∈ ts, t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars ⊆ {x, y}) :
    ∃ fs : List (FOFormula arity C),
      fs.length = ts.length ∧
      (∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧
        ∃ t ∈ ts, f.freeVars = t.rootVars) ∧
      (ts ≠ [] → ∀ (K : Type) [CommSemiring K],
        (FOFormula.bigAnd fs).Equiv K Voc (FOFormula.bigAnd (ts.map GJTTree.rootFormula))) := by
  induction ts with
  | nil =>
    exact ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil), fun h => absurd rfl h⟩
  | cons t rest ih =>
    rcases hts t (List.mem_cons_self ..) with ⟨hv, hb, ho, hsub⟩
    rcases lemma_from_rooted_query_plans_to_foSimp_formulas t hv hb ho hxy hsub with
      ⟨f, hfs, hfov, hfall, hffv, hfeq⟩
    rcases ih (fun u hu => hts u (List.mem_cons_of_mem _ hu)) with ⟨fs', hlen', hprops', heq'⟩
    refine ⟨f :: fs', by simp [hlen'], fun g hg => ?_, fun _ K _ => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hfs, hfov, hfall, t, List.mem_cons_self .., hffv⟩
      · rcases hprops' g hg' with ⟨h1, h2, h3, u, hu, hfv⟩
        exact ⟨h1, h2, h3, u, List.mem_cons_of_mem _ hu, hfv⟩
    · cases rest with
      | nil =>
        have hnil : fs' = [] := List.eq_nil_of_length_eq_zero hlen'
        subst hnil
        simpa using hfeq K
      | cons t₂ rest' =>
        have hne_fs' : fs' ≠ [] := by
          intro h; rw [h] at hlen'; simp at hlen'
        cases hfs'_eq : fs' with
        | nil => exact absurd hfs'_eq hne_fs'
        | cons g gs =>
          have hstep := heq' (List.cons_ne_nil t₂ rest') K
          rw [hfs'_eq] at hstep
          simpa using FOFormula.equiv_and (hfeq K) hstep

/-- **Proposition (`prop:from-query-plans-to-foTwoH-formulas`)**: For every valid guarded binary
query plan `(T, N)` over `Voc` with `|var(N)| ≤ 2`, there exists an `h-FO^∧_2` (`IsHierFO2`)
formula over `Voc` equivalent to `φ[T, N]` over every `CommSemiring K`. -/
public theorem prop_from_query_plans_to_foTwoH_formulas (ct : ConnexTree arity C)
    (hval : ct.IsValidGuarded) (hbin : ct.toGJT.IsBinary) (hov : ct.toGJT.OverVoc Voc)
    (hcard : ct.connexVars.card ≤ 2) :
    ∃ ψ : FOFormula arity C,
      ψ.IsHierFO2 ∧ ψ.OverVoc Voc ∧ ψ.freeVars = ct.connexVars ∧
      ∀ (K : Type) [CommSemiring K], ψ.Equiv K Voc ct.formula := by
  have hval_ct : ct.IsValid := ⟨hval.1.isGuardValid, hval.2⟩
  rcases exists_pair_superset ct.connexVars hcard with ⟨x, y, hxy, hsub⟩
  have hts : ∀ t ∈ ct.frontierTrees,
      t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars ⊆ {x, y} := by
    intro t ht
    rcases ConnexTree.frontierTrees_props hval_ct hbin hov t ht with ⟨hv, hb, ho, hs⟩
    have hg := (ConnexTree.guarded_frontierTrees_props hval.1 t ht).2.2
    exact ⟨⟨hg, hv.2⟩, hb, ho, hs.trans hsub⟩
  rcases guarded_gjt_list_to_simpleFO2 ct.frontierTrees hxy hts with
    ⟨fs, hlen, hprops, heq_list⟩
  have hne_ts : ct.frontierTrees ≠ [] := ct.frontierTrees_nonempty
  have hne_fs : fs ≠ [] := fun h => hne_ts (List.eq_nil_of_length_eq_zero (by rw [← hlen, h]; rfl))
  let ψ := FOFormula.bigAnd fs
  have hψ_all : ψ.allVars ⊆ {x, y} := by
    intro w hw
    rcases (FOFormula.mem_bigAnd_allVars hne_fs).mp hw with ⟨f, hf, hwf⟩
    exact (hprops f hf).2.2.1 hwf
  have hψ_card : ψ.allVars.card ≤ 2 :=
    (Finset.card_le_card hψ_all).trans (Finset.card_pair hxy).le
  have hψ_ov : ψ.OverVoc Voc :=
    (FOFormula.bigAnd_overVoc hne_fs).mpr (fun f hf => (hprops f hf).2.1)
  have hψ_eq : ∀ (K : Type) [CommSemiring K], ψ.Equiv K Voc ct.formula := fun K _ =>
    FOFormula.equiv_trans (heq_list hne_ts K)
      (FOFormula.equiv_symm
        (lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
          (Voc := Voc) ct hval_ct K))
  have hψ_fv : ψ.freeVars = ct.connexVars :=
    (hψ_eq ℕ).1.trans (ConnexTree.formula_freeVars hval_ct.1)
  have hhier : ψ.IsHierFO2 := by
    refine ⟨fs, hne_fs, rfl, fun f hf => (hprops f hf).1, hψ_card, fun u v hu hv => ?_⟩
    by_cases huv : u = v
    · left; intro f _ huf; exact huv ▸ huf
    · have hu_xy : u ∈ ({x, y} : Finset Var) := hsub (hψ_fv ▸ hu)
      have hv_xy : v ∈ ({x, y} : Finset Var) := hsub (hψ_fv ▸ hv)
      have hpair_uv : ({u, v} : Finset Var) = {x, y} := by
        rcases Finset.mem_insert.mp hu_xy with hux | hu'
        · rcases Finset.mem_insert.mp hv_xy with hvx | hv'
          · exact absurd (hux.trans hvx.symm) huv
          · rw [hux, Finset.mem_singleton.mp hv']
        · have huy : u = y := Finset.mem_singleton.mp hu'
          rcases Finset.mem_insert.mp hv_xy with hvx | hv'
          · rw [huy, hvx, Finset.pair_comm]
          · exact absurd (huy.trans (Finset.mem_singleton.mp hv').symm) huv
      have hno3 := ConnexTree.guarded_frontier_no_three_types ct hval hxy
      by_cases h1 : ∃ f ∈ fs, f.freeVars = {x, y}
      · by_cases h2 : ∃ f ∈ fs, f.freeVars = {x}
        · have hno_y : ∀ f ∈ fs, f.freeVars ≠ {y} := fun f hf hfy => by
            rcases h1 with ⟨f₁, hf₁, hfv₁⟩
            rcases h2 with ⟨f₂, hf₂, hfv₂⟩
            rcases (hprops f₁ hf₁).2.2.2 with ⟨t₁, ht₁, he₁⟩
            rcases (hprops f₂ hf₂).2.2.2 with ⟨t₂, ht₂, he₂⟩
            rcases (hprops f hf).2.2.2 with ⟨t₃, ht₃, he₃⟩
            exact hno3 ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, he₁.symm.trans hfv₁,
              he₂.symm.trans hfv₂, he₃.symm.trans hfy⟩
          have hy_imp_x : ∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars := by
            intro f hf hyf
            by_contra hnx
            apply hno_y f hf
            ext w; simp only [Finset.mem_singleton]
            constructor
            · intro hw
              have hw_xy := (hprops f hf).2.2.1 (FOFormula.freeVars_subset_allVars f hw)
              rcases Finset.mem_insert.mp hw_xy with rfl | hwy
              · exact absurd hw hnx
              · exact Finset.mem_singleton.mp hwy
            · rintro rfl; exact hyf
          rcases Finset.mem_insert.mp hu_xy with rfl | hu'
          · right; left
            have hvy : v = y := by
              rcases Finset.mem_insert.mp hv_xy with rfl | hv'
              · exact absurd rfl huv
              · exact Finset.mem_singleton.mp hv'
            exact hvy ▸ hy_imp_x
          · left
            have huy : u = y := Finset.mem_singleton.mp hu'
            have hvx : v = x := by
              rcases Finset.mem_insert.mp hv_xy with rfl | hv'
              · rfl
              · exact absurd (huy.trans (Finset.mem_singleton.mp hv').symm) huv
            exact huy ▸ hvx ▸ hy_imp_x
        · have hx_imp_y : ∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars := by
            intro f hf hxf
            by_contra hny
            apply h2; refine ⟨f, hf, ?_⟩
            ext w; simp only [Finset.mem_singleton]
            constructor
            · intro hw
              have hw_xy := (hprops f hf).2.2.1 (FOFormula.freeVars_subset_allVars f hw)
              rcases Finset.mem_insert.mp hw_xy with rfl | hwy
              · rfl
              · exact absurd (Finset.mem_singleton.mp hwy ▸ hw) hny
            · rintro rfl; exact hxf
          rcases Finset.mem_insert.mp hu_xy with rfl | hu'
          · left
            have hvy : v = y := by
              rcases Finset.mem_insert.mp hv_xy with rfl | hv'
              · exact absurd rfl huv
              · exact Finset.mem_singleton.mp hv'
            exact hvy ▸ hx_imp_y
          · right; left
            have huy : u = y := Finset.mem_singleton.mp hu'
            have hvx : v = x := by
              rcases Finset.mem_insert.mp hv_xy with rfl | hv'
              · rfl
              · exact absurd (huy.trans (Finset.mem_singleton.mp hv').symm) huv
            exact huy ▸ hvx ▸ hx_imp_y
      · right; right
        intro f hf ⟨huf, hvf⟩
        apply h1; refine ⟨f, hf, ?_⟩
        refine Finset.Subset.antisymm
          ((FOFormula.freeVars_subset_allVars f).trans (hprops f hf).2.2.1) ?_
        rw [← hpair_uv]
        exact Finset.insert_subset_iff.mpr ⟨huf, Finset.singleton_subset_iff.mpr hvf⟩
  exact ⟨ψ, hhier, hψ_ov, hψ_fv, hψ_eq⟩

end GuardedQPToFO2H

section FO2HToGuardedQP

variable {R C : Type*} {arity : R → ℕ}
variable [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- **Lemma (`lemma:from-foSimple-formulas-to-query-plans`)**: Every `simple-FO^∧_2` formula
(in fact every `IsSimpleFO2Core` formula) over `Voc` has an equivalent binary valid guarded rooted
query plan `(T, r)` over `Voc` with `var(r) = free(φ)`. -/
public theorem lemma_from_foSimple_formulas_to_query_plans (φ : FOFormula arity C)
    (hs : φ.IsSimpleFO2Core) (hov : φ.OverVoc Voc) :
    ∃ t : GJTTree arity C,
      t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars = φ.freeVars ∧
      ∀ (K : Type) [CommSemiring K], t.rootFormula.Equiv K Voc φ := by
  induction hs with
  | rel hb =>
    rename_i r args
    let t : GJTTree arity C := .leaf (.rel r args)
    have hrf : t.rootFormula = .rel r args := by
      simp [t, GJTTree.rootFormula_eq,
        CQAtom.toFormula_eq]
    exact ⟨t, ⟨trivial, trivial⟩, fun a ha => by
        rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; exact hb,
      fun a ha => by rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; exact hov,
      rfl, fun K _ => ⟨by rw [hrf], fun _ _ => by rw [hrf]⟩⟩
  | le x c =>
    let t : GJTTree arity C := .leaf (.le x c)
    have hrf : t.rootFormula = .le x c := by
      simp [t, GJTTree.rootFormula_eq,
        CQAtom.toFormula_eq]
    exact ⟨t, ⟨trivial, trivial⟩, fun a ha => by
        rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; trivial,
      fun a ha => by rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; exact hov,
      rfl, fun K _ => ⟨by rw [hrf], fun _ _ => by rw [hrf]⟩⟩
  | @ex y φ₁ _ ih =>
    rcases ih hov with ⟨t₁, hv₁, hb₁, ho₁, hr₁, heq₁⟩
    by_cases hy : y ∈ φ₁.freeVars
    · let t : GJTTree arity C := .unary (t₁.rootVars.erase y) t₁
      have hsub : t₁.rootVars.erase y ⊆ t₁.rootVars := Finset.erase_subset y _
      have hg : t.IsGuarded := ⟨hsub, hv₁.1⟩
      have hc : t.IsConnected := ⟨fun w hw => hsub (Finset.mem_inter.mp hw).1, hv₁.2⟩
      have hval : t.IsValid := ⟨hg.isGuardValid, hc⟩
      have hrv : t.rootVars = (FOFormula.ex y φ₁).freeVars := by
        change t₁.rootVars.erase y = φ₁.freeVars.erase y; rw [hr₁]
      refine ⟨t, ⟨hg, hc⟩, hb₁, ho₁, hrv, fun K _ => ?_⟩
      have hproj := lemma_child_formula_projection (Voc := Voc) hval K
      have hsdiff : t₁.rootVars \ t₁.rootVars.erase y = {y} := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, hnot⟩
          by_contra hne; exact hnot ⟨hne, hw⟩
        · rintro rfl; exact ⟨hr₁ ▸ hy, fun h => h.1 rfl⟩
      have hlist : (t₁.rootVars \ t₁.rootVars.erase y).toList = [y] := by
        rw [hsdiff]; exact Finset.toList_singleton y
      have hproj' : t.rootFormula.Equiv K Voc (.ex y t₁.rootFormula) := by
        change t.rootFormula.Equiv K Voc
          (FOFormula.exList (t₁.rootVars \ t₁.rootVars.erase y).toList t₁.rootFormula) at hproj
        rw [hlist] at hproj
        exact hproj
      exact FOFormula.equiv_trans hproj' (FOFormula.equiv_ex y (heq₁ K))
    · refine ⟨t₁, hv₁, hb₁, ho₁, by
        rw [hr₁, FOFormula.freeVars_ex, Finset.erase_eq_of_notMem hy], fun K _ => ?_⟩
      refine ⟨by rw [GJTTree.rootFormula_freeVars hv₁.1.isGuardValid, hr₁, FOFormula.freeVars_ex,
          Finset.erase_eq_of_notMem hy], fun db ν => ?_⟩
      rw [(heq₁ K).2 db ν]; simp [hy]
  | @and φ₁ φ₂ _ _ hfv_eq ih₁ ih₂ =>
    rcases ih₁ hov.1 with ⟨t₁, hv₁, hb₁, ho₁, hr₁, heq₁⟩
    rcases ih₂ hov.2 with ⟨t₂, hv₂, hb₂, ho₂, hr₂, heq₂⟩
    have hreq : t₁.rootVars = t₂.rootVars := by rw [hr₁, hr₂, hfv_eq]
    rcases gjt_mergeSub (Voc := Voc) t₁ t₂ ⟨hv₁.1.isGuardValid, hv₁.2⟩
        ⟨hv₂.1.isGuardValid, hv₂.2⟩ hb₁ hb₂ ho₁ ho₂ hreq.subset with
      ⟨t, hvt, hgt, hbt, hot, hrt, hmeq⟩
    refine ⟨t, ⟨hgt hv₁.1 hv₂.1 hreq, hvt.2⟩, hbt, hot, ?_, fun K _ => ?_⟩
    · rw [hrt, hr₂, FOFormula.freeVars_and, hfv_eq, Finset.union_idempotent]
    · exact FOFormula.equiv_trans (hmeq K) (FOFormula.equiv_and (heq₁ K) (heq₂ K))

/-- Merge a nonempty list of `simple-FO^∧_2` formulas that all share the same `freeVars = s` into
a single valid guarded binary `GJTTree` with `rootVars = s`. -/
private theorem merge_same_freeVars_simple (fs : List (FOFormula arity C)) (hne : fs ≠ [])
    (s : Finset Var) (hfs : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.freeVars = s) :
    ∃ t : GJTTree arity C,
      t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars = s ∧
      ∀ (K : Type) [CommSemiring K], t.rootFormula.Equiv K Voc (FOFormula.bigAnd fs) := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    rcases hfs f (List.mem_cons_self ..) with ⟨hfs1, hfov1, hffv1⟩
    rcases lemma_from_foSimple_formulas_to_query_plans f hfs1.1 hfov1 with
      ⟨t₁, hv₁, hb₁, ho₁, hr₁, heq₁⟩
    cases rest with
    | nil =>
      exact ⟨t₁, hv₁, hb₁, ho₁, hr₁.trans hffv1, fun K _ => heq₁ K⟩
    | cons g rest' =>
      rcases ih (List.cons_ne_nil g rest') (fun u hu => hfs u (List.mem_cons_of_mem _ hu)) with
        ⟨t₂, hv₂, hb₂, ho₂, hr₂, heq₂⟩
      have hreq : t₁.rootVars = t₂.rootVars := by rw [hr₁, hffv1, hr₂]
      rcases gjt_mergeSub (Voc := Voc) t₁ t₂ ⟨hv₁.1.isGuardValid, hv₁.2⟩
          ⟨hv₂.1.isGuardValid, hv₂.2⟩ hb₁ hb₂ ho₁ ho₂ hreq.subset with
        ⟨t, hvt, hgt, hbt, hot, hrt, hmeq⟩
      refine ⟨t, ⟨hgt hv₁.1 hv₂.1 hreq, hvt.2⟩, hbt, hot, hrt.trans hr₂, fun K _ => ?_⟩
      simpa using
        FOFormula.equiv_trans (hmeq K) (FOFormula.equiv_and (heq₁ K) (heq₂ K))

/-- Combine two valid guarded binary `GJTTree`s `t₁, t₂` into a valid guarded binary `ConnexTree`
with root `t₁.rootVars ∩ t₂.rootVars` and connex variables `t₁.rootVars ∪ t₂.rootVars`. -/
private theorem guarded_connex_pair (t₁ t₂ : GJTTree arity C)
    (hv₁ : t₁.IsValidGuarded) (hv₂ : t₂.IsValidGuarded)
    (hb₁ : t₁.IsBinary) (hb₂ : t₂.IsBinary)
    (ho₁ : t₁.OverVoc Voc) (ho₂ : t₂.OverVoc Voc) :
    ∃ ct : ConnexTree arity C,
      ct.IsValidGuarded ∧ ct.toGJT.IsBinary ∧ ct.toGJT.OverVoc Voc ∧
      ct.toGJT.rootVars = t₁.rootVars ∩ t₂.rootVars ∧
      ct.connexVars = t₁.rootVars ∪ t₂.rootVars ∧
      ∀ (K : Type) [CommSemiring K],
        ct.formula.Equiv K Voc (.and t₁.rootFormula t₂.rootFormula) := by
  rcases gjt_alphaDisjoint (Voc := Voc) t₁ ⟨hv₁.1.isGuardValid, hv₁.2⟩ t₂.allVars with
    ⟨u₁, huv₁, hug₁, hub₁, huov₁, hur₁, hdisj₁, hequ₁⟩
  rcases gjt_alphaDisjoint (Voc := Voc) t₂ ⟨hv₂.1.isGuardValid, hv₂.2⟩ u₁.allVars with
    ⟨u₂, huv₂, hug₂, hub₂, huov₂, hur₂, hdisj₂, hequ₂⟩
  let vs := t₁.rootVars ∩ t₂.rootVars
  let ct : ConnexTree arity C := .binary vs (.frontier u₁) (.frontier u₂)
  have hsub₁ : vs ⊆ u₁.rootVars := hur₁.symm ▸ Finset.inter_subset_left
  have hsub₂ : vs ⊆ u₂.rootVars := hur₂.symm ▸ Finset.inter_subset_right
  have hg : ct.toGJT.IsGuarded := ⟨hsub₁, hsub₂, hug₁ hv₁.1, hug₂ hv₂.1⟩
  have hrip : u₁.allVars ∩ u₂.allVars ⊆ vs := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hw₁, hw₂⟩
    have hwr₂ : w ∈ u₂.rootVars := by
      by_contra hnot
      exact Finset.disjoint_left.mp hdisj₂ (Finset.mem_sdiff.mpr ⟨hw₂, hnot⟩) hw₁
    have hwr₁ : w ∈ u₁.rootVars := by
      by_contra hnot
      exact Finset.disjoint_left.mp hdisj₁ (Finset.mem_sdiff.mpr ⟨hw₁, hnot⟩)
        (t₂.rootVars_subset_allVars (hur₂ ▸ hwr₂))
    exact Finset.mem_inter.mpr ⟨hur₁ ▸ hwr₁, hur₂ ▸ hwr₂⟩
  have hc : ct.toGJT.IsConnected :=
    ⟨fun w hw => hsub₁ (Finset.mem_inter.mp hw).1,
     fun w hw => hsub₂ (Finset.mem_inter.mp hw).1,
     hrip, huv₁.2, huv₂.2⟩
  have hval_ct : ct.IsValid := ⟨hg.isGuardValid, hc⟩
  have hbin_ct : ct.toGJT.IsBinary := fun a ha => by
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact hub₁ hb₁ a ha₁
    · exact hub₂ hb₂ a ha₂
  have hov_ct : ct.toGJT.OverVoc Voc := fun a ha => by
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact huov₁ ho₁ a ha₁
    · exact huov₂ ho₂ a ha₂
  have hcon : ct.connexVars = t₁.rootVars ∪ t₂.rootVars := by
    simp only [ct, ConnexTree.connexVars_frontier,
      ConnexTree.connexVars_binary, hur₁, hur₂, vs]
    ext w; simp only [Finset.mem_union, Finset.mem_inter]; tauto
  refine ⟨ct, ⟨hg, hc⟩, hbin_ct, hov_ct, rfl, hcon, fun K _ => ?_⟩
  have hfront := lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
    (Voc := Voc) ct hval_ct K
  refine FOFormula.equiv_trans hfront ?_
  simp only [ct, ConnexTree.frontierTrees_frontier,
    ConnexTree.frontierTrees_binary, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, FOFormula.bigAnd_singleton, FOFormula.bigAnd_cons_cons]
  exact FOFormula.equiv_and (hequ₁ K) (hequ₂ K)

/-- Attach a closed (`rootVars = ∅`) valid guarded binary `GJTTree t₀` to any valid guarded binary
`ConnexTree c` via a root `.binary ∅ c (.frontier u₀)`. -/
private theorem guarded_connex_attach_closed (c : ConnexTree arity C) (t₀ : GJTTree arity C)
    (hvc : c.IsValidGuarded) (hv₀ : t₀.IsValidGuarded)
    (hbc : c.toGJT.IsBinary) (hb₀ : t₀.IsBinary)
    (hoc : c.toGJT.OverVoc Voc) (ho₀ : t₀.OverVoc Voc)
    (hr₀ : t₀.rootVars = ∅) :
    ∃ ct : ConnexTree arity C,
      ct.IsValidGuarded ∧ ct.toGJT.IsBinary ∧ ct.toGJT.OverVoc Voc ∧
      ct.connexVars = c.connexVars ∧
      ∀ (K : Type) [CommSemiring K],
        ct.formula.Equiv K Voc (.and c.formula t₀.rootFormula) := by
  rcases gjt_alphaDisjoint (Voc := Voc) t₀ ⟨hv₀.1.isGuardValid, hv₀.2⟩ c.toGJT.allVars with
    ⟨u₀, huv₀, hug₀, hub₀, huov₀, hur₀, hdisj₀, hequ₀⟩
  let ct : ConnexTree arity C := .binary ∅ c (.frontier u₀)
  have hu₀_empty : u₀.rootVars = ∅ := hur₀.trans hr₀
  have hdisj : Disjoint c.toGJT.allVars u₀.allVars := by
    rw [Finset.disjoint_left]
    intro w hwc hwu
    have hw_sdiff : w ∈ u₀.allVars \ u₀.rootVars := by
      rw [hu₀_empty, Finset.sdiff_empty]; exact hwu
    exact Finset.disjoint_left.mp hdisj₀ hw_sdiff hwc
  have hg : ct.toGJT.IsGuarded :=
    ⟨Finset.empty_subset _, Finset.empty_subset _, hvc.1, hug₀ hv₀.1⟩
  have hc : ct.toGJT.IsConnected :=
    ⟨by simp, by simp, fun w hw => by
      exact absurd (Finset.mem_inter.mp hw).2
        (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hw).1),
     hvc.2, huv₀.2⟩
  have hval_ct : ct.IsValid := ⟨hg.isGuardValid, hc⟩
  have hval_c : c.IsValid := ⟨hvc.1.isGuardValid, hvc.2⟩
  have hbin_ct : ct.toGJT.IsBinary := fun a ha => by
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact hbc a ha₁
    · exact hub₀ hb₀ a ha₂
  have hov_ct : ct.toGJT.OverVoc Voc := fun a ha => by
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact hoc a ha₁
    · exact huov₀ ho₀ a ha₂
  have hcon : ct.connexVars = c.connexVars := by
    simp [ct, hu₀_empty]
  refine ⟨ct, ⟨hg, hc⟩, hbin_ct, hov_ct, hcon, fun K _ => ?_⟩
  have hfront := lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
    (Voc := Voc) ct hval_ct K
  have hfront_c := lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
    (Voc := Voc) c hval_c K
  refine FOFormula.equiv_trans hfront ?_
  refine ⟨?_, fun db ν => ?_⟩
  · have h1 := hfront.1
    rw [ConnexTree.formula_freeVars hval_ct.1, hcon] at h1
    rw [← h1, FOFormula.freeVars_and, ConnexTree.formula_freeVars hval_c.1,
      GJTTree.rootFormula_freeVars hv₀.1.isGuardValid, hr₀, Finset.union_empty]
  · change (FOFormula.bigAnd ((c.frontierTrees ++ [u₀]).map GJTTree.rootFormula)).eval db ν =
      c.formula.eval db ν * t₀.rootFormula.eval db ν
    have hne_map : c.frontierTrees.map GJTTree.rootFormula ≠ [] := by
      simpa using c.frontierTrees_nonempty
    rw [List.map_append, List.map_singleton,
      FOFormula.bigAnd_eval_append db hne_map (List.cons_ne_nil _ _)]
    simp only [FOFormula.bigAnd_singleton]
    rw [← hfront_c.2 db ν, (hequ₀ K).2 db ν]

private def optGjtVars : Option (GJTTree arity C) → Finset Var
  | some t => t.rootVars
  | none => ∅

private noncomputable def optGjtEval {K : Type*} [CommSemiring K] (db : Database K Voc)
    (ν : Var → ℕ+) : Option (GJTTree arity C) → K
  | some t => t.rootFormula.eval db ν
  | none => 1

private def optConnexVars : Option (ConnexTree arity C) → Finset Var
  | some c => c.connexVars
  | none => ∅

private noncomputable def optConnexEval {K : Type*} [CommSemiring K] (db : Database K Voc)
    (ν : Var → ℕ+) : Option (ConnexTree arity C) → K
  | some c => c.formula.eval db ν
  | none => 1

/-- Combine an optional guarded `ConnexTree` (from the non-closed buckets) and an optional closed
guarded `GJTTree` (from `F_∅`), given at least one is present. -/
private theorem guarded_connex_option_attach
    (o_c : Option (ConnexTree arity C)) (o_0 : Option (GJTTree arity C))
    (h_some : o_c.isSome ∨ o_0.isSome)
    (hc_ok : ∀ c, o_c = some c → c.IsValidGuarded ∧ c.toGJT.IsBinary ∧ c.toGJT.OverVoc Voc)
    (h0_ok : ∀ t₀, o_0 = some t₀ →
      t₀.IsValidGuarded ∧ t₀.IsBinary ∧ t₀.OverVoc Voc ∧ t₀.rootVars = ∅) :
    ∃ ct : ConnexTree arity C,
      ct.IsValidGuarded ∧ ct.toGJT.IsBinary ∧ ct.toGJT.OverVoc Voc ∧
      ct.connexVars = optConnexVars o_c ∧
      ∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
        ct.formula.eval db ν = optConnexEval db ν o_c * optGjtEval db ν o_0 := by
  cases o_c with
  | none =>
    cases o_0 with
    | none => simp at h_some
    | some t₀ =>
      rcases h0_ok t₀ rfl with ⟨hv₀, hb₀, ho₀, hr₀⟩
      refine ⟨.frontier t₀, hv₀, hb₀, ho₀, hr₀, fun K _ db ν => ?_⟩
      simp [optConnexEval, optGjtEval, ConnexTree.formula_eq, GJTTree.rootFormula_eq]
  | some c =>
    rcases hc_ok c rfl with ⟨hvc, hbc, hoc⟩
    cases o_0 with
    | none =>
      refine ⟨c, hvc, hbc, hoc, rfl, fun K _ db ν => ?_⟩
      simp [optConnexEval, optGjtEval]
    | some t₀ =>
      rcases h0_ok t₀ rfl with ⟨hv₀, hb₀, ho₀, hr₀⟩
      rcases guarded_connex_attach_closed c t₀ hvc hv₀ hbc hb₀ hoc ho₀ hr₀ with
        ⟨ct, hv, hb, ho, hcon, heq⟩
      exact ⟨ct, hv, hb, ho, hcon, fun K _ db ν => (heq K).2 db ν⟩

/-- Combine two optional guarded `GJTTree`s into an optional guarded `ConnexTree`. -/
private theorem guarded_connex_option_pair
    (o₁ o₂ : Option (GJTTree arity C))
    (h₁ : ∀ t, o₁ = some t → t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc)
    (h₂ : ∀ t, o₂ = some t → t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc) :
    ∃ o : Option (ConnexTree arity C),
      (o.isSome ↔ o₁.isSome ∨ o₂.isSome) ∧
      (∀ c, o = some c → c.IsValidGuarded ∧ c.toGJT.IsBinary ∧ c.toGJT.OverVoc Voc ∧
        c.connexVars = optGjtVars o₁ ∪ optGjtVars o₂ ∧
        ∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
          c.formula.eval db ν = optGjtEval db ν o₁ * optGjtEval db ν o₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact ⟨none, by simp, fun _ h => by simp at h⟩
    | some t₂ =>
      rcases h₂ t₂ rfl with ⟨hv₂, hb₂, ho₂⟩
      refine ⟨some (.frontier t₂), by simp, fun c hc => ?_⟩
      injection hc with hc; subst hc
      refine ⟨hv₂, hb₂, ho₂, by simp [optGjtVars], fun K _ db ν => ?_⟩
      simp [optGjtEval, ConnexTree.formula_eq, GJTTree.rootFormula_eq]
  | some t₁ =>
    rcases h₁ t₁ rfl with ⟨hv₁, hb₁, ho₁⟩
    cases o₂ with
    | none =>
      refine ⟨some (.frontier t₁), by simp, fun c hc => ?_⟩
      injection hc with hc; subst hc
      refine ⟨hv₁, hb₁, ho₁, by simp [optGjtVars], fun K _ db ν => ?_⟩
      simp [optGjtEval, ConnexTree.formula_eq, GJTTree.rootFormula_eq]
    | some t₂ =>
      rcases h₂ t₂ rfl with ⟨hv₂, hb₂, ho₂⟩
      rcases guarded_connex_pair t₁ t₂ hv₁ hv₂ hb₁ hb₂ ho₁ ho₂ with
        ⟨ct, hv, hb, ho, _, hcon, heq⟩
      refine ⟨some ct, by simp, fun c hc => ?_⟩
      injection hc with hc; subst hc
      exact ⟨hv, hb, ho, hcon, fun K _ db ν => (heq K).2 db ν⟩

/-- Helper: product of a list of semiring values equals the product over a 4-way partition of the
list into disjoint predicates that cover all elements. -/
private theorem list_prod_partition4 {α : Type*} {K : Type*} [CommSemiring K]
    (l : List α) (g : α → K) (p₁ p₂ p₃ p₄ : α → Bool)
    (hcov : ∀ a ∈ l, (p₁ a = true ∧ p₂ a = false ∧ p₃ a = false ∧ p₄ a = false) ∨
                     (p₁ a = false ∧ p₂ a = true ∧ p₃ a = false ∧ p₄ a = false) ∨
                     (p₁ a = false ∧ p₂ a = false ∧ p₃ a = true ∧ p₄ a = false) ∨
                     (p₁ a = false ∧ p₂ a = false ∧ p₃ a = false ∧ p₄ a = true)) :
    (l.map g).prod =
      ((l.filter p₁).map g).prod * ((l.filter p₂).map g).prod *
      ((l.filter p₃).map g).prod * ((l.filter p₄).map g).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hrest := ih (fun b hb => hcov b (List.mem_cons_of_mem _ hb))
    rcases hcov a (List.mem_cons_self ..) with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, h1, h2, h3, h4,
        ↓reduceIte, Bool.false_eq_true, hrest]
      ac_rfl

/-- Build an optional guarded `GJTTree` from a filtered bucket of `simple-FO^∧_2` formulas all
having `freeVars = s`. -/
private theorem bucket_to_option_gjt (fs : List (FOFormula arity C)) (s : Finset Var)
    (hfs : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.freeVars = s) :
    ∃ o : Option (GJTTree arity C),
      (o.isSome ↔ fs ≠ []) ∧
      (∀ t, o = some t → t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars = s) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
        optGjtEval db ν o = (fs.map (fun f => f.eval db ν)).prod) := by
  by_cases hne : fs = []
  · subst hne
    exact ⟨none, by simp, fun _ h => by simp at h, fun _ _ _ _ => rfl⟩
  · rcases merge_same_freeVars_simple fs hne s hfs with ⟨t, hv, hb, ho, hr, heq⟩
    refine ⟨some t, by simp [hne], fun u hu => ?_, fun K _ db ν => ?_⟩
    · injection hu with hu; subst hu; exact ⟨hv, hb, ho, hr⟩
    · change t.rootFormula.eval db ν = (fs.map (fun f => f.eval db ν)).prod
      rw [(heq K).2 db ν, FOFormula.bigAnd_eval db hne ν]

/-- **Proposition (`prop:from-foTwoH-formulas-to-query-plans`)**: For every `h-FO^∧_2`
(`FOFormula.IsHierFO2`) formula `ψ` over `Voc`, there exists a valid guarded binary query plan
`(T, N)` over `Voc` with `var(N) = free(ψ)` whose formula `φ[T, N]` is equivalent to `ψ` over
every `CommSemiring K`. -/
public theorem prop_from_foTwoH_formulas_to_query_plans (ψ : FOFormula arity C)
    (hhier : ψ.IsHierFO2) (hov : ψ.OverVoc Voc) :
    ∃ ct : ConnexTree arity C,
      ct.IsValidGuarded ∧ ct.toGJT.IsBinary ∧ ct.toGJT.OverVoc Voc ∧
      ct.connexVars = ψ.freeVars ∧
      ∀ (K : Type) [CommSemiring K], ct.formula.Equiv K Voc ψ := by
  rcases hhier with ⟨fs, hne, rfl, hsimp, hcard, hcond⟩
  have hov_fs : ∀ f ∈ fs, f.OverVoc Voc := (FOFormula.bigAnd_overVoc hne).mp hov
  have hfv_card : (FOFormula.bigAnd fs).freeVars.card ≤ 2 :=
    (Finset.card_le_card (FOFormula.freeVars_subset_allVars _)).trans hcard
  rcases exists_pair_superset (FOFormula.bigAnd fs).freeVars hfv_card with ⟨x, y, hxy, hsub⟩
  have hf_sub : ∀ f ∈ fs, f.freeVars ⊆ {x, y} := fun f hf w hw =>
    hsub ((FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, hf, hw⟩)
  let p_xy : FOFormula arity C → Bool := fun f => decide (f.freeVars = {x, y})
  let p_x  : FOFormula arity C → Bool := fun f => decide (f.freeVars = {x})
  let p_y  : FOFormula arity C → Bool := fun f => decide (f.freeVars = {y})
  let p_0  : FOFormula arity C → Bool := fun f => decide (f.freeVars = ∅)
  have hcov : ∀ f ∈ fs,
      (p_xy f = true ∧ p_x f = false ∧ p_y f = false ∧ p_0 f = false) ∨
      (p_xy f = false ∧ p_x f = true ∧ p_y f = false ∧ p_0 f = false) ∨
      (p_xy f = false ∧ p_x f = false ∧ p_y f = true ∧ p_0 f = false) ∨
      (p_xy f = false ∧ p_x f = false ∧ p_y f = false ∧ p_0 f = true) := by
    intro f hf
    have hsf := hf_sub f hf
    have hxy_ne_x : ({x, y} : Finset Var) ≠ {x} := fun h => by
      have : y ∈ ({x} : Finset Var) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact hxy (Finset.mem_singleton.mp this).symm
    have hxy_ne_y : ({x, y} : Finset Var) ≠ {y} := fun h => by
      have : x ∈ ({y} : Finset Var) := h ▸ Finset.mem_insert_self x {y}
      exact hxy (Finset.mem_singleton.mp this)
    have hx_ne_y : ({x} : Finset Var) ≠ {y} := fun h => hxy (Finset.singleton_injective h)
    by_cases hx : x ∈ f.freeVars <;> by_cases hy : y ∈ f.freeVars
    · have heq : f.freeVars = {x, y} := Finset.Subset.antisymm hsf
        (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
      left; simp [p_xy, p_x, p_y, p_0, heq, hxy_ne_x, hxy_ne_y]
    · have heq : f.freeVars = {x} := Finset.Subset.antisymm (fun w hw => by
        rcases Finset.mem_insert.mp (hsf hw) with hwx | hwy
        · exact hwx ▸ Finset.mem_singleton_self x
        · exact absurd (Finset.mem_singleton.mp hwy ▸ hw) hy)
        (Finset.singleton_subset_iff.mpr hx)
      right; left; simp [p_xy, p_x, p_y, p_0, heq, hxy_ne_x.symm, hx_ne_y]
    · have heq : f.freeVars = {y} := Finset.Subset.antisymm (fun w hw => by
        rcases Finset.mem_insert.mp (hsf hw) with hwx | hwy
        · exact absurd (hwx ▸ hw) hx
        · exact hwy)
        (Finset.singleton_subset_iff.mpr hy)
      right; right; left; simp [p_xy, p_x, p_y, p_0, heq, hxy_ne_y.symm, hx_ne_y.symm]
    · have heq : f.freeVars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
        rcases Finset.mem_insert.mp (hsf hw) with hwx | hwy
        · exact hx (hwx ▸ hw)
        · exact hy (Finset.mem_singleton.mp hwy ▸ hw)
      right; right; right
      have h1 : (∅ : Finset Var) ≠ {x, y} := (Finset.insert_ne_empty x {y}).symm
      have h2 : (∅ : Finset Var) ≠ {x} := (Finset.singleton_ne_empty x).symm
      have h3 : (∅ : Finset Var) ≠ {y} := (Finset.singleton_ne_empty y).symm
      simp [p_xy, p_x, p_y, p_0, heq, h1, h2, h3]
  let F_xy := fs.filter p_xy
  let F_x  := fs.filter p_x
  let F_y  := fs.filter p_y
  let F_0  := fs.filter p_0
  have hnot_all3 : ¬ (F_xy ≠ [] ∧ F_x ≠ [] ∧ F_y ≠ []) := by
    rintro ⟨h1, h2, h3⟩
    rcases List.exists_mem_of_ne_nil F_xy h1 with ⟨f₁, hf₁⟩
    rcases List.exists_mem_of_ne_nil F_x h2 with ⟨f₂, hf₂⟩
    rcases List.exists_mem_of_ne_nil F_y h3 with ⟨f₃, hf₃⟩
    rw [List.mem_filter] at hf₁ hf₂ hf₃
    have hfv₁ : f₁.freeVars = {x, y} := of_decide_eq_true hf₁.2
    have hfv₂ : f₂.freeVars = {x} := of_decide_eq_true hf₂.2
    have hfv₃ : f₃.freeVars = {y} := of_decide_eq_true hf₃.2
    have hx_big : x ∈ (FOFormula.bigAnd fs).freeVars :=
      (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f₁, hf₁.1, hfv₁ ▸ Finset.mem_insert_self x {y}⟩
    have hy_big : y ∈ (FOFormula.bigAnd fs).freeVars :=
      (FOFormula.mem_bigAnd_freeVars hne).mpr
        ⟨f₁, hf₁.1, hfv₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
    rcases hcond x y hx_big hy_big with hxy' | hyx' | hdisj'
    · have := hxy' f₂ hf₂.1 (hfv₂ ▸ Finset.mem_singleton_self x)
      rw [hfv₂, Finset.mem_singleton] at this; exact hxy this.symm
    · have := hyx' f₃ hf₃.1 (hfv₃ ▸ Finset.mem_singleton_self y)
      rw [hfv₃, Finset.mem_singleton] at this; exact hxy this
    · exact hdisj' f₁ hf₁.1
        ⟨hfv₁ ▸ Finset.mem_insert_self x {y},
         hfv₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
  rcases bucket_to_option_gjt F_xy {x, y} (fun f hf => by
    rw [List.mem_filter] at hf
    exact ⟨hsimp f hf.1, hov_fs f hf.1, of_decide_eq_true hf.2⟩) with ⟨o_xy, hso_xy, hok_xy, hev_xy⟩
  rcases bucket_to_option_gjt F_x {x} (fun f hf => by
    rw [List.mem_filter] at hf
    exact ⟨hsimp f hf.1, hov_fs f hf.1, of_decide_eq_true hf.2⟩) with ⟨o_x, hso_x, hok_x, hev_x⟩
  rcases bucket_to_option_gjt F_y {y} (fun f hf => by
    rw [List.mem_filter] at hf
    exact ⟨hsimp f hf.1, hov_fs f hf.1, of_decide_eq_true hf.2⟩) with ⟨o_y, hso_y, hok_y, hev_y⟩
  rcases bucket_to_option_gjt F_0 ∅ (fun f hf => by
    rw [List.mem_filter] at hf
    exact ⟨hsimp f hf.1, hov_fs f hf.1, of_decide_eq_true hf.2⟩) with ⟨o_0, hso_0, hok_0, hev_0⟩
  have hcombine : ∀ (o₁ o₂ : Option (GJTTree arity C)) (s₁ s₂ : Finset Var)
      (l₁ l₂ : List (FOFormula arity C)),
      (o₁.isSome ↔ l₁ ≠ []) → (o₂.isSome ↔ l₂ ≠ []) →
      (∀ t, o₁ = some t → t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars = s₁) →
      (∀ t, o₂ = some t → t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars = s₂) →
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
        optGjtEval db ν o₁ = (l₁.map (fun f => f.eval db ν)).prod) →
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
        optGjtEval db ν o₂ = (l₂.map (fun f => f.eval db ν)).prod) →
      (l₁ ≠ [] ∨ l₂ ≠ [] ∨ F_0 ≠ []) →
      ((if l₁ ≠ [] then s₁ else ∅) ∪ (if l₂ ≠ [] then s₂ else ∅) = (FOFormula.bigAnd fs).freeVars) →
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
        (fs.map (fun f => f.eval db ν)).prod =
          (l₁.map (fun f => f.eval db ν)).prod * (l₂.map (fun f => f.eval db ν)).prod *
          (F_0.map (fun f => f.eval db ν)).prod) →
      ∃ ct : ConnexTree arity C,
        ct.IsValidGuarded ∧ ct.toGJT.IsBinary ∧ ct.toGJT.OverVoc Voc ∧
        ct.connexVars = (FOFormula.bigAnd fs).freeVars ∧
        ∀ (K : Type) [CommSemiring K], ct.formula.Equiv K Voc (FOFormula.bigAnd fs) := by
    intro o₁ o₂ s₁ s₂ l₁ l₂ hs₁ hs₂ ho₁ ho₂ he₁ he₂ hnon hvars hprod
    rcases guarded_connex_option_pair o₁ o₂
        (fun t ht => ⟨(ho₁ t ht).1, (ho₁ t ht).2.1, (ho₁ t ht).2.2.1⟩)
        (fun t ht => ⟨(ho₂ t ht).1, (ho₂ t ht).2.1, (ho₂ t ht).2.2.1⟩) with ⟨o_c, hso_c, hoc_ok⟩
    have h_some : o_c.isSome ∨ o_0.isSome := by
      rw [hso_c, hs₁, hs₂, hso_0]; exact or_assoc.mpr hnon
    rcases guarded_connex_option_attach o_c o_0 h_some
        (fun c hc => ⟨(hoc_ok c hc).1, (hoc_ok c hc).2.1, (hoc_ok c hc).2.2.1⟩) hok_0 with
      ⟨ct, hvc, hbc, hoc, hcon, hev_ct⟩
    have hcon_eq : ct.connexVars = (FOFormula.bigAnd fs).freeVars := by
      rw [hcon, ← hvars]
      cases ho_c : o_c with
      | none =>
        have h1 : l₁ = [] := by
          by_contra h; exact absurd (hso_c.mpr (Or.inl (hs₁.mpr h))) (by simp [ho_c])
        have h2 : l₂ = [] := by
          by_contra h; exact absurd (hso_c.mpr (Or.inr (hs₂.mpr h))) (by simp [ho_c])
        simp [optConnexVars, h1, h2]
      | some c =>
        simp only [optConnexVars]
        rw [(hoc_ok c ho_c).2.2.2.1]
        have h1 : optGjtVars o₁ = if l₁ ≠ [] then s₁ else ∅ := by
          cases ho1 : o₁ with
          | none =>
            have : l₁ = [] := by
              by_contra h; exact absurd (hs₁.mpr h) (by simp [ho1])
            simp [optGjtVars, this]
          | some t =>
            have : l₁ ≠ [] := hs₁.mp (by simp [ho1])
            simp [optGjtVars, this, (ho₁ t ho1).2.2.2]
        have h2 : optGjtVars o₂ = if l₂ ≠ [] then s₂ else ∅ := by
          cases ho2 : o₂ with
          | none =>
            have : l₂ = [] := by
              by_contra h; exact absurd (hs₂.mpr h) (by simp [ho2])
            simp [optGjtVars, this]
          | some t =>
            have : l₂ ≠ [] := hs₂.mp (by simp [ho2])
            simp [optGjtVars, this, (ho₂ t ho2).2.2.2]
        rw [h1, h2]
    refine ⟨ct, hvc, hbc, hoc, hcon_eq, fun K _ => ⟨?_, fun db ν => ?_⟩⟩
    · rw [ConnexTree.formula_freeVars hvc.1.isGuardValid, hcon_eq]
    · rw [hev_ct K db ν, FOFormula.bigAnd_eval db hne ν, hprod K db ν, hev_0 K db ν]
      cases ho_c : o_c with
      | none =>
        have h1 : l₁ = [] := by
          by_contra h; exact absurd (hso_c.mpr (Or.inl (hs₁.mpr h))) (by simp [ho_c])
        have h2 : l₂ = [] := by
          by_contra h; exact absurd (hso_c.mpr (Or.inr (hs₂.mpr h))) (by simp [ho_c])
        simp [optConnexEval, h1, h2]
      | some c =>
        simp only [optConnexEval]
        rw [(hoc_ok c ho_c).2.2.2.2 K db ν, he₁ K db ν, he₂ K db ν]
  have hat_least : F_xy ≠ [] ∨ F_x ≠ [] ∨ F_y ≠ [] ∨ F_0 ≠ [] := by
    rcases List.exists_mem_of_ne_nil fs hne with ⟨f, hf⟩
    rcases hcov f hf with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, _, h4⟩
    · left; exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf, h1⟩)
    · right; left; exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf, h2⟩)
    · right; right; left; exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf, h3⟩)
    · right; right; right; exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf, h4⟩)
  have hfv_union :
      (if F_xy ≠ [] then ({x, y} : Finset Var) else ∅) ∪
      (if F_x ≠ [] then {x} else ∅) ∪
      (if F_y ≠ [] then {y} else ∅) = (FOFormula.bigAnd fs).freeVars := by
    ext w
    rw [FOFormula.mem_bigAnd_freeVars hne]
    simp only [Finset.mem_union]
    constructor
    · rintro ((hw | hw) | hw)
      · split_ifs at hw with h
        · rcases List.exists_mem_of_ne_nil F_xy h with ⟨f, hf⟩
          rw [List.mem_filter] at hf
          exact ⟨f, hf.1, (of_decide_eq_true hf.2).symm ▸ hw⟩
        · exact absurd hw (Finset.notMem_empty _)
      · split_ifs at hw with h
        · rcases List.exists_mem_of_ne_nil F_x h with ⟨f, hf⟩
          rw [List.mem_filter] at hf
          exact ⟨f, hf.1, (of_decide_eq_true hf.2).symm ▸ hw⟩
        · exact absurd hw (Finset.notMem_empty _)
      · split_ifs at hw with h
        · rcases List.exists_mem_of_ne_nil F_y h with ⟨f, hf⟩
          rw [List.mem_filter] at hf
          exact ⟨f, hf.1, (of_decide_eq_true hf.2).symm ▸ hw⟩
        · exact absurd hw (Finset.notMem_empty _)
    · rintro ⟨f, hf, hwf⟩
      rcases hcov f hf with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, _, h4⟩
      · left; left
        have hne1 : F_xy ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf, h1⟩)
        split_ifs; exact (of_decide_eq_true h1) ▸ hwf
      · left; right
        have hne2 : F_x ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf, h2⟩)
        split_ifs; exact (of_decide_eq_true h2) ▸ hwf
      · right
        have hne3 : F_y ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf, h3⟩)
        split_ifs; exact (of_decide_eq_true h3) ▸ hwf
      · exfalso
        rw [of_decide_eq_true h4] at hwf; exact Finset.notMem_empty w hwf
  by_cases hFy : F_y = []
  · refine hcombine o_xy o_x {x, y} {x} F_xy F_x hso_xy hso_x hok_xy hok_x hev_xy hev_x ?_ ?_ ?_
    · rcases hat_least with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd hFy h
      · exact Or.inr (Or.inr h)
    · rw [← hfv_union, hFy]; simp
    · intro K _ db ν
      have hp := list_prod_partition4 fs (fun f => f.eval db ν) p_xy p_x p_y p_0 hcov
      change (fs.map (fun f => f.eval db ν)).prod =
        (F_xy.map _).prod * (F_x.map _).prod * (F_0.map _).prod
      rw [hp]; simp [F_xy, F_x, F_y, F_0, hFy]
  · by_cases hFx : F_x = []
    · refine hcombine o_xy o_y {x, y} {y} F_xy F_y hso_xy hso_y hok_xy hok_y hev_xy hev_y ?_ ?_ ?_
      · rcases hat_least with h | h | h | h
        · exact Or.inl h
        · exact absurd hFx h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rw [← hfv_union, hFx]; simp
      · intro K _ db ν
        have hp := list_prod_partition4 fs (fun f => f.eval db ν) p_xy p_x p_y p_0 hcov
        change (fs.map (fun f => f.eval db ν)).prod =
          (F_xy.map _).prod * (F_y.map _).prod * (F_0.map _).prod
        rw [hp]; simp [F_xy, F_x, F_y, F_0, hFx]
    · have hFxy : F_xy = [] := by
        by_contra h; exact hnot_all3 ⟨h, hFx, hFy⟩
      refine hcombine o_x o_y {x} {y} F_x F_y hso_x hso_y hok_x hok_y hev_x hev_y ?_ ?_ ?_
      · exact Or.inl hFx
      · rw [← hfv_union, hFxy]; simp
      · intro K _ db ν
        have hp := list_prod_partition4 fs (fun f => f.eval db ν) p_xy p_x p_y p_0 hcov
        change (fs.map (fun f => f.eval db ν)).prod =
          (F_x.map _).prod * (F_y.map _).prod * (F_0.map _).prod
        rw [hp]; simp [F_xy, F_x, F_y, F_0, hFxy]

/-- **Corollary (`theo:q-hierarchical-binary-cq-equiv-foTwoH`)**:
1. Every binary all-atom q-hierarchical CQ `Q` over `Voc` has an equivalent `h-FO^∧_2` formula
   `ψ` over `Voc` (with `ψ.freeVars = Q.freeVars`).
2. Conversely, every `h-FO^∧_2` formula `ψ` over `Voc`, paired with any fresh head relation
   `H ∉ Voc` and head tuple `headVars : Fin (arity H) → Var` of arity `≤ 2` whose range is
   `ψ.freeVars`, has an equivalent binary all-atom q-hierarchical (hence also relational
   q-hierarchical) CQ `Q` over `Voc` with head `H`.

Note: See `covered_ineq_q_hierarchical_counterexample` in `GuardedQP.lean` for why the exact
syntactic equivalence via guarded query plans requires all-atom q-hierarchicality
(`IsAllAtomQHierarchical`) when inequalities are present; over `Mat`-consistent databases in
`QHierarchicalMatlang.lean`, covered inequalities are redundant and every relational q-hierarchical
binary CQ is simulated by a `qh-MATLANG` query. -/
public theorem theo_q_hierarchical_binary_cq_equiv_foTwoH :
    (∀ (Q : CQ arity C Voc), Q.IsBinary → Q.IsAllAtomQHierarchical →
      ∃ ψ : FOFormula arity C,
        ψ.IsHierFO2 ∧ ψ.OverVoc Voc ∧ ψ.freeVars = Q.freeVars ∧
        ∀ (K : Type) [CommSemiring K], ψ.Equiv K Voc Q.bodyFormula) ∧
    (∀ (ψ : FOFormula arity C), ψ.IsHierFO2 → ψ.OverVoc Voc →
      ∀ (H : R), H ∉ Voc.rels → arity H ≤ 2 →
      ∀ (headVars : Fin (arity H) → Var), Finset.univ.image headVars = ψ.freeVars →
        ∃ Q : CQ arity C Voc,
          Q.head = H ∧ HEq Q.headVars headVars ∧ Q.IsBinary ∧ Q.IsAllAtomQHierarchical ∧
          ∀ (K : Type) [CommSemiring K], Q.bodyFormula.Equiv K Voc ψ) := by
  constructor
  · intro Q hbin hqh
    rcases (prop_allAtom_q_hierarchical_iff_guarded_qp Q).mp hqh with ⟨ct, hval, hperm, hcon⟩
    have hbin_ct : ct.toGJT.IsBinary := fun a ha => hbin.2 a (hperm.subset ha)
    have hov_ct : ct.toGJT.OverVoc Voc := fun a ha => Q.atoms_overVoc a (hperm.subset ha)
    have hcard : ct.connexVars.card ≤ 2 := by
      rw [hcon, CQ.freeVars_eq]
      calc (Finset.univ.image Q.headVars).card ≤ (Finset.univ : Finset (Fin (arity Q.head))).card :=
            Finset.card_image_le
        _ = arity Q.head := by simp
        _ ≤ 2 := hbin.1
    rcases prop_from_query_plans_to_foTwoH_formulas ct hval hbin_ct hov_ct hcard with
      ⟨ψ, hhier, hovf, hfv, heq⟩
    have hsyn : ct.IsSyntacticFor Q := ⟨⟨hval.1.isGuardValid, hval.2⟩, hperm, hcon⟩
    exact ⟨ψ, hhier, hovf, hfv.trans hcon,
      fun K _ => FOFormula.equiv_trans (heq K) (syntacticQP_eval_eq hsyn K)⟩
  · intro ψ hhier hov H hH har headVars hhv
    rcases prop_from_foTwoH_formulas_to_query_plans (Voc := Voc) ψ hhier hov with
      ⟨ct, hval, hbin, hovc, hcon, heq⟩
    have hval_ct : ct.IsValid := ⟨hval.1.isGuardValid, hval.2⟩
    let Q : CQ arity C Voc := {
      head := H
      head_not_mem := hH
      headVars := headVars
      boundVars := (ct.toGJT.allVars \ ct.connexVars).toList
      atoms := ct.toGJT.atoms
      atoms_nonempty := ct.toGJT.atoms_nonempty
      atoms_overVoc := hovc
      headVars_eq_free := by
        change Finset.univ.image headVars =
          atomsVars ct.toGJT.atoms \ (ct.toGJT.allVars \ ct.connexVars).toList.toFinset
        rw [hhv, ← hcon, ← GJTTree.allVars_eq_atomsVars hval_ct.1, Finset.toList_toFinset]
        exact (Finset.sdiff_sdiff_eq_self ct.connexVars_subset_allVars).symm }
    have hsyn_g : ct.IsSyntacticGuardedFor Q := ⟨hval, List.Perm.refl _, by
      change ct.connexVars = Finset.univ.image headVars; rw [hhv, hcon]⟩
    have hsyn : ct.IsSyntacticFor Q := ⟨hval_ct, hsyn_g.2.1, hsyn_g.2.2⟩
    have hqh : Q.IsAllAtomQHierarchical :=
      (prop_allAtom_q_hierarchical_iff_guarded_qp Q).mpr ⟨ct, hsyn_g⟩
    refine ⟨Q, rfl, HEq.rfl, ⟨har, hbin⟩, hqh, fun K _ => ?_⟩
    exact FOFormula.equiv_trans (FOFormula.equiv_symm (syntacticQP_eval_eq hsyn K)) (heq K)

end FO2HToGuardedQP

end

end Papers.arxiv_2310_04118
