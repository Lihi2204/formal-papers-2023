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

public import Papers.arxiv_2310_04118.QueryPlanEquiv

/-!
# Free-Connex Binary CQs, Query Plans, and `FO^∧_2`

This module formalizes Section 4.1 and Appendix A.2
(`appendix-free-connex-matlang-query-plans-equals-fo2.tex`) of arXiv:2310.04118:

- `lemma_from_rooted_query_plan_to_foTwo` (`lemma:from-rooted-query-plan-to-foTwo`): every valid
  binary rooted query plan `(T, r)` over `Voc` has an equivalent `FO^∧_2` formula over `Voc` using
  any chosen 2-variable set `{x, y} ⊇ var(r)`.
- `prop_from_qp_to_foTwo` (`prop:from-qp-to-foTwo`): every valid binary query plan `(T, N)` with
  `|var(N)| ≤ 2` has an equivalent `FO^∧_2` formula over `Voc`.
- `prop_from_foTwo_to_qp` (`prop:from-foTwo-to-qp`): every `FO^∧_2` formula over `Voc` has an
  equivalent valid binary query plan `(T, N)` over `Voc`.
- `theo_free_connex_binary_cq_equiv_foTwo` (`theo:free-connex-binary-cq-equiv-foTwo`): free-connex
  binary CQs and `FO^∧_2` formulas have the same expressive power over every `CommSemiring K`.
-/

namespace Papers.arxiv_2310_04118

noncomputable section

section FOHelpers

variable {R C : Type*} {arity : R → ℕ}

public theorem FOFormula.renameVar_freeVars_of_inj {f : Var → Var} (hf : Function.Injective f)
    (φ : FOFormula arity C) : (φ.renameVar f).freeVars = φ.freeVars.image f := by
  induction φ with
  | rel _ args => ext v; simp [renameVar, freeVars, Function.comp_apply]
  | le x _ => simp [renameVar, freeVars]
  | and _ _ h₁ h₂ => simp [renameVar, freeVars, Finset.image_union, h₁, h₂]
  | or _ _ h₁ h₂ => simp [renameVar, freeVars, Finset.image_union, h₁, h₂]
  | ex z _ hz =>
    simp only [renameVar, freeVars, hz]
    ext v; simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, w, hw, rfl⟩; exact ⟨w, ⟨fun h => hne (congrArg f h), hw⟩, rfl⟩
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩; exact ⟨fun h => hne (hf h), w, hw, rfl⟩

public theorem FOFormula.renameVar_allVars (f : Var → Var) (φ : FOFormula arity C) :
    (φ.renameVar f).allVars = φ.allVars.image f := by
  induction φ with
  | rel _ args => ext v; simp [renameVar, allVars, Function.comp_apply]
  | le x _ => simp [renameVar, allVars]
  | and _ _ h₁ h₂ => simp [renameVar, allVars, Finset.image_union, h₁, h₂]
  | or _ _ h₁ h₂ => simp [renameVar, allVars, Finset.image_union, h₁, h₂]
  | ex z _ hz => simp [renameVar, allVars, Finset.image_insert, hz]

public theorem FOFormula.renameVar_isConj (f : Var → Var) {φ : FOFormula arity C}
    (h : φ.IsConj) : (φ.renameVar f).IsConj := by
  induction φ with
  | rel _ _ => trivial
  | le _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ => exact False.elim h
  | ex _ _ ih => exact ih h

public theorem FOFormula.renameVar_isBinary (f : Var → Var) {φ : FOFormula arity C}
    (h : φ.IsBinary) : (φ.renameVar f).IsBinary := by
  induction φ with
  | rel _ _ => exact h
  | le _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ ih => exact ih h

public theorem FOFormula.renameVar_overVoc [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (f : Var → Var) {φ : FOFormula arity C} (h : φ.OverVoc Voc) :
    (φ.renameVar f).OverVoc Voc := by
  induction φ with
  | rel _ _ => exact h
  | le _ _ => exact h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ ih => exact ih h

public theorem FOFormula.renameVar_exList (f : Var → Var) (ys : List Var)
    (φ : FOFormula arity C) :
    (FOFormula.exList ys φ).renameVar f = FOFormula.exList (ys.map f) (φ.renameVar f) := by
  induction ys with
  | nil => rfl
  | cons y rest ih => simp [exList, ih]

public theorem FOFormula.exList_allVars (ys : List Var) (φ : FOFormula arity C) :
    (FOFormula.exList ys φ).allVars = ys.toFinset ∪ φ.allVars := by
  induction ys with
  | nil => simp [exList]
  | cons y rest ih => simp [exList, ih, Finset.insert_union]

public theorem FOFormula.exList_isConj (ys : List Var) {φ : FOFormula arity C}
    (h : φ.IsConj) : (FOFormula.exList ys φ).IsConj := by
  induction ys with
  | nil => exact h
  | cons _ _ ih => exact ih

public theorem FOFormula.exList_isBinary (ys : List Var) {φ : FOFormula arity C}
    (h : φ.IsBinary) : (FOFormula.exList ys φ).IsBinary := by
  induction ys with
  | nil => exact h
  | cons _ _ ih => exact ih

public theorem FOFormula.exList_overVoc [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ys : List Var) {φ : FOFormula arity C} (h : φ.OverVoc Voc) :
    (FOFormula.exList ys φ).OverVoc Voc := by
  induction ys with
  | nil => exact h
  | cons _ _ ih => exact ih

public theorem FOFormula.equiv_ex {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {φ₁ φ₂ : FOFormula arity C} (y : Var) (h : φ₁.Equiv K Voc φ₂) :
    (FOFormula.ex y φ₁).Equiv K Voc (.ex y φ₂) := by
  refine ⟨by simp [freeVars, h.1], fun db ν => ?_⟩
  simp only [eval, h.1]
  split_ifs
  · exact finsum_congr fun d => h.2 db _
  · exact h.2 db ν

public theorem FOFormula.equiv_exList {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {φ₁ φ₂ : FOFormula arity C} (ys : List Var) (h : φ₁.Equiv K Voc φ₂) :
    (FOFormula.exList ys φ₁).Equiv K Voc (FOFormula.exList ys φ₂) := by
  induction ys with
  | nil => exact h
  | cons y _ ih => exact FOFormula.equiv_ex y ih

public theorem FOFormula.equiv_and {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {φ₁ φ₂ ψ₁ ψ₂ : FOFormula arity C}
    (h₁ : φ₁.Equiv K Voc ψ₁) (h₂ : φ₂.Equiv K Voc ψ₂) :
    (FOFormula.and φ₁ φ₂).Equiv K Voc (.and ψ₁ ψ₂) :=
  ⟨by simp [freeVars, h₁.1, h₂.1], fun db ν => by simp [eval, h₁.2 db ν, h₂.2 db ν]⟩

public theorem FOFormula.equiv_symm {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {φ₁ φ₂ : FOFormula arity C} (h : φ₁.Equiv K Voc φ₂) :
    φ₂.Equiv K Voc φ₁ :=
  ⟨h.1.symm, fun db ν => (h.2 db ν).symm⟩

public theorem FOFormula.equiv_trans {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} {φ₁ φ₂ φ₃ : FOFormula arity C}
    (h₁ : φ₁.Equiv K Voc φ₂) (h₂ : φ₂.Equiv K Voc φ₃) :
    φ₁.Equiv K Voc φ₃ :=
  ⟨h₁.1.trans h₂.1, fun db ν => (h₁.2 db ν).trans (h₂.2 db ν)⟩

public theorem FOFormula.eval_ex_and_right {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) {φ ψ : FOFormula arity C}
    (hφ : φ.IsSafe) (hψ : ψ.IsSafe)
    {y : Var} (hy : y ∉ ψ.freeVars) (ν : Var → ℕ+) :
    (FOFormula.ex y (.and φ ψ)).eval db ν = (FOFormula.and (.ex y φ) ψ).eval db ν := by
  by_cases hyφ : y ∈ φ.freeVars
  · have hyand : y ∈ (FOFormula.and φ ψ).freeVars := Finset.mem_union_left _ hyφ
    have hsafe : (FOFormula.and φ ψ).IsSafe := ⟨hφ, hψ⟩
    rw [eval_ex_eq_sum db hsafe hyand, eval,
      eval_ex_eq_sum db hφ hyφ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [eval]
    congr 1
    exact eval_congr db fun w hw => by
      have hne : w ≠ y := fun h => hy (h ▸ hw)
      exact Function.update_of_ne hne ..
  · simp [eval, hyφ, hy]

public theorem FOFormula.eval_ex_and_left {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) {φ ψ : FOFormula arity C}
    (hφ : φ.IsSafe) (hψ : ψ.IsSafe)
    {y : Var} (hy : y ∉ φ.freeVars) (ν : Var → ℕ+) :
    (FOFormula.ex y (.and φ ψ)).eval db ν = (FOFormula.and φ (.ex y ψ)).eval db ν := by
  by_cases hyψ : y ∈ ψ.freeVars
  · have hyand : y ∈ (FOFormula.and φ ψ).freeVars := Finset.mem_union_right _ hyψ
    have hsafe : (FOFormula.and φ ψ).IsSafe := ⟨hφ, hψ⟩
    rw [eval_ex_eq_sum db hsafe hyand, eval,
      eval_ex_eq_sum db hψ hyψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [eval]
    congr 1
    exact eval_congr db fun w hw => by
      have hne : w ≠ y := fun h => hy (h ▸ hw)
      exact Function.update_of_ne hne ..
  · simp [eval, hy, hyψ]

public theorem FOFormula.freeVars_subset_allVars (φ : FOFormula arity C) :
    φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | rel _ _ => exact Finset.Subset.refl _
  | le _ _ => exact Finset.Subset.refl _
  | and _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | ex _ _ ih => exact (Finset.erase_subset _ _).trans (ih.trans (Finset.subset_insert _ _))

/-- Any finite set of `≤ 2` variables is contained in a 2-element set `{x, y}` with `x ≠ y`. -/
public theorem exists_pair_superset (s : Finset Var) (hs : s.card ≤ 2) :
    ∃ x y : Var, x ≠ y ∧ s ⊆ {x, y} := by
  rcases Nat.le_iff_lt_or_eq.mp hs with hlt | heq
  · rcases Nat.lt_succ_iff.mp hlt with h1
    rcases Nat.le_iff_lt_or_eq.mp h1 with h0 | h1'
    · have hem : s = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      exact ⟨0, 1, by decide, hem ▸ Finset.empty_subset _⟩
    · rcases Finset.card_eq_one.mp h1' with ⟨x, rfl⟩
      exact ⟨x, x + 1, Nat.ne_of_lt (Nat.lt_succ_self x), by simp⟩
  · rcases Finset.card_eq_two.mp heq with ⟨x, y, hxy, rfl⟩
    exact ⟨x, y, hxy, Finset.Subset.refl _⟩

/-- Given `vs ⊆ s` (`s.card ≤ 2`) and `vs ⊆ {x, y}` (`x ≠ y`), there is a bijection `π : Var ≃ Var`
fixing every variable in `vs` and mapping `s` into `{x, y}`. -/
public theorem exists_var_bijection_fixing {vs s : Finset Var} {x y : Var}
    (hvs_s : vs ⊆ s) (hs : s.card ≤ 2) (hvs_xy : vs ⊆ {x, y}) (hxy : x ≠ y) :
    ∃ π : Var ≃ Var, (∀ w ∈ vs, π w = w) ∧ s.image π ⊆ {x, y} := by
  classical
  have hcard_sdiff : (s \ vs).card + vs.card = s.card := Finset.card_sdiff_add_card_eq_card hvs_s
  have hxy_card : ({x, y} : Finset Var).card = 2 := Finset.card_pair hxy
  have hcard_xy_sdiff : ({x, y} \ vs).card + vs.card = 2 := by
    rw [Finset.card_sdiff_add_card_eq_card hvs_xy, hxy_card]
  have hle : (s \ vs).card ≤ 2 := by omega
  rcases Nat.le_iff_lt_or_eq.mp hle with hlt | h2
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · have hem : s \ vs = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      have hseq : s ⊆ vs := Finset.sdiff_eq_empty_iff_subset.mp hem
      exact ⟨Equiv.refl Var, fun _ _ => rfl, by
        simpa using hseq.trans hvs_xy⟩
    · rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
      have hne_xy : ({x, y} \ vs).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne_xy with ⟨a, ha⟩
      have hu_sdiff : u ∈ s \ vs := hu.symm ▸ Finset.mem_singleton_self u
      have hu_not : u ∉ vs := (Finset.mem_sdiff.mp hu_sdiff).2
      have ha_xy : a ∈ ({x, y} : Finset Var) := (Finset.mem_sdiff.mp ha).1
      have ha_not : a ∉ vs := (Finset.mem_sdiff.mp ha).2
      refine ⟨Equiv.swap u a, fun w hw => ?_, fun z hz => ?_⟩
      · exact Equiv.swap_apply_of_ne_of_ne (fun h => hu_not (h ▸ hw)) (fun h => ha_not (h ▸ hw))
      · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        by_cases hwv : w ∈ vs
        · have hwu : w ≠ u := fun h => hu_not (h ▸ hwv)
          have hwa : w ≠ a := fun h => ha_not (h ▸ hwv)
          rw [Equiv.swap_apply_of_ne_of_ne hwu hwa]
          exact hvs_xy hwv
        · have hwu : w = u := Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hw, hwv⟩)
          subst hwu; simpa using ha_xy
  · have hvs_empty : vs = ∅ := Finset.card_eq_zero.mp (by omega)
    have hs_card : s.card = 2 := by omega
    rcases Finset.card_eq_two.mp hs_card with ⟨u, v, huv, rfl⟩
    let π₁ : Var ≃ Var := Equiv.swap u x
    let π₂ : Var ≃ Var := Equiv.swap (π₁ v) y
    refine ⟨π₁.trans π₂, fun w hw => absurd hw (hvs_empty ▸ Finset.notMem_empty w), fun z hz => ?_⟩
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · subst w
      have hne : π₁ v ≠ x := by
        intro heq; apply huv; exact π₁.injective (by simp [π₁, heq])
      have hπu : π₂ (π₁ u) = x := by
        have h1 : π₁ u = x := Equiv.swap_apply_left u x
        rw [h1]
        exact Equiv.swap_apply_of_ne_of_ne hne.symm hxy
      simp [Equiv.trans_apply, hπu]
    · have hvw : w = v := Finset.mem_singleton.mp hw'
      subst w
      have hπv : π₂ (π₁ v) = y := Equiv.swap_apply_left (π₁ v) y
      simp [Equiv.trans_apply, hπv]

end FOHelpers

section GJTTreeHelpers

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Renaming variables in a `CQAtom`. -/
@[expose] public def CQAtom.mapVars (f : Var → Var) : CQAtom arity C → CQAtom arity C
  | .rel r args => .rel r (f ∘ args)
  | .le x c => .le (f x) c

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: `atomsFormula` commutes with `renameVar` on nonempty lists. -/
private theorem renameVar_atomsFormula (f : Var → Var) {l : List (CQAtom arity C)} (hne : l ≠ []) :
    (CQ.atomsFormula l).renameVar f = CQ.atomsFormula (l.map (CQAtom.mapVars f)) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases a <;> simp [CQAtom.toFormula_eq, CQAtom.mapVars]
    | cons b bs =>
      have h1 : CQ.atomsFormula (a :: b :: bs) =
          .and a.toFormula (CQ.atomsFormula (b :: bs)) := rfl
      have h2 : CQ.atomsFormula ((a :: b :: bs).map (CQAtom.mapVars f)) =
          .and (a.mapVars f).toFormula (CQ.atomsFormula ((b :: bs).map (CQAtom.mapVars f))) := rfl
      rw [h1, FOFormula.renameVar_and, ih (List.cons_ne_nil b bs), h2]
      cases a <;> rfl

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: `(t.mapVars f).atoms = t.atoms.map (CQAtom.mapVars f)`. -/
private theorem gjt_mapVars_atoms (f : Var → Var) (t : GJTTree arity C) :
    (t.mapVars f).atoms = t.atoms.map (CQAtom.mapVars f) := by
  induction t with
  | leaf a =>
    cases a <;> rfl
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ ih₂ => simp [List.map_append, ih₁, ih₂]

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: the `rootFormula` of a leaf GJT `leaf a` is `a.toFormula`. -/
private theorem gjt_leaf_rootFormula (a : CQAtom arity C) :
    (GJTTree.leaf a).rootFormula = a.toFormula := by
  simp [GJTTree.rootFormula_eq]

/-- Alpha-renaming of bound variables in a valid `GJTTree` to avoid a finite set `avoid` while
preserving `rootVars`, `IsValid`, `IsValidGuarded`, `IsBinary`, `OverVoc`, and `rootFormula`
semantics over every `CommSemiring K`. -/
public theorem gjt_alphaDisjoint (t : GJTTree arity C) (hval : t.IsValid) (avoid : Finset Var) :
    ∃ t' : GJTTree arity C,
      t'.IsValid ∧
      (t.IsGuarded → t'.IsGuarded) ∧
      (t.IsBinary → t'.IsBinary) ∧
      (t.OverVoc Voc → t'.OverVoc Voc) ∧
      t'.rootVars = t.rootVars ∧
      Disjoint (t'.allVars \ t'.rootVars) avoid ∧
      ∀ (K : Type) [CommSemiring K], t'.rootFormula.Equiv K Voc t.rootFormula := by
  classical
  let B : Finset ℕ := t.allVars \ t.rootVars
  let N : ℕ := (t.allVars ∪ avoid).sup id + 1
  have hlt_all : ∀ w ∈ t.allVars, (w : ℕ) < N := fun w hw => by
    have hle : (w : ℕ) ≤ (t.allVars ∪ avoid).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ hw)
    exact Nat.lt_succ_of_le hle
  have hlt_avoid : ∀ w ∈ avoid, (w : ℕ) < N := fun w hw => by
    have hle : (w : ℕ) ≤ (t.allVars ∪ avoid).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_right _ hw)
    exact Nat.lt_succ_of_le hle
  let f : ℕ → ℕ := fun w =>
    if w ∈ B then w + N
    else if N ≤ w ∧ w - N ∈ B then w - N
    else w
  have hf_inv : Function.Involutive f := by
    intro w
    dsimp only [f]
    by_cases h1 : w ∈ B
    · have hnotB : w + N ∉ B := fun h =>
        Nat.not_lt_of_ge (Nat.le_add_left N w) (hlt_all (w + N) (Finset.mem_sdiff.mp h).1)
      have h2 : N ≤ w + N ∧ w + N - N ∈ B := ⟨Nat.le_add_left N w, by simpa using h1⟩
      simp only [h1, ↓reduceIte, hnotB, h2]
      exact Nat.add_sub_cancel w N
    · by_cases h2 : N ≤ w ∧ w - N ∈ B
      · have h2a : N ≤ w := h2.1
        have h2b : w - N ∈ B := h2.2
        simp only [h1, h2a, h2b, and_self, ↓reduceIte]
        exact Nat.sub_add_cancel h2a
      · simp only [h1, h2, ↓reduceIte]
  have hf_bij : Function.Bijective f := hf_inv.bijective
  have hf_fix : ∀ w ∈ t.rootVars, f w = w := fun w hw => by
    have h1 : w ∉ B := fun h => (Finset.mem_sdiff.mp h).2 hw
    have hlt : (w : ℕ) < N := hlt_all w (t.rootVars_subset_allVars hw)
    have h2 : ¬ (N ≤ w ∧ w - N ∈ B) := fun h => Nat.not_le_of_gt hlt h.1
    simp only [f, h1, h2, ↓reduceIte]
  let t' := t.mapVars f
  have hroot : t'.rootVars = t.rootVars := by
    rw [GJTTree.mapVars_rootVars]
    ext w; simp only [Finset.mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ => (hf_fix u hu ▸ heq) ▸ hu, fun hw => ⟨w, hw, hf_fix w hw⟩⟩
  have hval' : t'.IsValid :=
    ⟨t.mapVars_isGuardValid f hval.1, t.mapVars_isConnected_of_injOn hval.2 hf_bij.1.injOn⟩
  refine ⟨t', hval', fun hg => t.mapVars_isGuarded f hg, fun hb => t.mapVars_isBinary f hb,
    fun hov => t.mapVars_overVoc f hov, hroot, ?_, fun K _ => ?_⟩
  · rw [Finset.disjoint_left]
    intro w hw hwa
    have h1 : w ∈ t.allVars.image f := by
      simpa [t', GJTTree.mapVars_allVars] using (Finset.mem_sdiff.mp hw).1
    have h2 : w ∉ t.rootVars := by simpa [hroot] using (Finset.mem_sdiff.mp hw).2
    rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
    have huB : u ∈ B := by
      refine Finset.mem_sdiff.mpr ⟨hu, fun hur => h2 ?_⟩
      rwa [hf_fix u hur]
    have hfu : f u = u + N := by simp only [f, huB, ↓reduceIte]
    have hlt : f u < N := hlt_avoid (f u) hwa
    rw [hfu] at hlt
    omega
  · refine ⟨by rw [GJTTree.rootFormula_freeVars hval'.1, GJTTree.rootFormula_freeVars hval.1,
        hroot], fun db ν => ?_⟩
    have hset : t'.allVars \ t'.rootVars = (t.allVars \ t.rootVars).image f := by
      rw [GJTTree.mapVars_allVars, hroot]
      ext w; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        exact ⟨u, ⟨hu, fun hur => hnot (by rwa [hf_fix u hur])⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hnot⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, fun hfr => hnot ?_⟩
        have hfix : f (f u) = f u := hf_fix (f u) hfr
        rw [hf_inv u] at hfix
        exact hfix ▸ hfr
    have hperm : ((t.allVars \ t.rootVars).toList.map f).Perm
        (t'.allVars \ t'.rootVars).toList := by
      refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map hf_bij.1)
        (Finset.nodup_toList _)).mpr fun w => ?_
      simp [hset]
    have h1 := eval_exList_atoms db (t'.allVars \ t'.rootVars).toList t'.atoms_nonempty
      (Finset.nodup_toList _) (fun y hy => by
        rw [← GJTTree.allVars_eq_atomsVars hval'.1]
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν
    have h2 := eval_exList_atoms db ((t.allVars \ t.rootVars).toList.map f) t'.atoms_nonempty
      ((Finset.nodup_toList _).map hf_bij.1) (fun y hy => by
        rw [← GJTTree.allVars_eq_atomsVars hval'.1]
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (hperm.subset hy))).1) ν
    rw [GJTTree.rootFormula_eq, h1, evalPrenex_perm db hperm.symm, ← h2]
    rw [show t'.atoms = t.atoms.map (CQAtom.mapVars f) from gjt_mapVars_atoms f t,
      ← renameVar_atomsFormula f t.atoms_nonempty, ← FOFormula.renameVar_exList,
      FOFormula.eval_renameVar_of_bijective db hf_bij]
    refine FOFormula.eval_congr db fun w hw => ?_
    change w ∈ t.rootFormula.freeVars at hw
    have hwr : w ∈ t.rootVars := by
      rwa [GJTTree.rootFormula_freeVars hval.1] at hw
    simp [Function.comp_apply, hf_fix w hwr]

/-- Merging two valid binary `GJTTree`s `t₁, t₂` when `t₁.rootVars ⊆ t₂.rootVars` produces a valid
binary `GJTTree` with `rootVars = t₂.rootVars` whose `rootFormula` is equivalent to
`t₁.rootFormula ∧ t₂.rootFormula` (and preserves guardedness when `t₁.rootVars = t₂.rootVars`). -/
public theorem gjt_mergeSub (t₁ t₂ : GJTTree arity C)
    (hv₁ : t₁.IsValid) (hv₂ : t₂.IsValid)
    (hb₁ : t₁.IsBinary) (hb₂ : t₂.IsBinary)
    (hov₁ : t₁.OverVoc Voc) (hov₂ : t₂.OverVoc Voc)
    (hsub : t₁.rootVars ⊆ t₂.rootVars) :
    ∃ t : GJTTree arity C,
      t.IsValid ∧
      (t₁.IsGuarded → t₂.IsGuarded → t₁.rootVars = t₂.rootVars → t.IsGuarded) ∧
      t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars = t₂.rootVars ∧
      ∀ (K : Type) [CommSemiring K],
        t.rootFormula.Equiv K Voc (.and t₁.rootFormula t₂.rootFormula) := by
  rcases gjt_alphaDisjoint (Voc := Voc) t₁ hv₁ t₂.allVars with
    ⟨u₁, huv₁, hug₁, hub₁, huov₁, hur₁, hdisj₁, heq₁⟩
  rcases gjt_alphaDisjoint (Voc := Voc) t₂ hv₂ u₁.allVars with
    ⟨u₂, huv₂, hug₂, hub₂, huov₂, hur₂, hdisj₂, heq₂⟩
  have hdisj₁' : Disjoint (u₁.allVars \ u₁.rootVars) u₂.allVars := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    by_cases hwr : w ∈ u₂.rootVars
    · exact Finset.disjoint_left.mp hdisj₁ hw₁ (t₂.rootVars_subset_allVars (hur₂ ▸ hwr))
    · exact Finset.disjoint_left.mp hdisj₂ (Finset.mem_sdiff.mpr ⟨hw₂, hwr⟩)
        (Finset.mem_sdiff.mp hw₁).1
  let t : GJTTree arity C := .binary t₂.rootVars u₁ u₂
  have hsub₁ : u₁.rootVars ⊆ t₂.rootVars := hur₁.symm ▸ hsub
  have hsub₂ : u₂.rootVars ⊆ t₂.rootVars := hur₂.subset
  have hval : t.IsValid := by
    refine ⟨⟨Or.inr hur₂.symm.subset, huv₁.1, huv₂.1⟩, ?_, ?_, ?_, huv₁.2, huv₂.2⟩
    · intro w hw
      have hw₁ := (Finset.mem_inter.mp hw).2
      have hwt := (Finset.mem_inter.mp hw).1
      by_contra hnot
      exact Finset.disjoint_left.mp hdisj₁ (Finset.mem_sdiff.mpr ⟨hw₁, hnot⟩)
        (t₂.rootVars_subset_allVars hwt)
    · intro w hw; exact hur₂.symm ▸ (Finset.mem_inter.mp hw).1
    · intro w hw
      have hw₁ := (Finset.mem_inter.mp hw).1
      have hw₂ := (Finset.mem_inter.mp hw).2
      by_contra hnot
      have hnot₁ : w ∉ u₁.rootVars := fun h => hnot (hsub₁ h)
      exact Finset.disjoint_left.mp hdisj₁' (Finset.mem_sdiff.mpr ⟨hw₁, hnot₁⟩) hw₂
  refine ⟨t, hval, ?_, ?_, ?_, rfl, fun K _ => ?_⟩
  · intro hg₁ hg₂ heqr
    exact ⟨hur₁.symm ▸ heqr.symm.subset, hur₂.symm.subset, hug₁ hg₁, hug₂ hg₂⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact hub₁ hb₁ a ha₁
    · exact hub₂ hb₂ a ha₂
  · intro a ha
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact huov₁ hov₁ a ha₁
    · exact huov₂ hov₂ a ha₂
  · exact FOFormula.equiv_trans
      (lemma_children_formulas_conjunction (Voc := Voc) hval hsub₁ hsub₂ K)
      (FOFormula.equiv_and (heq₁ K) (heq₂ K))

end GJTTreeHelpers

section QPToFO2

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Helper: induction for `lemma_from_rooted_query_plan_to_foTwo` on a refined valid binary GJT. -/
private theorem refined_gjt_to_foTwo (t : GJTTree arity C)
    (hval : t.IsValid) (href : t.IsRefined) (hbin : t.IsBinary) (hov : t.OverVoc Voc) :
    ∀ {x y : Var}, x ≠ y → t.rootVars ⊆ {x, y} →
      ∃ φ : FOFormula arity C,
        φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧ φ.freeVars = t.rootVars ∧
        ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc t.rootFormula := by
  induction t with
  | leaf a =>
    intro x y hxy hsub
    refine ⟨a.toFormula, ?_, ?_, ?_, ?_, fun K _ => by
      rw [gjt_leaf_rootFormula]; exact ⟨rfl, fun _ _ => rfl⟩⟩
    · refine ⟨?_, ?_, ?_⟩
      · cases a <;> trivial
      · have hba := hbin a (List.mem_singleton_self a)
        cases a with
        | rel r args => exact hba
        | le x c => trivial
      · have hall : a.toFormula.allVars = a.vars := by
          cases a <;> simp [CQAtom.toFormula_eq, CQAtom.vars_eq]
        calc a.toFormula.allVars.card = a.vars.card := congrArg Finset.card hall
          _ ≤ ({x, y} : Finset Var).card := Finset.card_le_card hsub
          _ = 2 := Finset.card_pair hxy
    · have hova := hov a (List.mem_singleton_self a)
      cases a <;> simpa [CQAtom.toFormula_eq, CQAtom.OverVoc_eq] using hova
    · cases a <;>
        simpa [CQAtom.toFormula_eq, CQAtom.vars_eq] using hsub
    · cases a <;> simp [CQAtom.toFormula_eq, CQAtom.vars_eq]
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
    rcases ih hval_c href hbin hov hxy' hc_sub with
      ⟨ψ, hψ_fo2, hψ_ov, hψ_all, hψ_fv, hψ_eq⟩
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
    refine ⟨φ, ⟨FOFormula.exList_isConj _ (FOFormula.renameVar_isConj π hψ_fo2.1),
      FOFormula.exList_isBinary _ (FOFormula.renameVar_isBinary π hψ_fo2.2.1),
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
    rcases ih₁ hval₁ href.2.2.1 hbin₁ hov₁ hxy (href.1.trans hsub) with
      ⟨ψ₁, hfo₁, hovf₁, hall₁, hfv₁, heq₁⟩
    rcases ih₂ hval₂ href.2.2.2 hbin₂ hov₂ hxy (href.2.1.trans hsub) with
      ⟨ψ₂, hfo₂, hovf₂, hall₂, hfv₂, heq₂⟩
    have hall : (FOFormula.and ψ₁ ψ₂).allVars ⊆ {x, y} := Finset.union_subset hall₁ hall₂
    have hfv : (FOFormula.and ψ₁ ψ₂).freeVars = vs := by
      rw [FOFormula.freeVars_and, hfv₁, hfv₂]
      refine Finset.Subset.antisymm (Finset.union_subset href.1 href.2.1) ?_
      rcases hval.1.1 with hl | hr
      · exact hl.trans Finset.subset_union_left
      · exact hr.trans Finset.subset_union_right
    refine ⟨.and ψ₁ ψ₂, ⟨⟨hfo₁.1, hfo₂.1⟩, ⟨hfo₁.2.1, hfo₂.2.1⟩,
        (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩,
      ⟨hovf₁, hovf₂⟩, hall, hfv, fun K _ => ?_⟩
    exact FOFormula.equiv_trans (FOFormula.equiv_and (heq₁ K) (heq₂ K))
      (FOFormula.equiv_symm
        (lemma_children_formulas_conjunction (Voc := Voc) hval href.1 href.2.1 K))

/-- **Lemma (`lemma:from-rooted-query-plan-to-foTwo`)**: Every valid binary rooted query plan
`(T, r)` over `Voc` has an equivalent `FO^∧_2` formula over `Voc` whose variables all lie in any
chosen 2-variable set `{x, y} ⊇ var(r)`. -/
public theorem lemma_from_rooted_query_plan_to_foTwo (t : GJTTree arity C)
    (hval : t.IsValid) (hbin : t.IsBinary) (hov : t.OverVoc Voc)
    {x y : Var} (hxy : x ≠ y) (hsub : t.rootVars ⊆ {x, y}) :
    ∃ φ : FOFormula arity C,
      φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧ φ.freeVars = t.rootVars ∧
      ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc t.rootFormula := by
  have hval_r : t.refine.IsValid := ⟨t.refine_isGuardValid hval.1, t.refine_isConnected hval.2⟩
  have hbin_r : t.refine.IsBinary := fun a ha => hbin a (t.refine_atoms ▸ ha)
  have hov_r : t.refine.OverVoc Voc := fun a ha => hov a (t.refine_atoms ▸ ha)
  rcases refined_gjt_to_foTwo t.refine hval_r t.refine_isRefined hbin_r hov_r hxy
    (t.refine_rootVars ▸ hsub) with ⟨φ, hfo, hovf, hall, hfv, heq⟩
  refine ⟨φ, hfo, hovf, hall, t.refine_rootVars ▸ hfv, fun K _ => ?_⟩
  refine FOFormula.equiv_trans (heq K) ?_
  refine ⟨by rw [GJTTree.rootFormula_freeVars hval_r.1, GJTTree.rootFormula_freeVars hval.1,
      t.refine_rootVars], fun db ν => ?_⟩
  simp only [GJTTree.rootFormula_eq, t.refine_allVars, t.refine_rootVars, t.refine_atoms]

/-- Helper: every frontier tree of a valid binary `ConnexTree` over `Voc` is valid, binary,
`OverVoc Voc`, and has `rootVars ⊆ ct.connexVars`. -/
public theorem ConnexTree.frontierTrees_props {ct : ConnexTree arity C} (hval : ct.IsValid)
    (hbin : ct.toGJT.IsBinary) (hov : ct.toGJT.OverVoc Voc) :
    ∀ t ∈ ct.frontierTrees,
      t.IsValid ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars ⊆ ct.connexVars := by
  induction ct with
  | frontier t =>
    intro u hu
    rw [frontierTrees, List.mem_singleton] at hu; subst hu
    exact ⟨hval, hbin, hov, Finset.Subset.refl _⟩
  | unary vs c ih =>
    intro u hu
    have hc_val : c.IsValid := ⟨hval.1.2, hval.2.2⟩
    rcases ih hc_val hbin hov u hu with ⟨hv, hb, ho, hs⟩
    exact ⟨hv, hb, ho, hs.trans Finset.subset_union_right⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    intro u hu
    have hval₁ : c₁.IsValid := ⟨hval.1.2.1, hval.2.2.2.2.1⟩
    have hval₂ : c₂.IsValid := ⟨hval.1.2.2, hval.2.2.2.2.2⟩
    have hbin₁ : c₁.toGJT.IsBinary := fun a ha => hbin a (List.mem_append_left _ ha)
    have hbin₂ : c₂.toGJT.IsBinary := fun a ha => hbin a (List.mem_append_right _ ha)
    have hov₁ : c₁.toGJT.OverVoc Voc := fun a ha => hov a (List.mem_append_left _ ha)
    have hov₂ : c₂.toGJT.OverVoc Voc := fun a ha => hov a (List.mem_append_right _ ha)
    rcases List.mem_append.mp hu with h₁ | h₂
    · rcases ih₁ hval₁ hbin₁ hov₁ u h₁ with ⟨hv, hb, ho, hs⟩
      exact ⟨hv, hb, ho, hs.trans (Finset.subset_union_right.trans Finset.subset_union_left)⟩
    · rcases ih₂ hval₂ hbin₂ hov₂ u h₂ with ⟨hv, hb, ho, hs⟩
      exact ⟨hv, hb, ho, hs.trans Finset.subset_union_right⟩

/-- **Proposition (`prop:from-qp-to-foTwo`)**: For every valid binary query plan `(T, N)` over
`Voc` with `|var(N)| ≤ 2`, there exists an `FO^∧_2` formula over `Voc` equivalent to `φ[T, N]` over
every `CommSemiring K`. -/
public theorem prop_from_qp_to_foTwo (ct : ConnexTree arity C)
    (hval : ct.IsValid) (hbin : ct.toGJT.IsBinary) (hov : ct.toGJT.OverVoc Voc)
    (hcard : ct.connexVars.card ≤ 2) :
    ∃ φ : FOFormula arity C,
      φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.freeVars = ct.connexVars ∧
      ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc ct.formula := by
  rcases exists_pair_superset ct.connexVars hcard with ⟨x, y, hxy, hsub⟩
  have hfront_list : ∀ (ts : List (GJTTree arity C)), ts ≠ [] →
      (∀ t ∈ ts, t.IsValid ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars ⊆ {x, y}) →
      ∃ φ : FOFormula arity C,
        φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧
        ∀ (K : Type) [CommSemiring K],
          φ.Equiv K Voc (FOFormula.bigAnd (ts.map GJTTree.rootFormula)) := by
    intro ts hne hts
    induction ts with
    | nil => exact absurd rfl hne
    | cons t rest ih =>
      rcases hts t (List.mem_cons_self ..) with ⟨hvt, hbt, hovt, hst⟩
      rcases lemma_from_rooted_query_plan_to_foTwo t hvt hbt hovt hxy hst with
        ⟨φ₁, hfo₁, hov₁, hall₁, _, heq₁⟩
      cases rest with
      | nil =>
        exact ⟨φ₁, hfo₁, hov₁, hall₁, fun K _ => heq₁ K⟩
      | cons t₂ rest' =>
        rcases ih (List.cons_ne_nil t₂ rest') (fun u hu => hts u (List.mem_cons_of_mem _ hu)) with
          ⟨φ₂, hfo₂, hov₂, hall₂, heq₂⟩
        have hall : (FOFormula.and φ₁ φ₂).allVars ⊆ {x, y} := Finset.union_subset hall₁ hall₂
        refine ⟨.and φ₁ φ₂, ⟨⟨hfo₁.1, hfo₂.1⟩, ⟨hfo₁.2.1, hfo₂.2.1⟩,
            (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩,
          ⟨hov₁, hov₂⟩, hall, fun K _ => ?_⟩
        exact FOFormula.equiv_and (heq₁ K) (heq₂ K)
  rcases hfront_list ct.frontierTrees ct.frontierTrees_nonempty (fun t ht => by
      rcases ct.frontierTrees_props hval hbin hov t ht with ⟨hv, hb, ho, hs⟩
      exact ⟨hv, hb, ho, hs.trans hsub⟩) with ⟨φ, hfo, hovf, _, heq⟩
  refine ⟨φ, hfo, hovf, ?_, fun K _ => ?_⟩
  · have he := FOFormula.equiv_trans (heq ℕ)
      (FOFormula.equiv_symm
        (lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
          (Voc := Voc) ct hval ℕ))
    exact he.1.trans (ct.formula_freeVars hval.1)
  · exact FOFormula.equiv_trans (heq K)
      (FOFormula.equiv_symm
        (lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
          (Voc := Voc) ct hval K))

end QPToFO2

section FO2ToQP

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Helper normal form for `prop_from_foTwo_to_qp`: every `FO^∧_2` formula over `Voc` is equivalent
either to a single valid binary `GJTTree`, or (when `freeVars = {x, y}` with `x ≠ y`) to a
conjunction of two valid binary `GJTTree`s rooted at `{x}` and `{y}`. -/
private theorem foTwo_to_one_or_two_gjt (φ : FOFormula arity C)
    (hfo : φ.IsFO2) (hov : φ.OverVoc Voc) :
    (∃ t : GJTTree arity C,
      t.IsValid ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars = φ.freeVars ∧
      ∀ (K : Type) [CommSemiring K], t.rootFormula.Equiv K Voc φ) ∨
    (∃ (x y : Var) (t₁ t₂ : GJTTree arity C),
      x ≠ y ∧ φ.freeVars = {x, y} ∧
      t₁.IsValid ∧ t₁.IsBinary ∧ t₁.OverVoc Voc ∧ t₁.rootVars = {x} ∧
      t₂.IsValid ∧ t₂.IsBinary ∧ t₂.OverVoc Voc ∧ t₂.rootVars = {y} ∧
      ∀ (K : Type) [CommSemiring K],
        (FOFormula.and t₁.rootFormula t₂.rootFormula).Equiv K Voc φ) := by
  induction φ with
  | rel r args =>
    left
    refine ⟨.leaf (.rel r args), ⟨trivial, trivial⟩, ?_, ?_, rfl,
      fun K _ => by rw [gjt_leaf_rootFormula]; exact ⟨rfl, fun _ _ => rfl⟩⟩
    · intro a ha; rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; exact hfo.2.1
    · intro a ha; rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; exact hov
  | le x c =>
    left
    refine ⟨.leaf (.le x c), ⟨trivial, trivial⟩, ?_, ?_, rfl,
      fun K _ => by rw [gjt_leaf_rootFormula]; exact ⟨rfl, fun _ _ => rfl⟩⟩
    · intro a ha; rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; trivial
    · intro a ha; rw [GJTTree.atoms_leaf, List.mem_singleton] at ha; subst ha; exact hov
  | or _ _ => exact False.elim hfo.1
  | ex z ψ ih =>
    have hψ_fo : ψ.IsFO2 := ⟨hfo.1, hfo.2.1,
      (Finset.card_le_card (Finset.subset_insert z _)).trans hfo.2.2⟩
    rcases ih hψ_fo hov with ⟨t, hv, hb, ho, hr, heq⟩ |
      ⟨x, y, t₁, t₂, hxy, hfv, hv₁, hb₁, ho₁, hr₁, hv₂, hb₂, ho₂, hr₂, heq⟩
    · left
      let vs := ψ.freeVars.erase z
      let u : GJTTree arity C := .unary vs t
      have hvs_sub : vs ⊆ t.rootVars := hr ▸ Finset.erase_subset z _
      have hu_val : u.IsValid :=
        ⟨⟨hvs_sub, hv.1⟩, fun w hw => hvs_sub (Finset.mem_inter.mp hw).1, hv.2⟩
      refine ⟨u, hu_val, hb, ho, rfl, fun K _ => ?_⟩
      have hproj := lemma_child_formula_projection (Voc := Voc) hu_val K
      refine FOFormula.equiv_trans hproj ?_
      by_cases hz : z ∈ ψ.freeVars
      · have hsdiff : t.rootVars \ vs = {z} := by
          rw [hr]; ext w
          by_cases hwz : w = z <;> simp [vs, hwz, hz]
        rw [hsdiff, Finset.toList_singleton]
        exact FOFormula.equiv_ex z (heq K)
      · have hsdiff : t.rootVars \ vs = ∅ := by
          dsimp only [vs]
          rw [hr, Finset.erase_eq_of_notMem hz, Finset.sdiff_self]
        rw [hsdiff, Finset.toList_empty]
        refine ⟨by rw [FOFormula.exList_nil, GJTTree.rootFormula_freeVars hv.1, hr,
            FOFormula.freeVars_ex, Finset.erase_eq_of_notMem hz], fun db ν => ?_⟩
        simp only [FOFormula.exList_nil, (heq K).2 db ν,
          FOFormula.eval_ex, hz,
          ↓reduceIte]
    · by_cases hzx : z = x
      · subst hzx
        left
        let u₁ : GJTTree arity C := .unary ∅ t₁
        have hu₁_val : u₁.IsValid :=
          ⟨⟨Finset.empty_subset _, hv₁.1⟩, by simp, hv₁.2⟩
        rcases gjt_mergeSub (Voc := Voc) u₁ t₂ hu₁_val hv₂ hb₁ hb₂ ho₁ ho₂
          (Finset.empty_subset _) with ⟨t, hv, _, hb, ho, hr, hmeq⟩
        refine ⟨t, hv, hb, ho, ?_, fun K _ => ?_⟩
        · rw [hr, hr₂, FOFormula.freeVars_ex, hfv]
          ext w; by_cases hwy : w = y <;> simp [hwy, hxy.symm]
        · refine FOFormula.equiv_trans (hmeq K) ?_
          have hproj := lemma_child_formula_projection (Voc := Voc) hu₁_val K
          have h1 : (FOFormula.and u₁.rootFormula t₂.rootFormula).Equiv K Voc
              (.and (.ex z t₁.rootFormula) t₂.rootFormula) := by
            refine FOFormula.equiv_trans (FOFormula.equiv_and hproj ⟨rfl, fun _ _ => rfl⟩) ?_
            rw [hr₁, Finset.sdiff_empty, Finset.toList_singleton]
            exact ⟨rfl, fun _ _ => rfl⟩
          refine FOFormula.equiv_trans h1 ?_
          refine ⟨(by
            rw [FOFormula.freeVars_and, FOFormula.freeVars_ex, FOFormula.freeVars_ex,
              GJTTree.rootFormula_freeVars hv₁.1, GJTTree.rootFormula_freeVars hv₂.1, hr₁, hr₂, hfv]
            ext w; by_cases hwy : w = y <;> simp [hwy, hxy.symm]), fun db ν => ?_⟩
          rw [← FOFormula.eval_ex_and_right db t₁.rootFormula_isSafe t₂.rootFormula_isSafe
              (by rw [GJTTree.rootFormula_freeVars hv₂.1, hr₂]; simpa using hxy)]
          exact (FOFormula.equiv_ex z (heq K)).2 db ν
      · by_cases hzy : z = y
        · subst hzy
          left
          let u₂ : GJTTree arity C := .unary ∅ t₂
          have hu₂_val : u₂.IsValid :=
            ⟨⟨Finset.empty_subset _, hv₂.1⟩, by simp, hv₂.2⟩
          rcases gjt_mergeSub (Voc := Voc) u₂ t₁ hu₂_val hv₁ hb₂ hb₁ ho₂ ho₁
            (Finset.empty_subset _) with ⟨t, hv, _, hb, ho, hr, hmeq⟩
          refine ⟨t, hv, hb, ho, ?_, fun K _ => ?_⟩
          · rw [hr, hr₁, FOFormula.freeVars_ex, hfv]
            ext w; by_cases hwx : w = x <;> simp [hwx, hxy]
          · refine FOFormula.equiv_trans (hmeq K) ?_
            have hproj := lemma_child_formula_projection (Voc := Voc) hu₂_val K
            refine ⟨(by
              rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hu₂_val.1,
                GJTTree.rootFormula_freeVars hv₁.1, hr₁, FOFormula.freeVars_ex, hfv]
              ext w
              by_cases hwx : w = x <;> simp [hwx, hxy, u₂]), fun db ν => ?_⟩
            rw [FOFormula.eval_and, hproj.2 db ν, hr₂, Finset.sdiff_empty, Finset.toList_singleton,
              FOFormula.exList_cons, FOFormula.exList_nil, mul_comm]
            change (FOFormula.and t₁.rootFormula (.ex z t₂.rootFormula)).eval db ν = _
            rw [← FOFormula.eval_ex_and_left db t₁.rootFormula_isSafe t₂.rootFormula_isSafe
                (by rw [GJTTree.rootFormula_freeVars hv₁.1, hr₁]; simpa using Ne.symm hxy)]
            exact (FOFormula.equiv_ex z (heq K)).2 db ν
        · right
          have hznot : z ∉ ψ.freeVars := by simp [hfv, hzx, hzy]
          refine ⟨x, y, t₁, t₂, hxy, by simp [hfv, hzx, hzy],
            hv₁, hb₁, ho₁, hr₁, hv₂, hb₂, ho₂, hr₂, fun K _ => ?_⟩
          refine ⟨by rw [(heq K).1, FOFormula.freeVars_ex, Finset.erase_eq_of_notMem hznot],
            fun db ν => ?_⟩
          simp only [FOFormula.eval_and,
            FOFormula.eval_ex, hznot, ↓reduceIte]
          exact (heq K).2 db ν
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have hfo₁ : ψ₁.IsFO2 := ⟨hfo.1.1, hfo.2.1.1,
      (Finset.card_le_card Finset.subset_union_left).trans hfo.2.2⟩
    have hfo₂ : ψ₂.IsFO2 := ⟨hfo.1.2, hfo.2.1.2,
      (Finset.card_le_card Finset.subset_union_right).trans hfo.2.2⟩
    have hcard_u : (ψ₁.freeVars ∪ ψ₂.freeVars).card ≤ 2 :=
      (Finset.card_le_card (FOFormula.freeVars_subset_allVars (.and ψ₁ ψ₂))).trans hfo.2.2
    rcases ih₁ hfo₁ hov.1 with ⟨t₁, hv₁, hb₁, ho₁, hr₁, heq₁⟩ |
      ⟨x, y, a₁, a₂, hxy, hfv₁, hva₁, hba₁, hoa₁, hra₁, hva₂, hba₂, hoa₂, hra₂, heq₁⟩
    · rcases ih₂ hfo₂ hov.2 with ⟨t₂, hv₂, hb₂, ho₂, hr₂, heq₂⟩ |
        ⟨x, y, b₁, b₂, hxy, hfv₂, hvb₁, hbb₁, hob₁, hrb₁, hvb₂, hbb₂, hob₂, hrb₂, heq₂⟩
      · by_cases h12 : t₁.rootVars ⊆ t₂.rootVars
        · left
          rcases gjt_mergeSub (Voc := Voc) t₁ t₂ hv₁ hv₂ hb₁ hb₂ ho₁ ho₂ h12 with
            ⟨t, hv, _, hb, ho, hr, hmeq⟩
          refine ⟨t, hv, hb, ho, ?_, fun K _ =>
            FOFormula.equiv_trans (hmeq K) (FOFormula.equiv_and (heq₁ K) (heq₂ K))⟩
          rw [hr, FOFormula.freeVars_and, ← hr₁, ← hr₂, Finset.union_eq_right.mpr h12]
        · by_cases h21 : t₂.rootVars ⊆ t₁.rootVars
          · left
            rcases gjt_mergeSub (Voc := Voc) t₂ t₁ hv₂ hv₁ hb₂ hb₁ ho₂ ho₁ h21 with
              ⟨t, hv, _, hb, ho, hr, hmeq⟩
            refine ⟨t, hv, hb, ho, ?_, fun K _ => FOFormula.equiv_trans (hmeq K) ?_⟩
            · rw [hr, FOFormula.freeVars_and, ← hr₁, ← hr₂, Finset.union_eq_left.mpr h21]
            · refine ⟨by rw [FOFormula.freeVars_and, FOFormula.freeVars_and,
                  GJTTree.rootFormula_freeVars hv₁.1, GJTTree.rootFormula_freeVars hv₂.1, hr₁, hr₂,
                  Finset.union_comm], fun db ν => ?_⟩
              simp [(heq₁ K).2 db ν, (heq₂ K).2 db ν, mul_comm]
          · -- Neither subset of the other, and union has card ≤ 2 → two distinct singletons!
            rcases Finset.not_subset.mp h12 with ⟨x, hx1, hx2⟩
            rcases Finset.not_subset.mp h21 with ⟨y, hy2, hy1⟩
            have hxy : x ≠ y := fun h => hx2 (h ▸ hy2)
            have hpair_sub : ({x, y} : Finset Var) ⊆ t₁.rootVars ∪ t₂.rootVars := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_union_left _ hx1
              · exact Finset.mem_union_right _ (Finset.mem_singleton.mp hw' ▸ hy2)
            have hu_eq : t₁.rootVars ∪ t₂.rootVars = {x, y} := by
              refine (Finset.eq_of_subset_of_card_le hpair_sub ?_).symm
              rw [Finset.card_pair hxy, hr₁, hr₂]; exact hcard_u
            have hr1_eq : t₁.rootVars = {x} := by
              ext w; constructor
              · intro hw
                have hmem : w ∈ ({x, y} : Finset Var) := hu_eq ▸ Finset.mem_union_left _ hw
                rcases Finset.mem_insert.mp hmem with rfl | hwy
                · exact Finset.mem_singleton_self _
                · exact absurd (Finset.mem_singleton.mp hwy ▸ hw) hy1
              · intro hw; exact Finset.mem_singleton.mp hw ▸ hx1
            have hr2_eq : t₂.rootVars = {y} := by
              ext w; constructor
              · intro hw
                have hmem : w ∈ ({x, y} : Finset Var) := hu_eq ▸ Finset.mem_union_right _ hw
                rcases Finset.mem_insert.mp hmem with hwx | hwy
                · exact absurd (hwx ▸ hw) hx2
                · exact hwy
              · intro hw; exact Finset.mem_singleton.mp hw ▸ hy2
            right
            exact ⟨x, y, t₁, t₂, hxy, by rw [FOFormula.freeVars_and, ← hr₁, ← hr₂, hu_eq],
              hv₁, hb₁, ho₁, hr1_eq, hv₂, hb₂, ho₂, hr2_eq,
              fun K _ => FOFormula.equiv_and (heq₁ K) (heq₂ K)⟩
      · -- `ψ₁` is single `t₁`, `ψ₂` is split `(b₁, b₂)` on `{x, y}`.
        have ht1_sub : t₁.rootVars ⊆ {x, y} := by
          have hpair : ({x, y} : Finset Var) ⊆ ψ₁.freeVars ∪ ψ₂.freeVars :=
            hfv₂ ▸ Finset.subset_union_right
          have heq : ψ₁.freeVars ∪ ψ₂.freeVars = {x, y} :=
            (Finset.eq_of_subset_of_card_le hpair
              (by rw [Finset.card_pair hxy]; exact hcard_u)).symm
          rw [hr₁]; exact Finset.subset_union_left.trans heq.subset
        by_cases hx : x ∈ t₁.rootVars
        · by_cases hy : y ∈ t₁.rootVars
          · have hr1_xy : t₁.rootVars = {x, y} := by
              refine Finset.Subset.antisymm ht1_sub ?_
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hx
              · exact Finset.mem_singleton.mp hw' ▸ hy
            left
            rcases gjt_mergeSub (Voc := Voc) b₁ t₁ hvb₁ hv₁ hbb₁ hb₁ hob₁ ho₁
              (by rw [hrb₁, hr1_xy]; simp) with ⟨u, hvu, _, hbu, hou, hru, hmeu⟩
            rcases gjt_mergeSub (Voc := Voc) b₂ u hvb₂ hvu hbb₂ hbu hob₂ hou
              (by rw [hrb₂, hru, hr1_xy]; simp) with ⟨t, hv, _, hb, ho, hr, hmet⟩
            refine ⟨t, hv, hb, ho, by rw [hr, hru, hr1_xy, FOFormula.freeVars_and, ← hr₁, hr1_xy,
              hfv₂,
                Finset.union_idempotent], fun K _ => ?_⟩
            refine FOFormula.equiv_trans (hmet K) ?_
            refine ⟨(by
              rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hvb₂.1,
                GJTTree.rootFormula_freeVars hvu.1, hrb₂, hru, hr1_xy, FOFormula.freeVars_and,
                  ← hr₁,
                hr1_xy, hfv₂]
              ext w; simp), fun db ν => ?_⟩
            rw [FOFormula.eval_and, (hmeu K).2 db ν, FOFormula.eval_and, FOFormula.eval_and,
              ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and]
            ac_rfl
          · have hsub_x : t₁.rootVars ⊆ b₁.rootVars := by
              rw [hrb₁]; intro w hw
              rcases Finset.mem_insert.mp (ht1_sub hw) with rfl | hwy
              · exact Finset.mem_singleton_self _
              · exact absurd (Finset.mem_singleton.mp hwy ▸ hw) hy
            rcases gjt_mergeSub (Voc := Voc) t₁ b₁ hv₁ hvb₁ hb₁ hbb₁ ho₁ hob₁ hsub_x with
              ⟨u₁, hvu₁, _, hbu₁, hou₁, hru₁, hmeu₁⟩
            right
            refine ⟨x, y, u₁, b₂, hxy, (by
              rw [FOFormula.freeVars_and, ← hr₁, hfv₂]
              exact Finset.union_eq_right.mpr ht1_sub),
              hvu₁, hbu₁, hou₁, hru₁.trans hrb₁, hvb₂, hbb₂, hob₂, hrb₂, fun K _ => ?_⟩
            refine ⟨(by
              rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hvu₁.1,
                GJTTree.rootFormula_freeVars hvb₂.1, hru₁, hrb₁, hrb₂, FOFormula.freeVars_and,
                  ← hr₁,
                hfv₂, Finset.union_eq_right.mpr ht1_sub]; rfl), fun db ν => ?_⟩
            rw [FOFormula.eval_and, (hmeu₁ K).2 db ν, FOFormula.eval_and, FOFormula.eval_and,
              ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and, mul_assoc]
        · have hsub_y : t₁.rootVars ⊆ b₂.rootVars := by
            rw [hrb₂]; intro w hw
            rcases Finset.mem_insert.mp (ht1_sub hw) with rfl | hwy
            · exact absurd hw hx
            · exact hwy
          rcases gjt_mergeSub (Voc := Voc) t₁ b₂ hv₁ hvb₂ hb₁ hbb₂ ho₁ hob₂ hsub_y with
            ⟨u₂, hvu₂, _, hbu₂, hou₂, hru₂, hmeu₂⟩
          right
          refine ⟨x, y, b₁, u₂, hxy, (by
            rw [FOFormula.freeVars_and, ← hr₁, hfv₂]
            exact Finset.union_eq_right.mpr ht1_sub),
            hvb₁, hbb₁, hob₁, hrb₁, hvu₂, hbu₂, hou₂, hru₂.trans hrb₂, fun K _ => ?_⟩
          refine ⟨(by
            rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hvb₁.1,
              GJTTree.rootFormula_freeVars hvu₂.1, hrb₁, hru₂, hrb₂, FOFormula.freeVars_and, ← hr₁,
              hfv₂, Finset.union_eq_right.mpr ht1_sub]; rfl), fun db ν => ?_⟩
          rw [FOFormula.eval_and, (hmeu₂ K).2 db ν, FOFormula.eval_and, FOFormula.eval_and,
            ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and]
          ac_rfl
    · -- `ψ₁` is split `(a₁, a₂)` on `{x, y}`.
      rcases ih₂ hfo₂ hov.2 with ⟨t₂, hv₂, hb₂, ho₂, hr₂, heq₂⟩ |
        ⟨x', y', b₁, b₂, hx'y', hfv₂, hvb₁, hbb₁, hob₁, hrb₁, hvb₂, hbb₂, hob₂, hrb₂, heq₂⟩
      · have ht2_sub : t₂.rootVars ⊆ {x, y} := by
          have hpair : ({x, y} : Finset Var) ⊆ ψ₁.freeVars ∪ ψ₂.freeVars :=
            hfv₁ ▸ Finset.subset_union_left
          have heq : ψ₁.freeVars ∪ ψ₂.freeVars = {x, y} :=
            (Finset.eq_of_subset_of_card_le hpair
              (by rw [Finset.card_pair hxy]; exact hcard_u)).symm
          rw [hr₂]; exact Finset.subset_union_right.trans heq.subset
        by_cases hx : x ∈ t₂.rootVars
        · by_cases hy : y ∈ t₂.rootVars
          · have hr2_xy : t₂.rootVars = {x, y} := by
              refine Finset.Subset.antisymm ht2_sub ?_
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hx
              · exact Finset.mem_singleton.mp hw' ▸ hy
            left
            rcases gjt_mergeSub (Voc := Voc) a₁ t₂ hva₁ hv₂ hba₁ hb₂ hoa₁ ho₂
              (by rw [hra₁, hr2_xy]; simp) with ⟨u, hvu, _, hbu, hou, hru, hmeu⟩
            rcases gjt_mergeSub (Voc := Voc) a₂ u hva₂ hvu hba₂ hbu hoa₂ hou
              (by rw [hra₂, hru, hr2_xy]; simp) with ⟨t, hv, _, hb, ho, hr, hmet⟩
            refine ⟨t, hv, hb, ho, by rw [hr, hru, hr2_xy, FOFormula.freeVars_and, ← hr₂, hr2_xy,
              hfv₁,
                Finset.union_idempotent], fun K _ => ?_⟩
            refine FOFormula.equiv_trans (hmet K) ?_
            refine ⟨(by
              rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hva₂.1,
                GJTTree.rootFormula_freeVars hvu.1, hra₂, hru, hr2_xy, FOFormula.freeVars_and,
                  ← hr₂,
                hr2_xy, hfv₁]
              ext w; simp), fun db ν => ?_⟩
            rw [FOFormula.eval_and, (hmeu K).2 db ν, FOFormula.eval_and, FOFormula.eval_and,
              ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and]
            ac_rfl
          · have hsub_x : t₂.rootVars ⊆ a₁.rootVars := by
              rw [hra₁]; intro w hw
              rcases Finset.mem_insert.mp (ht2_sub hw) with rfl | hwy
              · exact Finset.mem_singleton_self _
              · exact absurd (Finset.mem_singleton.mp hwy ▸ hw) hy
            rcases gjt_mergeSub (Voc := Voc) t₂ a₁ hv₂ hva₁ hb₂ hba₁ ho₂ hoa₁ hsub_x with
              ⟨u₁, hvu₁, _, hbu₁, hou₁, hru₁, hmeu₁⟩
            right
            refine ⟨x, y, u₁, a₂, hxy, (by
              rw [FOFormula.freeVars_and, ← hr₂, hfv₁]
              exact Finset.union_eq_left.mpr ht2_sub),
              hvu₁, hbu₁, hou₁, hru₁.trans hra₁, hva₂, hba₂, hoa₂, hra₂, fun K _ => ?_⟩
            refine ⟨(by
              rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hvu₁.1,
                GJTTree.rootFormula_freeVars hva₂.1, hru₁, hra₁, hra₂, FOFormula.freeVars_and,
                  ← hr₂,
                hfv₁, Finset.union_eq_left.mpr ht2_sub]; rfl), fun db ν => ?_⟩
            rw [FOFormula.eval_and, (hmeu₁ K).2 db ν, FOFormula.eval_and, FOFormula.eval_and,
              ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and]
            ac_rfl
        · have hsub_y : t₂.rootVars ⊆ a₂.rootVars := by
            rw [hra₂]; intro w hw
            rcases Finset.mem_insert.mp (ht2_sub hw) with rfl | hwy
            · exact absurd hw hx
            · exact hwy
          rcases gjt_mergeSub (Voc := Voc) t₂ a₂ hv₂ hva₂ hb₂ hba₂ ho₂ hoa₂ hsub_y with
            ⟨u₂, hvu₂, _, hbu₂, hou₂, hru₂, hmeu₂⟩
          right
          refine ⟨x, y, a₁, u₂, hxy, (by
            rw [FOFormula.freeVars_and, ← hr₂, hfv₁]
            exact Finset.union_eq_left.mpr ht2_sub),
            hva₁, hba₁, hoa₁, hra₁, hvu₂, hbu₂, hou₂, hru₂.trans hra₂, fun K _ => ?_⟩
          refine ⟨(by
            rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hva₁.1,
              GJTTree.rootFormula_freeVars hvu₂.1, hra₁, hru₂, hra₂, FOFormula.freeVars_and, ← hr₂,
              hfv₁, Finset.union_eq_left.mpr ht2_sub]; rfl), fun db ν => ?_⟩
          rw [FOFormula.eval_and, (hmeu₂ K).2 db ν, FOFormula.eval_and, FOFormula.eval_and,
            ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and]
          ac_rfl
      · -- Both `ψ₁` and `ψ₂` are split; since `|ψ₁.freeVars ∪ ψ₂.freeVars| ≤ 2`,
        -- we have `{x', y'} = {x, y}`!
        have hpair_eq : ({x', y'} : Finset Var) = {x, y} := by
          have h1 : ({x, y} : Finset Var) ⊆ ψ₁.freeVars ∪ ψ₂.freeVars :=
            hfv₁ ▸ Finset.subset_union_left
          have h2 : ({x', y'} : Finset Var) ⊆ ψ₁.freeVars ∪ ψ₂.freeVars :=
            hfv₂ ▸ Finset.subset_union_right
          have heq1 := Finset.eq_of_subset_of_card_le h1
            (by rw [Finset.card_pair hxy]; exact hcard_u)
          have heq2 := Finset.eq_of_subset_of_card_le h2
            (by rw [Finset.card_pair hx'y']; exact hcard_u)
          exact heq2.trans heq1.symm
        have hcases : (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) := by
          have hx' : x' ∈ ({x, y} : Finset Var) := hpair_eq ▸ Finset.mem_insert_self x' {y'}
          have hy' : y' ∈ ({x, y} : Finset Var) :=
            hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y')
          rcases Finset.mem_insert.mp hx' with rfl | h1
          · rcases Finset.mem_insert.mp hy' with h2 | h2
            · exact absurd h2.symm hx'y'
            · exact Or.inl ⟨rfl, Finset.mem_singleton.mp h2⟩
          · have h1' := Finset.mem_singleton.mp h1
            subst h1'
            rcases Finset.mem_insert.mp hy' with rfl | h2
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd (Finset.mem_singleton.mp h2).symm hx'y'
        rcases hcases with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
        · subst x'; subst y'
          rcases gjt_mergeSub (Voc := Voc) a₁ b₁ hva₁ hvb₁ hba₁ hbb₁ hoa₁ hob₁
            (by rw [hra₁, hrb₁]) with ⟨u₁, hvu₁, _, hbu₁, hou₁, hru₁, hmeu₁⟩
          rcases gjt_mergeSub (Voc := Voc) a₂ b₂ hva₂ hvb₂ hba₂ hbb₂ hoa₂ hob₂
            (by rw [hra₂, hrb₂]) with ⟨u₂, hvu₂, _, hbu₂, hou₂, hru₂, hmeu₂⟩
          right
          refine ⟨x, y, u₁, u₂, hxy, by simp [hfv₁, hfv₂],
            hvu₁, hbu₁, hou₁, hru₁.trans hrb₁, hvu₂, hbu₂, hou₂, hru₂.trans hrb₂, fun K _ => ?_⟩
          refine ⟨(by
            rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hvu₁.1,
              GJTTree.rootFormula_freeVars hvu₂.1, hru₁, hru₂, hrb₁, hrb₂, FOFormula.freeVars_and,
              hfv₁, hfv₂]; ext w; simp), fun db ν => ?_⟩
          rw [FOFormula.eval_and, (hmeu₁ K).2 db ν, (hmeu₂ K).2 db ν, FOFormula.eval_and,
            FOFormula.eval_and,
            FOFormula.eval_and, ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and,
              FOFormula.eval_and]
          ac_rfl
        · subst x'; subst y'
          rcases gjt_mergeSub (Voc := Voc) a₁ b₂ hva₁ hvb₂ hba₁ hbb₂ hoa₁ hob₂
            (by rw [hra₁, hrb₂]) with ⟨u₁, hvu₁, _, hbu₁, hou₁, hru₁, hmeu₁⟩
          rcases gjt_mergeSub (Voc := Voc) a₂ b₁ hva₂ hvb₁ hba₂ hbb₁ hoa₂ hob₁
            (by rw [hra₂, hrb₁]) with ⟨u₂, hvu₂, _, hbu₂, hou₂, hru₂, hmeu₂⟩
          right
          refine ⟨x, y, u₁, u₂, hxy, by rw [FOFormula.freeVars_and, hfv₁, hfv₂, hpair_eq,
              Finset.union_idempotent],
            hvu₁, hbu₁, hou₁, hru₁.trans hrb₂, hvu₂, hbu₂, hou₂, hru₂.trans hrb₁, fun K _ => ?_⟩
          refine ⟨(by
            rw [FOFormula.freeVars_and, GJTTree.rootFormula_freeVars hvu₁.1,
              GJTTree.rootFormula_freeVars hvu₂.1, hru₁, hru₂, hrb₂, hrb₁, FOFormula.freeVars_and,
              hfv₁, hfv₂, hpair_eq, Finset.union_idempotent]; rfl), fun db ν => ?_⟩
          rw [FOFormula.eval_and, (hmeu₁ K).2 db ν, (hmeu₂ K).2 db ν, FOFormula.eval_and,
            FOFormula.eval_and,
            FOFormula.eval_and, ← (heq₁ K).2 db ν, ← (heq₂ K).2 db ν, FOFormula.eval_and,
              FOFormula.eval_and]
          ac_rfl

/-- **Proposition (`prop:from-foTwo-to-qp`)**: For every `FO^∧_2` formula `φ` over `Voc`, there
exists a valid binary query plan `(T, N)` over `Voc` with `var(N) = free(φ)` whose formula `φ[T, N]`
is equivalent to `φ` over every `CommSemiring K`. -/
public theorem prop_from_foTwo_to_qp (φ : FOFormula arity C)
    (hfo : φ.IsFO2) (hov : φ.OverVoc Voc) :
    ∃ ct : ConnexTree arity C,
      ct.IsValid ∧ ct.toGJT.IsBinary ∧ ct.toGJT.OverVoc Voc ∧ ct.connexVars = φ.freeVars ∧
      ∀ (K : Type) [CommSemiring K], ct.formula.Equiv K Voc φ := by
  rcases foTwo_to_one_or_two_gjt (Voc := Voc) φ hfo hov with
    ⟨t, hv, hb, ho, hr, heq⟩ |
    ⟨x, y, t₁, t₂, hxy, hfv, hv₁, hb₁, ho₁, hr₁, hv₂, hb₂, ho₂, hr₂, heq⟩
  · exact ⟨.frontier t, hv, hb, ho, hr, heq⟩
  · rcases gjt_alphaDisjoint (Voc := Voc) t₁ hv₁ t₂.allVars with
      ⟨u₁, huv₁, _, hub₁, huov₁, hur₁, hdisj₁, hequ₁⟩
    rcases gjt_alphaDisjoint (Voc := Voc) t₂ hv₂ u₁.allVars with
      ⟨u₂, huv₂, _, hub₂, huov₂, hur₂, hdisj₂, hequ₂⟩
    let ct : ConnexTree arity C := .binary ∅ (.frontier u₁) (.frontier u₂)
    have hdisj_all : Disjoint u₁.allVars u₂.allVars := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      by_cases hw1r : w ∈ u₁.rootVars
      · by_cases hw2r : w ∈ u₂.rootVars
        · have hwx : w = x := Finset.mem_singleton.mp (hr₁ ▸ hur₁ ▸ hw1r)
          have hwy : w = y := Finset.mem_singleton.mp (hr₂ ▸ hur₂ ▸ hw2r)
          exact hxy (hwx.symm.trans hwy)
        · exact Finset.disjoint_left.mp hdisj₂ (Finset.mem_sdiff.mpr ⟨hw₂, hw2r⟩) hw₁
      · by_cases hw2r : w ∈ u₂.rootVars
        · exact Finset.disjoint_left.mp hdisj₁ (Finset.mem_sdiff.mpr ⟨hw₁, hw1r⟩)
            (t₂.rootVars_subset_allVars (hur₂ ▸ hw2r))
        · exact Finset.disjoint_left.mp hdisj₂ (Finset.mem_sdiff.mpr ⟨hw₂, hw2r⟩) hw₁
    have hval : ct.IsValid := by
      refine ⟨⟨Or.inl (Finset.empty_subset _), huv₁.1, huv₂.1⟩,
        by simp, by simp, ?_, huv₁.2, huv₂.2⟩
      intro w hw
      exact absurd (Finset.mem_inter.mp hw).2
        (Finset.disjoint_left.mp hdisj_all (Finset.mem_inter.mp hw).1)
    have hbin : ct.toGJT.IsBinary := fun a ha => by
      rcases List.mem_append.mp ha with ha₁ | ha₂
      · exact hub₁ hb₁ a ha₁
      · exact hub₂ hb₂ a ha₂
    have hovc : ct.toGJT.OverVoc Voc := fun a ha => by
      rcases List.mem_append.mp ha with ha₁ | ha₂
      · exact huov₁ ho₁ a ha₁
      · exact huov₂ ho₂ a ha₂
    have hcon : ct.connexVars = φ.freeVars := by
      simp [ct, hur₁, hur₂, hr₁, hr₂, hfv]
    refine ⟨ct, hval, hbin, hovc, hcon, fun K _ => ?_⟩
    have hfront := lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
      (Voc := Voc) ct hval K
    refine FOFormula.equiv_trans hfront ?_
    simp only [ct, ConnexTree.frontierTrees_frontier,
      ConnexTree.frontierTrees_binary, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, FOFormula.bigAnd_singleton, FOFormula.bigAnd_cons_cons]
    exact FOFormula.equiv_trans (FOFormula.equiv_and (hequ₁ K) (hequ₂ K)) (heq K)

/-- **Theorem (`theo:free-connex-binary-cq-equiv-foTwo`)**:
1. Every free-connex binary CQ `Q` over `Voc` has an equivalent `FO^∧_2` formula `φ` over `Voc`.
2. Conversely, every `FO^∧_2` formula `φ` over `Voc`, paired with any fresh head relation `H ∉ Voc`
   and head tuple `headVars : Fin (arity H) → Var` of arity `≤ 2` whose range is `φ.freeVars`, has
   an equivalent free-connex binary CQ `Q` over `Voc` with head `H`. -/
public theorem theo_free_connex_binary_cq_equiv_foTwo :
    (∀ (Q : CQ arity C Voc), Q.IsBinary → Q.IsFreeConnex →
      ∃ φ : FOFormula arity C,
        φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.freeVars = Q.freeVars ∧
        ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc Q.bodyFormula) ∧
    (∀ (φ : FOFormula arity C), φ.IsFO2 → φ.OverVoc Voc →
      ∀ (H : R), H ∉ Voc.rels → arity H ≤ 2 →
      ∀ (headVars : Fin (arity H) → Var), Finset.univ.image headVars = φ.freeVars →
        ∃ Q : CQ arity C Voc,
          Q.head = H ∧ HEq Q.headVars headVars ∧ Q.IsBinary ∧ Q.IsFreeConnex ∧
          ∀ (K : Type) [CommSemiring K], Q.bodyFormula.Equiv K Voc φ) := by
  constructor
  · intro Q hbin hfc
    rcases (prop_free_connex_iff_syntactic_qp Q hbin).mp hfc with ⟨ct, hval, hperm, hcon⟩
    have hbin_ct : ct.toGJT.IsBinary := fun a ha => hbin.2 a (hperm.subset ha)
    have hov_ct : ct.toGJT.OverVoc Voc := fun a ha => Q.atoms_overVoc a (hperm.subset ha)
    have hcard : ct.connexVars.card ≤ 2 := by
      rw [hcon, CQ.freeVars_eq]
      calc (Finset.univ.image Q.headVars).card ≤ (Finset.univ : Finset (Fin (arity Q.head))).card :=
            Finset.card_image_le
        _ = arity Q.head := by simp
        _ ≤ 2 := hbin.1
    rcases prop_from_qp_to_foTwo ct hval hbin_ct hov_ct hcard with ⟨φ, hfo, hovf, hfv, heq⟩
    exact ⟨φ, hfo, hovf, hfv.trans hcon,
      fun K _ => FOFormula.equiv_trans (heq K) (syntacticQP_eval_eq ⟨hval, hperm, hcon⟩ K)⟩
  · intro φ hfo hov H hH har headVars hhv
    rcases prop_from_foTwo_to_qp (Voc := Voc) φ hfo hov with ⟨ct, hval, hbin, hovc, hcon, heq⟩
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
        rw [hhv, ← hcon, ← GJTTree.allVars_eq_atomsVars hval.1, Finset.toList_toFinset]
        exact (Finset.sdiff_sdiff_eq_self ct.connexVars_subset_allVars).symm }
    have hsyn : ct.IsSyntacticFor Q := ⟨hval, List.Perm.refl _, by
      change ct.connexVars = Finset.univ.image headVars; rw [hhv, hcon]⟩
    have hfc : Q.IsFreeConnex := (prop_free_connex_iff_syntactic_qp Q ⟨har, hbin⟩).mpr ⟨ct, hsyn⟩
    refine ⟨Q, rfl, HEq.rfl, ⟨har, hbin⟩, hfc, fun K _ => ?_⟩
    exact FOFormula.equiv_trans (FOFormula.equiv_symm (syntacticQP_eval_eq hsyn K)) (heq K)

end FO2ToQP

end

end Papers.arxiv_2310_04118
