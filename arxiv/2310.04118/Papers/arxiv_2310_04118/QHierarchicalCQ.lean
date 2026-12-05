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

public import Papers.arxiv_2310_04118.QHierarchicalMatlang

/-!
# Equivalence of `qh-MATLANG` and Q-Hierarchical Binary CQs

This module proves `drop_covered_ineqs_consistent`, `wellTyped_allAtom_qHierarchical_cq_to_foTwoH`,
and `theo_qhLang_equiv_q_hierarchical_cq` (`theo:qhLang-equiv-q-hierarchical-cq`) from Section 5.2
of arXiv:2310.04118.
-/

namespace Papers.arxiv_2310_04118

noncomputable section

section QHCQEquiv

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-! ### Dropping covered inequalities and well-typed guarded QP → `h-FO^∧_2` -/

/-- Every all-atom q-hierarchical CQ is covered-q-hierarchical (hence its relational part is
q-hierarchical). -/
public theorem CQ.IsAllAtomQHierarchical.toCoveredQHierarchical {Q : CQ arity C Voc}
    (h : Q.IsAllAtomQHierarchical) : Q.IsCoveredQHierarchical := by
  refine ⟨fun x y => ?_, fun x y hx hxne hss => ?_⟩
  · rcases h.1 x y with hsub | hsub | hdisj
    · left; intro i hi
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi' : i ∈ Q.allAtomIndices y := hsub (by
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi.2)
      exact ⟨hi.1, by simpa [CQ.allAtomIndices_eq] using hi'⟩
    · right; left; intro i hi
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi' : i ∈ Q.allAtomIndices x := hsub (by
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi.2)
      exact ⟨hi.1, by simpa [CQ.allAtomIndices_eq] using hi'⟩
    · right; right; rw [Finset.disjoint_left]
      intro i hix hiy
      exact Finset.disjoint_left.mp hdisj
        (by simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp hix).2.2)
        (by simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp hiy).2.2)
  · rcases Finset.exists_of_ssubset hss with ⟨j, hjy, hjnx⟩
    simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hjy hjnx
    have hj_in_y : j ∈ Q.allAtomIndices y := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]; exact hjy.2
    have hj_not_x : j ∉ Q.allAtomIndices x := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hxj => hjnx ⟨hjy.1, hxj⟩
    have hnot_yx : ¬ Q.allAtomIndices y ⊆ Q.allAtomIndices x := fun hsub => hj_not_x (hsub hj_in_y)
    rcases hxne with ⟨i, hix⟩
    have hiy : i ∈ Q.relAtomIndices y := hss.subset hix
    have hnot_disj : ¬ Disjoint (Q.allAtomIndices x) (Q.allAtomIndices y) := fun hd =>
      Finset.disjoint_left.mp hd
        (by simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp hix).2.2)
        (by simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp hiy).2.2)
    have hxy_sub : Q.allAtomIndices x ⊆ Q.allAtomIndices y :=
      (h.1 x y).resolve_right fun hr => hr.elim hnot_yx hnot_disj
    exact h.2 x y hx (Finset.ssubset_iff_subset_ne.mpr ⟨hxy_sub, fun heq =>
      hj_not_x (heq ▸ hj_in_y)⟩)

/-- Every relational q-hierarchical CQ is covered-q-hierarchical. -/
public theorem CQ.IsQHierarchical.toCoveredQHierarchical {Q : CQ arity C Voc}
    (h : Q.IsQHierarchical) : Q.IsCoveredQHierarchical :=
  ⟨h.1, fun x y hx _ hss => h.2 x y hx hss⟩

/-- Helper: peeling `WellTypedFormula` across `FOFormula.exList`. -/
private theorem wellTyped_of_exList_qh {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C}
    {τ : Var → SizeSym S} (ys : List Var)
    (hwt : WellTypedFormula enc (FOFormula.exList ys φ) τ) :
    ∃ τ' : Var → SizeSym S, WellTypedFormula enc φ τ' ∧
      ∀ x ∈ φ.freeVars \ ys.toFinset, τ x = τ' x := by
  induction ys generalizing τ with
  | nil => exact ⟨τ, hwt, fun _ _ => rfl⟩
  | cons y rest ih =>
    cases hwt with | ex hwt1 heq1 =>
    rcases ih hwt1 with ⟨τ', hwt', heq'⟩
    refine ⟨τ', hwt', fun x hx => ?_⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxφ, hxnot⟩
    have hxy : x ≠ y := fun h => hxnot (by simp [h])
    have hxrest : x ∉ rest.toFinset := fun h => hxnot (by simp [h])
    have hxmem : x ∈ (FOFormula.exList rest φ).freeVars.erase y := by
      rw [FOFormula.exList_freeVars]
      exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_sdiff.mpr ⟨hxφ, hxrest⟩⟩
    exact (heq1 x hxmem).trans (heq' x (Finset.mem_sdiff.mpr ⟨hxφ, hxrest⟩))

/-- Helper: peeling `WellTypedFormula` across `CQ.atomsFormula`. -/
private theorem wellTyped_atoms_of_atomsFormula_qh {enc : SchemaEncoding Sch Voc}
    {as : List (CQAtom arity C)} (hne : as ≠ []) {τ : Var → SizeSym S}
    (hwt : WellTypedFormula enc (CQ.atomsFormula as) τ) :
    ∀ a ∈ as, WellTypedFormula enc a.toFormula τ := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro b hb; rw [List.mem_singleton] at hb; subst hb; exact hwt
    | cons b bs =>
      cases hwt with | and h1 h2 =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact h1
      · exact ih (List.cons_ne_nil b bs) h2 c hmem

/-- Helper: building `WellTypedFormula` on `CQ.atomsFormula` from atomwise well-typing. -/
private theorem wellTyped_atomsFormula_of_atoms {enc : SchemaEncoding Sch Voc}
    {as : List (CQAtom arity C)} (hne : as ≠ []) {τ : Var → SizeSym S}
    (hwt : ∀ a ∈ as, WellTypedFormula enc a.toFormula τ) :
    WellTypedFormula enc (CQ.atomsFormula as) τ := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact hwt a (List.mem_singleton_self a)
    | cons b bs =>
      exact .and (hwt a (List.mem_cons_self ..))
        (ih (List.cons_ne_nil b bs) fun c hc => hwt c (List.mem_cons_of_mem _ hc))

/-- Helper: evaluate `CQ.atomsFormula` as the list product of atom evaluations. -/
private theorem atomsFormula_eval_eq_prod {K : Type*} [CommSemiring K] (db : Database K Voc)
    {as : List (CQAtom arity C)} (hne : as ≠ []) (ν : Var → ℕ+) :
    (CQ.atomsFormula as).eval db ν = (as.map fun a => a.toFormula.eval db ν).prod := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [CQ.atomsFormula_cons_cons, FOFormula.eval_and, ih (List.cons_ne_nil b bs)]
      simp

/-- Helper: partition a list product along a boolean predicate `p`. -/
private theorem list_prod_filter_split {α K : Type*} [CommSemiring K] (l : List α)
    (f : α → K) (p : α → Bool) :
    (l.map f).prod = ((l.filter p).map f).prod * ((l.filter (fun a => !p a)).map f).prod := by
  induction l with
  | nil => simp
  | cons a rest ih => cases hp : p a <;> simp [List.filter, hp, ih] <;> ac_rfl

/-- Helper: index-preserving embedding from `l.filter p` into `l`, surjective on `q`-atoms
whenever `p` keeps all `q`-atoms. -/
private theorem filter_rel_embed {α : Type*} (l : List α) (q p : α → Bool)
    (hp : ∀ a ∈ l, q a = true → p a = true) :
    ∃ f : Fin (l.filter p).length → Fin l.length,
      (∀ i, (l.filter p)[i] = l[f i]) ∧
      (∀ j : Fin l.length, q l[j] = true → ∃ i, f i = j) := by
  induction l with
  | nil => exact ⟨Fin.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | cons a rest ih =>
    rcases ih (fun b hb hr => hp b (List.mem_cons_of_mem _ hb) hr) with ⟨f, hget, hsur⟩
    cases hpa : p a
    · have hfl : (a :: rest).filter p = rest.filter p := by simp [hpa]
      refine ⟨fun i => (f (Fin.cast (congrArg List.length hfl) i)).succ,
        fun i => ?_, fun j hj => ?_⟩
      · have h := hget (Fin.cast (congrArg List.length hfl) i)
        simpa [hfl] using h
      · cases j using Fin.cases with
        | zero => exfalso; exact Bool.false_ne_true (hpa ▸ hp a List.mem_cons_self hj)
        | succ j' =>
          rcases hsur j' hj with ⟨i, hi⟩
          exact ⟨Fin.cast (congrArg List.length hfl.symm) i, by simp [hi]⟩
    · have hfl : (a :: rest).filter p = a :: rest.filter p := by simp [hpa]
      refine ⟨fun i => Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun i' => (f i').succ)
          (Fin.cast (congrArg List.length hfl) i), fun i => ?_, fun j hj => ?_⟩
      · have hi_eq : (List.filter p (a :: rest))[i] =
            (a :: rest.filter p)[Fin.cast (congrArg List.length hfl) i] := by
          simp [hfl]
        have haux : ∀ i' : Fin (a :: rest.filter p).length,
            (a :: rest.filter p)[i'] =
            (a :: rest)[Fin.cases (motive := fun _ => Fin (a :: rest).length)
              ⟨0, Nat.zero_lt_succ _⟩ (fun k => (f k).succ) i'] := by
          intro i'; cases i' using Fin.cases with
          | zero => rfl
          | succ k => exact hget k
        exact hi_eq.trans (haux _)
      · cases j using Fin.cases with
        | zero => exact ⟨Fin.cast (congrArg List.length hfl.symm) ⟨0, Nat.zero_lt_succ _⟩, by simp⟩
        | succ j' =>
          rcases hsur j' hj with ⟨i', hi'⟩
          exact ⟨Fin.cast (congrArg List.length hfl.symm) i'.succ, by simp [hi']⟩

/-- Dropping all covered inequality atoms from a well-typed covered-q-hierarchical CQ `Q` yields
an all-atom q-hierarchical CQ `Q'` with the same head, `headVars`, arity, well-typing, and
identical semantics on every `enc`-consistent database over every `CommSemiring K`. -/
public theorem drop_covered_ineqs_consistent (enc : SchemaEncoding Sch Voc)
    (Q : CQ arity C Voc) (hqh : Q.IsCoveredQHierarchical)
    {τ : Var → SizeSym S} (hwt : WellTypedFormula enc Q.bodyFormula τ) :
    ∃ Q' : CQ arity C Voc,
      Q'.head = Q.head ∧ HEq Q'.headVars Q.headVars ∧
      (Q.IsBinary → Q'.IsBinary) ∧ Q'.IsAllAtomQHierarchical ∧
      WellTypedFormula enc Q'.bodyFormula τ ∧
      ∀ (K : Type) [CommSemiring K] (db : Database K Voc), enc.IsConsistent db →
        ∀ ν : Var → ℕ+, Q'.bodyFormula.eval db ν = Q.bodyFormula.eval db ν := by
  classical
  let keep : CQAtom arity C → Bool := fun a =>
    match a with | .rel _ _ => true | .le x _ => !decide (Q.IsCoveredVar x)
  let as' : List (CQAtom arity C) := Q.atoms.filter keep
  have hmem_as' : ∀ a, a ∈ as' ↔ a ∈ Q.atoms ∧ keep a = true := fun a => List.mem_filter
  have hne' : as' ≠ [] := by
    by_cases hrel : ∃ a ∈ Q.atoms, a.isRel = true
    · rcases hrel with ⟨a, ha, hr⟩
      exact List.ne_nil_of_mem ((hmem_as' a).mpr
        ⟨ha, by cases a <;> simp [keep, CQAtom.isRel_eq] at hr ⊢⟩)
    · rcases List.exists_mem_of_ne_nil Q.atoms Q.atoms_nonempty with ⟨a, ha⟩
      refine List.ne_nil_of_mem ((hmem_as' a).mpr ⟨ha, ?_⟩)
      cases a with
      | rel _ _ => rfl
      | le x c =>
        simp only [keep, Bool.not_eq_true', decide_eq_false_iff_not]
        rintro ⟨b, hb, hbr, _⟩; exact hrel ⟨b, hb, hbr⟩
  have hvars_eq : atomsVars as' = atomsVars Q.atoms := by
    ext w; simp only [mem_atomsVars_iff]
    constructor
    · rintro ⟨a, ha, hwa⟩; exact ⟨a, ((hmem_as' a).mp ha).1, hwa⟩
    · rintro ⟨a, ha, hwa⟩
      cases a with
      | rel r args => exact ⟨.rel r args, (hmem_as' _).mpr ⟨ha, rfl⟩, hwa⟩
      | le x c =>
        have hwx : w = x := Finset.mem_singleton.mp hwa; subst hwx
        by_cases hcov : Q.IsCoveredVar w
        · rcases hcov with ⟨b, hb, hbr, hwb⟩
          exact ⟨b, (hmem_as' b).mpr ⟨hb, by cases b <;> simp [keep, CQAtom.isRel_eq] at hbr ⊢⟩,
            hwb⟩
        · exact ⟨.le w c, (hmem_as' _).mpr ⟨ha, by simp [keep, hcov]⟩, hwa⟩
  let Q' : CQ arity C Voc :=
    { head := Q.head, head_not_mem := Q.head_not_mem, headVars := Q.headVars,
      boundVars := Q.boundVars, atoms := as', atoms_nonempty := hne',
      atoms_overVoc := fun a ha => Q.atoms_overVoc a ((hmem_as' a).mp ha).1,
      headVars_eq_free := by
        change Finset.univ.image Q.headVars = atomsVars as' \ Q.boundVars.toFinset
        rw [hvars_eq]; exact Q.headVars_eq_free }
  have hrel_only_cov : ∀ (i : Fin Q'.atoms.length) (x : Var),
      (Q'.atoms[i]).isRel = true → x ∈ (Q'.atoms[i]).vars → Q.IsCoveredVar x := fun i x hr hx =>
    ⟨Q'.atoms[i], ((hmem_as' _).mp (List.getElem_mem ..)).1, hr, hx⟩
  have hle_only_uncov : ∀ (i : Fin Q'.atoms.length) (x : Var),
      (Q'.atoms[i]).isRel = false → x ∈ (Q'.atoms[i]).vars → ¬ Q.IsCoveredVar x := by
    intro i x hnr hx
    have hk := ((hmem_as' _).mp (List.getElem_mem i.isLt)).2
    cases ha : Q'.atoms[i] with
    | rel r args => simp [ha, CQAtom.isRel_eq] at hnr
    | le y c =>
      have hk' : keep (.le y c) = true := ha ▸ hk
      have hx' : x ∈ (CQAtom.le (arity := arity) y c).vars := ha ▸ hx
      rw [Finset.mem_singleton.mp hx']; simpa [keep] using hk'
  rcases filter_rel_embed Q.atoms CQAtom.isRel keep
      (fun a _ hr => by cases a <;> simp [keep, CQAtom.isRel_eq] at hr ⊢) with
    ⟨emb, hemb_get, hemb_sur⟩
  have hcov_all_eq : ∀ x, Q.IsCoveredVar x → Q'.allAtomIndices x = Q'.relAtomIndices x := by
    intro x hcov; ext i
    simp only [CQ.allAtomIndices_eq, CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun hx => ⟨?_, hx⟩, fun h => h.2⟩
    cases hr : (Q'.atoms[i]).isRel
    · exact absurd hcov (hle_only_uncov i x hr hx)
    · rfl
  have hcov_sub_iff : ∀ x y, Q.IsCoveredVar x → Q.IsCoveredVar y →
      (Q'.allAtomIndices x ⊆ Q'.allAtomIndices y ↔ Q.relAtomIndices x ⊆ Q.relAtomIndices y) := by
    intro x y hcx hcy
    rw [hcov_all_eq x hcx, hcov_all_eq y hcy]
    constructor
    · intro hsub j hj
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hemb_sur j hj.1 with ⟨i, rfl⟩
      have hg : Q'.atoms[i] = Q.atoms[emb i] := hemb_get i
      have hiy := hsub (by
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hg]; exact hj)
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hiy
      rw [← hg]; exact hiy
    · intro hsub i hi
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hg : Q'.atoms[i] = Q.atoms[emb i] := hemb_get i
      have hjy := hsub (by
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hg]; exact hi)
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hjy
      rw [hg]; exact hjy
  have hcov_disj_iff : ∀ x y, Q.IsCoveredVar x → Q.IsCoveredVar y →
      (Disjoint (Q'.allAtomIndices x) (Q'.allAtomIndices y) ↔
        Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y)) := by
    intro x y hcx hcy
    rw [hcov_all_eq x hcx, hcov_all_eq y hcy, Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro hd j hjx hjy
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hjx hjy
      rcases hemb_sur j hjx.1 with ⟨i, rfl⟩
      have hg : Q'.atoms[i] = Q.atoms[emb i] := hemb_get i
      exact hd
        (by
          simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hg]; exact hjx)
        (by
          simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hg]; exact hjy)
    · intro hd i hix hiy
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
      have hg : Q'.atoms[i] = Q.atoms[emb i] := hemb_get i
      exact hd
        (by
          simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hg]; exact hix)
        (by
          simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hg]; exact hiy)
  have hall_qh : Q'.IsAllAtomQHierarchical := by
    refine ⟨fun x y => ?_, fun x y hx hss => ?_⟩
    · by_cases hcx : Q.IsCoveredVar x <;> by_cases hcy : Q.IsCoveredVar y
      · rcases hqh.1 x y with h | h | h
        · exact Or.inl ((hcov_sub_iff x y hcx hcy).mpr h)
        · exact Or.inr (Or.inl ((hcov_sub_iff y x hcy hcx).mpr h))
        · exact Or.inr (Or.inr ((hcov_disj_iff x y hcx hcy).mpr h))
      · right; right; rw [Finset.disjoint_left]; intro i hix hiy
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
        cases hr : (Q'.atoms[i]).isRel
        · exact hle_only_uncov i x hr hix hcx
        · exact hcy (hrel_only_cov i y hr hiy)
      · right; right; rw [Finset.disjoint_left]; intro i hix hiy
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
        cases hr : (Q'.atoms[i]).isRel
        · exact hle_only_uncov i y hr hiy hcy
        · exact hcx (hrel_only_cov i x hr hix)
      · by_cases hxy : x = y
        · left; subst hxy; exact Finset.Subset.refl _
        · right; right; rw [Finset.disjoint_left]; intro i hix hiy
          simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
          cases ha : Q'.atoms[i] with
          | rel r args => exact hcx (hrel_only_cov i x (by simp [ha, CQAtom.isRel_eq]) hix)
          | le z c =>
            rw [ha] at hix hiy
            exact hxy ((Finset.mem_singleton.mp hix).trans (Finset.mem_singleton.mp hiy).symm)
    · have hx_in : x ∈ atomsVars Q'.atoms := by
        have hx' : x ∈ atomsVars Q'.atoms \ Q'.boundVars.toFinset := by
          change x ∈ Finset.univ.image Q'.headVars at hx
          rwa [Q'.headVars_eq_free] at hx
        exact (Finset.mem_sdiff.mp hx').1
      rcases mem_atomsVars_iff.mp hx_in with ⟨a, ha, hxa⟩
      rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
      let ik : Fin Q'.atoms.length := ⟨k, hk⟩
      have hk_y : ik ∈ Q'.allAtomIndices y := hss.subset (by simp [CQ.allAtomIndices_eq, ik, hxa])
      have hya : y ∈ (Q'.atoms[ik]).vars := by simpa [CQ.allAtomIndices_eq] using hk_y
      have hcx : Q.IsCoveredVar x := by
        cases hr : (Q'.atoms[ik]).isRel
        · exfalso
          cases hat : Q'.atoms[ik] with
          | rel _ _ => simp [hat, CQAtom.isRel_eq] at hr
          | le z c =>
            have hxa' : x ∈ (Q'.atoms[ik]).vars := hxa
            rw [hat] at hxa' hya
            have hxy : x = y :=
              (Finset.mem_singleton.mp hxa').trans (Finset.mem_singleton.mp hya).symm
            subst hxy; exact hss.ne rfl
        · exact hrel_only_cov ik x hr hxa
      have hcy : Q.IsCoveredVar y := by
        cases hr : (Q'.atoms[ik]).isRel
        · exfalso; exact hle_only_uncov ik x hr hxa hcx
        · exact hrel_only_cov ik y hr hya
      have hss_rel : Q.relAtomIndices x ⊂ Q.relAtomIndices y := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨(hcov_sub_iff x y hcx hcy).mp hss.subset, fun heq => hss.ne ?_⟩
        exact Finset.Subset.antisymm hss.subset ((hcov_sub_iff y x hcy hcx).mpr heq.symm.subset)
      have hxne : (Q.relAtomIndices x).Nonempty := by
        rcases hcx with ⟨b, hb, hbr, hxb⟩
        rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, by simp [CQ.relAtomIndices_eq, hbr, hxb]⟩
      exact hqh.2 x y hx hxne hss_rel
  rcases wellTyped_of_exList_qh Q.boundVars hwt with ⟨τ', hwt_atomsF, hτ_eq⟩
  have hwt_atoms : ∀ a ∈ Q.atoms, WellTypedFormula enc a.toFormula τ' :=
    wellTyped_atoms_of_atomsFormula_qh Q.atoms_nonempty hwt_atomsF
  have hfv_atoms_eq : (CQ.atomsFormula Q'.atoms).freeVars = (CQ.atomsFormula Q.atoms).freeVars := by
    rw [CQ.atomsFormula_freeVars hne', CQ.atomsFormula_freeVars Q.atoms_nonempty]
    exact hvars_eq
  have hwt_Q' : WellTypedFormula enc Q'.bodyFormula τ := by
    refine (wellTyped_atomsFormula_of_atoms hne' fun a ha =>
      hwt_atoms a ((hmem_as' a).mp ha).1).exList Q.boundVars fun w hw => ?_
    rw [hfv_atoms_eq] at hw; exact hτ_eq w hw
  refine ⟨Q', rfl, HEq.rfl, fun hbin => ⟨hbin.1, fun a ha => hbin.2 a ((hmem_as' a).mp ha).1⟩,
    hall_qh, hwt_Q', fun K _ db hcons ν => ?_⟩
  have hatoms_eq : ∀ μ : Var → ℕ+,
      (CQ.atomsFormula Q'.atoms).eval db μ = (CQ.atomsFormula Q.atoms).eval db μ := by
    intro μ
    rw [atomsFormula_eval_eq_prod db hne' μ, atomsFormula_eval_eq_prod db Q.atoms_nonempty μ,
      list_prod_filter_split Q.atoms (fun a => a.toFormula.eval db μ) keep]
    change ((Q.atoms.filter keep).map fun a => a.toFormula.eval db μ).prod =
      ((Q.atoms.filter keep).map fun a => a.toFormula.eval db μ).prod *
      ((Q.atoms.filter (fun a => !keep a)).map fun a => a.toFormula.eval db μ).prod
    by_cases hall1 : ∀ a ∈ Q.atoms.filter (fun a => !keep a), a.toFormula.eval db μ = 1
    · have hdrop1 :
          ((Q.atoms.filter (fun a => !keep a)).map fun a => a.toFormula.eval db μ).prod = 1 :=
        List.prod_eq_one fun v hv => by
          rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩; exact hall1 a ha
      rw [hdrop1, mul_one]
    · push Not at hall1
      rcases hall1 with ⟨a, ha_drop, hne1⟩
      rcases List.mem_filter.mp ha_drop with ⟨ha_mem, hnotk⟩
      cases a with
      | rel r args => simp [keep] at hnotk
      | le x c =>
        have hcov : Q.IsCoveredVar x := by simpa [keep] using hnotk
        cases hwt_atoms (.le x c) ha_mem with | le hc _ hτx =>
        have hgt : db.constVal c hc < μ x := by
          by_contra hle; push Not at hle
          exact hne1 (by simp [CQAtom.toFormula_eq, hc, hle])
        rcases hcov with ⟨b, hb_mem, hbr, hxb⟩
        have hb_kept : b ∈ Q.atoms.filter keep :=
          List.mem_filter.mpr ⟨hb_mem, by cases b <;> simp [keep, CQAtom.isRel_eq] at hbr ⊢⟩
        have hb_zero : b.toFormula.eval db μ = 0 := by
          have hwt_b := hwt_atoms b hb_mem
          have hfv_b : x ∈ b.toFormula.freeVars := by
            cases b <;> simpa [CQAtom.toFormula_eq, CQAtom.vars_eq] using hxb
          have hcv : db.constVal (enc.constOf (τ' x)) (enc.constOf_mem (hwt_b.type_mem hfv_b)) =
              db.constVal c hc := by congr 1; rw [hτx, enc.constOf_sizeOf hc]
          exact hwt_b.eval_eq_zero_of_gt_type (FOFormula.isSafe_of_isConj (by cases b <;> trivial))
            hcons hfv_b (hcv.symm ▸ hgt)
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨b, hb_kept, hb_zero⟩), zero_mul]
  have hex_congr : ∀ (ys : List Var) (φ₁ φ₂ : FOFormula arity C),
      φ₁.freeVars = φ₂.freeVars → (∀ μ, φ₁.eval db μ = φ₂.eval db μ) →
      ∀ μ, (FOFormula.exList ys φ₁).eval db μ = (FOFormula.exList ys φ₂).eval db μ := by
    intro ys φ₁ φ₂ hfv heq
    induction ys with
    | nil => exact heq
    | cons y rest ih =>
      intro μ; simp only [FOFormula.exList_cons,
        FOFormula.eval_ex,
        FOFormula.exList_freeVars, hfv]
      split_ifs
      · exact finsum_congr fun d => ih _
      · exact ih μ
  exact hex_congr Q.boundVars _ _ hfv_atoms_eq hatoms_eq ν

/-- Helper: `fullGuarded_gjt_to_simpleFO2` preserving `WellTypedFormula enc φ τ`. -/
private theorem fullGuarded_gjt_to_simpleFO2_wellTyped (enc : SchemaEncoding Sch Voc)
    (τ : Var → SizeSym S) (t : GJTTree arity C)
    (hval : t.IsValid) (hfg : t.IsFullGuarded) (hbin : t.IsBinary) (hov : t.OverVoc Voc)
    (hwt_atoms : ∀ a ∈ t.atoms, WellTypedFormula enc a.toFormula τ) :
    ∀ {x y : Var}, x ≠ y → t.rootVars ⊆ {x, y} →
      ∃ φ : FOFormula arity C,
        φ.IsSimpleFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧ φ.freeVars = t.rootVars ∧
        WellTypedFormula enc φ τ ∧
        ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc t.rootFormula := by
  induction t with
  | leaf a =>
    intro x y hxy hsub
    have hcore : a.toFormula.IsSimpleFO2Core := by
      have ha := hbin a (List.mem_singleton_self a)
      cases a with
      | rel r args => exact .rel ha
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
      hova, hall, hfv, hwt_atoms a (List.mem_singleton_self a), fun K _ => ?_⟩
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
    rcases ih hval_c hfg hbin hov hwt_atoms hxy' hc_sub with
      ⟨ψ, hψ_s, hψ_ov, hψ_all, hψ_fv, hψ_wt, hψ_eq⟩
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
        have huv : u ∈ vs := by by_contra hnu; exact hnot ⟨u, ⟨hu, hnu⟩, rfl⟩
        rwa [hπ_fix u huv]
      · intro hw
        refine ⟨⟨w, hval.1.1 hw, hπ_fix w hw⟩, ?_⟩
        rintro ⟨u, ⟨_, hnu⟩, heq⟩
        exact hnu ((π.injective (heq.trans (hπ_fix w hw).symm)) ▸ hw)
    have hφ_wt : WellTypedFormula enc φ τ := by
      refine (hψ_wt.renameVar π).exList (ys.map π) fun w hw => ?_
      have hwv : w ∈ vs := by rw [← hφ_fv, FOFormula.exList_freeVars]; exact hw
      simp only [Function.comp_apply]
      have hsym : π.symm w = w := by
        have := congrArg π.symm (hπ_fix w hwv); simpa using this.symm
      rw [hsym]
    refine ⟨φ, ⟨(hψ_s.1.renameVar_of_inj π.injective).exList _,
      (Finset.card_le_card hφ_all).trans (Finset.card_pair hxy).le⟩,
      FOFormula.exList_overVoc _ (FOFormula.renameVar_overVoc π hψ_ov),
      hφ_all, hφ_fv, hφ_wt, fun K _ => ?_⟩
    have hproj := lemma_child_formula_projection (Voc := Voc) hval K
    have hex_eq := FOFormula.equiv_exList ys (hψ_eq K)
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
        exact hmem.2 (List.mem_toFinset.mpr (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hmem.1, hnot⟩)))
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
    have hwt₁ : ∀ a ∈ c₁.atoms, WellTypedFormula enc a.toFormula τ :=
      fun a ha => hwt_atoms a (List.mem_append_left _ ha)
    have hwt₂ : ∀ a ∈ c₂.atoms, WellTypedFormula enc a.toFormula τ :=
      fun a ha => hwt_atoms a (List.mem_append_right _ ha)
    have heq₁ : c₁.rootVars = vs := hfg.1
    have heq₂ : c₂.rootVars = vs := hfg.2.1
    rcases ih₁ hval₁ hfg.2.2.1 hbin₁ hov₁ hwt₁ hxy (heq₁.symm ▸ hsub) with
      ⟨ψ₁, hs₁, hovf₁, hall₁, hfv₁, hwtφ₁, hq₁⟩
    rcases ih₂ hval₂ hfg.2.2.2 hbin₂ hov₂ hwt₂ hxy (heq₂.symm ▸ hsub) with
      ⟨ψ₂, hs₂, hovf₂, hall₂, hfv₂, hwtφ₂, hq₂⟩
    have hall : (FOFormula.and ψ₁ ψ₂).allVars ⊆ {x, y} := Finset.union_subset hall₁ hall₂
    have hfv_eq : ψ₁.freeVars = ψ₂.freeVars := by rw [hfv₁, hfv₂, heq₁, heq₂]
    have hfv : (FOFormula.and ψ₁ ψ₂).freeVars = vs := by
      rw [FOFormula.freeVars_and, hfv₁, hfv₂, heq₁, heq₂, Finset.union_idempotent]
    refine ⟨.and ψ₁ ψ₂, ⟨.and hs₁.1 hs₂.1 hfv_eq,
        (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩,
      ⟨hovf₁, hovf₂⟩, hall, hfv, .and hwtφ₁ hwtφ₂, fun K _ => ?_⟩
    exact FOFormula.equiv_trans (FOFormula.equiv_and (hq₁ K) (hq₂ K))
      (FOFormula.equiv_symm
        (lemma_children_formulas_conjunction (Voc := Voc) hval heq₁.subset heq₂.subset K))

/-- Every well-typed binary all-atom q-hierarchical CQ `Q` has an equivalent well-typed `h-FO^∧_2`
formula `ψ` with the same type map `τ`. -/
public theorem wellTyped_allAtom_qHierarchical_cq_to_foTwoH (enc : SchemaEncoding Sch Voc)
    (Q : CQ arity C Voc) (hbin : Q.IsBinary) (hqh : Q.IsAllAtomQHierarchical)
    {τ : Var → SizeSym S} (hwt : WellTypedFormula enc Q.bodyFormula τ) :
    ∃ ψ : FOFormula arity C,
      ψ.IsHierFO2 ∧ ψ.OverVoc Voc ∧ ψ.freeVars = Q.freeVars ∧ WellTypedFormula enc ψ τ ∧
      ∀ (K : Type) [CommSemiring K], ψ.Equiv K Voc Q.bodyFormula := by
  rcases wellTyped_of_exList_qh Q.boundVars hwt with ⟨τ', hwt_atomsF, hτ_eq⟩
  have hwt_atoms : ∀ a ∈ Q.atoms, WellTypedFormula enc a.toFormula τ' :=
    wellTyped_atoms_of_atomsFormula_qh Q.atoms_nonempty hwt_atomsF
  rcases (prop_allAtom_q_hierarchical_iff_guarded_qp Q).mp hqh with ⟨ct, hval, hperm, hcon⟩
  have hval_ct : ct.IsValid := ⟨hval.1.isGuardValid, hval.2⟩
  have hbin_ct : ct.toGJT.IsBinary := fun a ha => hbin.2 a (hperm.subset ha)
  have hov_ct : ct.toGJT.OverVoc Voc := fun a ha => Q.atoms_overVoc a (hperm.subset ha)
  have hcard : ct.connexVars.card ≤ 2 := by
    rw [hcon, CQ.freeVars_eq]
    calc (Finset.univ.image Q.headVars).card ≤ (Finset.univ : Finset (Fin (arity Q.head))).card :=
          Finset.card_image_le
      _ = arity Q.head := by simp
      _ ≤ 2 := hbin.1
  rcases exists_pair_superset ct.connexVars hcard with ⟨x, y, hxy, hsub⟩
  have hfront_atoms : ∀ t ∈ ct.frontierTrees, ∀ a ∈ t.atoms, a ∈ ct.toGJT.atoms := by
    clear hval hval_ct hperm hcon hbin_ct hov_ct hcard hsub
    induction ct with
    | frontier u =>
      intro t ht; rw [ConnexTree.frontierTrees_frontier, List.mem_singleton] at ht; subst ht
      exact fun _ h => h
    | unary _ c ih => exact ih
    | binary _ c₁ c₂ ih₁ ih₂ =>
      intro t ht a ha
      rcases List.mem_append.mp ht with ht₁ | ht₂
      · exact List.mem_append_left _ (ih₁ t ht₁ a ha)
      · exact List.mem_append_right _ (ih₂ t ht₂ a ha)
  have hfront_list : ∀ (ts : List (GJTTree arity C)),
      (∀ t ∈ ts, t.IsValidGuarded ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars ⊆ {x, y} ∧
        ∀ a ∈ t.atoms, WellTypedFormula enc a.toFormula τ') →
      ∃ fs : List (FOFormula arity C),
        fs.length = ts.length ∧
        (∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧
          WellTypedFormula enc f τ' ∧ ∃ t ∈ ts, f.freeVars = t.rootVars) ∧
        (ts ≠ [] → ∀ (K : Type) [CommSemiring K],
          (FOFormula.bigAnd fs).Equiv K Voc (FOFormula.bigAnd (ts.map GJTTree.rootFormula))) := by
    intro ts hts
    induction ts with
    | nil => exact ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil), fun h => absurd rfl h⟩
    | cons t rest ih =>
      rcases hts t (List.mem_cons_self ..) with ⟨hvg, hbt, hovt, hst, hwtt⟩
      have hval_fg : t.fullGuarded.IsValid :=
        ⟨(t.fullGuarded_isGuarded hvg.1).isGuardValid, t.fullGuarded_isConnected hvg.1 hvg.2⟩
      have hbin_fg : t.fullGuarded.IsBinary := fun a ha => hbt a (t.fullGuarded_atoms ▸ ha)
      have hov_fg : t.fullGuarded.OverVoc Voc := fun a ha => hovt a (t.fullGuarded_atoms ▸ ha)
      have hwt_fg : ∀ a ∈ t.fullGuarded.atoms, WellTypedFormula enc a.toFormula τ' :=
        fun a ha => hwtt a (t.fullGuarded_atoms ▸ ha)
      rcases fullGuarded_gjt_to_simpleFO2_wellTyped enc τ' t.fullGuarded hval_fg
          t.fullGuarded_isFullGuarded hbin_fg hov_fg hwt_fg hxy
          (t.fullGuarded_rootVars ▸ hst) with ⟨f, hfs, hfov, hfall, hffv, hfwt, hfeq⟩
      have hfeq' : ∀ (K : Type) [CommSemiring K], f.Equiv K Voc t.rootFormula := fun K _ =>
        FOFormula.equiv_trans (hfeq K) ⟨by
          rw [GJTTree.rootFormula_freeVars hval_fg.1,
            GJTTree.rootFormula_freeVars hvg.1.isGuardValid, t.fullGuarded_rootVars],
          fun db ν => by
            simp only [GJTTree.rootFormula_eq, t.fullGuarded_allVars, t.fullGuarded_rootVars,
              t.fullGuarded_atoms]⟩
      rcases ih (fun u hu => hts u (List.mem_cons_of_mem _ hu)) with ⟨fs', hlen', hprops', heq'⟩
      refine ⟨f :: fs', by simp [hlen'], fun g hg => ?_, fun _ K _ => ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hfs, hfov, hfall, hfwt, t, List.mem_cons_self .., t.fullGuarded_rootVars ▸ hffv⟩
        · rcases hprops' g hg' with ⟨h1, h2, h3, h4, u, hu, hfv⟩
          exact ⟨h1, h2, h3, h4, u, List.mem_cons_of_mem _ hu, hfv⟩
      · cases rest with
        | nil =>
          have hnil : fs' = [] := List.eq_nil_of_length_eq_zero hlen'
          subst hnil; simpa using hfeq' K
        | cons t₂ rest' =>
          have hne_fs' : fs' ≠ [] := fun h => by rw [h] at hlen'; simp at hlen'
          cases hfs'_eq : fs' with
          | nil => exact absurd hfs'_eq hne_fs'
          | cons g gs =>
            have hstep := heq' (List.cons_ne_nil t₂ rest') K
            rw [hfs'_eq] at hstep
            simpa using FOFormula.equiv_and (hfeq' K) hstep
  rcases hfront_list ct.frontierTrees (fun t ht => by
      rcases ct.frontierTrees_props hval_ct hbin_ct hov_ct t ht with ⟨hv, hb, ho, hs⟩
      have hg := (ConnexTree.guarded_frontierTrees_props hval.1 t ht).2.2
      exact ⟨⟨hg, hv.2⟩, hb, ho, hs.trans hsub, fun a ha =>
        hwt_atoms a (hperm.subset (hfront_atoms t ht a ha))⟩) with ⟨fs, hlen, hprops, heq_list⟩
  have hne_ts : ct.frontierTrees ≠ [] := ct.frontierTrees_nonempty
  have hne_fs : fs ≠ [] := fun h => hne_ts (List.eq_nil_of_length_eq_zero (by rw [← hlen, h]; rfl))
  let ψ := FOFormula.bigAnd fs
  have hψ_ov : ψ.OverVoc Voc :=
    (FOFormula.bigAnd_overVoc hne_fs).mpr fun f hf => (hprops f hf).2.1
  have hψ_eq_ct : ∀ (K : Type) [CommSemiring K], ψ.Equiv K Voc ct.formula := fun K _ =>
    FOFormula.equiv_trans (heq_list hne_ts K)
      (FOFormula.equiv_symm
        (lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
          (Voc := Voc) ct hval_ct K))
  have hψ_fv : ψ.freeVars = Q.freeVars :=
    ((hψ_eq_ct ℕ).1.trans (ConnexTree.formula_freeVars hval_ct.1)).trans hcon
  have hno3 := ConnexTree.guarded_frontier_no_three_types ct hval hxy
  have hhier_cond : (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
      (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
      (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars)) := by
    by_cases h1 : ∃ f ∈ fs, f.freeVars = {x, y}
    · by_cases h2 : ∃ f ∈ fs, f.freeVars = {x}
      · right; left; intro f hf hyf; by_contra hnx
        rcases h1 with ⟨f₁, hf₁, hfv₁⟩
        rcases h2 with ⟨f₂, hf₂, hfv₂⟩
        rcases (hprops f₁ hf₁).2.2.2.2 with ⟨t₁, ht₁, he₁⟩
        rcases (hprops f₂ hf₂).2.2.2.2 with ⟨t₂, ht₂, he₂⟩
        rcases (hprops f hf).2.2.2.2 with ⟨t₃, ht₃, he₃⟩
        have hfy : f.freeVars = {y} := by
          ext w; simp only [Finset.mem_singleton]; constructor
          · intro hw
            rcases Finset.mem_insert.mp ((hprops f hf).2.2.1
              (FOFormula.freeVars_subset_allVars f hw)) with rfl | hwy
            · exact absurd hw hnx
            · exact Finset.mem_singleton.mp hwy
          · rintro rfl; exact hyf
        exact hno3 ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, he₁.symm.trans hfv₁,
          he₂.symm.trans hfv₂, he₃.symm.trans hfy⟩
      · left; intro f hf hxf; by_contra hny
        apply h2; refine ⟨f, hf, ?_⟩
        ext w; simp only [Finset.mem_singleton]; constructor
        · intro hw
          rcases Finset.mem_insert.mp ((hprops f hf).2.2.1
            (FOFormula.freeVars_subset_allVars f hw)) with rfl | hwy
          · rfl
          · exact absurd ((Finset.mem_singleton.mp hwy) ▸ hw) hny
        · rintro rfl; exact hxf
    · right; right; intro f hf ⟨hxf, hyf⟩
      apply h1; refine ⟨f, hf, Finset.Subset.antisymm
        ((FOFormula.freeVars_subset_allVars f).trans (hprops f hf).2.2.1)
        (Finset.insert_subset_iff.mpr ⟨hxf, Finset.singleton_subset_iff.mpr hyf⟩)⟩
  have hhier : ψ.IsHierFO2 :=
    isHierFO2_of_list hne_fs hxy (fun f hf => (hprops f hf).1)
      (fun f hf => (hprops f hf).2.2.1) hhier_cond
  have hwt_big' : WellTypedFormula enc ψ τ' := by
    have hbig : ∀ (gs : List (FOFormula arity C)), gs ≠ [] →
        (∀ g ∈ gs, WellTypedFormula enc g τ') →
        WellTypedFormula enc (FOFormula.bigAnd gs) τ' := by
      intro gs hne hgs
      induction gs with
      | nil => exact absurd rfl hne
      | cons g rest ih =>
        cases rest with
        | nil => exact hgs g (List.mem_singleton_self g)
        | cons g₂ rest' =>
          exact .and (hgs g (List.mem_cons_self ..))
            (ih (List.cons_ne_nil g₂ rest') fun u hu => hgs u (List.mem_cons_of_mem _ hu))
    exact hbig fs hne_fs fun f hf => (hprops f hf).2.2.2.1
  have hwt_ψ : WellTypedFormula enc ψ τ := by
    refine hwt_big'.congr fun w hw => ?_
    have hwq : w ∈ Q.freeVars := hψ_fv ▸ hw
    have hw_sdiff : w ∈ (CQ.atomsFormula Q.atoms).freeVars \ Q.boundVars.toFinset := by
      rw [CQ.atomsFormula_freeVars Q.atoms_nonempty]; exact Q.headVars_eq_free ▸ hwq
    exact (hτ_eq w hw_sdiff).symm
  exact ⟨ψ, hhier, hψ_ov, hψ_fv, hwt_ψ,
    fun K _ => FOFormula.equiv_trans (hψ_eq_ct K)
      (syntacticQP_eval_eq ⟨hval_ct, hperm, hcon⟩ K)⟩

omit [DecidableEq M] [DecidableEq S] in
private theorem foQuery_eval_congr_qh {K : Type*} [CommSemiring K] (db : Database K Voc)
    {head : R} {hn₁ hn₂ : head ∉ Voc.rels} {hv : Fin (arity head) → Var}
    {b₁ b₂ : FOFormula arity C} {s₁ : b₁.IsSafe} {s₂ : b₂.IsSafe}
    {ov₁ : b₁.OverVoc Voc} {ov₂ : b₂.OverVoc Voc}
    {e₁ : Finset.univ.image hv = b₁.freeVars} {e₂ : Finset.univ.image hv = b₂.freeVars}
    (hb : ∀ ν, b₁.eval db ν = b₂.eval db ν) :
    (FOQuery.mk head hn₁ hv b₁ s₁ ov₁ e₁).eval db =
      (FOQuery.mk head hn₂ hv b₂ s₂ ov₂ e₂).eval db := by
  simp only [FOQuery.eval_eq]
  congr 1; ext d
  rw [FOQuery.evalHead_apply, FOQuery.evalHead_apply]
  split_ifs with hm
  · exact hb _
  · rfl

/-- **Theorem (`theo:qhLang-equiv-q-hierarchical-cq`)**: `qh-MATLANG` queries and binary
q-hierarchical CQs have the exact same expressive power over every `CommSemiring K`:
1. Every `qh-MATLANG` query `mQ` over `Sch` is simulated w.r.t. `enc` by a binary all-atom (hence
   also covered) q-hierarchical CQ `Q` over `Voc`.
2. Every well-typed binary covered-q-hierarchical CQ `Q` over `Voc` (in particular every
   well-typed binary all-atom q-hierarchical CQ and every well-typed binary relational
   q-hierarchical CQ `Q.IsQHierarchical`) is simulated w.r.t. `enc` by a `qh-MATLANG` query `mQ`
   over `Sch`. -/
public theorem theo_qhLang_equiv_q_hierarchical_cq :
    (∀ (mQ : MatlangQuery M S Sch), mQ.IsQh →
      ∀ (H : R), H ∉ Voc.rels →
      ∀ (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
        (encBase : SchemaEncoding Sch Voc),
        (encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
          encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf) →
        enc.matOf H = mQ.head →
        ∃ (Q : CQ arity C Voc) (hHq : Q.head = H),
          Q.IsBinary ∧ Q.IsAllAtomQHierarchical ∧ Q.IsCoveredQHierarchical ∧
          ∀ (K : Type) [CommSemiring K],
            Q.toFOQuery.SimulatesMat K mQ.toSumQuery
              (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) ∧
    (∀ (Q : CQ arity C Voc), Q.IsBinary → Q.IsCoveredQHierarchical →
      ∀ (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes),
        H ∉ Sch.mats →
        ∀ (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.toFOQuery.extVoc)
          (encBase : SchemaEncoding Sch Voc)
          (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
                  encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf),
          enc.matOf Q.head = H →
          ∀ (τ : Var → SizeSym S), WellTypedQuery enc encBase hres τ →
            ∃ (mQ : MatlangQuery M S Sch) (heqH : mQ.head = H) (heqt : mQ.outType = t),
              mQ.IsQh ∧
              ∀ (K : Type) [CommSemiring K],
                mQ.toSumQuery.SimulatesFO K Q.toFOQuery
                  (by
                    have hsch : mQ.toSumQuery.extSchema = Sch.extend H t ht₁ ht₂ := by
                      unfold MatlangQuery.toSumQuery SumMatlangQuery.extSchema
                      subst heqH; subst heqt; rfl
                    exact hsch.symm ▸ enc)
                  encBase) := by
  constructor
  · intro mQ hqh H hH enc encBase hres hHmat
    rcases theo_qhLang_to_foTwoH mQ hqh hH enc encBase hres hHmat with
      ⟨Qfo, hHq, hhier, hov, hsim⟩
    subst hHq
    have har : arity Qfo.head ≤ 2 := enc.arity_le_two (Finset.mem_insert_self _ _)
    rcases (theo_q_hierarchical_binary_cq_equiv_foTwoH (Voc := Voc)).2 Qfo.body hhier hov Qfo.head
        Qfo.head_not_mem har Qfo.headVars Qfo.headVars_eq_freeVars with
      ⟨Qcq, hhead, hhv, hbin, hqh_all, heq⟩
    refine ⟨Qcq, hhead, hbin, hqh_all, hqh_all.toCoveredQHierarchical, fun K _ => ?_⟩
    cases Qcq with
    | mk qh qh_not qhv qatoms qan qov qbv =>
    cases Qfo with
    | mk fh fh_not fhv fbody fsafe fov fhv_eq =>
    dsimp only at hhead hhv
    subst hhead
    cases hhv
    intro I
    refine (hsim K I).trans ?_
    exact foQuery_eval_congr_qh (encBase.toDatabase I)
      (fun ν => ((heq K).2 (encBase.toDatabase I) ν).symm)
  · intro Q hbin hcov_qh H t ht₁ ht₂ hH enc encBase hres hmapH τ hwt
    rcases drop_covered_ineqs_consistent encBase Q hcov_qh hwt.body_wt with
      ⟨Q', hhead', hhv', hbin', hqh_all', hwt_body', heval_eq⟩
    rcases wellTyped_allAtom_qHierarchical_cq_to_foTwoH encBase Q' (hbin' hbin) hqh_all'
        hwt_body' with ⟨ψ, hhier, hov, hfv, hwtψ, heq⟩
    have hfv_Q : ψ.freeVars = Q.freeVars := by
      rw [hfv]; cases Q; cases Q'; dsimp only at hhead' hhv'; subst hhead'; cases hhv'; rfl
    let Qfo : FOQuery arity C Voc :=
      { head := Q.head, head_not_mem := Q.head_not_mem, headVars := Q.headVars, body := ψ,
        safe := FOFormula.isSafe_of_isConj hhier.isConj, overVoc := hov,
        headVars_eq_freeVars := hfv_Q.symm }
    have hwtQfo : WellTypedQuery (Q := Qfo) enc encBase hres τ := ⟨hwtψ, hwt.head_wt⟩
    rcases theo_foTwoH_to_qhLang Qfo hhier hH enc encBase hres hmapH hwtQfo with
      ⟨mQ, heqH, heqt, hm_qh, hsim⟩
    refine ⟨mQ, heqH, heqt, hm_qh, fun K _ db hcons => ?_⟩
    have hqeq : Q.toFOQuery.eval db = Qfo.eval db :=
      foQuery_eval_congr_qh db
        (fun ν => (heval_eq K db hcons ν).symm.trans ((heq K).2 db ν).symm)
    rw [hqeq]
    exact hsim K db hcons

/-- Corollary: every well-typed binary relational q-hierarchical CQ (`Q.IsQHierarchical`) is
simulated by a `qh-MATLANG` query over every `CommSemiring K`. -/
public theorem wellTyped_qHierarchical_cq_to_qhLang (Q : CQ arity C Voc)
    (hbin : Q.IsBinary) (hqh : Q.IsQHierarchical)
    {H : M} {t : MatType S} {ht₁ : t.1 ∈ Sch.sizes} {ht₂ : t.2 ∈ Sch.sizes}
    (hH : H ∉ Sch.mats)
    (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.toFOQuery.extVoc)
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hmapH : enc.matOf Q.head = H)
    {τ : Var → SizeSym S} (hwt : WellTypedQuery enc encBase hres τ) :
    ∃ (mQ : MatlangQuery M S Sch) (heqH : mQ.head = H) (heqt : mQ.outType = t),
      mQ.IsQh ∧
      ∀ (K : Type) [CommSemiring K],
        mQ.toSumQuery.SimulatesFO K Q.toFOQuery
          (by
            have hsch : mQ.toSumQuery.extSchema = Sch.extend H t ht₁ ht₂ := by
              unfold MatlangQuery.toSumQuery SumMatlangQuery.extSchema
              subst heqH; subst heqt; rfl
            exact hsch.symm ▸ enc)
          encBase :=
  theo_qhLang_equiv_q_hierarchical_cq.2 Q hbin hqh.toCoveredQHierarchical H t ht₁ ht₂ hH
    enc encBase hres hmapH τ hwt

end QHCQEquiv

end

end Papers.arxiv_2310_04118
