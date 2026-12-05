module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.UnaryPredicates

import PaperLib.ModelTheory.Semantics.Locality

/-!
# Variations of Rigidity: Elementary-Extension Spectra and Realization Theorems

Elementary extensions of disjoint infinite unary predicates with constants, complete realization
of existential semantic/syntactic rigidity degree pairs in countable unary-predicate languages,
and realization of all unary-predicate rigidity tetrads in countable algebraic languages under
standard Lean axioms, formalizing Example 2.5, Theorem 2.6, and Example 2.9 Part 3 of
S. V. Sudoplatov, *Variations of rigidity*, `arXiv:2307.13228v1`.

## Main declarations

- Elementary extensions with constants and unary predicates: `ex25Lang`, `Ex25Base`,
  `Ex25ExtFamily`, `Ex25Ext`, `Ex25ExtInf`, `ex25N`, `ex25NPrime`, `ex25Nmn`, `ex25NInf`,
  `deg4_ex25Base`, `ex25ElemEmbFamily`, `ex25ElemEmb`, `deg4_ex25N_zero`, `deg_ex25N`,
  `deg4_ex25N`, `deg_ex25NPrime`, `deg4_ex25NPrime`, `not_ex25NPrime_printed_degrees`,
  `deg_ex25Nmn`, `deg4_ex25Nmn_of_pos`, `deg4_ex25Nmn_zero`, `deg4_ex25ExtInf`, `deg4_ex25NInf`.
- Existential degree-pair realization in countable unary-predicate languages:
  `RealizableExistsPair`, `degExists_realizableExistsPair`, `unaryRealizeLang`,
  `isUnaryPredicate_unaryRealizeLang`, `countable_symbols_unaryRealizeLang`, `exist_sem_synt`,
  `realizableExistsPair_iff_exists`.
- Algebraic realization of unary-predicate rigidity tetrads: `IsUnaryPredicateTetrad`,
  `isUnaryPredicateTetrad_deg4`, `algRealizeLang`, `finConstLang`, `algebraic_realization_case1`,
  `algebraic_realization_case2`, `algebraic_realization_case3`, `algebraic_realization_case4`,
  `cor_sem_synt1_algebraic_realization`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Example 2.5
  (`main.tex:268-305`), Theorem 2.6 (`main.tex:314-333`), and Example 2.9 Part 3
  (`main.tex:454-458`).

## Formalization Notes

- Example 2.5 (`\mathcal{N}'`, `main.tex:282-289`): when infinitely many predicates `P_i` are each
  extended by a single new element `a_i`, every `L`-automorphism fixes all named elements and
  leaves each `P_i` invariant, so `\mathcal{N}'` is semantically rigid (`degExistsSem = 0` and
  `degForallSem = 0`, rather than `degForallSem = ⊤`), while `degExistsSynt = ⊤` (rather than a
  finite `n`) and `degForallSynt = ⊤`; proved in `deg_ex25NPrime`, `deg4_ex25NPrime`, and
  `not_ex25NPrime_printed_degrees`.
- Example 2.5 (`\mathcal{N}_{m,n}`, `main.tex:289-297`): when `m = 0` additional elements are
  added beyond the `n` single-element extensions, `\mathcal{N}_{0,n}` coincides with
  `\mathcal{N}`, so `degForallSem = 0`, whereas `degForallSem = ⊤` holds for all `1 ≤ m`; proved
  uniformly in `deg_ex25Nmn`.
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal

universe u v w

section Helpers

private lemma deg4_eq_zero_of_synt {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : IsSyntacticallyRigid L M) : deg4 L M = (0, 0, 0, 0) := by
  have hsem : IsSemanticallyRigid L M := h.isSemanticallyRigid
  rw [deg4_def, degExistsSem_eq_zero_iff.mpr hsem, degExistsSynt_eq_zero_iff.mpr h,
    degForallSem_eq_zero_iff.mpr hsem, degForallSynt_eq_zero_iff.mpr h]

private lemma deg4_eq_top_of_existsSem {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : degExistsSem L M = ⊤) : deg4 L M = (⊤, ⊤, ⊤, ⊤) := by
  have h1 : degExistsSynt L M = ⊤ := top_unique (h ▸ degExistsSem_le_degExistsSynt)
  have h2 : degForallSem L M = ⊤ := top_unique (h ▸ degExistsSem_le_degForallSem)
  have h3 : degForallSynt L M = ⊤ := top_unique (h2 ▸ degForallSem_le_degForallSynt)
  rw [deg4_def, h, h1, h2, h3]

private lemma definable₁_of_finite_mem {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} (hA : A.Finite) : A.Definable₁ L A := by
  have : Finite ↥A := hA.to_subtype
  have hU : A.Definable L (⋃ a : ↥A, {v : Fin 1 → M | v 0 ∈ ({a.1} : Set M)}) :=
    Set.definable_iUnion_of_finite fun a ↦ Set.Definable.singleton_of_mem L a.2
  rw [Set.Definable₁]; convert hU using 1; ext v; simp

private lemma encard_range_fin {M : Type w} {k : ℕ} {f : Fin k → M} (hf : Function.Injective f) :
    (Set.range f).encard = k := by
  rw [hf.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

private lemma exists_pair_compl_of_encard_lt {M : Type w} {m k : ℕ} (hk : k < m)
    {g : Fin (m + 1) → M} (hg : Function.Injective g) {A : Set M} (hA : A.encard = k) :
    ∃ j₁ j₂ : Fin (m + 1), g j₁ ∉ A ∧ g j₂ ∉ A ∧ j₁ ≠ j₂ := by
  let B : Set (Fin (m + 1)) := g ⁻¹' A
  have hB_le : B.encard ≤ k := by
    calc B.encard = (g '' B).encard := (hg.encard_image B).symm
      _ ≤ A.encard := Set.encard_le_encard (Set.image_preimage_subset g A)
      _ = k := hA
  have hsum : B.encard + Bᶜ.encard = ((m + 1 : ℕ) : ℕ∞) := by
    simpa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using Set.encard_add_encard_compl B
  obtain ⟨b, hb⟩ := (Set.toFinite B).exists_encard_eq_coe
  have hbk : b ≤ k := Nat.cast_le.mp (hb ▸ hB_le)
  obtain ⟨c, hc⟩ := (Set.toFinite Bᶜ).exists_encard_eq_coe
  rw [hb, hc] at hsum; have hbc : b + c = m + 1 := Nat.cast_inj.mp hsum
  exact Set.one_lt_encard_iff.mp (by rw [hc]; exact Nat.cast_lt.mpr (by omega))

private lemma eq_of_notMem_initial_range {M : Type w} {m : ℕ} {g : Fin (m + 1) → M}
    {y₁ y₂ : Fin (m + 1)}
    (hy₁ : g y₁ ∉ Set.range (fun j : Fin m ↦ g ⟨j.1, by omega⟩))
    (hy₂ : g y₂ ∉ Set.range (fun j : Fin m ↦ g ⟨j.1, by omega⟩)) : y₁ = y₂ := by
  have hge1 : m ≤ y₁.1 := by by_contra! hlt; exact hy₁ ⟨⟨y₁.1, hlt⟩, rfl⟩
  have hge2 : m ≤ y₂.1 := by by_contra! hlt; exact hy₂ ⟨⟨y₂.1, hlt⟩, rfl⟩
  have := y₁.2; have := y₂.2; exact Fin.ext (by omega)

private lemma sigma_fin_eq {P : ℕ → ℕ} {i₁ i₂ : ℕ} {j₁ : Fin (P i₁)} {j₂ : Fin (P i₂)}
    (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) : (⟨i₁, j₁⟩ : Σ i, Fin (P i)) = ⟨i₂, j₂⟩ := by
  subst hi; exact congrArg (Sigma.mk i₁) (Fin.ext hj)

/-- Finite-sublanguage non-definability criterion: if for every finite symbol subset `(F, R)` of
`L` some `(symbSublang F R)`-automorphism of `M` fixes `A` pointwise and moves `u₀`, then
`u₀ ∉ L.dcl M A`. -/
private lemma not_mem_dcl_of_forall_sublang_aut {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {u₀ : M}
    (h : ∀ (F : Set (Σ m, L.Functions m)) (R : Set (Σ m, L.Relations m)), F.Finite → R.Finite →
      ∃ (v₀ : M) (sw : @Language.Equiv (symbSublang F R) M M
          ((symbSublangIncl F R).reduct M) ((symbSublangIncl F R).reduct M)),
        v₀ ≠ u₀ ∧ sw u₀ = v₀ ∧ ∀ a ∈ A, sw a = a) :
    u₀ ∉ L.dcl M A := by
  intro hmem
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  have hmem_iff : ∀ z : M, z = u₀ ↔ φ.Realize (Sum.elim Subtype.val ![z]) := fun z ↦ by
    simpa [Set.mem_ofPred_eq] using (congr_arg (![z] ∈ ·) hφ).to_iff
  let L₀ := symbSublang φ.functionsIn φ.relationsIn
  let _ : L₀.Structure M := (symbSublangIncl φ.functionsIn φ.relationsIn).reduct M
  obtain ⟨v₀, sw, hne, hsw_u, hsw_A⟩ :=
    h φ.functionsIn φ.relationsIn φ.finite_functionsIn φ.finite_relationsIn
  let φ₀ : L₀.Formula (↥A ⊕ Fin 1) := φ.restrictSymbols Subset.rfl Subset.rfl
  have hred : ∀ z : M,
      φ₀.Realize (Sum.elim Subtype.val ![z]) ↔ φ.Realize (Sum.elim Subtype.val ![z]) :=
    fun z ↦ BoundedFormula.realize_restrictSymbols_reduct φ Subset.rfl Subset.rfl _ default
  have hmap := sw.toElementaryEmbedding.map_formula φ₀ (Sum.elim Subtype.val ![u₀])
  have hcomp : sw.toElementaryEmbedding ∘ Sum.elim (Subtype.val : ↥A → M) ![u₀] =
      Sum.elim Subtype.val ![v₀] := by
    ext (a | idx)
    · exact hsw_A a.1 a.2
    · have h0 : idx = 0 := Subsingleton.elim idx 0; subst h0; exact hsw_u
  rw [hcomp] at hmap
  exact hne ((hmem_iff v₀).mpr ((hred v₀).mp (hmap.mpr ((hred u₀).mpr ((hmem_iff u₀).mp rfl)))))

end Helpers

/-! ### 1. Example 2.5: Disjoint Infinite Unary Predicates with Constants -/

section Example2_5

/-- Countable language with constants `(i, k) : ℕ × ℕ` and unary predicates `i : ℕ`. -/
@[expose] def ex25Lang : Language.{0, 0} where
  Functions | 0 => ℕ × ℕ | _ + 1 => Empty
  Relations | 1 => ℕ | _ => Empty

/-- The symbol set of `ex25Lang` is countable. -/
theorem countable_symbols_ex25Lang : Countable ex25Lang.Symbols := by
  have : ∀ l, Countable (ex25Lang.Functions l) := fun
    | 0 => inferInstanceAs (Countable (ℕ × ℕ)) | _ + 1 => inferInstanceAs (Countable Empty)
  have : ∀ l, Countable (ex25Lang.Relations l) := fun
    | 0 => inferInstanceAs (Countable Empty) | 1 => inferInstanceAs (Countable ℕ)
    | _ + 2 => inferInstanceAs (Countable Empty)
  exact instCountableSum

/-- Base carrier `ℕ × ℕ` of named elements `(i, k)` partitioned into infinite unary predicates. -/
abbrev Ex25Base : Type := ℕ × ℕ

/-- Canonical `ex25Lang`-structure on `ℕ × ℕ`. -/
instance instStructureEx25Base : ex25Lang.Structure (ℕ × ℕ) where
  funMap {n} f _ := match n, f with | 0, p => p
  RelMap {n} r x := match n, r with | 1, i => (x 0).1 = i

/-- The base structure `ℕ × ℕ` over `ex25Lang` is syntactically rigid. -/
theorem isSyntacticallyRigid_ex25Base : IsSyntacticallyRigid ex25Lang (ℕ × ℕ) := by
  rw [isSyntacticallyRigid_iff_dcl_empty]
  refine Set.eq_univ_of_forall fun p ↦ mem_dcl_iff.mpr (Set.empty_definable_iff.mpr ?_)
  let c : ex25Lang.Constants := p
  exact ⟨(Term.var 0).equal c.term, Set.ext fun _ ↦ by simp; rfl⟩

/-- The base structure `ℕ × ℕ` over `ex25Lang` is semantically rigid. -/
theorem isSemanticallyRigid_ex25Base : IsSemanticallyRigid ex25Lang (ℕ × ℕ) :=
  isSyntacticallyRigid_ex25Base.isSemanticallyRigid

/-- All four rigidity degrees of the base structure `ℕ × ℕ` over `ex25Lang` equal `0`. -/
theorem deg4_ex25Base : deg4 ex25Lang (ℕ × ℕ) = (0, 0, 0, 0) :=
  deg4_eq_zero_of_synt isSyntacticallyRigid_ex25Base

/-- Family-parameterized extension `(ℕ × ℕ) ⊕ Σ i : ℕ, α i` adding `α i` unnamed elements to each
unary predicate `P_i`. -/
abbrev Ex25ExtFamily (α : ℕ → Type u) : Type u := (ℕ × ℕ) ⊕ Σ i : ℕ, α i

/-- Finite-multiplicity extension `(ℕ × ℕ) ⊕ Σ i : ℕ, Fin (f i)` adding `f i` unnamed elements to
each unary predicate `P_i`. -/
abbrev Ex25Ext (f : ℕ → ℕ) : Type := Ex25ExtFamily (fun i ↦ Fin (f i))

/-- Canonical `ex25Lang`-structure on `Ex25ExtFamily α`. -/
instance instStructureEx25ExtFamily (α : ℕ → Type u) : ex25Lang.Structure (Ex25ExtFamily α) where
  funMap {n} f _ := match n, f with | 0, p => Sum.inl p
  RelMap {n} r x := match n, r with | 1, i => Sum.elim Prod.fst Sigma.fst (x 0) = i

private def ex25EmbFamily (α : ℕ → Type u) : (ℕ × ℕ) ↪[ex25Lang] Ex25ExtFamily α where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_fun' := fun {n} f _ ↦ match n, f with | 0, _ => rfl
  map_rel' := fun {n} r _ ↦ match n, r with | 1, _ => by rfl

private lemma exists_fresh_ex25 (F : Set (Σ m, ex25Lang.Functions m)) (hF : F.Finite)
    (S : Set (ℕ × ℕ)) (hS : S.Finite) (i₀ : ℕ) :
    ∃ k₀ : ℕ, (⟨0, (i₀, k₀)⟩ : Σ m, ex25Lang.Functions m) ∉ F ∧ (i₀, k₀) ∉ S := by
  have h1 : {k : ℕ | (⟨0, (i₀, k)⟩ : Σ m, ex25Lang.Functions m) ∈ F}.Finite :=
    hF.preimage fun _ _ _ _ h ↦ (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have h2 : {k : ℕ | (i₀, k) ∈ S}.Finite := hS.preimage fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  obtain ⟨k₀, hk₀⟩ := (h1.union h2).infinite_compl.nonempty
  exact ⟨k₀, fun h ↦ hk₀ (Or.inl h), fun h ↦ hk₀ (Or.inr h)⟩

private noncomputable def ex25SublangSwap {α : ℕ → Type u}
    (F : Set (Σ m, ex25Lang.Functions m)) (R : Set (Σ m, ex25Lang.Relations m))
    (s : Σ i : ℕ, α i) (k₀ : ℕ) (hk₀ : (⟨0, (s.1, k₀)⟩ : Σ m, ex25Lang.Functions m) ∉ F) :
    @Language.Equiv (symbSublang F R) (Ex25ExtFamily α) (Ex25ExtFamily α)
      ((symbSublangIncl F R).reduct _) ((symbSublangIncl F R).reduct _) := by
  classical
  let _ : (symbSublang F R).Structure (Ex25ExtFamily α) :=
    (symbSublangIncl F R).reduct (Ex25ExtFamily α)
  let _ : (symbSublangIncl F R).IsExpansionOn (Ex25ExtFamily α) :=
    (symbSublangIncl F R).isExpansionOn_reduct (Ex25ExtFamily α)
  let a : Ex25ExtFamily α := Sum.inr s
  let b : Ex25ExtFamily α := Sum.inl (s.1, k₀)
  have hblock : ∀ z : Ex25ExtFamily α,
      Sum.elim Prod.fst Sigma.fst (_root_.Equiv.swap a b z) = Sum.elim Prod.fst Sigma.fst z := by
    intro z; by_cases hza : z = a
    · rw [hza, _root_.Equiv.swap_apply_left]; rfl
    · by_cases hzb : z = b
      · rw [hzb, _root_.Equiv.swap_apply_right]; rfl
      · rw [_root_.Equiv.swap_apply_of_ne_of_ne hza hzb]
  refine
    { toEquiv := _root_.Equiv.swap a b
      map_fun' := fun {m} f u ↦ ?_
      map_rel' := fun {m} r u ↦ ?_ }
  · cases m with
    | zero =>
      rw [_root_.Equiv.toFun_as_coe, ← (symbSublangIncl F R).map_onFunction,
        ← (symbSublangIncl F R).map_onFunction, symbSublangIncl_onFunction]
      exact _root_.Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr
        fun h ↦ hk₀ (Sum.inl.inj h ▸ f.2)
    | succ m => exact Empty.elim f.1
  · rcases m with _ | _ | m
    · exact Empty.elim r.1
    · rw [_root_.Equiv.toFun_as_coe, ← (symbSublangIncl F R).map_onRelation,
        ← (symbSublangIncl F R).map_onRelation, symbSublangIncl_onRelation]
      exact Eq.to_iff (congrArg (· = r.1) (hblock (u 0)))
    · exact Empty.elim r.1

/-- Canonical elementary embedding `(ℕ × ℕ) ↪ₑ[ex25Lang] Ex25ExtFamily α` sending `p` to
`Sum.inl p`. -/
noncomputable def ex25ElemEmbFamily (α : ℕ → Type u) :
    (ℕ × ℕ) ↪ₑ[ex25Lang] Ex25ExtFamily α := by
  classical
  refine (ex25EmbFamily α).toElementaryEmbedding fun n φ x a ha ↦ ?_
  rcases a with b | s
  · exact ⟨b, ha⟩
  · obtain ⟨k₀, hk₀F, hk₀x⟩ :=
      exists_fresh_ex25 φ.functionsIn φ.finite_functionsIn (Set.range x) (Set.finite_range x) s.1
    let L₀ := symbSublang φ.functionsIn φ.relationsIn
    let _ : L₀.Structure (Ex25ExtFamily α) :=
      (symbSublangIncl φ.functionsIn φ.relationsIn).reduct (Ex25ExtFamily α)
    let φ₀ : L₀.BoundedFormula Empty (n + 1) := φ.restrictSymbols Subset.rfl Subset.rfl
    let sw : Ex25ExtFamily α ≃[L₀] Ex25ExtFamily α :=
      ex25SublangSwap φ.functionsIn φ.relationsIn s k₀ hk₀F
    have hred1 :=
      (BoundedFormula.realize_restrictSymbols_reduct φ Subset.rfl Subset.rfl default _).mpr ha
    have hmap := (sw.toElementaryEmbedding.map_boundedFormula φ₀ default
      (Fin.snoc (ex25EmbFamily α ∘ x) (Sum.inr s))).mpr hred1
    have hdef : sw.toElementaryEmbedding ∘ (default : Empty → Ex25ExtFamily α) = default :=
      funext fun e ↦ Empty.elim e
    have hsnoc : sw.toElementaryEmbedding ∘ Fin.snoc (ex25EmbFamily α ∘ x) (Sum.inr s) =
        Fin.snoc (ex25EmbFamily α ∘ x) (ex25EmbFamily α (s.1, k₀)) := by
      refine funext (Fin.lastCases ?_ fun j ↦ ?_)
      · simp only [Function.comp_apply, Fin.snoc_last, Equiv.coe_toElementaryEmbedding]
        exact _root_.Equiv.swap_apply_left (Sum.inr s) (Sum.inl (s.1, k₀))
      · simp only [Function.comp_apply, Fin.snoc_castSucc, Equiv.coe_toElementaryEmbedding]
        exact _root_.Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hk₀x ⟨j, Sum.inl.inj h⟩)
    rw [hdef, hsnoc] at hmap
    exact ⟨(s.1, k₀),
      (BoundedFormula.realize_restrictSymbols_reduct φ Subset.rfl Subset.rfl default _).mp hmap⟩

@[simp, grind =] theorem ex25ElemEmbFamily_apply (α : ℕ → Type u) (p : ℕ × ℕ) :
    ex25ElemEmbFamily α p = Sum.inl p := by rfl

/-- Canonical elementary embedding `(ℕ × ℕ) ↪ₑ[ex25Lang] Ex25Ext f` sending `p` to `Sum.inl p`. -/
noncomputable def ex25ElemEmb (f : ℕ → ℕ) : (ℕ × ℕ) ↪ₑ[ex25Lang] Ex25Ext f :=
  ex25ElemEmbFamily (fun i ↦ Fin (f i))

@[simp, grind =] theorem ex25ElemEmb_apply (f : ℕ → ℕ) (p : ℕ × ℕ) :
    ex25ElemEmb f p = Sum.inl p := by rfl

private lemma isSemanticallyRigidOver_ex25ExtFamily_iff {α : ℕ → Type u}
    (A : Set (Ex25ExtFamily α)) :
    IsSemanticallyRigidOver ex25Lang (Ex25ExtFamily α) A ↔
      ∀ (i : ℕ) (y₁ y₂ : α i), Sum.inr ⟨i, y₁⟩ ∉ A → Sum.inr ⟨i, y₂⟩ ∉ A → y₁ = y₂ := by
  classical
  rw [isSemanticallyRigidOver_iff]
  refine ⟨fun hrig i y₁ y₂ hy₁ hy₂ ↦ ?_, fun hall g hg x ↦ ?_⟩
  · let a : Ex25ExtFamily α := Sum.inr ⟨i, y₁⟩
    let b : Ex25ExtFamily α := Sum.inr ⟨i, y₂⟩
    let sw : Ex25ExtFamily α ≃[ex25Lang] Ex25ExtFamily α :=
      { toEquiv := _root_.Equiv.swap a b
        map_fun' := fun {m} f _ ↦ match m, f with
          | 0, _ => _root_.Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        map_rel' := fun {m} r u ↦ match m, r with
          | 1, j => by
            change Sum.elim Prod.fst Sigma.fst (_root_.Equiv.swap a b (u 0)) = j ↔
              Sum.elim Prod.fst Sigma.fst (u 0) = j
            by_cases h1 : u 0 = a
            · rw [h1, _root_.Equiv.swap_apply_left]; rfl
            · by_cases h2 : u 0 = b
              · rw [h2, _root_.Equiv.swap_apply_right]; rfl
              · rw [_root_.Equiv.swap_apply_of_ne_of_ne h1 h2] }
    have hfix : _root_.Equiv.swap a b a = a := hrig sw (fun z hz ↦
      _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; exact hy₁ hz)
        (fun h ↦ by subst h; exact hy₂ hz)) a
    rw [_root_.Equiv.swap_apply_left] at hfix
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj hfix)).2.symm
  · have hinl : ∀ p : ℕ × ℕ, g (Sum.inl p) = Sum.inl p :=
      fun p ↦ g.map_constants (p : ex25Lang.Constants)
    rcases x with p | ⟨i, y⟩
    · exact hinl p
    · by_cases hxA : Sum.inr ⟨i, y⟩ ∈ A
      · exact hg _ hxA
      · rcases hgx : g (Sum.inr ⟨i, y⟩) with p | ⟨i', y'⟩
        · exact False.elim (Sum.inr_ne_inl (g.injective (hgx.trans (hinl p).symm)))
        · have hgxA : Sum.inr ⟨i', y'⟩ ∉ A := fun hmem ↦
            hxA ((g.injective ((hg _ hmem).trans hgx.symm)) ▸ hmem)
          have hrel := (@Equiv.map_rel ex25Lang _ _ _ _ g 1 i ![Sum.inr ⟨i, y⟩]).mpr rfl
          have hi' : i' = i := by
            change Sum.elim Prod.fst Sigma.fst (g (Sum.inr ⟨i, y⟩)) = i at hrel
            rwa [hgx] at hrel
          subst hi'
          exact congrArg (fun z : α i' ↦ (Sum.inr ⟨i', z⟩ : Ex25ExtFamily α))
            (hall i' y' y hgxA hxA)

private lemma isSyntacticallyRigidOver_ex25ExtFamily_iff_of_finite {α : ℕ → Type u}
    {A : Set (Ex25ExtFamily α)} (hA : A.Finite) :
    IsSyntacticallyRigidOver ex25Lang (Ex25ExtFamily α) A ↔ Set.range Sum.inr ⊆ A := by
  classical
  rw [isSyntacticallyRigidOver_iff]
  refine ⟨fun hdcl _ hs ↦ ?_, fun hsub ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hs; by_contra hsA
    refine not_mem_dcl_of_forall_sublang_aut (L := ex25Lang) (A := A) (u₀ := Sum.inr s)
      (fun F R hF _ ↦ ?_) (hdcl.symm ▸ Set.mem_univ _)
    obtain ⟨k₀, hk₀F, hk₀A⟩ :=
      exists_fresh_ex25 F hF (Sum.inl ⁻¹' A) (hA.preimage Sum.inl_injective.injOn) s.1
    exact ⟨Sum.inl (s.1, k₀), ex25SublangSwap F R s k₀ hk₀F, Sum.inl_ne_inr,
      _root_.Equiv.swap_apply_left _ _, fun a ha ↦ _root_.Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by subst h; exact hsA ha) (fun h ↦ by subst h; exact hk₀A ha)⟩
  · rcases x with p | s
    · refine (ex25Lang.dcl (Ex25ExtFamily α)).monotone (Set.empty_subset A)
        (mem_dcl_iff.mpr (Set.empty_definable_iff.mpr ?_))
      let c : ex25Lang.Constants := p
      exact ⟨(Term.var 0).equal c.term, Set.ext fun v ↦ by simp; rfl⟩
    · exact (ex25Lang.dcl (Ex25ExtFamily α)).le_closure A (hsub ⟨s, rfl⟩)

/-- Elementary extension `\mathcal{N}` adding one unnamed element to `n` predicates. -/
abbrev ex25N (n : ℕ) : Type := Ex25Ext (fun i ↦ if i < n then 1 else 0)

/-- Elementary extension `\mathcal{N}'` adding one unnamed element to infinitely many
predicates. -/
abbrev ex25NPrime : Type := Ex25Ext (fun _ ↦ 1)

/-- Elementary extension `\mathcal{N}_{m, n}` adding `m + 1` unnamed elements to `P_0` and `1`
unnamed element to each `P_i` for `1 ≤ i < n`. -/
abbrev ex25Nmn (m n : ℕ) : Type :=
  Ex25Ext (fun i ↦ if i = 0 then m + 1 else if i < n then 1 else 0)

/-- Elementary extension `\mathcal{N}_{\mu, n}` adding a type `μ` of unnamed elements to `P_0` and
`1` unnamed element to each `P_i` for `1 ≤ i < n`. -/
abbrev Ex25ExtInf (μ : Type u) (n : ℕ) : Type u :=
  Ex25ExtFamily (fun i ↦ if i = 0 then μ else if i < n then ULift.{u} (Fin 1) else PEmpty)

/-- Countable infinite specialization `\mathcal{N}_{\omega, n}` with `ℕ` unnamed elements in
`P_0`. -/
abbrev ex25NInf (n : ℕ) : Type := Ex25ExtInf ℕ n

/-- For `n = 0`, `ex25N 0` adds no unnamed elements and has `deg4 = (0, 0, 0, 0)`. -/
theorem deg4_ex25N_zero : deg4 ex25Lang (ex25N 0) = (0, 0, 0, 0) := by
  refine deg4_eq_zero_of_synt ?_
  rw [isSyntacticallyRigid_iff,
    isSyntacticallyRigidOver_ex25ExtFamily_iff_of_finite Set.finite_empty]
  rintro _ ⟨⟨_, j⟩, rfl⟩; exact Fin.elim0 j

private def ex25NmnToFin (m : ℕ) {n : ℕ} (_ : 1 ≤ n) :
    (Σ i : ℕ, Fin (if i = 0 then m + 1 else if i < n then 1 else 0)) → Fin (m + n)
  | ⟨0, ⟨j, hj⟩⟩ => ⟨j, by simp only [↓reduceIte] at hj; omega⟩
  | ⟨i + 1, ⟨j, hj⟩⟩ => ⟨m + (i + 1), by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hj
      by_cases hlt : i + 1 < n <;> simp only [hlt, ↓reduceIte] at hj <;> omega⟩

private def finToEx25Nmn (m : ℕ) {n : ℕ} (_ : 1 ≤ n) (t : Fin (m + n)) :
    Σ i : ℕ, Fin (if i = 0 then m + 1 else if i < n then 1 else 0) :=
  if ht : t.1 < m + 1 then ⟨0, ⟨t.1, by simp [ht]⟩⟩
  else ⟨(t.1 - (m + 1)) + 1, ⟨0, by
    simp [show (t.1 - (m + 1)) + 1 < n by omega]⟩⟩

private def sigmaEx25NmnEquivFin (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Σ i : ℕ, Fin (if i = 0 then m + 1 else if i < n then 1 else 0)) ≃ Fin (m + n) where
  toFun := ex25NmnToFin m hn
  invFun := finToEx25Nmn m hn
  left_inv := fun
    | ⟨0, ⟨j, hj⟩⟩ => by
      have hj' : j < m + 1 := by simpa using hj
      rw [ex25NmnToFin, finToEx25Nmn, dite_eq_left_of_eq_true (eq_true hj')]
    | ⟨i + 1, ⟨j, hj⟩⟩ => by
      have hnot : ¬ m + (i + 1) < m + 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hj
      have hlt : i + 1 < n := by by_contra hge; simp [hge] at hj
      have hj0 : j = 0 := by simp [hlt] at hj; omega
      rw [ex25NmnToFin, finToEx25Nmn, dite_eq_right_of_eq_false (eq_false hnot)]
      exact sigma_fin_eq (P := fun i ↦ if i = 0 then m + 1 else if i < n then 1 else 0)
        (by dsimp; omega) hj0.symm
  right_inv := fun ⟨k, hk⟩ ↦ by
    by_cases ht : k < m + 1
    · rw [finToEx25Nmn, dite_eq_left_of_eq_true (eq_true ht), ex25NmnToFin]
    · rw [finToEx25Nmn, dite_eq_right_of_eq_false (eq_false ht), ex25NmnToFin]
      exact Fin.ext (by dsimp; omega)

/-- Exact rigidity degrees of `\mathcal{N}_{m, n}` (`1 ≤ n`): `degExistsSem = m`,
`degExistsSynt = m + n`, `degForallSem = ⊤` for `1 ≤ m` (and `0` for `m = 0`), and
`degForallSynt = ⊤`. -/
theorem deg_ex25Nmn (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    degExistsSem ex25Lang (ex25Nmn m n) = m ∧
      degExistsSynt ex25Lang (ex25Nmn m n) = ((m + n : ℕ) : ℕ∞) ∧
      degForallSem ex25Lang (ex25Nmn m n) = (if 1 ≤ m then ⊤ else 0) ∧
      degForallSynt ex25Lang (ex25Nmn m n) = ⊤ := by
  let g0 : Fin (m + 1) → ex25Nmn m n := fun j ↦ Sum.inr ⟨0, j⟩
  have hg0_inj : Function.Injective g0 := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  let fn : ∀ k, Fin k → ex25Nmn m n := fun _ j ↦ Sum.inl (0, j.1)
  have hfn_inj : ∀ k, Function.Injective (fn k) :=
    fun _ _ _ h ↦ Fin.ext (Prod.mk.inj (Sum.inl.inj h)).2
  have hes : degExistsSem ex25Lang (ex25Nmn m n) = m := by
    rw [degExistsSem_eq, rigidityDeg_eq_nat_iff]
    refine ⟨?_, fun k hk hnr ↦ ?_⟩
    · rw [isNRigid_existsQ]
      let emb0 : Fin m → ex25Nmn m n := fun j ↦ g0 ⟨j.1, by omega⟩
      have hinj0 : Function.Injective emb0 := fun _ _ h ↦ Fin.ext (Fin.mk.inj (hg0_inj h))
      refine ⟨Set.range emb0, encard_range_fin hinj0,
        (isRigidOver_sem _).mpr ((isSemanticallyRigidOver_ex25ExtFamily_iff _).mpr fun i y₁ y₂
          hy₁ hy₂ ↦ ?_)⟩
      by_cases hi : i = 0
      · subst hi; exact eq_of_notMem_initial_range hy₁ hy₂
      · have h1 := y₁.2; have h2 := y₂.2; dsimp only at h1 h2; simp only [hi, ↓reduceIte] at h1 h2
        by_cases hlt : i < n <;> simp only [hlt, ↓reduceIte] at h1 h2 <;> exact Fin.ext (by omega)
    · obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .sem k).mp hnr
      have hsem := (isSemanticallyRigidOver_ex25ExtFamily_iff A).mp ((isRigidOver_sem A).mp hrig)
      obtain ⟨j₁, j₂, hj₁, hj₂, hjne⟩ := exists_pair_compl_of_encard_lt hk hg0_inj hAcard
      exact hjne (hsem 0 j₁ j₂ hj₁ hj₂)
  have hesy : degExistsSynt ex25Lang (ex25Nmn m n) = ((m + n : ℕ) : ℕ∞) := by
    rw [degExistsSynt_eq, rigidityDeg_eq_nat_iff]
    let e := (sigmaEx25NmnEquivFin m hn).symm
    have hUcard : (Set.range (Sum.inr : _ → ex25Nmn m n)).encard = ((m + n : ℕ) : ℕ∞) := by
      have hrg : Set.range (Sum.inr : _ → ex25Nmn m n) = Set.range (Sum.inr ∘ e) := by
        ext x; simp [e.surjective.exists]
      rw [hrg]; exact encard_range_fin (Sum.inr_injective.comp e.injective)
    have hUfin := Set.finite_of_encard_eq_coe hUcard
    refine ⟨(isNRigid_existsQ .synt (m + n)).mpr ⟨Set.range Sum.inr, hUcard,
      (isRigidOver_synt _).mpr
        ((isSyntacticallyRigidOver_ex25ExtFamily_iff_of_finite hUfin).mpr Subset.rfl)⟩,
      fun k hk hnr ↦ ?_⟩
    obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .synt k).mp hnr
    have hsub := (isSyntacticallyRigidOver_ex25ExtFamily_iff_of_finite
      (Set.finite_of_encard_eq_coe hAcard)).mp ((isRigidOver_synt A).mp hrig)
    exact not_lt_of_ge (Nat.cast_le.mp
      (hUcard.symm.trans_le ((Set.encard_le_encard hsub).trans_eq hAcard))) hk
  have hfs : degForallSem ex25Lang (ex25Nmn m n) = (if 1 ≤ m then ⊤ else 0) := by
    split_ifs with hm
    · rw [degForallSem_eq, rigidityDeg_eq_top_iff]; intro k hk
      let A := Set.range (fn k)
      have hcardA := encard_range_fin (hfn_inj k)
      have hsem := (isSemanticallyRigidOver_ex25ExtFamily_iff A).mp
        ((isRigidOver_sem A).mp ((isNRigid_forallQ .sem k).mp hk A hcardA))
      let y₀ : Fin (m + 1) := ⟨0, by omega⟩
      let y₁ : Fin (m + 1) := ⟨1, by omega⟩
      have hy0 : g0 y₀ ∉ A := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      have hy1 : g0 y₁ ∉ A := by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      exact absurd (congrArg Fin.val (hsem 0 y₀ y₁ hy0 hy1)).symm one_ne_zero
    · have hm0 : m = 0 := by omega
      subst hm0; exact degForallSem_eq_zero_iff_degExistsSem_eq_zero.mpr (by simpa using hes)
  have hfsy : degForallSynt ex25Lang (ex25Nmn m n) = ⊤ := by
    rw [degForallSynt_eq, rigidityDeg_eq_top_iff]; intro k hk
    have hfin := Set.finite_range (fn k)
    have hsub := (isSyntacticallyRigidOver_ex25ExtFamily_iff_of_finite hfin).mp
      ((isRigidOver_synt _).mp
        ((isNRigid_forallQ .synt k).mp hk _ (encard_range_fin (hfn_inj k))))
    obtain ⟨_, hj⟩ := hsub ⟨⟨0, ⟨0, by simp⟩⟩, rfl⟩; exact Sum.inl_ne_inr hj
  exact ⟨hes, hesy, hfs, hfsy⟩

/-- For `1 ≤ m` and `1 ≤ n`, `deg4` of `\mathcal{N}_{m, n}` equals `(m, m + n, ⊤, ⊤)`. -/
theorem deg4_ex25Nmn_of_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    deg4 ex25Lang (ex25Nmn m n) = ((m : ℕ∞), ((m + n : ℕ) : ℕ∞), ⊤, ⊤) := by
  obtain ⟨h1, h2, h3, h4⟩ := deg_ex25Nmn m hn
  rw [deg4_def, h1, h2, h3, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), h4]

/-- For `m = 0` and `1 ≤ n`, `deg4` of `\mathcal{N}_{0, n}` equals `(0, n, 0, ⊤)`. -/
theorem deg4_ex25Nmn_zero {n : ℕ} (hn : 1 ≤ n) :
    deg4 ex25Lang (ex25Nmn 0 n) = (0, (n : ℕ∞), 0, ⊤) := by
  obtain ⟨h1, h2, h3, h4⟩ := deg_ex25Nmn 0 hn; rw [deg4_def, h1, h2, h3, h4]; simp

/-- Exact rigidity degrees of `\mathcal{N}` (`1 ≤ n`): `degExistsSem = 0`, `degForallSem = 0`,
`degExistsSynt = n`, and `degForallSynt = ⊤`. -/
theorem deg_ex25N {n : ℕ} (hn : 1 ≤ n) :
    degExistsSem ex25Lang (ex25N n) = 0 ∧ degForallSem ex25Lang (ex25N n) = 0 ∧
      degExistsSynt ex25Lang (ex25N n) = n ∧ degForallSynt ex25Lang (ex25N n) = ⊤ := by
  have hfun : (fun i : ℕ ↦ if i < n then 1 else 0) =
      (fun i : ℕ ↦ if i = 0 then 0 + 1 else if i < n then 1 else 0) := by
    funext i; split_ifs <;> omega
  obtain ⟨h1, h2, h3, h4⟩ := deg_ex25Nmn 0 hn
  refine ⟨by dsimp only [ex25N]; rw [hfun]; simpa using h1,
    by dsimp only [ex25N]; rw [hfun]; simpa using h3,
    by dsimp only [ex25N]; rw [hfun]; simpa using h2,
    by dsimp only [ex25N]; rw [hfun]; exact h4⟩

/-- For `1 ≤ n`, `deg4` of `\mathcal{N}` (`ex25N n`) equals `(0, n, 0, ⊤)`. -/
theorem deg4_ex25N {n : ℕ} (hn : 1 ≤ n) :
    deg4 ex25Lang (ex25N n) = (0, (n : ℕ∞), 0, ⊤) := by
  obtain ⟨h1, h2, h3, h4⟩ := deg_ex25N hn; rw [deg4_def, h1, h3, h2, h4]

/-- Exact rigidity degrees of `\mathcal{N}'` (`ex25NPrime`): `degExistsSem = 0`,
`degForallSem = 0`, `degExistsSynt = ⊤`, and `degForallSynt = ⊤`. -/
theorem deg_ex25NPrime :
    degExistsSem ex25Lang ex25NPrime = 0 ∧ degForallSem ex25Lang ex25NPrime = 0 ∧
      degExistsSynt ex25Lang ex25NPrime = ⊤ ∧ degForallSynt ex25Lang ex25NPrime = ⊤ := by
  have hsem : IsSemanticallyRigid ex25Lang ex25NPrime := by
    rw [isSemanticallyRigid_iff, isSemanticallyRigidOver_ex25ExtFamily_iff]
    exact fun _ y₁ y₂ _ _ ↦ Subsingleton.elim y₁ y₂
  have hesy : degExistsSynt ex25Lang ex25NPrime = ⊤ := by
    rw [degExistsSynt_eq, rigidityDeg_eq_top_iff]; intro k hk
    obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .synt k).mp hk
    have hAfin := Set.finite_of_encard_eq_coe hAcard
    have hsub := (isSyntacticallyRigidOver_ex25ExtFamily_iff_of_finite hAfin).mp
      ((isRigidOver_synt A).mp hrig)
    have hg_inj : Function.Injective (fun i : ℕ ↦ (Sum.inr ⟨i, 0⟩ : ex25NPrime)) :=
      fun _ _ h ↦ (Sigma.mk.inj (Sum.inr.inj h)).1
    exact (Set.infinite_range_of_injective hg_inj)
      (hAfin.subset ((Set.range_comp_subset_range _ Sum.inr).trans hsub))
  exact ⟨degExistsSem_eq_zero_iff.mpr hsem, degForallSem_eq_zero_iff.mpr hsem, hesy,
    top_unique (hesy ▸ degExistsSynt_le_degForallSynt)⟩

/-- `deg4` of `\mathcal{N}'` (`ex25NPrime`) equals `(0, ⊤, 0, ⊤)`. -/
theorem deg4_ex25NPrime : deg4 ex25Lang ex25NPrime = (0, ⊤, 0, ⊤) := by
  obtain ⟨h1, h2, h3, h4⟩ := deg_ex25NPrime; rw [deg4_def, h1, h3, h2, h4]

/-- Refutation of the printed finite `degExistsSynt = n` and infinite `degForallSem = ⊤` values
for `ex25NPrime`. -/
theorem not_ex25NPrime_printed_degrees (n : ℕ) :
    degExistsSynt ex25Lang ex25NPrime ≠ (n : ℕ∞) ∧ degForallSem ex25Lang ex25NPrime ≠ ⊤ := by
  obtain ⟨_, hfs, hesy, _⟩ := deg_ex25NPrime
  exact ⟨hesy ▸ (ENat.natCast_ne_top n).symm, hfs ▸ ENat.zero_ne_top⟩

/-- When an infinite type `μ` of unnamed elements is added to `P_0`, all four rigidity degrees of
`Ex25ExtInf μ n` equal `⊤`. -/
theorem deg4_ex25ExtInf (μ : Type u) [Infinite μ] (n : ℕ) :
    deg4 ex25Lang (Ex25ExtInf μ n) = (⊤, ⊤, ⊤, ⊤) := by
  refine deg4_eq_top_of_existsSem ?_
  rw [degExistsSem_eq, rigidityDeg_eq_top_iff]; intro k hk
  obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .sem k).mp hk
  have hsem := (isSemanticallyRigidOver_ex25ExtFamily_iff A).mp ((isRigidOver_sem A).mp hrig)
  have hg0_inj : Function.Injective (fun y : μ ↦ (Sum.inr ⟨0, y⟩ : Ex25ExtInf μ n)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ :=
    ((Set.finite_of_encard_eq_coe hAcard).preimage hg0_inj.injOn).infinite_compl.nontrivial
  exact hne (hsem 0 y₁ y₂ hy₁ hy₂)

/-- Countable infinite specialization: `deg4 ex25Lang (ex25NInf n) = (⊤, ⊤, ⊤, ⊤)`. -/
theorem deg4_ex25NInf (n : ℕ) : deg4 ex25Lang (ex25NInf n) = (⊤, ⊤, ⊤, ⊤) :=
  deg4_ex25ExtInf ℕ n

end Example2_5

/-! ### 2. Shared Spectrum-Realization Block Carrier -/

section SharedBlockCarrier

private abbrev BlockCarrier (β : Type) (S : Set ℕ) : Type := β ⊕ ((ℕ × ℕ) ⊕ ↥S)

private instance instInfiniteBlockCarrier (β : Type) (S : Set ℕ) : Infinite (BlockCarrier β S) :=
  Infinite.of_injective (fun p : ℕ × ℕ ↦ Sum.inr (Sum.inl p))
    (Sum.inr_injective.comp Sum.inl_injective)

private instance instNonemptyBlockCarrier (β : Type) (S : Set ℕ) : Nonempty (BlockCarrier β S) :=
  ⟨Sum.inr (Sum.inl (0, 0))⟩

private structure IsGoodBlockStruct (L : Language.{0, 0}) (β : Type) (S : Set ℕ)
    [L.Structure (BlockCarrier β S)] : Prop where
  sem_iff : ∀ A : Set (BlockCarrier β S),
    IsSemanticallyRigidOver L (BlockCarrier β S) A ↔ (Sum.inl ⁻¹' Aᶜ).Subsingleton
  synt_iff : ∀ {A : Set (BlockCarrier β S)}, A.Finite →
    (IsSyntacticallyRigidOver L (BlockCarrier β S) A ↔
      (Sum.inl ⁻¹' Aᶜ).Subsingleton ∧ Set.range (Sum.inr ∘ Sum.inr) ⊆ A)

private lemma mem_dcl_inl_of_subsingleton {L : Language.{0, 0}} {β : Type} {S : Set ℕ}
    [L.Structure (BlockCarrier β S)] {A : Set (BlockCarrier β S)} (hA : A.Finite)
    (hsubB : (Sum.inl ⁻¹' Aᶜ).Subsingleton)
    (hDβ : (∅ : Set (BlockCarrier β S)).Definable₁ L (Set.range Sum.inl))
    {b : β} (hbx : Sum.inl b ∉ A) : Sum.inl b ∈ L.dcl (BlockCarrier β S) A := by
  have hsdiff := (hDβ.mono (Set.empty_subset A)).sdiff (definable₁_of_finite_mem hA)
  have hsing : Set.range (Sum.inl : β → BlockCarrier β S) \ A = {Sum.inl b} := by
    ext z; refine ⟨fun ⟨⟨b', hzb'⟩, hzb⟩ ↦ ?_,
      fun hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨b, rfl⟩, hbx⟩⟩
    subst hzb'; exact congrArg Sum.inl (hsubB hzb hbx)
  exact mem_dcl_iff.mpr (hsing ▸ hsdiff)

private def blockNamedSeq (β : Type) (S : Set ℕ) (k : ℕ) : Fin k → BlockCarrier β S :=
  fun j ↦ Sum.inr (Sum.inl (0, j.1))

private lemma encard_range_blockNamedSeq (β : Type) (S : Set ℕ) (k : ℕ) :
    (Set.range (blockNamedSeq β S k)).encard = k :=
  encard_range_fin fun _ _ h ↦ Fin.ext (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2

private lemma encard_tail_range {β : Type} (d : ℕ) :
    (Set.range (Sum.inr ∘ Sum.inr :
      ↥(Finset.range d : Set ℕ) → BlockCarrier β (Finset.range d : Set ℕ))).encard = d := by
  let S : Set ℕ := (Finset.range d : Set ℕ)
  rw [(Sum.inr_injective.comp Sum.inr_injective).encard_range]
  have hScard : S.encard = d :=
    (Set.encard_coe_eq_coe_finsetCard (Finset.range d)).trans (by simp)
  rwa [← Subtype.range_coe (s := S), Subtype.coe_injective.encard_range] at hScard

private lemma degExistsSynt_blockCarrier_univ {L : Language.{0, 0}} (β : Type)
    [L.Structure (BlockCarrier β Set.univ)] (hG : IsGoodBlockStruct L β Set.univ) :
    degExistsSynt L (BlockCarrier β Set.univ) = ⊤ := by
  have : Infinite ↥(Set.univ : Set ℕ) := Set.infinite_univ.to_subtype
  rw [degExistsSynt_eq, rigidityDeg_eq_top_iff]; intro k hk
  obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .synt k).mp hk
  have hAfin := Set.finite_of_encard_eq_coe hAcard
  have hsub := ((hG.synt_iff hAfin).mp ((isRigidOver_synt A).mp hrig)).2
  exact (Set.infinite_range_of_injective (Sum.inr_injective.comp Sum.inr_injective))
    (hAfin.subset hsub)

private lemma deg4_blockCarrier_empty_empty {L : Language.{0, 0}}
    [L.Structure (BlockCarrier Empty ∅)] (hG : IsGoodBlockStruct L Empty ∅) :
    IsSemanticallyRigid L (BlockCarrier Empty ∅) ∧ IsSyntacticallyRigid L (BlockCarrier Empty ∅) ∧
      deg4 L (BlockCarrier Empty ∅) = (0, 0, 0, 0) := by
  have hs : IsSyntacticallyRigid L (BlockCarrier Empty ∅) := by
    rw [isSyntacticallyRigid_iff, hG.synt_iff Set.finite_empty]
    exact ⟨fun x _ ↦ Empty.elim x, by rintro _ ⟨s, rfl⟩; exact s.2.elim⟩
  exact ⟨hs.isSemanticallyRigid, hs, deg4_eq_zero_of_synt hs⟩

private lemma deg4_blockCarrier_empty_range {L : Language.{0, 0}} {d : ℕ} (hd : 1 ≤ d)
    [L.Structure (BlockCarrier Empty (Finset.range d : Set ℕ))]
    (hG : IsGoodBlockStruct L Empty (Finset.range d : Set ℕ)) :
    IsSemanticallyRigid L (BlockCarrier Empty (Finset.range d : Set ℕ)) ∧
      ¬ IsSyntacticallyRigid L (BlockCarrier Empty (Finset.range d : Set ℕ)) ∧
      deg4 L (BlockCarrier Empty (Finset.range d : Set ℕ)) = (0, (d : ℕ∞), 0, ⊤) := by
  let S : Set ℕ := (Finset.range d : Set ℕ)
  let M := BlockCarrier Empty S
  have hsem0 : IsSemanticallyRigid L M := by
    rw [isSemanticallyRigid_iff, hG.sem_iff ∅]; exact fun x _ ↦ Empty.elim x
  let U : Set M := Set.range (Sum.inr ∘ Sum.inr : ↥S → M)
  have hUcard : U.encard = d := encard_tail_range d
  have hesy : degExistsSynt L M = d := by
    rw [degExistsSynt_eq, rigidityDeg_eq_nat_iff]
    refine ⟨(isNRigid_existsQ .synt d).mpr ⟨U, hUcard, (isRigidOver_synt U).mpr
      ((hG.synt_iff (Set.finite_of_encard_eq_coe hUcard)).mpr
        ⟨fun x _ ↦ Empty.elim x, Subset.rfl⟩)⟩, fun k hk hnr ↦ ?_⟩
    obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .synt k).mp hnr
    have hsub := ((hG.synt_iff (Set.finite_of_encard_eq_coe hAcard)).mp
      ((isRigidOver_synt A).mp hrig)).2
    exact not_lt_of_ge (Nat.cast_le.mp
      (hUcard.symm.trans_le ((Set.encard_le_encard hsub).trans_eq hAcard))) hk
  have hnsynt : ¬ IsSyntacticallyRigid L M := fun hs ↦ by
    have : d = 0 := Nat.cast_eq_zero.mp (hesy.symm.trans (degExistsSynt_eq_zero_iff.mpr hs))
    omega
  have hfsy : degForallSynt L M = ⊤ := by
    rw [degForallSynt_eq, rigidityDeg_eq_top_iff]; intro k hk
    have hsub := ((hG.synt_iff (Set.finite_range (blockNamedSeq Empty S k))).mp
      ((isRigidOver_synt _).mp
        ((isNRigid_forallQ .synt k).mp hk _ (encard_range_blockNamedSeq Empty S k)))).2
    obtain ⟨_, hj⟩ := hsub ⟨⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr hd)⟩, rfl⟩
    exact Sum.inl_ne_inr (Sum.inr.inj hj)
  refine ⟨hsem0, hnsynt, ?_⟩
  rw [deg4_def, degExistsSem_eq_zero_iff.mpr hsem0, hesy,
    degForallSem_eq_zero_iff.mpr hsem0, hfsy]

private lemma deg4_blockCarrier_empty_univ {L : Language.{0, 0}}
    [L.Structure (BlockCarrier Empty Set.univ)] (hG : IsGoodBlockStruct L Empty Set.univ) :
    IsSemanticallyRigid L (BlockCarrier Empty Set.univ) ∧
      ¬ IsSyntacticallyRigid L (BlockCarrier Empty Set.univ) ∧
      deg4 L (BlockCarrier Empty Set.univ) = (0, ⊤, 0, ⊤) := by
  have hsem0 : IsSemanticallyRigid L (BlockCarrier Empty Set.univ) := by
    rw [isSemanticallyRigid_iff, hG.sem_iff ∅]; exact fun x _ ↦ Empty.elim x
  have hesy := degExistsSynt_blockCarrier_univ Empty hG
  have hnsynt : ¬ IsSyntacticallyRigid L (BlockCarrier Empty Set.univ) := fun hs ↦
    ENat.zero_ne_top ((degExistsSynt_eq_zero_iff.mpr hs).symm.trans hesy)
  have hfsy : degForallSynt L (BlockCarrier Empty Set.univ) = ⊤ :=
    top_unique (hesy ▸ degExistsSynt_le_degForallSynt)
  refine ⟨hsem0, hnsynt, ?_⟩
  rw [deg4_def, degExistsSem_eq_zero_iff.mpr hsem0, hesy,
    degForallSem_eq_zero_iff.mpr hsem0, hfsy]

private lemma degSem_blockCarrier_fin {L : Language.{0, 0}} {m : ℕ} (hm : 1 ≤ m) (S : Set ℕ)
    [L.Structure (BlockCarrier (Fin (m + 1)) S)] (hG : IsGoodBlockStruct L (Fin (m + 1)) S) :
    ¬ IsSemanticallyRigid L (BlockCarrier (Fin (m + 1)) S) ∧
      ¬ IsSyntacticallyRigid L (BlockCarrier (Fin (m + 1)) S) ∧
      degExistsSem L (BlockCarrier (Fin (m + 1)) S) = m ∧
      degForallSem L (BlockCarrier (Fin (m + 1)) S) = ⊤ ∧
      degForallSynt L (BlockCarrier (Fin (m + 1)) S) = ⊤ := by
  let M := BlockCarrier (Fin (m + 1)) S
  have hes : degExistsSem L M = m := by
    rw [degExistsSem_eq, rigidityDeg_eq_nat_iff]
    refine ⟨?_, fun k hk hnr ↦ ?_⟩
    · rw [isNRigid_existsQ]
      let emb : Fin m → M := fun j ↦ Sum.inl ⟨j.1, by omega⟩
      have hinj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))
      refine ⟨Set.range emb, encard_range_fin hinj,
        (isRigidOver_sem _).mpr ((hG.sem_iff _).mpr fun _ hb₁ _ hb₂ ↦
          eq_of_notMem_initial_range hb₁ hb₂)⟩
    · obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .sem k).mp hnr
      obtain ⟨j₁, j₂, hj₁, hj₂, hjne⟩ :=
        exists_pair_compl_of_encard_lt hk Sum.inl_injective hAcard
      exact hjne (((hG.sem_iff A).mp ((isRigidOver_sem A).mp hrig)) hj₁ hj₂)
  have hnsem : ¬ IsSemanticallyRigid L M := fun hs ↦ by
    have : m = 0 := Nat.cast_eq_zero.mp (hes.symm.trans (degExistsSem_eq_zero_iff.mpr hs)); omega
  have hfs : degForallSem L M = ⊤ := by
    rw [degForallSem_eq, rigidityDeg_eq_top_iff]; intro k hk
    have hsub := (hG.sem_iff _).mp ((isRigidOver_sem _).mp ((isNRigid_forallQ .sem k).mp hk _
      (encard_range_blockNamedSeq (Fin (m + 1)) S k)))
    have hb0 : (Sum.inl (⟨0, by omega⟩ : Fin (m + 1)) : M) ∉ Set.range (blockNamedSeq _ S k) := by
      rintro ⟨_, h⟩; exact Sum.inl_ne_inr h.symm
    have hb1 : (Sum.inl (⟨1, by omega⟩ : Fin (m + 1)) : M) ∉ Set.range (blockNamedSeq _ S k) := by
      rintro ⟨_, h⟩; exact Sum.inl_ne_inr h.symm
    exact absurd (congrArg Fin.val (hsub hb0 hb1)).symm one_ne_zero
  exact ⟨hnsem, fun hs ↦ hnsem hs.isSemanticallyRigid, hes, hfs,
    top_unique (hfs ▸ degForallSem_le_degForallSynt)⟩

private lemma deg4_blockCarrier_fin_range {L : Language.{0, 0}} {m : ℕ} (hm : 1 ≤ m) (d : ℕ)
    [L.Structure (BlockCarrier (Fin (m + 1)) (Finset.range d : Set ℕ))]
    (hG : IsGoodBlockStruct L (Fin (m + 1)) (Finset.range d : Set ℕ)) :
    ¬ IsSemanticallyRigid L (BlockCarrier (Fin (m + 1)) (Finset.range d : Set ℕ)) ∧
      ¬ IsSyntacticallyRigid L (BlockCarrier (Fin (m + 1)) (Finset.range d : Set ℕ)) ∧
      deg4 L (BlockCarrier (Fin (m + 1)) (Finset.range d : Set ℕ)) =
        ((m : ℕ∞), ((m + d : ℕ) : ℕ∞), ⊤, ⊤) := by
  obtain ⟨hnsem, hnsynt, hes, hfs, hfsy⟩ := degSem_blockCarrier_fin hm (Finset.range d) hG
  let S : Set ℕ := (Finset.range d : Set ℕ)
  let M := BlockCarrier (Fin (m + 1)) S
  let U : Set M := Set.range (Sum.inr ∘ Sum.inr : ↥S → M)
  have hUcard : U.encard = d := encard_tail_range d
  have hesy : degExistsSynt L M = ((m + d : ℕ) : ℕ∞) := by
    rw [degExistsSynt_eq, rigidityDeg_eq_nat_iff]
    refine ⟨?_, fun k hk hnr ↦ ?_⟩
    · rw [isNRigid_existsQ]
      let emb : Fin m → M := fun j ↦ Sum.inl ⟨j.1, by omega⟩
      have hinj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))
      let A₀ : Set M := Set.range emb
      have hdisj : Disjoint A₀ U := Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨_, hy⟩ ↦
        Sum.inl_ne_inr (hx.trans hy.symm)
      have hcard_union : (A₀ ∪ U).encard = ((m + d : ℕ) : ℕ∞) := by
        rw [Set.encard_union_eq hdisj, encard_range_fin hinj, hUcard]; norm_cast
      have hfin_union := (Set.finite_range emb).union (Set.finite_of_encard_eq_coe hUcard)
      refine ⟨A₀ ∪ U, hcard_union, (isRigidOver_synt _).mpr ((hG.synt_iff hfin_union).mpr
        ⟨fun _ hb₁ _ hb₂ ↦ eq_of_notMem_initial_range (fun h ↦ hb₁ (Or.inl h))
          (fun h ↦ hb₂ (Or.inl h)), Set.subset_union_right⟩)⟩
    · obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .synt k).mp hnr
      obtain ⟨hsubB, hsubU⟩ := (hG.synt_iff (Set.finite_of_encard_eq_coe hAcard)).mp
        ((isRigidOver_synt A).mp hrig)
      let B : Set (Fin (m + 1)) := Sum.inl ⁻¹' A
      have hBc_le : Bᶜ.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hsubB
      have hsum : B.encard + Bᶜ.encard = ((m + 1 : ℕ) : ℕ∞) := by
        simpa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
          Set.encard_add_encard_compl B
      obtain ⟨b, hb⟩ := (Set.toFinite B).exists_encard_eq_coe
      obtain ⟨c, hc⟩ := (Set.toFinite Bᶜ).exists_encard_eq_coe
      have hc1 : c ≤ 1 := Nat.cast_le.mp (hc ▸ hBc_le)
      rw [hb, hc] at hsum; have hbc : b + c = m + 1 := Nat.cast_inj.mp hsum
      let B' : Set M := (Sum.inl : Fin (m + 1) → M) '' B
      have hmb : (m : ℕ∞) ≤ B'.encard := by
        rw [Sum.inl_injective.encard_image B, hb]; exact Nat.cast_le.mpr (by omega)
      have hdisj : Disjoint B' U := Set.disjoint_left.mpr
        fun _ ⟨_, _, hx⟩ ⟨_, hy⟩ ↦ Sum.inl_ne_inr (hx.trans hy.symm)
      have hle : ((m + d : ℕ) : ℕ∞) ≤ k := by
        calc ((m + d : ℕ) : ℕ∞) = (m : ℕ∞) + d := by norm_cast
          _ ≤ B'.encard + U.encard := add_le_add hmb hUcard.symm.le
          _ = (B' ∪ U).encard := (Set.encard_union_eq hdisj).symm
          _ ≤ A.encard := Set.encard_le_encard
              (Set.union_subset (Set.image_preimage_subset Sum.inl A) hsubU)
          _ = k := hAcard
      exact not_lt_of_ge (Nat.cast_le.mp hle) hk
  refine ⟨hnsem, hnsynt, ?_⟩; rw [deg4_def, hes, hesy, hfs, hfsy]

private lemma deg4_blockCarrier_fin_univ {L : Language.{0, 0}} {m : ℕ} (hm : 1 ≤ m)
    [L.Structure (BlockCarrier (Fin (m + 1)) Set.univ)]
    (hG : IsGoodBlockStruct L (Fin (m + 1)) Set.univ) :
    ¬ IsSemanticallyRigid L (BlockCarrier (Fin (m + 1)) Set.univ) ∧
      ¬ IsSyntacticallyRigid L (BlockCarrier (Fin (m + 1)) Set.univ) ∧
      deg4 L (BlockCarrier (Fin (m + 1)) Set.univ) = ((m : ℕ∞), ⊤, ⊤, ⊤) := by
  obtain ⟨hnsem, hnsynt, hes, hfs, hfsy⟩ := degSem_blockCarrier_fin hm Set.univ hG
  refine ⟨hnsem, hnsynt, ?_⟩
  rw [deg4_def, hes, degExistsSynt_blockCarrier_univ (Fin (m + 1)) hG, hfs, hfsy]

private lemma deg4_blockCarrier_infinite {L : Language.{0, 0}} (β : Type) [Infinite β] (S : Set ℕ)
    [L.Structure (BlockCarrier β S)] (hG : IsGoodBlockStruct L β S) :
    ¬ IsSemanticallyRigid L (BlockCarrier β S) ∧ ¬ IsSyntacticallyRigid L (BlockCarrier β S) ∧
      deg4 L (BlockCarrier β S) = (⊤, ⊤, ⊤, ⊤) := by
  have hes : degExistsSem L (BlockCarrier β S) = ⊤ := by
    rw [degExistsSem_eq, rigidityDeg_eq_top_iff]; intro k hk
    obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .sem k).mp hk
    have hAfin := Set.finite_of_encard_eq_coe hAcard
    have hsub := (hG.sem_iff A).mp ((isRigidOver_sem A).mp hrig)
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
      (hAfin.preimage Sum.inl_injective.injOn).infinite_compl.nontrivial
    exact hne (hsub hb₁ hb₂)
  have hnsem : ¬ IsSemanticallyRigid L (BlockCarrier β S) := fun hs ↦
    ENat.zero_ne_top ((degExistsSem_eq_zero_iff.mpr hs).symm.trans hes)
  exact ⟨hnsem, fun hs ↦ hnsem hs.isSemanticallyRigid, deg4_eq_top_of_existsSem hes⟩

end SharedBlockCarrier

/-! ### 3. Theorem 2.6: Existential Rigidity Spectrum in Countable Unary-Predicate Languages -/

section Theorem2_6

/-- Predicate `DEG^{∃-sem, ∃-synt}_rig`: a pair `(μ, ν)` of extended natural numbers is a valid
existential semantic/syntactic rigidity pair iff `μ ≤ ν`. -/
def RealizableExistsPair (μ ν : ℕ∞) : Prop := μ ≤ ν

theorem realizableExistsPair_def (μ ν : ℕ∞) : RealizableExistsPair μ ν = (μ ≤ ν) := by rfl

@[simp, grind =] theorem realizableExistsPair_iff {μ ν : ℕ∞} :
    RealizableExistsPair μ ν ↔ μ ≤ ν := Iff.rfl

/-- Every structure's `(degExistsSem, degExistsSynt)` pair satisfies `RealizableExistsPair`. -/
theorem degExists_realizableExistsPair {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    RealizableExistsPair (degExistsSem L M) (degExistsSynt L M) :=
  degExistsSem_le_degExistsSynt

/-- Countable pure unary-predicate language with one pure-block predicate `Unit`, block predicates
`i : ℕ`, and singleton predicates `(i, k) : ℕ × ℕ`. -/
@[expose] def unaryRealizeLang : Language.{0, 0} where
  Functions _ := Empty
  Relations | 1 => Unit ⊕ ℕ ⊕ (ℕ × ℕ) | _ => Empty

/-- `unaryRealizeLang` is a language of unary predicates (`IsUnaryPredicate`). -/
theorem isUnaryPredicate_unaryRealizeLang : IsUnaryPredicate unaryRealizeLang := by
  rw [isUnaryPredicate_iff]
  refine ⟨fun _ ↦ inferInstanceAs (IsEmpty Empty), fun n hn ↦ ?_⟩
  rcases n with _ | _ | n
  · exact inferInstanceAs (IsEmpty Empty)
  · exact absurd rfl hn
  · exact inferInstanceAs (IsEmpty Empty)

/-- `unaryRealizeLang` has countably many symbols. -/
theorem countable_symbols_unaryRealizeLang : Countable unaryRealizeLang.Symbols := by
  have : ∀ l, Countable (unaryRealizeLang.Functions l) :=
    fun _ ↦ inferInstanceAs (Countable Empty)
  have : ∀ l, Countable (unaryRealizeLang.Relations l) := fun
    | 0 => inferInstanceAs (Countable Empty)
    | 1 => inferInstanceAs (Countable (Unit ⊕ ℕ ⊕ (ℕ × ℕ)))
    | _ + 2 => inferInstanceAs (Countable Empty)
  exact instCountableSum

private instance instUnaryRealizeStructure (β : Type) (S : Set ℕ) :
    unaryRealizeLang.Structure (BlockCarrier β S) where
  funMap f := Empty.elim f
  RelMap {n} r x := match n, r with
    | 1, Sum.inl () => ∃ b : β, x 0 = Sum.inl b
    | 1, Sum.inr (Sum.inl i) =>
        ∃ t : (ℕ × ℕ) ⊕ ↥S, x 0 = Sum.inr t ∧ Sum.elim Prod.fst Subtype.val t = i
    | 1, Sum.inr (Sum.inr p) => x 0 = Sum.inr (Sum.inl p)

private lemma isSemanticallyRigidOver_unaryRealize_iff {β : Type} {S : Set ℕ}
    (A : Set (BlockCarrier β S)) :
    IsSemanticallyRigidOver unaryRealizeLang (BlockCarrier β S) A ↔
      (Sum.inl ⁻¹' Aᶜ).Subsingleton := by
  rw [isSemanticallyRigidOver_iff_of_isUnaryPredicate isUnaryPredicate_unaryRealizeLang]
  refine ⟨fun hall b₁ hb₁ b₂ hb₂ ↦ Sum.inl.inj (hall (Sum.inl b₁) (Sum.inl b₂) hb₁ hb₂ ?_),
    fun hsub a b ha hb hag ↦ ?_⟩
  · rw [unaryAgree_iff]
    rintro (_ | _ | _)
    · exact ⟨fun _ ↦ ⟨b₂, rfl⟩, fun _ ↦ ⟨b₁, rfl⟩⟩
    · exact ⟨fun ⟨_, h, _⟩ ↦ False.elim (Sum.inl_ne_inr h),
        fun ⟨_, h, _⟩ ↦ False.elim (Sum.inl_ne_inr h)⟩
    · exact ⟨fun h ↦ False.elim (Sum.inl_ne_inr h), fun h ↦ False.elim (Sum.inl_ne_inr h)⟩
  · rw [unaryAgree_iff] at hag
    rcases a with b₁ | (p₁ | s₁)
    · obtain ⟨b₂, hEq⟩ := (hag (Sum.inl () : unaryRealizeLang.Relations 1)).mp ⟨b₁, rfl⟩
      change b = Sum.inl b₂ at hEq; subst hEq; exact congrArg Sum.inl (hsub ha hb)
    · exact ((hag (Sum.inr (Sum.inr p₁) : unaryRealizeLang.Relations 1)).mp rfl).symm
    · obtain ⟨t₂, hEq, ht₂⟩ :=
        (hag (Sum.inr (Sum.inl s₁.1) : unaryRealizeLang.Relations 1)).mp ⟨Sum.inr s₁, rfl, rfl⟩
      change b = Sum.inr t₂ at hEq; subst hEq
      rcases t₂ with p₂ | s₂
      · exact False.elim (Sum.inr_ne_inl (Sum.inr.inj
          ((hag (Sum.inr (Sum.inr p₂) : unaryRealizeLang.Relations 1)).mpr rfl)))
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext ht₂.symm)

private lemma isGoodBlockStruct_unaryRealize (β : Type) (S : Set ℕ) :
    IsGoodBlockStruct unaryRealizeLang β S where
  sem_iff := isSemanticallyRigidOver_unaryRealize_iff
  synt_iff {A} hA := by
    classical
    refine ⟨fun hsynt ↦ ⟨(isSemanticallyRigidOver_unaryRealize_iff A).mp
        hsynt.isSemanticallyRigidOver, ?_⟩, fun ⟨hsubB, hsubU⟩ ↦ ?_⟩
    · rintro _ hs; obtain ⟨s, rfl⟩ := hs; by_contra hsA
      rw [isSyntacticallyRigidOver_iff] at hsynt
      refine not_mem_dcl_of_forall_sublang_aut (L := unaryRealizeLang) (A := A)
        (u₀ := Sum.inr (Sum.inr s)) (fun F R _ hR ↦ ?_) (hsynt.symm ▸ Set.mem_univ _)
      have h1 : {k : ℕ | (⟨1, Sum.inr (Sum.inr (s.1, k))⟩ : Σ m, unaryRealizeLang.Relations m) ∈
          R}.Finite :=
        hR.preimage fun _ _ _ _ h ↦
          (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)))).2
      have h2 : {k : ℕ | (Sum.inr (Sum.inl (s.1, k)) : BlockCarrier β S) ∈ A}.Finite :=
        hA.preimage fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
      obtain ⟨k₀, hk₀⟩ := (h1.union h2).infinite_compl.nonempty
      have hk₀R : (⟨1, Sum.inr (Sum.inr (s.1, k₀))⟩ : Σ m, unaryRealizeLang.Relations m) ∉ R :=
        fun h ↦ hk₀ (Or.inl h)
      have hk₀A : (Sum.inr (Sum.inl (s.1, k₀)) : BlockCarrier β S) ∉ A :=
        fun h ↦ hk₀ (Or.inr h)
      let _ : (symbSublang F R).Structure (BlockCarrier β S) := (symbSublangIncl F R).reduct _
      let _ : (symbSublangIncl F R).IsExpansionOn (BlockCarrier β S) :=
        (symbSublangIncl F R).isExpansionOn_reduct _
      let u₀ : BlockCarrier β S := Sum.inr (Sum.inr s)
      let v₀ : BlockCarrier β S := Sum.inr (Sum.inl (s.1, k₀))
      have hrel_uv : ∀ r : (symbSublang F R).Relations 1,
          @Structure.RelMap unaryRealizeLang (BlockCarrier β S) _ 1 r.1 ![v₀] ↔
            @Structure.RelMap unaryRealizeLang (BlockCarrier β S) _ 1 r.1 ![u₀] := fun r ↦ by
        rcases r1 : r.1 with _ | i | p
        · exact ⟨fun ⟨_, h⟩ ↦ False.elim (Sum.inl_ne_inr h.symm),
            fun ⟨_, h⟩ ↦ False.elim (Sum.inl_ne_inr h.symm)⟩
        · refine ⟨fun ⟨t, ht, hi⟩ ↦ ⟨Sum.inr s, rfl, ?_⟩,
            fun ⟨t, ht, hi⟩ ↦ ⟨Sum.inl (s.1, k₀), rfl, ?_⟩⟩
          · cases Sum.inr.inj ht; exact hi
          · cases Sum.inr.inj ht; exact hi
        · refine ⟨fun hp ↦ False.elim (hk₀R ?_),
            fun hp ↦ False.elim (Sum.inl_ne_inr (Sum.inr.inj hp).symm)⟩
          have hp' : p = (s.1, k₀) := Sum.inl.inj (Sum.inr.inj hp.symm)
          exact hp' ▸ r1 ▸ r.2
      let sw : BlockCarrier β S ≃[symbSublang F R] BlockCarrier β S :=
        { toEquiv := _root_.Equiv.swap u₀ v₀
          map_fun' := fun {_} f _ ↦ Empty.elim f.1
          map_rel' := fun {m} r u ↦ by
            rcases m with _ | _ | m
            · exact Empty.elim r.1
            · rw [_root_.Equiv.toFun_as_coe, ← (symbSublangIncl F R).map_onRelation,
                ← (symbSublangIncl F R).map_onRelation, symbSublangIncl_onRelation]
              have hu : ∀ w : Fin 1 → BlockCarrier β S, w = ![w 0] := fun w ↦
                funext fun idx ↦ by simp [Subsingleton.elim idx 0]
              nth_rw 1 [hu (_root_.Equiv.swap u₀ v₀ ∘ u)]; nth_rw 2 [hu u]
              rw [Function.comp_apply]
              by_cases hzu : u 0 = u₀
              · rw [hzu, _root_.Equiv.swap_apply_left]; exact hrel_uv r
              · by_cases hzv : u 0 = v₀
                · rw [hzv, _root_.Equiv.swap_apply_right]; exact (hrel_uv r).symm
                · rw [_root_.Equiv.swap_apply_of_ne_of_ne hzu hzv]
            · exact Empty.elim r.1 }
      exact ⟨v₀, sw, fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h), _root_.Equiv.swap_apply_left u₀ v₀,
        fun a ha ↦ _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; exact hsA ha)
          (fun h ↦ by subst h; exact hk₀A ha)⟩
    · rw [isSyntacticallyRigidOver_iff]
      refine Set.eq_univ_of_forall fun x ↦ ?_
      by_cases hxA : x ∈ A
      · exact (unaryRealizeLang.dcl _).le_closure A hxA
      · rcases x with b | (p | s)
        · have hDβ : (∅ : Set (BlockCarrier β S)).Definable₁ unaryRealizeLang
              (Set.range (Sum.inl : β → BlockCarrier β S)) := by
            let rβ : unaryRealizeLang.Relations 1 := Sum.inl ()
            have heq : Set.range (Sum.inl : β → BlockCarrier β S) =
                unarySignedLiteral (BlockCarrier β S) rβ true := by
              ext z; rw [Set.mem_range, mem_unarySignedLiteral_true]
              exact ⟨fun ⟨b', h⟩ ↦ ⟨b', h.symm⟩, fun ⟨b', h⟩ ↦ ⟨b', h.symm⟩⟩
            exact heq ▸ definable₁_unarySignedLiteral rβ true
          exact mem_dcl_inl_of_subsingleton hA hsubB hDβ hxA
        · refine (unaryRealizeLang.dcl _).monotone (Set.empty_subset A) (mem_dcl_iff.mpr ?_)
          let rp : unaryRealizeLang.Relations 1 := Sum.inr (Sum.inr p)
          have heq : ({Sum.inr (Sum.inl p)} : Set (BlockCarrier β S)) =
              unarySignedLiteral (BlockCarrier β S) rp true := by
            ext z; rw [Set.mem_singleton_iff, mem_unarySignedLiteral_true]; rfl
          exact heq ▸ definable₁_unarySignedLiteral rp true
        · exact False.elim (hxA (hsubU ⟨s, rfl⟩))

/-- Every pair `(μ, ν) : ℕ∞ × ℕ∞` with `μ ≤ ν` is realized as
`(degExistsSem L M, degExistsSynt L M)` by a nonempty structure `M` in a countable language `L` of
unary predicates (`IsUnaryPredicate L`). -/
theorem exist_sem_synt (μ ν : ℕ∞) (h : μ ≤ ν) :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      IsUnaryPredicate L ∧ Countable L.Symbols ∧
        degExistsSem L M = μ ∧ degExistsSynt L M = ν := by
  have mkWitness : ∀ (β : Type) (S : Set ℕ) (ρ σ : ℕ∞),
      deg4 unaryRealizeLang (BlockCarrier β S) = (μ, ν, ρ, σ) →
      ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
        IsUnaryPredicate L ∧ Countable L.Symbols ∧
          degExistsSem L M = μ ∧ degExistsSynt L M = ν := fun β S _ _ h4 ↦ by
    rw [deg4_def] at h4
    exact ⟨unaryRealizeLang, BlockCarrier β S, inferInstance, inferInstance,
      isUnaryPredicate_unaryRealizeLang, countable_symbols_unaryRealizeLang,
      (Prod.mk.inj h4).1, (Prod.mk.inj (Prod.mk.inj h4).2).1⟩
  by_cases hμ : μ = ⊤
  · have hν : ν = ⊤ := top_unique (hμ ▸ h)
    subst hμ hν
    exact mkWitness ℕ ∅ ⊤ ⊤
      (deg4_blockCarrier_infinite ℕ ∅ (isGoodBlockStruct_unaryRealize _ _)).2.2
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hμ
    rcases m with _ | m'
    · by_cases hν : ν = ⊤
      · subst hν; exact mkWitness Empty Set.univ 0 ⊤
          (deg4_blockCarrier_empty_univ (isGoodBlockStruct_unaryRealize _ _)).2.2
      · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hν
        rcases n with _ | n'
        · exact mkWitness Empty ∅ 0 0
            (deg4_blockCarrier_empty_empty (isGoodBlockStruct_unaryRealize _ _)).2.2
        · exact mkWitness Empty (Finset.range (n' + 1)) 0 ⊤
            (deg4_blockCarrier_empty_range (Nat.succ_pos n')
              (isGoodBlockStruct_unaryRealize _ _)).2.2
    · have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
      by_cases hν : ν = ⊤
      · subst hν; exact mkWitness (Fin (m' + 2)) Set.univ ⊤ ⊤
          (deg4_blockCarrier_fin_univ hm (isGoodBlockStruct_unaryRealize _ _)).2.2
      · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hν
        have hmn : m' + 1 ≤ n := Nat.cast_le.mp h
        have h4 := (deg4_blockCarrier_fin_range hm (n - (m' + 1))
          (isGoodBlockStruct_unaryRealize _ _)).2.2
        rw [(by omega : (m' + 1) + (n - (m' + 1)) = n)] at h4
        exact mkWitness (Fin (m' + 2)) (Finset.range (n - (m' + 1))) ⊤ ⊤ h4

/-- Complete characterization of `RealizableExistsPair`: `μ ≤ ν` iff `(μ, ν)` is realized as
`(degExistsSem L M, degExistsSynt L M)` in a countable unary-predicate language. -/
theorem realizableExistsPair_iff_exists (μ ν : ℕ∞) :
    RealizableExistsPair μ ν ↔
      ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
        IsUnaryPredicate L ∧ Countable L.Symbols ∧
          degExistsSem L M = μ ∧ degExistsSynt L M = ν :=
  ⟨fun h ↦ exist_sem_synt μ ν (realizableExistsPair_iff.mp h),
    fun ⟨_, _, _, _, _, _, hμ, hν⟩ ↦ hμ ▸ hν ▸ degExists_realizableExistsPair⟩

end Theorem2_6

/-! ### 4. Example 2.9 (Part 3): Algebraic Realization of Unary-Predicate Tetrads -/

section AlgebraicRealization

/-- Predicate characterizing the four families of rigidity tetrads `deg4` classified for
unary-predicate structures. -/
def IsUnaryPredicateTetrad (t : ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞) : Prop :=
  t = (0, 0, 0, 0) ∨
    (∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ t = ((m : ℕ∞), (m : ℕ∞), (n : ℕ∞), (n : ℕ∞))) ∨
    (∃ ν : ℕ∞, 1 ≤ ν ∧ t = (0, ν, 0, ⊤)) ∨
    (∃ μ ν : ℕ∞, 1 ≤ μ ∧ μ ≤ ν ∧ t = (μ, ν, ⊤, ⊤))

theorem isUnaryPredicateTetrad_def (t : ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞) :
    IsUnaryPredicateTetrad t =
      (t = (0, 0, 0, 0) ∨
        (∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ t = ((m : ℕ∞), (m : ℕ∞), (n : ℕ∞), (n : ℕ∞))) ∨
        (∃ ν : ℕ∞, 1 ≤ ν ∧ t = (0, ν, 0, ⊤)) ∨
        (∃ μ ν : ℕ∞, 1 ≤ μ ∧ μ ≤ ν ∧ t = (μ, ν, ⊤, ⊤))) := by rfl

@[grind =] theorem isUnaryPredicateTetrad_iff {t : ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞} :
    IsUnaryPredicateTetrad t ↔
      t = (0, 0, 0, 0) ∨
        (∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ t = ((m : ℕ∞), (m : ℕ∞), (n : ℕ∞), (n : ℕ∞))) ∨
        (∃ ν : ℕ∞, 1 ≤ ν ∧ t = (0, ν, 0, ⊤)) ∨
        (∃ μ ν : ℕ∞, 1 ≤ μ ∧ μ ≤ ν ∧ t = (μ, ν, ⊤, ⊤)) := Iff.rfl

/-- For every structure `M` over a language `L` satisfying `IsUnaryPredicate L`, `deg4 L M`
satisfies `IsUnaryPredicateTetrad`. -/
theorem isUnaryPredicateTetrad_deg4 {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hL : IsUnaryPredicate L) : IsUnaryPredicateTetrad (deg4 L M) := by
  rcases cor_sem_synt1 (L := L) (M := M) hL with
    ⟨h, _, _⟩ | ⟨m, n, _, _, hm, hmn, _, _, h, _⟩ | ⟨ν, _, _, _, hν, h⟩ |
    ⟨μ, ν, _, _, _, hμ, hμν, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨m, n, hm, hmn, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ν, hν, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨μ, ν, hμ, hμν, h⟩))

/-- Finite algebraic language with `k` constant symbols and no positive-arity function or relation
symbols. -/
@[expose] def finConstLang (k : ℕ) : Language.{0, 0} where
  Functions | 0 => Fin k | _ + 1 => Empty
  Relations _ := Empty

/-- `finConstLang k` is an algebraic language (`L.IsAlgebraic`). -/
theorem isAlgebraic_finConstLang (k : ℕ) : (finConstLang k).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- `finConstLang k` has countably many symbols. -/
theorem countable_symbols_finConstLang (k : ℕ) : Countable (finConstLang k).Symbols := by
  have : ∀ l, Countable ((finConstLang k).Functions l) := fun
    | 0 => inferInstanceAs (Countable (Fin k)) | _ + 1 => inferInstanceAs (Countable Empty)
  have : ∀ l, Countable ((finConstLang k).Relations l) :=
    fun _ ↦ inferInstanceAs (Countable Empty)
  exact instCountableSum

/-- Countable algebraic language with constants `(i, k) : ℕ × ℕ` and unary indicator operations
indexed by `Option ℕ`. -/
@[expose] def algRealizeLang : Language.{0, 0} where
  Functions | 0 => ℕ × ℕ | 1 => Option ℕ | _ + 2 => Empty
  Relations _ := Empty

/-- `algRealizeLang` is an algebraic language (`L.IsAlgebraic`). -/
theorem isAlgebraic_algRealizeLang : algRealizeLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- `algRealizeLang` has countably many symbols. -/
theorem countable_symbols_algRealizeLang : Countable algRealizeLang.Symbols := by
  have : ∀ l, Countable (algRealizeLang.Functions l) := fun
    | 0 => inferInstanceAs (Countable (ℕ × ℕ)) | 1 => inferInstanceAs (Countable (Option ℕ))
    | _ + 2 => inferInstanceAs (Countable Empty)
  have : ∀ l, Countable (algRealizeLang.Relations l) := fun _ ↦ inferInstanceAs (Countable Empty)
  exact instCountableSum

private def algUnaryOp {β : Type} {S : Set ℕ} (r : Option ℕ) (z : BlockCarrier β S) :
    BlockCarrier β S :=
  match r, z with
  | none, Sum.inl _ => Sum.inr (Sum.inl (0, 0))
  | none, Sum.inr _ => Sum.inr (Sum.inl (1, 0))
  | some _, Sum.inl _ => Sum.inr (Sum.inl (1, 0))
  | some i, Sum.inr t =>
      if Sum.elim Prod.fst Subtype.val t = i then Sum.inr (Sum.inl (0, 0))
      else Sum.inr (Sum.inl (1, 0))

private instance instAlgRealizeStructure (β : Type) (S : Set ℕ) :
    algRealizeLang.Structure (BlockCarrier β S) where
  funMap {n} f x := match n, f with
    | 0, p => Sum.inr (Sum.inl p)
    | 1, r => algUnaryOp r (x 0)
  RelMap r := Empty.elim r

private lemma isSemanticallyRigidOver_algRealize_iff {β : Type} {S : Set ℕ}
    (A : Set (BlockCarrier β S)) :
    IsSemanticallyRigidOver algRealizeLang (BlockCarrier β S) A ↔
      (Sum.inl ⁻¹' Aᶜ).Subsingleton := by
  classical
  rw [isSemanticallyRigidOver_iff]
  refine ⟨fun hrig b₁ hb₁ b₂ hb₂ ↦ ?_, fun hsub g hg x ↦ ?_⟩
  · let sw : BlockCarrier β S ≃[algRealizeLang] BlockCarrier β S :=
      { toEquiv := _root_.Equiv.swap (Sum.inl b₁) (Sum.inl b₂)
        map_fun' := fun {m} f u ↦ match m, f with
          | 0, _ => _root_.Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
          | 1, r => by
            change _root_.Equiv.swap (Sum.inl b₁) (Sum.inl b₂) (algUnaryOp r (u 0)) =
              algUnaryOp r (_root_.Equiv.swap (Sum.inl b₁) (Sum.inl b₂) (u 0))
            have hfix_out : ∀ p : ℕ × ℕ,
                _root_.Equiv.swap (Sum.inl b₁ : BlockCarrier β S) (Sum.inl b₂)
                  (Sum.inr (Sum.inl p)) = Sum.inr (Sum.inl p) :=
              fun _ ↦ _root_.Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
            have hlhs : _root_.Equiv.swap (Sum.inl b₁) (Sum.inl b₂) (algUnaryOp r (u 0)) =
                algUnaryOp r (u 0) := by
              rcases r with _ | i <;> rcases u 0 with _ | t <;> simp only [algUnaryOp]
              · exact hfix_out (0, 0)
              · exact hfix_out (1, 0)
              · exact hfix_out (1, 0)
              · split_ifs <;> [exact hfix_out (0, 0); exact hfix_out (1, 0)]
            rw [hlhs]; rcases u 0 with b | _
            · by_cases hb1 : b = b₁
              · rw [hb1, _root_.Equiv.swap_apply_left]; cases r <;> rfl
              · by_cases hb2 : b = b₂
                · rw [hb2, _root_.Equiv.swap_apply_right]; cases r <;> rfl
                · rw [_root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ hb1 (Sum.inl.inj h))
                    (fun h ↦ hb2 (Sum.inl.inj h))]
            · rw [_root_.Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
        map_rel' := fun {_} r _ ↦ Empty.elim r }
    have hsw : _root_.Equiv.swap (Sum.inl b₁ : BlockCarrier β S) (Sum.inl b₂) (Sum.inl b₁) =
        Sum.inl b₁ := hrig sw (fun z hz ↦ _root_.Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hb₁ (h ▸ hz)) (fun h ↦ hb₂ (h ▸ hz))) (Sum.inl b₁)
    rw [_root_.Equiv.swap_apply_left] at hsw; exact Sum.inl.inj hsw.symm
  · have hconst : ∀ p : ℕ × ℕ, g (Sum.inr (Sum.inl p)) = Sum.inr (Sum.inl p) :=
      fun p ↦ g.map_constants (p : algRealizeLang.Constants)
    have hunary : ∀ (r : Option ℕ) (z : BlockCarrier β S),
        g (algUnaryOp r z) = algUnaryOp r (g z) :=
      fun r z ↦ @Equiv.map_fun algRealizeLang _ _ _ _ g 1 r ![z]
    by_cases hxA : x ∈ A
    · exact hg x hxA
    · rcases x with b | (p | s)
      · have hnone : Sum.inr (Sum.inl (0, 0)) = algUnaryOp none (g (Sum.inl b)) :=
          (hconst (0, 0)).symm.trans (hunary none (Sum.inl b))
        rcases hgx : g (Sum.inl b) with b' | _
        · have hgxA : Sum.inl b' ∉ A := fun hmem ↦
            hxA ((g.injective ((hg _ hmem).trans hgx.symm)) ▸ hmem)
          exact congrArg Sum.inl (hsub hgxA hxA)
        · rw [hgx] at hnone; simp [algUnaryOp] at hnone
      · exact hconst p
      · have hsome : Sum.inr (Sum.inl (0, 0)) = algUnaryOp (some s.1) (g (Sum.inr (Sum.inr s))) :=
          (hconst (0, 0)).symm.trans (by
            simpa [algUnaryOp] using hunary (some s.1) (Sum.inr (Sum.inr s)))
        rcases hgx : g (Sum.inr (Sum.inr s)) with b' | (p' | s')
        · rw [hgx] at hsome; simp [algUnaryOp] at hsome
        · exact False.elim (Sum.inr_ne_inl (Sum.inr.inj
            (g.injective (hgx.trans (hconst p').symm))))
        · rw [hgx] at hsome
          by_cases hs' : s'.1 = s.1
          · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hs')
          · simp [algUnaryOp, hs'] at hsome

private lemma isGoodBlockStruct_algRealize (β : Type) (S : Set ℕ) :
    IsGoodBlockStruct algRealizeLang β S where
  sem_iff := isSemanticallyRigidOver_algRealize_iff
  synt_iff {A} hA := by
    classical
    refine ⟨fun hsynt ↦ ⟨(isSemanticallyRigidOver_algRealize_iff A).mp
        hsynt.isSemanticallyRigidOver, ?_⟩, fun ⟨hsubB, hsubU⟩ ↦ ?_⟩
    · rintro _ hs; obtain ⟨s, rfl⟩ := hs; by_contra hsA
      rw [isSyntacticallyRigidOver_iff] at hsynt
      refine not_mem_dcl_of_forall_sublang_aut (L := algRealizeLang) (A := A)
        (u₀ := Sum.inr (Sum.inr s)) (fun F R hF _ ↦ ?_) (hsynt.symm ▸ Set.mem_univ _)
      have h1 : {k : ℕ | (⟨0, (s.1, k)⟩ : Σ m, algRealizeLang.Functions m) ∈ F}.Finite :=
        hF.preimage fun _ _ _ _ h ↦ (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
      have h2 : {k : ℕ | (Sum.inr (Sum.inl (s.1, k)) : BlockCarrier β S) ∈ A}.Finite :=
        hA.preimage fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
      obtain ⟨k₀, hk₀⟩ := ((Set.finite_singleton 0).union (h1.union h2)).infinite_compl.nonempty
      have hk₀0 : k₀ ≠ 0 := fun h ↦ hk₀ (Or.inl h)
      have hk₀F : (⟨0, (s.1, k₀)⟩ : Σ m, algRealizeLang.Functions m) ∉ F :=
        fun h ↦ hk₀ (Or.inr (Or.inl h))
      have hk₀A : (Sum.inr (Sum.inl (s.1, k₀)) : BlockCarrier β S) ∉ A :=
        fun h ↦ hk₀ (Or.inr (Or.inr h))
      let _ : (symbSublang F R).Structure (BlockCarrier β S) := (symbSublangIncl F R).reduct _
      let _ : (symbSublangIncl F R).IsExpansionOn (BlockCarrier β S) :=
        (symbSublangIncl F R).isExpansionOn_reduct _
      let u₀ : BlockCarrier β S := Sum.inr (Sum.inr s)
      let v₀ : BlockCarrier β S := Sum.inr (Sum.inl (s.1, k₀))
      let sw : BlockCarrier β S ≃[symbSublang F R] BlockCarrier β S :=
        { toEquiv := _root_.Equiv.swap u₀ v₀
          map_fun' := fun {m} f u ↦ by
            rcases m with _ | _ | m
            · rw [_root_.Equiv.toFun_as_coe, ← (symbSublangIncl F R).map_onFunction,
                ← (symbSublangIncl F R).map_onFunction, symbSublangIncl_onFunction]
              exact _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h))
                fun h ↦ hk₀F (Sum.inl.inj (Sum.inr.inj h) ▸ f.2)
            · rw [_root_.Equiv.toFun_as_coe, ← (symbSublangIncl F R).map_onFunction,
                ← (symbSublangIncl F R).map_onFunction, symbSublangIncl_onFunction]
              change _root_.Equiv.swap u₀ v₀ (algUnaryOp f.1 (u 0)) =
                algUnaryOp f.1 (_root_.Equiv.swap u₀ v₀ (u 0))
              have hfix_c : ∀ j : ℕ, _root_.Equiv.swap u₀ v₀ (Sum.inr (Sum.inl (j, 0))) =
                  Sum.inr (Sum.inl (j, 0)) := fun j ↦
                _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h))
                  (fun h ↦ hk₀0 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2.symm)
              have hlhs : _root_.Equiv.swap u₀ v₀ (algUnaryOp f.1 (u 0)) =
                  algUnaryOp f.1 (u 0) := by
                rcases f.1 with _ | i <;> rcases u 0 with _ | t <;> simp only [algUnaryOp]
                · exact hfix_c 0
                · exact hfix_c 1
                · exact hfix_c 1
                · split_ifs <;> [exact hfix_c 0; exact hfix_c 1]
              rw [hlhs]
              by_cases hzu : u 0 = u₀
              · rw [hzu, _root_.Equiv.swap_apply_left]; rcases f.1 with _ | i <;> rfl
              · by_cases hzv : u 0 = v₀
                · rw [hzv, _root_.Equiv.swap_apply_right]; rcases f.1 with _ | i <;> rfl
                · rw [_root_.Equiv.swap_apply_of_ne_of_ne hzu hzv]
            · exact Empty.elim f.1
          map_rel' := fun {_} r _ ↦ Empty.elim r.1 }
      exact ⟨v₀, sw, fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h), _root_.Equiv.swap_apply_left u₀ v₀,
        fun a ha ↦ _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; exact hsA ha)
          (fun h ↦ by subst h; exact hk₀A ha)⟩
    · rw [isSyntacticallyRigidOver_iff]
      refine Set.eq_univ_of_forall fun x ↦ ?_
      by_cases hxA : x ∈ A
      · exact (algRealizeLang.dcl _).le_closure A hxA
      · rcases x with b | (p | s)
        · have hDβ : (∅ : Set (BlockCarrier β S)).Definable₁ algRealizeLang
              (Set.range (Sum.inl : β → BlockCarrier β S)) := by
            rw [Set.Definable₁, Set.empty_definable_iff]
            let t₁ : algRealizeLang.Term (Fin 1) :=
              Term.func (l := 1) (none : Option ℕ) ![Term.var 0]
            let c₀ : algRealizeLang.Constants := (0, 0)
            refine ⟨t₁.equal c₀.term, Set.ext fun v ↦ ?_⟩
            change v 0 ∈ Set.range Sum.inl ↔ algUnaryOp none (v 0) = Sum.inr (Sum.inl (0, 0))
            rcases v 0 with b' | t' <;> simp [algUnaryOp]
          exact mem_dcl_inl_of_subsingleton hA hsubB hDβ hxA
        · refine (algRealizeLang.dcl _).monotone (Set.empty_subset A)
            (mem_dcl_iff.mpr (Set.empty_definable_iff.mpr ?_))
          let cp : algRealizeLang.Constants := p
          exact ⟨(Term.var 0).equal cp.term, Set.ext fun _ ↦ by simp; rfl⟩
        · exact False.elim (hxA (hsubU ⟨s, rfl⟩))

/-- Algebraic realization of Case 1: `(0, 0, 0, 0)` on `Unit` over `Language.empty`. -/
theorem algebraic_realization_case1 :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      L.IsAlgebraic ∧ Countable L.Symbols ∧ IsSemanticallyRigid L M ∧
        IsSyntacticallyRigid L M ∧ deg4 L M = (0, 0, 0, 0) := by
  let _ : Language.empty.Structure Unit := Language.emptyStructure
  have hsynt : IsSyntacticallyRigid Language.empty Unit := by
    rw [isSyntacticallyRigid_iff_dcl_empty]
    refine Set.eq_univ_of_forall fun u ↦ mem_dcl_iff.mpr ?_
    have hu : ({u} : Set Unit) = Set.univ := Set.eq_univ_of_forall fun v ↦ Subsingleton.elim v u
    rw [Set.Definable₁, hu]; exact Set.definable_univ
  have hcnt : Countable Language.empty.Symbols := by
    have : ∀ l, Countable (Language.empty.Functions l) := fun _ ↦ inferInstance
    have : ∀ l, Countable (Language.empty.Relations l) := fun _ ↦ inferInstance
    exact instCountableSum
  exact ⟨Language.empty, Unit, inferInstance, inferInstance, inferInstance, hcnt,
    hsynt.isSemanticallyRigid, hsynt, deg4_eq_zero_of_synt hsynt⟩

/-- Algebraic realization of Case 2 (`1 ≤ m ≤ n`): `(m, m, n, n)` on `Fin (n + 1)` over
`finConstLang (n - m)`. -/
theorem algebraic_realization_case2 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      L.IsAlgebraic ∧ Countable L.Symbols ∧ Finite M ∧ Nat.card M = n + 1 ∧
        ¬ IsSemanticallyRigid L M ∧ ¬ IsSyntacticallyRigid L M ∧
        deg4 L M = ((m : ℕ∞), (m : ℕ∞), (n : ℕ∞), (n : ℕ∞)) ∧
        ∃ A : Set M, A.encard = m ∧ L.dcl M A = Set.univ := by
  let L := finConstLang (n - m)
  let instS : L.Structure (Fin (n + 1)) :=
    { funMap := fun {k} f _ ↦ match k, f with | 0, c => ⟨c.1, by omega⟩
      RelMap := fun r ↦ Empty.elim r }
  let U : Set (Fin (n + 1)) := {x : Fin (n + 1) | n - m ≤ x.1}
  have hsem_iff : ∀ A : Set (Fin (n + 1)),
      IsSemanticallyRigidOver L (Fin (n + 1)) A ↔ (U \ A).Subsingleton := by
    intro A; rw [isSemanticallyRigidOver_iff]
    refine ⟨fun hrig a ha b hb ↦ ?_, fun hsub g hg x ↦ ?_⟩
    · let sw : Fin (n + 1) ≃[L] Fin (n + 1) :=
        { toEquiv := _root_.Equiv.swap a b
          map_fun' := fun {k} f _ ↦ match k, f with
            | 0, c => _root_.Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ by
                  have ha' : n - m ≤ a.1 := ha.1; have hc := c.2
                  have hv : c.1 = a.1 := congrArg Fin.val h; omega)
                (fun h ↦ by
                  have hb' : n - m ≤ b.1 := hb.1; have hc := c.2
                  have hv : c.1 = b.1 := congrArg Fin.val h; omega)
          map_rel' := fun {_} r _ ↦ Empty.elim r }
      have hsw : _root_.Equiv.swap a b a = a := hrig sw (fun z hz ↦
        _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha.2 (h ▸ hz)) (fun h ↦ hb.2 (h ▸ hz))) a
      rwa [_root_.Equiv.swap_apply_left, eq_comm] at hsw
    · by_cases hxA : x ∈ A
      · exact hg x hxA
      · by_cases hxU : x ∈ U
        · have hgxA : g x ∉ A := fun hmem ↦ hxA (g.injective (hg (g x) hmem) ▸ hmem)
          have hgxU : g x ∈ U := by
            change n - m ≤ (g x).1; by_contra! hlt
            have hc : g ⟨(g x).1, by omega⟩ = ⟨(g x).1, by omega⟩ :=
              g.map_constants (⟨(g x).1, hlt⟩ : L.Constants)
            have hx_eq : x = ⟨(g x).1, by omega⟩ := g.injective (hc.trans (by ext; rfl)).symm
            have hxU' : n - m ≤ x.1 := hxU
            have hv : x.1 = (g x).1 := congrArg Fin.val hx_eq; omega
          exact hsub ⟨hgxU, hgxA⟩ ⟨hxU, hxA⟩
        · have hlt : x.1 < n - m := not_le.mp hxU
          exact g.map_constants (⟨x.1, hlt⟩ : L.Constants)
  let embU : Fin (m + 1) → Fin (n + 1) := fun j ↦ ⟨n - m + j.1, by omega⟩
  have hembU : Function.Injective embU := fun _ _ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [embU] at hv; omega)
  let embA : Fin m → Fin (n + 1) := fun j ↦ embU ⟨j.1, by omega⟩
  have hembA : Function.Injective embA := fun _ _ h ↦ Fin.ext (Fin.mk.inj (hembU h))
  let A₀ : Set (Fin (n + 1)) := Set.range embA
  have hA₀card : A₀.encard = m := encard_range_fin hembA
  have hA₀rig : IsSemanticallyRigidOver L (Fin (n + 1)) A₀ := by
    rw [hsem_iff]; intro a ⟨haU, haA⟩ b ⟨hbU, hbA⟩
    have ha' : n - m ≤ a.1 := haU; have ha2 := a.2
    have hb' : n - m ≤ b.1 := hbU; have hb2 := b.2
    have hja : embU ⟨a.1 - (n - m), by omega⟩ = a := Fin.ext (by dsimp [embU]; omega)
    have hjb : embU ⟨b.1 - (n - m), by omega⟩ = b := Fin.ext (by dsimp [embU]; omega)
    exact hja ▸ hjb ▸ congrArg embU
      (eq_of_notMem_initial_range (hja.symm ▸ haA) (hjb.symm ▸ hbA))
  have hes : degExistsSem L (Fin (n + 1)) = m := by
    rw [degExistsSem_eq, rigidityDeg_eq_nat_iff]
    refine ⟨(isNRigid_existsQ .sem m).mpr ⟨A₀, hA₀card, (isRigidOver_sem A₀).mpr hA₀rig⟩,
      fun k hk hnr ↦ ?_⟩
    obtain ⟨A, hAcard, hrig⟩ := (isNRigid_existsQ .sem k).mp hnr
    have hsub := (hsem_iff A).mp ((isRigidOver_sem A).mp hrig)
    obtain ⟨j₁, j₂, hj₁, hj₂, hjne⟩ := exists_pair_compl_of_encard_lt hk hembU hAcard
    exact hjne (hembU (hsub ⟨by change n - m ≤ n - m + j₁.1; omega, hj₁⟩
      ⟨by change n - m ≤ n - m + j₂.1; omega, hj₂⟩))
  have hesy : degExistsSynt L (Fin (n + 1)) = m := by
    rw [degExistsSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degExistsSem_eq, hes]
  have hnsem : ¬ IsSemanticallyRigid L (Fin (n + 1)) := fun hs ↦ by
    have : m = 0 := Nat.cast_eq_zero.mp (hes.symm.trans (degExistsSem_eq_zero_iff.mpr hs)); omega
  have hcard : Nat.card (Fin (n + 1)) = n + 1 := Nat.card_fin (n + 1)
  have hfs : degForallSem L (Fin (n + 1)) = n := by
    refine le_antisymm ?_ ?_
    · simpa [degForallSem_eq, hcard] using
        rigidityDeg_le_card_sub_one (L := L) (M := Fin (n + 1)) .forallQ .sem
    · rw [degForallSem_eq, rigidityDeg_def, le_sInf_iff]; rintro _ ⟨k, hk, rfl⟩
      by_contra! hlt; have hkn : k < n := Nat.cast_lt.mp hlt
      let a : Fin (n + 1) := ⟨n - 1, by omega⟩
      let b : Fin (n + 1) := ⟨n, by omega⟩
      have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
      have hcompl_card : (({a, b} : Set (Fin (n + 1)))ᶜ).encard = ((n - 1 : ℕ) : ℕ∞) := by
        have hsum : ({a, b} : Set (Fin (n + 1))).encard +
            (({a, b} : Set (Fin (n + 1)))ᶜ).encard = ((n + 1 : ℕ) : ℕ∞) := by
          simpa [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
            Set.encard_add_encard_compl ({a, b} : Set (Fin (n + 1)))
        rw [Set.encard_pair hab] at hsum
        obtain ⟨c, hc⟩ := (Set.toFinite ({a, b} : Set (Fin (n + 1)))ᶜ).exists_encard_eq_coe
        rw [hc] at hsum ⊢; have : 2 + c = n + 1 := Nat.cast_inj.mp hsum
        exact congrArg Nat.cast (by omega : c = n - 1)
      obtain ⟨A, hAsub, hAcard⟩ := Set.exists_subset_encard_eq
        (by rw [hcompl_card]; exact Nat.cast_le.mpr (by omega) : (k : ℕ∞) ≤ _)
      have hsub := (hsem_iff A).mp ((isRigidOver_sem A).mp
        ((isNRigid_forallQ .sem k).mp hk A hAcard))
      exact hab (hsub ⟨by change n - m ≤ n - 1; omega, fun h ↦ hAsub h (Set.mem_insert a {b})⟩
        ⟨by change n - m ≤ n; omega, fun h ↦ hAsub h (Set.mem_insert_of_mem a rfl)⟩)
  have hfsy : degForallSynt L (Fin (n + 1)) = n := by
    rw [degForallSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degForallSem_eq, hfs]
  refine ⟨L, Fin (n + 1), inferInstance, instS, isAlgebraic_finConstLang _,
    countable_symbols_finConstLang _, inferInstance, hcard, hnsem,
    fun hs ↦ hnsem hs.isSemanticallyRigid, ?_, A₀, hA₀card,
    isSyntacticallyRigidOver_iff.mp
      ((isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite A₀).mp hA₀rig)⟩
  rw [deg4_def, hes, hesy, hfs, hfsy]

/-- Algebraic realization of Case 3 (`1 ≤ ν ≤ ⊤`): `(0, ν, 0, ⊤)` on an infinite structure over
`algRealizeLang`. -/
theorem algebraic_realization_case3 {ν : ℕ∞} (hν : 1 ≤ ν) :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      L.IsAlgebraic ∧ Countable L.Symbols ∧ Infinite M ∧ IsSemanticallyRigid L M ∧
        ¬ IsSyntacticallyRigid L M ∧ deg4 L M = (0, ν, 0, ⊤) := by
  by_cases htop : ν = ⊤
  · subst htop
    obtain ⟨hsem, hnsynt, hdeg⟩ := deg4_blockCarrier_empty_univ (isGoodBlockStruct_algRealize _ _)
    exact ⟨algRealizeLang, BlockCarrier Empty Set.univ, inferInstance, inferInstance,
      isAlgebraic_algRealizeLang, countable_symbols_algRealizeLang, inferInstance, hsem, hnsynt,
      hdeg⟩
  · obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨hsem, hnsynt, hdeg⟩ := deg4_blockCarrier_empty_range (Nat.cast_le.mp hν)
      (isGoodBlockStruct_algRealize _ _)
    exact ⟨algRealizeLang, BlockCarrier Empty (Finset.range d), inferInstance, inferInstance,
      isAlgebraic_algRealizeLang, countable_symbols_algRealizeLang, inferInstance, hsem, hnsynt,
      hdeg⟩

/-- Algebraic realization of Case 4 (`1 ≤ μ ≤ ν ≤ ⊤`): `(μ, ν, ⊤, ⊤)` on an infinite structure
over `algRealizeLang`. -/
theorem algebraic_realization_case4 {μ ν : ℕ∞} (hμ : 1 ≤ μ) (hμν : μ ≤ ν) :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      L.IsAlgebraic ∧ Countable L.Symbols ∧ Infinite M ∧ ¬ IsSemanticallyRigid L M ∧
        ¬ IsSyntacticallyRigid L M ∧ deg4 L M = (μ, ν, ⊤, ⊤) := by
  by_cases hμt : μ = ⊤
  · have hνt : ν = ⊤ := top_unique (hμt ▸ hμν)
    subst hμt hνt
    obtain ⟨hnsem, hnsynt, hdeg⟩ :=
      deg4_blockCarrier_infinite ℕ ∅ (isGoodBlockStruct_algRealize _ _)
    exact ⟨algRealizeLang, BlockCarrier ℕ ∅, inferInstance, inferInstance,
      isAlgebraic_algRealizeLang, countable_symbols_algRealizeLang, inferInstance, hnsem, hnsynt,
      hdeg⟩
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hμt
    have hm : 1 ≤ m := Nat.cast_le.mp hμ
    by_cases hνt : ν = ⊤
    · subst hνt
      obtain ⟨hnsem, hnsynt, hdeg⟩ := deg4_blockCarrier_fin_univ hm
        (isGoodBlockStruct_algRealize _ _)
      exact ⟨algRealizeLang, BlockCarrier (Fin (m + 1)) Set.univ, inferInstance, inferInstance,
        isAlgebraic_algRealizeLang, countable_symbols_algRealizeLang, inferInstance, hnsem,
        hnsynt, hdeg⟩
    · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hνt
      have hmn : m ≤ n := Nat.cast_le.mp hμν
      obtain ⟨hnsem, hnsynt, hdeg⟩ := deg4_blockCarrier_fin_range hm (n - m)
        (isGoodBlockStruct_algRealize _ _)
      rw [(by omega : m + (n - m) = n)] at hdeg
      exact ⟨algRealizeLang, BlockCarrier (Fin (m + 1)) (Finset.range (n - m)), inferInstance,
        inferInstance, isAlgebraic_algRealizeLang, countable_symbols_algRealizeLang,
        inferInstance, hnsem, hnsynt, hdeg⟩

/-- Every rigidity tetrad `(μ, ν, ρ, σ)` occurring in the unary-predicate classification
(`IsUnaryPredicateTetrad`) is realized by a nonempty structure over a countable algebraic language
(`L.IsAlgebraic`). -/
theorem cor_sem_synt1_algebraic_realization (μ ν ρ σ : ℕ∞)
    (h : IsUnaryPredicateTetrad (μ, ν, ρ, σ)) :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      L.IsAlgebraic ∧ Countable L.Symbols ∧ deg4 L M = (μ, ν, ρ, σ) := by
  rcases isUnaryPredicateTetrad_iff.mp h with
    heq | ⟨m, n, hm, hmn, heq⟩ | ⟨ν', hν', heq⟩ | ⟨μ', ν', hμ', hμ'ν', heq⟩
  · obtain ⟨L, M, hne, hS, halg, hcnt, _, _, hdeg⟩ := algebraic_realization_case1
    exact ⟨L, M, hne, hS, halg, hcnt, hdeg.trans heq.symm⟩
  · obtain ⟨L, M, hne, hS, halg, hcnt, _, _, _, _, hdeg, _⟩ := algebraic_realization_case2 hm hmn
    exact ⟨L, M, hne, hS, halg, hcnt, hdeg.trans heq.symm⟩
  · obtain ⟨L, M, hne, hS, halg, hcnt, _, _, _, hdeg⟩ := algebraic_realization_case3 hν'
    exact ⟨L, M, hne, hS, halg, hcnt, hdeg.trans heq.symm⟩
  · obtain ⟨L, M, hne, hS, halg, hcnt, _, _, _, hdeg⟩ := algebraic_realization_case4 hμ' hμ'ν'
    exact ⟨L, M, hne, hS, halg, hcnt, hdeg.trans heq.symm⟩

end AlgebraicRealization

end Papers.arxiv_2307_13228
