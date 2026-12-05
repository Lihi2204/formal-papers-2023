module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.DegreesAndBounds
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projection

/-!
# Variations of Rigidity: Examples 2.2, 2.3, 2.4, and 2.9 (Parts 1-2)

Formalization of the basic examples of rigidity degrees from Section 2 (`main.tex:218-266,
439-453`) of S. V. Sudoplatov, *Variations of rigidity*, `arXiv:2307.13228v1`:

- Example 2.2: syntactic and semantic rigidity of `(ℕ, ≤)` and of
  arbitrary structures whose every element is named by a constant symbol.
- Example 2.3: rigidity tetrads of structures in the empty language
  (`(|M| - 1, |M| - 1, |M| - 1, |M| - 1)` when finite, `(⊤, ⊤, ⊤, ⊤)` when infinite).
- Example 2.4: rigidity criterion and all four rigidity degrees for
  arbitrary `F`-vector spaces `V` in `Language.module F`, together with witnesses for the two
  errata on `degForall` (`ℚ` over `ℚ`, `ZMod 3` over `ZMod 3`, and `Fin 3 → ZMod 3` over `ZMod 3`).
- Example 2.9, Parts 1-2: degree bounds for finitely generated structures
  and `deg4 = (1, 1, 1, 1)` for finite directed cycles of length `n ≥ 2` (and `(0, 0, 0, 0)` for
  the `1`-cycle).

## Main declarations

- Example 2.2: `isSyntacticallyRigid_nat_order`, `deg4_nat_order`,
  `isSyntacticallyRigid_of_forall_exists_const`, `deg4_eq_zero_of_forall_exists_const`.
- Example 2.3: `deg4_empty_of_finite`, `deg4_empty_of_infinite`.
- Example 2.4: `isRigidOver_module_iff`, `deg4_module_eq_zero_iff`, `degExists_module_of_finite`,
  `degExists_module_of_infinite`, `degForall_module_eq_top`,
  `degForall_module_of_finrank_eq_one_of_infinite`, `degForallSem_rat_eq_two`,
  `degForall_module_of_finite_finite`, `not_ex_rigid_21_zmod3`, `not_ex_rigid_21_fin3_zmod3`.
- Example 2.9 (Parts 1-2): `degExists_le_of_substructure_closure_eq_top`,
  `degForall_le_of_forall_card_substructure_closure_eq_top`, `digraphStructure`,
  `cycleDigraph`, `deg4_cycleDigraph_eq_one`, `deg4_cycleDigraph_one`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Examples 2.2, 2.3,
  2.4, and 2.9 (`main.tex:218-266, 439-453`).

## Formalization Notes

- Example 2.4 (`main.tex:253-257`): when `Module.finrank F V = 1` and `F` is infinite,
  `degForallSem = degForallSynt = 2 ≠ ⊤` (since every `2`-element subset contains a nonzero
  vector and therefore spans `V`); witnessed by `degForallSem_rat_eq_two`.
- Example 2.4 (`main.tex:257-266`): when `Module.finrank F V = n ≥ 1` and `|F| = m` is finite
  with `(n, m) ≠ (1, 2)`, an `(n - 1)`-dimensional subspace contains `m ^ (n - 1)` vectors
  rather than `(n - 1) * m`, so `degForallSem = degForallSynt = m ^ (n - 1) + 1`; refuted on
  `ZMod 3` (`2 ≠ 1`) and `Fin 3 → ZMod 3` (`10 ≠ 7`).
- Example 2.9 (`main.tex:449-452`): `main.tex:449` writes `degExistsSem ≤ |X|` where Eq. (1)
  gives `degForallSem ≤ |X|` (both hold), and a directed cycle of length `1` has `(0, 0, 0, 0)`
  rather than `(1, 1, 1, 1)`.
-/

public section

namespace FirstOrder.Language

universe u_mod w_mod

/-- Function symbols for the first-order language of `R`-modules: constant `0` (arity 0), unary
scalar multiplication by `r : R` (arity 1), and binary addition `+` (arity 2). -/
inductive ModuleFunc (R : Type u_mod) : ℕ → Type u_mod
  | zero : ModuleFunc R 0
  | smul (r : R) : ModuleFunc R 1
  | add : ModuleFunc R 2

/-- First-order language of `R`-modules `{0, +, (r • ·)_{r ∈ R}}` with no relation symbols. -/
@[expose] def module (R : Type u_mod) : Language.{u_mod, 0} where
  Functions := ModuleFunc R
  Relations _ := Empty

/-- Canonical `(Language.module R).Structure M` instance for an `R`-module `M`. -/
instance instStructureModule (R : Type u_mod) (M : Type w_mod) [Semiring R]
    [AddCommMonoid M] [Module R M] : (Language.module R).Structure M where
  funMap {_} f v := match f with
    | .zero => 0
    | .smul r => r • v 0
    | .add => v 0 + v 1
  RelMap {_} r _ := Empty.elim r

end FirstOrder.Language

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language

universe u v w

private lemma deg4_eq_zero_of_isSyntacticallyRigid {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (h : IsSyntacticallyRigid L M) : deg4 L M = (0, 0, 0, 0) := by
  have hsem : IsSemanticallyRigid L M := h.isSemanticallyRigid
  rw [deg4_def, degExistsSem_eq_zero_iff.mpr hsem, degExistsSynt_eq_zero_iff.mpr h,
    degForallSem_eq_zero_iff.mpr hsem, degForallSynt_eq_zero_iff.mpr h]

/-! ### 1. Example 2.2: `(ℕ, ≤)` and Structures with Constant Names for All Elements -/

section Example2_2

/-- Local `Language.order.Structure ℕ` instance induced by the standard order on `ℕ`. -/
local instance instOrderStructureNat : Language.order.Structure ℕ := orderStructure ℕ
local instance instOrderedStructureNat : Language.order.OrderedStructure ℕ := ⟨fun _ ↦ Iff.rfl⟩

private lemma mem_dcl_nat_order_zero :
    (0 : ℕ) ∈ Language.order.dcl ℕ ∅ := by
  rw [mem_dcl_iff, Set.Definable₁]
  refine Set.empty_definable_iff.mpr
    ⟨∀' ((Term.var (Sum.inl (0 : Fin 1))).le (Term.var (Sum.inr (0 : Fin 1)))),
      Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.Realize,
    BoundedFormula.realize_all, Term.realize_le, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Fin.snoc_zero]
  exact ⟨fun h y ↦ by rw [h]; exact Nat.zero_le y, fun h ↦ Nat.le_zero.mp (h 0)⟩

private lemma succ_mem_dcl_nat_order_singleton (n : ℕ) :
    n + 1 ∈ Language.order.dcl ℕ ({n} : Set ℕ) := by
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let a0 : ↥({n} : Set ℕ) := ⟨n, rfl⟩
  let φ : Language.order.Formula (↥({n} : Set ℕ) ⊕ Fin 1) :=
    ((Term.var (Sum.inl (Sum.inl a0))).lt (Term.var (Sum.inl (Sum.inr (0 : Fin 1))))) ⊓
      ∀' (((Term.var (Sum.inl (Sum.inl a0))).lt (Term.var (Sum.inr (0 : Fin 1)))).imp
        ((Term.var (Sum.inl (Sum.inr (0 : Fin 1)))).le (Term.var (Sum.inr (0 : Fin 1)))))
  refine ⟨φ, Set.ext fun v ↦ ?_⟩
  simp only [φ, Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.Realize,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_lt, Term.realize_le, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_zero, a0]
  exact ⟨fun heq ↦ ⟨heq ▸ Nat.lt_succ_self n, fun y hy ↦ heq ▸ hy⟩,
    fun ⟨hlt, hmin⟩ ↦ le_antisymm (hmin (n + 1) (Nat.lt_succ_self n)) hlt⟩

/-- `(ℕ, ≤)` is syntactically rigid in `Language.order`. -/
theorem isSyntacticallyRigid_nat_order :
    @IsSyntacticallyRigid Language.order ℕ (orderStructure ℕ) := by
  change IsSyntacticallyRigid Language.order ℕ
  rw [isSyntacticallyRigid_iff_dcl_empty]
  refine Set.eq_univ_of_forall fun n ↦ ?_
  induction n with
  | zero => exact mem_dcl_nat_order_zero
  | succ n ih =>
    have hsub : ({n} : Set ℕ) ⊆ Language.order.dcl ℕ ∅ := Set.singleton_subset_iff.mpr ih
    have hmem : n + 1 ∈ Language.order.dcl ℕ (Language.order.dcl ℕ ∅) :=
      (Language.order.dcl ℕ).monotone hsub (succ_mem_dcl_nat_order_singleton n)
    simpa only [(Language.order.dcl ℕ).idempotent] using hmem

/-- All four rigidity degrees of `(ℕ, ≤)` in `Language.order` are `0`. -/
theorem deg4_nat_order : @deg4 Language.order ℕ (orderStructure ℕ) = (0, 0, 0, 0) :=
  deg4_eq_zero_of_isSyntacticallyRigid isSyntacticallyRigid_nat_order

/-- Any structure whose every element is named by a constant symbol is syntactically rigid. -/
theorem isSyntacticallyRigid_of_forall_exists_const {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hc : ∀ x : M, ∃ c : L.Constants, (c : M) = x) :
    IsSyntacticallyRigid L M := by
  rw [isSyntacticallyRigid_iff_dcl_empty]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨c, rfl⟩ := hc x
  rw [mem_dcl_iff, Set.Definable₁]
  refine Set.empty_definable_iff.mpr
    ⟨(Term.var (0 : Fin 1)).equal (Constants.term c), Set.ext fun v ↦ ?_⟩
  simp

/-- Any structure whose every element is named by a constant symbol has rigidity tetrad
`(0, 0, 0, 0)`. -/
theorem deg4_eq_zero_of_forall_exists_const {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hc : ∀ x : M, ∃ c : L.Constants, (c : M) = x) :
    deg4 L M = (0, 0, 0, 0) :=
  deg4_eq_zero_of_isSyntacticallyRigid (isSyntacticallyRigid_of_forall_exists_const hc)

end Example2_2

/-! ### 2. Example 2.3: Empty Language Structures -/

section Example2_3

private lemma not_isSemanticallyRigidOver_empty_of_nontrivial_compl {M : Type w}
    [Language.empty.Structure M] {A : Set M} (hnt : Aᶜ.Nontrivial) :
    ¬ IsSemanticallyRigidOver Language.empty M A := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  rw [isSemanticallyRigidOver_iff]
  intro h
  let sw : M ≃[Language.empty] M := StrongHomClass.toEquiv (_root_.Equiv.swap x y)
  have hfix : sw x = x := h sw (fun a ha ↦
    _root_.Equiv.swap_apply_of_ne_of_ne (fun hax ↦ hx (hax ▸ ha)) (fun hay ↦ hy (hay ▸ ha))) x
  exact hxy (by simpa [sw] using hfix.symm)

/-- On any finite `Language.empty`-structure `M`, all four rigidity degrees equal
`Nat.card M - 1`. -/
theorem deg4_empty_of_finite {M : Type w} [Language.empty.Structure M] [Finite M] :
    deg4 Language.empty M =
      (((Nat.card M - 1 : ℕ) : ℕ∞), ((Nat.card M - 1 : ℕ) : ℕ∞),
        ((Nat.card M - 1 : ℕ) : ℕ∞), ((Nat.card M - 1 : ℕ) : ℕ∞)) := by
  rcases isEmpty_or_nonempty M with hEmp | hNe
  · have hcard : Nat.card M = 0 := Nat.card_eq_zero.mpr (Or.inl hEmp)
    have hrig : IsSyntacticallyRigid Language.empty M := by
      rw [isSyntacticallyRigid_iff_dcl_empty]
      exact Set.eq_univ_of_forall fun x ↦ isEmptyElim x
    simpa [hcard] using deg4_eq_zero_of_isSyntacticallyRigid hrig
  · let n : ℕ := Nat.card M - 1
    have hle_fs : degForallSynt Language.empty M ≤ (n : ℕ∞) := by
      rw [degForallSynt_eq]
      exact rigidityDeg_le_card_sub_one .forallQ .synt
    have hge_es : (n : ℕ∞) ≤ degExistsSem Language.empty M := by
      rw [degExistsSem_eq, rigidityDeg_def, le_sInf_iff]
      rintro _ ⟨m, hm, rfl⟩
      by_contra! hlt
      obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ .sem m).mp hm
      have hm_lt : m < n := Nat.cast_lt.mp hlt
      have hpos : 1 ≤ Nat.card M := Nat.card_pos
      have hsum : A.encard + Aᶜ.encard = (Nat.card M : ℕ∞) := by
        let _ : Fintype M := Fintype.ofFinite M
        simpa [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card] using
          Set.encard_add_encard_compl A
      have h2 : (2 : ℕ∞) ≤ Aᶜ.encard := by
        have hle_add : (m : ℕ∞) + 2 ≤ (Nat.card M : ℕ∞) := by
          norm_cast; omega
        rw [← hsum, hA] at hle_add
        exact WithTop.le_of_add_le_add_left (ENat.natCast_ne_top m) hle_add
      obtain ⟨x, y, hx, hy, hxy⟩ :=
        Set.one_lt_encard_iff.mp ((by decide : (1 : ℕ∞) < 2).trans_le h2)
      exact not_isSemanticallyRigidOver_empty_of_nontrivial_compl ⟨x, hx, y, hy, hxy⟩
        ((isRigidOver_sem A).mp hrig)
    have h1 : degExistsSem Language.empty M = n :=
      le_antisymm
        (degExistsSem_le_degForallSem.trans (degForallSem_le_degForallSynt.trans hle_fs)) hge_es
    have h2 : degExistsSynt Language.empty M = n :=
      le_antisymm (degExistsSynt_le_degForallSynt.trans hle_fs)
        (hge_es.trans degExistsSem_le_degExistsSynt)
    have h3 : degForallSem Language.empty M = n :=
      le_antisymm (degForallSem_le_degForallSynt.trans hle_fs)
        (hge_es.trans degExistsSem_le_degForallSem)
    have h4 : degForallSynt Language.empty M = n :=
      le_antisymm hle_fs (hge_es.trans (degExistsSem_le_degForallSem.trans
        degForallSem_le_degForallSynt))
    rw [deg4_def, h1, h2, h3, h4]

/-- On any infinite `Language.empty`-structure `M`, all four rigidity degrees equal `⊤`. -/
theorem deg4_empty_of_infinite {M : Type w} [Language.empty.Structure M] [Infinite M] :
    deg4 Language.empty M = (⊤, ⊤, ⊤, ⊤) := by
  have htop_es : degExistsSem Language.empty M = ⊤ := by
    rw [degExistsSem_eq, rigidityDeg_eq_top_iff]
    intro n hn
    obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ .sem n).mp hn
    have hAfin : A.Finite := Set.finite_of_encard_eq_coe hA
    have hAc_inf : Aᶜ.Infinite := hAfin.infinite_compl
    exact not_isSemanticallyRigidOver_empty_of_nontrivial_compl hAc_inf.nontrivial
      ((isRigidOver_sem A).mp hrig)
  have htop_ey : degExistsSynt Language.empty M = ⊤ :=
    top_unique (htop_es ▸ degExistsSem_le_degExistsSynt)
  have htop_fs : degForallSem Language.empty M = ⊤ :=
    top_unique (htop_es ▸ degExistsSem_le_degForallSem)
  have htop_fy : degForallSynt Language.empty M = ⊤ :=
    top_unique (htop_fs ▸ degForallSem_le_degForallSynt)
  rw [deg4_def, htop_es, htop_ey, htop_fs, htop_fy]

end Example2_3

/-! ### 3. Example 2.4: Vector Spaces over a Field `F` -/

section Example2_4

universe u_f u_v

private def linearEquivToModuleAut {F : Type u_f} {V : Type u_v} [Semiring F] [AddCommMonoid V]
    [Module F V] (e : V ≃ₗ[F] V) : V ≃[Language.module F] V where
  toEquiv := e.toEquiv
  map_fun' {_} f x := by
    cases f with
    | zero => exact map_zero e
    | smul r => exact map_smul e r (x 0)
    | add => exact map_add e (x 0) (x 1)
  map_rel' {_} r _ := Empty.elim r

private lemma span_subset_dcl_module {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] (A : Set V) :
    (Submodule.span F A : Set V) ⊆ (Language.module F).dcl V A := by
  refine Set.Subset.trans ?_ (Substructure.closure_subset_dcl A)
  intro v hv
  refine Submodule.span_induction (p := fun x _ ↦
      x ∈ Substructure.closure (Language.module F) A) ?_ ?_ ?_ ?_ hv
  · intro x hx
    exact Substructure.subset_closure hx
  · exact (Substructure.closure (Language.module F) A).fun_mem
      (f := (ModuleFunc.zero : (Language.module F).Functions 0)) (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i)
  · intro x y _ _ hx hy
    exact (Substructure.closure (Language.module F) A).fun_mem
      (f := (ModuleFunc.add : (Language.module F).Functions 2)) ![x, y]
      (fun i ↦ by fin_cases i <;> assumption)
  · intro c x _ hx
    exact (Substructure.closure (Language.module F) A).fun_mem
      (f := (ModuleFunc.smul c : (Language.module F).Functions 1)) ![x]
      (fun i ↦ by fin_cases i; exact hx)

private lemma dcl_module_eq_univ_of_card_two_rank_one {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] (hcard : Nat.card F = 2) (hrank : Module.rank F V = 1)
    (A : Set V) : (Language.module F).dcl V A = Set.univ := by
  classical
  have hfinF : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype F := Fintype.ofFinite F
  have hF2 : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hF_cases : ∀ c : F, c = 0 ∨ c = 1 := by
    have huniv : ({(0 : F), 1} : Finset F) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair zero_ne_one, hF2]
    intro c
    have hc : c ∈ ({(0 : F), 1} : Finset F) := huniv ▸ Finset.mem_univ c
    simpa using hc
  have hfinV : Module.Finite F V := Module.finite_of_rank_eq_one hrank
  have hdim : Module.finrank F V = 1 := by
    have h := Module.finrank_eq_rank F V
    rw [hrank, ← Nat.cast_one] at h
    exact Nat.cast_injective h
  let b : Module.Basis (Fin 1) F V := (Module.finBasis F V).reindex (finCongr hdim)
  refine Set.eq_univ_of_forall fun v ↦ ?_
  by_cases hv : v = 0
  · rw [hv]
    exact span_subset_dcl_module A (Submodule.zero_mem _)
  · have huniq : ∀ x : V, x ≠ 0 ↔ x = v := by
      have hxb : ∀ x : V, x ≠ 0 → x = b 0 := by
        intro x hx
        have hrepr : b.repr x 0 • b 0 = x := by
          simpa using b.sum_repr x
        rcases hF_cases (b.repr x 0) with h0 | h1
        · rw [h0, zero_smul] at hrepr
          exact absurd hrepr.symm hx
        · rw [h1, one_smul] at hrepr
          exact hrepr.symm
      have hv_eq : v = b 0 := hxb v hv
      intro x
      exact ⟨fun hx ↦ (hxb x hx).trans hv_eq.symm, fun hx ↦ hx ▸ hv⟩
    have hdef : (∅ : Set V).Definable₁ (Language.module F) {v} := by
      refine Set.empty_definable_iff.mpr
        ⟨∼ ((Term.var (0 : Fin 1)).equal
          (Constants.term (ModuleFunc.zero : (Language.module F).Constants))), Set.ext fun u ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_not,
        Formula.realize_equal, Term.realize_var]
      exact (huniq (u 0)).symm
    exact ((Language.module F).dcl V).monotone (Set.empty_subset A)
      ((mem_dcl_iff (L := Language.module F) (M := V)).mpr hdef)

private lemma span_eq_top_or_of_forall_aut_module {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] (A : Set V)
    (h : ∀ f : V ≃[Language.module F] V, (∀ a ∈ A, f a = a) → ∀ x : V, f x = x) :
    Submodule.span F A = ⊤ ∨
      (Submodule.span F A = ⊥ ∧ Nat.card F = 2 ∧ Module.rank F V = 1) := by
  classical
  let W : Submodule F V := Submodule.span F A
  by_cases hW : W = ⊤
  · exact Or.inl hW
  · right
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    have hU_ne : U ≠ ⊥ := fun hU ↦ hW (by simpa [hU] using hWU.sup_eq_top)
    obtain ⟨u₀, hu₀U, hu₀_ne⟩ : ∃ u ∈ U, u ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hU_ne (eq_bot_iff.mpr fun u hu ↦ hno u hu)
    let eWU : (W × U) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl W U hWU
    have hcard : Nat.card F = 2 := by
      by_contra hne2
      obtain ⟨c, hc0, hc1⟩ : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
        by_contra hno
        push Not at hno
        have hF_sub : ∀ x : F, x ∈ ({(0 : F), 1} : Finset F) := fun x ↦ by
          by_cases hx : x = 0
          · simp [hx]
          · simp [hno x hx]
        have hfin : Finite F := Finite.of_injective
          (fun x : F ↦ (⟨x, hF_sub x⟩ : ({(0 : F), 1} : Finset F)))
          (fun _ _ heq ↦ congrArg Subtype.val heq)
        let _ : Fintype F := Fintype.ofFinite F
        have huniv : ({(0 : F), 1} : Finset F) = Finset.univ := by
          ext x; simp [hF_sub x]
        have h2 : Nat.card F = 2 := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← huniv, Finset.card_pair zero_ne_one]
        exact hne2 h2
      let g : (W × U) ≃ₗ[F] (W × U) :=
        { toFun := fun p ↦ (p.1, c • p.2)
          invFun := fun p ↦ (p.1, c⁻¹ • p.2)
          left_inv := fun p ↦ Prod.ext rfl (inv_smul_smul₀ hc0 p.2)
          right_inv := fun p ↦ Prod.ext rfl (smul_inv_smul₀ hc0 p.2)
          map_add' := fun p q ↦ Prod.ext rfl (smul_add c p.2 q.2)
          map_smul' := fun r p ↦ Prod.ext rfl (smul_comm c r p.2) }
      let e : V ≃ₗ[F] V := eWU.symm.trans (g.trans eWU)
      have hfix : ∀ a ∈ A, (linearEquivToModuleAut e) a = a := fun a ha ↦ by
        have haW : a ∈ W := Submodule.subset_span ha
        change eWU (g (eWU.symm (⟨a, haW⟩ : W))) = a
        rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
        simp [eWU, g]
      have hmove := h (linearEquivToModuleAut e) hfix u₀
      change eWU (g (eWU.symm (⟨u₀, hu₀U⟩ : U))) = u₀ at hmove
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right] at hmove
      have hcu : c • u₀ = u₀ := by simpa [eWU, g] using hmove
      have hsub : (c - 1) • u₀ = 0 := by rw [sub_smul, one_smul, hcu, sub_self]
      rcases smul_eq_zero.mp hsub with hc' | hu'
      · exact hc1 (sub_eq_zero.mp hc')
      · exact hu₀_ne hu'
    have hW_bot : W = ⊥ := by
      by_contra hW_ne
      obtain ⟨w₀, hw₀W, hw₀_ne⟩ : ∃ w ∈ W, w ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hW_ne (eq_bot_iff.mpr fun w hw ↦ hno w hw)
      let bU := Module.Basis.ofVectorSpace F U
      have hu₀_sub_ne : (⟨u₀, hu₀U⟩ : U) ≠ 0 := fun h0 ↦ hu₀_ne (congrArg Subtype.val h0)
      obtain ⟨i, hi⟩ : ∃ i, bU.repr ⟨u₀, hu₀U⟩ i ≠ 0 := by
        by_contra hno
        push Not at hno
        have hzero : bU.repr ⟨u₀, hu₀U⟩ = 0 := Finsupp.ext hno
        exact hu₀_sub_ne (bU.repr.injective (hzero.trans (map_zero bU.repr).symm))
      let φ : U →ₗ[F] F := bU.coord i
      let w₀' : W := ⟨w₀, hw₀W⟩
      let g : (W × U) ≃ₗ[F] (W × U) :=
        { toFun := fun p ↦ (p.1 + φ p.2 • w₀', p.2)
          invFun := fun p ↦ (p.1 - φ p.2 • w₀', p.2)
          left_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 _) rfl
          right_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 _) rfl
          map_add' := fun p q ↦ Prod.ext (by simp [map_add, add_smul]; abel) rfl
          map_smul' := fun r p ↦ Prod.ext (by simp [map_smul, smul_add, mul_smul]) rfl }
      let e : V ≃ₗ[F] V := eWU.symm.trans (g.trans eWU)
      have hfix : ∀ a ∈ A, (linearEquivToModuleAut e) a = a := fun a ha ↦ by
        have haW : a ∈ W := Submodule.subset_span ha
        change eWU (g (eWU.symm (⟨a, haW⟩ : W))) = a
        rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
        simp [eWU, g]
      have hmove := h (linearEquivToModuleAut e) hfix u₀
      change eWU (g (eWU.symm (⟨u₀, hu₀U⟩ : U))) = u₀ at hmove
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right] at hmove
      have hadd : φ ⟨u₀, hu₀U⟩ • w₀ + u₀ = u₀ := by simpa [eWU, g, w₀'] using hmove
      have hzero : φ ⟨u₀, hu₀U⟩ • w₀ = 0 := add_right_cancel (hadd.trans (zero_add u₀).symm)
      rcases smul_eq_zero.mp hzero with hφ | hw
      · exact hi hφ
      · exact hw₀_ne hw
    have hrank : Module.rank F V = 1 := by
      let b := Module.Basis.ofVectorSpace F V
      have hne_idx : Nonempty (Module.Basis.ofVectorSpaceIndex F V) := by
        by_contra hEmp
        rw [not_nonempty_iff] at hEmp
        have : Subsingleton V := b.repr.toEquiv.subsingleton
        exact hu₀_ne (Subsingleton.elim u₀ 0)
      have hsub_idx : Subsingleton (Module.Basis.ofVectorSpaceIndex F V) := by
        refine ⟨fun i j ↦ ?_⟩
        by_contra hij
        let e : V ≃ₗ[F] V := b.equiv b (_root_.Equiv.swap i j)
        have hfix : ∀ a ∈ A, (linearEquivToModuleAut e) a = a := fun a ha ↦ by
          have ha0 : a = 0 := (Submodule.mem_bot F).mp (hW_bot ▸ Submodule.subset_span ha)
          rw [ha0]; exact map_zero e
        have hmove := h (linearEquivToModuleAut e) hfix (b i)
        have hswap : (linearEquivToModuleAut e) (b i) = b j := by
          change b.equiv b (_root_.Equiv.swap i j) (b i) = b j
          simp
        exact hij (b.injective (hswap.symm.trans hmove).symm)
      let _ : Unique (Module.Basis.ofVectorSpaceIndex F V) :=
        ⟨⟨Classical.choice hne_idx⟩, fun _ ↦ Subsingleton.elim _ _⟩
      rw [← b.mk_eq_rank'', Cardinal.mk_eq_one]
    exact ⟨hW_bot, hcard, hrank⟩

private lemma dcl_module_eq_univ_iff {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] (A : Set V) :
    (Language.module F).dcl V A = Set.univ ↔
      Submodule.span F A = ⊤ ∨
        (Submodule.span F A = ⊥ ∧ Nat.card F = 2 ∧ Module.rank F V = 1) := by
  constructor
  · intro hdcl
    refine span_eq_top_or_of_forall_aut_module A fun f hf x ↦ ?_
    exact f.dcl_pointwise_fixpoint hf (hdcl.symm ▸ Set.mem_univ x)
  · rintro (hspan | ⟨_, hcard, hrank⟩)
    · refine Set.eq_univ_of_forall fun v ↦ span_subset_dcl_module A ?_
      rw [hspan]; trivial
    · exact dcl_module_eq_univ_of_card_two_rank_one hcard hrank A

private lemma dcl_module_eq_univ_iff_forall_aut {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] (A : Set V) :
    (Language.module F).dcl V A = Set.univ ↔
      ∀ f : V ≃[Language.module F] V, (∀ a ∈ A, f a = a) → ∀ x : V, f x = x := by
  refine ⟨fun hdcl f hf x ↦ f.dcl_pointwise_fixpoint hf (hdcl.symm ▸ Set.mem_univ x),
    fun haut ↦ (dcl_module_eq_univ_iff A).mpr (span_eq_top_or_of_forall_aut_module A haut)⟩

/-- Characterization of semantic and syntactic `A`-rigidity in an `F`-vector space `V` in
`Language.module F`. -/
theorem isRigidOver_module_iff {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] (s : RigidityMode) (A : Set V) :
    IsRigidOver (Language.module F) V s A ↔
      Submodule.span F A = ⊤ ∨
        (Submodule.span F A = ⊥ ∧ Nat.card F = 2 ∧ Module.rank F V = 1) := by
  cases s with
  | sem =>
    rw [isRigidOver_sem, isSemanticallyRigidOver_iff, ← dcl_module_eq_univ_iff_forall_aut,
      dcl_module_eq_univ_iff]
  | synt =>
    rw [isRigidOver_synt, isSyntacticallyRigidOver_iff, dcl_module_eq_univ_iff]

private lemma isRigidOver_module_iff_span_eq_top {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V]
    (hnrig : ¬ (Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2)))
    (s : RigidityMode) (A : Set V) :
    IsRigidOver (Language.module F) V s A ↔ Submodule.span F A = ⊤ := by
  rw [isRigidOver_module_iff]
  refine ⟨fun h ↦ h.resolve_right fun ⟨_, hcard, hrank⟩ ↦ hnrig (Or.inr ⟨hrank, hcard⟩),
    Or.inl⟩

private lemma rank_eq_zero_iff_bot_eq_top {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] :
    Module.rank F V = 0 ↔ (⊥ : Submodule F V) = ⊤ := by
  rw [rank_zero_iff, subsingleton_iff_forall_eq (0 : V)]
  refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ (Submodule.mem_bot F).mpr (h x),
    fun h x ↦ (Submodule.mem_bot F).mp (h ▸ Submodule.mem_top)⟩

private lemma module_nonrigid_of_not_finite {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] (hinf : ¬ Module.Finite F V) :
    ¬ (Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2)) := by
  rintro (h0 | ⟨h1, _⟩)
  · have : Subsingleton V := rank_zero_iff.mp h0
    exact hinf inferInstance
  · exact hinf (Module.finite_of_rank_eq_one h1)

private lemma rigidityDeg_module_sem_eq_synt {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] (q : RigidityQuantifier) :
    rigidityDeg (Language.module F) V q .sem = rigidityDeg (Language.module F) V q .synt := by
  simp only [rigidityDeg_def]
  congr 1; ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun k ↦ and_congr_left fun _ ↦ ?_
  cases q with
  | forallQ =>
    simp only [isNRigid_forallQ, isRigidOver_module_iff]
  | existsQ =>
    simp only [isNRigid_existsQ, isRigidOver_module_iff]

/-- An `F`-vector space `V` has rigidity tetrad `(0, 0, 0, 0)` iff `Module.rank F V = 0` or
(`Module.rank F V = 1` and `Nat.card F = 2`). -/
theorem deg4_module_eq_zero_iff {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] :
    deg4 (Language.module F) V = (0, 0, 0, 0) ↔
      Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2) := by
  have hrig : IsRigid (Language.module F) V .synt ↔
      Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2) := by
    rw [isRigid_iff, isRigidOver_module_iff, Submodule.span_empty, rank_eq_zero_iff_bot_eq_top]
    exact or_congr_right ⟨fun ⟨_, hc, hr⟩ ↦ ⟨hr, hc⟩, fun ⟨hr, hc⟩ ↦ ⟨rfl, hc, hr⟩⟩
  have hsem : IsRigid (Language.module F) V .sem ↔ IsRigid (Language.module F) V .synt := by
    rw [isRigid_iff, isRigid_iff, isRigidOver_module_iff, isRigidOver_module_iff]
  constructor
  · intro h
    rw [deg4_def] at h
    have h0 : degExistsSynt (Language.module F) V = 0 := congrArg (fun x ↦ x.2.1) h
    exact hrig.mp ((rigidityDeg_eq_zero_iff (q := .existsQ) (s := .synt)).mp
      (degExistsSynt_eq.symm.trans h0))
  · intro h
    have hsy : IsRigid (Language.module F) V .synt := hrig.mpr h
    have hse : IsRigid (Language.module F) V .sem := hsem.mpr hsy
    rw [deg4_def, degExistsSem_eq, degExistsSynt_eq, degForallSem_eq, degForallSynt_eq,
      rigidityDeg_eq_zero_iff (q := .existsQ) (s := .sem) |>.mpr hse,
      rigidityDeg_eq_zero_iff (q := .existsQ) (s := .synt) |>.mpr hsy,
      rigidityDeg_eq_zero_iff (q := .forallQ) (s := .sem) |>.mpr hse,
      rigidityDeg_eq_zero_iff (q := .forallQ) (s := .synt) |>.mpr hsy]

/-- For a non-rigid finite-dimensional `F`-vector space `V`,
`degExistsSem = degExistsSynt = Module.finrank F V`. -/
theorem degExists_module_of_finite {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V]
    (hnrig : ¬ (Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2))) :
    degExistsSem (Language.module F) V = Module.finrank F V ∧
      degExistsSynt (Language.module F) V = Module.finrank F V := by
  let n : ℕ := Module.finrank F V
  have heq : degExistsSem (Language.module F) V = n := by
    rw [degExistsSem_eq, rigidityDeg_eq_nat_iff]
    refine ⟨?_, fun k hk hnr ↦ ?_⟩
    · rw [isNRigid_existsQ]
      let b := Module.finBasis F V
      refine ⟨Set.range b, ?_, (isRigidOver_module_iff_span_eq_top hnrig .sem _).mpr b.span_eq⟩
      have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
      simpa [hfin] using (b.injective.encard_range)
    · obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ .sem k).mp hnr
      have hspan : Submodule.span F A = ⊤ :=
        (isRigidOver_module_iff_span_eq_top hnrig .sem A).mp hrig
      have hAfin : A.Finite := Set.finite_of_encard_eq_coe hA
      have : Fintype A := hAfin.fintype
      have hle : Module.finrank F (Submodule.span F A) ≤ Fintype.card A := by
        simpa [Set.toFinset_card] using finrank_span_le_card (R := F) (M := V) A
      have hcard_eq : Fintype.card A = k := by
        have h1 : (Fintype.card A : ℕ∞) = A.encard := by simp
        rw [hA] at h1
        exact Nat.cast_injective h1
      rw [hspan, finrank_top, hcard_eq] at hle
      exact absurd hle (not_le_of_gt hk)
  refine ⟨heq, ?_⟩
  rw [degExistsSynt_eq, ← rigidityDeg_module_sem_eq_synt .existsQ, ← degExistsSem_eq, heq]

/-- For an infinite-dimensional `F`-vector space `V`, `degExistsSem = degExistsSynt = ⊤`. -/
theorem degExists_module_of_infinite {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] (hinf : ¬ Module.Finite F V) :
    degExistsSem (Language.module F) V = ⊤ ∧
      degExistsSynt (Language.module F) V = ⊤ := by
  have hnrig := module_nonrigid_of_not_finite hinf
  have htop : degExistsSem (Language.module F) V = ⊤ := by
    rw [degExistsSem_eq, rigidityDeg_eq_top_iff]
    intro n hn
    obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ .sem n).mp hn
    have hspan : Submodule.span F A = ⊤ :=
      (isRigidOver_module_iff_span_eq_top hnrig .sem A).mp hrig
    have hAfin : A.Finite := Set.finite_of_encard_eq_coe hA
    have hfin_span : Module.Finite F (Submodule.span F A) := Module.Finite.span_of_finite F hAfin
    rw [hspan] at hfin_span
    exact hinf (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule F V) ≃ₗ[F] V))
  refine ⟨htop, ?_⟩
  rw [degExistsSynt_eq, ← rigidityDeg_module_sem_eq_synt .existsQ, ← degExistsSem_eq, htop]

private lemma degForall_module_eq_top_of_not_finite {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] (hinf : ¬ Module.Finite F V) :
    degForallSem (Language.module F) V = ⊤ ∧
      degForallSynt (Language.module F) V = ⊤ := by
  have htop_es := (degExists_module_of_infinite (F := F) (V := V) hinf).1
  have htop_fs : degForallSem (Language.module F) V = ⊤ :=
    top_unique (htop_es ▸ degExistsSem_le_degForallSem)
  refine ⟨htop_fs, ?_⟩
  rw [degForallSynt_eq, ← rigidityDeg_module_sem_eq_synt .forallQ, ← degForallSem_eq, htop_fs]

/-- `degForallSem = degForallSynt = ⊤` when `V` is infinite-dimensional or when `F` is infinite
and `2 ≤ Module.finrank F V`. -/
theorem degForall_module_eq_top {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] (h : ¬ Module.Finite F V ∨ (Infinite F ∧ 2 ≤ Module.finrank F V)) :
    degForallSem (Language.module F) V = ⊤ ∧
      degForallSynt (Language.module F) V = ⊤ := by
  rcases h with hinf | ⟨hFinf, hdim⟩
  · exact degForall_module_eq_top_of_not_finite hinf
  · by_cases hfin : Module.Finite F V
    · have hnrig : ¬ (Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2)) := by
        have hr : Module.rank F V = (Module.finrank F V : Cardinal) :=
          (Module.finrank_eq_rank F V).symm
        rintro (h0 | ⟨h1, _⟩)
        · rw [hr, Nat.cast_eq_zero] at h0; omega
        · rw [hr, Nat.cast_eq_one] at h1; omega
      have hnt : Nontrivial V :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank F V)
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      let W : Submodule F V := Submodule.span F ({v₀} : Set V)
      have hW_dim : Module.finrank F W = 1 := finrank_span_singleton hv₀
      have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
        have := congrArg (fun S : Submodule F V ↦ Module.finrank F S) htop
        rw [hW_dim, finrank_top] at this
        omega
      have hW_inf : (W : Set V).Infinite := by
        let f : F → V := fun c ↦ c • v₀
        have hinj : Function.Injective f := fun c₁ c₂ hc ↦
          smul_left_injective F hv₀ hc
        have hsub : Set.range f ⊆ (W : Set V) := by
          rintro _ ⟨c, rfl⟩
          exact Submodule.smul_mem W c (Submodule.subset_span (Set.mem_singleton v₀))
        exact (Set.infinite_range_of_injective hinj).mono hsub
      have htop_fs : degForallSem (Language.module F) V = ⊤ := by
        rw [degForallSem_eq, rigidityDeg_eq_top_iff]
        intro n hn
        have hle : (n : ℕ∞) ≤ (W : Set V).encard := by
          rw [hW_inf.encard_eq]; exact le_top
        obtain ⟨A, hAW, hA⟩ := Set.exists_subset_encard_eq hle
        have hrig := (isNRigid_forallQ .sem n).mp hn A hA
        have hspan : Submodule.span F A = ⊤ :=
          (isRigidOver_module_iff_span_eq_top hnrig .sem A).mp hrig
        exact hW_ne_top (top_unique (hspan ▸ Submodule.span_le.mpr hAW))
      refine ⟨htop_fs, ?_⟩
      rw [degForallSynt_eq, ← rigidityDeg_module_sem_eq_synt .forallQ, ← degForallSem_eq, htop_fs]
    · exact degForall_module_eq_top_of_not_finite hfin

/-- When `Infinite F` and `Module.finrank F V = 1`, every `2`-element subset contains a nonzero
vector and therefore spans `V`, so `degForallSem = degForallSynt = 2`. -/
theorem degForall_module_of_finrank_eq_one_of_infinite {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] (hinf : Infinite F) (hrank : Module.finrank F V = 1) :
    degForallSem (Language.module F) V = 2 ∧
      degForallSynt (Language.module F) V = 2 := by
  have hfin : Module.Finite F V := Module.finite_of_finrank_pos (hrank ▸ Nat.zero_lt_one)
  have hrank_card : Module.rank F V = 1 := by
    rw [← Module.finrank_eq_rank, hrank, Nat.cast_one]
  have hnrig : ¬ (Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2)) := by
    rintro (h0 | ⟨_, hcard⟩)
    · rw [hrank_card] at h0; exact one_ne_zero h0
    · rw [Nat.card_eq_zero_of_infinite] at hcard; exact absurd hcard (by decide)
  have h2 : degForallSem (Language.module F) V = 2 := by
    rw [degForallSem_eq, ← Nat.cast_two, rigidityDeg_eq_nat_iff]
    refine ⟨?_, fun k hk hnr ↦ ?_⟩
    · rw [isNRigid_forallQ]
      intro A hA
      rw [isRigidOver_module_iff_span_eq_top hnrig .sem A]
      have hne_sub : ¬ A ⊆ ({0} : Set V) := fun hsub ↦ by
        have hle := (Set.encard_le_encard hsub).trans (by simp : ({0} : Set V).encard ≤ 1)
        rw [hA] at hle
        exact absurd hle (by decide)
      obtain ⟨v, hvA, hv0⟩ := Set.not_subset.mp hne_sub
      have hv_ne : v ≠ 0 := by simpa using hv0
      have hspan_v : Submodule.span F ({v} : Set V) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv_ne).trans hrank.symm)
      exact top_unique (hspan_v ▸ Submodule.span_mono (Set.singleton_subset_iff.mpr hvA))
    · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (hrank ▸ Nat.zero_lt_one)
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hrig := (isNRigid_forallQ .sem 0).mp hnr ∅ (by simp)
        have hspan := (isRigidOver_module_iff_span_eq_top hnrig .sem ∅).mp hrig
        rw [Submodule.span_empty] at hspan
        exact absurd hspan bot_ne_top
      · have hrig := (isNRigid_forallQ .sem 1).mp hnr {0} (by simp)
        have hspan := (isRigidOver_module_iff_span_eq_top hnrig .sem {0}).mp hrig
        rw [Submodule.span_zero_singleton] at hspan
        exact absurd hspan bot_ne_top
  refine ⟨h2, ?_⟩
  rw [degForallSynt_eq, ← rigidityDeg_module_sem_eq_synt .forallQ, ← degForallSem_eq, h2]

/-- Explicit `1`-dimensional infinite-field witness:
`degForallSem (Language.module ℚ) ℚ = 2 ≠ ⊤`. -/
theorem degForallSem_rat_eq_two :
    degForallSem (Language.module ℚ) ℚ = 2 ∧ (2 : ℕ∞) ≠ ⊤ :=
  ⟨(degForall_module_of_finrank_eq_one_of_infinite (F := ℚ) (V := ℚ) inferInstance
    (Module.finrank_self ℚ)).1, ENat.natCast_ne_top 2⟩

private lemma encard_submodule_eq_pow_finrank {F : Type u_f} {V : Type u_v} [Field F]
    [AddCommGroup V] [Module F V] [Finite F] [Module.Finite F V] (W : Submodule F V) :
    (W : Set V).encard = ((Nat.card F ^ Module.finrank F W : ℕ) : ℕ∞) := by
  have hWfin : Module.Finite F W := inferInstance
  let b := Module.finBasis F W
  have heq : (W : Set V).encard = ENat.card W := by
    rw [← Subtype.range_coe (s := (W : Set V)), Subtype.coe_injective.encard_range]
    rfl
  have hcardW : Nat.card W = Nat.card F ^ Module.finrank F W := by
    calc Nat.card W = Nat.card (Fin (Module.finrank F W) → F) :=
          Nat.card_congr b.equivFun.toEquiv
      _ = Nat.card F ^ Nat.card (Fin (Module.finrank F W)) := Nat.card_fun
      _ = Nat.card F ^ Module.finrank F W := by rw [Nat.card_fin]
  have : Finite W := Finite.of_equiv (Fin (Module.finrank F W) → F) b.equivFun.toEquiv.symm
  let _ : Fintype W := Fintype.ofFinite W
  rw [heq, ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, hcardW]

/-- For finite `F` and finite-dimensional `V` with `1 ≤ Module.finrank F V` and
`(Module.finrank F V, Nat.card F) ≠ (1, 2)`, both `degForallSem` and `degForallSynt` equal
`Nat.card F ^ (Module.finrank F V - 1) + 1`. -/
theorem degForall_module_of_finite_finite {F : Type u_f} {V : Type u_v} [Field F] [AddCommGroup V]
    [Module F V] [Finite F] [Module.Finite F V] (hpos : 1 ≤ Module.finrank F V)
    (hne : ¬ (Module.finrank F V = 1 ∧ Nat.card F = 2)) :
    degForallSem (Language.module F) V =
        ((Nat.card F ^ (Module.finrank F V - 1) + 1 : ℕ) : ℕ∞) ∧
      degForallSynt (Language.module F) V =
        ((Nat.card F ^ (Module.finrank F V - 1) + 1 : ℕ) : ℕ∞) := by
  let n : ℕ := Module.finrank F V
  let m : ℕ := Nat.card F
  have hnrig : ¬ (Module.rank F V = 0 ∨ (Module.rank F V = 1 ∧ Nat.card F = 2)) := by
    have hr : Module.rank F V = (n : Cardinal) := (Module.finrank_eq_rank F V).symm
    rintro (h0 | ⟨h1, hm2⟩)
    · rw [hr, Nat.cast_eq_zero] at h0; omega
    · rw [hr, Nat.cast_eq_one] at h1; exact hne ⟨h1, hm2⟩
  have hm_pos : 1 ≤ m := Nat.card_pos
  have hval : degForallSem (Language.module F) V = ((m ^ (n - 1) + 1 : ℕ) : ℕ∞) := by
    rw [degForallSem_eq, rigidityDeg_eq_nat_iff]
    refine ⟨?_, fun k hk hnr ↦ ?_⟩
    · rw [isNRigid_forallQ]
      intro A hA
      rw [isRigidOver_module_iff_span_eq_top hnrig .sem A]
      by_contra hne_top
      let W : Submodule F V := Submodule.span F A
      have hdim_lt : Module.finrank F W < n := by
        by_contra! hge
        have hle_top : Module.finrank F W ≤ Module.finrank F V := Submodule.finrank_le W
        exact hne_top (Submodule.eq_top_of_finrank_eq (le_antisymm hle_top hge))
      have hle_encard : A.encard ≤ (W : Set V).encard := Set.encard_le_encard Submodule.subset_span
      rw [hA, encard_submodule_eq_pow_finrank W, Nat.cast_le] at hle_encard
      have hpow : m ^ Module.finrank F W ≤ m ^ (n - 1) :=
        Nat.pow_le_pow_right hm_pos (by omega)
      dsimp only [m] at hle_encard hpow
      omega
    · let b := Module.finBasis F V
      let idx : Fin (n - 1) → Fin n := Fin.castLE (Nat.sub_le n 1)
      have hli : LinearIndependent F (b ∘ idx) :=
        b.linearIndependent.comp idx (Fin.castLE_injective _)
      let W : Submodule F V := Submodule.span F (Set.range (b ∘ idx))
      have hW_dim : Module.finrank F W = n - 1 := by
        simpa using finrank_span_eq_card hli
      have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
        have := congrArg (fun S : Submodule F V ↦ Module.finrank F S) htop
        rw [hW_dim, finrank_top] at this
        omega
      have hW_card : (W : Set V).encard = ((m ^ (n - 1) : ℕ) : ℕ∞) := by
        rw [encard_submodule_eq_pow_finrank W, hW_dim]
      have hk_le : (k : ℕ∞) ≤ (W : Set V).encard := by
        rw [hW_card, Nat.cast_le]; omega
      obtain ⟨B, hBW, hB⟩ := Set.exists_subset_encard_eq hk_le
      have hrig := (isNRigid_forallQ .sem k).mp hnr B hB
      have hspan : Submodule.span F B = ⊤ :=
        (isRigidOver_module_iff_span_eq_top hnrig .sem B).mp hrig
      exact hW_ne_top (top_unique (hspan ▸ Submodule.span_le.mpr hBW))
  refine ⟨hval, ?_⟩
  rw [degForallSynt_eq, ← rigidityDeg_module_sem_eq_synt .forallQ, ← degForallSem_eq, hval]

/-- On `ZMod 3` over `ZMod 3`, `degForallSem = 2 ≠ (1 - 1) * 3 + 1 = 1`. -/
theorem not_ex_rigid_21_zmod3 :
    degForallSem (Language.module (ZMod 3)) (ZMod 3) = 2 ∧
      degForallSem (Language.module (ZMod 3)) (ZMod 3) ≠
        (((Module.finrank (ZMod 3) (ZMod 3) - 1) * Nat.card (ZMod 3) + 1 : ℕ) : ℕ∞) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdim : Module.finrank (ZMod 3) (ZMod 3) = 1 := Module.finrank_self (ZMod 3)
  have hcard : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hval : degForallSem (Language.module (ZMod 3)) (ZMod 3) = 2 := by
    have h := (degForall_module_of_finite_finite (F := ZMod 3) (V := ZMod 3)
      (hdim ▸ le_rfl) (by simp)).1
    rw [hdim, hcard] at h
    simpa using h
  refine ⟨hval, ?_⟩
  rw [hval, hdim]
  norm_num

/-- On `Fin 3 → ZMod 3` over `ZMod 3`, `degForallSem = 10 ≠ (3 - 1) * 3 + 1 = 7`. -/
theorem not_ex_rigid_21_fin3_zmod3 :
    degForallSem (Language.module (ZMod 3)) (Fin 3 → ZMod 3) = 10 ∧
      degForallSem (Language.module (ZMod 3)) (Fin 3 → ZMod 3) ≠
        (((Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 1) * Nat.card (ZMod 3) + 1 : ℕ) : ℕ∞) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdim : Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 3 := Module.finrank_fin_fun (ZMod 3)
  have hcard : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hval : degForallSem (Language.module (ZMod 3)) (Fin 3 → ZMod 3) = 10 := by
    have h := (degForall_module_of_finite_finite (F := ZMod 3) (V := Fin 3 → ZMod 3)
      (by omega) (by simp [hdim])).1
    rw [hdim, hcard] at h
    simpa using h
  refine ⟨hval, ?_⟩
  rw [hval, hdim, hcard]
  decide

end Example2_4

/-! ### 4. Example 2.9 (Parts 1-2): Finitely Generated Algebras and Finite Directed Cycles -/

section Example2_9

/-- If a finite set `X ⊆ M` generates `M` as an `L`-substructure, then `degExistsSynt L M ≤
X.encard` and `degExistsSem L M ≤ X.encard`. -/
theorem degExists_le_of_substructure_closure_eq_top {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {X : Set M} (hXfin : X.Finite)
    (hgen : (Substructure.closure L X : Set M) = Set.univ) :
    degExistsSynt L M ≤ X.encard ∧ degExistsSem L M ≤ X.encard := by
  obtain ⟨n, hn⟩ := hXfin.exists_encard_eq_coe
  have hsynt : IsSyntacticallyRigidOver L M X := by
    rw [isSyntacticallyRigidOver_iff]
    exact Set.eq_univ_of_univ_subset (hgen ▸ Substructure.closure_subset_dcl X)
  have hle_synt : degExistsSynt L M ≤ X.encard := by
    rw [degExistsSynt_eq, hn]
    exact rigidityDeg_le_of_isNRigid
      ((isNRigid_existsQ .synt n).mpr ⟨X, hn, (isRigidOver_synt X).mpr hsynt⟩)
  exact ⟨hle_synt, degExistsSem_le_degExistsSynt.trans hle_synt⟩

/-- If every `n`-element subset of `M` generates `M` as an `L`-substructure, then
`degForallSynt L M ≤ n`, `degForallSem L M ≤ n`, and `degExistsSem L M ≤ n`. -/
theorem degForall_le_of_forall_card_substructure_closure_eq_top {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (n : ℕ)
    (hgen : ∀ Y : Set M, Y.encard = n → (Substructure.closure L Y : Set M) = Set.univ) :
    degForallSynt L M ≤ n ∧ degForallSem L M ≤ n ∧ degExistsSem L M ≤ n := by
  have hle_synt : degForallSynt L M ≤ n := by
    rw [degForallSynt_eq]
    refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ .synt n).mpr fun Y hY ↦ ?_)
    rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]
    exact Set.eq_univ_of_univ_subset (hgen Y hY ▸ Substructure.closure_subset_dcl Y)
  have hle_sem : degForallSem L M ≤ n := degForallSem_le_degForallSynt.trans hle_synt
  exact ⟨hle_synt, hle_sem, degExistsSem_le_degForallSem.trans hle_sem⟩

/-- Canonical `Language.graph`-structure on a vertex type `V` induced by `G : Digraph V`. -/
@[expose, instance_reducible]
def digraphStructure {V : Type*} (G : Digraph V) : Language.graph.Structure V where
  RelMap | .adj, x => G.Adj (x 0) (x 1)

@[simp]
theorem relMap_digraphStructure {V : Type*} (G : Digraph V) (r : Language.graph.Relations 2)
    (x : Fin 2 → V) :
    @Structure.RelMap Language.graph V (digraphStructure G) 2 r x ↔ G.Adj (x 0) (x 1) := by
  cases r; rfl

/-- Directed cycle of length `n` on `Fin n`, with edges `i → i + 1 (mod n)`. -/
def cycleDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := j.1 = (i.1 + 1) % n

theorem cycleDigraph_adj_val (n : ℕ) (i j : Fin n) :
    (cycleDigraph n).Adj i j ↔ j.1 = (i.1 + 1) % n := Iff.rfl

@[simp]
theorem cycleDigraph_adj {n : ℕ} [NeZero n] (i j : Fin n) :
    (cycleDigraph n).Adj i j ↔ j = i + 1 := by
  simp [cycleDigraph_adj_val, Fin.ext_iff, Fin.val_add]

private lemma succ_mem_dcl_cycleDigraph {n : ℕ} [NeZero n] (x : Fin n) :
    x + 1 ∈
      @dcl Language.graph (Fin n) (digraphStructure (cycleDigraph n)) ({x} : Set (Fin n)) := by
  let _ : Language.graph.Structure (Fin n) := digraphStructure (cycleDigraph n)
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let a0 : ↥({x} : Set (Fin n)) := ⟨x, rfl⟩
  let φ : Language.graph.Formula (↥({x} : Set (Fin n)) ⊕ Fin 1) :=
    Relations.formula₂ Language.adj (Term.var (Sum.inl a0)) (Term.var (Sum.inr (0 : Fin 1)))
  refine ⟨φ, Set.ext fun v ↦ ?_⟩
  simp [φ, a0, Fin.ext_iff, Fin.val_add]

private lemma isSyntacticallyRigidOver_cycleDigraph_singleton {n : ℕ} [NeZero n] (a : Fin n) :
    @IsSyntacticallyRigidOver Language.graph (Fin n) (digraphStructure (cycleDigraph n))
      ({a} : Set (Fin n)) := by
  let _ : Language.graph.Structure (Fin n) := digraphStructure (cycleDigraph n)
  rw [isSyntacticallyRigidOver_iff]
  let shift : ℕ → Fin n := Nat.rec a (fun _ acc ↦ acc + 1)
  have hstep : ∀ k : ℕ, shift k ∈ Language.graph.dcl (Fin n) ({a} : Set (Fin n)) := by
    intro k
    induction k with
    | zero =>
      exact (Language.graph.dcl (Fin n)).le_closure ({a} : Set (Fin n)) (Set.mem_singleton a)
    | succ k ih =>
      have hsub : ({shift k} : Set (Fin n)) ⊆ Language.graph.dcl (Fin n) {a} :=
        Set.singleton_subset_iff.mpr ih
      have hmem : shift k + 1 ∈ Language.graph.dcl (Fin n) (Language.graph.dcl (Fin n) {a}) :=
        (Language.graph.dcl (Fin n)).monotone hsub (succ_mem_dcl_cycleDigraph (shift k))
      rw [(Language.graph.dcl (Fin n)).idempotent] at hmem
      exact hmem
  have hshift_add : ∀ (m : ℕ) (hm : m < n), shift m = a + ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; simp [shift]
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hsucc : (⟨m + 1, hm⟩ : Fin n) = ⟨m, hm'⟩ + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
      calc shift (m + 1) = shift m + 1 := rfl
        _ = (a + ⟨m, hm'⟩) + 1 := by rw [ih hm']
        _ = a + (⟨m, hm'⟩ + 1) := add_assoc _ _ _
        _ = a + ⟨m + 1, hm⟩ := by rw [← hsucc]
  refine Set.eq_univ_of_forall fun y ↦ ?_
  have hy : shift (y - a).1 = y := by
    rw [hshift_add (y - a).1 (y - a).2]
    exact add_sub_cancel a y
  exact hy ▸ hstep (y - a).1

private lemma not_isSemanticallyRigid_cycleDigraph {n : ℕ} (hn : 2 ≤ n) :
    ¬ @IsSemanticallyRigid Language.graph (Fin n) (digraphStructure (cycleDigraph n)) := by
  let _ : Language.graph.Structure (Fin n) := digraphStructure (cycleDigraph n)
  have _ : NeZero n := ⟨by omega⟩
  rw [isSemanticallyRigid_iff_forall]
  intro h
  let f : Fin n ≃[Language.graph] Fin n :=
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i - 1
      left_inv := fun i ↦ add_sub_cancel_right i 1
      right_inv := fun i ↦ sub_add_cancel i 1
      map_fun' := fun fn _ ↦ Empty.elim fn
      map_rel' := fun {m} r x ↦ match m, r with
        | 2, .adj => by
          change (cycleDigraph n).Adj ((fun i ↦ i + 1) (x 0)) ((fun i ↦ i + 1) (x 1)) ↔
            (cycleDigraph n).Adj (x 0) (x 1)
          rw [cycleDigraph_adj, cycleDigraph_adj]
          exact ⟨fun h1 ↦ add_right_cancel h1, fun h1 ↦ by rw [h1]⟩ }
  have h0 : f 0 = 0 := h f 0
  have h10 : (1 : Fin n) = 0 := by
    have : (0 : Fin n) + 1 = 0 := h0
    rwa [zero_add] at this
  have : (1 : Fin n).1 = (0 : Fin n).1 := congrArg Fin.val h10
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at this

/-- Any directed cycle of length `n ≥ 2` has rigidity tetrad `(1, 1, 1, 1)`. -/
theorem deg4_cycleDigraph_eq_one {n : ℕ} (hn : 2 ≤ n) :
    @deg4 Language.graph (Fin n) (digraphStructure (cycleDigraph n)) = (1, 1, 1, 1) := by
  let _ : Language.graph.Structure (Fin n) := digraphStructure (cycleDigraph n)
  have _ : NeZero n := ⟨by omega⟩
  have hle_fs : degForallSynt Language.graph (Fin n) ≤ 1 := by
    rw [degForallSynt_eq]
    refine rigidityDeg_le_of_isNRigid ((isNRigid_forallQ .synt 1).mpr fun A hA ↦ ?_)
    obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp hA
    exact (isRigidOver_synt {a}).mpr (isSyntacticallyRigidOver_cycleDigraph_singleton a)
  have hge_es : 1 ≤ degExistsSem Language.graph (Fin n) := by
    have hne0 : degExistsSem Language.graph (Fin n) ≠ 0 := by
      rw [degExistsSem_eq, ne_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem,
        ← isSemanticallyRigid_iff]
      exact not_isSemanticallyRigid_cycleDigraph hn
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
  have h1 : degExistsSem Language.graph (Fin n) = 1 :=
    le_antisymm (degExistsSem_le_degForallSem.trans (degForallSem_le_degForallSynt.trans hle_fs))
      hge_es
  have h2 : degExistsSynt Language.graph (Fin n) = 1 :=
    le_antisymm (degExistsSynt_le_degForallSynt.trans hle_fs)
      (hge_es.trans degExistsSem_le_degExistsSynt)
  have h3 : degForallSem Language.graph (Fin n) = 1 :=
    le_antisymm (degForallSem_le_degForallSynt.trans hle_fs)
      (hge_es.trans degExistsSem_le_degForallSem)
  have h4 : degForallSynt Language.graph (Fin n) = 1 :=
    le_antisymm hle_fs (hge_es.trans (degExistsSem_le_degForallSem.trans
      degForallSem_le_degForallSynt))
  rw [deg4_def, h1, h2, h3, h4]

/-- A directed cycle of length `1` has only one vertex, so it is rigid and has rigidity tetrad
`(0, 0, 0, 0)`. -/
theorem deg4_cycleDigraph_one :
    @deg4 Language.graph (Fin 1) (digraphStructure (cycleDigraph 1)) = (0, 0, 0, 0) := by
  let _ : Language.graph.Structure (Fin 1) := digraphStructure (cycleDigraph 1)
  have hrig : IsSyntacticallyRigid Language.graph (Fin 1) := by
    rw [isSyntacticallyRigid_iff_dcl_empty]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [mem_dcl_iff, Set.Definable₁]
    have hx : ({x} : Set (Fin 1)) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x
    rw [hx]
    exact Set.definable_univ
  exact deg4_eq_zero_of_isSyntacticallyRigid hrig

end Example2_9

end Papers.arxiv_2307_13228
