module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Decompositions of \(q\)-Matroids Using Cyclic Flats", arXiv:2302.02260,
   https://arxiv.org/abs/2302.02260, DOI: https://doi.org/10.1137/23m156358x. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Irreducible
public import PaperLib.Combinatorics.QMatroid.PartialSpread
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness

/-!
# Low-Dimensional Q-Matroid Classification and 4-Dimensional Partial 2-Spread Characterization

This module formalizes the low-dimensional classification results from Section 7 of
Gluesing-Luerssen and Jany (2023):

1. **Low-dimensional fullness and equivalence invariants**: non-fullness in dimension 1,
   uniqueness of full $q$-matroids in dimension 2 ($\mathcal{U}_{1,2}$), characterization of full
   $q$-matroids in dimension 3 ($\mathcal{U}_{1,3}$ and $\mathcal{U}_{2,3}$), and
   linear-equivalence invariance of the triple
   $(\mathrm{rk}(E), \dim \mathrm{cl}(0), \dim \mathrm{cyc}(E))$.
2. **3-dimensional classification**: characterization of irreducible 3-dimensional $q$-matroids
   over any field `F` as $\mathcal{U}_{1,3}$ and $\mathcal{U}_{2,3}$, construction of the 8
   canonical direct-sum types (independent of field size), proof that every 3-dimensional
   $q$-matroid is linearly equivalent to a unique type, and pairwise non-equivalence via the
   invariant triple.
3. **4-dimensional rank-1 and rank-3 irreducible $q$-matroids**: uniqueness of
   $\mathcal{U}_{1,4}$ and (by duality) $\mathcal{U}_{3,4}$.
4. **4-dimensional rank-2 partial 2-spread characterization**: irreducibility criterion for
   `QMatroid.ofPartialTwoSpread` (and explicit equivalence with
   $\mathcal{U}_{1,2} \oplus \mathcal{U}_{1,2}$ when the partial 2-spread has size 2),
   cyclic-flat lattice and cardinality formulas, converse classification of irreducible rank-2
   $q$-matroids in dimension 4, uniqueness of $\mathcal{U}_{2,4}$ among irreducible rank-2
   $q$-matroids with 2 cyclic flats, and bijective / cyclic-flat order equivalence for
   equal-sized partial 2-spreads.

## Main declarations

- Low-dimensional fullness and invariants: `dim_one_not_isFull`,
  `dim_two_isFull_iff_eq_uniform_one`, `dim_three_isFull_iff_eq_uniform`,
  `isEquiv_invariant_triple`.
- 3-dimensional classification: `dim_three_isIrreducible_iff_eq_uniform`,
  `dim_three_isIrreducible_iff_isEquiv_uniform`, `dim3Type000`–`dim3Type111`,
  `dim3Type000_def`–`dim3Type111_def`, `dim3Space`, `dim3Types`, `dim3InvariantTriple`,
  `dim3Types_invariant_triple`, `dim_three_types_pairwise_not_isEquiv`,
  `dim_three_classification`, `dim_three_classification_existsUnique`.
- 4-dimensional rank-1 and rank-3 irreducibles: `dim_four_isIrreducible_of_rank_one_iff`,
  `dim_four_isIrreducible_of_rank_three_iff`.
- 4-dimensional rank-2 partial 2-spread $q$-matroids: `ofPartialTwoSpread_isFull`,
  `ofPartialTwoSpread_isEquiv_uniform_directSum_of_pair`, `ofPartialTwoSpread_isIrreducible_iff`,
  `ofPartialTwoSpread_isIrreducible_iff_ncard_ne_two`, `ofPartialTwoSpread_card_cyclicFlat`,
  `prop_dim4_a`, `prop_dim4_b`, `prop_dim4_b_card_le`, `prop_dim4_c_cyclicFlat`, `prop_dim4_c`,
  `prop_dim4_d`, `witness_zmod_two_dim4_spread_irreducible`,
  `witness_zmod_two_dim4_pair_reducible`.

## Source correspondence

In `DirectSumCyclicFlats1.tex` (Section 7, lines 1984–2060):
- `\label{E-ClassDim3}` (lines 1987–2003): `dim_three_isIrreducible_iff_eq_uniform`,
  `dim_three_isIrreducible_iff_isEquiv_uniform`, `dim3Type000`–`dim3Type111`, `dim3Types`,
  `dim3Types_invariant_triple`, `dim_three_types_pairwise_not_isEquiv`,
  `dim_three_classification`, `dim_three_classification_existsUnique`.
- 4-dimensional rank-1 / rank-3 remark (lines 2006–2008):
  `dim_four_isIrreducible_of_rank_one_iff`, `dim_four_isIrreducible_of_rank_three_iff`.
- `\label{P-Dim4}` (a)–(d) (lines 2018–2060): `ofPartialTwoSpread_isIrreducible_iff`,
  `ofPartialTwoSpread_isEquiv_uniform_directSum_of_pair`,
  `ofPartialTwoSpread_isIrreducible_iff_ncard_ne_two`, `prop_dim4_a`, `prop_dim4_b`,
  `prop_dim4_b_card_le`, `prop_dim4_c_cyclicFlat`, `prop_dim4_c`, `prop_dim4_d`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02260

open Submodule

/-! ### 1. Low-Dimensional Fullness and Linear-Equivalence Invariants -/

section LowDimHelpers

variable {F E E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

private lemma finrank_submodule_prod (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    Module.finrank F ↥(V₁.prod V₂) = Module.finrank F V₁ + Module.finrank F V₂ :=
  (V₁.prodEquiv V₂).finrank_eq.trans (Module.finrank_prod (R := F))

private noncomputable def linearEquivOfFinrankEq (h : Module.finrank F E₁ = Module.finrank F E₂) :
    E₁ ≃ₗ[F] E₂ :=
  ((Module.finBasis F E₁).equivFun.trans
    (LinearEquiv.funCongrLeft F F (finCongr h.symm))).trans (Module.finBasis F E₂).equivFun.symm

private noncomputable def uniformEquivOfFinrankEq (k : ℕ)
    (h : Module.finrank F E₁ = Module.finrank F E₂) :
    (QMatroid.uniform F E₁ k).Equiv (QMatroid.uniform F E₂ k) :=
  let e := linearEquivOfFinrankEq (F := F) h
  { toLinearEquiv := e
    map_rk' := fun V ↦ by
      rw [QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply,
        (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq] }

private lemma uniform_isEquiv_of_finrank_eq (k : ℕ)
    (h : Module.finrank F E₁ = Module.finrank F E₂) :
    (QMatroid.uniform F E₁ k).IsEquiv (QMatroid.uniform F E₂ k) :=
  ⟨uniformEquivOfFinrankEq k h⟩

private lemma eq_uniform_of_isEquiv_uniform {M : QMatroid F E₁} {k : ℕ}
    (h : M.IsEquiv (QMatroid.uniform F E₂ k)) : M = QMatroid.uniform F E₁ k := by
  obtain ⟨e⟩ := h
  refine QMatroid.ext_rk fun V ↦ ?_
  have hrk := e.map_rk V
  rw [QMatroid.uniform_rk_apply,
    ← (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
      e.toLinearEquiv.injective V).finrank_eq] at hrk
  rw [QMatroid.uniform_rk_apply, ← hrk]

private lemma directSum_isEquiv_left_of_finrank_zero (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (h0 : Module.finrank F E₂ = 0) : (M₁.directSum M₂).IsEquiv M₁ := by
  have hzero : ∀ y : E₂, y = 0 := fun y ↦ by
    have htop : (⊤ : Submodule F E₂) = ⊥ := Submodule.finrank_eq_zero.mp (by rwa [finrank_top])
    exact (Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top : y ∈ (⊥ : Submodule F E₂))
  let e : (E₁ × E₂) ≃ₗ[F] E₁ :=
    { toLinearMap := LinearMap.fst F E₁ E₂
      invFun := fun x ↦ (x, 0)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (hzero y).symm
      right_inv := fun _ ↦ rfl }
  refine ⟨{ toLinearEquiv := e, map_rk' := fun V ↦ ?_ }⟩
  have hV : V = (V.map e.toLinearMap).prod (⊥ : Submodule F E₂) := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_prod, Submodule.mem_map, Submodule.mem_bot]
    refine ⟨fun hxy ↦ ⟨⟨(x, y), hxy, rfl⟩, hzero y⟩, ?_⟩
    rintro ⟨⟨⟨x', y'⟩, hxy', hx⟩, hy⟩
    have hx' : x' = x := hx
    have hy' : y' = y := (hzero y').trans hy.symm
    rwa [← hx', ← hy']
  conv_rhs => rw [hV]
  rw [QMatroid.directSum_rk_prod, M₂.rk_bot, add_zero]

private lemma directSum_isEquiv_right_of_finrank_zero (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (h0 : Module.finrank F E₁ = 0) : (M₁.directSum M₂).IsEquiv M₂ :=
  (M₁.directSum_comm_isEquiv M₂).trans (directSum_isEquiv_left_of_finrank_zero M₂ M₁ h0)

private lemma uniform_closure_bot_eq_bot {k : ℕ} (hk : 0 < k) :
    (QMatroid.uniform F E k).closure ⊥ = ⊥ :=
  (QMatroid.closure_bot_eq_bot_iff _).mpr fun V hV ↦ by
    rw [QMatroid.uniform_rk_apply, hV]; omega

private lemma uniform_closure_bot_zero : (QMatroid.uniform F E 0).closure ⊥ = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by simp [QMatroid.mem_closure_iff]

private lemma uniform_cyc_top_eq_top {k : ℕ} (hk : k < Module.finrank F E) :
    (QMatroid.uniform F E k).cyc ⊤ = ⊤ :=
  (QMatroid.cyc_top_eq_top_iff _).mpr fun V hV ↦ by
    rw [QMatroid.uniform_rk_apply, QMatroid.uniform_rank]; omega

private lemma uniform_cyc_top_eq_bot {k : ℕ} (hk : Module.finrank F E ≤ k) :
    (QMatroid.uniform F E k).cyc ⊤ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  by_contra hx0
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (F ∙ x)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ x) W
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    finrank_span_singleton hx0] at hdim
  have hrk := hx.2 W le_top (by rw [sup_comm, hcompl.sup_eq_top])
  rw [QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply, finrank_top] at hrk
  omega

omit [FiniteDimensional F E] in
private lemma finrank_eq_of_submodule_eq {S T : Submodule F E} (h : S = T) :
    Module.finrank F S = Module.finrank F T := by
  subst h; rfl

private lemma uniform_finrank_closure_bot_zero :
    Module.finrank F ((QMatroid.uniform F E 0).closure ⊥) = Module.finrank F E :=
  (finrank_eq_of_submodule_eq (uniform_closure_bot_zero (F := F) (E := E))).trans
    (finrank_top F E)

private lemma uniform_finrank_closure_bot_of_pos {k : ℕ} (hk : 0 < k) :
    Module.finrank F ((QMatroid.uniform F E k).closure ⊥) = 0 :=
  (finrank_eq_of_submodule_eq (uniform_closure_bot_eq_bot (F := F) (E := E) hk)).trans
    (finrank_bot F E)

private lemma uniform_finrank_cyc_top_of_lt {k : ℕ} (hk : k < Module.finrank F E) :
    Module.finrank F ((QMatroid.uniform F E k).cyc ⊤) = Module.finrank F E :=
  (finrank_eq_of_submodule_eq (uniform_cyc_top_eq_top (F := F) (E := E) hk)).trans
    (finrank_top F E)

private lemma uniform_finrank_cyc_top_of_le {k : ℕ} (hk : Module.finrank F E ≤ k) :
    Module.finrank F ((QMatroid.uniform F E k).cyc ⊤) = 0 :=
  (finrank_eq_of_submodule_eq (uniform_cyc_top_eq_bot (F := F) (E := E) hk)).trans
    (finrank_bot F E)

/-- No $q$-matroid on a `1`-dimensional ground space is full. -/
theorem dim_one_not_isFull {M : QMatroid F E} (hdim : Module.finrank F E = 1) : ¬ M.IsFull := by
  intro hfull
  have hrk_top : M.rank = 1 := by
    rw [QMatroid.rank_def]
    exact (QMatroid.closure_bot_eq_bot_iff M).mp hfull.closure_bot ⊤ (by rw [finrank_top, hdim])
  have hrk_bot : M.rk ⊥ = M.rank :=
    (QMatroid.cyc_top_eq_top_iff M).mp hfull.cyc_top ⊥ (by rw [finrank_bot, hdim])
  rw [M.rk_bot, hrk_top] at hrk_bot
  exact Nat.zero_ne_one hrk_bot

/-- A $q$-matroid on a `2`-dimensional ground space is full iff it equals
`QMatroid.uniform F E 1`. -/
theorem dim_two_isFull_iff_eq_uniform_one {M : QMatroid F E} (hdim : Module.finrank F E = 2) :
    M.IsFull ↔ M = QMatroid.uniform F E 1 := by
  constructor
  · intro hfull
    have h1 := (QMatroid.closure_bot_eq_bot_iff M).mp hfull.closure_bot
    have hcod := (QMatroid.cyc_top_eq_top_iff M).mp hfull.cyc_top
    obtain ⟨L, -, hL1⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F E)
      (by rw [finrank_top, hdim]; omega : 1 ≤ Module.finrank F (⊤ : Submodule F E))
    have hrank : M.rank = 1 := (hcod L (by omega)).symm.trans (h1 L hL1)
    refine QMatroid.ext_rk fun V ↦ ?_
    have hle : Module.finrank F V ≤ 2 := hdim ▸ Submodule.finrank_le V
    rw [QMatroid.uniform_rk_apply]
    by_cases h0 : Module.finrank F V = 0
    · rw [finrank_eq_zero.mp h0, M.rk_bot, finrank_bot]; decide
    · by_cases h1V : Module.finrank F V = 1
      · rw [h1 V h1V, h1V]; decide
      · have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
        rw [htop, M.rk_top, hrank, finrank_top, hdim]; decide
  · rintro rfl
    exact ⟨uniform_closure_bot_eq_bot Nat.one_pos, uniform_cyc_top_eq_top (by omega)⟩

/-- A $q$-matroid on a `3`-dimensional ground space is full iff it equals `QMatroid.uniform F E 1`
or `QMatroid.uniform F E 2`. -/
theorem dim_three_isFull_iff_eq_uniform {M : QMatroid F E} (hdim : Module.finrank F E = 3) :
    M.IsFull ↔ M = QMatroid.uniform F E 1 ∨ M = QMatroid.uniform F E 2 := by
  constructor
  · intro hfull
    have h1 := (QMatroid.closure_bot_eq_bot_iff M).mp hfull.closure_bot
    have h2 := (QMatroid.cyc_top_eq_top_iff M).mp hfull.cyc_top
    obtain ⟨H, -, hH2⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F E)
      (by rw [finrank_top, hdim]; omega : 2 ≤ Module.finrank F (⊤ : Submodule F E))
    obtain ⟨L, hLH, hL1⟩ := Submodule.exists_le_and_finrank_eq H (by omega : 1 ≤ Module.finrank F H)
    have hge : 1 ≤ M.rank := by
      have := M.rk_mono hLH
      rw [h1 L hL1, h2 H (by omega)] at this
      exact this
    have hle : M.rank ≤ 2 := by
      have := M.rk_le_finrank H
      rw [h2 H (by omega), hH2] at this
      exact this
    have hcase : M.rank = 1 ∨ M.rank = 2 := by omega
    rcases hcase with hrk | hrk
    · left
      refine QMatroid.ext_rk fun V ↦ ?_
      have hVle : Module.finrank F V ≤ 3 := hdim ▸ Submodule.finrank_le V
      rw [QMatroid.uniform_rk_apply]
      by_cases h0 : Module.finrank F V = 0
      · rw [finrank_eq_zero.mp h0, M.rk_bot, finrank_bot]; decide
      · by_cases h1V : Module.finrank F V = 1
        · rw [h1 V h1V, h1V]; decide
        · by_cases h2V : Module.finrank F V = 2
          · rw [h2 V (by omega), hrk, h2V]; decide
          · have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
            rw [htop, M.rk_top, hrk, finrank_top, hdim]; decide
    · right
      refine QMatroid.ext_rk fun V ↦ ?_
      have hVle : Module.finrank F V ≤ 3 := hdim ▸ Submodule.finrank_le V
      rw [QMatroid.uniform_rk_apply]
      by_cases h0 : Module.finrank F V = 0
      · rw [finrank_eq_zero.mp h0, M.rk_bot, finrank_bot]; decide
      · by_cases h1V : Module.finrank F V = 1
        · rw [h1 V h1V, h1V]; decide
        · by_cases h2V : Module.finrank F V = 2
          · rw [h2 V (by omega), hrk, h2V]; decide
          · have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
            rw [htop, M.rk_top, hrk, finrank_top, hdim]; decide
  · rintro (rfl | rfl)
    · exact ⟨uniform_closure_bot_eq_bot Nat.one_pos, uniform_cyc_top_eq_top (by omega)⟩
    · exact ⟨uniform_closure_bot_eq_bot (by decide), uniform_cyc_top_eq_top (by omega)⟩

/-- Linearly equivalent $q$-matroids share the invariant triple
`(M.rank, Module.finrank F (M.closure ⊥), Module.finrank F (M.cyc ⊤))`. -/
theorem isEquiv_invariant_triple {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (h : M₁.IsEquiv M₂) :
    (M₁.rank, Module.finrank F (M₁.closure ⊥), Module.finrank F (M₁.cyc ⊤)) =
      (M₂.rank, Module.finrank F (M₂.closure ⊥), Module.finrank F (M₂.cyc ⊤)) := by
  obtain ⟨e⟩ := h
  have hcl : M₂.closure ⊥ = (M₁.closure ⊥).map e.toLinearEquiv.toLinearMap := by
    simpa only [Submodule.map_bot] using e.map_closure ⊥
  have hcyc : M₂.cyc ⊤ = (M₁.cyc ⊤).map e.toLinearEquiv.toLinearMap := by
    simpa only [Submodule.map_top, LinearEquiv.range] using e.map_cyc ⊤
  refine Prod.ext e.rank_eq (Prod.ext ?_ ?_)
  · rw [hcl]
    exact (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
      e.toLinearEquiv.injective (M₁.closure ⊥)).finrank_eq
  · rw [hcyc]
    exact (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
      e.toLinearEquiv.injective (M₁.cyc ⊤)).finrank_eq

end LowDimHelpers

/-! ### 2. Classification of 3-Dimensional Q-Matroids -/

section DimThreeTypes

universe u

/-- Rank-`0` canonical 3-dimensional $q$-matroid `U_{0,1} ⊕ U_{0,1} ⊕ U_{0,1}`. -/
noncomputable def dim3Type000 (F : Type u) [DivisionRing F] :
    QMatroid F ((Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)) :=
  (QMatroid.uniform F (Fin 1 → F) 0).directSum
    ((QMatroid.uniform F (Fin 1 → F) 0).directSum (QMatroid.uniform F (Fin 1 → F) 0))

/-- Rank-`1` canonical 3-dimensional $q$-matroid `U_{0,1} ⊕ U_{0,1} ⊕ U_{1,1}`. -/
noncomputable def dim3Type001 (F : Type u) [DivisionRing F] :
    QMatroid F ((Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)) :=
  (QMatroid.uniform F (Fin 1 → F) 0).directSum
    ((QMatroid.uniform F (Fin 1 → F) 0).directSum (QMatroid.uniform F (Fin 1 → F) 1))

/-- Rank-`1` canonical 3-dimensional $q$-matroid `U_{0,1} ⊕ U_{1,2}`. -/
noncomputable def dim3Type012 (F : Type u) [DivisionRing F] :
    QMatroid F ((Fin 1 → F) × (Fin 2 → F)) :=
  (QMatroid.uniform F (Fin 1 → F) 0).directSum (QMatroid.uniform F (Fin 2 → F) 1)

/-- Rank-`1` canonical 3-dimensional irreducible $q$-matroid `U_{1,3}`. -/
noncomputable def dim3Type13 (F : Type u) [DivisionRing F] : QMatroid F (Fin 3 → F) :=
  QMatroid.uniform F (Fin 3 → F) 1

/-- Rank-`2` canonical 3-dimensional $q$-matroid `U_{0,1} ⊕ U_{1,1} ⊕ U_{1,1}`. -/
noncomputable def dim3Type011 (F : Type u) [DivisionRing F] :
    QMatroid F ((Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)) :=
  (QMatroid.uniform F (Fin 1 → F) 0).directSum
    ((QMatroid.uniform F (Fin 1 → F) 1).directSum (QMatroid.uniform F (Fin 1 → F) 1))

/-- Rank-`2` canonical 3-dimensional $q$-matroid `U_{1,1} ⊕ U_{1,2}`. -/
noncomputable def dim3Type112 (F : Type u) [DivisionRing F] :
    QMatroid F ((Fin 1 → F) × (Fin 2 → F)) :=
  (QMatroid.uniform F (Fin 1 → F) 1).directSum (QMatroid.uniform F (Fin 2 → F) 1)

/-- Rank-`2` canonical 3-dimensional irreducible $q$-matroid `U_{2,3}`. -/
noncomputable def dim3Type23 (F : Type u) [DivisionRing F] : QMatroid F (Fin 3 → F) :=
  QMatroid.uniform F (Fin 3 → F) 2

/-- Rank-`3` canonical 3-dimensional $q$-matroid `U_{1,1} ⊕ U_{1,1} ⊕ U_{1,1}`. -/
noncomputable def dim3Type111 (F : Type u) [DivisionRing F] :
    QMatroid F ((Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)) :=
  (QMatroid.uniform F (Fin 1 → F) 1).directSum
    ((QMatroid.uniform F (Fin 1 → F) 1).directSum (QMatroid.uniform F (Fin 1 → F) 1))

/-- Ambient 3-dimensional vector spaces for the `Fin 8`-indexed family of canonical types. -/
abbrev dim3Space (F : Type u) : Fin 8 → Type u
  | 0 => (Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)
  | 1 => (Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)
  | 2 => (Fin 1 → F) × (Fin 2 → F)
  | 3 => Fin 3 → F
  | 4 => (Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)
  | 5 => (Fin 1 → F) × (Fin 2 → F)
  | 6 => Fin 3 → F
  | 7 => (Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)

/-- Additive commutative group instance on `dim3Space F i`. -/
@[reducible] instance instAddCommGroupDim3Space (F : Type u) [DivisionRing F] :
    ∀ i : Fin 8, AddCommGroup (dim3Space F i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance
  | 3 => inferInstance
  | 4 => inferInstance
  | 5 => inferInstance
  | 6 => inferInstance
  | 7 => inferInstance

/-- Left `F`-module instance on `dim3Space F i`. -/
@[reducible] instance instModuleDim3Space (F : Type u) [DivisionRing F] :
    ∀ i : Fin 8, Module F (dim3Space F i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance
  | 3 => inferInstance
  | 4 => inferInstance
  | 5 => inferInstance
  | 6 => inferInstance
  | 7 => inferInstance

/-- Finite-dimensionality instance on `dim3Space F i`. -/
instance instFiniteDimensionalDim3Space (F : Type u) [DivisionRing F] :
    ∀ i : Fin 8, FiniteDimensional F (dim3Space F i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance
  | 3 => inferInstance
  | 4 => inferInstance
  | 5 => inferInstance
  | 6 => inferInstance
  | 7 => inferInstance

/-- The `Fin 8`-indexed family of all 8 canonical 3-dimensional $q$-matroids over `F`. -/
noncomputable def dim3Types (F : Type u) [DivisionRing F] :
    (i : Fin 8) → QMatroid F (dim3Space F i)
  | 0 => dim3Type000 F
  | 1 => dim3Type001 F
  | 2 => dim3Type012 F
  | 3 => dim3Type13 F
  | 4 => dim3Type011 F
  | 5 => dim3Type112 F
  | 6 => dim3Type23 F
  | 7 => dim3Type111 F

/-- Unfolded definition of `dim3Type000`. -/
theorem dim3Type000_def (F : Type u) [DivisionRing F] :
    dim3Type000 F = (QMatroid.uniform F (Fin 1 → F) 0).directSum
      ((QMatroid.uniform F (Fin 1 → F) 0).directSum (QMatroid.uniform F (Fin 1 → F) 0)) := rfl

/-- Unfolded definition of `dim3Type001`. -/
theorem dim3Type001_def (F : Type u) [DivisionRing F] :
    dim3Type001 F = (QMatroid.uniform F (Fin 1 → F) 0).directSum
      ((QMatroid.uniform F (Fin 1 → F) 0).directSum (QMatroid.uniform F (Fin 1 → F) 1)) := rfl

/-- Unfolded definition of `dim3Type012`. -/
theorem dim3Type012_def (F : Type u) [DivisionRing F] :
    dim3Type012 F =
      (QMatroid.uniform F (Fin 1 → F) 0).directSum (QMatroid.uniform F (Fin 2 → F) 1) := rfl

/-- Unfolded definition of `dim3Type13`. -/
theorem dim3Type13_def (F : Type u) [DivisionRing F] :
    dim3Type13 F = QMatroid.uniform F (Fin 3 → F) 1 := rfl

/-- Unfolded definition of `dim3Type011`. -/
theorem dim3Type011_def (F : Type u) [DivisionRing F] :
    dim3Type011 F = (QMatroid.uniform F (Fin 1 → F) 0).directSum
      ((QMatroid.uniform F (Fin 1 → F) 1).directSum (QMatroid.uniform F (Fin 1 → F) 1)) := rfl

/-- Unfolded definition of `dim3Type112`. -/
theorem dim3Type112_def (F : Type u) [DivisionRing F] :
    dim3Type112 F =
      (QMatroid.uniform F (Fin 1 → F) 1).directSum (QMatroid.uniform F (Fin 2 → F) 1) := rfl

/-- Unfolded definition of `dim3Type23`. -/
theorem dim3Type23_def (F : Type u) [DivisionRing F] :
    dim3Type23 F = QMatroid.uniform F (Fin 3 → F) 2 := rfl

/-- Unfolded definition of `dim3Type111`. -/
theorem dim3Type111_def (F : Type u) [DivisionRing F] :
    dim3Type111 F = (QMatroid.uniform F (Fin 1 → F) 1).directSum
      ((QMatroid.uniform F (Fin 1 → F) 1).directSum (QMatroid.uniform F (Fin 1 → F) 1)) := rfl

/-- The invariant triple $(\mathrm{rk}(E), \dim \mathrm{cl}(0), \dim \mathrm{cyc}(E))$ for each
of the 8 canonical 3-dimensional types. -/
def dim3InvariantTriple : Fin 8 → ℕ × ℕ × ℕ
  | 0 => (0, 3, 3)
  | 1 => (1, 2, 2)
  | 2 => (1, 1, 3)
  | 3 => (1, 0, 3)
  | 4 => (2, 1, 1)
  | 5 => (2, 0, 2)
  | 6 => (2, 0, 3)
  | 7 => (3, 0, 0)

private lemma directSum_finrank_closure_bot {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    Module.finrank F ((M₁.directSum M₂).closure ⊥) =
      Module.finrank F (M₁.closure ⊥) + Module.finrank F (M₂.closure ⊥) :=
  (finrank_eq_of_submodule_eq (QMatroid.directSum_closure_bot M₁ M₂)).trans
    (finrank_submodule_prod _ _)

private lemma directSum_finrank_cyc_top {F E₁ E₂ : Type*} [Field F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    Module.finrank F ((M₁.directSum M₂).cyc ⊤) =
      Module.finrank F (M₁.cyc ⊤) + Module.finrank F (M₂.cyc ⊤) :=
  (finrank_eq_of_submodule_eq (QMatroid.directSum_cyc_top M₁ M₂)).trans
    (finrank_submodule_prod _ _)

/-- Invariant triple `(0, 3, 3)` for `dim3Type000 F`. -/
theorem dim3Type000_invariant_triple (F : Type*) [Field F] :
    ((dim3Type000 F).rank, Module.finrank F ((dim3Type000 F).closure ⊥),
      Module.finrank F ((dim3Type000 F).cyc ⊤)) = (0, 3, 3) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type000]
  · rw [dim3Type000, directSum_finrank_closure_bot, directSum_finrank_closure_bot,
      uniform_finrank_closure_bot_zero, Module.finrank_fin_fun]
  · rw [dim3Type000, directSum_finrank_cyc_top, directSum_finrank_cyc_top,
      uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      Module.finrank_fin_fun]

/-- Invariant triple `(1, 2, 2)` for `dim3Type001 F`. -/
theorem dim3Type001_invariant_triple (F : Type*) [Field F] :
    ((dim3Type001 F).rank, Module.finrank F ((dim3Type001 F).closure ⊥),
      Module.finrank F ((dim3Type001 F).cyc ⊤)) = (1, 2, 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type001]
  · rw [dim3Type001, directSum_finrank_closure_bot, directSum_finrank_closure_bot,
      uniform_finrank_closure_bot_zero, uniform_finrank_closure_bot_of_pos Nat.one_pos,
      Module.finrank_fin_fun]
  · rw [dim3Type001, directSum_finrank_cyc_top, directSum_finrank_cyc_top,
      uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      uniform_finrank_cyc_top_of_le (by rw [Module.finrank_fin_fun]), Module.finrank_fin_fun]

/-- Invariant triple `(1, 1, 3)` for `dim3Type012 F`. -/
theorem dim3Type012_invariant_triple (F : Type*) [Field F] :
    ((dim3Type012 F).rank, Module.finrank F ((dim3Type012 F).closure ⊥),
      Module.finrank F ((dim3Type012 F).cyc ⊤)) = (1, 1, 3) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type012]
  · rw [dim3Type012, directSum_finrank_closure_bot, uniform_finrank_closure_bot_zero,
      uniform_finrank_closure_bot_of_pos Nat.one_pos, Module.finrank_fin_fun]
  · rw [dim3Type012, directSum_finrank_cyc_top,
      uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- Invariant triple `(1, 0, 3)` for `dim3Type13 F`. -/
theorem dim3Type13_invariant_triple (F : Type*) [Field F] :
    ((dim3Type13 F).rank, Module.finrank F ((dim3Type13 F).closure ⊥),
      Module.finrank F ((dim3Type13 F).cyc ⊤)) = (1, 0, 3) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type13]
  · rw [dim3Type13, uniform_finrank_closure_bot_of_pos Nat.one_pos]
  · rw [dim3Type13, uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      Module.finrank_fin_fun]

/-- Invariant triple `(2, 1, 1)` for `dim3Type011 F`. -/
theorem dim3Type011_invariant_triple (F : Type*) [Field F] :
    ((dim3Type011 F).rank, Module.finrank F ((dim3Type011 F).closure ⊥),
      Module.finrank F ((dim3Type011 F).cyc ⊤)) = (2, 1, 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type011]
  · rw [dim3Type011, directSum_finrank_closure_bot, directSum_finrank_closure_bot,
      uniform_finrank_closure_bot_zero, uniform_finrank_closure_bot_of_pos Nat.one_pos,
      Module.finrank_fin_fun]
  · rw [dim3Type011, directSum_finrank_cyc_top, directSum_finrank_cyc_top,
      uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      uniform_finrank_cyc_top_of_le (by rw [Module.finrank_fin_fun]), Module.finrank_fin_fun]

/-- Invariant triple `(2, 0, 2)` for `dim3Type112 F`. -/
theorem dim3Type112_invariant_triple (F : Type*) [Field F] :
    ((dim3Type112 F).rank, Module.finrank F ((dim3Type112 F).closure ⊥),
      Module.finrank F ((dim3Type112 F).cyc ⊤)) = (2, 0, 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type112]
  · rw [dim3Type112, directSum_finrank_closure_bot,
      uniform_finrank_closure_bot_of_pos Nat.one_pos,
      uniform_finrank_closure_bot_of_pos Nat.one_pos]
  · rw [dim3Type112, directSum_finrank_cyc_top,
      uniform_finrank_cyc_top_of_le (by rw [Module.finrank_fin_fun]),
      uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      Module.finrank_fin_fun]

/-- Invariant triple `(2, 0, 3)` for `dim3Type23 F`. -/
theorem dim3Type23_invariant_triple (F : Type*) [Field F] :
    ((dim3Type23 F).rank, Module.finrank F ((dim3Type23 F).closure ⊥),
      Module.finrank F ((dim3Type23 F).cyc ⊤)) = (2, 0, 3) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type23]
  · rw [dim3Type23, uniform_finrank_closure_bot_of_pos (by decide)]
  · rw [dim3Type23, uniform_finrank_cyc_top_of_lt (by rw [Module.finrank_fin_fun]; decide),
      Module.finrank_fin_fun]

/-- Invariant triple `(3, 0, 0)` for `dim3Type111 F`. -/
theorem dim3Type111_invariant_triple (F : Type*) [Field F] :
    ((dim3Type111 F).rank, Module.finrank F ((dim3Type111 F).closure ⊥),
      Module.finrank F ((dim3Type111 F).cyc ⊤)) = (3, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dim3Type111]
  · rw [dim3Type111, directSum_finrank_closure_bot, directSum_finrank_closure_bot,
      uniform_finrank_closure_bot_of_pos Nat.one_pos]
  · rw [dim3Type111, directSum_finrank_cyc_top, directSum_finrank_cyc_top,
      uniform_finrank_cyc_top_of_le (by rw [Module.finrank_fin_fun])]

/-- Evaluation of the invariant triple across the indexed 8-type family `dim3Types F`. -/
theorem dim3Types_invariant_triple (F : Type*) [Field F] (i : Fin 8) :
    ((dim3Types F i).rank, Module.finrank F ((dim3Types F i).closure ⊥),
      Module.finrank F ((dim3Types F i).cyc ⊤)) = dim3InvariantTriple i := by
  fin_cases i <;> dsimp only [dim3Types, dim3InvariantTriple]
  · exact dim3Type000_invariant_triple F
  · exact dim3Type001_invariant_triple F
  · exact dim3Type012_invariant_triple F
  · exact dim3Type13_invariant_triple F
  · exact dim3Type011_invariant_triple F
  · exact dim3Type112_invariant_triple F
  · exact dim3Type23_invariant_triple F
  · exact dim3Type111_invariant_triple F

/-- All 8 canonical 3-dimensional $q$-matroid types are pairwise linearly non-equivalent. -/
theorem dim_three_types_pairwise_not_isEquiv (F : Type*) [Field F] {i j : Fin 8} (hne : i ≠ j) :
    ¬ (dim3Types F i).IsEquiv (dim3Types F j) := by
  intro hEq
  have ht := isEquiv_invariant_triple hEq
  rw [dim3Types_invariant_triple F i, dim3Types_invariant_triple F j] at ht
  have hinj : ∀ a b : Fin 8, dim3InvariantTriple a = dim3InvariantTriple b → a = b := by decide
  exact hne (hinj i j ht)

private lemma trivial_fin_two_isEquiv (F : Type*) [DivisionRing F] :
    (QMatroid.trivial F (Fin 2 → F)).IsEquiv
      ((QMatroid.uniform F (Fin 1 → F) 0).directSum (QMatroid.uniform F (Fin 1 → F) 0)) := by
  rw [← QMatroid.trivial_def, QMatroid.trivial_directSum_trivial, QMatroid.trivial_def,
    QMatroid.trivial_def]
  exact uniform_isEquiv_of_finrank_eq 0 (by simp [Module.finrank_prod])

private lemma trivial_fin_three_isEquiv (F : Type*) [DivisionRing F] :
    (QMatroid.trivial F (Fin 3 → F)).IsEquiv (dim3Type000 F) := by
  rw [dim3Type000, ← QMatroid.trivial_def, QMatroid.trivial_directSum_trivial,
    QMatroid.trivial_directSum_trivial, QMatroid.trivial_def, QMatroid.trivial_def]
  exact uniform_isEquiv_of_finrank_eq 0 (by simp [Module.finrank_prod])

private lemma free_fin_one_eq_uniform (F : Type*) [DivisionRing F] :
    QMatroid.free F (Fin 1 → F) = QMatroid.uniform F (Fin 1 → F) 1 := by
  rw [QMatroid.free_def, Module.finrank_fin_fun]

private lemma free_fin_two_isEquiv (F : Type*) [DivisionRing F] :
    (QMatroid.free F (Fin 2 → F)).IsEquiv
      ((QMatroid.uniform F (Fin 1 → F) 1).directSum (QMatroid.uniform F (Fin 1 → F) 1)) := by
  rw [← free_fin_one_eq_uniform, QMatroid.free_directSum_free, QMatroid.free_def,
    QMatroid.free_def]
  have hdim : Module.finrank F (Fin 2 → F) = Module.finrank F ((Fin 1 → F) × (Fin 1 → F)) := by
    simp [Module.finrank_prod]
  rw [hdim]
  exact uniform_isEquiv_of_finrank_eq _ hdim

private lemma free_fin_three_isEquiv (F : Type*) [DivisionRing F] :
    (QMatroid.free F (Fin 3 → F)).IsEquiv (dim3Type111 F) := by
  rw [dim3Type111, ← free_fin_one_eq_uniform, QMatroid.free_directSum_free,
    QMatroid.free_directSum_free, QMatroid.free_def, QMatroid.free_def]
  have hdim : Module.finrank F (Fin 3 → F) =
      Module.finrank F ((Fin 1 → F) × (Fin 1 → F) × (Fin 1 → F)) := by
    simp [Module.finrank_prod]
  rw [hdim]
  exact uniform_isEquiv_of_finrank_eq _ hdim

end DimThreeTypes

section DimThreeClassification

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Over any field `F`, the irreducible $q$-matroids on a `3`-dimensional space `E` are precisely
`QMatroid.uniform F E 1` and `QMatroid.uniform F E 2`. -/
theorem dim_three_isIrreducible_iff_eq_uniform {M : QMatroid F E}
    (hdim : Module.finrank F E = 3) :
    M.IsIrreducible ↔ M = QMatroid.uniform F E 1 ∨ M = QMatroid.uniform F E 2 := by
  constructor
  · intro hirr
    have hfull := (QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting
      (by omega : 1 < Module.finrank F E)).mp hirr |>.1
    exact (dim_three_isFull_iff_eq_uniform hdim).mp hfull
  · rintro (rfl | rfl)
    · exact QMatroid.uniform_isIrreducible 1 Nat.one_pos (by omega)
    · exact QMatroid.uniform_isIrreducible 2 (by decide) (by omega)

/-- Equivalence form of the 3-dimensional irreducibility classification: a $q$-matroid on a
`3`-dimensional space is irreducible iff it is linearly equivalent to `U_{1,3}` or `U_{2,3}`. -/
theorem dim_three_isIrreducible_iff_isEquiv_uniform {M : QMatroid F E}
    (hdim : Module.finrank F E = 3) :
    M.IsIrreducible ↔
      M.IsEquiv (QMatroid.uniform F (Fin 3 → F) 1) ∨
        M.IsEquiv (QMatroid.uniform F (Fin 3 → F) 2) := by
  have hdim3 : Module.finrank F E = Module.finrank F (Fin 3 → F) := by
    rw [Module.finrank_fin_fun, hdim]
  rw [dim_three_isIrreducible_iff_eq_uniform hdim]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (uniform_isEquiv_of_finrank_eq 1 hdim3)
    · exact Or.inr (uniform_isEquiv_of_finrank_eq 2 hdim3)
  · rintro (h | h)
    · exact Or.inl (eq_uniform_of_isEquiv_uniform h)
    · exact Or.inr (eq_uniform_of_isEquiv_uniform h)

/-- Complete classification of 3-dimensional $q$-matroids over any field `F`: every $q$-matroid
on a `3`-dimensional space is linearly equivalent to one of the 8 canonical direct-sum types. -/
theorem dim_three_classification {M : QMatroid F E} (hdim : Module.finrank F E = 3) :
    M.IsEquiv (dim3Type000 F) ∨ M.IsEquiv (dim3Type001 F) ∨ M.IsEquiv (dim3Type012 F) ∨
      M.IsEquiv (dim3Type13 F) ∨ M.IsEquiv (dim3Type011 F) ∨ M.IsEquiv (dim3Type112 F) ∨
      M.IsEquiv (dim3Type23 F) ∨ M.IsEquiv (dim3Type111 F) := by
  obtain ⟨E', _, _, _, M', hM'full, hEq⟩ := M.exists_splitOff_full
  set l := Module.finrank F (M.closure ⊥)
  set f := Module.finrank F E - Module.finrank F (M.cyc ⊤)
  set d := Module.finrank F E'
  have hsum : l + f + d = 3 := by
    have hf := hEq.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun, hdim] at hf
    omega
  have hd_ne_one : d ≠ 1 := fun h1 ↦ dim_one_not_isFull h1 hM'full
  have hcases : d = 0 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with hd0 | hd2 | hd3
  · have hEq' : M.IsEquiv ((QMatroid.trivial F (Fin l → F)).directSum
        (QMatroid.free F (Fin f → F))) :=
      hEq.trans (directSum_isEquiv_left_of_finrank_zero _ M' hd0)
    have hlf : (l = 3 ∧ f = 0) ∨ (l = 2 ∧ f = 1) ∨ (l = 1 ∧ f = 2) ∨ (l = 0 ∧ f = 3) := by omega
    rcases hlf with ⟨hl, hf⟩ | ⟨hl, hf⟩ | ⟨hl, hf⟩ | ⟨hl, hf⟩
    · left
      rw [hl, hf] at hEq'
      exact (hEq'.trans (directSum_isEquiv_left_of_finrank_zero _ _
        (by rw [Module.finrank_fin_fun]))).trans (trivial_fin_three_isEquiv F)
    · right; left
      rw [hl, hf] at hEq'
      refine hEq'.trans ?_
      rw [free_fin_one_eq_uniform]
      exact ((trivial_fin_two_isEquiv F).directSum (QMatroid.isEquiv_refl _)).trans
        (QMatroid.directSum_assoc_isEquiv _ _ _)
    · right; right; right; right; left
      rw [hl, hf] at hEq'
      refine hEq'.trans ?_
      rw [QMatroid.trivial_def]
      exact (QMatroid.isEquiv_refl _).directSum (free_fin_two_isEquiv F)
    · right; right; right; right; right; right; right
      rw [hl, hf] at hEq'
      exact (hEq'.trans (directSum_isEquiv_right_of_finrank_zero _ _
        (by rw [Module.finrank_fin_fun]))).trans (free_fin_three_isEquiv F)
  · have hd2' : Module.finrank F E' = 2 := hd2
    have hM'eq : M'.IsEquiv (QMatroid.uniform F (Fin 2 → F) 1) := by
      rw [(dim_two_isFull_iff_eq_uniform_one hd2').mp hM'full]
      exact uniform_isEquiv_of_finrank_eq 1 (by rw [Module.finrank_fin_fun, hd2'])
    have hlf : (l = 1 ∧ f = 0) ∨ (l = 0 ∧ f = 1) := by omega
    rcases hlf with ⟨hl, hf⟩ | ⟨hl, hf⟩
    · right; right; left
      rw [hl, hf] at hEq
      have hL := directSum_isEquiv_left_of_finrank_zero
        (QMatroid.trivial F (Fin 1 → F)) (QMatroid.free F (Fin 0 → F))
        (by rw [Module.finrank_fin_fun])
      conv_rhs at hL => rw [QMatroid.trivial_def]
      exact hEq.trans (hL.directSum hM'eq)
    · right; right; right; right; right; left
      rw [hl, hf] at hEq
      have hR := directSum_isEquiv_right_of_finrank_zero
        (QMatroid.trivial F (Fin 0 → F)) (QMatroid.free F (Fin 1 → F))
        (by rw [Module.finrank_fin_fun])
      conv_rhs at hR => rw [free_fin_one_eq_uniform]
      exact hEq.trans (hR.directSum hM'eq)
  · have hd3' : Module.finrank F E' = 3 := hd3
    have hl0 : l = 0 := by omega
    have hf0 : f = 0 := by omega
    rw [hl0, hf0] at hEq
    have hEq' : M.IsEquiv M' :=
      hEq.trans (directSum_isEquiv_right_of_finrank_zero _ M' (by simp [Module.finrank_prod]))
    rcases (dim_three_isFull_iff_eq_uniform hd3').mp hM'full with rfl | rfl
    · right; right; right; left
      exact hEq'.trans (uniform_isEquiv_of_finrank_eq 1 (by rw [Module.finrank_fin_fun, hd3']))
    · right; right; right; right; right; right; left
      exact hEq'.trans (uniform_isEquiv_of_finrank_eq 2 (by rw [Module.finrank_fin_fun, hd3']))

/-- Every 3-dimensional $q$-matroid over `F` is linearly equivalent to a unique member of
`dim3Types F`. -/
theorem dim_three_classification_existsUnique {M : QMatroid F E}
    (hdim : Module.finrank F E = 3) : ∃! i : Fin 8, M.IsEquiv (dim3Types F i) := by
  have hex : ∃ i : Fin 8, M.IsEquiv (dim3Types F i) := by
    rcases dim_three_classification (M := M) hdim with
      h | h | h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact dim_three_types_pairwise_not_isEquiv F hne (hj.symm.trans hi)

end DimThreeClassification

/-! ### 3. Irreducible Rank-1 and Rank-3 Q-Matroids in Dimension 4 -/

section DimFourRankOneThree

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- On a `4`-dimensional ground space, `QMatroid.uniform F E 1` is the unique irreducible
$q$-matroid of rank `1`. -/
theorem dim_four_isIrreducible_of_rank_one_iff {M : QMatroid F E}
    (hdim : Module.finrank F E = 4) :
    (M.IsIrreducible ∧ M.rank = 1) ↔ M = QMatroid.uniform F E 1 := by
  constructor
  · rintro ⟨hirr, hrk⟩
    have hfull := (QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting
      (by omega : 1 < Module.finrank F E)).mp hirr |>.1
    have h1 := (QMatroid.closure_bot_eq_bot_iff M).mp hfull.closure_bot
    refine QMatroid.ext_rk fun V ↦ ?_
    rw [QMatroid.uniform_rk_apply]
    by_cases h0 : Module.finrank F V = 0
    · rw [finrank_eq_zero.mp h0, M.rk_bot, finrank_bot]; decide
    · obtain ⟨L, hLV, hL1⟩ := Submodule.exists_le_and_finrank_eq V (by omega : 1 ≤ _)
      have hge : 1 ≤ M.rk V := h1 L hL1 ▸ M.rk_mono hLV
      have hle : M.rk V ≤ 1 := hrk ▸ M.rk_le_rank V
      omega
  · rintro rfl
    refine ⟨QMatroid.uniform_isIrreducible 1 Nat.one_pos (by omega), ?_⟩
    rw [QMatroid.uniform_rank, hdim]; decide

/-- On a `4`-dimensional ground space, `QMatroid.uniform F E 3` is the unique irreducible
$q$-matroid of rank `3` (proved by duality from the rank-`1` case). -/
theorem dim_four_isIrreducible_of_rank_three_iff {M : QMatroid F E}
    (hdim : Module.finrank F E = 4) :
    (M.IsIrreducible ∧ M.rank = 3) ↔ M = QMatroid.uniform F E 3 := by
  constructor
  · rintro ⟨hirr, hrk⟩
    obtain ⟨B, hB, hBsymm⟩ := QMatroid.exists_nondegenerate_isSymm_bilinForm F E
    have hdual_irr : (M.dual B hB hBsymm).IsIrreducible :=
      (QMatroid.isIrreducible_dual_iff M B hB hBsymm).mpr hirr
    have hdual_rk : (M.dual B hB hBsymm).rank = 1 := by
      rw [QMatroid.dual_rank, hdim, hrk]
    have hdual_eq : M.dual B hB hBsymm = QMatroid.uniform F E 1 :=
      (dim_four_isIrreducible_of_rank_one_iff hdim).mp ⟨hdual_irr, hdual_rk⟩
    have h := congrArg (fun N : QMatroid F E ↦ N.dual B hB hBsymm) hdual_eq
    rw [M.dual_dual B hB hBsymm,
      QMatroid.uniform_dual 1 (by omega : 1 ≤ Module.finrank F E) B hB hBsymm, hdim] at h
    exact h
  · rintro rfl
    refine ⟨QMatroid.uniform_isIrreducible 3 (by decide) (by omega), ?_⟩
    rw [QMatroid.uniform_rank, hdim]; decide

end DimFourRankOneThree

/-! ### 4. 4-Dimensional Rank-2 Partial 2-Spread Q-Matroids -/

section DimFourPartialSpread

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Every rank-`2` partial 2-spread $q$-matroid on a `4`-dimensional space is full. -/
theorem ofPartialTwoSpread_isFull {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱) :
    (QMatroid.ofPartialTwoSpread hdim h𝒱).IsFull :=
  ⟨QMatroid.ofPartialTwoSpread_closure_bot hdim h𝒱,
    QMatroid.ofPartialTwoSpread_cyc_top hdim h𝒱⟩

omit [FiniteDimensional F E] in
private lemma map_prodEquivOfIsCompl_prod {A B : Submodule F E} (hcompl : IsCompl A B)
    (U₁ : Submodule F A) (U₂ : Submodule F B) :
    (U₁.prod U₂).map (Submodule.prodEquivOfIsCompl A B hcompl).toLinearMap =
      U₁.map A.subtype ⊔ U₂.map B.subtype := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩
    rw [LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl']
    exact add_mem (mem_sup_left ⟨u₁, hu₁, rfl⟩) (mem_sup_right ⟨u₂, hu₂, rfl⟩)
  · rintro _ ⟨u₁, hu₁, rfl⟩; exact ⟨(u₁, 0), ⟨hu₁, U₂.zero_mem⟩, by simp⟩
  · rintro _ ⟨u₂, hu₂, rfl⟩; exact ⟨(0, u₂), ⟨U₁.zero_mem, hu₂⟩, by simp⟩

/-- When a partial 2-spread in a `4`-dimensional space has exactly two distinct members `V₁, V₂`,
the associated $q$-matroid is linearly equivalent to `U_{1,2} ⊕ U_{1,2}`. -/
theorem ofPartialTwoSpread_isEquiv_uniform_directSum_of_pair {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱)
    {V₁ V₂ : Submodule F E} (hne : V₁ ≠ V₂) (hpair : 𝒱 = {V₁, V₂}) :
    (QMatroid.ofPartialTwoSpread hdim h𝒱).IsEquiv
      ((QMatroid.uniform F (Fin 2 → F) 1).directSum (QMatroid.uniform F (Fin 2 → F) 1)) := by
  have hV₁ : V₁ ∈ 𝒱 := hpair ▸ Or.inl rfl
  have hV₂ : V₂ ∈ 𝒱 := hpair ▸ Or.inr rfl
  have hdim₁ : Module.finrank F V₁ = 2 := h𝒱.finrank_eq hV₁
  have hdim₂ : Module.finrank F V₂ = 2 := h𝒱.finrank_eq hV₂
  have hinf : V₁ ⊓ V₂ = ⊥ := h𝒱.inf_eq_bot hV₁ hV₂ hne
  have hsup : V₁ ⊔ V₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hinf, finrank_bot, add_zero, hdim₁, hdim₂] at hmod
    omega)
  have hcompl : IsCompl V₁ V₂ := IsCompl.of_eq hinf hsup
  let e : (↥V₁ × ↥V₂) ≃ₗ[F] E := Submodule.prodEquivOfIsCompl V₁ V₂ hcompl
  let N : QMatroid F (↥V₁ × ↥V₂) :=
    (QMatroid.uniform F V₁ 1).directSum (QMatroid.uniform F V₂ 1)
  let M : QMatroid F E := QMatroid.ofPartialTwoSpread hdim h𝒱
  have hcf₁ : ∀ U : Submodule F V₁, (QMatroid.uniform F V₁ 1).IsCyclicFlat U ↔ U = ⊥ ∨ U = ⊤ :=
    QMatroid.uniform_isCyclicFlat_iff 1 Nat.one_pos (by omega)
  have hcf₂ : ∀ U : Submodule F V₂, (QMatroid.uniform F V₂ 1).IsCyclicFlat U ↔ U = ⊥ ∨ U = ⊤ :=
    QMatroid.uniform_isCyclicFlat_iff 1 Nat.one_pos (by omega)
  have hmap_bb : ((⊥ : Submodule F V₁).prod (⊥ : Submodule F V₂)).map e.toLinearMap = ⊥ := by
    rw [Submodule.prod_bot, Submodule.map_bot]
  have hmap_tb : ((⊤ : Submodule F V₁).prod (⊥ : Submodule F V₂)).map e.toLinearMap = V₁ := by
    rw [map_prodEquivOfIsCompl_prod, Submodule.map_top, Submodule.range_subtype,
      Submodule.map_bot, sup_bot_eq]
  have hmap_bt : ((⊥ : Submodule F V₁).prod (⊤ : Submodule F V₂)).map e.toLinearMap = V₂ := by
    rw [map_prodEquivOfIsCompl_prod, Submodule.map_bot, Submodule.map_top,
      Submodule.range_subtype, bot_sup_eq]
  have hmap_tt : ((⊤ : Submodule F V₁).prod (⊤ : Submodule F V₂)).map e.toLinearMap = ⊤ := by
    rw [Submodule.prod_top, Submodule.map_top, LinearEquiv.range]
  have hecf : ∀ Z : Submodule F E,
      (N.mapEquiv e).IsCyclicFlat Z ↔ N.IsCyclicFlat (Z.map e.symm.toLinearMap) := fun Z ↦ by
    have h := (QMatroid.mapEquivEquiv N e).map_isCyclicFlat_iff (Z.map e.symm.toLinearMap)
    change (N.mapEquiv e).IsCyclicFlat ((Z.map e.symm.toLinearMap).map e.toLinearMap) ↔ _ at h
    have hinv : (Z.map e.symm.toLinearMap).map e.toLinearMap = Z := by
      rw [← Submodule.map_comp]; ext x; simp
    rwa [hinv] at h
  have hcf_iff : ∀ Z : Submodule F E, (N.mapEquiv e).IsCyclicFlat Z ↔ M.IsCyclicFlat Z := fun Z ↦ by
    rw [hecf Z, QMatroid.directSum_isCyclicFlat_iff,
      QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱, hpair]
    constructor
    · rintro ⟨U₁, U₂, hU₁, hU₂, hZeq⟩
      have hZmap : Z = (U₁.prod U₂).map e.toLinearMap := by
        have := congrArg (Submodule.map e.toLinearMap) hZeq
        rw [← Submodule.map_comp] at this
        simpa using this
      rcases (hcf₁ U₁).mp hU₁ with rfl | rfl <;> rcases (hcf₂ U₂).mp hU₂ with rfl | rfl
      · exact Or.inl (hZmap.trans hmap_bb)
      · exact Or.inr (Or.inr (Or.inr (hZmap.trans hmap_bt)))
      · exact Or.inr (Or.inr (Or.inl (hZmap.trans hmap_tb)))
      · exact Or.inr (Or.inl (hZmap.trans hmap_tt))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⊥, ⊥, (hcf₁ ⊥).mpr (Or.inl rfl), (hcf₂ ⊥).mpr (Or.inl rfl), by
          rw [Submodule.prod_bot, Submodule.map_bot]⟩
      · exact ⟨⊤, ⊤, (hcf₁ ⊤).mpr (Or.inr rfl), (hcf₂ ⊤).mpr (Or.inr rfl), by
          rw [Submodule.prod_top, Submodule.map_top, LinearEquiv.range]⟩
      · refine ⟨⊤, ⊥, (hcf₁ ⊤).mpr (Or.inr rfl), (hcf₂ ⊥).mpr (Or.inl rfl), ?_⟩
        apply Submodule.map_injective_of_injective e.injective
        rw [← Submodule.map_comp, hmap_tb]; ext x; simp
      · refine ⟨⊥, ⊤, (hcf₁ ⊥).mpr (Or.inl rfl), (hcf₂ ⊤).mpr (Or.inr rfl), ?_⟩
        apply Submodule.map_injective_of_injective e.injective
        rw [← Submodule.map_comp, hmap_bt]; ext x; simp
  have hEq : N.mapEquiv e = M := by
    refine QMatroid.ext_of_isCyclicFlat hcf_iff fun Z hZ ↦ ?_
    have hMcf : M.IsCyclicFlat Z := (hcf_iff Z).mp hZ
    rw [QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱, hpair] at hMcf
    rcases hMcf with rfl | rfl | hZeq | hZeq
    · rw [QMatroid.rk_bot, QMatroid.rk_bot]
    · rw [QMatroid.rk_top, QMatroid.rk_top, QMatroid.mapEquiv_rank,
        QMatroid.directSum_rank, QMatroid.uniform_rank, QMatroid.uniform_rank,
        hdim₁, hdim₂, QMatroid.ofPartialTwoSpread_rank]; decide
    · rw [hZeq, QMatroid.ofPartialTwoSpread_rk_of_mem hdim h𝒱 hV₁]
      refine (congrArg (N.mapEquiv e).rk hmap_tb.symm).trans ?_
      rw [QMatroid.mapEquiv_rk_map, QMatroid.directSum_rk_prod,
        QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply, finrank_top, finrank_bot, hdim₁]
      decide
    · rw [Set.mem_singleton_iff] at hZeq
      rw [hZeq, QMatroid.ofPartialTwoSpread_rk_of_mem hdim h𝒱 hV₂]
      refine (congrArg (N.mapEquiv e).rk hmap_bt.symm).trans ?_
      rw [QMatroid.mapEquiv_rk_map, QMatroid.directSum_rk_prod,
        QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply, finrank_top, finrank_bot, hdim₂]
      decide
  have hMN : M.IsEquiv N := hEq ▸ (QMatroid.IsEquiv.symm ⟨QMatroid.mapEquivEquiv N e⟩)
  exact hMN.trans
    ((uniform_isEquiv_of_finrank_eq 1 (by rw [Module.finrank_fin_fun, hdim₁])).directSum
      (uniform_isEquiv_of_finrank_eq 1 (by rw [Module.finrank_fin_fun, hdim₂])))

/-- Irreducibility criterion for rank-`2` partial 2-spread $q$-matroids over any field `F`:
`QMatroid.ofPartialTwoSpread hdim h𝒱` is irreducible iff `𝒱` does not consist of exactly two
distinct subspaces. -/
theorem ofPartialTwoSpread_isIrreducible_iff {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱) :
    (QMatroid.ofPartialTwoSpread hdim h𝒱).IsIrreducible ↔
      ¬ ∃ V₁ V₂, V₁ ≠ V₂ ∧ 𝒱 = {V₁, V₂} := by
  let M := QMatroid.ofPartialTwoSpread hdim h𝒱
  constructor
  · rintro hirr ⟨V₁, V₂, hne, hpair⟩
    have hred : M.IsReducible := QMatroid.IsReducible.of_directSum_isEquiv
      (ofPartialTwoSpread_isEquiv_uniform_directSum_of_pair hdim h𝒱 hne hpair)
    exact hirr.not_isReducible hred
  · intro hnot
    rw [QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting (by omega)]
    refine ⟨ofPartialTwoSpread_isFull hdim h𝒱, ?_⟩
    rintro ⟨Z₁, Z₂, hZ₁ne, hZ₂ne, hZ₁cf, hZ₂cf, hcompl, _, hcf_iff⟩
    have hZ₁_ntop : Z₁ ≠ ⊤ := fun htop ↦ hZ₂ne (by simpa [htop] using hcompl.inf_eq_bot)
    have hZ₂_ntop : Z₂ ≠ ⊤ := fun htop ↦ hZ₁ne (by simpa [htop] using hcompl.inf_eq_bot)
    have hZ₁𝒱 : Z₁ ∈ 𝒱 := by
      rcases (QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 Z₁).mp hZ₁cf with
        h | h | h
      · exact absurd h hZ₁ne
      · exact absurd h hZ₁_ntop
      · exact h
    have hZ₂𝒱 : Z₂ ∈ 𝒱 := by
      rcases (QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 Z₂).mp hZ₂cf with
        h | h | h
      · exact absurd h hZ₂ne
      · exact absurd h hZ₂_ntop
      · exact h
    have hZne : Z₁ ≠ Z₂ := fun hEq ↦ hZ₁ne (by simpa [hEq] using hcompl.inf_eq_bot)
    have hsub_cf : ∀ {Z Y : Submodule F E}, Z ∈ 𝒱 → Y ≤ Z → M.IsCyclicFlat Y →
        Y = ⊥ ∨ Y = Z := fun {Z Y} hZ hYZ hYcf ↦ by
      rcases (QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 Y).mp hYcf with
        rfl | rfl | hY𝒱
      · exact Or.inl rfl
      · exfalso
        have h4 : 4 ≤ Module.finrank F Z := by
          have := Submodule.finrank_mono hYZ; rw [finrank_top, hdim] at this; exact this
        have := h𝒱.finrank_eq hZ; omega
      · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hYZ
          ((h𝒱.finrank_eq hY𝒱).trans (h𝒱.finrank_eq hZ).symm))
    apply hnot
    refine ⟨Z₁, Z₂, hZne, Set.Subset.antisymm (fun V hV ↦ ?_) (by
      rintro _ (rfl | rfl); exacts [hZ₁𝒱, hZ₂𝒱])⟩
    have hVcf : M.IsCyclicFlat V :=
      (QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 V).mpr (Or.inr (Or.inr hV))
    obtain ⟨Y₁, Y₂, hY₁le, hY₁cf, hY₂le, hY₂cf, hVeq⟩ := (hcf_iff V).mp hVcf
    rcases hsub_cf hZ₁𝒱 hY₁le hY₁cf with rfl | rfl <;>
      rcases hsub_cf hZ₂𝒱 hY₂le hY₂cf with rfl | rfl
    · rw [bot_sup_eq] at hVeq; have := h𝒱.finrank_eq hV; rw [hVeq, finrank_bot] at this; omega
    · rw [bot_sup_eq] at hVeq; exact Or.inr hVeq
    · rw [sup_bot_eq] at hVeq; exact Or.inl hVeq
    · rw [hcompl.sup_eq_top] at hVeq
      have := h𝒱.finrank_eq hV; rw [hVeq, finrank_top, hdim] at this; omega

/-- Cardinality form of the irreducibility criterion for finite partial 2-spreads:
`QMatroid.ofPartialTwoSpread hdim h𝒱` is irreducible iff `𝒱.ncard ≠ 2`. -/
theorem ofPartialTwoSpread_isIrreducible_iff_ncard_ne_two {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱) (hfin : 𝒱.Finite) :
    (QMatroid.ofPartialTwoSpread hdim h𝒱).IsIrreducible ↔ 𝒱.ncard ≠ 2 := by
  rw [ofPartialTwoSpread_isIrreducible_iff hdim h𝒱]
  have hcard : 𝒱.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card 𝒱 hfin
  rw [hcard, ne_eq, Finset.card_eq_two]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨V₁, V₂, hne, hpair⟩
    refine ⟨V₁, V₂, hne, ?_⟩
    ext W; simp [hpair]
  · rintro ⟨V₁, V₂, hne, hfin_eq⟩
    refine ⟨V₁, V₂, hne, ?_⟩
    ext W
    have hmem := Finset.ext_iff.mp hfin_eq W
    simpa only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

/-- For any finite partial 2-spread `𝒱` in a `4`-dimensional space `E`, the number of cyclic flats
of `QMatroid.ofPartialTwoSpread hdim h𝒱` equals `𝒱.ncard + 2`. -/
theorem ofPartialTwoSpread_card_cyclicFlat {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱) (hfin : 𝒱.Finite) :
    Nat.card (QMatroid.ofPartialTwoSpread hdim h𝒱).CyclicFlat = 𝒱.ncard + 2 := by
  let M := QMatroid.ofPartialTwoSpread hdim h𝒱
  let S : Set (Submodule F E) := {Z : Submodule F E | M.IsCyclicFlat Z}
  let e : M.CyclicFlat ≃ S :=
    { toFun := fun Z ↦ ⟨Z.carrier, Z.isCyclicFlat⟩
      invFun := fun Z ↦ ⟨Z.1, Z.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hset : S = insert ⊥ (insert ⊤ 𝒱) := by
    ext Z
    simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 Z
  have hbot_not_mem : (⊥ : Submodule F E) ∉ 𝒱 := fun h ↦ by
    have := h𝒱.finrank_eq h; rw [finrank_bot] at this; omega
  have htop_not_mem : (⊤ : Submodule F E) ∉ 𝒱 := fun h ↦ by
    have := h𝒱.finrank_eq h; rw [finrank_top, hdim] at this; omega
  have hbot_ne_top : (⊥ : Submodule F E) ≠ ⊤ := fun h ↦ by
    have := congrArg (fun S : Submodule F E ↦ Module.finrank F S) h
    rw [finrank_bot, finrank_top, hdim] at this; omega
  have hbot_not_ins : (⊥ : Submodule F E) ∉ insert (⊤ : Submodule F E) 𝒱 := by
    simp only [Set.mem_insert_iff, not_or]; exact ⟨hbot_ne_top, hbot_not_mem⟩
  rw [Nat.card_congr e, Nat.card_coe_set_eq, hset,
    Set.ncard_insert_of_notMem hbot_not_ins (hfin.insert ⊤),
    Set.ncard_insert_of_notMem htop_not_mem hfin]

/-- Characterization of irreducible rank-`2` partial 2-spread $q$-matroids over a finite field:
for `2 ≤ t`, `t ≠ 4`, and a partial 2-spread `𝒱` of size `t - 2`,
`M := QMatroid.ofPartialTwoSpread hdim h𝒱` is irreducible with cyclic flats `𝒱 ∪ {⊥, ⊤}`,
cardinality `t` (automatically satisfying `t ≤ |F|^2 + 3`), and meet/join given by subspace
intersection and sum. -/
theorem prop_dim4_a [Fintype F] {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) {t : ℕ} (ht_ge : 2 ≤ t) (ht_ne : t ≠ 4)
    (h𝒱 : QMatroid.IsPartialSpread 2 𝒱) (hcard : 𝒱.ncard = t - 2) :
    let M := QMatroid.ofPartialTwoSpread hdim h𝒱
    M.IsIrreducible ∧
      (∀ Z : Submodule F E, M.IsCyclicFlat Z ↔ Z ∈ 𝒱 ∨ Z = ⊥ ∨ Z = ⊤) ∧
      Nat.card M.CyclicFlat = t ∧
      t ≤ Fintype.card F ^ 2 + 3 ∧
      ∀ Z₁ Z₂ : M.CyclicFlat,
        (Z₁ ⊓ Z₂ : M.CyclicFlat).carrier = Z₁.carrier ⊓ Z₂.carrier ∧
          (Z₁ ⊔ Z₂ : M.CyclicFlat).carrier = Z₁.carrier ⊔ Z₂.carrier := by
  have : Finite E := Module.finite_of_finite F
  have hfin : 𝒱.Finite := Set.toFinite 𝒱
  have hle : 𝒱.ncard ≤ Fintype.card F ^ 2 + 1 := h𝒱.ncard_le_sq_add_one hdim
  refine ⟨?_, ?_, ?_, by omega, ?_⟩
  · rw [ofPartialTwoSpread_isIrreducible_iff_ncard_ne_two hdim h𝒱 hfin, hcard]; omega
  · intro Z
    rw [QMatroid.ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 Z]; tauto
  · rw [ofPartialTwoSpread_card_cyclicFlat hdim h𝒱 hfin, hcard]; omega
  · intro Z₁ Z₂
    exact ⟨QMatroid.ofPartialTwoSpread_cyclicFlat_carrier_inf hdim h𝒱 Z₁ Z₂,
      QMatroid.ofPartialTwoSpread_cyclicFlat_carrier_sup hdim h𝒱 Z₁ Z₂⟩

/-- Every irreducible rank-`2` $q$-matroid on a `4`-dimensional space over any field `F` is of the
form `QMatroid.ofPartialTwoSpread hdim h𝒱` for some partial 2-spread `𝒱`. -/
theorem prop_dim4_b {M : QMatroid F E} (hdim : Module.finrank F E = 4)
    (hirr : M.IsIrreducible) (hrk : M.rank = 2) :
    ∃ (𝒱 : Set (Submodule F E)) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱),
      M = QMatroid.ofPartialTwoSpread hdim h𝒱 := by
  have hfull := (QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting
    (by omega : 1 < Module.finrank F E)).mp hirr |>.1
  exact ⟨{V : Submodule F E | Module.finrank F V = 2 ∧ M.rk V = 1},
    QMatroid.isPartialSpread_finrank_two_rk_one_of_closure_cyc
      hdim hrk hfull.closure_bot hfull.cyc_top,
    QMatroid.eq_ofPartialTwoSpread_of_closure_bot_cyc_top
      hdim hrk hfull.closure_bot hfull.cyc_top⟩

/-- Over a finite field `F`, every irreducible rank-`2` $q$-matroid `M` on a `4`-dimensional space
arises from a partial 2-spread `𝒱` and has `Nat.card M.CyclicFlat = 𝒱.ncard + 2 ≤ |F|^2 + 3`. -/
theorem prop_dim4_b_card_le [Fintype F] {M : QMatroid F E} (hdim : Module.finrank F E = 4)
    (hirr : M.IsIrreducible) (hrk : M.rank = 2) :
    ∃ (𝒱 : Set (Submodule F E)) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱),
      M = QMatroid.ofPartialTwoSpread hdim h𝒱 ∧
        Nat.card M.CyclicFlat = 𝒱.ncard + 2 ∧
        Nat.card M.CyclicFlat ≤ Fintype.card F ^ 2 + 3 := by
  have : Finite E := Module.finite_of_finite F
  obtain ⟨𝒱, h𝒱, rfl⟩ := prop_dim4_b hdim hirr hrk
  have hcard := ofPartialTwoSpread_card_cyclicFlat hdim h𝒱 (Set.toFinite 𝒱)
  have hle := h𝒱.ncard_le_sq_add_one hdim
  exact ⟨𝒱, h𝒱, rfl, hcard, by omega⟩

/-- Over any field `F`, `QMatroid.uniform F E 2` is the unique irreducible rank-`2` $q$-matroid on
a `4`-dimensional space whose only cyclic flats are `⊥` and `⊤`. -/
theorem prop_dim4_c_cyclicFlat {M : QMatroid F E} (hdim : Module.finrank F E = 4) :
    (M.IsIrreducible ∧ M.rank = 2 ∧ ∀ Z : Submodule F E, M.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤) ↔
      M = QMatroid.uniform F E 2 := by
  constructor
  · rintro ⟨_, hrk, hZ⟩
    have h := QMatroid.eq_uniform_of_cyclicFlat_eq_bot_top (by omega) (by omega) hZ
    rwa [hrk] at h
  · rintro rfl
    refine ⟨QMatroid.uniform_isIrreducible 2 (by decide) (by omega), ?_, ?_⟩
    · rw [QMatroid.uniform_rank, hdim]; decide
    · exact QMatroid.uniform_isCyclicFlat_iff 2 (by decide) (by omega)

/-- Over any field `F`, `QMatroid.uniform F E 2` is the unique irreducible rank-`2` $q$-matroid on
a `4`-dimensional space having exactly `2` cyclic flats. -/
theorem prop_dim4_c {M : QMatroid F E} (hdim : Module.finrank F E = 4) :
    (M.IsIrreducible ∧ M.rank = 2 ∧ Nat.card M.CyclicFlat = 2) ↔ M = QMatroid.uniform F E 2 := by
  rw [← prop_dim4_c_cyclicFlat hdim]
  refine ⟨?_, ?_⟩
  · rintro ⟨hirr, hrk, hcard⟩
    refine ⟨hirr, hrk, fun Z ↦ ?_⟩
    have hfull := (QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting
      (by omega : 1 < Module.finrank F E)).mp hirr |>.1
    have hbot_ne_top : (⊥ : Submodule F E) ≠ ⊤ := fun h ↦ by
      have := congrArg (fun S : Submodule F E ↦ Module.finrank F S) h
      rw [finrank_bot, finrank_top, hdim] at this; omega
    let z₀ : M.CyclicFlat := ⟨⊥, hfull.isCyclicFlat_bot⟩
    let z₁ : M.CyclicFlat := ⟨⊤, hfull.isCyclicFlat_top⟩
    have hz_ne : z₀ ≠ z₁ := fun h ↦ hbot_ne_top (congrArg QMatroid.CyclicFlat.carrier h)
    have : Finite M.CyclicFlat := Nat.finite_of_card_ne_zero (by omega)
    cases nonempty_fintype M.CyclicFlat
    classical
    have hfc : Fintype.card M.CyclicFlat = 2 := by
      simpa [Nat.card_eq_fintype_card] using hcard
    obtain ⟨a, b, _, huniv⟩ := Finset.card_eq_two.mp hfc
    have hmem0 : z₀ = a ∨ z₀ = b := by
      simpa [huniv] using Finset.mem_univ z₀
    have hmem1 : z₁ = a ∨ z₁ = b := by
      simpa [huniv] using Finset.mem_univ z₁
    constructor
    · intro hZ
      have hmemZ : (⟨Z, hZ⟩ : M.CyclicFlat) = a ∨ (⟨Z, hZ⟩ : M.CyclicFlat) = b := by
        simpa [huniv] using Finset.mem_univ (⟨Z, hZ⟩ : M.CyclicFlat)
      rcases hmem0 with rfl | rfl <;> rcases hmem1 with h1 | h1
      · exact absurd h1.symm hz_ne
      · subst h1
        exact hmemZ.imp (congrArg QMatroid.CyclicFlat.carrier)
          (congrArg QMatroid.CyclicFlat.carrier)
      · subst h1
        exact (hmemZ.imp (congrArg QMatroid.CyclicFlat.carrier)
          (congrArg QMatroid.CyclicFlat.carrier)).symm
      · exact absurd h1.symm hz_ne
    · rintro (rfl | rfl)
      · exact hfull.isCyclicFlat_bot
      · exact hfull.isCyclicFlat_top
  · rintro ⟨hirr, hrk, hZ⟩
    refine ⟨hirr, hrk, ?_⟩
    have hbot_ne_top : (⊥ : Submodule F E) ≠ ⊤ := fun h ↦ by
      have := congrArg (fun S : Submodule F E ↦ Module.finrank F S) h
      rw [finrank_bot, finrank_top, hdim] at this; omega
    classical
    let e : Bool ≃ M.CyclicFlat :=
      { toFun := fun b ↦ if b then ⟨⊤, (hZ ⊤).mpr (Or.inr rfl)⟩ else ⟨⊥, (hZ ⊥).mpr (Or.inl rfl)⟩
        invFun := fun z ↦ decide (z.carrier = ⊤)
        left_inv := fun b ↦ by cases b <;> simp [hbot_ne_top]
        right_inv := fun z ↦ by
          rcases (hZ z.carrier).mp z.isCyclicFlat with h | h
          · exact QMatroid.CyclicFlat.carrier_injective (by simp [h, hbot_ne_top])
          · exact QMatroid.CyclicFlat.carrier_injective (by simp [h]) }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Over a finite field `F`, any two partial 2-spreads `𝒱, 𝒲` of the same cardinality `t - 2`
in a `4`-dimensional space induce both a dimension- and rank-preserving bijection on
`Submodule F E` and a rank- and dimension-preserving order isomorphism between their cyclic-flat
lattices. -/
theorem prop_dim4_d [Finite F] {𝒱 𝒲 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) {t : ℕ}
    (h𝒱 : QMatroid.IsPartialSpread 2 𝒱) (h𝒲 : QMatroid.IsPartialSpread 2 𝒲)
    (hcard𝒱 : 𝒱.ncard = t - 2) (hcard𝒲 : 𝒲.ncard = t - 2) :
    (∃ α : Submodule F E ≃ Submodule F E,
      (∀ V : Submodule F E, Module.finrank F (α V) = Module.finrank F V) ∧
        ∀ V : Submodule F E,
          (QMatroid.ofPartialTwoSpread hdim h𝒱).rk V =
            (QMatroid.ofPartialTwoSpread hdim h𝒲).rk (α V)) ∧
    (∃ φ : (QMatroid.ofPartialTwoSpread hdim h𝒱).CyclicFlat ≃o
        (QMatroid.ofPartialTwoSpread hdim h𝒲).CyclicFlat,
      (∀ Z, Module.finrank F (φ Z).carrier = Module.finrank F Z.carrier) ∧
        ∀ Z, (QMatroid.ofPartialTwoSpread hdim h𝒲).rk (φ Z).carrier =
          (QMatroid.ofPartialTwoSpread hdim h𝒱).rk Z.carrier) := by
  have hcard : 𝒱.ncard = 𝒲.ncard := hcard𝒱.trans hcard𝒲.symm
  exact ⟨QMatroid.ofPartialTwoSpread_exists_equiv_rk hdim h𝒱 h𝒲 hcard,
    QMatroid.ofPartialTwoSpread_exists_cyclicFlat_orderIso hdim h𝒱 h𝒲 hcard⟩

end DimFourPartialSpread

/-! ### 5. Concrete Non-Vacuity Witnesses over `ZMod 2` -/

section Witnesses

/-- Non-vacuity witness over `ZMod 2`: a 2-spread of size `5` in `Fin 4 → ZMod 2` yields an
irreducible rank-`2` $q$-matroid with `7` cyclic flats. -/
theorem witness_zmod_two_dim4_spread_irreducible :
    ∃ (𝒱 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) (h𝒱 : QMatroid.IsPartialSpread 2 𝒱),
      (QMatroid.ofPartialTwoSpread (by rw [Module.finrank_fin_fun]) h𝒱).IsIrreducible ∧
        Nat.card (QMatroid.ofPartialTwoSpread
          (by rw [Module.finrank_fin_fun]) h𝒱).CyclicFlat = 7 := by
  obtain ⟨𝒱, hsp, hcard⟩ := QMatroid.exists_isSpread_two_zmod_two_fin_four
  have hdim : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by rw [Module.finrank_fin_fun]
  have hres := prop_dim4_a hdim (t := 7) (by decide) (by decide)
    hsp.isPartialSpread (by rw [hcard])
  exact ⟨𝒱, hsp.isPartialSpread, hres.1, hres.2.2.1⟩

/-- Non-vacuity witness over `ZMod 2`: the 2-element partial 2-spread in `Fin 4 → ZMod 2` yields a
reducible $q$-matroid linearly equivalent to `U_{1,2} ⊕ U_{1,2}`. -/
theorem witness_zmod_two_dim4_pair_reducible :
    let hdim : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by rw [Module.finrank_fin_fun]
    let M := QMatroid.ofPartialTwoSpread hdim QMatroid.zmod_two_pair_isPartialSpread
    ¬ M.IsIrreducible ∧
      M.IsEquiv ((QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)) := by
  intro hdim M
  let V₁ : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
    ((ZMod 2) ∙ (![1, 0, 0, 0] : Fin 4 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 1, 0, 0] : Fin 4 → ZMod 2))
  let V₂ : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
    ((ZMod 2) ∙ (![0, 0, 1, 0] : Fin 4 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 0, 0, 1] : Fin 4 → ZMod 2))
  have hne : V₁ ≠ V₂ := fun hEq ↦ by
    have hmem : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ V₂ :=
      hEq ▸ mem_sup_left (mem_span_singleton_self _)
    rcases mem_sup.mp hmem with ⟨u, hu, v, hv, hsum⟩
    rcases mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases mem_span_singleton.mp hv with ⟨b, rfl⟩
    have h0 := congrFun hsum 0
    simp at h0
  have hEq := ofPartialTwoSpread_isEquiv_uniform_directSum_of_pair hdim
    QMatroid.zmod_two_pair_isPartialSpread hne rfl
  exact ⟨fun hirr ↦ (ofPartialTwoSpread_isIrreducible_iff hdim
    QMatroid.zmod_two_pair_isPartialSpread).mp hirr ⟨V₁, V₂, hne, rfl⟩, hEq⟩

end Witnesses

end Papers.arxiv_2302_02260
