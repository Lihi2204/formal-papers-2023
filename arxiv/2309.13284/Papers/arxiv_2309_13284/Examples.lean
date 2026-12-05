module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dodongeh, A. Moussavi, R. Nikandish,
   "Strong resolving graph of the intersection graph in commutative rings", arXiv:2309.13284 (v1),
   https://arxiv.org/abs/2309.13284. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13284.MixedProduct
public import Papers.arxiv_2309_13284.NonReduced
public import Papers.arxiv_2309_13284.Reduced

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Worked Examples, Figures 1–2 Models, and Intended-Domain Witnesses

This module formalizes the two worked examples and Figures 1–2 graph models from E. Dodongeh,
A. Moussavi, and R. Nikandish, "Strong resolving graph of the intersection graph in commutative
rings" (`arXiv:2309.13284v1`, `main.tex`), together with explicit
non-vacuity witnesses showing that every main theorem is inhabited on genuine commutative rings
from the paper's domain:

1. **Section 2 Example & Figure 1 (`n = 3` fields)**: for $R \cong \mathbb{F}_1 \times \mathbb{F}_2
   \times \mathbb{F}_3$, enumerates the six nontrivial ideals $V_1, \dots, V_6$
   (`fig1FieldVertex`, `fig1FieldVertex_bijective`), verifies the 9-edge intersection graph
   `fig1FieldIntersectionModel` (`fig1FieldIntersectionIso`) and the 6-edge net graph
   `fig1FieldStrongResolvingModel` (`fig1FieldStrongResolvingIso`, matching Figure 1), verifies
   `fig1FieldStrongResolvingModel = fig1FieldIntersectionModelᶜ`, and evaluates
   `indepNum = 3` and `strongMetricDim = 3`, including concrete instantiation on
   `Fin 3 → ZMod 2` (`example_fin_three_zmod2`).
2. **Section 3 Example & Figure 2 (`m = 2` local Artinian PIR non-fields with `n₁ = n₂ = 2`)**:
   for $R \cong R_1 \times R_2$ where each $R_i$ is a local Artinian PIR non-field with
   $|\mathrm{Id}^*(R_i)| = 2$, decomposes $G(R)_{SR} \simeq_g K_8 \oplus H$ (`fig1NonReducedIso`),
   verifies that $H$ is the 6-vertex clique $K_6$ on the two 3-element support classes
   $\{V_1, V_3, V_7\} \cup \{V_2, V_{11}, V_{12}\}$ (`fig1NonReducedH_iso_top`), evaluates
   `indepNum = 2` and `strongMetricDim = 12` (`example_prod_two_nonfield_pirs`), and instantiates
   explicitly on `Fin 2 → ZMod 8` (`example_fin_two_zmod8`).
3. **Intended-domain non-vacuity witnesses**: verifies joint satisfiability of all hypotheses and
   exact numerical conclusions of `dimprod22`, `isomorphism3`, and both branches (`∏ (nᵢ + 1) ≥ 3`
   and `∏ (nᵢ + 1) = 2`) of `isomorphism4` on concrete rings (`nonvacuity_dimprod22`,
   `nonvacuity_isomorphism3`, `nonvacuity_isomorphism4_generic`,
   `nonvacuity_isomorphism4_boundary`).

## Main declarations

* `Papers.arxiv_2309_13284.fig1FieldIntersectionModel`,
  `Papers.arxiv_2309_13284.fig1FieldStrongResolvingModel`,
  `Papers.arxiv_2309_13284.fig1FieldStrongResolvingModel_adj`,
  `Papers.arxiv_2309_13284.fig1FieldStrongResolvingModel_eq_compl`,
  `Papers.arxiv_2309_13284.fig1FieldVertex`,
  `Papers.arxiv_2309_13284.fig1FieldVertex_bijective`,
  `Papers.arxiv_2309_13284.fig1FieldIntersectionIso`,
  `Papers.arxiv_2309_13284.fig1FieldStrongResolvingIso`,
  `Papers.arxiv_2309_13284.example_prod_three_fields`,
  `Papers.arxiv_2309_13284.example_fin_three_zmod2`: Section 2 Example & Figure 1.
* `Papers.arxiv_2309_13284.fig1NonReducedIso`,
  `Papers.arxiv_2309_13284.fig1NonReducedH_iso_top`,
  `Papers.arxiv_2309_13284.example_prod_two_nonfield_pirs`,
  `Papers.arxiv_2309_13284.example_fin_two_zmod8`: Section 3 Example & Figure 2.
* `Papers.arxiv_2309_13284.nonvacuity_dimprod22`,
  `Papers.arxiv_2309_13284.nonvacuity_isomorphism3`,
  `Papers.arxiv_2309_13284.nonvacuity_isomorphism4_generic`,
  `Papers.arxiv_2309_13284.nonvacuity_isomorphism4_boundary`: non-vacuity witnesses.

## Source correspondence

* `main.tex`:
  * Section 2 Example 2.1 & Figure 1 (lines 200–247):
    `fig1FieldIntersectionModel`, `fig1FieldStrongResolvingModel`, `fig1FieldVertex`,
    `fig1FieldVertex_bijective`, `fig1FieldIntersectionIso`, `fig1FieldStrongResolvingIso`,
    `example_prod_three_fields`, `example_fin_three_zmod2`.
  * Section 3 Example 3.1 & Figure 2 (lines 320–392; reusing the Figure 1 label in `main.tex`):
    `fig1NonReducedIso`, `fig1NonReducedH_iso_top`, `example_prod_two_nonfield_pirs`,
    `example_fin_two_zmod8`.
-/

public section

namespace Papers.arxiv_2309_13284

/-! ### 1. Section 2 Example and Figure 1 (`n = 3` Fields) -/

section Section2Example

/-- Boolean adjacency matrix for `fig1FieldIntersectionModel`. -/
@[expose] def fig1FieldAdjBool : Fin 6 → Fin 6 → Bool
  | 0, 1 => true
  | 1, 0 => true
  | 0, 2 => true
  | 2, 0 => true
  | 0, 4 => true
  | 4, 0 => true
  | 0, 5 => true
  | 5, 0 => true
  | 1, 2 => true
  | 2, 1 => true
  | 1, 3 => true
  | 3, 1 => true
  | 1, 5 => true
  | 5, 1 => true
  | 2, 3 => true
  | 3, 2 => true
  | 2, 4 => true
  | 4, 2 => true
  | _, _ => false

/-- 6-vertex graph model for the intersection graph $G(R)$ of a product of three fields
$R \cong \mathbb{F}_1 \times \mathbb{F}_2 \times \mathbb{F}_3$, with vertices `0, ..., 5`
representing the six proper nonzero ideals in 0-based indexing. -/
@[expose] def fig1FieldIntersectionModel : SimpleGraph (Fin 6) where
  Adj u v := fig1FieldAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Boolean adjacency matrix for `fig1FieldStrongResolvingModel`. -/
@[expose] def fig1FieldSRAdjBool : Fin 6 → Fin 6 → Bool
  | 0, 3 => true
  | 3, 0 => true
  | 1, 4 => true
  | 4, 1 => true
  | 2, 5 => true
  | 5, 2 => true
  | 3, 4 => true
  | 4, 3 => true
  | 3, 5 => true
  | 5, 3 => true
  | 4, 5 => true
  | 5, 4 => true
  | _, _ => false

/-- 6-vertex net-graph model for $G(R)_{SR}$ when
$R \cong \mathbb{F}_1 \times \mathbb{F}_2 \times \mathbb{F}_3$, with pendant vertices `0, 1, 2`
attached respectively to the vertices `3, 4, 5` of a central triangle. -/
@[expose] def fig1FieldStrongResolvingModel : SimpleGraph (Fin 6) where
  Adj u v := fig1FieldSRAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Adjacency characterization for `fig1FieldStrongResolvingModel`. -/
@[simp, grind =]
theorem fig1FieldStrongResolvingModel_adj (u v : Fin 6) :
    fig1FieldStrongResolvingModel.Adj u v ↔ fig1FieldSRAdjBool u v = true :=
  Iff.rfl

/-- `fig1FieldStrongResolvingModel` equals the graph complement of `fig1FieldIntersectionModel`. -/
theorem fig1FieldStrongResolvingModel_eq_compl :
    fig1FieldStrongResolvingModel = fig1FieldIntersectionModelᶜ := by
  ext u v
  rw [fig1FieldStrongResolvingModel_adj, SimpleGraph.compl_adj]
  change fig1FieldSRAdjBool u v = true ↔ u ≠ v ∧ ¬ fig1FieldAdjBool u v = true
  fin_cases u <;> fin_cases v <;> decide

private def fig1TupleBool : Fin 6 → Fin 3 → Bool
  | ⟨0, _⟩, i => !(i == 2)
  | ⟨1, _⟩, i => !(i == 1)
  | ⟨2, _⟩, i => !(i == 0)
  | ⟨3, _⟩, i => i == 2
  | ⟨4, _⟩, i => i == 1
  | ⟨5, _⟩, i => i == 0

/-- Coordinate ideal tuple for the `k`-th proper nonzero ideal (`k : Fin 6`) of a direct product of
three fields. -/
@[expose] def fig1Tuple {F : Fin 3 → Type*} [∀ i, Field (F i)] : Fin 6 → ∀ i, Ideal (F i)
  | ⟨0, _⟩, i => if i = 2 then ⊥ else ⊤
  | ⟨1, _⟩, i => if i = 1 then ⊥ else ⊤
  | ⟨2, _⟩, i => if i = 0 then ⊥ else ⊤
  | ⟨3, _⟩, i => if i = 2 then ⊤ else ⊥
  | ⟨4, _⟩, i => if i = 1 then ⊤ else ⊥
  | ⟨5, _⟩, i => if i = 0 then ⊤ else ⊥

private lemma fig1Tuple_eq_bool {F : Fin 3 → Type*} [∀ i, Field (F i)] (k : Fin 6) (i : Fin 3) :
    fig1Tuple (F := F) k i = if fig1TupleBool k i then ⊤ else ⊥ := by
  fin_cases k <;> fin_cases i <;> rfl

/-- The six proper nonzero ideals (indexed by `0, ..., 5 : Fin 6`) of a direct product
$R \cong \prod_{i=1}^3 \mathbb{F}_i$ of three fields. -/
noncomputable def fig1FieldVertex {F : Fin 3 → Type*} [∀ i, Field (F i)] {R : Type*}
    [CommRing R] (e : R ≃+* ((i : Fin 3) → F i)) (k : Fin 6) :
    Ideal.nonTrivialIdeals R :=
  have hmem : Ideal.pi (fig1Tuple (F := F) k) ∈ Ideal.nonTrivialIdeals (∀ i, F i) := by
    refine ⟨?_, ?_⟩
    · rw [ne_eq, Ideal.pi_eq_bot_iff]
      intro h
      fin_cases k
      · exact absurd (congrFun h 0) top_ne_bot
      · exact absurd (congrFun h 0) top_ne_bot
      · exact absurd (congrFun h 1) top_ne_bot
      · exact absurd (congrFun h 2) top_ne_bot
      · exact absurd (congrFun h 1) top_ne_bot
      · exact absurd (congrFun h 0) top_ne_bot
    · rw [ne_eq, Ideal.pi_eq_top_iff]
      intro h
      fin_cases k
      · exact absurd (congrFun h 2) bot_ne_top
      · exact absurd (congrFun h 1) bot_ne_top
      · exact absurd (congrFun h 0) bot_ne_top
      · exact absurd (congrFun h 0) bot_ne_top
      · exact absurd (congrFun h 0) bot_ne_top
      · exact absurd (congrFun h 1) bot_ne_top
  (Ideal.ringEquivIntersectionGraphCongr e).symm ⟨Ideal.pi (fig1Tuple k), hmem⟩

private lemma fig1FieldVertex_map {F : Fin 3 → Type*} [∀ i, Field (F i)] {R : Type*}
    [CommRing R] (e : R ≃+* ((i : Fin 3) → F i)) (k : Fin 6) :
    (fig1FieldVertex e k).1.map (e : R →+* ∀ i, F i) = Ideal.pi (fig1Tuple k) := by
  change ((Ideal.ringEquivIntersectionGraphCongr e (fig1FieldVertex e k) : Ideal (∀ i, F i))) = _
  rw [Ideal.ringEquivIntersectionGraphCongr_apply]
  exact congrArg Subtype.val ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)

private lemma fig1Tuple_injective {F : Fin 3 → Type*} [∀ i, Field (F i)] :
    Function.Injective (fig1Tuple (F := F)) := by
  intro a b hab
  have h0 : (fig1Tuple (F := F) a 0 : Ideal (F 0)) = fig1Tuple (F := F) b 0 := congrFun hab 0
  have h1 : (fig1Tuple (F := F) a 1 : Ideal (F 1)) = fig1Tuple (F := F) b 1 := congrFun hab 1
  have h2 : (fig1Tuple (F := F) a 2 : Ideal (F 2)) = fig1Tuple (F := F) b 2 := congrFun hab 2
  rw [fig1Tuple_eq_bool, fig1Tuple_eq_bool] at h0 h1 h2
  have hb0 : fig1TupleBool a 0 = fig1TupleBool b 0 := by
    cases ha : fig1TupleBool a 0 <;> cases hb : fig1TupleBool b 0 <;>
      simp_all [top_ne_bot, bot_ne_top]
  have hb1 : fig1TupleBool a 1 = fig1TupleBool b 1 := by
    cases ha : fig1TupleBool a 1 <;> cases hb : fig1TupleBool b 1 <;>
      simp_all [top_ne_bot, bot_ne_top]
  have hb2 : fig1TupleBool a 2 = fig1TupleBool b 2 := by
    cases ha : fig1TupleBool a 2 <;> cases hb : fig1TupleBool b 2 <;>
      simp_all [top_ne_bot, bot_ne_top]
  revert hb0 hb1 hb2
  fin_cases a <;> fin_cases b <;> decide

private lemma fig1Tuple_surjective {F : Fin 3 → Type*} [∀ i, Field (F i)]
    (I : Ideal.nonTrivialIdeals (∀ i, F i)) :
    ∃ k : Fin 6, Ideal.pi (fig1Tuple (F := F) k) = I.1 := by
  let A : ∀ i, Ideal (F i) := Ideal.piOrderIso I.1
  have hI : I.1 = Ideal.pi A := (Ideal.piOrderIso.symm_apply_apply I.1).symm
  have hA0 := Ideal.eq_bot_or_top (A 0)
  have hA1 := Ideal.eq_bot_or_top (A 1)
  have hA2 := Ideal.eq_bot_or_top (A 2)
  rcases hA0 with h0 | h0 <;> rcases hA1 with h1 | h1 <;> rcases hA2 with h2 | h2
  · exfalso; apply I.2.1; rw [hI, Ideal.pi_eq_bot_iff]; funext i; fin_cases i <;> assumption
  · refine ⟨3, ?_⟩; rw [hI]; congr 1; funext i; fin_cases i <;> simp [fig1Tuple, h0, h1, h2]
  · refine ⟨4, ?_⟩; rw [hI]; congr 1; funext i; fin_cases i <;> simp [fig1Tuple, h0, h1, h2]
  · refine ⟨2, ?_⟩; rw [hI]; congr 1; funext i; fin_cases i <;> simp [fig1Tuple, h0, h1, h2]
  · refine ⟨5, ?_⟩; rw [hI]; congr 1; funext i; fin_cases i <;> simp [fig1Tuple, h0, h1, h2]
  · refine ⟨1, ?_⟩; rw [hI]; congr 1; funext i; fin_cases i <;> simp [fig1Tuple, h0, h1, h2]
  · refine ⟨0, ?_⟩; rw [hI]; congr 1; funext i; fin_cases i <;> simp [fig1Tuple, h0, h1, h2]
  · exfalso; apply I.2.2; rw [hI, Ideal.pi_eq_top_iff]; funext i; fin_cases i <;> assumption

/-- `fig1FieldVertex e` is a bijection from `Fin 6` onto `Ideal.nonTrivialIdeals R` for any
product $R \cong \prod_{i=1}^3 \mathbb{F}_i$ of three fields, so $|V(G(R))| = 6$. -/
theorem fig1FieldVertex_bijective {F : Fin 3 → Type*} [∀ i, Field (F i)] {R : Type*}
    [CommRing R] (e : R ≃+* ((i : Fin 3) → F i)) :
    Function.Bijective (fig1FieldVertex e) := by
  refine ⟨fun a b hab ↦ ?_, fun I ↦ ?_⟩
  · apply fig1Tuple_injective (F := F)
    rw [← Ideal.pi_inj, ← fig1FieldVertex_map e a, ← fig1FieldVertex_map e b, hab]
  · obtain ⟨k, hk⟩ := fig1Tuple_surjective (Ideal.ringEquivIntersectionGraphCongr e I)
    refine ⟨k, (Ideal.ringEquivIntersectionGraphCongr e).injective (Subtype.ext ?_)⟩
    rw [Ideal.ringEquivIntersectionGraphCongr_apply, fig1FieldVertex_map e k]
    exact hk

private lemma exists_fin3 (P : Fin 3 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;>
    first | exact Or.inl hi | exact Or.inr (Or.inl hi) | exact Or.inr (Or.inr hi),
    by rintro (h | h | h) <;> exact ⟨_, h⟩⟩

private lemma ite_top_bot_inf_ne_bot {K : Type*} [Field K] (p q : Bool) :
    ((if p then (⊤ : Ideal K) else ⊥) ⊓ (if q then (⊤ : Ideal K) else ⊥) ≠ ⊥) ↔
      (p && q) = true := by
  cases p <;> cases q <;> simp [top_ne_bot]

private lemma fig1Tuple_adj_iff {F : Fin 3 → Type*} [∀ i, Field (F i)] (a b : Fin 6) :
    (Ideal.pi (fig1Tuple (F := F) a) ≠ Ideal.pi (fig1Tuple (F := F) b) ∧
      ∃ i, fig1Tuple (F := F) a i ⊓ fig1Tuple (F := F) b i ≠ ⊥) ↔
      fig1FieldIntersectionModel.Adj a b := by
  have hne : Ideal.pi (fig1Tuple (F := F) a) ≠ Ideal.pi (fig1Tuple (F := F) b) ↔ a ≠ b :=
    ⟨fun h heq ↦ h (by rw [heq]), fun h heq ↦ h (fig1Tuple_injective (Ideal.pi_inj.mp heq))⟩
  rw [hne, exists_fin3]
  simp only [fig1Tuple_eq_bool, ite_top_bot_inf_ne_bot]
  change (a ≠ b ∧
    ((fig1TupleBool a 0 && fig1TupleBool b 0) = true ∨
      (fig1TupleBool a 1 && fig1TupleBool b 1) = true ∨
      (fig1TupleBool a 2 && fig1TupleBool b 2) = true)) ↔
    fig1FieldAdjBool a b = true
  fin_cases a <;> fin_cases b <;> decide

private lemma congr_fig1FieldVertex_val {F : Fin 3 → Type*} [∀ i, Field (F i)] {R : Type*}
    [CommRing R] (e : R ≃+* ((i : Fin 3) → F i)) (k : Fin 6) :
    ((Ideal.ringEquivIntersectionGraphCongr e (fig1FieldVertex e k) :
      Ideal.nonTrivialIdeals (∀ i, F i)) : Ideal (∀ i, F i)) = Ideal.pi (fig1Tuple k) :=
  fig1FieldVertex_map e k

/-- Explicit graph isomorphism between `Ideal.intersectionGraph R` and the 6-vertex graph
`fig1FieldIntersectionModel` for a product $R \cong \prod_{i=1}^3 \mathbb{F}_i$ of three fields. -/
noncomputable def fig1FieldIntersectionIso {F : Fin 3 → Type*} [∀ i, Field (F i)] {R : Type*}
    [CommRing R] (e : R ≃+* ((i : Fin 3) → F i)) :
    Ideal.intersectionGraph R ≃g fig1FieldIntersectionModel := by
  let g := Equiv.ofBijective (fig1FieldVertex e) (fig1FieldVertex_bijective e)
  refine
    { toEquiv := g.symm
      map_rel_iff' := by
        intro u v
        rw [iff_comm]
        conv_lhs => rw [← g.apply_symm_apply u, ← g.apply_symm_apply v]
        change (Ideal.intersectionGraph R).Adj (fig1FieldVertex e (g.symm u))
          (fig1FieldVertex e (g.symm v)) ↔ fig1FieldIntersectionModel.Adj (g.symm u) (g.symm v)
        rw [← (Ideal.ringEquivIntersectionGraphCongr e).map_rel_iff, Ideal.intersectionGraph_adj,
          ← Subtype.coe_ne_coe, congr_fig1FieldVertex_val, congr_fig1FieldVertex_val,
          Ideal.pi_inf_ne_bot_iff]
        exact fig1Tuple_adj_iff (g.symm u) (g.symm v) }

/-- Explicit graph isomorphism between `(Ideal.intersectionGraph R).strongResolvingVertexGraph`
and the 6-vertex net graph `fig1FieldStrongResolvingModel` for a product of three fields. -/
noncomputable def fig1FieldStrongResolvingIso {F : Fin 3 → Type*} [∀ i, Field (F i)] {R : Type*}
    [CommRing R] (e : R ≃+* ((i : Fin 3) → F i)) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g fig1FieldStrongResolvingModel :=
  let isoCompl : (Ideal.intersectionGraph R)ᶜ ≃g fig1FieldIntersectionModelᶜ :=
    { toEquiv := (fig1FieldIntersectionIso e).toEquiv
      map_rel_iff' := by
        intro u v
        simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv,
          (fig1FieldIntersectionIso e).injective.ne_iff,
          (fig1FieldIntersectionIso e).map_rel_iff] }
  let iso3 : fig1FieldIntersectionModelᶜ ≃g fig1FieldStrongResolvingModel :=
    { toEquiv := Equiv.refl (Fin 6)
      map_rel_iff' := by
        intro a b
        rw [fig1FieldStrongResolvingModel_eq_compl]
        rfl }
  (cor1_iso (by decide : 2 ≤ 3) F R e).trans (isoCompl.trans iso3)

/-- Graph invariants for a product $R \cong \prod_{i=1}^3 \mathbb{F}_i$ of three fields:
`|V(G(R))| = 6`, `(Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 3`, and
`(Ideal.intersectionGraph R).strongMetricDim = 3`. -/
theorem example_prod_three_fields (F : Fin 3 → Type*) [∀ i, Field (F i)] (R : Type*) [CommRing R]
    (hR : Nonempty (R ≃+* ((i : Fin 3) → F i))) :
    Nat.card (Ideal.nonTrivialIdeals R) = 6 ∧
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 3 ∧
      (Ideal.intersectionGraph R).strongMetricDim = 3 := by
  obtain ⟨e⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective (fig1FieldVertex e) (fig1FieldVertex_bijective e)).symm,
      Nat.card_fin]
  · simpa using dimprod2 (by decide : 2 ≤ 3) F R ⟨e⟩
  · simpa using dimprod22 (by decide : 2 ≤ 3) F R ⟨e⟩

/-- Concrete instantiation on `R = Fin 3 → ZMod 2` of a direct product of three fields. -/
theorem example_fin_three_zmod2 :
    Nat.card (Ideal.nonTrivialIdeals (Fin 3 → ZMod 2)) = 6 ∧
      Nonempty ((Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongResolvingVertexGraph ≃g
        fig1FieldStrongResolvingModel) ∧
      (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongResolvingVertexGraph.indepNum = 3 ∧
      (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongMetricDim = 3 := by
  obtain ⟨hcard, hind, hsmd⟩ := example_prod_three_fields (fun _ ↦ ZMod 2) (Fin 3 → ZMod 2)
    ⟨RingEquiv.refl _⟩
  exact ⟨hcard, ⟨fig1FieldStrongResolvingIso (RingEquiv.refl _)⟩, hind, hsmd⟩

end Section2Example

/-! ### 2. Section 3 Example and Figure 2 (`m = 2` Non-Field PIRs with `n₁ = n₂ = 2`) -/

section Section3Example

/-- Disjoint-sum decomposition $G(R)_{SR} \simeq_g K_8 \oplus H$ when $R \cong S_0 \times S_1$
is a direct product of two commutative local Artinian PIR non-fields with
$|\mathrm{Id}^*(S_0)| = |\mathrm{Id}^*(S_1)| = 2$. -/
noncomputable def fig1NonReducedIso {S : Fin 2 → Type*} {R : Type*} [CommRing R]
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (hn : ∀ i, Nat.card (Ideal.nonTrivialIdeals (S i)) = 2)
    (e : R ≃+* ((i : Fin 2) → S i)) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
      (⊤ : SimpleGraph (Fin 8)) ⊕g (nonZeroCompSubgraph e).coe := by
  have hprod : ((∏ i : Fin 2, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1) = 8 := by
    simp [hn]
  exact (dimprod5_iso (by decide : 2 ≤ 2) hnotfield e).trans
    (SimpleGraph.Iso.sumCongr
      { toEquiv := finCongr hprod
        map_rel_iff' := fun {a b} ↦ by
          simp only [SimpleGraph.top_adj, ne_eq, (finCongr hprod).injective.eq_iff] }
      SimpleGraph.Iso.refl)

/-- For a direct product $R \cong S_0 \times S_1$ of two commutative local Artinian PIR non-fields
with $|\mathrm{Id}^*(S_0)| = |\mathrm{Id}^*(S_1)| = 2$, the subgraph
`nonZeroCompSubgraph e` induced by the six ideals with a zero coordinate is isomorphic to $K_6$
(`⊤ : SimpleGraph (Fin 6)`), giving $G(R)_{SR} \simeq_g K_8 \oplus K_6$. -/
noncomputable def fig1NonReducedH_iso_top {S : Fin 2 → Type*} {R : Type*} [CommRing R]
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (hn : ∀ i, Nat.card (Ideal.nonTrivialIdeals (S i)) = 2)
    (e : R ≃+* ((i : Fin 2) → S i)) :
    (nonZeroCompSubgraph e).coe ≃g (⊤ : SimpleGraph (Fin 6)) := by
  classical
  have hpi_bot2 : ∀ A : ∀ i : Fin 2, Ideal (S i), A 0 = ⊥ → A 1 = ⊥ → Ideal.pi A = ⊥ := by
    intro A h0 h1
    rw [Ideal.pi_eq_bot_iff, funext_iff, Fin.forall_fin_two]
    exact ⟨h0, h1⟩
  have hex_bot : ∀ u : (nonZeroCompSubgraph e).verts,
      Ideal.piOrderIso (u.1.1.1.map (e : R →+* ∀ i, S i)) 0 = ⊥ ∨
        Ideal.piOrderIso (u.1.1.1.map (e : R →+* ∀ i, S i)) 1 = ⊥ := by
    intro u
    have hk : 0 < zeroCompCount e u.1.1 := u.2
    rw [zeroCompCount_def, Finset.card_pos, Finset.Nonempty] at hk
    obtain ⟨i, hi⟩ := hk
    fin_cases i
    · exact Or.inl (Finset.mem_filter.mp hi).2
    · exact Or.inr (Finset.mem_filter.mp hi).2
  have hcard_nz : ∀ i : Fin 2, Nat.card {J : Ideal (S i) // J ≠ ⊥} = 3 := by
    intro i
    have hi : Nat.card (Ideal.nonTrivialIdeals (S i)) = 2 := hn i
    have hfinU : Finite (Ideal.nonTrivialIdeals (S i)) := Nat.finite_of_card_ne_zero (by omega)
    let eqvU : {J : Ideal (S i) // J ≠ ⊥} ≃ Ideal.nonTrivialIdeals (S i) ⊕ Unit :=
      { toFun := fun J ↦ if h : J.1 = ⊤ then Sum.inr () else Sum.inl ⟨J.1, J.2, h⟩
        invFun := fun x ↦ match x with
          | Sum.inl J => ⟨J.1, J.2.1⟩
          | Sum.inr () => ⟨⊤, top_ne_bot⟩
        left_inv := fun J ↦ by by_cases h : J.1 = ⊤ <;> simp [h, Subtype.ext_iff]
        right_inv := by
          rintro (⟨J, hbot, htop⟩ | ⟨⟩)
          · simp [htop]
          · simp }
    rw [Nat.card_congr eqvU, Nat.card_sum, hi, Nat.card_unique]
  let VNZ0 := {J : Ideal (S 0) // J ≠ ⊥}
  let VNZ1 := {J : Ideal (S 1) // J ≠ ⊥}
  have hcard0 : Nat.card VNZ0 = 3 := hcard_nz 0
  have hcard1 : Nat.card VNZ1 = 3 := hcard_nz 1
  have hfin0 : Finite VNZ0 := Nat.finite_of_card_ne_zero (by omega)
  have hfin1 : Finite VNZ1 := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype VNZ0 := Fintype.ofFinite VNZ0
  let _ : Fintype VNZ1 := Fintype.ofFinite VNZ1
  let toSum : (nonZeroCompSubgraph e).verts → VNZ0 ⊕ VNZ1 := fun u ↦
    let A := Ideal.piOrderIso (u.1.1.1.map (e : R →+* ∀ i, S i))
    if h0 : A 0 = ⊥ then
      Sum.inr ⟨A 1, fun h1 ↦ (Ideal.ringEquivIntersectionGraphCongr e u.1.1).2.1 (by
        change u.1.1.1.map (e : R →+* ∀ i, S i) = ⊥
        rw [← Ideal.piOrderIso.symm_apply_apply (u.1.1.1.map (e : R →+* ∀ i, S i))]
        exact hpi_bot2 A h0 h1)⟩
    else Sum.inl ⟨A 0, h0⟩
  let mk0 : VNZ0 → ∀ i : Fin 2, Ideal (S i) := fun J0 i ↦ match i with
    | ⟨0, _⟩ => J0.1
    | ⟨1, _⟩ => ⊥
  let mk1 : VNZ1 → ∀ i : Fin 2, Ideal (S i) := fun J1 i ↦ match i with
    | ⟨0, _⟩ => ⊥
    | ⟨1, _⟩ => J1.1
  let ofSum : VNZ0 ⊕ VNZ1 → (nonZeroCompSubgraph e).verts := fun x ↦
    match x with
    | Sum.inl J0 =>
        let A := mk0 J0
        have hbot : Ideal.pi A ≠ ⊥ := fun h ↦
          J0.2 (congrFun (Ideal.pi_inj.mp (h.trans Ideal.pi_bot.symm)) 0)
        have htop : Ideal.pi A ≠ ⊤ := fun h ↦
          bot_ne_top (congrFun (Ideal.pi_inj.mp (h.trans Ideal.pi_top.symm)) 1)
        let I : Ideal.nonTrivialIdeals R :=
          (Ideal.ringEquivIntersectionGraphCongr e).symm ⟨Ideal.pi A, hbot, htop⟩
        have hmem : I ∈ (Ideal.intersectionGraph R).strongResolvingVertex := by
          rw [dimprod4_vertex (by decide : 2 ≤ 2) S hnotfield R ⟨e⟩]; exact Set.mem_univ _
        have hpos : 0 < zeroCompCount e I := by
          rw [zeroCompCount_def, Finset.card_pos]
          refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hmap : I.1.map (e : R →+* ∀ i, S i) = Ideal.pi A := by
            change ((Ideal.ringEquivIntersectionGraphCongr e I : Ideal (∀ i, S i))) = _
            rw [Ideal.ringEquivIntersectionGraphCongr_apply]
            exact congrArg Subtype.val
              ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
          rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
        ⟨⟨I, hmem⟩, hpos⟩
    | Sum.inr J1 =>
        let A := mk1 J1
        have hbot : Ideal.pi A ≠ ⊥ := fun h ↦
          J1.2 (congrFun (Ideal.pi_inj.mp (h.trans Ideal.pi_bot.symm)) 1)
        have htop : Ideal.pi A ≠ ⊤ := fun h ↦
          bot_ne_top (congrFun (Ideal.pi_inj.mp (h.trans Ideal.pi_top.symm)) 0)
        let I : Ideal.nonTrivialIdeals R :=
          (Ideal.ringEquivIntersectionGraphCongr e).symm ⟨Ideal.pi A, hbot, htop⟩
        have hmem : I ∈ (Ideal.intersectionGraph R).strongResolvingVertex := by
          rw [dimprod4_vertex (by decide : 2 ≤ 2) S hnotfield R ⟨e⟩]; exact Set.mem_univ _
        have hpos : 0 < zeroCompCount e I := by
          rw [zeroCompCount_def, Finset.card_pos]
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hmap : I.1.map (e : R →+* ∀ i, S i) = Ideal.pi A := by
            change ((Ideal.ringEquivIntersectionGraphCongr e I : Ideal (∀ i, S i))) = _
            rw [Ideal.ringEquivIntersectionGraphCongr_apply]
            exact congrArg Subtype.val
              ((Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply _)
          rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
        ⟨⟨I, hmem⟩, hpos⟩
  have left_inv : Function.LeftInverse ofSum toSum := by
    intro u
    ext1; ext1
    apply (Ideal.ringEquivIntersectionGraphCongr e).injective
    ext1
    change ((Ideal.ringEquivIntersectionGraphCongr e (ofSum (toSum u)).1.1 : Ideal (∀ i, S i))) =
      u.1.1.1.map (e : R →+* ∀ i, S i)
    rw [Ideal.ringEquivIntersectionGraphCongr_apply]
    dsimp only [toSum]
    split_ifs with h0
    · dsimp only [ofSum]
      rw [← Ideal.ringEquivIntersectionGraphCongr_apply,
        (Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply]
      conv_rhs => rw [← Ideal.piOrderIso.symm_apply_apply (u.1.1.1.map (e : R →+* ∀ i, S i))]
      dsimp only
      congr 1; funext i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact h0.symm
      · rfl
    · have h1 : Ideal.piOrderIso (u.1.1.1.map (e : R →+* ∀ i, S i)) 1 = ⊥ :=
        (hex_bot u).resolve_left h0
      dsimp only [ofSum]
      rw [← Ideal.ringEquivIntersectionGraphCongr_apply,
        (Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply]
      conv_rhs => rw [← Ideal.piOrderIso.symm_apply_apply (u.1.1.1.map (e : R →+* ∀ i, S i))]
      dsimp only
      congr 1; funext i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rfl
      · exact h1.symm
  have right_inv : Function.RightInverse ofSum toSum := by
    rintro (J0 | J1)
    · have hmap : (ofSum (Sum.inl J0)).1.1.1.map (e : R →+* ∀ i, S i) = Ideal.pi (mk0 J0) := by
        dsimp only [ofSum]
        rw [← Ideal.ringEquivIntersectionGraphCongr_apply,
          (Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply]
      have hpi0 : Ideal.piOrderIso ((ofSum (Sum.inl J0)).1.1.1.map (e : R →+* ∀ i, S i)) 0 =
          J0.1 := by
        rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
      have hne0 : Ideal.piOrderIso ((ofSum (Sum.inl J0)).1.1.1.map (e : R →+* ∀ i, S i)) 0 ≠ ⊥ :=
        fun h ↦ J0.2 (hpi0.symm.trans h)
      dsimp only [toSum]
      split_ifs with h0
      · exact (hne0 h0).elim
      · exact congrArg Sum.inl (Subtype.ext hpi0)
    · have hmap : (ofSum (Sum.inr J1)).1.1.1.map (e : R →+* ∀ i, S i) = Ideal.pi (mk1 J1) := by
        dsimp only [ofSum]
        rw [← Ideal.ringEquivIntersectionGraphCongr_apply,
          (Ideal.ringEquivIntersectionGraphCongr e).apply_symm_apply]
      have hpi0 : Ideal.piOrderIso ((ofSum (Sum.inr J1)).1.1.1.map (e : R →+* ∀ i, S i)) 0 =
          ⊥ := by
        rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
      have hpi1 : Ideal.piOrderIso ((ofSum (Sum.inr J1)).1.1.1.map (e : R →+* ∀ i, S i)) 1 =
          J1.1 := by
        rw [hmap, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
      dsimp only [toSum]
      split_ifs
      exact congrArg Sum.inr (Subtype.ext hpi1)
  let eqv1 : (nonZeroCompSubgraph e).verts ≃ VNZ0 ⊕ VNZ1 :=
    ⟨toSum, ofSum, left_inv, right_inv⟩
  let eqv2 : VNZ0 ⊕ VNZ1 ≃ Fin 6 :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard0, hcard1])
  let eqv := eqv1.trans eqv2
  refine
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        rw [SimpleGraph.top_adj, ne_eq, eqv.injective.eq_iff, nonZeroCompSubgraph_coe_adj]
        refine ⟨fun huv ↦ ?_, fun hadj ↦ ?_⟩
        · by_cases hsame : sameSupport e u.1.1 v.1.1
          · exact dimprod4_adj_of_sameSupport e u.1 v.1 (Subtype.coe_ne_coe.mpr huv) hsame
          · rw [dimprod4_adj_of_not_sameSupport (by decide : 2 ≤ 2) hnotfield e u.1 v.1 hsame,
              Ideal.intersectionGraph_adj, not_and, not_not]
            intro _
            apply e.idealComapOrderIso.symm.injective
            change e.idealComapOrderIso.symm (u.1.1.1 ⊓ v.1.1.1) = e.idealComapOrderIso.symm ⊥
            rw [OrderIso.map_inf e.idealComapOrderIso.symm, OrderIso.map_bot]
            change u.1.1.1.map (e : R →+* ∀ i, S i) ⊓ v.1.1.1.map (e : R →+* ∀ i, S i) = ⊥
            rw [← Ideal.piOrderIso.symm_apply_apply (u.1.1.1.map (e : R →+* ∀ i, S i)),
              ← Ideal.piOrderIso.symm_apply_apply (v.1.1.1.map (e : R →+* ∀ i, S i))]
            change Ideal.pi _ ⊓ Ideal.pi _ = ⊥
            rw [Ideal.pi_inf]
            rcases hex_bot u with hu0 | hu1 <;> rcases hex_bot v with hv0 | hv1
            · exfalso
              apply hsame
              intro k
              rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
              · exact iff_of_true hu0 hv0
              · exact iff_of_false
                  (fun h ↦ (Ideal.ringEquivIntersectionGraphCongr e u.1.1).2.1 (by
                    change u.1.1.1.map (e : R →+* ∀ i, S i) = ⊥
                    rw [← Ideal.piOrderIso.symm_apply_apply (u.1.1.1.map (e : R →+* ∀ i, S i))]
                    exact hpi_bot2 _ hu0 h))
                  (fun h ↦ (Ideal.ringEquivIntersectionGraphCongr e v.1.1).2.1 (by
                    change v.1.1.1.map (e : R →+* ∀ i, S i) = ⊥
                    rw [← Ideal.piOrderIso.symm_apply_apply (v.1.1.1.map (e : R →+* ∀ i, S i))]
                    exact hpi_bot2 _ hv0 h))
            · exact hpi_bot2 _ (by simp [hu0]) (by simp [hv1])
            · exact hpi_bot2 _ (by simp [hv0]) (by simp [hu1])
            · exfalso
              apply hsame
              intro k
              rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
              · exact iff_of_false
                  (fun h ↦ (Ideal.ringEquivIntersectionGraphCongr e u.1.1).2.1 (by
                    change u.1.1.1.map (e : R →+* ∀ i, S i) = ⊥
                    rw [← Ideal.piOrderIso.symm_apply_apply (u.1.1.1.map (e : R →+* ∀ i, S i))]
                    exact hpi_bot2 _ h hu1))
                  (fun h ↦ (Ideal.ringEquivIntersectionGraphCongr e v.1.1).2.1 (by
                    change v.1.1.1.map (e : R →+* ∀ i, S i) = ⊥
                    rw [← Ideal.piOrderIso.symm_apply_apply (v.1.1.1.map (e : R →+* ∀ i, S i))]
                    exact hpi_bot2 _ h hv1))
              · exact iff_of_true hu1 hv1
        · exact fun heq ↦ hadj.ne (by rw [heq]) }

/-- Graph invariants for a direct product $R \cong S_0 \times S_1$ of two commutative local
Artinian PIR non-fields with $|\mathrm{Id}^*(S_0)| = |\mathrm{Id}^*(S_1)| = 2$:
`|V(G(R))| = 14`, `G(R)_{SR} ≃g K_8 ⊕ K_6`, `indepNum = 2`, and `strongMetricDim = 12`. -/
theorem example_prod_two_nonfield_pirs (S : Fin 2 → Type*) [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (hn : ∀ i, Nat.card (Ideal.nonTrivialIdeals (S i)) = 2)
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ((i : Fin 2) → S i))) :
    Nat.card (Ideal.nonTrivialIdeals R) = 14 ∧
      Nonempty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
        (⊤ : SimpleGraph (Fin 8)) ⊕g (⊤ : SimpleGraph (Fin 6))) ∧
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 ∧
      (Ideal.intersectionGraph R).strongMetricDim = 12 := by
  obtain ⟨e⟩ := hR
  have hfin : ∀ i, Finite (Ideal (S i)) := fun i ↦
    IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
  have h14 : Nat.card (Ideal.nonTrivialIdeals R) = 14 := by
    rw [Nat.card_congr (Ideal.ringEquivIntersectionGraphCongr e).toEquiv,
      Ideal.card_nonTrivialIdeals_pi S (by
        simp [IsLocalRing.card_ideal_eq_nonTrivial_add_two, hn])]
    simp [IsLocalRing.card_ideal_eq_nonTrivial_add_two, hn]
  have hiso : Nonempty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
      (⊤ : SimpleGraph (Fin 8)) ⊕g (⊤ : SimpleGraph (Fin 6))) :=
    ⟨(fig1NonReducedIso hnotfield hn e).trans
      (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl (fig1NonReducedH_iso_top hnotfield hn e))⟩
  have hind : (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 := by
    simpa using dimprod6 (by decide : 2 ≤ 2) S hnotfield R ⟨e⟩
  have hsmd : (Ideal.intersectionGraph R).strongMetricDim = 12 := by
    rw [isomorphism3 (by decide : 2 ≤ 2) S hnotfield R ⟨e⟩]
    simp [hn]
  exact ⟨h14, hiso, hind, hsmd⟩

private def ZMod8 : Type := ZMod 8
private instance : CommRing ZMod8 := inferInstanceAs (CommRing (ZMod 8))
private instance : Nontrivial ZMod8 := (⟨⟨0, 1, by decide⟩⟩ : Nontrivial (Fin 8))
private instance : Fintype ZMod8 := inferInstanceAs (Fintype (ZMod 8))
private instance : DecidableEq ZMod8 := inferInstanceAs (DecidableEq (ZMod 8))
private instance : IsArtinianRing ZMod8 := inferInstanceAs (IsArtinianRing (ZMod 8))

private instance : IsLocalRing ZMod8 := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  fin_cases a
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨⟨7, 7, rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨3, 3, rfl, rfl⟩, rfl⟩
  · exact Or.inr ⟨⟨5, 5, rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨5, 5, rfl, rfl⟩, rfl⟩
  · exact Or.inr ⟨⟨3, 3, rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨7, 7, rfl, rfl⟩, rfl⟩

private instance : IsPrincipalIdealRing ZMod8 :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom ZMod8) ZMod.intCast_surjective

private lemma zmod8_not_isField : ¬ IsField ZMod8 := fun hF ↦ by
  obtain ⟨x, hx⟩ := hF.mul_inv_cancel (show (2 : ZMod8) ≠ 0 by decide)
  revert hx; fin_cases x <;> decide

private lemma zmod8_mem_even (K : Ideal ZMod8) (hu : ∀ x ∈ K, ¬ IsUnit x) :
    ∀ x : ZMod8, x ∈ K → x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
  intro x hxK
  fin_cases x
  · exact Or.inl rfl
  · exact absurd ⟨1, rfl⟩ (hu 1 hxK)
  · exact Or.inr (Or.inl rfl)
  · exact absurd ⟨⟨3, 3, rfl, rfl⟩, rfl⟩ (hu 3 hxK)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd ⟨⟨5, 5, rfl, rfl⟩, rfl⟩ (hu 5 hxK)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd ⟨⟨7, 7, rfl, rfl⟩, rfl⟩ (hu 7 hxK)

private lemma zmod8_ideal_eq_cases (K : Ideal ZMod8) :
    K = ⊥ ∨ K = Ideal.span {(4 : ZMod8)} ∨ K = Ideal.span {(2 : ZMod8)} ∨ K = ⊤ := by
  by_cases hu : ∃ x ∈ K, IsUnit x
  · obtain ⟨x, hxK, hxu⟩ := hu
    exact Or.inr (Or.inr (Or.inr (Ideal.eq_top_of_isUnit_mem K hxK hxu)))
  · push Not at hu
    have hmem_even := zmod8_mem_even K hu
    by_cases h2 : (2 : ZMod8) ∈ K ∨ (6 : ZMod8) ∈ K
    · have h2K : (2 : ZMod8) ∈ K := by
        rcases h2 with h2 | h6
        · exact h2
        · have hneg : -(6 : ZMod8) = 2 := by decide
          exact hneg ▸ K.neg_mem h6
      refine Or.inr (Or.inr (Or.inl (le_antisymm (fun x hxK ↦ ?_)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2K)))))
      rcases hmem_even x hxK with rfl | rfl | rfl | rfl
      · exact Ideal.zero_mem _
      · exact Ideal.subset_span rfl
      · have hm : (2 : ZMod8) * 2 = 4 := by decide
        exact hm ▸ Ideal.mul_mem_left _ 2 (Ideal.subset_span rfl)
      · have hm : (3 : ZMod8) * 2 = 6 := by decide
        exact hm ▸ Ideal.mul_mem_left _ 3 (Ideal.subset_span rfl)
    · push Not at h2
      by_cases h4 : (4 : ZMod8) ∈ K
      · refine Or.inr (Or.inl (le_antisymm (fun x hxK ↦ ?_)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h4))))
        rcases hmem_even x hxK with rfl | rfl | rfl | rfl
        · exact Ideal.zero_mem _
        · exact absurd hxK h2.1
        · exact Ideal.subset_span rfl
        · exact absurd hxK h2.2
      · refine Or.inl (le_antisymm (fun x hxK ↦ ?_) bot_le)
        rcases hmem_even x hxK with rfl | rfl | rfl | rfl
        · exact rfl
        · exact absurd hxK h2.1
        · exact absurd hxK h4
        · exact absurd hxK h2.2

private lemma zmod8_card_nonTrivialIdeals : Nat.card (Ideal.nonTrivialIdeals ZMod8) = 2 := by
  let I4 : Ideal ZMod8 := Ideal.span {(4 : ZMod8)}
  let I2 : Ideal ZMod8 := Ideal.span {(2 : ZMod8)}
  have hI4_mem : I4 ∈ Ideal.nonTrivialIdeals ZMod8 := by
    refine ⟨?_, ?_⟩
    · intro h
      have h4 : (4 : ZMod8) ∈ (⊥ : Ideal ZMod8) := h ▸ Ideal.subset_span rfl
      exact (by decide : (4 : ZMod8) ≠ 0) (Ideal.mem_bot.mp h4)
    · intro h
      have h1 : (1 : ZMod8) ∈ I4 := h ▸ Submodule.mem_top
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
      revert hq; fin_cases q <;> decide
  have hI2_mem : I2 ∈ Ideal.nonTrivialIdeals ZMod8 := by
    refine ⟨?_, ?_⟩
    · intro h
      have h2 : (2 : ZMod8) ∈ (⊥ : Ideal ZMod8) := h ▸ Ideal.subset_span rfl
      exact (by decide : (2 : ZMod8) ≠ 0) (Ideal.mem_bot.mp h2)
    · intro h
      have h1 : (1 : ZMod8) ∈ I2 := h ▸ Submodule.mem_top
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
      revert hq; fin_cases q <;> decide
  have hI4_ne_I2 : I4 ≠ I2 := by
    intro h
    have h2 : (2 : ZMod8) ∈ I4 := h ▸ Ideal.subset_span rfl
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h2
    revert hq; fin_cases q <;> decide
  let eqv : Bool ≃ Ideal.nonTrivialIdeals ZMod8 :=
    { toFun := fun b ↦ if b then ⟨I2, hI2_mem⟩ else ⟨I4, hI4_mem⟩
      invFun := fun K ↦ decide (K.1 = I2)
      left_inv := fun b ↦ by
        cases b
        · simp [hI4_ne_I2]
        · simp
      right_inv := fun ⟨K, hK1, hK2⟩ ↦ by
        rcases zmod8_ideal_eq_cases K with rfl | rfl | rfl | rfl
        · exact absurd rfl hK1
        · have hf : decide (Ideal.span {(4 : ZMod8)} = I2) = false :=
            decide_eq_false hI4_ne_I2
          change (if decide (Ideal.span {(4 : ZMod8)} = I2) then
            (⟨I2, hI2_mem⟩ : Ideal.nonTrivialIdeals ZMod8) else ⟨I4, hI4_mem⟩) = _
          rw [hf]
          rfl
        · have ht : decide (Ideal.span {(2 : ZMod8)} = I2) = true :=
            decide_eq_true rfl
          change (if decide (Ideal.span {(2 : ZMod8)} = I2) then
            (⟨I2, hI2_mem⟩ : Ideal.nonTrivialIdeals ZMod8) else ⟨I4, hI4_mem⟩) = _
          rw [ht]
          rfl
        · exact absurd rfl hK2 }
  rw [Nat.card_congr eqv.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Concrete instantiation on `R = Fin 2 → ZMod 8` of two non-field local PIR factors of
ideal count `2`: `|V(G(R))| = 14`, `G(R)_{SR} ≃g K_8 ⊕ K_6`, `indepNum = 2`, and
`strongMetricDim = 12`. -/
theorem example_fin_two_zmod8 :
    Nat.card (Ideal.nonTrivialIdeals (Fin 2 → ZMod 8)) = 14 ∧
      Nonempty ((Ideal.intersectionGraph (Fin 2 → ZMod 8)).strongResolvingVertexGraph ≃g
        (⊤ : SimpleGraph (Fin 8)) ⊕g (⊤ : SimpleGraph (Fin 6))) ∧
      (Ideal.intersectionGraph (Fin 2 → ZMod 8)).strongResolvingVertexGraph.indepNum = 2 ∧
      (Ideal.intersectionGraph (Fin 2 → ZMod 8)).strongMetricDim = 12 := by
  let e : (Fin 2 → ZMod 8) ≃+* (Fin 2 → ZMod8) := RingEquiv.refl _
  let g := Ideal.ringEquivIntersectionGraphCongr e
  obtain ⟨h14, ⟨hiso⟩, hind, hsmd⟩ := example_prod_two_nonfield_pirs (fun _ ↦ ZMod8)
    (fun _ ↦ zmod8_not_isField) (fun _ ↦ zmod8_card_nonTrivialIdeals)
    (Fin 2 → ZMod8) ⟨RingEquiv.refl _⟩
  refine ⟨?_, ⟨g.strongResolvingVertexGraphCongr.trans hiso⟩, ?_, ?_⟩
  · rw [Nat.card_congr g.toEquiv]; exact h14
  · rw [SimpleGraph.indepNum_eq_of_iso g.strongResolvingVertexGraphCongr]; exact hind
  · rw [SimpleGraph.Iso.strongMetricDim_eq g]; exact hsmd

end Section3Example

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def ZMod4 : Type := ZMod 4
private instance : CommRing ZMod4 := inferInstanceAs (CommRing (ZMod 4))
private instance : Nontrivial ZMod4 := (⟨⟨0, 1, by decide⟩⟩ : Nontrivial (Fin 4))
private instance : Fintype ZMod4 := inferInstanceAs (Fintype (ZMod 4))
private instance : DecidableEq ZMod4 := inferInstanceAs (DecidableEq (ZMod 4))
private instance : IsArtinianRing ZMod4 := inferInstanceAs (IsArtinianRing (ZMod 4))

private instance : IsLocalRing ZMod4 := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  fin_cases a
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨⟨3, 3, rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨3, 3, rfl, rfl⟩, rfl⟩

private instance : IsPrincipalIdealRing ZMod4 :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom ZMod4) ZMod.intCast_surjective

private lemma zmod4_not_isField : ¬ IsField ZMod4 := fun hF ↦ by
  obtain ⟨x, hx⟩ := hF.mul_inv_cancel (show (2 : ZMod4) ≠ 0 by decide)
  revert hx; fin_cases x <;> decide

private lemma zmod4_card_nonTrivialIdeals : Nat.card (Ideal.nonTrivialIdeals ZMod4) = 1 := by
  have h1 := IsLocalRing.one_le_card_nonTrivialIdeals_of_not_isField zmod4_not_isField
  let m0 := IsLocalRing.maximalIdeal ZMod4
  have hsub : Subsingleton (Ideal.nonTrivialIdeals ZMod4) := by
    refine ⟨fun ⟨I, hI1, hI2⟩ ⟨J, hJ1, hJ2⟩ ↦ Subtype.ext ?_⟩
    have heq : ∀ K : Ideal ZMod4, K ≠ ⊥ → K ≠ ⊤ → K = m0 := fun K hK1 hK2 ↦ by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hK2) fun y hy ↦ ?_
      obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK1
      have hxu : ¬ IsUnit x := fun hu ↦ hK2 (Ideal.eq_top_of_isUnit_mem K hxK hu)
      have hyu : ¬ IsUnit y := fun hu ↦
        (IsLocalRing.maximalIdeal.isMaximal ZMod4).ne_top (Ideal.eq_top_of_isUnit_mem m0 hy hu)
      have hx2 : x = 2 := by
        fin_cases x <;> first | exact (hx0 rfl).elim | exact (hxu ⟨1, rfl⟩).elim | rfl |
          exact (hxu ⟨⟨3, 3, rfl, rfl⟩, rfl⟩).elim
      have hy02 : y = 0 ∨ y = 2 := by
        fin_cases y <;> first | exact Or.inl rfl | exact (hyu ⟨1, rfl⟩).elim | exact Or.inr rfl |
          exact (hyu ⟨⟨3, 3, rfl, rfl⟩, rfl⟩).elim
      rcases hy02 with rfl | rfl
      · exact K.zero_mem
      · rw [← hx2]; exact hxK
    exact (heq I hI1 hI2).trans (heq J hJ1 hJ2).symm
  exact Nat.le_antisymm (Finite.card_le_one_iff_subsingleton.mpr hsub) h1

/-- Intended-domain non-vacuity witness for `dimprod22` on `Fin 3 → ZMod 2`. -/
theorem nonvacuity_dimprod22 :
    (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongMetricDim = 3 := by
  simpa using dimprod22 (by decide : 2 ≤ 3) (fun _ ↦ ZMod 2) (Fin 3 → ZMod 2) ⟨RingEquiv.refl _⟩

/-- Intended-domain non-vacuity witness for `isomorphism3` on `Fin 2 → ZMod 8`. -/
theorem nonvacuity_isomorphism3 :
    (Ideal.intersectionGraph (Fin 2 → ZMod 8)).strongMetricDim = 12 :=
  example_fin_two_zmod8.2.2.2

/-- Intended-domain non-vacuity witness for `isomorphism4` in the generic branch
(`∏ (nᵢ + 1) = 4 ≥ 3`) on `(Fin 2 → ZMod 4) × (Fin 1 → ZMod 2)`. -/
theorem nonvacuity_isomorphism4_generic :
    (Ideal.intersectionGraph ((Fin 2 → ZMod 4) × (Fin 1 → ZMod 2))).strongMetricDim = 12 := by
  let e : ((Fin 2 → ZMod 4) × (Fin 1 → ZMod 2)) ≃+*
      ((i : Fin 2) → ZMod4) × ((j : Fin 1) → ZMod 2) := RingEquiv.refl _
  rw [SimpleGraph.Iso.strongMetricDim_eq (Ideal.ringEquivIntersectionGraphCongr e)]
  rw [isomorphism4 (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (fun _ ↦ ZMod4)
    (fun _ ↦ zmod4_not_isField) (fun _ ↦ ZMod 2) _ ⟨RingEquiv.refl _⟩]
  simp only [Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
  decide

/-- Intended-domain non-vacuity witness for `isomorphism4` in the boundary branch
(`∏ (nᵢ + 1) = 2`) on `(Fin 1 → ZMod 4) × (Fin 1 → ZMod 2)`. -/
theorem nonvacuity_isomorphism4_boundary :
    (Ideal.intersectionGraph ((Fin 1 → ZMod 4) × (Fin 1 → ZMod 2))).strongMetricDim = 2 := by
  let e : ((Fin 1 → ZMod 4) × (Fin 1 → ZMod 2)) ≃+*
      ((i : Fin 1) → ZMod4) × ((j : Fin 1) → ZMod 2) := RingEquiv.refl _
  rw [SimpleGraph.Iso.strongMetricDim_eq (Ideal.ringEquivIntersectionGraphCongr e)]
  rw [isomorphism4 (by decide : 1 ≤ 1) (by decide : 1 ≤ 1) (fun _ ↦ ZMod4)
    (fun _ ↦ zmod4_not_isField) (fun _ ↦ ZMod 2) _ ⟨RingEquiv.refl _⟩]
  simp only [Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
  decide

end NonVacuityWitnesses

end Papers.arxiv_2309_13284
