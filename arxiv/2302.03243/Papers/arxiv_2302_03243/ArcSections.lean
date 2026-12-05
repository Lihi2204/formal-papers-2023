module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "The Extension of the
   Desargues Theorem, the Converse, Symmetry and Enumeration", arXiv:2302.03243v1,
   https://arxiv.org/abs/2302.03243v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03243.ArcCoords
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Hyperplane Sections of Arcs and Canonical Configuration Sets

Formalization of Remark 4.2 and Section 5 of
Aiden A. Bruen, *"The Extension of the Desargues Theorem, the Converse, Symmetry and Enumeration"*
(`arXiv:2302.03243v1`), together with the canonical `Finset` configuration carriers `configPointSet`
and `edgeMeetSet` shared across Sections 9–11, under standard Lean axioms.

## Main declarations

* `hyperplaneSectionPoint`: unique intersection `(p ∨ q) ∩ H` of a line avoiding `H` at `p` with a
  hyperplane `H`, together with symmetry, distinctness `hyperplaneSectionPoint_arc_eq_iff`, and
  collinear-triple law `hyperplaneSectionPoint_arc_collinear_triple`.
* `section_subset_finrank`, `section_subspace_injOn`, `ncard_section_subspace_image`: subspace
  dimensions, vertex-projection generation, and `(n + 3).choose k` enumeration for sections of an
  `(n + 3)`-arc in `Σ_{n+1}` by a hyperplane `H = Σ_n`.
* `example_completeQuadrilateral`, `example_completeQuadrilateral_projection`: complete
  quadrilateral section and complete quadrangle projection of a `4`-point arc subset.
* `not_exists_five_arc_disjoint_hyperplane_card_two`: over a field of order `2`, no `5`-arc in
  `Σ_3` avoids a plane `H`.
* `pairFinset`, `pairSectionPoint`, `configPointSet`, `edgeMeetPairs`, `edgeMeetSet`: canonical
  `(n + 3).choose 2`-point section configuration `X_n` and `(n + 1).choose 2` edge-meet subset
  `Y_n`.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 4, Remark 4.2: `not_exists_five_arc_disjoint_hyperplane_card_two` (valid `PG(3, 2)`
  `5`-arc counting obstruction; see `README.md#formalization-notes` for Erratum #3).
* Section 5: `hyperplaneSectionPoint`,
  `hyperplaneSectionPoint_arc_eq_iff`, `hyperplaneSectionPoint_arc_collinear_triple`.
* Section 5, Example 5.1:
  `example_completeQuadrilateral`, `example_completeQuadrilateral_projection`.
* Section 5, Theorem 5.2: `section_subset_finrank`.
* Section 5, Theorem 5.3: `section_subspace_injOn`, `ncard_section_subspace_image`.
* Section 9: `pairFinset`, `pairSectionPoint`, `configPointSet`,
  `edgeMeetPairs`, `edgeMeetSet`.

## Formalization Notes

Remark 4.2's `10 > 7` counting argument in `PG(2, 2)` refutes the existence of a `5`-arc avoiding a
plane in `PG(3, 2)` (`not_exists_five_arc_disjoint_hyperplane_card_two`), rather than Theorem 3.1 at
`n = 3`; see `README.md#formalization-notes` (Erratum #3).
-/

public section

open scoped LinearAlgebra.Projectivization
open Projectivization hiding Subspace

namespace Papers.arxiv_2302_03243

open ArcSectionInternal

section Helpers

private lemma subspace_eq_of_le_of_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L M : Projectivization.Subspace F V} [Module.Finite F M.submodule]
    (hLM : L ≤ M) (hdim : Module.finrank F L.submodule = Module.finrank F M.submodule) : L = M :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hLM) hdim)

private lemma mem_span_point_iff_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {p q : ℙ F V} : q ∈ Projectivization.Subspace.span {p} ↔ q = p := by
  rw [← joinLine_self]; exact mem_joinLine_self_iff

private lemma subspace_inf_le_left {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ A := fun _ h ↦ h.1

private lemma subspace_le_inf {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {C A B : Projectivization.Subspace F V} (hCA : C ≤ A) (hCB : C ≤ B) : C ≤ A ⊓ B :=
  fun _ hx ↦ ⟨hCA hx, hCB hx⟩

end Helpers

/-! ### Hyperplane Sections of an `(n + 3)`-Arc -/

section HyperplaneSection

/-- Every line `joinLine p q` (`p ≠ q`) with `p ∉ H` meets a codimension-`1` subspace `H` in a
unique point. -/
theorem existsUnique_mem_joinLine_inter_hyperplane {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (H : Projectivization.Subspace F V) {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) :
    ∃! x : ℙ F V, x ∈ joinLine p q ∧ x ∈ H := by
  have hne := Projectivization.Subspace.nonempty_inter_projectivization_of_finrank_quotient_eq_one
    (L := joinLine p q) hH (mem_joinLine_left p q) (mem_joinLine_right p q) hpq
  rw [Projectivization.Subspace.submodule.symm_apply_apply H] at hne
  obtain ⟨x, hxH, hxpq⟩ := hne
  refine ⟨x, ⟨hxpq, hxH⟩, fun y ⟨hypq, hyH⟩ ↦ ?_⟩; by_contra hxy
  have heq : joinLine y x = joinLine p q := subspace_eq_of_le_of_finrank_eq
    (joinLine_le_iff.mpr ⟨hypq, hxpq⟩) ((finrank_submodule_joinLine_eq_two_iff.mpr hxy).trans
      (finrank_submodule_joinLine_eq_two_iff.mpr hpq).symm)
  exact hp (joinLine_le_iff.mpr ⟨hyH, hxH⟩ (heq ▸ mem_joinLine_left p q))

/-- Unique point of intersection `(p ∨ q) ∩ H` when `H` has codimension `1` and `p ≠ q`, `p ∉ H`
(defaulting to `p` outside those domain hypotheses). -/
noncomputable def hyperplaneSectionPoint {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (H : Projectivization.Subspace F V) (p q : ℙ F V) : ℙ F V := by
  classical
  exact if h : Module.finrank F (V ⧸ H.submodule) = 1 ∧ p ≠ q ∧ p ∉ H then
    Classical.choose (existsUnique_mem_joinLine_inter_hyperplane H h.1 h.2.1 h.2.2).exists
  else p

/-- Definitional unfolding of `hyperplaneSectionPoint`. -/
theorem hyperplaneSectionPoint_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (H : Projectivization.Subspace F V) (p q : ℙ F V) :
    hyperplaneSectionPoint H p q = (by
      classical
      exact if h : Module.finrank F (V ⧸ H.submodule) = 1 ∧ p ≠ q ∧ p ∉ H then
        Classical.choose (existsUnique_mem_joinLine_inter_hyperplane H h.1 h.2.1 h.2.2).exists
      else p) := by rfl

/-- Membership specification of `hyperplaneSectionPoint H p q` on `joinLine p q` and `H`. -/
theorem hyperplaneSectionPoint_spec {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) :
    hyperplaneSectionPoint H p q ∈ joinLine p q ∧ hyperplaneSectionPoint H p q ∈ H := by
  classical
  rw [hyperplaneSectionPoint_def]
  split_ifs with h
  · exact Classical.choose_spec
      (existsUnique_mem_joinLine_inter_hyperplane H h.1 h.2.1 h.2.2).exists
  · exact absurd ⟨hH, hpq, hp⟩ h

@[simp] theorem hyperplaneSectionPoint_mem_joinLine {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) :
    hyperplaneSectionPoint H p q ∈ joinLine p q := (hyperplaneSectionPoint_spec hH hpq hp).1

@[simp] theorem hyperplaneSectionPoint_mem_hyperplane {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) :
    hyperplaneSectionPoint H p q ∈ H := (hyperplaneSectionPoint_spec hH hpq hp).2

/-- Uniqueness characterization of `hyperplaneSectionPoint H p q`. -/
theorem hyperplaneSectionPoint_eq_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {H : Projectivization.Subspace F V} {p q x : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) :
    hyperplaneSectionPoint H p q = x ↔ x ∈ joinLine p q ∧ x ∈ H :=
  ⟨by rintro rfl; exact hyperplaneSectionPoint_spec hH hpq hp, fun hx ↦
    (existsUnique_mem_joinLine_inter_hyperplane H hH hpq hp).unique
      (hyperplaneSectionPoint_spec hH hpq hp) hx⟩

/-- Symmetry of `hyperplaneSectionPoint H p q` when both `p ∉ H` and `q ∉ H`. -/
theorem hyperplaneSectionPoint_comm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) (hq : q ∉ H) :
    hyperplaneSectionPoint H p q = hyperplaneSectionPoint H q p := by
  rw [hyperplaneSectionPoint_eq_iff hH hpq hp, joinLine_comm]
  exact hyperplaneSectionPoint_spec hH hpq.symm hq

/-- The section point `hyperplaneSectionPoint H p q` is distinct from `p` when `p ∉ H`. -/
theorem hyperplaneSectionPoint_ne_left {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) :
    hyperplaneSectionPoint H p q ≠ p := fun h ↦
  hp (h ▸ hyperplaneSectionPoint_mem_hyperplane hH hpq hp)

/-- The section point `hyperplaneSectionPoint H p q` is distinct from `q` when `p, q ∉ H`. -/
theorem hyperplaneSectionPoint_ne_right {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) (hq : q ∉ H) :
    hyperplaneSectionPoint H p q ≠ q := fun h ↦
  hq (h ▸ hyperplaneSectionPoint_mem_hyperplane hH hpq hp)

/-- Joining `p` with `hyperplaneSectionPoint H p q` recovers `joinLine p q`. -/
theorem joinLine_left_hyperplaneSectionPoint {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) :
    joinLine p (hyperplaneSectionPoint H p q) = joinLine p q :=
  joinLine_eq_of_mem_ne (hyperplaneSectionPoint_mem_joinLine hH hpq hp)
    (hyperplaneSectionPoint_ne_left hH hpq hp).symm hpq

/-- Joining `q` with `hyperplaneSectionPoint H p q` recovers `joinLine p q`. -/
theorem joinLine_right_hyperplaneSectionPoint {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) (hq : q ∉ H) :
    joinLine q (hyperplaneSectionPoint H p q) = joinLine p q := by
  rw [hyperplaneSectionPoint_comm hH hpq hp hq, joinLine_comm p q]
  exact joinLine_left_hyperplaneSectionPoint hH hpq.symm hq

/-- Equivariance of `hyperplaneSectionPoint` under linear equivalences. -/
theorem mapEquiv_hyperplaneSectionPoint {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {H : Projectivization.Subspace F V} {p q : ℙ F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) (hpq : p ≠ q) (hp : p ∉ H) (e : V ≃ₗ[F] W) :
    Projectivization.mapEquiv e (hyperplaneSectionPoint H p q) =
      hyperplaneSectionPoint (Projectivization.Subspace.map e.toLinearMap e.injective H)
        (Projectivization.mapEquiv e p) (Projectivization.mapEquiv e q) := by
  let H' := Projectivization.Subspace.map e.toLinearMap e.injective H
  have heQ := Submodule.Quotient.equiv H.submodule H'.submodule e
    (by rw [Projectivization.Subspace.submodule_map])
  have hp' : Projectivization.mapEquiv e p ∉ H' := fun hm ↦ by
    rw [Projectivization.mapEquiv_apply, Projectivization.Subspace.mem_map_iff] at hm
    obtain ⟨r, hr, hre⟩ := hm
    exact hp ((Projectivization.map_injective e.toLinearMap e.injective hre) ▸ hr)
  symm; rw [hyperplaneSectionPoint_eq_iff (heQ.finrank_eq.symm.trans hH)
    ((Projectivization.mapEquiv e).injective.ne hpq) hp']
  have hcol := IsCollineation.mapEquiv e
  refine ⟨?_, ?_⟩
  · rw [← hcol.subspaceOrderIso_joinLine, hcol.apply_mem_subspaceOrderIso_iff]
    exact hyperplaneSectionPoint_mem_joinLine hH hpq hp
  · rw [Projectivization.mapEquiv_apply, Projectivization.Subspace.mem_map_iff]
    exact ⟨_, hyperplaneSectionPoint_mem_hyperplane hH hpq hp, rfl⟩

/-- Distinctness of section points `(i, j)` for `2 ≤ n`: `(i, j) = (k, l)` iff `{i, j} = {k, l}`. -/
theorem hyperplaneSectionPoint_arc_eq_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H)
    {i j k l : Fin (n + 3)} (hij : i ≠ j) (hkl : k ≠ l) :
    hyperplaneSectionPoint H (Γ i) (Γ j) = hyperplaneSectionPoint H (Γ k) (Γ l) ↔
      ({i, j} : Finset (Fin (n + 3))) = {k, l} := by
  classical
  have : FiniteDimensional F V := hΓ.finiteDimensional; have hHq := hH.finrank_quotient_eq_one
  constructor
  · intro heq; let x := hyperplaneSectionPoint H (Γ i) (Γ j)
    have hxp₁ := hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hij) (hΓH i)
    have hxp₂ : x ∈ joinLine (Γ k) (Γ l) := by
      rw [show x = hyperplaneSectionPoint H (Γ k) (Γ l) from heq]
      exact hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hkl) (hΓH k)
    let L₁ := joinLine (Γ i) (Γ j); let L₂ := joinLine (Γ k) (Γ l)
    have hinf_pos : 1 ≤ Module.finrank F (L₁ ⊓ L₂).submodule := by
      have h1 : Module.finrank F (Projectivization.Subspace.span {x}).submodule = 1 := by
        rw [Projectivization.Subspace.submodule_span_singleton, finrank_submodule]
      exact h1 ▸ Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone
        (Projectivization.Subspace.span_le_subspace_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨hxp₁, hxp₂⟩)))
    have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂
    have hL₁ : Module.finrank F L₁.submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr (hΓ.injective.ne hij)
    have hL₂ : Module.finrank F L₂.submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr (hΓ.injective.ne hkl)
    have hsup_eq : L₁ ⊔ L₂ = Projectivization.Subspace.span
        (Γ '' (({i, j} ∪ {k, l} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))) := by
      dsimp only [L₁, L₂]; rw [joinLine_def, joinLine_def, ← Projectivization.Subspace.span_union,
        Finset.coe_union, Set.image_union]; simp
    have hfin_union : Module.finrank F (L₁ ⊔ L₂).submodule =
        ({i, j} ∪ {k, l} : Finset (Fin (n + 3))).card := by
      rw [hsup_eq]; exact hΓ.finrank_span_image ((Finset.card_union_le _ _).trans
        (by rw [Finset.card_pair hij, Finset.card_pair hkl]; omega))
    have hcard_ge2 : 2 ≤ ({i, j} ∪ {k, l} : Finset (Fin (n + 3))).card :=
      (Finset.card_pair hij).symm ▸ Finset.card_le_card Finset.subset_union_left
    rcases Nat.eq_or_lt_of_le hcard_ge2 with h2 | hgt2
    · exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (by rw [Finset.card_pair hij, ← h2])).trans
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right
          (by rw [Finset.card_pair hkl, ← h2])).symm
    · exfalso
      have h3 : ({i, j} ∪ {k, l} : Finset (Fin (n + 3))).card = 3 := by omega
      have h_inter_ne : ({i, j} ∩ {k, l} : Finset (Fin (n + 3))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hem
        have hsum := Finset.card_union_add_card_inter ({i, j} : Finset (Fin (n + 3))) {k, l}
        rw [hem, Finset.card_empty, Finset.card_pair hij, Finset.card_pair hkl, h3] at hsum; omega
      obtain ⟨m, hm⟩ := h_inter_ne; obtain ⟨hm₁, hm₂⟩ := Finset.mem_inter.mp hm
      have hx_ne : x ≠ Γ m := fun h ↦ hΓH m
        (h ▸ hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hij) (hΓH i))
      have hmemL : ∀ {a b : Fin (n + 3)}, m ∈ ({a, b} : Finset _) →
          Γ m ∈ joinLine (Γ a) (Γ b) := fun hab ↦ by
        rcases Finset.mem_insert.mp hab with rfl | hb
        · exact mem_joinLine_left _ _
        · rw [Finset.mem_singleton.mp hb]; exact mem_joinLine_right _ _
      have hmx₁ : joinLine (Γ m) x = L₁ := subspace_eq_of_le_of_finrank_eq
        (joinLine_le_iff.mpr ⟨hmemL hm₁, hxp₁⟩)
        (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hx_ne.symm, hL₁])
      have hmx₂ : joinLine (Γ m) x = L₂ := subspace_eq_of_le_of_finrank_eq
        (joinLine_le_iff.mpr ⟨hmemL hm₂, hxp₂⟩)
        (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hx_ne.symm, hL₂])
      have hdim_sup : Module.finrank F (L₁ ⊔ L₂).submodule = 2 := by
        rw [← hmx₁, hmx₂, sup_idem, hL₂]
      rw [hfin_union] at hdim_sup; omega
  · intro heq
    have hi : i = k ∨ i = l := by
      have : i ∈ ({k, l} : Finset _) := heq ▸ Finset.mem_insert_self i {j}; simpa using this
    have hj : j = k ∨ j = l := by
      have : j ∈ ({k, l} : Finset _) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      simpa using this
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | exact absurd rfl hij | rfl |
        exact hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hij) (hΓH _) (hΓH _)

/-- Any `(t + 1)`-subset `S` (`1 ≤ t ≤ n + 1`) of an `(n + 3)`-arc `Γ` in `Σ_{n+1}` avoiding a
hyperplane `H` spans a `t`-space (`finrank = t + 1`) whose section `span (Γ '' S) ⊓ H` has
`finrank = t` (projective dimension `t - 1`) and is generated both by all section points `(i, j)`
(`i, j ∈ S`, `i ≠ j`) and by the projection of `S \ {i₀}` from any `i₀ ∈ S`. -/
theorem section_subset_finrank {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ n + 1)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H)
    {S : Finset (Fin (n + 3))} (hS : S.card = t + 1) :
    Independent (fun i : S ↦ Γ i.1) ∧
      Module.finrank F (Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3))))).submodule =
        t + 1 ∧
      Module.finrank F
          (Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H).submodule =
        t ∧
      (Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H) =
        Projectivization.Subspace.span
          {p : ℙ F V | ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ p = hyperplaneSectionPoint H (Γ i) (Γ j)} ∧
      ∀ i₀ ∈ S,
        (Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H) =
          Projectivization.Subspace.span
            (Set.range fun j : {j : Fin (n + 3) // j ∈ S ∧ j ≠ i₀} ↦
              hyperplaneSectionPoint H (Γ i₀) (Γ j.1)) ∧
          Independent fun j : {j : Fin (n + 3) // j ∈ S ∧ j ≠ i₀} ↦
            hyperplaneSectionPoint H (Γ i₀) (Γ j.1) := by
  classical
  have : FiniteDimensional F V := hΓ.finiteDimensional; have hHq := hH.finrank_quotient_eq_one
  have hInd := hΓ.independent_subset (by omega : S.card ≤ n + 2)
  have hdimS : Module.finrank F
      (Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3))))).submodule = t + 1 := by
    rw [hΓ.finrank_span_image (by omega : S.card ≤ n + 2), hS]
  set MS := Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H
  have hMS_lt : MS < Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) := by
    refine lt_of_le_of_ne (subspace_inf_le_left _ _) fun heq ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact hΓH i₀ (heq ▸ Projectivization.Subspace.subset_span _ ⟨i₀, hi₀, rfl⟩ : Γ i₀ ∈ MS).2
  have hMS_le : Module.finrank F MS.submodule ≤ t := by
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (Projectivization.Subspace.submodule.lt_iff_lt.mpr hMS_lt); omega
  have hcard_idx : ∀ i₀ ∈ S, Fintype.card {j : Fin (n + 3) // j ∈ S ∧ j ≠ i₀} = t := fun i₀ hi₀ ↦ by
    have heq : ({j : Fin (n + 3) // j ∈ S ∧ j ≠ i₀}) ≃ (S.erase i₀) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, j.2.1⟩⟩,
       fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).2, (Finset.mem_erase.mp j.2).1⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem hi₀, hS]; omega
  have hproj : ∀ i₀ ∈ S,
      MS = Projectivization.Subspace.span
        (Set.range fun j : {j : Fin (n + 3) // j ∈ S ∧ j ≠ i₀} ↦
          hyperplaneSectionPoint H (Γ i₀) (Γ j.1)) ∧
        Independent fun j : {j : Fin (n + 3) // j ∈ S ∧ j ≠ i₀} ↦
          hyperplaneSectionPoint H (Γ i₀) (Γ j.1) := fun i₀ hi₀ ↦ by
    let proj : {j : Fin (n + 3) // j ∈ S ∧ j ≠ i₀} → ℙ F V :=
      fun j ↦ hyperplaneSectionPoint H (Γ i₀) (Γ j.1)
    let M₀ := Projectivization.Subspace.span (Set.range proj)
    have hM₀_le_MS : M₀ ≤ MS := by
      rw [Projectivization.Subspace.span_le_subspace_iff]; rintro _ ⟨j, rfl⟩
      have hjl : joinLine (Γ i₀) (Γ j.1) ≤
          Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) :=
        joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span _ ⟨i₀, hi₀, rfl⟩,
          Projectivization.Subspace.subset_span _ ⟨j.1, j.2.1, rfl⟩⟩
      exact ⟨hjl (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne j.2.2.symm) (hΓH i₀)),
        hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne j.2.2.symm) (hΓH i₀)⟩
    have hK_eq : Projectivization.Subspace.span {Γ i₀} ⊔ M₀ =
        Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) := by
      refine le_antisymm (sup_le (Projectivization.Subspace.span_le_subspace_iff.mpr
          (Set.singleton_subset_iff.mpr (Projectivization.Subspace.subset_span _ ⟨i₀, hi₀, rfl⟩)))
        (hM₀_le_MS.trans (subspace_inf_le_left _ _))) ?_
      rw [Projectivization.Subspace.span_le_subspace_iff]; rintro _ ⟨j, hjS, rfl⟩
      by_cases hj : j = i₀
      · subst hj
        exact (le_sup_left : Projectivization.Subspace.span {Γ j} ≤ _ ⊔ M₀)
          (Projectivization.Subspace.subset_span {Γ j} (Set.mem_singleton _))
      · have hle_jl : joinLine (Γ i₀) (proj ⟨j, hjS, hj⟩) ≤
            Projectivization.Subspace.span {Γ i₀} ⊔ M₀ := joinLine_le_iff.mpr
          ⟨(le_sup_left : Projectivization.Subspace.span {Γ i₀} ≤ _ ⊔ M₀)
              (Projectivization.Subspace.subset_span {Γ i₀} (Set.mem_singleton _)),
           (le_sup_right : M₀ ≤ Projectivization.Subspace.span {Γ i₀} ⊔ M₀)
              (Projectivization.Subspace.subset_span (Set.range proj) ⟨⟨j, hjS, hj⟩, rfl⟩)⟩
        rw [joinLine_left_hyperplaneSectionPoint hHq (hΓ.injective.ne (Ne.symm hj)) (hΓH i₀)]
          at hle_jl
        exact hle_jl (mem_joinLine_right _ _)
    have hdimK := span_point_sup_finrank (p := Γ i₀) (M := M₀) (fun h ↦ hΓH i₀ (hM₀_le_MS h).2)
    have hdimM₀ : Module.finrank F M₀.submodule = t := by rw [hK_eq, hdimS] at hdimK; omega
    have hdim_le := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hM₀_le_MS)
    exact ⟨(subspace_eq_of_le_of_finrank_eq hM₀_le_MS (by omega)).symm,
      independent_of_span_finrank_eq (hdimM₀.trans (hcard_idx i₀ hi₀).symm)⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hdimMS : Module.finrank F MS.submodule = t := by
    rw [(hproj i₀ hi₀).1, independent_finrank_span (hproj i₀ hi₀).2, hcard_idx i₀ hi₀]
  have hspan_all : MS = Projectivization.Subspace.span
      {p : ℙ F V | ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ p = hyperplaneSectionPoint H (Γ i) (Γ j)} := by
    refine le_antisymm ?_ (Projectivization.Subspace.span_le_subspace_iff.mpr ?_)
    · rw [(hproj i₀ hi₀).1, Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨j, rfl⟩
      exact Projectivization.Subspace.subset_span _ ⟨i₀, hi₀, j.1, j.2.1, j.2.2.symm, rfl⟩
    · rintro _ ⟨i, hiS, j, hjS, hij, rfl⟩
      have hjl : joinLine (Γ i) (Γ j) ≤
          Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) :=
        joinLine_le_iff.mpr ⟨Projectivization.Subspace.subset_span _ ⟨i, hiS, rfl⟩,
          Projectivization.Subspace.subset_span _ ⟨j, hjS, rfl⟩⟩
      exact ⟨hjl (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hij) (hΓH i)),
        hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hij) (hΓH i)⟩
  exact ⟨hInd, hdimS, hdimMS, hspan_all, hproj⟩

/-- Any three distinct points `i, j, k` of an `(n + 3)`-arc (`1 ≤ n`) determine three pairwise
distinct collinear section points `(i, j), (i, k), (j, k)` in `H`. -/
theorem hyperplaneSectionPoint_arc_collinear_triple {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 1 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ i, Γ i ∉ H) {i j k : Fin (n + 3)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let pij := hyperplaneSectionPoint H (Γ i) (Γ j)
    let pik := hyperplaneSectionPoint H (Γ i) (Γ k)
    let pjk := hyperplaneSectionPoint H (Γ j) (Γ k)
    pij ≠ pik ∧ pij ≠ pjk ∧ pik ≠ pjk ∧ pjk ∈ joinLine pij pik := by
  classical
  have hHq := hH.finrank_quotient_eq_one; let S : Finset (Fin (n + 3)) := {i, j, k}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hthm := section_subset_finrank (t := 2) (by decide) (by omega) hH hΓ hΓH hScard
  have hpi := hthm.2.2.2.2 i (by simp [S]); have hpj := hthm.2.2.2.2 j (by simp [S])
  have hpk := hthm.2.2.2.2 k (by simp [S])
  refine ⟨fun h ↦ hjk (congrArg Subtype.val (independent_injective hpi.2
      (a₁ := ⟨j, by simp [S], hij.symm⟩) (a₂ := ⟨k, by simp [S], hik.symm⟩) h)),
    fun h ↦ hik (congrArg Subtype.val (independent_injective hpj.2
      (a₁ := ⟨i, by simp [S], hij⟩) (a₂ := ⟨k, by simp [S], hjk.symm⟩) (by
        rwa [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hij.symm) (hΓH j) (hΓH i)]))),
    fun h ↦ hij (congrArg Subtype.val (independent_injective hpk.2
      (a₁ := ⟨i, by simp [S], hik⟩) (a₂ := ⟨j, by simp [S], hjk⟩) (by
        rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hik.symm) (hΓH k) (hΓH i),
          hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hjk.symm) (hΓH k) (hΓH j)]; exact h))),
    ?_⟩
  have hpjk : hyperplaneSectionPoint H (Γ j) (Γ k) ∈
      Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H := by
    rw [hthm.2.2.2.1]
    exact Projectivization.Subspace.subset_span _ ⟨j, by simp [S], k, by simp [S], hjk, rfl⟩
  rw [hpi.1] at hpjk
  have hset : (Set.range fun x : {x : Fin (n + 3) // x ∈ S ∧ x ≠ i} ↦
      hyperplaneSectionPoint H (Γ i) (Γ x.1)) =
      {hyperplaneSectionPoint H (Γ i) (Γ j), hyperplaneSectionPoint H (Γ i) (Γ k)} := by
    ext y; constructor
    · rintro ⟨⟨x, hxS, hxi⟩, rfl⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl <;>
        [exact absurd rfl hxi; exact Set.mem_insert _ _; exact Set.mem_insert_of_mem _ rfl]
    · rintro (rfl | rfl)
      · exact ⟨⟨j, by simp [S], hij.symm⟩, rfl⟩
      · exact ⟨⟨k, by simp [S], hik.symm⟩, rfl⟩
  rwa [hset, ← joinLine_def] at hpjk

/-- Distinct `k`-subsets (`2 ≤ k ≤ n + 1`, `2 ≤ n`) of an `(n + 3)`-arc avoiding `H` determine
distinct `(k - 2)`-dimensional section subspaces `span (Γ '' S) ⊓ H`. -/
theorem section_subspace_injOn {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 2 ≤ k) (hk₂ : k ≤ n + 1)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H) :
    Set.InjOn (fun S : Finset (Fin (n + 3)) ↦
        Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H)
      {S : Finset (Fin (n + 3)) | S.card = k} := by
  classical
  have : FiniteDimensional F V := hΓ.finiteDimensional
  intro S₁ hS₁ S₂ hS₂ heq; change S₁.card = k at hS₁; change S₂.card = k at hS₂; by_contra hne
  set M := Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3)))) ⊓ H
  have hthm₁ := section_subset_finrank (t := k - 1) (by omega) (by omega)
    hH hΓ hΓH (S := S₁) (by omega)
  have hthm₂ := section_subset_finrank (t := k - 1) (by omega) (by omega)
    hH hΓ hΓH (S := S₂) (by omega)
  have hdimM := hthm₁.2.2.1
  set L₁ := Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3))))
  set L₂ := Projectivization.Subspace.span (Γ '' (S₂ : Set (Fin (n + 3))))
  have hM_le_L₂ : M ≤ L₂ := by
    change Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3)))) ⊓ H ≤ L₂
    rw [show Projectivization.Subspace.span (Γ '' (S₁ : Set (Fin (n + 3)))) ⊓ H =
      Projectivization.Subspace.span (Γ '' (S₂ : Set (Fin (n + 3)))) ⊓ H from heq]
    exact subspace_inf_le_left _ _
  have hdim_inf : k - 1 ≤ Module.finrank F (L₁ ⊓ L₂).submodule :=
    hdimM ▸ Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone
      (subspace_le_inf (subspace_inf_le_left _ _) hM_le_L₂))
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂
  have hdim₁ := hthm₁.2.1; have hdim₂ := hthm₂.2.1
  have hsup_le : Module.finrank F (L₁ ⊔ L₂).submodule ≤ k + 1 := by omega
  have hsup_eq : L₁ ⊔ L₂ = Projectivization.Subspace.span
      (Γ '' ((S₁ ∪ S₂ : Finset (Fin (n + 3))) : Set (Fin (n + 3)))) := by
    rw [Finset.coe_union, Set.image_union, Projectivization.Subspace.span_union]
  have hcard_union_gt : k + 1 ≤ (S₁ ∪ S₂).card := by
    by_contra hlt
    exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm)
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (min_le_left (S₁ ∪ S₂).card (n + 2))
  have hsup_ge : min (S₁ ∪ S₂).card (n + 2) ≤ Module.finrank F (L₁ ⊔ L₂).submodule := by
    rw [← hTcard, ← hΓ.finrank_span_image (hTcard ▸ min_le_right _ _)]
    exact Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone
      (hsup_eq ▸ Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr hTsub))))
  have hsup_eq_dim : Module.finrank F (L₁ ⊔ L₂).submodule = k + 1 := by omega
  have hinter : (S₁ ∩ S₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hem
    have hcu := Finset.card_union_add_card_inter S₁ S₂
    rw [hem, Finset.card_empty, add_zero, hS₁, hS₂] at hcu
    by_cases hle_n2 : (S₁ ∪ S₂).card ≤ n + 2
    · rw [hsup_eq, hΓ.finrank_span_image hle_n2, hcu] at hsup_eq_dim; omega
    · rw [show min (S₁ ∪ S₂).card (n + 2) = n + 2 from by omega] at hsup_ge
      have : (S₁ ∪ S₂).card ≤ n + 3 := (Finset.card_le_univ _).trans (by simp); omega
  obtain ⟨p, hp⟩ := hinter; obtain ⟨hp₁, hp₂⟩ := Finset.mem_inter.mp hp
  have hp_not_M : Γ p ∉ M := fun h ↦ hΓH p h.2
  have hspan₁ := subspace_eq_of_le_of_finrank_eq
    (sup_le (Projectivization.Subspace.span_le_subspace_iff.mpr
      (Set.singleton_subset_iff.mpr
        (Projectivization.Subspace.subset_span (Γ '' (S₁ : Set (Fin (n + 3)))) ⟨p, hp₁, rfl⟩)))
      (subspace_inf_le_left _ _))
    (by rw [span_point_sup_finrank hp_not_M, hdimM, hdim₁])
  have hspan₂ := subspace_eq_of_le_of_finrank_eq
    (sup_le (Projectivization.Subspace.span_le_subspace_iff.mpr
      (Set.singleton_subset_iff.mpr
        (Projectivization.Subspace.subset_span (Γ '' (S₂ : Set (Fin (n + 3)))) ⟨p, hp₂, rfl⟩)))
      hM_le_L₂)
    (by rw [span_point_sup_finrank hp_not_M, hdimM, hdim₂])
  have hL12 : L₁ = L₂ := hspan₁.symm.trans hspan₂
  have hdim_sup_L : Module.finrank F (L₁ ⊔ L₂).submodule = k := by
    rw [hL12, sup_idem, hdim₂]; omega
  omega

/-- The hyperplane section of an `(n + 3)`-arc (`2 ≤ n`) by `H = Σ_n` has `(n + 3).choose k`
distinct `(k - 2)`-dimensional section subspaces for every `2 ≤ k ≤ n + 1`. -/
theorem ncard_section_subspace_image {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 2 ≤ k) (hk₂ : k ≤ n + 1)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H) :
    ((fun S : Finset (Fin (n + 3)) ↦
        Projectivization.Subspace.span (Γ '' (S : Set (Fin (n + 3)))) ⊓ H) ''
      {S : Finset (Fin (n + 3)) | S.card = k}).ncard = (n + 3).choose k := by
  classical
  rw [(section_subspace_injOn hn hk₁ hk₂ hH hΓ hΓH).ncard_image]
  have hset : {S : Finset (Fin (n + 3)) | S.card = k} =
      (Finset.powersetCard k (Finset.univ : Finset (Fin (n + 3))) :
        Set (Finset (Fin (n + 3)))) := by ext S; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Sectioning a `4`-point subset `{a, b, c, d}` of an `(n + 3)`-arc (`2 ≤ n`) by `H` produces a
planar complete quadrilateral (`6` distinct points and `4` coplanar lines meeting pairwise with no
`3` concurrent), and projecting `{b, c, d}` from `a` yields the triangle `(a, b), (a, c), (a, d)`
whose sides carry `(b, c), (b, d), (c, d)` and recover the same `6`-point section set. -/
theorem example_completeQuadrilateral {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ i, Γ i ∉ H)
    {a b c d : Fin (n + 3)} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let S4 : Finset (Fin (n + 3)) := {a, b, c, d}
    let plane := Projectivization.Subspace.span (Γ '' (S4 : Set (Fin (n + 3)))) ⊓ H
    let pab := hyperplaneSectionPoint H (Γ a) (Γ b)
    let pac := hyperplaneSectionPoint H (Γ a) (Γ c)
    let pad := hyperplaneSectionPoint H (Γ a) (Γ d)
    let pbc := hyperplaneSectionPoint H (Γ b) (Γ c)
    let pbd := hyperplaneSectionPoint H (Γ b) (Γ d)
    let pcd := hyperplaneSectionPoint H (Γ c) (Γ d)
    let L : Fin 4 → Projectivization.Subspace F V :=
      ![Projectivization.Subspace.span (Γ '' ({a, b, c} : Finset (Fin (n + 3)))) ⊓ H,
        Projectivization.Subspace.span (Γ '' ({a, b, d} : Finset (Fin (n + 3)))) ⊓ H,
        Projectivization.Subspace.span (Γ '' ({a, c, d} : Finset (Fin (n + 3)))) ⊓ H,
        Projectivization.Subspace.span (Γ '' ({b, c, d} : Finset (Fin (n + 3)))) ⊓ H]
    Module.finrank F plane.submodule = 3 ∧
      [pab, pac, pad, pbc, pbd, pcd].Nodup ∧
      (∀ i : Fin 4, L i ≤ plane ∧ Module.finrank F (L i).submodule = 2) ∧
      Function.Injective L ∧
      (∀ i j : Fin 4, ((L i : Set (ℙ F V)) ∩ L j).Nonempty) ∧
      (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → L i ⊓ L j ⊓ L k = ⊥) ∧
      Independent ![pab, pac, pad] ∧
      Projectivization.Subspace.span {pab, pac, pad} = plane ∧
      pbc ∈ joinLine pab pac ∧ pbd ∈ joinLine pab pad ∧ pcd ∈ joinLine pac pad ∧
      ({pab, pac, pad, pbc, pbd, pcd} : Set (ℙ F V)) =
        {p | ∃ i ∈ S4, ∃ j ∈ S4, i ≠ j ∧ p = hyperplaneSectionPoint H (Γ i) (Γ j)} := by
  classical
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let S4 : Finset (Fin (n + 3)) := {a, b, c, d}
  have hS4card : S4.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hthm4 := section_subset_finrank (t := 3) (by decide) (by omega) hH hΓ hΓH hS4card
  let plane := Projectivization.Subspace.span (Γ '' (S4 : Set (Fin (n + 3)))) ⊓ H
  let pab := hyperplaneSectionPoint H (Γ a) (Γ b); let pac := hyperplaneSectionPoint H (Γ a) (Γ c)
  let pad := hyperplaneSectionPoint H (Γ a) (Γ d); let pbc := hyperplaneSectionPoint H (Γ b) (Γ c)
  let pbd := hyperplaneSectionPoint H (Γ b) (Γ d); let pcd := hyperplaneSectionPoint H (Γ c) (Γ d)
  let U : Fin 4 → Fin (n + 3) := fun m ↦ match m with | 0 => d | 1 => c | 2 => b | 3 => a
  let T : Fin 4 → Finset (Fin (n + 3)) :=
    fun m ↦ match m with | 0 => {a, b, c} | 1 => {a, b, d} | 2 => {a, c, d} | 3 => {b, c, d}
  have hU_not : ∀ i : Fin 4, U i ∉ T i := fun i ↦ by
    fin_cases i <;> simp [U, T, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
      hbc.symm, hbd.symm, hcd.symm]
  have hU_mem : ∀ i j : Fin 4, i ≠ j → U i ∈ T j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [U, T]
  have hT_sub : ∀ m : Fin 4, T m ⊆ S4 := fun m x hx ↦ by
    fin_cases m <;> dsimp only [T] at hx <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
      rcases hx with rfl | rfl | rfl <;> simp [S4]
  have hT_card : ∀ m : Fin 4, (T m).card = 3 := fun m ↦ by
    fin_cases m <;> dsimp only [T]
    · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    · rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
    · rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]
    · rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  let L := fun i : Fin 4 ↦ Projectivization.Subspace.span (Γ '' (T i : Set (Fin (n + 3)))) ⊓ H
  have hL_eq : L =
      ![Projectivization.Subspace.span (Γ '' ({a, b, c} : Finset (Fin (n + 3)))) ⊓ H,
        Projectivization.Subspace.span (Γ '' ({a, b, d} : Finset (Fin (n + 3)))) ⊓ H,
        Projectivization.Subspace.span (Γ '' ({a, c, d} : Finset (Fin (n + 3)))) ⊓ H,
        Projectivization.Subspace.span (Γ '' ({b, c, d} : Finset (Fin (n + 3)))) ⊓ H] := by
    ext i x; fin_cases i <;> rfl
  rw [← hL_eq]
  have hneq : ∀ {x y z w : Fin (n + 3)}, x ≠ y → z ≠ w →
      (x ≠ z ∧ x ≠ w) ∨ (y ≠ z ∧ y ≠ w) →
      hyperplaneSectionPoint H (Γ x) (Γ y) ≠ hyperplaneSectionPoint H (Γ z) (Γ w) := by
    intro x y z w hxy hzw hor heq
    have hs := (hyperplaneSectionPoint_arc_eq_iff hn hH hΓ hΓH hxy hzw).mp heq
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : x ∈ ({z, w} : Finset _) := hs ▸ Finset.mem_insert_self x {y}; simp_all
    · have : y ∈ ({z, w} : Finset _) :=
        hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp_all
  have hnodup : [pab, pac, pad, pbc, pbd, pcd].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hneq hab hac (Or.inr ⟨hab.symm, hbc⟩), hneq hab had (Or.inr ⟨hab.symm, hbd⟩),
        hneq hab hbc (Or.inl ⟨hab, hac⟩), hneq hab hbd (Or.inl ⟨hab, had⟩),
        hneq hab hcd (Or.inl ⟨hac, had⟩)⟩,
      ⟨hneq hac had (Or.inr ⟨hac.symm, hcd⟩), hneq hac hbc (Or.inl ⟨hab, hac⟩),
        hneq hac hbd (Or.inl ⟨hab, had⟩), hneq hac hcd (Or.inl ⟨hac, had⟩)⟩,
      ⟨hneq had hbc (Or.inl ⟨hab, hac⟩), hneq had hbd (Or.inl ⟨hab, had⟩),
        hneq had hcd (Or.inl ⟨hac, had⟩)⟩,
      ⟨hneq hbc hbd (Or.inr ⟨hbc.symm, hcd⟩), hneq hbc hcd (Or.inl ⟨hbc, hbd⟩)⟩,
      hneq hbd hcd (Or.inl ⟨hbc, hbd⟩)⟩
  have hL_props : ∀ i : Fin 4, L i ≤ plane ∧ Module.finrank F (L i).submodule = 2 := fun i ↦
    ⟨fun _ hx ↦ ⟨Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr (hT_sub i))) hx.1, hx.2⟩,
     (section_subset_finrank (t := 2) (by decide) (by omega) hH hΓ hΓH (hT_card i)).2.2.1⟩
  have hL_inj : Function.Injective L := fun i j hij ↦ by
    have hTij := section_subspace_injOn hn (k := 3) (by decide) (by omega) hH hΓ hΓH
      (hT_card i) (hT_card j) hij
    by_contra hne; exact hU_not i (hTij ▸ hU_mem i j hne)
  have hL_inter : ∀ i j : Fin 4, ((L i : Set (ℙ F V)) ∩ L j).Nonempty := fun i j ↦ by
    have hinf_pos : 0 < Module.finrank F (L i ⊓ L j).submodule := by
      have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq (L i) (L j)
      have hsup_le : Module.finrank F (L i ⊔ L j).submodule ≤ 3 :=
        hthm4.2.2.1 ▸ Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone
          (sup_le (hL_props i).1 (hL_props j).1))
      rw [(hL_props i).2, (hL_props j).2] at hgrass; omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (L i ⊓ L j).submodule)
      (fun hb ↦ by rw [hb, finrank_bot] at hinf_pos; omega)
    exact ⟨mk F v hv0, (Projectivization.Subspace.mem_submodule_iff (L i ⊓ L j) hv0).mp hv⟩
  have hL_no3 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → L i ⊓ L j ⊓ L k = ⊥ := by
    intro i j k hij hik hjk
    have hle_fin : (Finset.univ \ ({i, j, k} : Finset (Fin 4))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hle3 : ({i, j, k} : Finset (Fin 4)).card ≤ 3 := Finset.card_le_three; omega
    obtain ⟨l, hl⟩ := hle_fin
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hl
    have hS4_sub : T i ∩ T j ∩ T k ⊆ {U l} := fun x hx ↦ by
      have hx1 := Finset.mem_inter.mp (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      have hsub_eq : ∀ y ∈ S4, ∃ m : Fin 4, U m = y := fun y hy ↦ by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
      obtain ⟨m, rfl⟩ := hsub_eq x (hT_sub i hx1.1)
      have hmi : m ≠ i := fun h ↦ hU_not i (h ▸ hx1.1)
      have hmj : m ≠ j := fun h ↦ hU_not j (h ▸ hx1.2)
      have hmk : m ≠ k := fun h ↦ hU_not k (h ▸ hx2)
      have hall : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem (by simp [hij, hik, Ne.symm hl.1]),
          Finset.card_insert_of_notMem (by simp [hjk, Ne.symm hl.2.1]),
          Finset.card_pair (Ne.symm hl.2.2)]; simp)
      have hm4 : m ∈ ({i, j, k, l} : Finset (Fin 4)) := hall ▸ Finset.mem_univ m
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
      rcases hm4 with rfl | rfl | rfl | rfl
      · exact absurd rfl hmi
      · exact absurd rfl hmj
      · exact absurd rfl hmk
      · exact Finset.mem_singleton_self _
    rw [eq_bot_iff]; intro x ⟨⟨hxi, hxj⟩, hxk⟩
    have hx_ij : x ∈ Projectivization.Subspace.span
        (Γ '' ((T i ∩ T j : Finset _) : Set (Fin (n + 3)))) := by
      rw [← span_image_inf_of_subset hthm4.1 (hT_sub i) (hT_sub j)]; exact ⟨hxi.1, hxj.1⟩
    have hx_ijk : x ∈ Projectivization.Subspace.span
        (Γ '' ((T i ∩ T j ∩ T k : Finset _) : Set (Fin (n + 3)))) := by
      rw [← span_image_inf_of_subset hthm4.1 (Finset.inter_subset_left.trans (hT_sub i)) (hT_sub k)]
      exact ⟨hx_ij, hxk.1⟩
    have hx_u : x ∈ Projectivization.Subspace.span {Γ (U l)} := by
      simpa using Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr hS4_sub)) hx_ijk
    have hx_eq := mem_span_point_iff_eq.mp hx_u
    exfalso; exact hΓH (U l) (hx_eq ▸ hxi.2)
  have hproj_a := hthm4.2.2.2.2 a (by simp [S4])
  let e3 : Fin 3 ≃ {j : Fin (n + 3) // j ∈ S4 ∧ j ≠ a} :=
    ⟨![⟨b, by simp [S4], hab.symm⟩, ⟨c, by simp [S4], hac.symm⟩, ⟨d, by simp [S4], had.symm⟩],
     fun j ↦ if j.1 = b then 0 else if j.1 = c then 1 else 2,
     fun m ↦ by fin_cases m <;> simp [hbc.symm, hbd.symm, hcd.symm],
     fun ⟨x, hxS, hxa⟩ ↦ by
       simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hxS
       rcases hxS with rfl | rfl | rfl | rfl <;>
         [exact absurd rfl hxa; simp; simp [hbc.symm]; simp [hbd.symm, hcd.symm]]⟩
  have hind_tri : Independent ![pab, pac, pad] := by
    have hcomp : (fun m : Fin 3 ↦ hyperplaneSectionPoint H (Γ a) (Γ (e3 m).1)) =
        ![pab, pac, pad] := by
      ext m; fin_cases m <;> rfl
    exact hcomp ▸ hproj_a.2.comp_injective e3.injective
  have hspan_tri : Projectivization.Subspace.span {pab, pac, pad} = plane := by
    dsimp only [plane]; rw [hproj_a.1]; congr 1; ext x; constructor
    · rintro (rfl | rfl | rfl) <;> [exact ⟨⟨b, by simp [S4], hab.symm⟩, rfl⟩;
        exact ⟨⟨c, by simp [S4], hac.symm⟩, rfl⟩; exact ⟨⟨d, by simp [S4], had.symm⟩, rfl⟩]
    · rintro ⟨⟨y, hyS, hya⟩, rfl⟩; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl | rfl | rfl <;> [exact absurd rfl hya; exact Set.mem_insert _ _;
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _);
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)]
  have hset6 : ({pab, pac, pad, pbc, pbd, pcd} : Set (ℙ F V)) =
      {p | ∃ i ∈ S4, ∃ j ∈ S4, i ≠ j ∧ p = hyperplaneSectionPoint H (Γ i) (Γ j)} := by
    ext p; constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨a, by simp [S4], b, by simp [S4], hab, rfl⟩
      · exact ⟨a, by simp [S4], c, by simp [S4], hac, rfl⟩
      · exact ⟨a, by simp [S4], d, by simp [S4], had, rfl⟩
      · exact ⟨b, by simp [S4], c, by simp [S4], hbc, rfl⟩
      · exact ⟨b, by simp [S4], d, by simp [S4], hbd, rfl⟩
      · exact ⟨c, by simp [S4], d, by simp [S4], hcd, rfl⟩
    · rintro ⟨i, hi, j, hj, hij, rfl⟩
      have hcomm : ∀ x y : Fin (n + 3), x ≠ y →
          hyperplaneSectionPoint H (Γ x) (Γ y) = hyperplaneSectionPoint H (Γ y) (Γ x) :=
        fun x y hxy ↦ hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hxy) (hΓH x) (hΓH y)
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj
      all_goals simp only [hi, hj] at hij ⊢
      all_goals try exact absurd rfl hij
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [hcomm b a hab.symm]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      · rw [hcomm c a hac.symm]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [hcomm c b hbc.symm]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ rfl))))
      · rw [hcomm d a had.symm]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [hcomm d b hbd.symm]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      · rw [hcomm d c hcd.symm]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ rfl))))
  exact ⟨hthm4.2.2.1, hnodup, hL_props, hL_inj, hL_inter, hL_no3, hind_tri, hspan_tri,
    (hyperplaneSectionPoint_arc_collinear_triple (by omega) hH hΓ hΓH hab hac hbc).2.2.2,
    (hyperplaneSectionPoint_arc_collinear_triple (by omega) hH hΓ hΓH hab had hbd).2.2.2,
    (hyperplaneSectionPoint_arc_collinear_triple (by omega) hH hΓ hΓH hac had hcd).2.2.2,
    hset6⟩

/-- Over a field `F` of order `2`, no `5`-arc in $\Sigma_3$ avoids a plane `H`. -/
theorem not_exists_five_arc_disjoint_hyperplane_card_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (hF : ENat.card F = 2) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane 3 H) {Γ : Fin 5 → ℙ F V} (hΓ : IsArc 3 Γ) :
    ¬ ∀ i : Fin 5, Γ i ∉ H := by
  classical
  intro hΓH; have : FiniteDimensional F V := hΓ.finiteDimensional
  have hfinF : Finite F := by
    by_contra hinf; have : Infinite F := not_finite_iff_infinite.mp hinf
    have hle := ENat.card_le_card_of_injective
      (f := (Infinite.natEmbedding F ∘ Fin.val : Fin 3 → F))
      ((Infinite.natEmbedding F).injective.comp Fin.val_injective)
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, hF] at hle
    exact absurd hle (by decide)
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 := by
    rw [ENat.card_eq_coe_fintype_card] at hF; exact Nat.cast_injective hF
  have hinj_sec : Function.Injective (fun p : {p : Fin 5 × Fin 5 // p.1 < p.2} ↦
      hyperplaneSectionPoint H (Γ p.1.1) (Γ p.1.2)) := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ heq
    have hset := (hyperplaneSectionPoint_arc_eq_iff (n := 2) (by decide) hH hΓ hΓH
      hij.ne hkl.ne).mp heq
    have hi : i = k ∨ i = l := by
      have : i ∈ ({k, l} : Finset _) := hset ▸ Finset.mem_insert_self i {j}; simpa using this
    have hj : j = k ∨ j = l := by
      have : j ∈ ({k, l} : Finset _) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      simpa using this
    have hij' : i.val < j.val := hij; have hkl' : k.val < l.val := hkl
    apply Subtype.ext; ext1 <;> apply Fin.ext
    · rcases hi with rfl | rfl <;> [rfl; rcases hj with rfl | rfl <;> omega]
    · rcases hj with rfl | rfl <;> [rcases hi with rfl | rfl <;> omega; rfl]
  let eH := LinearEquiv.ofFinrankEq H.submodule (Fin 3 → F)
    (by rw [hH.finrank_submodule, Module.finrank_fin_fun])
  let f : {p : Fin 5 × Fin 5 // p.1 < p.2} → {v : Fin 3 → F // v ≠ 0} := fun p ↦
    let q := hyperplaneSectionPoint H (Γ p.1.1) (Γ p.1.2)
    have hqH := hyperplaneSectionPoint_mem_hyperplane hH.finrank_quotient_eq_one
      (hΓ.injective.ne p.2.ne) (hΓH p.1.1)
    let v : H.submodule := ⟨q.rep, (Projectivization.Subspace.mem_submodule_iff H
      q.rep_ne_zero).mpr (by simpa [mk_rep] using hqH)⟩
    ⟨eH v, map_zero eH ▸ eH.injective.ne (mt (congrArg Subtype.val) q.rep_ne_zero)⟩
  have hf_inj : Function.Injective f := fun p₁ p₂ hp ↦ hinj_sec (by
    have hev : (hyperplaneSectionPoint H (Γ p₁.1.1) (Γ p₁.1.2)).rep =
        (hyperplaneSectionPoint H (Γ p₂.1.1) (Γ p₂.1.2)).rep := by
      simpa [f] using congrArg Subtype.val
        (congrArg (fun x : {v : Fin 3 → F // v ≠ 0} ↦ eH.symm x.1) hp)
    dsimp only
    rw [← (hyperplaneSectionPoint H (Γ p₁.1.1) (Γ p₁.1.2)).mk_rep,
      ← (hyperplaneSectionPoint H (Γ p₂.1.1) (Γ p₂.1.2)).mk_rep]
    exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by rw [one_smul, hev]⟩)
  have hle := Fintype.card_le_of_injective f hf_inj
  have hdom : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
  have hcod : Fintype.card {v : Fin 3 → F // v ≠ 0} = 7 := by
    have hc := Fintype.card_subtype_compl (fun v : Fin 3 → F ↦ v = 0)
    have h1 : Fintype.card {v : Fin 3 → F // v = 0} = 1 := by simp
    have h8 : Fintype.card (Fin 3 → F) = 8 := by simp [hcardF]
    change Fintype.card {v : Fin 3 → F // ¬(v = 0)} = Fintype.card (Fin 3 → F) -
      Fintype.card {v : Fin 3 → F // v = 0} at hc
    change Fintype.card {v : Fin 3 → F // ¬(v = 0)} = 7; omega
  omega

/-- Projecting the tetrahedron formed by four points `{a, b, c, d}` of an `(n + 3)`-arc from a
general point `O` of `span (Γ '' {a, b, c, d})` avoiding `H` and all four faces yields `4` points
in general position in the section plane `span (Γ '' {a, b, c, d}) ⊓ H` and `6` distinct lines
joining them (a complete quadrangle). -/
theorem example_completeQuadrilateral_projection {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ i, Γ i ∉ H) {a b c d : Fin (n + 3)} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {O : ℙ F V}
    (hOmem : O ∈ Projectivization.Subspace.span
      (Γ '' (({a, b, c, d} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))))
    (hOH : O ∉ H)
    (hOface : ∀ x ∈ ({a, b, c, d} : Finset (Fin (n + 3))),
      O ∉ Projectivization.Subspace.span
        (Γ '' ((({a, b, c, d} : Finset (Fin (n + 3))).erase x : Finset _) :
          Set (Fin (n + 3))))) :
    let v : Fin 4 → Fin (n + 3) := ![a, b, c, d]
    let q : Fin 4 → ℙ F V := fun i ↦ hyperplaneSectionPoint H O (Γ (v i))
    let plane := Projectivization.Subspace.span
      (Γ '' (({a, b, c, d} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))) ⊓ H
    Module.finrank F plane.submodule = 3 ∧
      (∀ i : Fin 4, q i ∈ plane) ∧ Function.Injective q ∧ InGeneralPosition 3 q ∧
      (∀ i j : Fin 4, i ≠ j →
        joinLine (q i) (q j) ≤ plane ∧ Module.finrank F (joinLine (q i) (q j)).submodule = 2) ∧
      (∀ s₁ s₂ : Finset (Fin 4), s₁.card = 2 → s₂.card = 2 → s₁ ≠ s₂ →
        Projectivization.Subspace.span (q '' (s₁ : Set (Fin 4))) ≠
          Projectivization.Subspace.span (q '' (s₂ : Set (Fin 4)))) := by
  classical
  dsimp only
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let S4 : Finset (Fin (n + 3)) := {a, b, c, d}
  let v : Fin 4 → Fin (n + 3) := ![a, b, c, d]
  let q : Fin 4 → ℙ F V := fun i ↦ hyperplaneSectionPoint H O (Γ (v i))
  let plane := Projectivization.Subspace.span (Γ '' (S4 : Set (Fin (n + 3)))) ⊓ H
  have hv_mem : ∀ i : Fin 4, v i ∈ S4 := fun i ↦ by fin_cases i <;> simp [v, S4]
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij had |
        exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hcd |
        exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm had |
        exact absurd hij.symm hbc | exact absurd hij.symm hbd | exact absurd hij.symm hcd
  have hOne : ∀ i : Fin 4, O ≠ Γ (v i) := fun i heq ↦ by
    let j : Fin 4 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    exact hOface (v j) (hv_mem j) (heq ▸ Projectivization.Subspace.subset_span _
      ⟨v i, Finset.mem_erase.mpr ⟨hv_inj.ne hij, hv_mem i⟩, rfl⟩)
  have hq_mem : ∀ i : Fin 4, q i ∈ plane := fun i ↦
    ⟨joinLine_le_iff.mpr ⟨hOmem, Projectivization.Subspace.subset_span _ ⟨v i, hv_mem i, rfl⟩⟩
        (hyperplaneSectionPoint_mem_joinLine hHq (hOne i) hOH),
      hyperplaneSectionPoint_mem_hyperplane hHq (hOne i) hOH⟩
  have hS4_card : S4.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hgp : InGeneralPosition 3 q := by
    intro T hT
    obtain ⟨T', hTT', hT'card⟩ : ∃ T' : Finset (Fin 4), T ⊆ T' ∧ T'.card = 3 := by
      obtain ⟨U, hUT, hUcard⟩ := Finset.exists_superset_card_eq hT
        (by simp : 3 ≤ Fintype.card (Fin 4))
      exact ⟨U, hUT, hUcard⟩
    have hind3 : Independent (fun t : T' ↦ q t.1) := by
      have hcomp_c : (Finset.univ \ T').card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hT'card]
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcomp_c
      have hm_not : m ∉ T' := fun h ↦ by
        have hmem : m ∈ Finset.univ \ T' := hm ▸ Finset.mem_singleton_self m
        exact (Finset.mem_sdiff.mp hmem).2 h
      let S_T := S4.erase (v m)
      have hS_T_card : S_T.card = 3 := by
        rw [Finset.card_erase_of_mem (hv_mem m), hS4_card]
      have hdim_ST : Module.finrank F
          (Projectivization.Subspace.span (Γ '' (S_T : Set (Fin (n + 3))))).submodule = 3 :=
        (hΓ.finrank_span_image (by rw [hS_T_card]; omega)).trans hS_T_card
      have hST_le : Projectivization.Subspace.span (Γ '' (S_T : Set (Fin (n + 3)))) ≤
          Projectivization.Subspace.span {O} ⊔
            Projectivization.Subspace.span (q '' (T' : Set (Fin 4))) := by
        rw [Projectivization.Subspace.span_le_subspace_iff]; rintro _ ⟨x, hx, rfl⟩
        have hx4 := Finset.erase_subset _ _ hx
        have hxm : x ≠ v m := (Finset.mem_erase.mp hx).1
        obtain ⟨t, ht⟩ : ∃ t : Fin 4, v t = x := by
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx4
          rcases hx4 with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        have htT' : t ∈ T' := by
          by_contra ht'
          have hmem : t ∈ ({m} : Finset (Fin 4)) := by
            rw [← hm]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht'⟩
          exact hxm (ht ▸ congrArg v (Finset.mem_singleton.mp hmem))
        have hqne : q t ≠ O := hyperplaneSectionPoint_ne_left hHq (hOne t) hOH
        have hjl := joinLine_eq_of_mem_ne (hyperplaneSectionPoint_mem_joinLine hHq (hOne t) hOH)
          hqne.symm (hOne t)
        have hle_j : joinLine O (q t) ≤ Projectivization.Subspace.span {O} ⊔
            Projectivization.Subspace.span (q '' (T' : Set (Fin 4))) :=
          joinLine_le_iff.mpr
            ⟨(le_sup_left : Projectivization.Subspace.span {O} ≤ _)
                (Projectivization.Subspace.subset_span _ rfl),
              (le_sup_right : Projectivization.Subspace.span (q '' (T' : Set (Fin 4))) ≤ _)
                (Projectivization.Subspace.subset_span _ ⟨t, htT', rfl⟩)⟩
        exact ht ▸ hle_j (hjl ▸ mem_joinLine_right _ _)
      have hO_not_q : O ∉ Projectivization.Subspace.span (q '' (T' : Set (Fin 4))) := fun h ↦
        hOH (Projectivization.Subspace.span_le_subspace_iff.mpr
          (by rintro _ ⟨t, _, rfl⟩; exact (hq_mem t).2) h)
      have hdim_sup := span_point_sup_finrank hO_not_q
      have hdim_qT' : Module.finrank F
          (Projectivization.Subspace.span (q '' (T' : Set (Fin 4)))).submodule ≤ 3 := by
        have hsp : (Projectivization.Subspace.span (q '' (T' : Set (Fin 4)))).submodule =
            Submodule.span F (Set.range fun t : T' ↦ (q t.1).rep) := by
          rw [Projectivization.Subspace.submodule_span_eq_span_rep]; congr 1; ext y; simp
        rw [hsp]
        refine le_trans (finrank_span_le_card (Set.range fun t : T' ↦ (q t.1).rep)) ?_
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe, hT'card])
      have hdim_not_lt : ¬ Module.finrank F
          (Projectivization.Subspace.span (q '' (T' : Set (Fin 4)))).submodule < 3 := by
        intro hlt
        have hdim_le3 : Module.finrank F (Projectivization.Subspace.span {O} ⊔
            Projectivization.Subspace.span (q '' (T' : Set (Fin 4)))).submodule ≤ 3 := by omega
        have heq_sp := subspace_eq_of_le_of_finrank_eq hST_le (by
          have := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hST_le)
          omega)
        have hO_in_ST : O ∈ Projectivization.Subspace.span (Γ '' (S_T : Set (Fin (n + 3)))) :=
          heq_sp ▸ (le_sup_left : Projectivization.Subspace.span {O} ≤ _)
            (Projectivization.Subspace.subset_span _ rfl)
        exact hOface (v m) (hv_mem m) hO_in_ST
      have hdim_eq3 : Module.finrank F
          (Projectivization.Subspace.span (q '' (T' : Set (Fin 4)))).submodule = 3 := by omega
      have hq_rng : Projectivization.Subspace.span (q '' (T' : Set (Fin 4))) =
          Projectivization.Subspace.span (Set.range fun t : T' ↦ q t.1) := by
        congr 1; ext y; simp
      exact independent_of_span_finrank_eq (by
        rw [← hq_rng, hdim_eq3, Fintype.card_coe, hT'card])
    exact hind3.comp_injective (h := fun t : T ↦ ⟨t.1, hTT' t.2⟩)
      (fun a b h ↦ Subtype.ext (congrArg (fun x : T' ↦ x.1) h))
  have hq_inj : Function.Injective q := inGeneralPosition_two_iff_injective.mp (hgp.mono (by omega))
  refine ⟨(section_subset_finrank (t := 3) (by decide) (by omega) hH hΓ hΓH hS4_card).2.2.1,
    hq_mem, hq_inj, hgp, fun i j hij ↦ ⟨joinLine_le_iff.mpr ⟨hq_mem i, hq_mem j⟩,
      finrank_submodule_joinLine_eq_two_iff.mpr (hq_inj.ne hij)⟩, fun s₁ s₂ hs1 hs2 hsne heq ↦ ?_⟩
  obtain ⟨r, hr2, hr1⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (s₁ ∩ s₂).card < s₂.card from Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h ↦ hsne
        (Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_left) (by omega)).symm⟩))
  have hr_not_s1 : r ∉ s₁ := fun h ↦ hr1 (Finset.mem_inter.mpr ⟨h, hr2⟩)
  let s3 := insert r s₁
  have hs3_card : s3.card = 3 := by rw [Finset.card_insert_of_notMem hr_not_s1, hs1]
  have hind3 := hgp s3 (by rw [hs3_card])
  have hdim3 : Module.finrank F
      (Projectivization.Subspace.span (q '' (s3 : Set (Fin 4)))).submodule =
      3 := (independent_subset_finrank_span hind3).trans hs3_card
  have hqr_in : q r ∈ Projectivization.Subspace.span (q '' (s₁ : Set (Fin 4))) := by
    rw [heq]; exact Projectivization.Subspace.subset_span _ ⟨r, hr2, rfl⟩
  have hs3_le : Projectivization.Subspace.span (q '' (s3 : Set (Fin 4))) ≤
      Projectivization.Subspace.span (q '' (s₁ : Set (Fin 4))) := by
    rw [Projectivization.Subspace.span_le_subspace_iff]; rintro _ ⟨x, hx, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hqr_in
    · exact Projectivization.Subspace.subset_span _ ⟨x, hx1, rfl⟩
  have hdim1 : Module.finrank F
      (Projectivization.Subspace.span (q '' (s₁ : Set (Fin 4)))).submodule =
      2 := (independent_subset_finrank_span (hgp s₁ (by omega))).trans hs1
  have hle_fr := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hs3_le)
  omega

end HyperplaneSection

/-! ### Canonical Configuration Point Sets `X_n` and `Y_n` -/

section ConfigurationPointSets

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Every `2`-element subset of `Fin (n + 3)` as a `Finset`. -/
def pairFinset (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  (Finset.univ : Finset (Fin (n + 3))).powersetCard 2

/-- Definitional unfolding of `pairFinset`. -/
theorem pairFinset_def (n : ℕ) :
    pairFinset n = (Finset.univ : Finset (Fin (n + 3))).powersetCard 2 := by rfl

@[simp, grind =]
theorem card_pairFinset (n : ℕ) : (pairFinset n).card = (n + 3).choose 2 := by
  simp [pairFinset_def]

@[simp, grind =]
theorem mem_pairFinset_iff {n : ℕ} {s : Finset (Fin (n + 3))} :
    s ∈ pairFinset n ↔ s.card = 2 := by simp [pairFinset_def]

/-- Section point `(i, j)` in `H` indexed by a `2`-element subset `s ⊆ Fin (n + 3)`
(defaulting to `Γ 0` on `∅`). -/
noncomputable def pairSectionPoint {n : ℕ} (H : Projectivization.Subspace F V)
    (Γ : Fin (n + 3) → ℙ F V) (s : Finset (Fin (n + 3))) : ℙ F V :=
  if hs : s.Nonempty then hyperplaneSectionPoint H (Γ (s.min' hs)) (Γ (s.max' hs)) else Γ 0

/-- Definitional unfolding of `pairSectionPoint`. -/
theorem pairSectionPoint_def {n : ℕ} (H : Projectivization.Subspace F V)
    (Γ : Fin (n + 3) → ℙ F V) (s : Finset (Fin (n + 3))) :
    pairSectionPoint H Γ s =
      if hs : s.Nonempty then hyperplaneSectionPoint H (Γ (s.min' hs)) (Γ (s.max' hs))
      else Γ 0 := by rfl

/-- On `{i, j}` (`i ≠ j`) for an arc `Γ` avoiding `H`, `pairSectionPoint H Γ {i, j}` evaluates to
`hyperplaneSectionPoint H (Γ i) (Γ j)`. -/
theorem pairSectionPoint_pair {n : ℕ} {H : Projectivization.Subspace F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) {Γ : Fin (n + 3) → ℙ F V}
    (hΓinj : Function.Injective Γ) (hΓH : ∀ k, Γ k ∉ H) {i j : Fin (n + 3)} (hij : i ≠ j) :
    pairSectionPoint H Γ {i, j} = hyperplaneSectionPoint H (Γ i) (Γ j) := by
  have hne : ({i, j} : Finset (Fin (n + 3))).Nonempty := ⟨i, Finset.mem_insert_self i _⟩
  rw [pairSectionPoint_def, dite_eq_left hne]
  have minmax : ∀ {a b : Fin (n + 3)}, a < b →
      ({a, b} : Finset (Fin (n + 3))).min' ⟨a, by simp⟩ = a ∧
      ({a, b} : Finset (Fin (n + 3))).max' ⟨a, by simp⟩ = b := fun {a b} hab ↦
    ⟨le_antisymm (Finset.min'_le _ a (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          [exact le_rfl; (rw [Finset.mem_singleton.mp hx]; exact hab.le)]),
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          [exact hab.le; rw [Finset.mem_singleton.mp hx]]) (Finset.le_max' _ b (by simp))⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨h1, h2⟩ := minmax hlt; rw [h1, h2]
  · exact absurd rfl hij
  · obtain ⟨h1, h2⟩ := minmax hgt
    have hc : ({i, j} : Finset (Fin (n + 3))) = {j, i} := Finset.pair_comm i j
    rw [show ({i, j} : Finset _).min' hne = j by simpa [hc] using h1,
      show ({i, j} : Finset _).max' hne = i by simpa [hc] using h2]
    exact hyperplaneSectionPoint_comm hH (hΓinj.ne hij.symm) (hΓH j) (hΓH i)

/-- The configuration `X_n` of `(n + 3).choose 2` section points `(i, j)` in `H`. -/
noncomputable def configPointSet {n : ℕ} (H : Projectivization.Subspace F V)
    (Γ : Fin (n + 3) → ℙ F V) : Finset (ℙ F V) := by
  classical exact (pairFinset n).image (pairSectionPoint H Γ)

/-- Definitional unfolding of `configPointSet`. -/
theorem configPointSet_def {n : ℕ} (H : Projectivization.Subspace F V)
    (Γ : Fin (n + 3) → ℙ F V) :
    configPointSet H Γ = (by classical exact (pairFinset n).image (pairSectionPoint H Γ)) := by rfl

/-- Membership characterization for `configPointSet H Γ` on an arc `Γ` avoiding `H`. -/
theorem mem_configPointSet_iff {n : ℕ} {H : Projectivization.Subspace F V}
    (hH : Module.finrank F (V ⧸ H.submodule) = 1) {Γ : Fin (n + 3) → ℙ F V}
    (hΓinj : Function.Injective Γ) (hΓH : ∀ k, Γ k ∉ H) {p : ℙ F V} :
    p ∈ configPointSet H Γ ↔
      ∃ i j : Fin (n + 3), i ≠ j ∧ p = hyperplaneSectionPoint H (Γ i) (Γ j) := by
  classical
  rw [configPointSet_def, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (mem_pairFinset_iff.mp hs)
    exact ⟨i, j, hij, pairSectionPoint_pair hH hΓinj hΓH hij⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨{i, j}, mem_pairFinset_iff.mpr (Finset.card_pair hij),
      pairSectionPoint_pair hH hΓinj hΓH hij⟩

/-- Injectivity of `pairSectionPoint H Γ` on `pairFinset n` when `2 ≤ n`. -/
theorem pairSectionPoint_injOn {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ k, Γ k ∉ H) :
    Set.InjOn (pairSectionPoint H Γ) (pairFinset n) := by
  intro s₁ hs₁ s₂ hs₂ heq
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (mem_pairFinset_iff.mp hs₁)
  obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp (mem_pairFinset_iff.mp hs₂)
  rw [pairSectionPoint_pair hH.finrank_quotient_eq_one hΓ.injective hΓH hij,
    pairSectionPoint_pair hH.finrank_quotient_eq_one hΓ.injective hΓH hkl] at heq
  exact (hyperplaneSectionPoint_arc_eq_iff hn hH hΓ hΓH hij hkl).mp heq

/-- Cardinality of `configPointSet H Γ` equals `(n + 3).choose 2` when `2 ≤ n`. -/
theorem card_configPointSet {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ k, Γ k ∉ H) :
    (configPointSet H Γ).card = (n + 3).choose 2 := by
  classical
  rw [configPointSet_def, Finset.card_image_of_injOn (pairSectionPoint_injOn hn hH hΓ hΓH),
    card_pairFinset]

/-- Every `2`-element subset of `{k : Fin (n + 3) | 2 ≤ k.1}` (indexing the edge meets `Y_n`). -/
def edgeMeetPairs (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  ((Finset.univ : Finset (Fin (n + 3))).filter (fun k ↦ 2 ≤ k.1)).powersetCard 2

/-- Definitional unfolding of `edgeMeetPairs`. -/
theorem edgeMeetPairs_def (n : ℕ) :
    edgeMeetPairs n =
      ((Finset.univ : Finset (Fin (n + 3))).filter (fun k ↦ 2 ≤ k.1)).powersetCard 2 := by rfl

@[simp, grind =]
theorem card_edgeMeetPairs (n : ℕ) : (edgeMeetPairs n).card = (n + 1).choose 2 := by
  have hc : ((Finset.univ : Finset (Fin (n + 3))).filter (fun k ↦ 2 ≤ k.1)).card = n + 1 := by
    rw [← Fintype.card_coe]
    let f : ((Finset.univ : Finset (Fin (n + 3))).filter (fun k ↦ 2 ≤ k.1)) → Fin (n + 1) :=
      fun k ↦ ⟨k.1.1 - 2, by have := k.1.isLt; omega⟩
    let g : Fin (n + 1) → ((Finset.univ : Finset (Fin (n + 3))).filter (fun k ↦ 2 ≤ k.1)) :=
      fun b ↦ ⟨⟨b.1 + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    exact (Fintype.card_congr ⟨f, g,
      fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp k.2).2)),
      fun b ↦ Fin.ext (by simp [f, g])⟩).trans (Fintype.card_fin (n + 1))
  rw [edgeMeetPairs_def, Finset.card_powersetCard, hc]

/-- The `(n + 1).choose 2`-point edge-intersection subset `Y_n` inside `X_n`. -/
noncomputable def edgeMeetSet {n : ℕ} (H : Projectivization.Subspace F V)
    (Γ : Fin (n + 3) → ℙ F V) : Finset (ℙ F V) := by
  classical exact (edgeMeetPairs n).image (pairSectionPoint H Γ)

/-- Definitional unfolding of `edgeMeetSet`. -/
theorem edgeMeetSet_def {n : ℕ} (H : Projectivization.Subspace F V) (Γ : Fin (n + 3) → ℙ F V) :
    edgeMeetSet H Γ =
      (by classical exact (edgeMeetPairs n).image (pairSectionPoint H Γ)) := by rfl

/-- Cardinality of `edgeMeetSet H Γ` equals `(n + 1).choose 2` when `2 ≤ n`. -/
theorem card_edgeMeetSet {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ k, Γ k ∉ H) :
    (edgeMeetSet H Γ).card = (n + 1).choose 2 := by
  classical
  have hsub : (edgeMeetPairs n : Set (Finset (Fin (n + 3)))) ⊆ pairFinset n := fun s hs ↦ by
    rw [Finset.mem_coe, mem_pairFinset_iff]
    exact (Finset.mem_powersetCard.mp (edgeMeetPairs_def n ▸ hs)).2
  rw [edgeMeetSet_def,
    Finset.card_image_of_injOn ((pairSectionPoint_injOn hn hH hΓ hΓH).mono hsub),
    card_edgeMeetPairs]

end ConfigurationPointSets

end Papers.arxiv_2302_03243
