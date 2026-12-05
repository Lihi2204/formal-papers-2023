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

public import Papers.arxiv_2302_03243.SimplexBasics
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.FinCases

/-!
# Extended Desargues Theorem for Simplexes and Its Converse

Coordinate-free formalization of Section 3 (and division-ring hyperplane-to-point perspectivity
from Section 8) of Aiden A. Bruen, *"The Extension of the Desargues Theorem, the Converse,
Symmetry and Enumeration"* (`arXiv:2302.03243v1`), building on
`Papers.arxiv_2302_03243.SimplexBasics` over arbitrary division rings `K` under standard Lean
axioms.

## Main declarations

* `edge_meet_ne_of_pair_ne`, `IsSimplex.simplexSubspan_ne_of_edge_meets`,
  `finrank_simplexSubspan_inf_eq_of_edge_meets`, `projDim_simplexSubspan_inf_eq_of_edge_meets`,
  `finrank_simplexSubspan_sup_eq_of_edge_meets`, `finrank_iInf_simplexFace_sup_eq_of_edge_meets`,
  `projDim_iInf_simplexFace_sup_eq_of_edge_meets`, `finrank_joinLine_inf_eq_one_of_edge_meets`:
  edge-intersection distinctness and subspace dimension laws for disjoint simplexes.
* `existsUnique_inPerspectiveFromPoint_of_edge_meets`,
  `exists_inPerspectiveFromPoint_of_edge_meets`,
  `existsUnique_inPerspectiveFromPoint_fin_three_of_isCollinear`:
  the extended converse Desargues theorem (`3 ≤ n`) and planar `n = 2` variant.
* `edge_meets_finset_of_inPerspectiveFromPoint`, `edge_meets_disjoint_of_not_mem_range`,
  `exists_inPerspectiveFromHyperplane_of_inPerspectiveFromPoint`,
  `two_simplexes_in_perspective_four_parts`,
  `exists_inPerspectiveFromPoint_and_hyperplane_of_edge_meets`,
  `exists_inPerspectiveFromPoint_of_inPerspectiveFromHyperplane`:
  the coupled four-part extended Desargues theorem, its strong converse, and hyperplane-to-point
  perspectivity over arbitrary division rings.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 3:
  - Theorem 3.1:
    `exists_inPerspectiveFromPoint_of_edge_meets` (with `3 ≤ n`),
    `existsUnique_inPerspectiveFromPoint_of_edge_meets`, and planar `n = 2` variant
    `existsUnique_inPerspectiveFromPoint_fin_three_of_isCollinear`.
  - Lemma 3.2: `edge_meet_ne_of_pair_ne`.
  - Theorem 3.3:
    `finrank_simplexSubspan_inf_eq_of_edge_meets`, `projDim_simplexSubspan_inf_eq_of_edge_meets`,
    `finrank_simplexSubspan_sup_eq_of_edge_meets`,
    `finrank_iInf_simplexFace_sup_eq_of_edge_meets`,
    `projDim_iInf_simplexFace_sup_eq_of_edge_meets`.
  - Theorem 3.4:
    `edge_meets_finset_of_inPerspectiveFromPoint`, `edge_meets_disjoint_of_not_mem_range`,
    `exists_inPerspectiveFromHyperplane_of_inPerspectiveFromPoint`,
    `two_simplexes_in_perspective_four_parts`.
  - Theorem 3.5: `exists_inPerspectiveFromPoint_and_hyperplane_of_edge_meets` (with `3 ≤ n`).
* Section 8 (, Theorems 8.2–8.3):
  `exists_inPerspectiveFromHyperplane_of_inPerspectiveFromPoint`,
  `exists_inPerspectiveFromPoint_of_inPerspectiveFromHyperplane`.

## Formalization Notes

* Erratum #1 (Section 3, Theorem 3.1 & Theorem 3.5, `arXiv:2302.03243v1`): the claim that two
  simplexes in `Σ_n` sharing no point or face whose corresponding edges intersect are in
  perspective from a point fails at `n = 2` over every division ring
  (`Papers/arxiv_2302_03243/DesarguesCounterexamples.lean`, `erratum_one_counterexample`); the
  repaired statements assume `3 ≤ n` (or collinearity of the three edge meets at `n = 2`).
* Erratum #2 (Section 3, Theorem 3.4(a) & Theorem 3.5, `arXiv:2302.03243v1`): the conclusion that
  no edge intersection point lies in `A`, `B`, or `{V₀}` fails when `V₀ ∈ Set.range A ∪ Set.range B`
  (`Papers/arxiv_2302_03243/DesarguesCounterexamples.lean`, `erratum_two_counterexample`); parts
  (b), (c), and (d) hold unconditionally, and part (a)'s disjointness holds under
  `V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_03243

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### Extended Desargues Theorem and Its Converse -/

section ExtendedDesargues

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma mem_span_singleton_iff {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {p q : ℙ L E} : p ∈ Projectivization.Subspace.span {q} ↔ p = q := by
  refine ⟨fun h ↦ Projectivization.submodule_injective ?_,
    fun h ↦ h ▸ Projectivization.Subspace.subset_span _ rfl⟩
  have hle : p.submodule ≤ q.submodule := by
    have := Projectivization.Subspace.submodule.monotone
      (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr h))
    simpa [Projectivization.Subspace.submodule_span_singleton] using this
  have := Module.finite_of_finrank_eq_succ q.finrank_submodule
  exact Submodule.eq_of_le_of_finrank_eq hle (by simp [Projectivization.finrank_submodule])

private lemma joinLine_eq_of_mem {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {a b c d : ℙ L E} (hab : a ≠ b) (hcd : c ≠ d) (ha : a ∈ joinLine c d)
    (hb : b ∈ joinLine c d) : joinLine a b = joinLine c d := by
  apply Projectivization.Subspace.submodule.injective
  exact Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨ha, hb⟩))
    (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hab,
      finrank_submodule_joinLine_eq_two_iff.mpr hcd])

private lemma mem_joinLine_decomp {a b p : ℙ K V} (hp : p ∈ joinLine a b) :
    ∃ α β : K, p.rep = α • a.rep + β • b.rep := by
  have hp' : p.rep ∈ (joinLine a b).submodule :=
    (Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero p)).mpr (by simpa using hp)
  rw [submodule_joinLine, Projectivization.submodule_eq, Projectivization.submodule_eq,
    Submodule.mem_sup] at hp'
  obtain ⟨u, hu, v, hv, huv⟩ := hp'
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨α, β, huv.symm⟩

private lemma mem_joinLine_of_smul_add {a b : ℙ K V} {v : V} (hv : v ≠ 0) (α β : K)
    (h : v = α • a.rep + β • b.rep) : Projectivization.mk K v hv ∈ joinLine a b := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hv, submodule_joinLine,
    Projectivization.submodule_eq, Projectivization.submodule_eq, Submodule.mem_sup, h]
  exact ⟨α • a.rep, Submodule.mem_span_singleton.mpr ⟨α, rfl⟩,
    β • b.rep, Submodule.mem_span_singleton.mpr ⟨β, rfl⟩, rfl⟩

private lemma exists_mem_of_finrank_eq_one {L : Projectivization.Subspace K V}
    (hL : Module.finrank K L.submodule = 1) : ∃ p : ℙ K V, p ∈ L := by
  have hne : L.submodule ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hL; exact one_ne_zero hL.symm
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨Projectivization.mk K v hv0, (Projectivization.Subspace.mem_submodule_iff L hv0).mp hvL⟩

private lemma span_singleton_eq_of_finrank_eq_one {L : Projectivization.Subspace K V}
    (hL : Module.finrank K L.submodule = 1) {p : ℙ K V} (hp : p ∈ L) :
    Projectivization.Subspace.span {p} = L := by
  have := Module.finite_of_finrank_eq_succ hL
  apply Projectivization.Subspace.submodule.injective
  exact Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone
      (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hp)))
    (by rw [Projectivization.Subspace.submodule_span_singleton, Projectivization.finrank_submodule,
      hL])

private lemma eq_of_mem_of_finrank_eq_one {L : Projectivization.Subspace K V}
    (hL : Module.finrank K L.submodule = 1) {p q : ℙ K V} (hp : p ∈ L) (hq : q ∈ L) : p = q := by
  have hsp := (span_singleton_eq_of_finrank_eq_one hL hp).trans
    (span_singleton_eq_of_finrank_eq_one hL hq).symm
  exact mem_span_singleton_iff.mp (hsp ▸ Projectivization.Subspace.subset_span _ rfl)

/-- **Distinctness of Edge Intersections**: if `A` and `B` are simplexes sharing no vertex and
`{i, j} ≠ {r, s}` are distinct index pairs, then any point in `A_i A_j ∩ B_i B_j` is distinct
from any point in `A_r A_s ∩ B_r B_s`. -/
theorem edge_meet_ne_of_pair_ne {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hpt : ∀ i j : Fin (n + 1), A i ≠ B j)
    {i j r s : Fin (n + 1)} (hij : i ≠ j) (hrs : r ≠ s)
    (hne : ({i, j} : Finset (Fin (n + 1))) ≠ {r, s}) {P Q : ℙ K V}
    (hPA : P ∈ joinLine (A i) (A j)) (hPB : P ∈ joinLine (B i) (B j))
    (hQA : Q ∈ joinLine (A r) (A s)) (hQB : Q ∈ joinLine (B r) (B s)) : P ≠ Q := by
  intro heq; subst heq
  have hPA' : P ∈ simplexSubspan A ({i, j} ∩ {r, s}) := by
    rw [← hA.simplexSubspan_inf, simplexSubspan_pair, simplexSubspan_pair]; exact ⟨hPA, hQA⟩
  have hPB' : P ∈ simplexSubspan B ({i, j} ∩ {r, s}) := by
    rw [← hB.simplexSubspan_inf, simplexSubspan_pair, simplexSubspan_pair]; exact ⟨hPB, hQB⟩
  have hlt : ({i, j} ∩ {r, s} : Finset (Fin (n + 1))).card ≤ 1 := by
    have hsub : {i, j} ∩ {r, s} ⊂ ({i, j} : Finset (Fin (n + 1))) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq' ↦ hne
        (Finset.eq_of_subset_of_card_le (heq' ▸ Finset.inter_subset_right)
          (by rw [Finset.card_pair hij, Finset.card_pair hrs]))⟩
    have := Finset.card_lt_card hsub; rw [Finset.card_pair hij] at this; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, simplexSubspan_empty] at hPA'
    rw [← P.mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero P),
      Projectivization.Subspace.submodule.map_bot, Submodule.mem_bot] at hPA'
    exact rep_ne_zero P hPA'
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    rw [hk, simplexSubspan_singleton, mem_span_singleton_iff] at hPA' hPB'
    exact hpt k k (hPA'.symm.trans hPB')

private lemma simplexSubspan_insert_eq_sup_of_edge_meet {n : ℕ} {X : Fin (n + 1) → ℙ K V}
    (hX : IsSimplex X) {s : Finset (Fin (n + 1))} {i r : Fin (n + 1)} (hi : i ∈ s) (hir : i ≠ r)
    {P : ℙ K V} (hPX : P ∈ joinLine (X i) (X r)) (hPne : P ≠ X i) :
    simplexSubspan X (insert r s) = simplexSubspan X s ⊔ Projectivization.Subspace.span {P} := by
  have hXr_in : X r ∈ simplexSubspan X s ⊔ Projectivization.Subspace.span {P} := by
    have hline := joinLine_eq_of_mem hPne.symm (hX.injective.ne hir) (mem_joinLine_left _ _) hPX
    have hle : joinLine (X i) P ≤ simplexSubspan X s ⊔ Projectivization.Subspace.span {P} :=
      joinLine_le_iff.mpr ⟨(le_sup_left : simplexSubspan X s ≤ _)
        (mem_simplexSubspan_of_mem X hi),
        (le_sup_right : Projectivization.Subspace.span {P} ≤ _)
          (Projectivization.Subspace.subset_span _ rfl)⟩
    exact hle (hline ▸ mem_joinLine_right _ _)
  rw [Finset.insert_eq, simplexSubspan_union, simplexSubspan_singleton]
  refine le_antisymm (sup_le (Projectivization.Subspace.span_le_subspace_iff.mpr
    (Set.singleton_subset_iff.mpr hXr_in)) le_sup_left) (sup_le le_sup_right ?_)
  exact Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr
    ((joinLine_le_iff.mpr ⟨(le_sup_right : simplexSubspan X s ≤ _)
      (mem_simplexSubspan_of_mem X hi),
      (le_sup_left : Projectivization.Subspace.span {X r} ≤ _)
        (Projectivization.Subspace.subset_span _ rfl)⟩) hPX))

private lemma simplexSubspan_ne_of_edge_meets_aux {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty) :
    ∀ m : ℕ, ∀ s : Finset (Fin (n + 1)), n - s.card = m → 1 ≤ s.card → s.card ≤ n →
      simplexSubspan A s ≠ simplexSubspan B s := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hm hs1 hsn heq
    rcases eq_or_lt_of_le hsn with hcard | hlt
    · obtain ⟨k, hk⟩ : (Finset.univ \ s).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega
      have hks : k ∉ s := (Finset.mem_sdiff.mp hk).2
      have hseq : s = Finset.univ.erase k := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hks (h ▸ hx), Finset.mem_univ x⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)
      rw [hseq, ← simplexFace_eq_simplexSubspan, ← simplexFace_eq_simplexSubspan] at heq
      exact hdisj.ne_face k k heq
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      obtain ⟨r, hr⟩ : (Finset.univ \ s).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega
      have hrs : r ∉ s := (Finset.mem_sdiff.mp hr).2
      have hir : i ≠ r := fun h ↦ hrs (h ▸ hi)
      obtain ⟨P, hPA, hPB⟩ := hmeets i r hir
      have hPA_not : P ∉ simplexSubspan A s := fun hPs ↦ by
        have hinter : ({i, r} ∩ s : Finset (Fin (n + 1))) = {i} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hxr, hxs⟩ ↦ hxr.elim id fun h ↦ (hrs (h ▸ hxs)).elim,
            fun h ↦ ⟨Or.inl h, h ▸ hi⟩⟩
        have hPA_int : P ∈ simplexSubspan A {i} := by
          rw [← hinter, ← hA.simplexSubspan_inf, simplexSubspan_pair]; exact ⟨hPA, hPs⟩
        have hPB_int : P ∈ simplexSubspan B {i} := by
          rw [← hinter, ← hB.simplexSubspan_inf, simplexSubspan_pair, ← heq]; exact ⟨hPB, hPs⟩
        rw [simplexSubspan_singleton, mem_span_singleton_iff] at hPA_int hPB_int
        exact hdisj.ne_point i i (hPA_int.symm.trans hPB_int)
      have hsupA := simplexSubspan_insert_eq_sup_of_edge_meet hA hi hir hPA
        (fun h ↦ hPA_not (h ▸ mem_simplexSubspan_of_mem A hi))
      have hsupB := simplexSubspan_insert_eq_sup_of_edge_meet hB hi hir hPB
        (fun h ↦ hPA_not (heq ▸ h ▸ mem_simplexSubspan_of_mem B hi))
      have hcard_ins : (insert r s).card = s.card + 1 := Finset.card_insert_of_notMem hrs
      exact ih (n - (insert r s).card) (by omega) (insert r s) rfl (by omega) (by omega)
        (by rw [hsupA, hsupB, heq])

/-- Whenever two disjoint simplexes have intersecting corresponding edges, no nonempty proper
subset `s` (`1 ≤ s.card ≤ n`) spans the same projective subspace in `A` and `B`. -/
theorem IsSimplex.simplexSubspan_ne_of_edge_meets {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {s : Finset (Fin (n + 1))} (hs1 : 1 ≤ s.card) (hsn : s.card ≤ n) :
    simplexSubspan A s ≠ simplexSubspan B s :=
  simplexSubspan_ne_of_edge_meets_aux hA hB hdisj hmeets (n - s.card) s rfl hs1 hsn

private lemma linearIndependent_edge_meets_of_subspan {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hpt : ∀ i j : Fin (n + 1), A i ≠ B j)
    (hB : IsSimplex B) {s : Finset (Fin (n + 1))} {i₀ : Fin (n + 1)} (_hi₀ : i₀ ∈ s)
    (P : {j : Fin (n + 1) // j ∈ s.erase i₀} → ℙ K V)
    (hPA : ∀ j, P j ∈ joinLine (A i₀) (A j.1))
    (hPB : ∀ j, P j ∈ joinLine (B i₀) (B j.1)) :
    LinearIndependent K (fun j ↦ (P j).rep) := by
  have hdec : ∀ j, ∃ α β : K, (P j).rep = α • hA.basis i₀ + β • hA.basis j.1 := fun j ↦ by
    obtain ⟨α, β, h⟩ := mem_joinLine_decomp (hPA j)
    exact ⟨α, β, by rw [h, hA.basis_apply, hA.basis_apply]⟩
  choose α β hdec_eq using hdec
  have hatmost : ∀ j₁ j₂ : {j : Fin (n + 1) // j ∈ s.erase i₀},
      β j₁ = 0 → β j₂ = 0 → j₁ = j₂ := fun j₁ j₂ hb1 hb2 ↦ by
    have hP1 : P j₁ = A i₀ := by
      rw [← (P j₁).mk_rep, ← (A i₀).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨α j₁, by rw [hdec_eq j₁, hb1, zero_smul, add_zero, hA.basis_apply]⟩
    have hP2 : P j₂ = A i₀ := by
      rw [← (P j₂).mk_rep, ← (A i₀).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨α j₂, by rw [hdec_eq j₂, hb2, zero_smul, add_zero, hA.basis_apply]⟩
    by_contra hne
    have hne1 : j₁.1 ≠ i₀ := Finset.ne_of_mem_erase j₁.2
    have hne12 : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
    have hinter : ({i₀, j₁.1} ∩ {i₀, j₂.1} : Finset (Fin (n + 1))) = {i₀} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
      rcases hx1 with hx1 | hx1
      · exact hx1
      · rcases hx2 with hx2 | hx2
        · exact hx2
        · exact (hne12 (hx1.symm.trans hx2)).elim
    have hmem : A i₀ ∈ simplexSubspan B {i₀} := by
      rw [← hinter, ← hB.simplexSubspan_inf, simplexSubspan_pair, simplexSubspan_pair]
      exact ⟨hP1 ▸ hPB j₁, hP2 ▸ hPB j₂⟩
    rw [simplexSubspan_singleton, mem_span_singleton_iff] at hmem
    exact hpt i₀ i₀ hmem
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hcβ : ∀ k : {j : Fin (n + 1) // j ∈ s.erase i₀}, c k * β k = 0 := fun k ↦ by
    have hk0 := congrArg (fun v ↦ hA.basis.repr v k.1) hsum
    rw [map_zero, map_sum] at hk0
    have hterm : ∀ j : {j : Fin (n + 1) // j ∈ s.erase i₀},
        hA.basis.repr (c j • (P j).rep) k.1 = if j = k then c k * β k else 0 := fun j ↦ by
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hdec_eq j, map_add, map_smul,
        map_smul, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hki₀ : k.1 ≠ i₀ := Finset.ne_of_mem_erase k.2
      rw [hA.basis.repr_self, Finsupp.single_eq_of_ne hki₀, mul_zero, zero_add,
        hA.basis.repr_self]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k.1 ≠ j.1 := fun h ↦ hjk (Subtype.ext h.symm)
        simp [hjk, Finsupp.single_eq_of_ne hkj]
    have hk0' : (∑ x : {j : Fin (n + 1) // j ∈ s.erase i₀},
        hA.basis.repr (c x • (P x).rep) k.1) = 0 := by
      simpa using hk0
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk0'
    exact hk0'
  intro k
  by_cases hbk : β k = 0
  · have hother : ∀ j : {j : Fin (n + 1) // j ∈ s.erase i₀}, j ≠ k → c j = 0 := fun j hjk ↦
      eq_zero_of_ne_zero_of_mul_right_eq_zero (fun h0 ↦ hjk (hatmost j k h0 hbk)) (hcβ j)
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hother j hjk, zero_smul])
      (fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim)] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right (rep_ne_zero (P k))
  · exact eq_zero_of_ne_zero_of_mul_right_eq_zero hbk (hcβ k)

private lemma simplexSubspan_inf_eq_span_edge_meets {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {s : Finset (Fin (n + 1))} (hs2 : 2 ≤ s.card) (hsn : s.card ≤ n) :
    Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule = s.card - 1 ∧
      Module.finrank K (simplexSubspan A s ⊔ simplexSubspan B s).submodule = s.card + 1 ∧
      ∃ (i₀ : Fin (n + 1)) (_hi₀ : i₀ ∈ s) (P : {j : Fin (n + 1) // j ∈ s.erase i₀} → ℙ K V),
        (∀ j, P j ∈ joinLine (A i₀) (A j.1) ⊓ joinLine (B i₀) (B j.1)) ∧
        simplexSubspan A s ⊓ simplexSubspan B s = Projectivization.Subspace.span (Set.range P) := by
  have := hA.finiteDimensional
  have hne : simplexSubspan A s ≠ simplexSubspan B s :=
    hA.simplexSubspan_ne_of_edge_meets hB hdisj hmeets (by omega) hsn
  have hsup_ge : s.card + 1 ≤
      Module.finrank K (simplexSubspan A s ⊔ simplexSubspan B s).submodule := by
    by_contra hlt
    have hle : Module.finrank K (simplexSubspan A s ⊔ simplexSubspan B s).submodule ≤
        Module.finrank K (simplexSubspan A s).submodule := by
      rw [hA.finrank_simplexSubspan]; omega
    have hsub : (simplexSubspan A s).submodule =
        (simplexSubspan A s ⊔ simplexSubspan B s).submodule :=
      Submodule.eq_of_le_of_finrank_le
        (Projectivization.Subspace.submodule.monotone le_sup_left) hle
    have hB_le_A : simplexSubspan B s ≤ simplexSubspan A s := by
      have : simplexSubspan B s ≤ simplexSubspan A s ⊔ simplexSubspan B s := le_sup_right
      rwa [← Projectivization.Subspace.submodule.map_rel_iff, ← hsub,
        Projectivization.Subspace.submodule.map_rel_iff] at this
    exact hne (Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hB_le_A)
      (by rw [hA.finrank_simplexSubspan, hB.finrank_simplexSubspan]))).symm
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hex : ∀ j : {j : Fin (n + 1) // j ∈ s.erase i₀},
      ∃ p : ℙ K V, p ∈ joinLine (A i₀) (A j.1) ∧ p ∈ joinLine (B i₀) (B j.1) := fun j ↦
    hmeets i₀ j.1 (Finset.ne_of_mem_erase j.2).symm
  choose P hPA hPB using hex
  have hli := linearIndependent_edge_meets_of_subspan hA hdisj.ne_point hB hi₀ P hPA hPB
  have hspan_le : Projectivization.Subspace.span (Set.range P) ≤
      simplexSubspan A s ⊓ simplexSubspan B s := by
    rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨j, rfl⟩
    have hj_mem : j.1 ∈ s := Finset.mem_of_mem_erase j.2
    exact ⟨(joinLine_le_iff.mpr ⟨mem_simplexSubspan_of_mem A hi₀,
        mem_simplexSubspan_of_mem A hj_mem⟩) (hPA j),
      (joinLine_le_iff.mpr ⟨mem_simplexSubspan_of_mem B hi₀,
        mem_simplexSubspan_of_mem B hj_mem⟩) (hPB j)⟩
  have hsub_le : Submodule.span K (Set.range fun j ↦ (P j).rep) ≤
      (simplexSubspan A s ⊓ simplexSubspan B s).submodule := by
    have h1 := Projectivization.Subspace.submodule.monotone hspan_le
    rwa [Projectivization.Subspace.submodule_span_eq_span_rep, ← Set.range_comp] at h1
  have hinf_ge : s.card - 1 ≤
      Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule := by
    have hfr := finrank_span_eq_card hli
    have hle_fr := Submodule.finrank_mono hsub_le
    rw [hfr, Fintype.card_coe, Finset.card_erase_of_mem hi₀] at hle_fr
    exact hle_fr
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq
    (simplexSubspan A s) (simplexSubspan B s)
  rw [hA.finrank_simplexSubspan, hB.finrank_simplexSubspan] at hgrass
  have hinf_eq : Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule =
      s.card - 1 := by omega
  have hsup_eq : Module.finrank K (simplexSubspan A s ⊔ simplexSubspan B s).submodule =
      s.card + 1 := by omega
  refine ⟨hinf_eq, hsup_eq, i₀, hi₀, P, fun j ↦ ⟨hPA j, hPB j⟩, ?_⟩
  apply Projectivization.Subspace.submodule.injective
  refine (Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone hspan_le) ?_).symm
  rw [Projectivization.Subspace.submodule_span_eq_span_rep, ← Set.range_comp]
  change Module.finrank K (Submodule.span K (Set.range fun j ↦ (P j).rep)) = _
  rw [finrank_span_eq_card hli, Fintype.card_coe, Finset.card_erase_of_mem hi₀, hinf_eq]

/-- For disjoint simplexes with intersecting edges (`2 ≤ n`), corresponding `t`-spaces
(`2 ≤ s.card ≤ n`) meet in a subspace of vector dimension `s.card - 1`. -/
theorem finrank_simplexSubspan_inf_eq_of_edge_meets {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {s : Finset (Fin (n + 1))} (hs2 : 2 ≤ s.card) (hsn : s.card ≤ n) :
    Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule = s.card - 1 :=
  (simplexSubspan_inf_eq_span_edge_meets hA hB hdisj hmeets hs2 hsn).1

/-- Projective dimension form of `finrank_simplexSubspan_inf_eq_of_edge_meets`. -/
theorem projDim_simplexSubspan_inf_eq_of_edge_meets {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {s : Finset (Fin (n + 1))} (hs2 : 2 ≤ s.card) (hsn : s.card ≤ n) :
    projDim (simplexSubspan A s ⊓ simplexSubspan B s) = (s.card : ℤ) - 2 := by
  rw [projDim_def, finrank_simplexSubspan_inf_eq_of_edge_meets hA hB hdisj hmeets hs2 hsn]; omega

/-- Corresponding `t`-spaces (`2 ≤ s.card ≤ n`) of disjoint simplexes with intersecting edges join
to a subspace of vector dimension `s.card + 1`. -/
theorem finrank_simplexSubspan_sup_eq_of_edge_meets {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {s : Finset (Fin (n + 1))} (hs2 : 2 ≤ s.card) (hsn : s.card ≤ n) :
    Module.finrank K (simplexSubspan A s ⊔ simplexSubspan B s).submodule = s.card + 1 :=
  (simplexSubspan_inf_eq_span_edge_meets hA hB hdisj hmeets hs2 hsn).2.1

/-- For disjoint simplexes with intersecting edges (`2 ≤ n`), the span of
`simplexFace A i ⊓ simplexFace A j` and `simplexFace B i ⊓ simplexFace B j` (`i ≠ j`) is a
hyperplane (`finrank = n`). -/
theorem finrank_iInf_simplexFace_sup_eq_of_edge_meets {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    Module.finrank K
      ((simplexFace A i ⊓ simplexFace A j) ⊔ (simplexFace B i ⊓ simplexFace B j)).submodule =
        n := by
  let s : Finset (Fin (n + 1)) := Finset.univ \ {i, j}
  have hsA : simplexFace A i ⊓ simplexFace A j = simplexSubspan A s := by
    rw [simplexFace_eq_simplexSubspan, simplexFace_eq_simplexSubspan, hA.simplexSubspan_inf]
    congr 1; ext x; simp [s, not_or]
  have hsB : simplexFace B i ⊓ simplexFace B j = simplexSubspan B s := by
    rw [simplexFace_eq_simplexSubspan, simplexFace_eq_simplexSubspan, hB.simplexSubspan_inf]
    congr 1; ext x; simp [s, not_or]
  rw [hsA, hsB]
  have hscard : s.card = n - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair hij]; omega
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
    rw [hk, simplexSubspan_singleton, simplexSubspan_singleton, ← joinLine_eq_sup,
      finrank_submodule_joinLine_eq_two_iff.mpr (hdisj.ne_point k k)]
  · have h := finrank_simplexSubspan_sup_eq_of_edge_meets hA hB hdisj hmeets (s := s)
      (by omega) (by omega)
    omega

/-- Projective dimension and codimension-`1` hyperplane characterization of the span of
`(simplexFace A i ⊓ simplexFace A j)` and `(simplexFace B i ⊓ simplexFace B j)` (`2 ≤ n`,
`i ≠ j`). -/
theorem projDim_iInf_simplexFace_sup_eq_of_edge_meets {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    projDim ((simplexFace A i ⊓ simplexFace A j) ⊔ (simplexFace B i ⊓ simplexFace B j)) =
        (n : ℤ) - 1 ∧
      Module.finrank K
        (V ⧸ ((simplexFace A i ⊓ simplexFace A j) ⊔
          (simplexFace B i ⊓ simplexFace B j)).submodule) = 1 := by
  have := hA.finiteDimensional
  have hfr := finrank_iInf_simplexFace_sup_eq_of_edge_meets hn hA hB hdisj hmeets hij
  have hq := ((simplexFace A i ⊓ simplexFace A j) ⊔
    (simplexFace B i ⊓ simplexFace B j)).submodule.finrank_quotient_add_finrank
  rw [hfr, hA.finrank_eq] at hq
  refine ⟨by rw [projDim_def, hfr], by omega⟩

/-- Each corresponding edge pair meets in a unique point (`finrank = 1`) when `2 ≤ n`. -/
theorem finrank_joinLine_inf_eq_one_of_edge_meets {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    Module.finrank K (joinLine (A i) (A j) ⊓ joinLine (B i) (B j)).submodule = 1 := by
  have h := finrank_simplexSubspan_inf_eq_of_edge_meets hA hB hdisj hmeets (s := {i, j})
    (by rw [Finset.card_pair hij]) (by rw [Finset.card_pair hij]; exact hn)
  rw [simplexSubspan_pair, simplexSubspan_pair, Finset.card_pair hij] at h
  exact h

private lemma pair_rep_linearIndependent {x y : ℙ K V} (hxy : x ≠ y) :
    LinearIndependent K ![x.rep, y.rep] := by
  have hind := (independent_pair_iff_ne x y).mpr hxy
  rw [independent_iff] at hind
  convert hind using 1; ext i; fin_cases i <;> rfl

private lemma exists_perspective_center_triangle {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hpt : ∀ i j : Fin (n + 1), A i ≠ B j)
    {i₀ i₁ i₂ : Fin (n + 1)} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {P₀₁ P₀₂ P₁₂ : ℙ K V}
    (hP01A : P₀₁ ∈ joinLine (A i₀) (A i₁)) (hP01B : P₀₁ ∈ joinLine (B i₀) (B i₁))
    (hP02A : P₀₂ ∈ joinLine (A i₀) (A i₂)) (hP02B : P₀₂ ∈ joinLine (B i₀) (B i₂))
    (hP12A : P₁₂ ∈ joinLine (A i₁) (A i₂)) (hP12B : P₁₂ ∈ joinLine (B i₁) (B i₂))
    (hcol : IsCollinear ({P₀₁, P₀₂, P₁₂} : Set (ℙ K V))) :
    ∃ V₀ : ℙ K V,
      V₀ ∈ joinLine (A i₀) (B i₀) ∧ V₀ ∈ joinLine (A i₁) (B i₁) ∧ V₀ ∈ joinLine (A i₂) (B i₂) := by
  obtain ⟨_, hLrk⟩ := (Projectivization.isCollinear_iff_span _).mp hcol
  have hnot_li : ¬ LinearIndependent K ![P₀₁.rep, P₀₂.rep, P₁₂.rep] := fun hli ↦ by
    have hsub : Submodule.span K (Set.range ![P₀₁.rep, P₀₂.rep, P₁₂.rep]) ≤
        (Projectivization.Subspace.span {P₀₁, P₀₂, P₁₂}).submodule := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨k, rfl⟩
      fin_cases k <;>
        exact (Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero _)).mpr
          (Projectivization.Subspace.subset_span _ (by simp))
    have hle := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hcsum, k, hck⟩ := hnot_li
  rw [Fin.sum_univ_three] at hcsum
  have hne01 : P₀₁ ≠ P₀₂ := edge_meet_ne_of_pair_ne hA hB hpt h01 h02 (fun h ↦ by
    have hi2 : i₂ ∈ ({i₀, i₁} : Finset _) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi2
    exact hi2.elim (fun h ↦ h02 h.symm) (fun h ↦ h12 h.symm)) hP01A hP01B hP02A hP02B
  have hne02 : P₀₁ ≠ P₁₂ := edge_meet_ne_of_pair_ne hA hB hpt h01 h12 (fun h ↦ by
    have hi2 : i₂ ∈ ({i₀, i₁} : Finset _) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi2
    exact hi2.elim (fun h ↦ h02 h.symm) (fun h ↦ h12 h.symm)) hP01A hP01B hP12A hP12B
  have hne12 : P₀₂ ≠ P₁₂ := edge_meet_ne_of_pair_ne hA hB hpt h02 h12 (fun h ↦ by
    have hi0 : i₀ ∈ ({i₁, i₂} : Finset _) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi0
    exact hi0.elim h01 h02) hP02A hP02B hP12A hP12B
  have two_nz : ∀ {x y : ℙ K V} {a b : K}, x ≠ y → a • x.rep + b • y.rep = 0 →
      (a ≠ 0 ∨ b ≠ 0) → False := fun {x y a b} hxy hab hor ↦ by
    have hlin := Fintype.linearIndependent_iff.mp (pair_rep_linearIndependent hxy) ![a, b]
      (by simpa [Fin.sum_univ_two] using hab)
    exact hor.elim (fun ha ↦ ha (by simpa using hlin 0)) (fun hb ↦ hb (by simpa using hlin 1))
  have hc0 : c 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, zero_add] at hcsum
    fin_cases k
    · exact hck h0
    · exact two_nz hne12 hcsum (Or.inl hck)
    · exact two_nz hne12 hcsum (Or.inr hck)
  obtain ⟨α₀, α₁, hP01A'⟩ := mem_joinLine_decomp hP01A
  obtain ⟨β₀, β₁, hP01B'⟩ := mem_joinLine_decomp hP01B
  obtain ⟨γ₀, γ₂, hP02A'⟩ := mem_joinLine_decomp hP02A
  obtain ⟨δ₀, δ₂, hP02B'⟩ := mem_joinLine_decomp hP02B
  obtain ⟨ε₁, ε₂, hP12A'⟩ := mem_joinLine_decomp hP12A
  obtain ⟨ζ₁, ζ₂, hP12B'⟩ := mem_joinLine_decomp hP12B
  let α₀' := c 0 * α₀; let α₁' := c 0 * α₁
  let β₀' := c 0 * β₀; let β₁' := c 0 * β₁
  let γ₀' := c 1 * γ₀; let γ₂' := c 1 * γ₂
  let δ₀' := c 1 * δ₀; let δ₂' := c 1 * δ₂
  let ε₁' := c 2 * ε₁; let ε₂' := c 2 * ε₂
  let ζ₁' := c 2 * ζ₁; let ζ₂' := c 2 * ζ₂
  have hsumA : (α₀' + γ₀') • hA.basis i₀ + (α₁' + ε₁') • hA.basis i₁ +
      (γ₂' + ε₂') • hA.basis i₂ = 0 := by
    have h0 : c 0 • P₀₁.rep + c 1 • P₀₂.rep + c 2 • P₁₂.rep = 0 := hcsum
    rw [hP01A', hP02A', hP12A'] at h0
    simp only [smul_add, smul_smul, ← hA.basis_apply] at h0
    rw [← h0]; simp only [add_smul, α₀', α₁', γ₀', γ₂', ε₁', ε₂']; abel
  have hsumB : (β₀' + δ₀') • hB.basis i₀ + (β₁' + ζ₁') • hB.basis i₁ +
      (δ₂' + ζ₂') • hB.basis i₂ = 0 := by
    have h0 : c 0 • P₀₁.rep + c 1 • P₀₂.rep + c 2 • P₁₂.rep = 0 := hcsum
    rw [hP01B', hP02B', hP12B'] at h0
    simp only [smul_add, smul_smul, ← hB.basis_apply] at h0
    rw [← h0]; simp only [add_smul, β₀', β₁', δ₀', δ₂', ζ₁', ζ₂']; abel
  have hA0 : α₀' + γ₀' = 0 := by
    have h := congrArg (fun v ↦ hA.basis.repr v i₀) hsumA
    simpa [-IsSimplex.basis_apply, hA.basis.repr_self, h01, h02, h01.symm, h02.symm] using h
  have hB0 : β₀' + δ₀' = 0 := by
    have h := congrArg (fun v ↦ hB.basis.repr v i₀) hsumB
    simpa [-IsSimplex.basis_apply, hB.basis.repr_self, h01, h02, h01.symm, h02.symm] using h
  let v : V := α₀' • (A i₀).rep - β₀' • (B i₀).rep
  have hv_eq0 : v = α₀' • (A i₀).rep + (-β₀') • (B i₀).rep := by simp [v, sub_eq_add_neg]
  have hv_eq1 : v = (-α₁') • (A i₁).rep + β₁' • (B i₁).rep := by
    have h01' : α₀' • (A i₀).rep + α₁' • (A i₁).rep = β₀' • (B i₀).rep + β₁' • (B i₁).rep := by
      have h1 := congrArg (c 0 • ·) hP01A'; have h2 := congrArg (c 0 • ·) hP01B'
      simp only [smul_add, smul_smul] at h1 h2; exact h1.symm.trans h2
    rw [show v = α₀' • (A i₀).rep - β₀' • (B i₀).rep from rfl, neg_smul, ← sub_eq_neg_add,
      sub_eq_sub_iff_add_eq_add, h01', add_comm]
  have hv_eq2 : v = γ₂' • (A i₂).rep + (-δ₂') • (B i₂).rep := by
    have h02' : γ₀' • (A i₀).rep + γ₂' • (A i₂).rep = δ₀' • (B i₀).rep + δ₂' • (B i₂).rep := by
      have h1 := congrArg (c 1 • ·) hP02A'; have h2 := congrArg (c 1 • ·) hP02B'
      simp only [smul_add, smul_smul] at h1 h2; exact h1.symm.trans h2
    rw [eq_neg_of_add_eq_zero_right hA0, eq_neg_of_add_eq_zero_right hB0,
      neg_smul, neg_smul] at h02'
    rw [show v = α₀' • (A i₀).rep - β₀' • (B i₀).rep from rfl, ← sub_eq_zero]
    calc (α₀' • (A i₀).rep - β₀' • (B i₀).rep) - (γ₂' • (A i₂).rep + (-δ₂') • (B i₂).rep)
        = -((-(α₀' • (A i₀).rep) + γ₂' • (A i₂).rep) -
            (-(β₀' • (B i₀).rep) + δ₂' • (B i₂).rep)) := by rw [neg_smul]; abel
      _ = 0 := by rw [sub_eq_zero.mpr h02', neg_zero]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hlin0 := Fintype.linearIndependent_iff.mp (pair_rep_linearIndependent (hpt i₀ i₀))
      ![α₀', -β₀'] (by simpa [Fin.sum_univ_two] using hv_eq0.symm.trans hv0)
    have hlin1 := Fintype.linearIndependent_iff.mp (pair_rep_linearIndependent (hpt i₁ i₁))
      ![-α₁', β₁'] (by simpa [Fin.sum_univ_two] using hv_eq1.symm.trans hv0)
    have ha0 : α₀' = 0 := by simpa using hlin0 0
    have ha1 : α₁' = 0 := neg_eq_zero.mp (by simpa using hlin1 0)
    have hp0 : c 0 • P₀₁.rep = 0 := by
      rw [hP01A', smul_add, smul_smul, smul_smul]
      change α₀' • (A i₀).rep + α₁' • (A i₁).rep = 0
      rw [ha0, ha1, zero_smul, zero_smul, add_zero]
    exact (smul_eq_zero.mp hp0).elim hc0 (rep_ne_zero P₀₁)
  exact ⟨Projectivization.mk K v hv_ne, mem_joinLine_of_smul_add hv_ne α₀' (-β₀') hv_eq0,
    mem_joinLine_of_smul_add hv_ne (-α₁') β₁' hv_eq1,
    mem_joinLine_of_smul_add hv_ne γ₂' (-δ₂') hv_eq2⟩

private lemma finrank_joinLine_persp_eq_one {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty)
    {i₀ i₁ : Fin (n + 1)} (hi01 : i₀ ≠ i₁) :
    Module.finrank K (joinLine (A i₀) (B i₀) ⊓ joinLine (A i₁) (B i₁)).submodule = 1 := by
  have := hA.finiteDimensional
  have hline_ne : joinLine (A i₀) (B i₀) ≠ joinLine (A i₁) (B i₁) := fun heq ↦ by
    have hA_eq := joinLine_eq_of_mem (hA.injective.ne hi01) (hdisj.ne_point i₀ i₀)
      (mem_joinLine_left _ _) (heq ▸ mem_joinLine_left _ _)
    have hB_eq := joinLine_eq_of_mem (hB.injective.ne hi01) (hdisj.ne_point i₀ i₀)
      (mem_joinLine_right _ _) (heq ▸ mem_joinLine_right _ _)
    have hsame : simplexSubspan A {i₀, i₁} = simplexSubspan B {i₀, i₁} := by
      rw [simplexSubspan_pair, simplexSubspan_pair, hA_eq, hB_eq]
    exact hA.simplexSubspan_ne_of_edge_meets hB hdisj hmeets
      (by rw [Finset.card_pair hi01]; omega) (by rw [Finset.card_pair hi01]; exact hn) hsame
  have hsup_le : joinLine (A i₀) (B i₀) ⊔ joinLine (A i₁) (B i₁) ≤
      simplexSubspan A {i₀, i₁} ⊔ simplexSubspan B {i₀, i₁} :=
    sup_le (joinLine_le_iff.mpr ⟨(le_sup_left : simplexSubspan A {i₀, i₁} ≤ _)
        (mem_simplexSubspan_of_mem A (by simp)),
      (le_sup_right : simplexSubspan B {i₀, i₁} ≤ _)
        (mem_simplexSubspan_of_mem B (by simp))⟩)
      (joinLine_le_iff.mpr ⟨(le_sup_left : simplexSubspan A {i₀, i₁} ≤ _)
        (mem_simplexSubspan_of_mem A (by simp)),
      (le_sup_right : simplexSubspan B {i₀, i₁} ≤ _)
        (mem_simplexSubspan_of_mem B (by simp))⟩)
  have h3 := finrank_simplexSubspan_sup_eq_of_edge_meets hA hB hdisj hmeets
    (s := {i₀, i₁}) (by rw [Finset.card_pair hi01]) (by rw [Finset.card_pair hi01]; exact hn)
  rw [Finset.card_pair hi01] at h3
  have hsup_rk : Module.finrank K (joinLine (A i₀) (B i₀) ⊔ joinLine (A i₁) (B i₁)).submodule ≤
      3 := (Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hsup_le)).trans
    (le_of_eq h3)
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq
    (joinLine (A i₀) (B i₀)) (joinLine (A i₁) (B i₁))
  rw [finrank_submodule_joinLine_eq_two_iff.mpr (hdisj.ne_point i₀ i₀),
    finrank_submodule_joinLine_eq_two_iff.mpr (hdisj.ne_point i₁ i₁)] at hgrass
  have hinf_lt :
      Module.finrank K (joinLine (A i₀) (B i₀) ⊓ joinLine (A i₁) (B i₁)).submodule < 2 := by
    by_contra hge
    have heq1 : joinLine (A i₀) (B i₀) ⊓ joinLine (A i₁) (B i₁) = joinLine (A i₀) (B i₀) := by
      apply Projectivization.Subspace.submodule.injective
      exact Submodule.eq_of_le_of_finrank_le
        (Projectivization.Subspace.submodule.monotone fun _ hp ↦ hp.1)
        (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (hdisj.ne_point i₀ i₀)]; omega)
    have heq2 : joinLine (A i₀) (B i₀) ⊓ joinLine (A i₁) (B i₁) = joinLine (A i₁) (B i₁) := by
      apply Projectivization.Subspace.submodule.injective
      exact Submodule.eq_of_le_of_finrank_le
        (Projectivization.Subspace.submodule.monotone fun _ hp ↦ hp.2)
        (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (hdisj.ne_point i₁ i₁)]; omega)
    exact hline_ne (heq1.symm.trans heq2)
  omega

/-- **Extended Converse Desargues Theorem** (`3 ≤ n`): two disjoint `n`-simplexes (`3 ≤ n`)
whose corresponding edges intersect in a point are in perspective from a unique vertex `V₀`. -/
theorem existsUnique_inPerspectiveFromPoint_of_edge_meets {n : ℕ} (hn : 3 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty) :
    ∃! V₀ : ℙ K V, InPerspectiveFromPoint A B V₀ := by
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
  have hrk := finrank_joinLine_persp_eq_one (by omega : 2 ≤ n) hA hB hdisj hmeets h01
  obtain ⟨V₀, hV₀⟩ := exists_mem_of_finrank_eq_one hrk
  have hpersp : InPerspectiveFromPoint A B V₀ := inPerspectiveFromPoint_iff.mpr fun k ↦ by
    by_cases hk0 : k = i₀
    · subst hk0; exact hV₀.1
    by_cases hk1 : k = i₁
    · subst hk1; exact hV₀.2
    obtain ⟨P₀₁, hP01A, hP01B⟩ := hmeets i₀ i₁ h01
    obtain ⟨P₀ₖ, hP0kA, hP0kB⟩ := hmeets i₀ k (Ne.symm hk0)
    obtain ⟨P₁ₖ, hP1kA, hP1kB⟩ := hmeets i₁ k (Ne.symm hk1)
    let s : Finset (Fin (n + 1)) := {i₀, i₁, k}
    have hscard : s.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, Ne.symm hk0]), Finset.card_pair (Ne.symm hk1)]
    have hinf_rk := finrank_simplexSubspan_inf_eq_of_edge_meets hA hB hdisj hmeets (s := s)
      (by omega) (by omega)
    rw [hscard] at hinf_rk
    let M := simplexSubspan A s ⊓ simplexSubspan B s
    have hMmem : ∀ {a b : Fin (n + 1)} {p : ℙ K V}, a ∈ s → b ∈ s →
        p ∈ joinLine (A a) (A b) → p ∈ joinLine (B a) (B b) → p ∈ M :=
      fun ha hb hpA hpB ↦
        ⟨(joinLine_le_iff.mpr ⟨mem_simplexSubspan_of_mem A ha,
          mem_simplexSubspan_of_mem A hb⟩) hpA,
        (joinLine_le_iff.mpr ⟨mem_simplexSubspan_of_mem B ha,
          mem_simplexSubspan_of_mem B hb⟩) hpB⟩
    have hP01M := hMmem (by simp [s]) (by simp [s]) hP01A hP01B
    have hP0kM := hMmem (by simp [s]) (by simp [s]) hP0kA hP0kB
    have hP1kM := hMmem (by simp [s]) (by simp [s]) hP1kA hP1kB
    have hMfin : Module.Finite K M.submodule :=
      Module.finite_of_finrank_eq_succ (show Module.finrank K M.submodule = 2 by
        change Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule = 2
        omega)
    have hcol : IsCollinear ({P₀₁, P₀ₖ, P₁ₖ} : Set (ℙ K V)) := by
      rw [Projectivization.isCollinear_iff_span]
      have hle : Projectivization.Subspace.span {P₀₁, P₀ₖ, P₁ₖ} ≤ M :=
        Projectivization.Subspace.span_le_subspace_iff.mpr (by
          rintro x (rfl | rfl | rfl) <;> assumption)
      have hsub_fin : Module.Finite K
          (Projectivization.Subspace.span {P₀₁, P₀ₖ, P₁ₖ}).submodule :=
        Module.Finite.of_injective _
          (Submodule.inclusion_injective (Projectivization.Subspace.submodule.monotone hle))
      have hMrk2 : Module.finrank K M.submodule ≤ 2 := by
        change Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule ≤ 2; omega
      exact ⟨hsub_fin, (Submodule.finrank_mono
        (Projectivization.Subspace.submodule.monotone hle)).trans hMrk2⟩
    obtain ⟨V', hV'0, hV'1, hV'k⟩ := exists_perspective_center_triangle hA hB hdisj.ne_point
      h01 (Ne.symm hk0) (Ne.symm hk1) hP01A hP01B hP0kA hP0kB hP1kA hP1kB hcol
    exact (eq_of_mem_of_finrank_eq_one hrk ⟨hV'0, hV'1⟩ hV₀) ▸ hV'k
  exact ⟨V₀, hpersp, fun V₁ hV₁ ↦
    eq_of_mem_of_finrank_eq_one hrk ⟨hV₁.mem_joinLine i₀, hV₁.mem_joinLine i₁⟩ hV₀⟩

/-- Existence statement of the extended converse Desargues theorem (`3 ≤ n`). -/
theorem exists_inPerspectiveFromPoint_of_edge_meets {n : ℕ} (hn : 3 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty) :
    ∃ V₀ : ℙ K V, InPerspectiveFromPoint A B V₀ :=
  let ⟨V₀, hV₀, _⟩ := existsUnique_inPerspectiveFromPoint_of_edge_meets hn hA hB hdisj hmeets
  ⟨V₀, hV₀⟩

/-- **Planar Converse Desargues Theorem (`n = 2`)**: two disjoint triangles in `ℙ K V`
(`finrank = 3`) whose three corresponding edge meets are collinear are in perspective from a
unique point `V₀`. -/
theorem existsUnique_inPerspectiveFromPoint_fin_three_of_isCollinear
    {A B : Fin 3 → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    {P₀₁ P₀₂ P₁₂ : ℙ K V}
    (hP01A : P₀₁ ∈ joinLine (A 0) (A 1)) (hP01B : P₀₁ ∈ joinLine (B 0) (B 1))
    (hP02A : P₀₂ ∈ joinLine (A 0) (A 2)) (hP02B : P₀₂ ∈ joinLine (B 0) (B 2))
    (hP12A : P₁₂ ∈ joinLine (A 1) (A 2)) (hP12B : P₁₂ ∈ joinLine (B 1) (B 2))
    (hcol : IsCollinear ({P₀₁, P₀₂, P₁₂} : Set (ℙ K V))) :
    ∃! V₀ : ℙ K V, InPerspectiveFromPoint A B V₀ := by
  have hmeets : ∀ i j : Fin 3, i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact ⟨P₀₁, hP01A, hP01B⟩
    · exact ⟨P₀₂, hP02A, hP02B⟩
    · exact ⟨P₀₁, by rwa [joinLine_comm], by rwa [joinLine_comm]⟩
    · exact ⟨P₁₂, hP12A, hP12B⟩
    · exact ⟨P₀₂, by rwa [joinLine_comm], by rwa [joinLine_comm]⟩
    · exact ⟨P₁₂, by rwa [joinLine_comm], by rwa [joinLine_comm]⟩
  have hrk := finrank_joinLine_persp_eq_one (by decide : 2 ≤ 2) hA hB hdisj hmeets
    (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨V₀, h0, h1, h2⟩ := exists_perspective_center_triangle hA hB hdisj.ne_point
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    hP01A hP01B hP02A hP02B hP12A hP12B hcol
  exact ⟨V₀, inPerspectiveFromPoint_iff.mpr fun i ↦ by fin_cases i <;> assumption,
    fun V₁ hV₁ ↦ eq_of_mem_of_finrank_eq_one hrk ⟨hV₁.mem_joinLine 0, hV₁.mem_joinLine 1⟩ ⟨h0, h1⟩⟩

/-- Enumeration of edge intersection points (`(n + 1).choose 2` distinct points) for two disjoint
simplexes in perspective from a point (`2 ≤ n`). -/
theorem edge_meets_finset_of_inPerspectiveFromPoint {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃ S : Finset (ℙ K V), S.card = (n + 1).choose 2 ∧
      ∀ P : ℙ K V, P ∈ S ↔
        ∃ i j : Fin (n + 1), i ≠ j ∧ P ∈ joinLine (A i) (A j) ∧ P ∈ joinLine (B i) (B j) := by
  classical
  have hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty :=
    fun i j hij ↦ hpersp.edge_inter_nonempty hA hB (fun k ↦ hdisj.ne_point k k) hij
  let pairs := Finset.powersetCard 2 (Finset.univ : Finset (Fin (n + 1)))
  have hex : ∀ u ∈ pairs, ∃ P : ℙ K V, P ∈ simplexSubspan A u ⊓ simplexSubspan B u := by
    intro u hu; rw [Finset.mem_powersetCard] at hu
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hu.2
    rw [simplexSubspan_pair, simplexSubspan_pair]; exact hmeets i j hij
  let f : Finset (Fin (n + 1)) → ℙ K V := fun u ↦
    if hu : ∃ P : ℙ K V, P ∈ simplexSubspan A u ⊓ simplexSubspan B u then
      Classical.choose hu
    else V₀
  have hf_mem : ∀ u (hu : u ∈ pairs), f u ∈ simplexSubspan A u ⊓ simplexSubspan B u := fun u hu ↦ by
    have hexu := hex u hu
    simp only [f]
    split_ifs
    exact Classical.choose_spec ‹_›
  have hf_inj : Set.InjOn f pairs := fun u hu v hv huv ↦ by
    have hmu := hf_mem u hu; have hmv := hf_mem v hv
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hu hv
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hu.2
    obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp hv.2
    rw [simplexSubspan_pair, simplexSubspan_pair] at hmu hmv
    by_contra hne
    exact edge_meet_ne_of_pair_ne hA hB hdisj.ne_point hij hrs hne hmu.1 hmu.2 hmv.1 hmv.2 huv
  refine ⟨pairs.image f, ?_, fun P ↦ ?_⟩
  · rw [Finset.card_image_of_injOn hf_inj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · rw [Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      have hm := hf_mem u hu; rw [Finset.mem_powersetCard] at hu
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hu.2
      rw [simplexSubspan_pair, simplexSubspan_pair] at hm
      exact ⟨i, j, hij, hm.1, hm.2⟩
    · rintro ⟨i, j, hij, hPA, hPB⟩
      have hu : ({i, j} : Finset (Fin (n + 1))) ∈ pairs :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
      refine ⟨{i, j}, hu, ?_⟩
      have hm := hf_mem {i, j} hu
      rw [simplexSubspan_pair, simplexSubspan_pair] at hm
      exact eq_of_mem_of_finrank_eq_one
        (finrank_joinLine_inf_eq_one_of_edge_meets hn hA hB hdisj hmeets hij) hm ⟨hPA, hPB⟩

/-- When `V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B`, no edge intersection point lies in `Set.range A`,
`Set.range B`, or equals `V₀`. -/
theorem edge_meets_disjoint_of_not_mem_range {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀)
    (hVA : V₀ ∉ Set.range A) (hVB : V₀ ∉ Set.range B)
    {i j : Fin (n + 1)} (hij : i ≠ j) {P : ℙ K V}
    (hPA : P ∈ joinLine (A i) (A j)) (hPB : P ∈ joinLine (B i) (B j)) :
    P ∉ Set.range A ∧ P ∉ Set.range B ∧ P ≠ V₀ := by
  have hmeets : ∀ a b : Fin (n + 1), a ≠ b →
      ((joinLine (A a) (A b) : Set (ℙ K V)) ∩ joinLine (B a) (B b)).Nonempty :=
    fun a b hab ↦ hpersp.edge_inter_nonempty hA hB (fun k ↦ hdisj.ne_point k k) hab
  have hline_ne : joinLine (A i) (A j) ≠ joinLine (B i) (B j) := fun heq ↦ by
    have hsame : simplexSubspan A {i, j} = simplexSubspan B {i, j} := by
      rw [simplexSubspan_pair, simplexSubspan_pair, heq]
    exact hA.simplexSubspan_ne_of_edge_meets hB hdisj hmeets
      (by rw [Finset.card_pair hij]; omega) (by rw [Finset.card_pair hij]; exact hn) hsame
  have not_in_first : ∀ {X Y : Fin (n + 1) → ℙ K V}, IsSimplex X → IsSimplex Y →
      (∀ a b, X a ≠ Y b) → InPerspectiveFromPoint X Y V₀ → V₀ ∉ Set.range Y →
      joinLine (X i) (X j) ≠ joinLine (Y i) (Y j) →
      P ∈ joinLine (X i) (X j) → P ∈ joinLine (Y i) (Y j) → P ∉ Set.range X := by
    intro X Y hX hY hXY hPXY hVY hneXY hPX hPY ⟨k, hPk⟩
    rw [← hPk] at hPX hPY
    have hk_mem : k ∈ ({i, j} : Finset _) := by
      rw [← hX.mem_simplexSubspan_self_iff, simplexSubspan_pair]; exact hPX
    have hV_edge : ∀ {a b : Fin (n + 1)}, a ≠ b → X a ∈ joinLine (Y a) (Y b) →
        joinLine (X a) (X b) = joinLine (Y a) (Y b) := fun {a b} hab hXa ↦ by
      have hVYab : V₀ ∈ joinLine (Y a) (Y b) :=
        (joinLine_eq_of_mem (hXY a a) (hY.injective.ne hab) hXa (mem_joinLine_left _ _)) ▸
          hPXY.mem_joinLine a
      have hXb_in : X b ∈ joinLine (Y a) (Y b) := by
        have hVb_ne : V₀ ≠ Y b := fun h ↦ hVY ⟨b, h.symm⟩
        have hline2 := joinLine_eq_of_mem hVb_ne.symm (hXY b b)
          (mem_joinLine_right _ _) (hPXY.mem_joinLine b)
        exact (joinLine_le_iff.mpr ⟨mem_joinLine_right _ _, hVYab⟩)
          (hline2 ▸ mem_joinLine_left _ _)
      exact joinLine_eq_of_mem (hX.injective.ne hab) (hY.injective.ne hab) hXa hXb_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
    rcases hk_mem with hki | hkj
    · rw [hki] at hPY; exact hneXY (hV_edge hij hPY)
    · rw [hkj] at hPY
      rw [joinLine_comm (X i) (X j)] at hneXY
      rw [joinLine_comm (Y i) (Y j)] at hneXY hPY
      exact hneXY (hV_edge hij.symm hPY)
  refine ⟨not_in_first hA hB hdisj.ne_point hpersp hVB hline_ne hPA hPB,
    not_in_first hB hA (fun a b h ↦ hdisj.ne_point b a h.symm)
      hpersp.symm hVA hline_ne.symm hPB hPA,
    ?_⟩
  rintro rfl
  have hBi : B i ∈ joinLine (A i) (A j) := by
    have hneAi : P ≠ A i := fun h ↦ hVA ⟨i, h.symm⟩
    have hline := joinLine_eq_of_mem hneAi.symm (hdisj.ne_point i i)
      (mem_joinLine_left _ _) (hpersp.mem_joinLine i)
    exact (joinLine_le_iff.mpr ⟨mem_joinLine_left _ _, hPA⟩) (hline ▸ mem_joinLine_right _ _)
  have hBj : B j ∈ joinLine (A i) (A j) := by
    have hneAj : P ≠ A j := fun h ↦ hVA ⟨j, h.symm⟩
    have hline := joinLine_eq_of_mem hneAj.symm (hdisj.ne_point j j)
      (mem_joinLine_left _ _) (hpersp.mem_joinLine j)
    exact (joinLine_le_iff.mpr ⟨mem_joinLine_right _ _, hPA⟩) (hline ▸ mem_joinLine_right _ _)
  exact hline_ne (joinLine_eq_of_mem (hB.injective.ne hij) (hA.injective.ne hij) hBi hBj).symm

private lemma hyperplane_edge_meets_of_mem_range {n : ℕ} (hn : 2 ≤ n)
    {X Y : Fin (n + 1) → ℙ K V} (hX : IsSimplex X) (hY : IsSimplex Y)
    (hdisj : DisjointSimplexes X Y) (k : Fin (n + 1)) (hpersp : InPerspectiveFromPoint X Y (Y k)) :
    ∃ H : Projectivization.Subspace K V,
      Module.finrank K (V ⧸ H.submodule) = 1 ∧
        ∀ i j : Fin (n + 1), i ≠ j → joinLine (X i) (X j) ⊓ joinLine (Y i) (Y j) ≤ H := by
  have hmeets : ∀ a b : Fin (n + 1), a ≠ b →
      ((joinLine (X a) (X b) : Set (ℙ K V)) ∩ joinLine (Y a) (Y b)).Nonempty :=
    fun a b hab ↦ hpersp.edge_inter_nonempty hX hY (fun m ↦ hdisj.ne_point m m) hab
  refine ⟨simplexFace X k, hX.finrank_quotient_simplexFace k, fun i j hij ↦ ?_⟩
  have hrk := finrank_joinLine_inf_eq_one_of_edge_meets hn hX hY hdisj hmeets hij
  by_cases hik : i = k
  · subst hik
    have hXj : X j ∈ joinLine (X i) (X j) ⊓ joinLine (Y i) (Y j) := by
      have heq := joinLine_eq_of_mem (hY.injective.ne hij) (hdisj.ne_point j j)
        (hpersp.mem_joinLine j) (mem_joinLine_right _ _)
      exact ⟨mem_joinLine_right _ _, heq ▸ mem_joinLine_left _ _⟩
    rw [← span_singleton_eq_of_finrank_eq_one hrk hXj,
      Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
    exact hX.mem_simplexFace_self_iff.mpr hij.symm
  · by_cases hjk : j = k
    · subst hjk
      have hXi : X i ∈ joinLine (X i) (X j) ⊓ joinLine (Y i) (Y j) := by
        have heq := joinLine_eq_of_mem (hY.injective.ne hij.symm) (hdisj.ne_point i i)
          (hpersp.mem_joinLine i) (mem_joinLine_right _ _)
        rw [joinLine_comm (Y i) (Y j)]
        exact ⟨mem_joinLine_left _ _, heq ▸ mem_joinLine_left _ _⟩
      rw [← span_singleton_eq_of_finrank_eq_one hrk hXi,
        Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
      exact hX.mem_simplexFace_self_iff.mpr hik
    · have hle : joinLine (X i) (X j) ⊓ joinLine (Y i) (Y j) ≤ joinLine (X i) (X j) :=
        fun _ hp ↦ hp.1
      refine hle.trans ?_
      rw [simplexFace_eq_simplexSubspan, ← simplexSubspan_pair, hX.simplexSubspan_le_iff]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨‹_›, Finset.mem_univ _⟩

private lemma exists_hyperplane_edge_meets_aux {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃ H : Projectivization.Subspace K V,
      Module.finrank K (V ⧸ H.submodule) = 1 ∧
        ∀ i j : Fin (n + 1), i ≠ j → joinLine (A i) (A j) ⊓ joinLine (B i) (B j) ≤ H := by
  have hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty :=
    fun i j hij ↦ hpersp.edge_inter_nonempty hA hB (fun k ↦ hdisj.ne_point k k) hij
  by_cases hVB : V₀ ∈ Set.range B
  · obtain ⟨k, rfl⟩ := hVB
    exact hyperplane_edge_meets_of_mem_range hn hA hB hdisj k hpersp
  by_cases hVA : V₀ ∈ Set.range A
  · obtain ⟨k, rfl⟩ := hVA
    obtain ⟨H, hHrk, hH⟩ :=
      hyperplane_edge_meets_of_mem_range hn hB hA hdisj.symm k hpersp.symm
    exact ⟨H, hHrk, fun i j hij ↦ by
      rw [show joinLine (A i) (A j) ⊓ joinLine (B i) (B j) =
        joinLine (B i) (B j) ⊓ joinLine (A i) (A j) by ext p; simp [and_comm]]
      exact hH i j hij⟩
  · have hdecomp : ∀ i : Fin (n + 1), ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
        V₀.rep = α • (A i).rep - β • (B i).rep := fun i ↦ by
      obtain ⟨α, β, h⟩ := mem_joinLine_decomp (hpersp.mem_joinLine i)
      refine ⟨α, -β, ?_, ?_, by rw [h, neg_smul, sub_neg_eq_add]⟩
      · intro ha0; rw [ha0, zero_smul, zero_add] at h
        have hEq : V₀ = B i := by
          rw [← V₀.mk_rep, ← (B i).mk_rep, Projectivization.mk_eq_mk_iff']
          exact ⟨β, h.symm⟩
        exact hVB ⟨i, hEq.symm⟩
      · intro hb0; have hb0' : β = 0 := neg_eq_zero.mp hb0
        rw [hb0', zero_smul, add_zero] at h
        have hEq : V₀ = A i := by
          rw [← V₀.mk_rep, ← (A i).mk_rep, Projectivization.mk_eq_mk_iff']
          exact ⟨α, h.symm⟩
        exact hVA ⟨i, hEq.symm⟩
    choose α β hα_ne hβ_ne hv_eq using hdecomp
    let a' : Fin (n + 1) → V := fun i ↦ α i • (A i).rep
    let b' : Fin (n + 1) → V := fun i ↦ β i • (B i).rep
    have ha'_li : LinearIndependent K a' := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hc' := Fintype.linearIndependent_iff.mp hA.linearIndependent_rep
        (fun j ↦ c j * α j) (by simpa [a', mul_smul] using hc) i
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero (hα_ne i) hc'
    have ha'_sp : ⊤ ≤ Submodule.span K (Set.range a') := by
      rw [← hA.span_rep_eq_top]
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      dsimp only
      rw [show (A i).rep = (α i)⁻¹ • a' i by simp [a', smul_smul, inv_mul_cancel₀ (hα_ne i)]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let ba' : Module.Basis (Fin (n + 1)) K V := Module.Basis.mk ha'_li ha'_sp
    let φ : V →ₗ[K] K :=
      { toFun := fun v ↦ ∑ k : Fin (n + 1), ba'.repr v k
        map_add' := fun x y ↦ by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [map_smul, Finset.mul_sum] }
    have hφ_basis : ∀ k : Fin (n + 1), φ (ba' k) = 1 := fun k ↦ by
      simp [φ, ba'.repr_self]
    let H : Projectivization.Subspace K V := (LinearMap.ker φ).projectivization
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨c • ba' ⟨0, by omega⟩, by rw [map_smul, hφ_basis, smul_eq_mul, mul_one]⟩
    have hq_rk : Module.finrank K (V ⧸ H.submodule) = 1 := by
      have heq : H.submodule = LinearMap.ker φ :=
        Projectivization.Subspace.submodule.apply_symm_apply _
      rw [heq, LinearEquiv.finrank_eq (φ.quotKerEquivOfSurjective hsurj), Module.finrank_self]
    refine ⟨H, hq_rk, fun i j hij ↦ ?_⟩
    have hrk := finrank_joinLine_inf_eq_one_of_edge_meets hn hA hB hdisj hmeets hij
    let p : V := a' i - a' j
    have hp_ne : p ≠ 0 := fun hp0 ↦ hij (ha'_li.injective (sub_eq_zero.mp hp0))
    have hp_eq_b : p = b' i - b' j := by
      have hi : a' i - b' i = V₀.rep := by simp [a', b', (hv_eq i).symm]
      have hj : a' j - b' j = V₀.rep := by simp [a', b', (hv_eq j).symm]
      exact sub_eq_sub_iff_sub_eq_sub.mpr (hi.trans hj.symm)
    let P := Projectivization.mk K p hp_ne
    have hPA : P ∈ joinLine (A i) (A j) :=
      mem_joinLine_of_smul_add hp_ne (α i) (-α j) (by simp [p, a', sub_eq_add_neg])
    have hPB : P ∈ joinLine (B i) (B j) :=
      mem_joinLine_of_smul_add hp_ne (β i) (-β j) (by simp [hp_eq_b, b', sub_eq_add_neg])
    have hPH : P ∈ H := by
      rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]
      have hba : ∀ k, ba' k = a' k := Module.Basis.mk_apply ha'_li ha'_sp
      rw [show p = ba' i - ba' j from by simp [p, hba], map_sub,
        hφ_basis i, hφ_basis j, sub_self]
    rw [← span_singleton_eq_of_finrank_eq_one hrk ⟨hPA, hPB⟩,
      Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
    exact hPH

/-- Hyperplane perspectivity for two disjoint `n`-simplexes (`2 ≤ n`) in perspective from a point
`V₀`. -/
theorem exists_inPerspectiveFromHyperplane_of_inPerspectiveFromPoint {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃ H : Projectivization.Subspace K V, InPerspectiveFromHyperplane A B H := by
  have hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty :=
    fun i j hij ↦ hpersp.edge_inter_nonempty hA hB (fun k ↦ hdisj.ne_point k k) hij
  obtain ⟨H, hHrk, hHedge⟩ := exists_hyperplane_edge_meets_aux hn hA hB hdisj hpersp
  refine ⟨H, inPerspectiveFromHyperplane_iff.mpr ⟨hHrk, fun s hs2 hsn ↦ ?_⟩⟩
  obtain ⟨hinf_rk, _, i₀, _, P, hP, hsp⟩ :=
    simplexSubspan_inf_eq_span_edge_meets hA hB hdisj hmeets hs2 hsn
  refine ⟨hinf_rk, ?_⟩
  rw [hsp, Projectivization.Subspace.span_le_subspace_iff]
  rintro _ ⟨j, rfl⟩
  exact hHedge i₀ j.1 (Finset.ne_of_mem_erase j.2).symm (hP j)

/-- Coupled four-part extended Desargues theorem (`2 ≤ n`): for two disjoint simplexes in
perspective from `V₀ ∉ Set.range A ∪ Set.range B`, one finite set `S` of `(n + 1).choose 2`
edge-meet points and one hyperplane `H` simultaneously witness: (a) `S` avoids `A`, `B`, and `V₀`;
(b) `InPerspectiveFromHyperplane A B H` and projective dimension `(s.card : ℤ) - 2` on
`2 ≤ s.card ≤ n`; (c) each pair of corresponding faces meets in a subspace of projective dimension
`n - 2` inside `H`; and (d) `(S : Set (ℙ K V)) ⊆ H`. -/
theorem two_simplexes_in_perspective_four_parts {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀)
    (hVA : V₀ ∉ Set.range A) (hVB : V₀ ∉ Set.range B) :
    ∃ (S : Finset (ℙ K V)) (H : Projectivization.Subspace K V),
      (S.card = (n + 1).choose 2 ∧
        (∀ P : ℙ K V, P ∈ S ↔
          ∃ i j : Fin (n + 1), i ≠ j ∧ P ∈ joinLine (A i) (A j) ∧ P ∈ joinLine (B i) (B j)) ∧
        (∀ P ∈ S, P ∉ Set.range A ∧ P ∉ Set.range B ∧ P ≠ V₀)) ∧
      (InPerspectiveFromHyperplane A B H ∧
        ∀ s : Finset (Fin (n + 1)), 2 ≤ s.card → s.card ≤ n →
          projDim (simplexSubspan A s ⊓ simplexSubspan B s) = (s.card : ℤ) - 2) ∧
      (∀ k : Fin (n + 1),
        projDim (simplexFace A k ⊓ simplexFace B k) = (n : ℤ) - 2 ∧
          simplexFace A k ⊓ simplexFace B k ≤ H) ∧
      (S : Set (ℙ K V)) ⊆ H := by
  obtain ⟨S, hScard, hSmem⟩ :=
    edge_meets_finset_of_inPerspectiveFromPoint hn hA hB hdisj hpersp
  obtain ⟨H, hH⟩ :=
    exists_inPerspectiveFromHyperplane_of_inPerspectiveFromPoint hn hA hB hdisj hpersp
  refine ⟨S, H, ⟨hScard, hSmem, fun P hP ↦ ?_⟩, ⟨hH, fun s hs2 hsn ↦ ?_⟩, fun k ↦ ?_,
    fun P hP ↦ ?_⟩
  · obtain ⟨i, j, hij, hPA, hPB⟩ := (hSmem P).mp hP
    exact edge_meets_disjoint_of_not_mem_range hn hA hB hdisj hpersp hVA hVB hij hPA hPB
  · have hrk := (hH.subspan_inter hs2 hsn).1
    rw [projDim_def, hrk]; omega
  · have hrk := (hH.subspan_inter (s := Finset.univ.erase k)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)).1
    rw [← simplexFace_eq_simplexSubspan, ← simplexFace_eq_simplexSubspan,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hrk
    refine ⟨?_, hH.face_inter_le hn k⟩
    rw [projDim_def, hrk]; omega
  · obtain ⟨i, j, hij, hPA, hPB⟩ := (hSmem P).mp hP
    have hle := (hH.subspan_inter (s := {i, j}) (by rw [Finset.card_pair hij])
      (by rw [Finset.card_pair hij]; exact hn)).2
    rw [simplexSubspan_pair, simplexSubspan_pair] at hle
    exact hle ⟨hPA, hPB⟩

/-- Strong converse of the four-part extended Desargues theorem (`3 ≤ n`): two disjoint
`n`-simplexes whose corresponding edges intersect are in perspective from a unique vertex `V₀`
and simultaneously admit a finite edge-meet set `S` and hyperplane `H` satisfying parts (b), (c),
and (d), as well as vertex/center disjointness (a) whenever `V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B`.
-/
theorem exists_inPerspectiveFromPoint_and_hyperplane_of_edge_meets {n : ℕ} (hn : 3 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B)
    (hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty) :
    ∃ (V₀ : ℙ K V) (S : Finset (ℙ K V)) (H : Projectivization.Subspace K V),
      InPerspectiveFromPoint A B V₀ ∧
      (S.card = (n + 1).choose 2 ∧
        (∀ P : ℙ K V, P ∈ S ↔
          ∃ i j : Fin (n + 1), i ≠ j ∧ P ∈ joinLine (A i) (A j) ∧ P ∈ joinLine (B i) (B j)) ∧
        (V₀ ∉ Set.range A ∧ V₀ ∉ Set.range B →
          ∀ P ∈ S, P ∉ Set.range A ∧ P ∉ Set.range B ∧ P ≠ V₀)) ∧
      (InPerspectiveFromHyperplane A B H ∧
        ∀ s : Finset (Fin (n + 1)), 2 ≤ s.card → s.card ≤ n →
          projDim (simplexSubspan A s ⊓ simplexSubspan B s) = (s.card : ℤ) - 2) ∧
      (∀ k : Fin (n + 1),
        projDim (simplexFace A k ⊓ simplexFace B k) = (n : ℤ) - 2 ∧
          simplexFace A k ⊓ simplexFace B k ≤ H) ∧
      (S : Set (ℙ K V)) ⊆ H := by
  obtain ⟨V₀, hpersp⟩ := exists_inPerspectiveFromPoint_of_edge_meets hn hA hB hdisj hmeets
  obtain ⟨S, hScard, hSmem⟩ :=
    edge_meets_finset_of_inPerspectiveFromPoint (by omega : 2 ≤ n) hA hB hdisj hpersp
  obtain ⟨H, hH⟩ :=
    exists_inPerspectiveFromHyperplane_of_inPerspectiveFromPoint (by omega : 2 ≤ n)
      hA hB hdisj hpersp
  refine ⟨V₀, S, H, hpersp, ⟨hScard, hSmem, fun ⟨hVA, hVB⟩ P hP ↦ ?_⟩,
    ⟨hH, fun s hs2 hsn ↦ ?_⟩, fun k ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨i, j, hij, hPA, hPB⟩ := (hSmem P).mp hP
    exact edge_meets_disjoint_of_not_mem_range (by omega : 2 ≤ n)
      hA hB hdisj hpersp hVA hVB hij hPA hPB
  · have hrk := (hH.subspan_inter hs2 hsn).1
    rw [projDim_def, hrk]; omega
  · have hrk := (hH.subspan_inter (s := Finset.univ.erase k)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)).1
    rw [← simplexFace_eq_simplexSubspan, ← simplexFace_eq_simplexSubspan,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hrk
    refine ⟨?_, hH.face_inter_le (by omega) k⟩
    rw [projDim_def, hrk]; omega
  · obtain ⟨i, j, hij, hPA, hPB⟩ := (hSmem P).mp hP
    have hle := (hH.subspan_inter (s := {i, j}) (by rw [Finset.card_pair hij])
      (by rw [Finset.card_pair hij]; omega)).2
    rw [simplexSubspan_pair, simplexSubspan_pair] at hle
    exact hle ⟨hPA, hPB⟩

/-- Hyperplane-to-point perspectivity: two disjoint `n`-simplexes (`2 ≤ n`) in perspective from a
hyperplane `H` are in perspective from a point `V₀`. -/
theorem exists_inPerspectiveFromPoint_of_inPerspectiveFromHyperplane {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {H : Projectivization.Subspace K V}
    (hpersp : InPerspectiveFromHyperplane A B H) :
    ∃ V₀ : ℙ K V, InPerspectiveFromPoint A B V₀ := by
  have hmeets : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty := fun i j hij ↦ by
    have hrk := (hpersp.subspan_inter (by rw [Finset.card_pair hij])
      (by rw [Finset.card_pair hij]; exact hn)).1
    rw [simplexSubspan_pair, simplexSubspan_pair, Finset.card_pair hij] at hrk
    exact exists_mem_of_finrank_eq_one (by simpa using hrk)
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨P₀₁, h01⟩ := hmeets 0 1 (by decide)
    obtain ⟨P₀₂, h02⟩ := hmeets 0 2 (by decide)
    obtain ⟨P₁₂, h12⟩ := hmeets 1 2 (by decide)
    have hle01 : joinLine (A 0) (A 1) ⊓ joinLine (B 0) (B 1) ≤ H := by
      simpa [simplexSubspan_pair] using (hpersp.subspan_inter (s := {0, 1})
        (by decide) (by decide)).2
    have hle02 : joinLine (A 0) (A 2) ⊓ joinLine (B 0) (B 2) ≤ H := by
      simpa [simplexSubspan_pair] using (hpersp.subspan_inter (s := {0, 2})
        (by decide) (by decide)).2
    have hle12 : joinLine (A 1) (A 2) ⊓ joinLine (B 1) (B 2) ≤ H := by
      simpa [simplexSubspan_pair] using (hpersp.subspan_inter (s := {1, 2})
        (by decide) (by decide)).2
    have := hA.finiteDimensional
    have hHrk : Module.finrank K H.submodule = 2 := by
      have hq := H.submodule.finrank_quotient_add_finrank
      rw [hpersp.finrank_quotient, hA.finrank_eq] at hq; omega
    have hcol : IsCollinear ({P₀₁, P₀₂, P₁₂} : Set (ℙ K V)) := by
      refine ⟨H, inferInstance, le_of_eq hHrk, ?_⟩
      rintro x (rfl | rfl | rfl)
      · exact hle01 h01
      · exact hle02 h02
      · exact hle12 h12
    obtain ⟨V₀, hV₀, _⟩ := existsUnique_inPerspectiveFromPoint_fin_three_of_isCollinear hA hB hdisj
      h01.1 h01.2 h02.1 h02.2 h12.1 h12.2 hcol
    exact ⟨V₀, hV₀⟩
  · exact exists_inPerspectiveFromPoint_of_edge_meets hn3 hA hB hdisj hmeets

end ExtendedDesargues

end Papers.arxiv_2302_03243
