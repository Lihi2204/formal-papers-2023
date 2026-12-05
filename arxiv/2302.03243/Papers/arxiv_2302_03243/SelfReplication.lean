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

public import Papers.arxiv_2302_03243.SemiSimplexes
public import Papers.arxiv_2302_03243.ConfigSymmetry

import Mathlib.Tactic

/-!
# Self-Replication of Arc Section Configurations

Formalization of the self-replication partition and recursive theorem of Section 10 of Aiden A.
Bruen, *"The Extension of the Desargues
Theorem, the Converse, Symmetry and Enumeration"* (`arXiv:2302.03243v1`), building on
`Papers.arxiv_2302_03243.SemiSimplexes` and `Papers.arxiv_2302_03243.ConfigSymmetry` under
standard Lean axioms.

## Main declarations

* `choose_two_semiSimplex_partition_card`: the self-replication counting identity
  `(n + 1).choose 2 = 2 * (n - 1) + 1 + (n - 1).choose 2`.
* `twoSimplexes_arc_self_replication_part_a`, `twoSimplexes_arc_self_replication_part_b`,
  `twoSimplexes_arc_self_replication_part_c`, `twoSimplexes_arc_self_replication`: recursive
  decomposition of `X_n = configPointSet H Γ` into perspective simplexes `A, B` in `Σ_n` and edge
  meets `Y_n = edgeMeetSet H Γ` in `Σ_{n-1}`, then into perspective `(n - 1)`-semi-simplexes `C, D`
  in `Σ_{n-1}` and edge meets `Z_n` in `Σ_{n-3}`, and inside `Z_n` into perspective
  `(n - 3)`-semi-simplexes `E, F` from `(4, 5)`.
* `exists_section_Z_finrank_eq_two_of_n_eq_four`: explicit `ℚ` witness at `n = 4` (reusing
  `exists_seven_arc_disjoint_hyperplane_rat`) confirming that `Z_4` has `3` collinear points
  spanning a projective line `Σ_1` (`finrank = 2`, `projDim = 1`).

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 10, Equation (10.1) (line 1314): `choose_two_semiSimplex_partition_card`.
* Section 10, Theorem 10.2:
  `twoSimplexes_arc_self_replication_part_a`, `twoSimplexes_arc_self_replication_part_b`,
  `twoSimplexes_arc_self_replication_part_c`, `twoSimplexes_arc_self_replication`.

## Formalization Notes

In Theorem 10.2(c) and its proof (lines
1280 and 1308), the subspace spanned by the `(n - 1).choose 2` edge intersections `Z_n` of `C, D`
(sectioning the `(n - 1)`-point arc subset `{5, ..., n + 3}` in 1-based indexing by `H`) has
vector `finrank = n - 2` and projective dimension `n - 3` (`Σ_{n-3}`), rather than `Σ_{n-2}`, with
`E, F` having `n - 3` points each (`SemiSimplex K₂ (n - 3)`). At `n = 4`, `Z_4` consists of `3`
collinear points on a line `Σ_1` (`exists_section_Z_finrank_eq_two_of_n_eq_four`); see
`README.md#formalization-notes` (Erratum #4).
-/

public section

open scoped LinearAlgebra.Projectivization
open Projectivization hiding Subspace

namespace Papers.arxiv_2302_03243

open ArcSectionInternal

section Helpers

private lemma subspace_inf_le_right {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Projectivization.Subspace F V) : A ⊓ B ≤ B := by
  rw [← Projectivization.Subspace.submodule.le_iff_le, Projectivization.Subspace.submodule_inf]
  exact inf_le_right

private lemma subspace_eq_of_le_of_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L M : Projectivization.Subspace F V} [Module.Finite F M.submodule]
    (hLM : L ≤ M) (hdim : Module.finrank F L.submodule = Module.finrank F M.submodule) : L = M :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hLM) hdim)

private lemma sub_two_lt {x n : ℕ} (hx : x < n + 3) : x - 2 < n + 1 := by omega

private lemma sub_two_add_two {x : ℕ} (hx : 2 ≤ x) : x - 2 + 2 = x := by omega

private lemma add_two_eq_add_two_iff {a b : ℕ} : a + 2 = b + 2 ↔ a = b := by omega

private lemma card_insert_erase_eq {α : Type*} [DecidableEq α] {S : Finset α} {x₀ x : α}
    (hx₀ : x₀ ∉ S) (hx : x ∈ S) {n : ℕ} (hS : S.card = n + 1) :
    (insert x₀ (S.erase x)).card = n + 1 := by
  rw [Finset.card_insert_of_notMem (fun h ↦ hx₀ (Finset.erase_subset _ _ h)),
    Finset.card_erase_of_mem hx, hS]
  rfl

end Helpers

/-! ### Self-Replication Theorem and Concrete `ℚ` Witness at `n = 4` -/

section SelfReplication

/-- Combinatorial identity for semi-simplex self-replication:
`(n + 1).choose 2 = 2 * (n - 1) + 1 + (n - 1).choose 2` for `1 ≤ n`. -/
theorem choose_two_semiSimplex_partition_card (n : ℕ) (hn : 1 ≤ n) :
    (n + 1).choose 2 = 2 * (n - 1) + 1 + (n - 1).choose 2 := by
  rcases n with _ | _ | m
  · omega
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ (m + 2) 1, Nat.choose_succ_succ (m + 1) 1,
      Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- Self-replication part (a) (`2 ≤ n`): inside `H` (`Σ_n`), `X_n = configPointSet H Γ` partitions
into two perspective `n`-simplexes `A = {(0, k) | 2 ≤ k}`, `B = {(1, k) | 2 ≤ k}` (`IsSimplex`
when lifted to `H`, `SemiSimplex H (n + 1)`), the vertex `(0, 1)`, and the `(n + 1).choose 2`
edge intersections `Y_n = edgeMeetSet H Γ`, which span a hyperplane `K₁` of `H` (`finrank = n`,
`projDim K₁ = n - 1`). -/
theorem twoSimplexes_arc_self_replication_part_a {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 2 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ k, Γ k ∉ H) :
    let A : Fin (n + 1) → ℙ F V :=
      fun k ↦ hyperplaneSectionPoint H (Γ 0) (Γ ⟨k.1 + 2, by omega⟩)
    let B : Fin (n + 1) → ℙ F V :=
      fun k ↦ hyperplaneSectionPoint H (Γ 1) (Γ ⟨k.1 + 2, by omega⟩)
    let V₀ := hyperplaneSectionPoint H (Γ 0) (Γ 1)
    let K₁ := Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))
    SemiSimplex H (n + 1) A ∧ SemiSimplex H (n + 1) B ∧
      Projectivization.Subspace.span (Set.range A) = H ∧
      Projectivization.Subspace.span (Set.range B) = H ∧
      (∀ a b, A a ≠ B b) ∧
      (∀ a b, Projectivization.Subspace.span (A '' {j | j ≠ a}) ≠
        Projectivization.Subspace.span (B '' {j | j ≠ b})) ∧
      InPerspectiveFromPoint A B V₀ ∧
      (∀ k, A k ∈ configPointSet H Γ) ∧ (∀ k, B k ∈ configPointSet H Γ) ∧
      V₀ ∈ configPointSet H Γ ∧
      (edgeMeetSet H Γ : Set (ℙ F V)) ⊆ configPointSet H Γ ∧
      (edgeMeetSet H Γ).card = (n + 1).choose 2 ∧
      K₁ ≤ H ∧ Module.finrank F K₁.submodule = n ∧ projDim K₁ = (n : ℤ) - 1 ∧
      (∀ a b : Fin (n + 1), a ≠ b →
        hyperplaneSectionPoint H (Γ ⟨a.1 + 2, by omega⟩) (Γ ⟨b.1 + 2, by omega⟩) ∈
          (edgeMeetSet H Γ : Set (ℙ F V)) ∩ (joinLine (A a) (A b) ⊓ joinLine (B a) (B b))) ∧
      (configPointSet H Γ : Set (ℙ F V)) =
        Set.range A ∪ Set.range B ∪ {V₀} ∪ (edgeMeetSet H Γ : Set (ℙ F V)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_le : n ≤ n + 1 := Nat.le_succ n
  have h2n1 : 2 ≤ n + 1 := by omega
  have h1lt : 1 < n + 3 := by omega
  have h1v : (1 : Fin (n + 3)).1 = 1 := Nat.mod_eq_of_lt h1lt
  dsimp only
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  have h01 : (0 : Fin (n + 3)) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [Fin.val_zero, h1v] at hv; exact Nat.zero_ne_one hv
  have h0k : ∀ k : Fin (n + 1), (0 : Fin (n + 3)) ≠ ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩ :=
    fun k h ↦ absurd (congrArg Fin.val h) (by simp)
  have h1k : ∀ k : Fin (n + 1), (1 : Fin (n + 3)) ≠ ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩ :=
    fun k h ↦ by
      have hv : 1 = k.1 + 2 := h1v.symm.trans (congrArg Fin.val h)
      exact Nat.succ_ne_zero k.1 (Nat.succ.inj hv).symm
  let A : Fin (n + 1) → ℙ F V :=
    fun k ↦ hyperplaneSectionPoint H (Γ 0) (Γ ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩)
  let B : Fin (n + 1) → ℙ F V :=
    fun k ↦ hyperplaneSectionPoint H (Γ 1) (Γ ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩)
  let V₀ := hyperplaneSectionPoint H (Γ 0) (Γ 1)
  let SY : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 2 ≤ k.1)
  have h0SY : (0 : Fin (n + 3)) ∉ SY := fun h ↦ by
    have := (Finset.mem_filter.mp h).2; simp at this
  have h1SY : (1 : Fin (n + 3)) ∉ SY := fun h ↦ by
    have h2 := (Finset.mem_filter.mp h).2; simp only [h1v] at h2; exact absurd h2 (by decide)
  have hSY_card : SY.card = n + 1 := by
    rw [← Fintype.card_coe]
    let f : SY → Fin (n + 1) := fun k ↦ ⟨k.1.1 - 2, sub_two_lt k.1.isLt⟩
    let g : Fin (n + 1) → SY := fun b ↦
      ⟨⟨b.1 + 2, Nat.add_lt_add_right b.isLt 2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 b.1⟩⟩
    exact (Fintype.card_congr ⟨f, g,
      fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp k.2).2)),
      fun b ↦ Fin.ext (by simp [f, g])⟩).trans (Fintype.card_fin (n + 1))
  have hS0Y : (insert (0 : Fin (n + 3)) SY).card = n + 2 := by
    rw [Finset.card_insert_of_notMem h0SY, hSY_card]
  have hS1Y : (insert (1 : Fin (n + 3)) SY).card = n + 2 := by
    rw [Finset.card_insert_of_notMem h1SY, hSY_card]
  have hsecA := section_subset_finrank (t := n + 1) (Nat.le_add_left 1 n) le_rfl hH hΓ hΓH hS0Y
  have hsecB := section_subset_finrank (t := n + 1) (Nat.le_add_left 1 n) le_rfl hH hΓ hΓH hS1Y
  have hsecY := section_subset_finrank (t := n) hn1 hn_le hH hΓ hΓH hSY_card
  let eA : Fin (n + 1) ≃ {j : Fin (n + 3) // j ∈ insert 0 SY ∧ j ≠ 0} :=
    ⟨fun k ↦ ⟨⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩, Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 k.1⟩), (h0k k).symm⟩,
     fun r ↦ ⟨r.1.1 - 2, sub_two_lt r.1.isLt⟩,
     fun k ↦ Fin.ext (by simp),
     fun ⟨x, hx, hx0⟩ ↦ Subtype.ext (Fin.ext (by
       rcases Finset.mem_insert.mp hx with rfl | hxY
       · exact absurd rfl hx0
       · exact sub_two_add_two (Finset.mem_filter.mp hxY).2))⟩
  let eB : Fin (n + 1) ≃ {j : Fin (n + 3) // j ∈ insert 1 SY ∧ j ≠ 1} :=
    ⟨fun k ↦ ⟨⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩, Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 k.1⟩), (h1k k).symm⟩,
     fun r ↦ ⟨r.1.1 - 2, sub_two_lt r.1.isLt⟩,
     fun k ↦ Fin.ext (by simp),
     fun ⟨x, hx, hx1⟩ ↦ Subtype.ext (Fin.ext (by
       rcases Finset.mem_insert.mp hx with rfl | hxY
       · exact absurd rfl hx1
       · exact sub_two_add_two (Finset.mem_filter.mp hxY).2))⟩
  have hA_ind : Independent A := (hsecA.2.2.2.2 0 (Finset.mem_insert_self _ _)).2.comp_injective
    eA.injective
  have hB_ind : Independent B := (hsecB.2.2.2.2 1 (Finset.mem_insert_self _ _)).2.comp_injective
    eB.injective
  have hA_mem : ∀ k, A k ∈ H := fun k ↦
    hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne (h0k k)) (hΓH 0)
  have hB_mem : ∀ k, B k ∈ H := fun k ↦
    hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne (h1k k)) (hΓH 1)
  have hA_semi : SemiSimplex H (n + 1) A := semiSimplex_iff.mpr ⟨hA_mem, hA_ind⟩
  have hB_semi : SemiSimplex H (n + 1) B := semiSimplex_iff.mpr ⟨hB_mem, hB_ind⟩
  have hA_span : Projectivization.Subspace.span (Set.range A) = H :=
    subspace_eq_of_le_of_finrank_eq (semiSimplex_finrank hA_semi).1
      (by rw [(semiSimplex_finrank hA_semi).2.1, hH.finrank_submodule])
  have hB_span : Projectivization.Subspace.span (Set.range B) = H :=
    subspace_eq_of_le_of_finrank_eq (semiSimplex_finrank hB_semi).1
      (by rw [(semiSimplex_finrank hB_semi).2.1, hH.finrank_submodule])
  have hneq : ∀ {i j k l : Fin (n + 3)}, i ≠ j → k ≠ l → ({i, j} : Finset _) ≠ {k, l} →
      hyperplaneSectionPoint H (Γ i) (Γ j) ≠ hyperplaneSectionPoint H (Γ k) (Γ l) := by
    intro i j k l hij hkl hne heq
    exact hne ((hyperplaneSectionPoint_arc_eq_iff hn hH hΓ hΓH hij hkl).mp heq)
  have hAB_disj : ∀ a b, A a ≠ B b := fun a b ↦ hneq (h0k a) (h1k b) (fun h ↦ by
    have h0 : (0 : Fin (n + 3)) ∈ ({1, ⟨b.1 + 2, Nat.add_lt_add_right b.isLt 2⟩} : Finset _) := by
      rw [← h]; simp
    rcases Finset.mem_insert.mp h0 with h | h
    · exact h01 h
    · have hv : 0 = b.1 + 2 := congrArg Fin.val (Finset.mem_singleton.mp h)
      exact Nat.succ_ne_zero (b.1 + 1) hv.symm)
  have h_no_face : ∀ a b, Projectivization.Subspace.span (A '' {j | j ≠ a}) ≠
      Projectivization.Subspace.span (B '' {j | j ≠ b}) := fun a b heq ↦ by
    let Sa : Finset (Fin (n + 3)) :=
      insert 0 (SY.erase ⟨a.1 + 2, Nat.add_lt_add_right a.isLt 2⟩)
    let Sb : Finset (Fin (n + 3)) :=
      insert 1 (SY.erase ⟨b.1 + 2, Nat.add_lt_add_right b.isLt 2⟩)
    have ha_SY : (⟨a.1 + 2, Nat.add_lt_add_right a.isLt 2⟩ : Fin (n + 3)) ∈ SY :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 a.1⟩
    have hb_SY : (⟨b.1 + 2, Nat.add_lt_add_right b.isLt 2⟩ : Fin (n + 3)) ∈ SY :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 b.1⟩
    have hSa_card : Sa.card = n + 1 := card_insert_erase_eq h0SY ha_SY hSY_card
    have hSb_card : Sb.card = n + 1 := card_insert_erase_eq h1SY hb_SY hSY_card
    have hsecA' := section_subset_finrank (t := n) hn1 hn_le hH hΓ hΓH hSa_card
    have hsecB' := section_subset_finrank (t := n) hn1 hn_le hH hΓ hΓH hSb_card
    have hspA : Projectivization.Subspace.span (A '' {j | j ≠ a}) =
        Projectivization.Subspace.span (Γ '' (Sa : Set (Fin (n + 3)))) ⊓ H := by
      rw [(hsecA'.2.2.2.2 0 (Finset.mem_insert_self _ _)).1]; congr 1; ext p; constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨⟨j.1 + 2, Nat.add_lt_add_right j.isLt 2⟩,
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ hj (Fin.ext (add_two_eq_add_two_iff.mp (congrArg Fin.val h))),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 j.1⟩⟩),
          (h0k j).symm⟩, rfl⟩
      · rintro ⟨⟨x, hx, hx0⟩, rfl⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact absurd rfl hx0
        · obtain ⟨hxa, hxY⟩ := Finset.mem_erase.mp hx'
          have hx2 : 2 ≤ x.1 := (Finset.mem_filter.mp hxY).2
          refine ⟨⟨x.1 - 2, sub_two_lt x.isLt⟩, fun h ↦ hxa (Fin.ext ?_), ?_⟩
          · change x.1 = a.1 + 2; rw [← congrArg Fin.val h, sub_two_add_two hx2]
          · exact congrArg (fun z ↦ hyperplaneSectionPoint H (Γ 0) (Γ z))
              (Fin.ext (sub_two_add_two hx2))
    have hspB : Projectivization.Subspace.span (B '' {j | j ≠ b}) =
        Projectivization.Subspace.span (Γ '' (Sb : Set (Fin (n + 3)))) ⊓ H := by
      rw [(hsecB'.2.2.2.2 1 (Finset.mem_insert_self _ _)).1]; congr 1; ext p; constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨⟨j.1 + 2, Nat.add_lt_add_right j.isLt 2⟩,
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ hj (Fin.ext (add_two_eq_add_two_iff.mp (congrArg Fin.val h))),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 2 j.1⟩⟩),
          (h1k j).symm⟩, rfl⟩
      · rintro ⟨⟨x, hx, hx1⟩, rfl⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact absurd rfl hx1
        · obtain ⟨hxb, hxY⟩ := Finset.mem_erase.mp hx'
          have hx2 : 2 ≤ x.1 := (Finset.mem_filter.mp hxY).2
          refine ⟨⟨x.1 - 2, sub_two_lt x.isLt⟩, fun h ↦ hxb (Fin.ext ?_), ?_⟩
          · change x.1 = b.1 + 2; rw [← congrArg Fin.val h, sub_two_add_two hx2]
          · exact congrArg (fun z ↦ hyperplaneSectionPoint H (Γ 1) (Γ z))
              (Fin.ext (sub_two_add_two hx2))
    have hSab := section_subspace_injOn hn (k := n + 1) h2n1 le_rfl hH hΓ hΓH
      hSa_card hSb_card (hspA.symm.trans (heq.trans hspB))
    have h0Sb : (0 : Fin (n + 3)) ∈ Sb := hSab ▸ Finset.mem_insert_self 0 _
    rcases Finset.mem_insert.mp h0Sb with h01' | h0Y
    · exact h01 h01'
    · exact h0SY (Finset.erase_subset _ _ h0Y)
  obtain ⟨_, v, _, _, _, _, _, hvdiff⟩ := exists_normalized_arc_lift hH hΓ hΓH
  have hpersp : InPerspectiveFromPoint A B V₀ := inPerspectiveFromPoint_iff.mpr fun k ↦ by
    dsimp only [A, B, V₀]
    rw [← (hvdiff h01).choose_spec, ← (hvdiff (h0k k)).choose_spec, ← (hvdiff (h1k k)).choose_spec]
    exact mk_diff_mem_joinLine (Or.inl (by abel))
  have hY_span : Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V)) =
      Projectivization.Subspace.span (Γ '' (SY : Set (Fin (n + 3)))) ⊓ H := by
    rw [edgeMeetSet_def, Finset.coe_image, hsecY.2.2.2.1]; congr 1; ext p; constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsY, i, j, hij, rfl⟩ := by
        rw [Finset.mem_coe, edgeMeetPairs_def, Finset.mem_powersetCard, Finset.card_eq_two] at hs
        exact hs
      exact ⟨i, hsY (by simp), j, hsY (by simp), hij,
        pairSectionPoint_pair hHq hΓ.injective hΓH hij⟩
    · rintro ⟨i, hi, j, hj, hij, rfl⟩
      exact ⟨{i, j}, Finset.mem_coe.mpr (edgeMeetPairs_def n ▸ Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩,
            Finset.card_pair hij⟩), pairSectionPoint_pair hHq hΓ.injective hΓH hij⟩
  have hK₁_fr : Module.finrank F
      (Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))).submodule = n := by
    rw [hY_span]; exact hsecY.2.2.1
  have hY_sub_X : (edgeMeetSet H Γ : Set (ℙ F V)) ⊆ configPointSet H Γ := fun p hp ↦ by
    rw [Finset.mem_coe, edgeMeetSet_def, Finset.mem_image] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    rw [Finset.mem_coe, configPointSet_def, Finset.mem_image]
    exact ⟨s, mem_pairFinset_iff.mpr (Finset.mem_powersetCard.mp (edgeMeetPairs_def n ▸ hs)).2, rfl⟩
  refine ⟨hA_semi, hB_semi, hA_span, hB_span, hAB_disj, h_no_face, hpersp,
    fun k ↦ (mem_configPointSet_iff hHq hΓ.injective hΓH).mpr
      ⟨0, ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩, h0k k, rfl⟩,
    fun k ↦ (mem_configPointSet_iff hHq hΓ.injective hΓH).mpr
      ⟨1, ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩, h1k k, rfl⟩,
    (mem_configPointSet_iff hHq hΓ.injective hΓH).mpr ⟨0, 1, h01, rfl⟩,
    hY_sub_X, card_edgeMeetSet hn hH hΓ hΓH, hY_span ▸ subspace_inf_le_right _ _, hK₁_fr,
    by rw [projDim_def, hK₁_fr], fun a b hab ↦ ?_, ?_⟩
  · have hab' : (⟨a.1 + 2, Nat.add_lt_add_right a.isLt 2⟩ : Fin (n + 3)) ≠
        ⟨b.1 + 2, Nat.add_lt_add_right b.isLt 2⟩ := fun h ↦
      hab (Fin.ext (add_two_eq_add_two_iff.mp (congrArg Fin.val h)))
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.mem_coe, edgeMeetSet_def, Finset.mem_image]
      exact ⟨{⟨a.1 + 2, Nat.add_lt_add_right a.isLt 2⟩,
          ⟨b.1 + 2, Nat.add_lt_add_right b.isLt 2⟩},
        edgeMeetPairs_def n ▸ Finset.mem_powersetCard.mpr
          ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact Nat.le_add_left 2 a.1
            · rw [Finset.mem_singleton.mp hx]; exact Nat.le_add_left 2 b.1⟩,
            Finset.card_pair hab'⟩,
        pairSectionPoint_pair hHq hΓ.injective hΓH hab'⟩
    · rw [← (hvdiff hab').choose_spec, ← (hvdiff (h0k a)).choose_spec,
        ← (hvdiff (h0k b)).choose_spec]
      exact mk_diff_mem_joinLine (Or.inr (by abel))
    · rw [← (hvdiff hab').choose_spec, ← (hvdiff (h1k a)).choose_spec,
        ← (hvdiff (h1k b)).choose_spec]
      exact mk_diff_mem_joinLine (Or.inr (by abel))
  · ext p; constructor
    · intro hp
      obtain ⟨x, y, hxy, rfl⟩ := (mem_configPointSet_iff hHq hΓ.injective hΓH).mp
        (Finset.mem_coe.mp hp)
      by_cases hx : x.1 < 2 <;> by_cases hy : y.1 < 2
      · interval_cases hx1 : x.1 <;> interval_cases hy1 : y.1
        · exact absurd (Fin.ext (hx1.trans hy1.symm)) hxy
        · left; right; rw [Set.mem_singleton_iff, show x = 0 from Fin.ext hx1,
            show y = 1 from Fin.ext (hy1.trans h1v.symm)]
        · left; right; rw [Set.mem_singleton_iff, show x = 1 from Fin.ext (hx1.trans h1v.symm),
            show y = 0 from Fin.ext hy1]
          exact hyperplaneSectionPoint_comm hHq (hΓ.injective.ne h01.symm) (hΓH 1) (hΓH 0)
        · exact absurd (Fin.ext (hx1.trans hy1.symm)) hxy
      · have hy2 : 2 ≤ y.1 := Nat.not_lt.mp hy
        interval_cases hx1 : x.1
        · left; left; left; refine ⟨⟨y.1 - 2, sub_two_lt y.isLt⟩, ?_⟩
          exact congrArg₂ (fun u v ↦ hyperplaneSectionPoint H (Γ u) (Γ v))
            (Fin.ext hx1.symm) (Fin.ext (sub_two_add_two hy2))
        · left; left; right; refine ⟨⟨y.1 - 2, sub_two_lt y.isLt⟩, ?_⟩
          exact congrArg₂ (fun u v ↦ hyperplaneSectionPoint H (Γ u) (Γ v))
            (Fin.ext (h1v.trans hx1.symm)) (Fin.ext (sub_two_add_two hy2))
      · have hx2 : 2 ≤ x.1 := Nat.not_lt.mp hx
        interval_cases hy1 : y.1
        · left; left; left; refine ⟨⟨x.1 - 2, sub_two_lt x.isLt⟩, ?_⟩
          rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hxy) (hΓH x) (hΓH y)]
          exact congrArg₂ (fun u v ↦ hyperplaneSectionPoint H (Γ u) (Γ v))
            (Fin.ext hy1.symm) (Fin.ext (sub_two_add_two hx2))
        · left; left; right; refine ⟨⟨x.1 - 2, sub_two_lt x.isLt⟩, ?_⟩
          rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hxy) (hΓH x) (hΓH y)]
          exact congrArg₂ (fun u v ↦ hyperplaneSectionPoint H (Γ u) (Γ v))
            (Fin.ext (h1v.trans hy1.symm)) (Fin.ext (sub_two_add_two hx2))
      · right; rw [Finset.mem_coe, edgeMeetSet_def, Finset.mem_image]
        exact ⟨{x, y}, edgeMeetPairs_def n ▸ Finset.mem_powersetCard.mpr ⟨fun z hz ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Nat.not_lt.mp hx
              · rw [Finset.mem_singleton.mp hz]; exact Nat.not_lt.mp hy⟩,
            Finset.card_pair hxy⟩,
          pairSectionPoint_pair hHq hΓ.injective hΓH hxy⟩
    · rintro (((⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl) | hpY)
      · exact (mem_configPointSet_iff hHq hΓ.injective hΓH).mpr
          ⟨0, ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩, h0k k, rfl⟩
      · exact (mem_configPointSet_iff hHq hΓ.injective hΓH).mpr
          ⟨1, ⟨k.1 + 2, Nat.add_lt_add_right k.isLt 2⟩, h1k k, rfl⟩
      · exact (mem_configPointSet_iff hHq hΓ.injective hΓH).mpr ⟨0, 1, h01, rfl⟩
      · exact hY_sub_X hpY

/-- Self-replication part (b) (`3 ≤ n`): inside the hyperplane `K₁ = span Y_n` (`Σ_{n-1}`), `Y_n`
partitions into two perspective `(n - 1)`-point semi-simplexes `C = {(2, k) | 4 ≤ k}` and
`D = {(3, k) | 4 ≤ k}`, the vertex `(2, 3) ∈ K₁`, and the `(n - 1).choose 2` corresponding edge
intersections `Z_n = {(i, j) | 4 ≤ i < j}`, which span a subspace `K₂ = span C ⊓ span D` of
`finrank = n - 2` (`projDim K₂ = n - 3`, i.e. `Σ_{n-3}`). -/
theorem twoSimplexes_arc_self_replication_part_b {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 3 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ k, Γ k ∉ H) :
    let SZ : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 4 ≤ k.1)
    let K₁ := Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))
    let C : Fin (n - 1) → ℙ F V :=
      fun k ↦ hyperplaneSectionPoint H (Γ 2) (Γ ⟨k.1 + 4, by omega⟩)
    let D : Fin (n - 1) → ℙ F V :=
      fun k ↦ hyperplaneSectionPoint H (Γ 3) (Γ ⟨k.1 + 4, by omega⟩)
    let Z : Finset (ℙ F V) := by
      classical exact (SZ.powersetCard 2).image (pairSectionPoint H Γ)
    let K₂ := Projectivization.Subspace.span (Z : Set (ℙ F V))
    SemiSimplex K₁ (n - 1) C ∧ SemiSimplex K₁ (n - 1) D ∧
      Projectivization.Subspace.span (Set.range C) ≠
        Projectivization.Subspace.span (Set.range D) ∧
      hyperplaneSectionPoint H (Γ 2) (Γ 3) ∈ K₁ ∧
      hyperplaneSectionPoint H (Γ 2) (Γ 3) ∈ edgeMeetSet H Γ ∧
      (∀ k : Fin (n - 1), hyperplaneSectionPoint H (Γ 2) (Γ 3) ∈ joinLine (C k) (D k)) ∧
      (∀ a b : Fin (n - 1), a ≠ b →
        hyperplaneSectionPoint H (Γ ⟨a.1 + 4, by omega⟩) (Γ ⟨b.1 + 4, by omega⟩) ∈
          (Z : Set (ℙ F V)) ∩ (joinLine (C a) (C b) ⊓ joinLine (D a) (D b))) ∧
      Z.card = (n - 1).choose 2 ∧
      K₂ = Projectivization.Subspace.span (Set.range C) ⊓
        Projectivization.Subspace.span (Set.range D) ∧
      Module.finrank F K₂.submodule = n - 2 ∧ projDim K₂ = (n : ℤ) - 3 ∧
      (edgeMeetSet H Γ : Set (ℙ F V)) =
        Set.range C ∪ Set.range D ∪ {hyperplaneSectionPoint H (Γ 2) (Γ 3)} ∪ (Z : Set (ℙ F V)) ∧
      Disjoint (Set.range C) (Set.range D) ∧
      Disjoint (Set.range C ∪ Set.range D)
        ({hyperplaneSectionPoint H (Γ 2) (Γ 3)} ∪ (Z : Set (ℙ F V))) := by
  classical
  dsimp only
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let i2 : Fin (n + 3) := (2 : Fin (n + 3))
  let i3 : Fin (n + 3) := (3 : Fin (n + 3))
  have hi2v : i2.1 = 2 := by
    rw [show i2.1 = 2 % (n + 3) from rfl, Nat.mod_eq_of_lt (by omega)]
  have hi3v : i3.1 = 3 := by
    rw [show i3.1 = 3 % (n + 3) from rfl, Nat.mod_eq_of_lt (by omega)]
  have hi23 : i2 ≠ i3 := fun h ↦ by
    have hv := congrArg Fin.val h; change i2.1 = i3.1 at hv; rw [hi2v, hi3v] at hv; omega
  let SY : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 2 ≤ k.1)
  let SZ : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 4 ≤ k.1)
  have h2SY : i2 ∈ SY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi2v]⟩
  have h3SY : i3 ∈ SY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi3v]⟩
  have hSYc : SY.card = n + 1 := by
    rw [← Fintype.card_coe]
    let f : SY → Fin (n + 1) := fun k ↦ ⟨k.1.1 - 2, by have := k.1.isLt; omega⟩
    let g : Fin (n + 1) → SY := fun b ↦
      ⟨⟨b.1 + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    exact (Fintype.card_congr ⟨f, g,
      fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp k.2).2)),
      fun b ↦ Fin.ext (by simp [f, g])⟩).trans (Fintype.card_fin (n + 1))
  have hR_eq : (SY.erase i2).erase i3 = SZ := by
    ext x; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, SY, SZ,
      ne_eq, Fin.ext_iff, hi2v, hi3v]; omega
  have hSZc : SZ.card = n - 1 := by
    rw [← hR_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi23.symm, h3SY⟩),
      Finset.card_erase_of_mem h2SY, hSYc]; omega
  have hsecY := section_subset_finrank (t := n) (by omega) (by omega) hH hΓ hΓH hSYc
  have hK₁ : Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V)) =
      Projectivization.Subspace.span (Γ '' (SY : Set (Fin (n + 3)))) ⊓ H := by
    rw [edgeMeetSet_def, Finset.coe_image, hsecY.2.2.2.1]; congr 1; ext p; constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsY, a, b, hab, rfl⟩ := by
        rw [Finset.mem_coe, edgeMeetPairs_def, Finset.mem_powersetCard, Finset.card_eq_two] at hs
        exact hs
      exact ⟨a, hsY (by simp), b, hsY (by simp), hab,
        pairSectionPoint_pair hHq hΓ.injective hΓH hab⟩
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      exact ⟨{a, b}, Finset.mem_coe.mpr (edgeMeetPairs_def n ▸ Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
            Finset.card_pair hab⟩), pairSectionPoint_pair hHq hΓ.injective hΓH hab⟩
  have hcore := arc_subspace_persp_core (by omega) hH hΓ hΓH (S := SY) (by rw [hSYc]; omega)
    (by rw [hSYc]; omega) h2SY h3SY hi23
  rcases hcore with ⟨hAK, hBK, h23K, hAi, hBi, _, _, _, _, _, hKRf, hABne, _, _, hmeet, hABd,
    hpe, hed, hKRsp⟩
  have hmem_e : ∀ k : Fin (n - 1), (⟨k.1 + 4, by omega⟩ : Fin (n + 3)) ∈ (SY.erase i2).erase i3 :=
    fun k ↦ by rw [hR_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hmem_SZ_4 : ∀ r : (SY.erase i2).erase i3, 4 ≤ r.1.1 := fun r ↦ by
    let x : Fin (n + 3) := r.1; have hx : x ∈ (SY.erase i2).erase i3 := r.2
    rw [hR_eq] at hx; exact (Finset.mem_filter.mp hx).2
  let e : Fin (n - 1) ≃ ((SY.erase i2).erase i3) :=
    ⟨fun k ↦ ⟨⟨k.1 + 4, by omega⟩, hmem_e k⟩,
     fun r ↦ ⟨r.1.1 - 4, by have := r.1.isLt; omega⟩,
     fun k ↦ Fin.ext (by simp),
     fun r ↦ Subtype.ext (Fin.ext (by
       have h4 := hmem_SZ_4 r; change r.1.1 - 4 + 4 = r.1.1; omega))⟩
  have hCrg : Set.range (fun k : Fin (n - 1) ↦
        hyperplaneSectionPoint H (Γ 2) (Γ ⟨k.1 + 4, by omega⟩)) =
      Set.range (fun r : ((SY.erase i2).erase i3) ↦ hyperplaneSectionPoint H (Γ i2) (Γ r.1)) := by
    ext p; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨r, hr⟩ ↦ ⟨e.symm r, by
      rw [← hr]; exact congrArg
        (fun x : (SY.erase i2).erase i3 ↦ hyperplaneSectionPoint H (Γ i2) (Γ x.1))
        (e.apply_symm_apply r)⟩⟩
  have hDrg : Set.range (fun k : Fin (n - 1) ↦
        hyperplaneSectionPoint H (Γ 3) (Γ ⟨k.1 + 4, by omega⟩)) =
      Set.range (fun r : ((SY.erase i2).erase i3) ↦ hyperplaneSectionPoint H (Γ i3) (Γ r.1)) := by
    ext p; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨r, hr⟩ ↦ ⟨e.symm r, by
      rw [← hr]; exact congrArg
        (fun x : (SY.erase i2).erase i3 ↦ hyperplaneSectionPoint H (Γ i3) (Γ x.1))
        (e.apply_symm_apply r)⟩⟩
  have hinj_SZ : Set.InjOn (pairSectionPoint H Γ) (SZ.powersetCard 2 : Set _) :=
    (pairSectionPoint_injOn (by omega) hH hΓ hΓH).mono fun s hs ↦ by
      rw [Finset.mem_coe, mem_pairFinset_iff]; exact (Finset.mem_powersetCard.mp hs).2
  have hZeq : @Finset.image _ _ (Classical.decEq _) (pairSectionPoint H Γ) (SZ.powersetCard 2) =
      (SZ.powersetCard 2).image (pairSectionPoint H Γ) := by convert rfl
  have hK₂_eq : Projectivization.Subspace.span ((@Finset.image _ _ (Classical.decEq _)
      (pairSectionPoint H Γ) (SZ.powersetCard 2) : Finset (ℙ F V)) : Set (ℙ F V)) =
      Projectivization.Subspace.span (Γ '' (SZ : Set (Fin (n + 3)))) ⊓ H := by
    rw [hZeq, Finset.coe_image, ← hR_eq]; exact hKRsp.symm
  have hK₂_fr : Module.finrank F (Projectivization.Subspace.span ((@Finset.image _ _
      (Classical.decEq _) (pairSectionPoint H Γ) (SZ.powersetCard 2) : Finset (ℙ F V)) :
      Set (ℙ F V))).submodule = n - 2 := by
    rw [hK₂_eq, ← hR_eq, hKRf, hSYc]; omega
  refine ⟨semiSimplex_iff.mpr ⟨fun k ↦ hK₁ ▸ hAK (e k), hAi.comp_injective e.injective⟩,
    semiSimplex_iff.mpr ⟨fun k ↦ hK₁ ▸ hBK (e k), hBi.comp_injective e.injective⟩,
    by rw [hCrg, hDrg]; exact hABne, hK₁ ▸ h23K,
    by rw [edgeMeetSet_def, Finset.mem_image]
       exact ⟨{i2, i3}, edgeMeetPairs_def n ▸ Finset.mem_powersetCard.mpr ⟨fun x hx ↦
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           rcases Finset.mem_insert.mp hx with rfl | hx
           · simp [hi2v]
           · rw [Finset.mem_singleton.mp hx]; simp [hi3v]⟩,
           Finset.card_pair hi23⟩,
         pairSectionPoint_pair hHq hΓ.injective hΓH hi23⟩,
    fun k ↦ hpe (e k), fun a b hab ↦ ?_,
    (by rw [hZeq, Finset.card_image_of_injOn hinj_SZ, Finset.card_powersetCard, hSZc]),
    by rw [hK₂_eq, hCrg, hDrg, hmeet, hR_eq], hK₂_fr, by rw [projDim_def, hK₂_fr]; omega,
    ?_, ?_, ?_⟩
  · have hab' : (⟨a.1 + 4, by omega⟩ : Fin (n + 3)) ≠ ⟨b.1 + 4, by omega⟩ := fun h ↦
      hab (Fin.ext (by have hv := congrArg Fin.val h; change a.1 + 4 = b.1 + 4 at hv; omega))
    refine ⟨?_, hed (e a) (e b) (e.injective.ne hab)⟩
    rw [Finset.mem_coe, hZeq, Finset.mem_image]
    exact ⟨{⟨a.1 + 4, by omega⟩, ⟨b.1 + 4, by omega⟩}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          [simp; (rw [Finset.mem_singleton.mp hx]; simp)]⟩, Finset.card_pair hab'⟩,
      pairSectionPoint_pair hHq hΓ.injective hΓH hab'⟩
  · ext p; rw [hZeq]
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Finset.mem_coe,
      edgeMeetSet_def, edgeMeetPairs_def, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨s, ⟨hs, hsc⟩, hp⟩ ↦ ?_, ?_⟩
    · subst hp; obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hsc
      rw [pairSectionPoint_pair hHq hΓ.injective hΓH hxy]
      have hx := hs (Finset.mem_insert_self x _)
      have hy := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      by_cases hx4 : 4 ≤ x.1 <;> by_cases hy4 : 4 ≤ y.1
      · exact Or.inr ⟨{x, y}, ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_insert.mp hz with rfl | hz <;>
            [exact hx4; (rw [Finset.mem_singleton.mp hz]; exact hy4)]⟩, Finset.card_pair hxy⟩,
          pairSectionPoint_pair hHq hΓ.injective hΓH hxy⟩
      · have hy23 : y.1 = 2 ∨ y.1 = 3 := by omega
        rcases hy23 with hy2 | hy3
        · left; left; left; refine ⟨⟨x.1 - 4, by have := x.isLt; omega⟩, ?_⟩
          rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hxy) (hΓH x) (hΓH y)]
          congr 2
          · exact Fin.ext (by rw [show (2 : Fin (n + 3)).1 = 2 from hi2v]; omega)
          · exact Fin.ext (by change x.1 - 4 + 4 = x.1; omega)
        · left; left; right; refine ⟨⟨x.1 - 4, by have := x.isLt; omega⟩, ?_⟩
          rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hxy) (hΓH x) (hΓH y)]
          congr 2
          · exact Fin.ext (by rw [show (3 : Fin (n + 3)).1 = 3 from hi3v]; omega)
          · exact Fin.ext (by change x.1 - 4 + 4 = x.1; omega)
      · have hx23 : x.1 = 2 ∨ x.1 = 3 := by omega
        rcases hx23 with hx2 | hx3
        · left; left; left; refine ⟨⟨y.1 - 4, by have := y.isLt; omega⟩, ?_⟩
          congr 2
          · exact Fin.ext (by rw [show (2 : Fin (n + 3)).1 = 2 from hi2v]; omega)
          · exact Fin.ext (by change y.1 - 4 + 4 = y.1; omega)
        · left; left; right; refine ⟨⟨y.1 - 4, by have := y.isLt; omega⟩, ?_⟩
          congr 2
          · exact Fin.ext (by rw [show (3 : Fin (n + 3)).1 = 3 from hi3v]; omega)
          · exact Fin.ext (by change y.1 - 4 + 4 = y.1; omega)
      · left; right
        have hpair : (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2) := by
          have : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h); omega
        rcases hpair with ⟨hx2, hy3⟩ | ⟨hx3, hy2⟩
        · congr 2
          · exact Fin.ext (by rw [show (2 : Fin (n + 3)).1 = 2 from hi2v]; omega)
          · exact Fin.ext (by rw [show (3 : Fin (n + 3)).1 = 3 from hi3v]; omega)
        · rw [hyperplaneSectionPoint_comm hHq (hΓ.injective.ne hxy) (hΓH x) (hΓH y)]
          congr 2
          · exact Fin.ext (by rw [show (2 : Fin (n + 3)).1 = 2 from hi2v]; omega)
          · exact Fin.ext (by rw [show (3 : Fin (n + 3)).1 = 3 from hi3v]; omega)
    · rintro (((⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl) | ⟨s, ⟨hs, hsc⟩, rfl⟩)
      · exact ⟨{i2, ⟨k.1 + 4, by omega⟩}, ⟨fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz <;>
            [simp [hi2v]; (rw [Finset.mem_singleton.mp hz]; simp)],
          Finset.card_pair (fun h ↦ by
            have hv := congrArg Fin.val h; change i2.1 = k.1 + 4 at hv; rw [hi2v] at hv; omega)⟩,
          pairSectionPoint_pair hHq hΓ.injective hΓH (fun h ↦ by
            have hv := congrArg Fin.val h; change i2.1 = k.1 + 4 at hv; rw [hi2v] at hv; omega)⟩
      · exact ⟨{i3, ⟨k.1 + 4, by omega⟩}, ⟨fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz <;>
            [simp [hi3v]; (rw [Finset.mem_singleton.mp hz]; simp)],
          Finset.card_pair (fun h ↦ by
            have hv := congrArg Fin.val h; change i3.1 = k.1 + 4 at hv; rw [hi3v] at hv; omega)⟩,
          pairSectionPoint_pair hHq hΓ.injective hΓH (fun h ↦ by
            have hv := congrArg Fin.val h; change i3.1 = k.1 + 4 at hv; rw [hi3v] at hv; omega)⟩
      · exact ⟨{i2, i3}, ⟨fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz <;>
            [simp [hi2v]; (rw [Finset.mem_singleton.mp hz]; simp [hi3v])], Finset.card_pair hi23⟩,
          pairSectionPoint_pair hHq hΓ.injective hΓH hi23⟩
      · exact ⟨s, ⟨fun z hz ↦ by have := (Finset.mem_filter.mp (hs hz)).2; omega, hsc⟩, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, heq⟩; exact hABd (e a) (e b) heq.symm
  · rw [Set.disjoint_left]; intro p hp hq
    have hneq : ∀ {x y : Fin (n + 3)}, x.1 < 4 → 4 ≤ y.1 → x ≠ y := fun hx hy h ↦ by
      have := congrArg Fin.val h; omega
    have hne : ∀ {x y z w : Fin (n + 3)}, x ≠ y → z ≠ w → (x ∈ ({z, w} : Finset _) → False) →
        hyperplaneSectionPoint H (Γ x) (Γ y) ≠ hyperplaneSectionPoint H (Γ z) (Γ w) :=
      fun hxy hzw hnx heq ↦ hnx (by
        rw [← (hyperplaneSectionPoint_arc_eq_iff (by omega) hH hΓ hΓH hxy hzw).mp heq]; simp)
    have h2v : (2 : Fin (n + 3)).1 = 2 := hi2v
    have h3v : (3 : Fin (n + 3)).1 = 3 := hi3v
    rcases hq with hq | hq
    · rw [Set.mem_singleton_iff] at hq
      have hnot23 : ∀ k : Fin (n - 1),
          (⟨k.1 + 4, by omega⟩ : Fin (n + 3)) ∈ ({i2, i3} : Finset _) → False := fun k h ↦ by
        rcases Finset.mem_insert.mp h with h | h
        · have hv := congrArg Fin.val h; change k.1 + 4 = i2.1 at hv; rw [hi2v] at hv; omega
        · have hv := congrArg Fin.val (Finset.mem_singleton.mp h)
          change k.1 + 4 = i3.1 at hv; rw [hi3v] at hv; omega
      rcases hp with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact hne (hneq (by rw [h2v]; decide) (by dsimp only; omega)).symm hi23 (hnot23 k)
          ((hyperplaneSectionPoint_comm hHq (hΓ.injective.ne (hneq (by rw [h2v]; decide)
            (by dsimp only; omega))).symm (hΓH _) (hΓH _)).trans (hk.trans hq))
      · exact hne (hneq (by rw [h3v]; decide) (by dsimp only; omega)).symm hi23 (hnot23 k)
          ((hyperplaneSectionPoint_comm hHq (hΓ.injective.ne (hneq (by rw [h3v]; decide)
            (by dsimp only; omega))).symm (hΓH _) (hΓH _)).trans (hk.trans hq))
    · rw [hZeq, Finset.mem_coe, Finset.mem_image] at hq
      obtain ⟨s, hs, hs_eq⟩ := hq
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rw [pairSectionPoint_pair hHq hΓ.injective hΓH hab] at hs_eq
      have ha4 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1
        (Finset.mem_insert_self a _))).2
      have hb4 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
      rcases hp with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact hne (hneq (by rw [h2v]; decide) (by dsimp only; omega)) hab (fun h ↦ by
          rcases Finset.mem_insert.mp h with h | h <;>
            [exact absurd (congrArg Fin.val h ▸ ha4) (by rw [h2v]; decide);
             exact absurd (congrArg Fin.val (Finset.mem_singleton.mp h) ▸ hb4)
               (by rw [h2v]; decide)])
          (hk.trans hs_eq.symm)
      · exact hne (hneq (by rw [h3v]; decide) (by dsimp only; omega)) hab (fun h ↦ by
          rcases Finset.mem_insert.mp h with h | h <;>
            [exact absurd (congrArg Fin.val h ▸ ha4) (by rw [h3v]; decide);
             exact absurd (congrArg Fin.val (Finset.mem_singleton.mp h) ▸ hb4)
               (by rw [h3v]; decide)])
          (hk.trans hs_eq.symm)

/-- Self-replication part (c) (`4 ≤ n`): the `(n - 1).choose 2` edge meets `Z_n` (`4 ≤ i < j`)
span a `Σ_{n-3}` subspace `K₂` (`finrank = n - 2`, `projDim = n - 3`, not `Σ_{n-2}`), and inside
`K₂` contain two `(n - 3)`-point semi-simplexes `E = {(4, k) | 6 ≤ k}` and `F = {(5, k) | 6 ≤ k}`
in perspective from `(4, 5) ∈ K₂`. -/
theorem twoSimplexes_arc_self_replication_part_c {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 4 ≤ n) {H : Projectivization.Subspace F V}
    (hH : IsHyperplane (n + 1) H) {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ)
    (hΓH : ∀ k, Γ k ∉ H) :
    let SZ : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 4 ≤ k.1)
    let Z : Finset (ℙ F V) := by
      classical exact (SZ.powersetCard 2).image (pairSectionPoint H Γ)
    let K₂ := Projectivization.Subspace.span (Z : Set (ℙ F V))
    let E : Fin (n - 3) → ℙ F V :=
      fun k ↦ hyperplaneSectionPoint H (Γ 4) (Γ ⟨k.1 + 6, by omega⟩)
    let F_s : Fin (n - 3) → ℙ F V :=
      fun k ↦ hyperplaneSectionPoint H (Γ 5) (Γ ⟨k.1 + 6, by omega⟩)
    Module.finrank F K₂.submodule = n - 2 ∧ projDim K₂ = (n : ℤ) - 3 ∧ K₂ ≤ H ∧
      SemiSimplex K₂ (n - 3) E ∧ SemiSimplex K₂ (n - 3) F_s ∧
      hyperplaneSectionPoint H (Γ 4) (Γ 5) ∈ K₂ ∧
      ∀ k : Fin (n - 3), hyperplaneSectionPoint H (Γ 4) (Γ 5) ∈ joinLine (E k) (F_s k) := by
  classical
  dsimp only
  have : FiniteDimensional F V := hΓ.finiteDimensional
  have hHq := hH.finrank_quotient_eq_one
  let i4 : Fin (n + 3) := (4 : Fin (n + 3))
  let i5 : Fin (n + 3) := (5 : Fin (n + 3))
  have hi4v : i4.1 = 4 := by
    rw [show i4.1 = 4 % (n + 3) from rfl, Nat.mod_eq_of_lt (by omega)]
  have hi5v : i5.1 = 5 := by
    rw [show i5.1 = 5 % (n + 3) from rfl, Nat.mod_eq_of_lt (by omega)]
  have h45 : i4 ≠ i5 := fun h ↦ by
    have hv := congrArg Fin.val h; change i4.1 = i5.1 at hv; rw [hi4v, hi5v] at hv; omega
  let SZ : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 4 ≤ k.1)
  have hSZc : SZ.card = n - 1 := by
    rw [← Fintype.card_coe]
    let f : SZ → Fin (n - 1) := fun k ↦ ⟨k.1.1 - 4, by have := k.1.isLt; omega⟩
    let g : Fin (n - 1) → SZ := fun b ↦
      ⟨⟨b.1 + 4, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    exact (Fintype.card_congr ⟨f, g,
      fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp k.2).2)),
      fun b ↦ Fin.ext (by simp [f, g])⟩).trans (Fintype.card_fin (n - 1))
  have h4Z : i4 ∈ SZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi4v]⟩
  have h5Z : i5 ∈ SZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi5v]⟩
  have hsecZ := section_subset_finrank (t := n - 2) (by omega) (by omega) hH hΓ hΓH
    (show SZ.card = n - 2 + 1 by omega)
  have hZeq : @Finset.image _ _ (Classical.decEq _) (pairSectionPoint H Γ) (SZ.powersetCard 2) =
      (SZ.powersetCard 2).image (pairSectionPoint H Γ) := by convert rfl
  have hK₂ : Projectivization.Subspace.span ((@Finset.image _ _ (Classical.decEq _)
      (pairSectionPoint H Γ) (SZ.powersetCard 2) : Finset (ℙ F V)) : Set (ℙ F V)) =
      Projectivization.Subspace.span (Γ '' (SZ : Set (Fin (n + 3)))) ⊓ H := by
    rw [hZeq, Finset.coe_image, hsecZ.2.2.2.1]; congr 1; ext p; constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsZ, a, b, hab, rfl⟩ := by
        rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.card_eq_two] at hs; exact hs
      exact ⟨a, hsZ (by simp), b, hsZ (by simp), hab,
        pairSectionPoint_pair hHq hΓ.injective hΓH hab⟩
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      exact ⟨{a, b}, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
            Finset.card_pair hab⟩), pairSectionPoint_pair hHq hΓ.injective hΓH hab⟩
  have hfr : Module.finrank F (Projectivization.Subspace.span
      (Γ '' (SZ : Set (Fin (n + 3)))) ⊓ H).submodule = n - 2 := hsecZ.2.2.1
  obtain ⟨_, v, _, _, _, _, hvli, hvdiff⟩ := exists_normalized_arc_lift hH hΓ hΓH
  have h4k : ∀ k : Fin (n - 3), i4 ≠ ⟨k.1 + 6, by omega⟩ := fun k h ↦ by
    have hv := congrArg Fin.val h; change i4.1 = k.1 + 6 at hv; rw [hi4v] at hv; omega
  have h5k : ∀ k : Fin (n - 3), i5 ≠ ⟨k.1 + 6, by omega⟩ := fun k h ↦ by
    have hv := congrArg Fin.val h; change i5.1 = k.1 + 6 at hv; rw [hi5v] at hv; omega
  have hmem_KZ : ∀ {x y : Fin (n + 3)}, x ∈ SZ → y ∈ SZ → x ≠ y →
      hyperplaneSectionPoint H (Γ x) (Γ y) ∈
        Projectivization.Subspace.span (Γ '' (SZ : Set _)) ⊓ H :=
    fun {x y} hx hy hxy ↦ ⟨joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span (Γ '' _) ⟨x, hx, rfl⟩,
          Projectivization.Subspace.subset_span (Γ '' _) ⟨y, hy, rfl⟩⟩
        (hyperplaneSectionPoint_mem_joinLine hHq (hΓ.injective.ne hxy) (hΓH x)),
      hyperplaneSectionPoint_mem_hyperplane hHq (hΓ.injective.ne hxy) (hΓH x)⟩
  have star_ind_SZ : ∀ {c d : Fin (n + 3)}, c ∈ SZ → d ∈ SZ → c ≠ d →
      (∀ k : Fin (n - 3), (⟨k.1 + 6, by omega⟩ : Fin (n + 3)) ≠ c ∧
        (⟨k.1 + 6, by omega⟩ : Fin (n + 3)) ≠ d) →
      (∀ k : Fin (n - 3), c ≠ ⟨k.1 + 6, by omega⟩) →
      Independent (fun k : Fin (n - 3) ↦ hyperplaneSectionPoint H (Γ c) (Γ ⟨k.1 + 6, by omega⟩)) :=
    fun {c d} hc hd hcd hkd hck ↦ by
      let e : Fin (n - 3) → {x : Fin (n + 3) // x ∈ SZ.erase d ∧ x ≠ c} := fun k ↦
        ⟨⟨k.1 + 6, by omega⟩, Finset.mem_erase.mpr ⟨(hkd k).2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩⟩, (hkd k).1⟩
      have he : Function.Injective e := fun a b h ↦ by
        have := congrArg (fun x ↦ x.1.1) h; change a.1 + 6 = b.1 + 6 at this
        exact Fin.ext (by omega)
      have hli := (diff_linearIndependent_of_le hvli
        (by rw [Finset.card_erase_of_mem hd, hSZc]; omega)
        (Finset.mem_erase.mpr ⟨hcd, hc⟩)).comp e he
      have hli' : LinearIndependent F (fun k : Fin (n - 3) ↦ v c - v ⟨k.1 + 6, by omega⟩) := by
        convert hli.units_smul (fun _ ↦ (-1 : Fˣ)) using 1; ext k; simp [e, Units.smul_def]
      convert Independent.mk _ (fun k ↦ (hvdiff (hck k)).choose) hli' using 1
      ext k; exact ((hvdiff (hck k)).choose_spec).symm
  refine ⟨by rw [hK₂, hfr], by rw [projDim_def, hK₂, hfr]; omega,
    by rw [hK₂]; exact subspace_inf_le_right _ _,
    semiSimplex_iff.mpr ⟨fun k ↦ hK₂ ▸ hmem_KZ h4Z
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) (h4k k),
      star_ind_SZ h4Z h5Z h45 (fun k ↦ ⟨(h4k k).symm, (h5k k).symm⟩) h4k⟩,
    semiSimplex_iff.mpr ⟨fun k ↦ hK₂ ▸ hmem_KZ h5Z
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) (h5k k),
      star_ind_SZ h5Z h4Z h45.symm (fun k ↦ ⟨(h5k k).symm, (h4k k).symm⟩) h5k⟩,
    hK₂ ▸ hmem_KZ h4Z h5Z h45, fun k ↦ ?_⟩
  change hyperplaneSectionPoint H (Γ i4) (Γ i5) ∈
    joinLine (hyperplaneSectionPoint H (Γ i4) (Γ ⟨k.1 + 6, by omega⟩))
      (hyperplaneSectionPoint H (Γ i5) (Γ ⟨k.1 + 6, by omega⟩))
  rw [← (hvdiff h45).choose_spec, ← (hvdiff (h4k k)).choose_spec, ← (hvdiff (h5k k)).choose_spec]
  exact mk_diff_mem_joinLine (Or.inl (by abel))

/-- Combined self-replication theorem (`4 ≤ n`) bundling parts (a), (b), and (c) across the three
nested levels `Σ_n`, `Σ_{n-1}`, and `Σ_{n-3}`. -/
theorem twoSimplexes_arc_self_replication {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 4 ≤ n) {H : Projectivization.Subspace F V} (hH : IsHyperplane (n + 1) H)
    {Γ : Fin (n + 3) → ℙ F V} (hΓ : IsArc (n + 1) Γ) (hΓH : ∀ k, Γ k ∉ H) :
    let K₁ := Projectivization.Subspace.span (edgeMeetSet H Γ : Set (ℙ F V))
    let SZ : Finset (Fin (n + 3)) := Finset.univ.filter (fun k ↦ 4 ≤ k.1)
    let Z : Finset (ℙ F V) := by
      classical exact (SZ.powersetCard 2).image (pairSectionPoint H Γ)
    let K₂ := Projectivization.Subspace.span (Z : Set (ℙ F V))
    (edgeMeetSet H Γ).card = (n + 1).choose 2 ∧
      Module.finrank F K₁.submodule = n ∧ projDim K₁ = (n : ℤ) - 1 ∧
      Z.card = (n - 1).choose 2 ∧
      Module.finrank F K₂.submodule = n - 2 ∧ projDim K₂ = (n : ℤ) - 3 := by
  have ha := twoSimplexes_arc_self_replication_part_a (by omega) hH hΓ hΓH
  have hb := twoSimplexes_arc_self_replication_part_b (by omega) hH hΓ hΓH
  exact ⟨ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Concrete `ℚ` witness at `n = 4` confirming the dimension correction in self-replication part
(c): `Z_4` consists of `3` collinear points spanning a projective line `Σ_1` (`finrank = 2`,
`projDim = 1`), rather than a plane `Σ_2`. -/
theorem exists_section_Z_finrank_eq_two_of_n_eq_four :
    ∃ (H : Projectivization.Subspace ℚ (Fin 6 → ℚ)) (Γ : Fin 7 → ℙ ℚ (Fin 6 → ℚ)),
      IsHyperplane 5 H ∧ IsArc 5 Γ ∧ (∀ k, Γ k ∉ H) ∧
      let SZ : Finset (Fin 7) := Finset.univ.filter (fun k ↦ 4 ≤ k.1)
      let Z : Finset (ℙ ℚ (Fin 6 → ℚ)) := by
        classical exact (SZ.powersetCard 2).image (pairSectionPoint H Γ)
      Z.card = 3 ∧
        Module.finrank ℚ (Projectivization.Subspace.span (Z : Set (ℙ ℚ (Fin 6 → ℚ)))).submodule =
          2 ∧
        projDim (Projectivization.Subspace.span (Z : Set (ℙ ℚ (Fin 6 → ℚ)))) = 1 := by
  obtain ⟨H, Γ, hH, _, hΓ, hdisj⟩ := exists_seven_arc_disjoint_hyperplane_rat
  have hb := twoSimplexes_arc_self_replication_part_b (n := 4) (by decide) hH hΓ hdisj
  exact ⟨H, Γ, hH, hΓ, hdisj, hb.2.2.2.2.2.2.2.1.trans (by decide),
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1.trans (by norm_num)⟩

end SelfReplication

end Papers.arxiv_2302_03243
