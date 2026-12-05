module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoran Kong, "A Correction on a Proof of a
   Combinatorial Property of the Set of Minimal Vectors in Root Lattices $\mathbb{A}_n$",
   arXiv:2307.00512v1, https://arxiv.org/abs/2307.00512v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_00512/README.md.
-/

public import Papers.arxiv_2307_00512.Defs
public import Papers.arxiv_2307_00512.OriginalProof

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Kong's Corrected Proof and Characterization of Type-`A_n` Minimal Vectors (Section 4)

This module formalizes Section 4 (`The Corrected Proof`) and main Theorem 1.1 (`Thm AnCombi`) of
Xiaoran Kong's paper (`arXiv:2307.00512v1`) under standard Lean axioms, resolving the two errors
in Martinet's original proof for ranks `n ≥ 4`.

## Main declarations

* `Papers.arxiv_2307_00512.projectedSet_finite`,
  `Papers.arxiv_2307_00512.ncard_eq_two_add_projectedSet_add_two_mul_twinSet`,
  `Papers.arxiv_2307_00512.projectedSet_satisfies_hypotheses`: exact cardinality formula
  `|S| = 2 + |S'| + 2 |twinSet B S|` and verification that the corrected projected set `S'`
  satisfies all five hypotheses of Theorem 1.1 in `submodTail B`.
* `Papers.arxiv_2307_00512.exists_basis_sub_mem`,
  `exists_basis_sub_mem_of_projectedSet_ncard`: Lemma 4.1, extracting a basis `e_1, …, e_n ∈ S`
  such that `e_1 - e_i ∈ S` for all
  `2 ≤ i ≤ n` from the `n - 1` twin systems.
* `Papers.arxiv_2307_00512.classification_of_basis_with_star`,
  `Papers.arxiv_2307_00512.arrangeTableEntry`,
  `Papers.arxiv_2307_00512.eq_setOf_arrangeTableEntry`: Lemma 4.2 and
  table `(4.1)`, classifying all elements of `S` in the basis `e` into
  `±(e_i - e_j)` or `±(e_1 - e_i - e_j)` (`2 ≤ i < j ≤ n`).
* `Papers.arxiv_2307_00512.swapLastBasis`: simultaneous basis substitution
  `e_j' = e_1 - e_j` for indices `j ∈ {2, …, n - 1}` where `e_j - e_n ∉ S`, aligning the last
  column of table `(4.1)` and eliminating all three-term vectors via a `3 × 3` minor.
* `Papers.arxiv_2307_00512.typeACharacterization`,
  `exists_halfSystem_card_and_basis`: full Theorem 1.1 for all ranks `n : ℕ`.

## Source correspondence

* `main.tex` (`arXiv:2307.00512v1`):
  - Section 3.1 & Section 4 (`|S| = n(n+1)`): `ncard_eq_two_add_projectedSet_add_two_mul_twinSet`,
    `projectedSet_satisfies_hypotheses`.
  - Section 4, Lemma : `exists_basis_sub_mem`,
    `exists_basis_sub_mem_of_projectedSet_ncard`.
  - Section 4, Lemma  and Equation :
    `classification_of_basis_with_star`, `arrangeTableEntry`, `arrangeTableEntry_mem`,
    `eq_setOf_arrangeTableEntry`.
  - Section 4, Proof of Theorem : `swapLastBasis`, `typeACharacterization`,
    `exists_halfSystem_card_and_basis`.

## Formalization Notes

None in Section 4; the two errors in Section 2 resolved here are documented in
`MistakesAndCounterexample.lean`.
-/

public section

namespace Papers.arxiv_2307_00512

section ProjectedSetCardinality

variable {M : Type*} [AddCommGroup M]

private theorem finite_of_basis_hypotheses {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.Finite := by
  let f : S → (Fin n → Set.Icc (-1 : ℤ) 1) :=
    fun x i ↦ ⟨B.repr x.1 i, abs_le.mp (abs_repr_le_one B hB hgen x.2 i)⟩
  have hfinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (B.repr.injective (Finsupp.ext fun i ↦ congrArg Subtype.val (congrFun hxy i)))
  have hfin : Finite (Fin n → Set.Icc (-1 : ℤ) 1) :=
    @Pi.finite _ _ (Finite.of_fintype (Fin n)) (fun _ ↦ (Set.finite_Icc (-1 : ℤ) 1).to_subtype)
  exact Set.finite_coe_iff.mp (@Finite.of_injective _ _ hfin f hfinj)

private theorem repr_zero_cases {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {y : M} (hy : y ∈ S) :
    B.repr y 0 = 0 ∨ B.repr y 0 = 1 ∨ B.repr y 0 = -1 := by
  have h := abs_le.mp (abs_repr_le_one B hB hgen hy 0)
  omega

private theorem eq_basis_zero_or_neg_of_tailProj_eq_zero {m : ℕ}
    (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {y : M} (hy : y ∈ S) (hproj : tailProj B y = 0) :
    y = B 0 ∨ y = -B 0 := by
  have hdec := smul_zero_add_tailProj B y
  rw [hproj, Submodule.coe_zero, add_zero] at hdec
  rcases repr_zero_cases B hB hgen hy with c0 | c0 | c0
  · rw [c0, zero_smul] at hdec
    exact absurd (hdec ▸ hy) h0
  · rw [c0, one_smul] at hdec
    exact Or.inl hdec.symm
  · rw [c0, neg_one_smul] at hdec
    exact Or.inr hdec.symm

private theorem not_add_and_sub_basis_zero_mem {m : ℕ}
    (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {x : submodTail B} (hx0 : x ≠ 0) :
    ¬ ((x : M) + B 0 ∈ S ∧ (x : M) - B 0 ∈ S) := by
  rintro ⟨hadd, hsub⟩
  have h1 : B 0 + (x : M) ∈ S := by rwa [add_comm]
  have h2 : B 0 - (x : M) ∈ S := by
    have heq : B 0 - (x : M) = -((x : M) - B 0) := by abel
    exact heq ▸ hneg _ hsub
  have hrepr_ne : (tailBasis B).repr x ≠ 0 := fun h ↦
    hx0 ((tailBasis B).repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i : Fin m, (tailBasis B).repr x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr_ne (Finsupp.ext h)
  have hx_i : B.repr (x : M) i.succ ≠ 0 := by
    have hrep : (tailBasis B).repr (tailProj B (x : M)) i = B.repr (x : M) i.succ :=
      repr_tailProj B (x : M) i
    rw [tailProj_coe_submodTail] at hrep
    rwa [← hrep]
  have hx_0 : B.repr (x : M) 0 = 0 := (mem_submodTail_iff B (x : M)).mp x.2
  have hpair := eq_or_eq_neg_on_pair_of_ne_zero B hB hgen h1 h2 (Fin.succ_ne_zero i).symm
    (by simp [hx_0]) (by simp [Fin.succ_ne_zero, hx_i])
    (by simp [hx_0]) (by simp [Fin.succ_ne_zero, hx_i])
  simp only [map_add, map_sub, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_sub,
    Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
    hx_0, add_zero, sub_zero, zero_add, zero_sub] at hpair
  rcases hpair with ⟨_, h⟩ | ⟨hbad, _⟩ <;> omega

private theorem not_mem_twinSet_and_neg {m : ℕ}
    (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    (x : submodTail B) :
    ¬ (x ∈ twinSet B S ∧ -x ∈ twinSet B S) := by
  rintro ⟨hx, hnx⟩
  rw [mem_twinSet_iff] at hx hnx
  have hx0 : x ≠ 0 := fun h ↦ h0 (by simpa [h] using hx.1)
  have hadd : (x : M) + B 0 ∈ S := by
    rw [add_comm]
    exact hx.2
  have hsub : (x : M) - B 0 ∈ S := by
    have heq : (x : M) - B 0 = -(B 0 + ((-x : submodTail B) : M)) := by
      rw [Submodule.coe_neg]
      abel
    exact heq ▸ hneg _ hnx.2
  exact not_add_and_sub_basis_zero_mem B hneg hB hgen hx0 ⟨hadd, hsub⟩

/-- Under the generating hypothesis, `projectedSet B S` is finite. -/
theorem projectedSet_finite {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    (projectedSet B S).Finite := by
  have hSfin : S.Finite := finite_of_basis_hypotheses B hB hgen
  refine (hSfin.image (tailProj B)).subset fun x hx ↦ ?_
  rw [mem_projectedSet_iff] at hx
  rcases hx.2 with h1 | h2 | h3
  · exact ⟨(x : M), h1, tailProj_coe_submodTail B x⟩
  · refine ⟨(x : M) + B 0, h2, ?_⟩
    rw [map_add, tailProj_zero, add_zero, tailProj_coe_submodTail]
  · refine ⟨(x : M) - B 0, h3, ?_⟩
    rw [map_sub, tailProj_zero, sub_zero, tailProj_coe_submodTail]

/-- Exact cardinality decomposition `|S| = 2 + |S'| + 2 |twinSet B S|` for the projected set
`S' = projectedSet B S`. -/
theorem ncard_eq_two_add_projectedSet_add_two_mul_twinSet {m : ℕ}
    (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = 2 + (projectedSet B S).ncard + 2 * (twinSet B S).ncard := by
  classical
  have hB0_ne_neg : B 0 ≠ -B 0 := by
    have := Module.Free.of_basis B
    exact ne_neg_of_ne_zero (B.linearIndependent.ne_zero 0)
  let ι := Bool ⊕ projectedSet B S ⊕ twinSet B S ⊕ twinSet B S
  let pick : submodTail B → M := fun x ↦
    if (x : M) ∈ S then (x : M)
    else if (x : M) + B 0 ∈ S then (x : M) + B 0
    else (x : M) - B 0
  let f : ι → M := fun a ↦ match a with
    | Sum.inl true => B 0
    | Sum.inl false => -B 0
    | Sum.inr (Sum.inl x) => pick x.1
    | Sum.inr (Sum.inr (Sum.inl t)) => B 0 + (t.1 : M)
    | Sum.inr (Sum.inr (Sum.inr t)) => -((t.1 : M) + B 0)
  have hpick_mem : ∀ x : projectedSet B S, pick x.1 ∈ S := fun x ↦ by
    have hx := (mem_projectedSet_iff B S x.1).mp x.2
    dsimp [pick]
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · rcases hx.2 with h1' | h2' | h3'
      · exact absurd h1' h1
      · exact absurd h2' h2
      · exact h3'
  have hpick_proj : ∀ x : submodTail B, tailProj B (pick x) = x := fun x ↦ by
    dsimp [pick]
    split_ifs <;> simp [map_add, map_sub]
  have hpick_repr0 : ∀ x : submodTail B,
      ((x : M) ∈ S → B.repr (pick x) 0 = 0) ∧
      ((x : M) ∉ S → (x : M) + B 0 ∈ S → B.repr (pick x) 0 = 1) ∧
      ((x : M) ∉ S → (x : M) + B 0 ∉ S → B.repr (pick x) 0 = -1) := by
    intro x
    have hx0 : B.repr (x : M) 0 = 0 := (mem_submodTail_iff B (x : M)).mp x.2
    refine ⟨fun h1 ↦ by simp [pick, h1, hx0],
      fun h1 h2 ↦ by simp [pick, h1, h2, hx0],
      fun h1 h2 ↦ by simp [pick, h1, h2, hx0]⟩
  have hproj_f : ∀ a : ι, tailProj B (f a) = match a with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl x) => x.1
      | Sum.inr (Sum.inr (Sum.inl t)) => t.1
      | Sum.inr (Sum.inr (Sum.inr t)) => -t.1 := by
    intro a
    rcases a with b | x | t | t
    · cases b <;> simp [f]
    · exact hpick_proj x.1
    · simp [f]
    · simp [f, map_neg, map_add]
  have hrange : Set.range f = S := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      rcases a with b | x | t | t
      · cases b
        · exact hneg _ (hB 0)
        · exact hB 0
      · exact hpick_mem x
      · exact ((mem_twinSet_iff B S t.1).mp t.2).2
      · have ht := ((mem_twinSet_iff B S t.1).mp t.2).2
        rw [add_comm] at ht
        exact hneg _ ht
    · intro hy
      set x : submodTail B := tailProj B y
      by_cases hx0 : x = 0
      · rcases eq_basis_zero_or_neg_of_tailProj_eq_zero B h0 hB hgen hy hx0 with rfl | rfl
        · exact ⟨Sum.inl true, rfl⟩
        · exact ⟨Sum.inl false, rfl⟩
      · have hdec := smul_zero_add_tailProj B y
        change B.repr y 0 • B 0 + (x : M) = y at hdec
        rcases repr_zero_cases B hB hgen hy with c0 | c0 | c0
        · rw [c0, zero_smul, zero_add] at hdec
          have hxS : (x : M) ∈ S := hdec ▸ hy
          have hxP : x ∈ projectedSet B S :=
            (mem_projectedSet_iff B S x).mpr ⟨hx0, Or.inl hxS⟩
          refine ⟨Sum.inr (Sum.inl ⟨x, hxP⟩), ?_⟩
          dsimp [f, pick]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxS h), hdec]
        · rw [c0, one_smul] at hdec
          have haddS : (x : M) + B 0 ∈ S := by
            rw [add_comm, hdec]
            exact hy
          by_cases hxS : (x : M) ∈ S
          · have hxT : x ∈ twinSet B S :=
              (mem_twinSet_iff B S x).mpr ⟨hxS, by rwa [add_comm] at haddS⟩
            exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨x, hxT⟩)), hdec⟩
          · have hxP : x ∈ projectedSet B S :=
              (mem_projectedSet_iff B S x).mpr ⟨hx0, Or.inr (Or.inl haddS)⟩
            refine ⟨Sum.inr (Sum.inl ⟨x, hxP⟩), ?_⟩
            dsimp [f, pick]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxS),
              ite_eq_left_iff.mpr (fun h ↦ absurd haddS h), add_comm, hdec]
        · rw [c0, neg_one_smul] at hdec
          have hsubS : (x : M) - B 0 ∈ S := by
            have heq : (x : M) - B 0 = -B 0 + (x : M) := by abel
            rw [heq, hdec]
            exact hy
          by_cases hxS : (x : M) ∈ S
          · have hnxS : ((-x : submodTail B) : M) ∈ S := by
              rw [Submodule.coe_neg]
              exact hneg _ hxS
            have hnxAdd : B 0 + ((-x : submodTail B) : M) ∈ S := by
              have heq : B 0 + ((-x : submodTail B) : M) = -((x : M) - B 0) := by
                rw [Submodule.coe_neg]
                abel
              exact heq ▸ hneg _ hsubS
            have hnxT : -x ∈ twinSet B S := (mem_twinSet_iff B S (-x)).mpr ⟨hnxS, hnxAdd⟩
            refine ⟨Sum.inr (Sum.inr (Sum.inr ⟨-x, hnxT⟩)), ?_⟩
            dsimp [f]
            calc -(-(x : M) + B 0) = -B 0 + (x : M) := by abel
              _ = y := hdec
          · have hnoAdd : (x : M) + B 0 ∉ S := fun hadd ↦
              not_add_and_sub_basis_zero_mem B hneg hB hgen hx0 ⟨hadd, hsubS⟩
            have hxP : x ∈ projectedSet B S :=
              (mem_projectedSet_iff B S x).mpr ⟨hx0, Or.inr (Or.inr hsubS)⟩
            refine ⟨Sum.inr (Sum.inl ⟨x, hxP⟩), ?_⟩
            dsimp [f, pick]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxS),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnoAdd), ← hdec]
            abel
  have hne_zero_proj : ∀ x : projectedSet B S, x.1 ≠ 0 :=
    fun x ↦ ((mem_projectedSet_iff B S x.1).mp x.2).1
  have hne_zero_twin : ∀ t : twinSet B S, t.1 ≠ 0 := fun t h ↦
    h0 (by simpa [h] using ((mem_twinSet_iff B S t.1).mp t.2).1)
  have hinj : Function.Injective f := by
    intro a₁ a₂ ha
    have hp := congrArg (tailProj B) ha
    rw [hproj_f a₁, hproj_f a₂] at hp
    rcases a₁ with b₁ | x₁ | t₁ | t₁ <;> rcases a₂ with b₂ | x₂ | t₂ | t₂
    · cases b₁ <;> cases b₂ <;> first | rfl | exact absurd ha hB0_ne_neg |
        exact absurd ha.symm hB0_ne_neg
    · exact absurd hp.symm (hne_zero_proj x₂)
    · exact absurd hp.symm (hne_zero_twin t₂)
    · exact absurd (neg_eq_zero.mp hp.symm) (hne_zero_twin t₂)
    · exact absurd hp (hne_zero_proj x₁)
    · obtain rfl : x₁ = x₂ := Subtype.ext hp
      rfl
    · exfalso
      have hxt : x₁.1 = t₂.1 := hp
      have htS : (t₂.1 : M) ∈ S := ((mem_twinSet_iff B S t₂.1).mp t₂.2).1
      have h0' : B.repr (f (Sum.inr (Sum.inl x₁))) 0 = 0 := by
        dsimp [f]; rw [hxt]; exact (hpick_repr0 t₂.1).1 htS
      have h1' : B.repr (f (Sum.inr (Sum.inr (Sum.inl t₂)))) 0 = 1 := by
        simp [f, (mem_submodTail_iff B (t₂.1 : M)).mp t₂.1.2]
      rw [ha, h1'] at h0'
      omega
    · exfalso
      have hxt : x₁.1 = -t₂.1 := hp
      have hntS : ((-t₂.1 : submodTail B) : M) ∈ S := by
        rw [Submodule.coe_neg]
        exact hneg _ ((mem_twinSet_iff B S t₂.1).mp t₂.2).1
      have h0' : B.repr (f (Sum.inr (Sum.inl x₁))) 0 = 0 := by
        dsimp [f]; rw [hxt]; exact (hpick_repr0 (-t₂.1)).1 hntS
      have hn1' : B.repr (f (Sum.inr (Sum.inr (Sum.inr t₂)))) 0 = -1 := by
        simp [f, (mem_submodTail_iff B (t₂.1 : M)).mp t₂.1.2]
      rw [ha, hn1'] at h0'
      omega
    · exact absurd hp (hne_zero_twin t₁)
    · exfalso
      have hxt : t₁.1 = x₂.1 := hp
      have htS : (t₁.1 : M) ∈ S := ((mem_twinSet_iff B S t₁.1).mp t₁.2).1
      have h0' : B.repr (f (Sum.inr (Sum.inl x₂))) 0 = 0 := by
        dsimp [f]; rw [← hxt]; exact (hpick_repr0 t₁.1).1 htS
      have h1' : B.repr (f (Sum.inr (Sum.inr (Sum.inl t₁)))) 0 = 1 := by
        simp [f, (mem_submodTail_iff B (t₁.1 : M)).mp t₁.1.2]
      rw [← ha, h1'] at h0'
      omega
    · obtain rfl : t₁ = t₂ := Subtype.ext hp
      rfl
    · exfalso
      have h1' : B.repr (f (Sum.inr (Sum.inr (Sum.inl t₁)))) 0 = 1 := by
        simp [f, (mem_submodTail_iff B (t₁.1 : M)).mp t₁.1.2]
      have hn1' : B.repr (f (Sum.inr (Sum.inr (Sum.inr t₂)))) 0 = -1 := by
        simp [f, (mem_submodTail_iff B (t₂.1 : M)).mp t₂.1.2]
      rw [ha, hn1'] at h1'
      omega
    · exact absurd (neg_eq_zero.mp hp) (hne_zero_twin t₁)
    · exfalso
      have hxt : -t₁.1 = x₂.1 := hp
      have hntS : ((-t₁.1 : submodTail B) : M) ∈ S := by
        rw [Submodule.coe_neg]
        exact hneg _ ((mem_twinSet_iff B S t₁.1).mp t₁.2).1
      have h0' : B.repr (f (Sum.inr (Sum.inl x₂))) 0 = 0 := by
        dsimp [f]; rw [← hxt]; exact (hpick_repr0 (-t₁.1)).1 hntS
      have hn1' : B.repr (f (Sum.inr (Sum.inr (Sum.inr t₁)))) 0 = -1 := by
        simp [f, (mem_submodTail_iff B (t₁.1 : M)).mp t₁.1.2]
      rw [← ha, hn1'] at h0'
      omega
    · exfalso
      have hn1' : B.repr (f (Sum.inr (Sum.inr (Sum.inr t₁)))) 0 = -1 := by
        simp [f, (mem_submodTail_iff B (t₁.1 : M)).mp t₁.1.2]
      have h1' : B.repr (f (Sum.inr (Sum.inr (Sum.inl t₂)))) 0 = 1 := by
        simp [f, (mem_submodTail_iff B (t₂.1 : M)).mp t₂.1.2]
      rw [ha, h1'] at hn1'
      omega
    · obtain rfl : t₁ = t₂ := Subtype.ext (neg_injective hp)
      rfl
  have hPfin : (projectedSet B S).Finite := projectedSet_finite B hB hgen
  have hTfin : (twinSet B S).Finite := twinSet_finite B hB hgen
  let _ : Fintype (projectedSet B S) := hPfin.fintype
  let _ : Fintype (twinSet B S) := hTfin.fintype
  conv_lhs => rw [← hrange]
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_bool, Fintype.card_sum, Fintype.card_sum,
    Set.ncard_eq_toFinset_card _ hPfin, Set.Finite.toFinset_eq_toFinset,
    Set.ncard_eq_toFinset_card _ hTfin, Set.Finite.toFinset_eq_toFinset]
  simp only [Set.toFinset_card]
  omega

/-- The projected set `projectedSet B S ⊆ submodTail B` satisfies all five combinatorial
hypotheses in rank `m`. -/
theorem projectedSet_satisfies_hypotheses {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hcard : (m + 1) * (m + 2) ≤ S.ncard)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    (0 : submodTail B) ∉ projectedSet B S ∧
      (∀ x ∈ projectedSet B S, -x ∈ projectedSet B S) ∧
      Module.finrank ℤ (Submodule.span ℤ (projectedSet B S)) = m ∧
      m * (m + 1) ≤ (projectedSet B S).ncard ∧
      (∀ w : Fin m → submodTail B, (∀ i, w i ∈ projectedSet B S) → LinearIndependent ℤ w →
        Submodule.span ℤ (Set.range w) = ⊤) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ((mem_projectedSet_iff B S 0).mp h).1 rfl
  · intro x hx
    rw [mem_projectedSet_iff] at hx ⊢
    refine ⟨neg_ne_zero.mpr hx.1, ?_⟩
    rcases hx.2 with h1 | h2 | h3
    · left
      rw [Submodule.coe_neg]
      exact hneg _ h1
    · right; right
      have heq : ((-x : submodTail B) : M) - B 0 = -((x : M) + B 0) := by
        rw [Submodule.coe_neg]
        abel
      exact heq ▸ hneg _ h2
    · right; left
      have heq : ((-x : submodTail B) : M) + B 0 = -((x : M) - B 0) := by
        rw [Submodule.coe_neg]
        abel
      exact heq ▸ hneg _ h3
  · have htop : Submodule.span ℤ (projectedSet B S) = ⊤ := by
      rw [eq_top_iff, ← (tailBasis B).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ?_
      rw [mem_projectedSet_iff]
      refine ⟨(tailBasis B).linearIndependent.ne_zero i, Or.inl ?_⟩
      rw [coe_tailBasis]
      exact hB i.succ
    rw [htop, finrank_top, finrank_submodTail]
  · have hdecomp := ncard_eq_two_add_projectedSet_add_two_mul_twinSet B h0 hneg hB hgen
    have htwin := ncard_twinSet_le B h0 hneg hB hgen
    nlinarith
  · intro w hw_mem hw_li
    let lift : submodTail B → M := fun x ↦
      if (x : M) ∈ S then (x : M)
      else if (x : M) + B 0 ∈ S then (x : M) + B 0
      else (x : M) - B 0
    have hlift_mem : ∀ i : Fin m, lift (w i) ∈ S := fun i ↦ by
      have hwi := (mem_projectedSet_iff B S (w i)).mp (hw_mem i)
      dsimp [lift]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · rcases hwi.2 with h1' | h2' | h3'
        · exact absurd h1' h1
        · exact absurd h2' h2
        · exact h3'
    have hlift_proj : ∀ i : Fin m, tailProj B (lift (w i)) = w i := fun i ↦ by
      dsimp [lift]
      split_ifs <;> simp [map_add, map_sub]
    let v : Fin (m + 1) → M := Fin.cases (B 0) (fun i ↦ lift (w i))
    have hv_mem : ∀ k : Fin (m + 1), v k ∈ S := fun k ↦ by
      refine Fin.cases ?_ ?_ k
      · exact hB 0
      · exact hlift_mem
    have hv_li : LinearIndependent ℤ v := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      rw [Fin.sum_univ_succ] at hc
      have hproj0 : tailProj B (c 0 • v 0 + ∑ i : Fin m, c i.succ • v i.succ) = 0 := by
        rw [hc, map_zero]
      simp only [v, Fin.cases_zero, Fin.cases_succ, map_add, map_zsmul, map_sum,
        tailProj_zero, smul_zero, zero_add, hlift_proj] at hproj0
      have hc_succ : ∀ i : Fin m, c i.succ = 0 :=
        Fintype.linearIndependent_iff.mp hw_li (fun i ↦ c i.succ) hproj0
      have hc0 : c 0 = 0 := by
        have := Module.Free.of_basis B
        have h0' : c 0 • B 0 = 0 := by
          simpa [v, Fin.cases_zero, hc_succ] using hc
        exact (smul_eq_zero.mp h0').resolve_right (B.linearIndependent.ne_zero 0)
      intro k
      refine Fin.cases hc0 hc_succ k
    have hv_span := hgen v hv_mem hv_li
    rw [eq_top_iff]
    intro z _
    have hzM : (z : M) ∈ Submodule.span ℤ (Set.range v) := by
      rw [hv_span]
      trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hzM ⊢
    obtain ⟨d, hd⟩ := hzM
    refine ⟨fun i ↦ d i.succ, ?_⟩
    have hp := congrArg (tailProj B) hd
    rw [tailProj_coe_submodTail, map_sum, Fin.sum_univ_succ] at hp
    simp only [v, Fin.cases_zero, Fin.cases_succ, map_zsmul, tailProj_zero, smul_zero,
      zero_add, hlift_proj] at hp
    exact hp

end ProjectedSetCardinality

section CorrectedLemmas

variable {M : Type*} [AddCommGroup M]

/-- Given a basis `B` in `S` and `|projectedSet B S| = m (m + 1)`, `|S| = (m + 1)(m + 2)` holds,
the `m` twin-system representatives form a basis of `submodTail B`, and there exists a `ℤ`-basis
`e` of `M` in `S` satisfying `e 0 - e i.succ ∈ S` for all `i : Fin m`. -/
theorem exists_basis_sub_mem_of_projectedSet_ncard {m : ℕ}
    (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hcard : (m + 1) * (m + 2) ≤ S.ncard)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    (hproj_card : (projectedSet B S).ncard = m * (m + 1)) :
    S.ncard = (m + 1) * (m + 2) ∧
      ∃ e : Module.Basis (Fin (m + 1)) ℤ M,
        (∀ k, e k ∈ S) ∧ (∀ i : Fin m, e 0 - e i.succ ∈ S) := by
  have hdecomp := ncard_eq_two_add_projectedSet_add_two_mul_twinSet B h0 hneg hB hgen
  have htwin_le := ncard_twinSet_le B h0 hneg hB hgen
  have hcard_eq : S.ncard = (m + 1) * (m + 2) := by nlinarith
  have htwin_eq : (twinSet B S).ncard = m := by nlinarith
  obtain ⟨b, hb_ext⟩ := exists_tailBasis_extending_twinSet B h0 hneg hB hgen
  have hsub : twinSet B S ⊆ Set.range b := fun x hx ↦ hb_ext x hx
  have hrange_card : (Set.range b).ncard = m := by
    rw [Set.ncard_range_of_injective b.injective, Nat.card_fin]
  have hrange_eq : twinSet B S = Set.range b :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [htwin_eq, hrange_card]) (Set.finite_range b)
  have hb_twin : ∀ i : Fin m, b i ∈ twinSet B S := fun i ↦ by
    rw [hrange_eq]
    exact Set.mem_range_self i
  let v : Fin (m + 1) → M := Fin.cases (B 0) (fun i ↦ -(b i : M))
  have hv_li : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fin.sum_univ_succ] at hc
    have hp : tailProj B (c 0 • v 0 + ∑ i : Fin m, c i.succ • v i.succ) = 0 := by
      rw [hc, map_zero]
    simp only [v, Fin.cases_zero, Fin.cases_succ, map_add, map_zsmul, map_sum,
      tailProj_zero, smul_zero, zero_add, tailProj_coe_submodTail,
      smul_neg, ← neg_smul] at hp
    have hc_succ : ∀ i : Fin m, c i.succ = 0 := fun i ↦
      neg_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ -c j.succ) hp i)
    have hc0 : c 0 = 0 := by
      have := Module.Free.of_basis B
      have h0' : c 0 • B 0 = 0 := by
        simpa [v, Fin.cases_zero, hc_succ] using hc
      exact (smul_eq_zero.mp h0').resolve_right (B.linearIndependent.ne_zero 0)
    intro k
    refine Fin.cases hc0 hc_succ k
  have hv_span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro y _
    have hdec := smul_zero_add_tailProj B y
    rw [← b.sum_repr (tailProj B y), Submodule.coe_sum] at hdec
    rw [← hdec]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have heq : ((b.repr (tailProj B y) i • b i : submodTail B) : M) =
        (-b.repr (tailProj B y) i) • v i.succ := by
      simp [v]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
  let e : Module.Basis (Fin (m + 1)) ℤ M := Module.Basis.mk hv_li hv_span
  have he0 : e 0 = B 0 := by simp [e, v]
  have he_succ : ∀ i : Fin m, e i.succ = -(b i : M) := fun i ↦ by simp [e, v]
  refine ⟨hcard_eq, e, fun k ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.cases ?_ ?_ k
    · rw [he0]
      exact hB 0
    · intro i
      rw [he_succ i]
      exact hneg _ ((mem_twinSet_iff B S (b i)).mp (hb_twin i)).1
  · rw [he0, he_succ i, sub_neg_eq_add]
    exact ((mem_twinSet_iff B S (b i)).mp (hb_twin i)).2

private theorem repr_tail_neg_one_of_repr_zero_eq_one {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {y : M} (hy : y ∈ S) (hy0 : e.repr y 0 = 1) {i : Fin m} (hyi : e.repr y i.succ ≠ 0) :
    e.repr y i.succ = -1 := by
  have hle := abs_le.mp (abs_repr_le_one e he hgen hy i.succ)
  have hpair := eq_or_eq_neg_on_pair_of_ne_zero e he hgen hy (hstar i)
    (Fin.succ_ne_zero i).symm (by rw [hy0]; decide) hyi
    (by simp [Fin.succ_ne_zero]) (by simp [Fin.succ_ne_zero])
  simp only [hy0, map_sub, Module.Basis.repr_self, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm, sub_zero, zero_sub] at hpair
  rcases hpair with ⟨_, h⟩ | ⟨hbad, _⟩ <;> omega

private theorem not_three_tail_of_repr_zero_eq_one {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {y : M} (hy : y ∈ S) (hy0 : e.repr y 0 = 1)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hyi : e.repr y i.succ ≠ 0) (hyj : e.repr y j.succ ≠ 0) (hyk : e.repr y k.succ ≠ 0) :
    False := by
  have ci := repr_tail_neg_one_of_repr_zero_eq_one e he hstar hgen hy hy0 hyi
  have cj := repr_tail_neg_one_of_repr_zero_eq_one e he hstar hgen hy hy0 hyj
  have ck := repr_tail_neg_one_of_repr_zero_eq_one e he hstar hgen hy hy0 hyk
  let rowFn : Fin 4 → Fin (m + 1) := fun a ↦ match a with
    | 0 => 0 | 1 => i.succ | 2 => j.succ | 3 => k.succ
  let row : Fin 4 ↪ Fin (m + 1) := ⟨rowFn, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [rowFn] at hab
    · rfl
    · exact absurd hab (Fin.succ_ne_zero i).symm
    · exact absurd hab (Fin.succ_ne_zero j).symm
    · exact absurd hab (Fin.succ_ne_zero k).symm
    · exact absurd hab (Fin.succ_ne_zero i)
    · rfl
    · exact absurd (Fin.succ_inj.mp hab) hij
    · exact absurd (Fin.succ_inj.mp hab) hik
    · exact absurd hab (Fin.succ_ne_zero j)
    · exact absurd (Fin.succ_inj.mp hab) hij.symm
    · rfl
    · exact absurd (Fin.succ_inj.mp hab) hjk
    · exact absurd hab (Fin.succ_ne_zero k)
    · exact absurd (Fin.succ_inj.mp hab) hik.symm
    · exact absurd (Fin.succ_inj.mp hab) hjk.symm
    · rfl⟩
  let col : Fin 4 → M := fun a ↦ match a with
    | 0 => y | 1 => e 0 - e i.succ | 2 => e 0 - e j.succ | 3 => e 0 - e k.succ
  have hminor : |charMinor e row col| ≤ 1 :=
    abs_charMinor_le_one e he hgen row (fun a ↦ by
      fin_cases a <;> [exact hy; exact hstar i; exact hstar j; exact hstar k])
  let M₄ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b ↦ match a, b with
    | 0, _ => 1
    | _, 0 => -1
    | 1, 1 => -1
    | 2, 2 => -1
    | 3, 3 => -1
    | _, _ => 0
  have hr0 : row 0 = 0 := rfl
  have hr1 : row 1 = i.succ := rfl
  have hr2 : row 2 = j.succ := rfl
  have hr3 : row 3 = k.succ := rfl
  have hmat : (Matrix.of fun a b : Fin 4 ↦ e.repr (col b) (row a)) = M₄ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.of_apply, hr0, hr1, hr2, hr3, col, M₄, hy0, ci, cj, ck,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
        (Fin.succ_injective m).ne hij, (Fin.succ_injective m).ne hij.symm,
        (Fin.succ_injective m).ne hik, (Fin.succ_injective m).ne hik.symm,
        (Fin.succ_injective m).ne hjk, (Fin.succ_injective m).ne hjk.symm]
  rw [charMinor_def, hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four] at hminor
  simp [M₄, Matrix.det_fin_three, Fin.succAbove] at hminor

private theorem not_both_one_of_repr_zero_eq_zero {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {y : M} (hy : y ∈ S) (hy0 : e.repr y 0 = 0)
    {i j : Fin m} (hij : i ≠ j) (hyi : e.repr y i.succ = 1) (hyj : e.repr y j.succ = 1) :
    False := by
  let rowFn : Fin 3 → Fin (m + 1) := fun a ↦ match a with
    | 0 => 0 | 1 => i.succ | 2 => j.succ
  let row : Fin 3 ↪ Fin (m + 1) := ⟨rowFn, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [rowFn] at hab
    · rfl
    · exact absurd hab (Fin.succ_ne_zero i).symm
    · exact absurd hab (Fin.succ_ne_zero j).symm
    · exact absurd hab (Fin.succ_ne_zero i)
    · rfl
    · exact absurd (Fin.succ_inj.mp hab) hij
    · exact absurd hab (Fin.succ_ne_zero j)
    · exact absurd (Fin.succ_inj.mp hab) hij.symm
    · rfl⟩
  let col : Fin 3 → M := fun a ↦ match a with
    | 0 => y | 1 => e 0 - e i.succ | 2 => e 0 - e j.succ
  have hr0 : row 0 = 0 := rfl
  have hr1 : row 1 = i.succ := rfl
  have hr2 : row 2 = j.succ := rfl
  have hc0 : col 0 = y := rfl
  have hc1 : col 1 = e 0 - e i.succ := rfl
  have hc2 : col 2 = e 0 - e j.succ := rfl
  have hminor : |charMinor e row col| ≤ 1 :=
    abs_charMinor_le_one e he hgen row (fun a ↦ by
      fin_cases a <;> [exact hy; exact hstar i; exact hstar j])
  rw [charMinor_def, Matrix.det_fin_three] at hminor
  simp only [Matrix.of_apply, hr0, hr1, hr2, hc0, hc1, hc2, hy0, hyi, hyj,
    map_sub, Module.Basis.repr_self, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm,
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero j),
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm,
    Finsupp.single_eq_of_ne (Fin.succ_injective m |>.ne hij),
    Finsupp.single_eq_of_ne (Fin.succ_injective m |>.ne hij.symm)] at hminor
  norm_num at hminor

private theorem repr_tail_opp_of_repr_zero_eq_zero {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (hneg : ∀ x ∈ S, -x ∈ S) (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {y : M} (hy : y ∈ S) (hy0 : e.repr y 0 = 0)
    {i j : Fin m} (hij : i ≠ j) (hyi : e.repr y i.succ ≠ 0) (hyj : e.repr y j.succ ≠ 0) :
    e.repr y j.succ = -e.repr y i.succ := by
  have hi := abs_le.mp (abs_repr_le_one e he hgen hy i.succ)
  have hj := abs_le.mp (abs_repr_le_one e he hgen hy j.succ)
  by_cases h1 : e.repr y i.succ = 1 ∧ e.repr y j.succ = 1
  · exact False.elim (not_both_one_of_repr_zero_eq_zero e he hstar hgen hy hy0 hij h1.1 h1.2)
  · by_cases hn1 : e.repr y i.succ = -1 ∧ e.repr y j.succ = -1
    · exact False.elim (not_both_one_of_repr_zero_eq_zero e he hstar hgen (hneg y hy)
        (by simp [hy0]) hij (by simp [hn1.1]) (by simp [hn1.2]))
    · omega

private theorem finset_card_le_two_of_ne {α : Type*} (s : Finset α)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a = b ∨ a = c ∨ b = c) :
    s.card ≤ 2 := by
  by_contra hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
  rcases h a ha b hb c hc with rfl | rfl | rfl <;> contradiction

private theorem mem_star_basis_cases {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {y : M} (hy : y ∈ S) :
    y ∈ typeASetOfBasis e ∨
      ∃ i j : Fin m, i < j ∧
        (y = e 0 - e i.succ - e j.succ ∨ y = -(e 0 - e i.succ - e j.succ)) := by
  classical
  have hpos : ∀ {z : M}, z ∈ S → e.repr z 0 = 1 →
      z ∈ typeASetOfBasis e ∨ ∃ i j : Fin m, i < j ∧ z = e 0 - e i.succ - e j.succ := by
    intro z hz hz0
    let supp : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ e.repr z i.succ ≠ 0)
    have hsupp_le : supp.card ≤ 2 := finset_card_le_two_of_ne supp fun a ha b hb c hc ↦ by
      by_contra hne
      push Not at hne
      exact not_three_tail_of_repr_zero_eq_one e he hstar hgen hz hz0 hne.1 hne.2.1 hne.2.2
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    have hsum : z = e 0 + ∑ i ∈ supp, (-1 : ℤ) • e i.succ := by
      conv_lhs => rw [← e.sum_repr z, Fin.sum_univ_succ, hz0, one_smul]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ supp)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [repr_tail_neg_one_of_repr_zero_eq_one e he hstar hgen hz hz0
          (Finset.mem_filter.mp hi).2]
      · intro i _ hi
        have hzi : e.repr z i.succ = 0 := by
          by_contra h
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [hzi]
    rcases (by omega : supp.card = 0 ∨ supp.card = 1 ∨ supp.card = 2) with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty, add_zero] at hsum
      exact Or.inl (hsum ▸ apply_mem_typeASetOfBasis e 0)
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      rw [hi, Finset.sum_singleton, neg_one_smul, ← sub_eq_add_neg] at hsum
      exact Or.inl (hsum ▸ sub_mem_typeASetOfBasis e (Fin.succ_ne_zero i).symm)
    · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc2
      rw [hpair, Finset.sum_pair hab, neg_one_smul, neg_one_smul] at hsum
      have hsum' : z = e 0 - e a.succ - e b.succ := by
        rw [hsum]
        abel
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inr ⟨a, b, hlt, hsum'⟩
      · refine Or.inr ⟨b, a, hgt, ?_⟩
        rw [hsum']
        abel
  rcases repr_zero_cases e he hgen hy with c0 | c0 | c0
  · let supp : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ e.repr y i.succ ≠ 0)
    have hsupp_le : supp.card ≤ 2 := finset_card_le_two_of_ne supp fun a ha b hb c hc ↦ by
      by_contra hne
      push Not at hne
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hc' := (Finset.mem_filter.mp hc).2
      have h1 := repr_tail_opp_of_repr_zero_eq_zero e hneg he hstar hgen hy c0 hne.1 ha' hb'
      have h2 := repr_tail_opp_of_repr_zero_eq_zero e hneg he hstar hgen hy c0 hne.2.1 ha' hc'
      have h3 := repr_tail_opp_of_repr_zero_eq_zero e hneg he hstar hgen hy c0 hne.2.2 hb' hc'
      omega
    have hsum : y = ∑ i ∈ supp, e.repr y i.succ • e i.succ := by
      conv_lhs => rw [← e.sum_repr y, Fin.sum_univ_succ, c0, zero_smul, zero_add]
      rw [← Finset.sum_subset (Finset.subset_univ supp)]
      intro i _ hi
      have hyi : e.repr y i.succ = 0 := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [hyi]
    rcases (by omega : supp.card = 0 ∨ supp.card = 1 ∨ supp.card = 2) with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum
      exact absurd (hsum ▸ hy) h0
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      rw [hi, Finset.sum_singleton] at hsum
      have hi_mem : e.repr y i.succ ≠ 0 := by
        have : i ∈ supp := hi ▸ Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp this).2
      have hle := abs_le.mp (abs_repr_le_one e he hgen hy i.succ)
      rcases (by omega : e.repr y i.succ = 1 ∨ e.repr y i.succ = -1) with h1 | hn1
      · rw [h1, one_smul] at hsum
        exact Or.inl (hsum ▸ apply_mem_typeASetOfBasis e i.succ)
      · rw [hn1, neg_one_smul] at hsum
        exact Or.inl (hsum ▸ neg_apply_mem_typeASetOfBasis e i.succ)
    · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc2
      rw [hpair, Finset.sum_pair hab] at hsum
      have ha_supp : a ∈ supp := by rw [hpair]; exact Finset.mem_insert_self a {b}
      have hb_supp : b ∈ supp := by
        rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have ha_mem : e.repr y a.succ ≠ 0 := (Finset.mem_filter.mp ha_supp).2
      have hb_mem : e.repr y b.succ ≠ 0 := (Finset.mem_filter.mp hb_supp).2
      have hopp := repr_tail_opp_of_repr_zero_eq_zero e hneg he hstar hgen hy c0 hab ha_mem hb_mem
      have hle := abs_le.mp (abs_repr_le_one e he hgen hy a.succ)
      rcases (by omega : e.repr y a.succ = 1 ∨ e.repr y a.succ = -1) with h1 | hn1
      · have hb_val : e.repr y b.succ = -1 := by omega
        rw [h1, hb_val, one_smul, neg_one_smul, ← sub_eq_add_neg] at hsum
        exact Or.inl (hsum ▸ sub_mem_typeASetOfBasis e (Fin.succ_injective m |>.ne hab))
      · have hb_val : e.repr y b.succ = 1 := by omega
        rw [hn1, hb_val, one_smul, neg_one_smul, neg_add_eq_sub] at hsum
        exact Or.inl (hsum ▸ sub_mem_typeASetOfBasis e (Fin.succ_injective m |>.ne hab.symm))
  · rcases hpos hy c0 with h | ⟨i, j, hij, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, j, hij, Or.inl rfl⟩
  · rcases hpos (hneg y hy) (by simp [c0]) with h | ⟨i, j, hij, h⟩
    · exact Or.inl (neg_neg y ▸ neg_mem_typeASetOfBasis e h)
    · exact Or.inr ⟨i, j, hij, Or.inr (neg_eq_iff_eq_neg.mp h)⟩

/-- In a basis `e` of `M` in `S` with `e 0 - e i.succ ∈ S` for all `i : Fin m`, every element of
`S` belongs either to `typeASetOfBasis e` or to `{±(e 0 - e i.succ - e j.succ) | i < j}`, and
when `(m + 1) * (m + 2) ≤ S.ncard`, each index pair `i < j` in `Fin m` contributes exclusively
one antipodal pair: `e i.succ - e j.succ ∈ S ↔ e 0 - e i.succ - e j.succ ∉ S`. -/
theorem classification_of_basis_with_star {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hcard : (m + 1) * (m + 2) ≤ S.ncard)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    (∀ y ∈ S, y ∈ typeASetOfBasis e ∨
      ∃ i j : Fin m, i < j ∧
        (y = e 0 - e i.succ - e j.succ ∨ y = -(e 0 - e i.succ - e j.succ))) ∧
      (∀ i j : Fin m, i < j →
        (e i.succ - e j.succ ∈ S ↔ e 0 - e i.succ - e j.succ ∉ S)) := by
  classical
  have hclass : ∀ y ∈ S, y ∈ typeASetOfBasis e ∨
      ∃ i j : Fin m, i < j ∧
        (y = e 0 - e i.succ - e j.succ ∨ y = -(e 0 - e i.succ - e j.succ)) :=
    fun y hy ↦ mem_star_basis_cases e h0 hneg he hstar hgen hy
  have hnot_both : ∀ i j : Fin m, i < j →
      ¬ (e i.succ - e j.succ ∈ S ∧ e 0 - e i.succ - e j.succ ∈ S) := by
    intro i j hij ⟨h1, h2⟩
    have hij' : i.succ ≠ j.succ := (Fin.succ_injective m).ne hij.ne
    have hpair := eq_or_eq_neg_on_pair_of_ne_zero e he hgen h1 h2 hij'
      (by simp [hij'.symm]) (by simp [hij'])
      (by simp [Fin.succ_ne_zero, hij'.symm]) (by simp [Fin.succ_ne_zero, hij'])
    simp only [map_sub, Module.Basis.repr_self, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij', Finsupp.single_eq_of_ne hij'.symm,
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero j),
      sub_zero, zero_sub] at hpair
    rcases hpair with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  let P := {p : Fin m × Fin m // p.1 < p.2}
  let g : (Bool × Fin (m + 1)) ⊕ (Bool × Fin m) ⊕ (Bool × P) → M := fun a ↦ match a with
    | Sum.inl (b, k) => if b then e k else -e k
    | Sum.inr (Sum.inl (b, i)) => if b then e 0 - e i.succ else -(e 0 - e i.succ)
    | Sum.inr (Sum.inr (b, p)) =>
        let w := if e p.1.1.succ - e p.1.2.succ ∈ S then
          e p.1.1.succ - e p.1.2.succ
        else
          e 0 - e p.1.1.succ - e p.1.2.succ
        if b then w else -w
  have hS_sub : S ⊆ Set.range g := by
    intro y hy
    rcases hclass y hy with hA | ⟨i, j, hij, rfl | rfl⟩
    · rw [mem_typeASetOfBasis_iff] at hA
      rcases hA with ⟨k, rfl | rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
      · exact ⟨Sum.inl (true, k), by simp [g]⟩
      · exact ⟨Sum.inl (false, k), by simp [g]⟩
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
          exact ⟨Sum.inr (Sum.inl (true, j)), by simp [g]⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
          have hij : i < j := Fin.succ_lt_succ_iff.mp hab
          have hmem : e i.succ - e j.succ ∈ S := hy
          exact ⟨Sum.inr (Sum.inr (true, ⟨(i, j), hij⟩)), by simp [g, hmem]⟩
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
          exact ⟨Sum.inr (Sum.inl (false, j)), by simp [g]⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
          have hij : i < j := Fin.succ_lt_succ_iff.mp hab
          have hmem : e i.succ - e j.succ ∈ S := neg_neg (e i.succ - e j.succ) ▸ hneg _ hy
          exact ⟨Sum.inr (Sum.inr (false, ⟨(i, j), hij⟩)), by simp [g, hmem]⟩
    · have hno : e i.succ - e j.succ ∉ S := fun h ↦ hnot_both i j hij ⟨h, hy⟩
      exact ⟨Sum.inr (Sum.inr (true, ⟨(i, j), hij⟩)), by simp [g, hno]⟩
    · have hy' : e 0 - e i.succ - e j.succ ∈ S :=
        neg_neg (e 0 - e i.succ - e j.succ) ▸ hneg _ hy
      have hno : e i.succ - e j.succ ∉ S := fun h ↦ hnot_both i j hij ⟨h, hy'⟩
      exact ⟨Sum.inr (Sum.inr (false, ⟨(i, j), hij⟩)), by simp [g, hno]⟩
  have hcard_dom : Fintype.card ((Bool × Fin (m + 1)) ⊕ (Bool × Fin m) ⊕ (Bool × P)) =
      (m + 1) * (m + 2) := by
    let ePairs : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} ≃ Fin m ⊕ P :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
          Fin.cases (fun h : (0 : Fin (m + 1)) < b ↦
              Sum.inl (b.pred (ne_of_gt (pos_of_gt h))))
            (fun r (h : r.succ < b) ↦
              Sum.inr ⟨(r, b.pred (ne_of_gt (pos_of_gt h))), by
                rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
                exact h⟩)
            a hab
        invFun := fun s ↦ match s with
          | Sum.inl j => ⟨(0, j.succ), Fin.succ_pos j⟩
          | Sum.inr ⟨⟨i, j⟩, hij⟩ => ⟨(i.succ, j.succ), Fin.succ_lt_succ_iff.mpr hij⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨r, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨s, rfl⟩ <;> simp at hab ⊢
        right_inv := fun s ↦ by
          rcases s with j | ⟨⟨i, j⟩, hij⟩ <;> simp }
    have h1 : Fintype.card {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} =
        m + Fintype.card P := by
      rw [Fintype.card_congr ePairs, Fintype.card_sum, Fintype.card_fin]
    have h2 : 2 * Fintype.card {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} +
        2 * (m + 1) = (m + 1) * (m + 2) := by
      let Q := {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2}
      let eGrid : Q ⊕ Q ⊕ Fin (m + 1) ≃ Fin (m + 1) × Fin (m + 1) :=
        { toFun := fun s ↦ match s with
            | Sum.inl q => q.1
            | Sum.inr (Sum.inl q) => (q.1.2, q.1.1)
            | Sum.inr (Sum.inr a) => (a, a)
          invFun := fun p ↦
            if hlt : p.1 < p.2 then Sum.inl ⟨p, hlt⟩
            else if hgt : p.2 < p.1 then Sum.inr (Sum.inl ⟨(p.2, p.1), hgt⟩)
            else Sum.inr (Sum.inr p.1)
          left_inv := fun s ↦ by
            rcases s with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ | a
            · simp [hab]
            · simp [hab, lt_asymm hab]
            · simp
          right_inv := fun ⟨a, b⟩ ↦ by
            dsimp
            split_ifs with hlt hgt
            · rfl
            · rfl
            · obtain rfl : a = b := le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
              rfl }
      have hgrid := Fintype.card_congr eGrid
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hgrid
      nlinarith
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    omega
  have hS_eq : S = Set.range g := by
    refine Set.eq_of_subset_of_ncard_le hS_sub ?_ (Set.finite_range g)
    have hle : (Set.range g).ncard ≤ (m + 1) * (m + 2) := by
      have himg : (g '' Set.univ).ncard ≤ (Set.univ : Set _).ncard := Set.ncard_image_le
      rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, hcard_dom] at himg
      exact himg
    exact hle.trans hcard
  refine ⟨hclass, fun i j hij ↦ ?_⟩
  constructor
  · intro h1 h2
    exact hnot_both i j hij ⟨h1, h2⟩
  · intro hno
    have hmem : g (Sum.inr (Sum.inr (true, ⟨(i, j), hij⟩))) ∈ S :=
      hS_eq ▸ ⟨Sum.inr (Sum.inr (true, ⟨(i, j), hij⟩)), rfl⟩
    dsimp [g] at hmem
    split_ifs at hmem with h1
    · exact h1
    · exact absurd hmem hno

/-- The `(a, b)` entry (`a ≤ b`) in the upper-triangular root arrangement associated with a
basis `e` and subset `S`. -/
noncomputable def arrangeTableEntry {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (S : Set M) (a b : Fin (m + 1)) : M := by
  classical
  exact if a = b then e a
    else if a = 0 then e 0 - e b
    else if a < b then
      if e a - e b ∈ S then e a - e b else e 0 - e a - e b
    else 0

/-- Definitional unfolding of `arrangeTableEntry`. -/
theorem arrangeTableEntry_def {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (S : Set M) (a b : Fin (m + 1)) :
    arrangeTableEntry e S a b =
      have := Classical.propDecidable (e a - e b ∈ S)
      if a = b then e a
      else if a = 0 then e 0 - e b
      else if a < b then
        if e a - e b ∈ S then e a - e b else e 0 - e a - e b
      else 0 := by
  rfl

/-- Diagonal entries of `arrangeTableEntry` equal the basis vectors `e a`. -/
@[simp]
theorem arrangeTableEntry_self {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (S : Set M) (a : Fin (m + 1)) :
    arrangeTableEntry e S a a = e a := by
  simp [arrangeTableEntry]

/-- Off-diagonal entries in the first row (`a = 0, b = i.succ`) equal `e 0 - e i.succ`. -/
@[simp]
theorem arrangeTableEntry_zero_succ {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (S : Set M) (i : Fin m) :
    arrangeTableEntry e S 0 i.succ = e 0 - e i.succ := by
  simp [arrangeTableEntry, (Fin.succ_ne_zero i).symm]

/-- Strict upper-triangular entry (`0 < i + 1 < j + 1`) when `e i.succ - e j.succ ∈ S`. -/
theorem arrangeTableEntry_succ_succ_of_mem {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (S : Set M) {i j : Fin m} (hij : i < j)
    (hmem : e i.succ - e j.succ ∈ S) :
    arrangeTableEntry e S i.succ j.succ = e i.succ - e j.succ := by
  classical
  have hlt : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
  simp [arrangeTableEntry, hlt.ne, Fin.succ_ne_zero, hlt, hmem]

/-- Strict upper-triangular entry (`0 < i + 1 < j + 1`) when `e i.succ - e j.succ ∉ S`. -/
theorem arrangeTableEntry_succ_succ_of_notMem {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M)
    (S : Set M) {i j : Fin m} (hij : i < j)
    (hmem : e i.succ - e j.succ ∉ S) :
    arrangeTableEntry e S i.succ j.succ = e 0 - e i.succ - e j.succ := by
  classical
  have hlt : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
  simp [arrangeTableEntry, hlt.ne, Fin.succ_ne_zero, hlt, hmem]

/-- Every upper-triangular entry (`a ≤ b`) of `arrangeTableEntry e S` belongs to `S`. -/
theorem arrangeTableEntry_mem {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hcard : (m + 1) * (m + 2) ≤ S.ncard)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {a b : Fin (m + 1)} (hab : a ≤ b) :
    arrangeTableEntry e S a b ∈ S := by
  have hxor := (classification_of_basis_with_star e h0 hneg he hstar hcard hgen).2
  by_cases heq : a = b
  · subst heq
    rw [arrangeTableEntry_self]
    exact he a
  · have hlt : a < b := lt_of_le_of_ne hab heq
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt)
      rw [arrangeTableEntry_zero_succ]
      exact hstar j
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hlt))
      have hij : i < j := Fin.succ_lt_succ_iff.mp hlt
      by_cases h1 : e i.succ - e j.succ ∈ S
      · rw [arrangeTableEntry_succ_succ_of_mem e S hij h1]
        exact h1
      · rw [arrangeTableEntry_succ_succ_of_notMem e S hij h1]
        by_contra h2
        exact h1 ((hxor i j hij).mpr h2)

/-- The signed upper-triangular entries `± arrangeTableEntry e S a b` (`a ≤ b`) exhaust `S`. -/
theorem eq_setOf_arrangeTableEntry {m : ℕ} (e : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin m, e 0 - e i.succ ∈ S)
    (hcard : (m + 1) * (m + 2) ≤ S.ncard)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S = {x | ∃ a b : Fin (m + 1), a ≤ b ∧
      (x = arrangeTableEntry e S a b ∨ x = -arrangeTableEntry e S a b)} := by
  obtain ⟨hclass, hxor⟩ := classification_of_basis_with_star e h0 hneg he hstar hcard hgen
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · rcases hclass x hx with hA | ⟨i, j, hij, rfl | rfl⟩
    · rw [mem_typeASetOfBasis_iff] at hA
      rcases hA with ⟨k, rfl | rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
      · exact ⟨k, k, le_rfl, Or.inl (arrangeTableEntry_self e S k).symm⟩
      · exact ⟨k, k, le_rfl, Or.inr (congrArg Neg.neg (arrangeTableEntry_self e S k).symm)⟩
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hab)
          exact ⟨0, j.succ, hab.le, Or.inl (arrangeTableEntry_zero_succ e S j).symm⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
          have hij : i < j := Fin.succ_lt_succ_iff.mp hab
          exact ⟨i.succ, j.succ, hab.le,
            Or.inl (arrangeTableEntry_succ_succ_of_mem e S hij hx).symm⟩
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hab)
          exact ⟨0, j.succ, hab.le,
            Or.inr (congrArg Neg.neg (arrangeTableEntry_zero_succ e S j).symm)⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
          have hij : i < j := Fin.succ_lt_succ_iff.mp hab
          have hmem : e i.succ - e j.succ ∈ S := neg_neg (e i.succ - e j.succ) ▸ hneg _ hx
          exact ⟨i.succ, j.succ, hab.le,
            Or.inr (congrArg Neg.neg (arrangeTableEntry_succ_succ_of_mem e S hij hmem).symm)⟩
    · have hnot : e i.succ - e j.succ ∉ S := fun h ↦ (hxor i j hij).mp h hx
      exact ⟨i.succ, j.succ, (Fin.succ_lt_succ_iff.mpr hij).le,
        Or.inl (arrangeTableEntry_succ_succ_of_notMem e S hij hnot).symm⟩
    · have hx' : e 0 - e i.succ - e j.succ ∈ S :=
        neg_neg (e 0 - e i.succ - e j.succ) ▸ hneg _ hx
      have hnot : e i.succ - e j.succ ∉ S := fun h ↦ (hxor i j hij).mp h hx'
      exact ⟨i.succ, j.succ, (Fin.succ_lt_succ_iff.mpr hij).le,
        Or.inr (congrArg Neg.neg (arrangeTableEntry_succ_succ_of_notMem e S hij hnot).symm)⟩
  · rintro x ⟨a, b, hab, rfl | rfl⟩
    · exact arrangeTableEntry_mem e h0 hneg he hstar hcard hgen hab
    · exact hneg _ (arrangeTableEntry_mem e h0 hneg he hstar hcard hgen hab)

end CorrectedLemmas

section SimultaneousSwap

variable {M : Type*} [AddCommGroup M]

/-- Simultaneous basis swap `e_j ↦ e_0 - e_j` for all `j ∈ {1, …, m - 1}` such that
`e_j - e_m ∉ S`, aligning the differences with the last basis vector. -/
noncomputable def swapLastBasis {p : ℕ} (e : Module.Basis (Fin (p + 3)) ℤ M)
    (S : Set M) :
    Module.Basis (Fin (p + 3)) ℤ M := by
  classical
  let last : Fin (p + 2) := Fin.last (p + 1)
  let target : Fin (p + 3) → M := Fin.cases (e 0) fun i : Fin (p + 2) ↦
    if i = last then e (Fin.succ last)
    else if e i.succ - e (Fin.succ last) ∈ S then e i.succ
    else e 0 - e i.succ
  let f : M →ₗ[ℤ] M := e.constr ℤ target
  have hff : f.comp f = LinearMap.id := by
    apply e.ext
    intro k
    refine Fin.cases ?_ ?_ k
    · simp [f, target]
    · intro i
      by_cases hil : i = last
      · simp [f, target, hil]
      · by_cases hmem : e i.succ - e (Fin.succ last) ∈ S
        · simp [f, target, hil, hmem]
        · dsimp [Function.comp]
          have h1 : f (e i.succ) = e 0 - e i.succ := by simp [f, target, hil, hmem]
          have h0' : f (e 0) = e 0 := by simp [f, target]
          rw [h1, map_sub, h0', h1, sub_sub_cancel]
  exact e.map (LinearEquiv.ofLinearMap f f hff hff)

@[simp]
theorem swapLastBasis_zero {p : ℕ} (e : Module.Basis (Fin (p + 3)) ℤ M)
    (S : Set M) :
    swapLastBasis e S 0 = e 0 := by
  simp [swapLastBasis]

theorem swapLastBasis_last {p : ℕ} (e : Module.Basis (Fin (p + 3)) ℤ M)
    (S : Set M) :
    swapLastBasis e S (Fin.succ (Fin.last (p + 1))) = e (Fin.succ (Fin.last (p + 1))) := by
  unfold swapLastBasis
  rw [Module.Basis.map_apply]
  change (e.constr ℤ _) (e (Fin.succ (Fin.last (p + 1)))) = _
  rw [Module.Basis.constr_basis, Fin.cases_succ]
  simp

/-- Evaluation of `swapLastBasis e S` at non-last positive indices: returns `e i.succ` when
`e i.succ - e (Fin.succ (Fin.last (p + 1))) ∈ S` and `e 0 - e i.succ` otherwise. -/
theorem swapLastBasis_succ_of_ne_mem {p : ℕ} (e : Module.Basis (Fin (p + 3)) ℤ M)
    (S : Set M) {i : Fin (p + 2)} (hi : i ≠ Fin.last (p + 1))
    (hmem : e i.succ - e (Fin.succ (Fin.last (p + 1))) ∈ S) :
    swapLastBasis e S i.succ = e i.succ := by
  classical
  unfold swapLastBasis
  rw [Module.Basis.map_apply]
  change (e.constr ℤ _) (e i.succ) = _
  rw [Module.Basis.constr_basis, Fin.cases_succ]
  simp only [hi, ↓reduceIte]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h

/-- Evaluation of `swapLastBasis e S` at non-last positive indices when
`e i.succ - e (Fin.succ (Fin.last (p + 1))) ∉ S`. -/
theorem swapLastBasis_succ_of_ne_notMem {p : ℕ} (e : Module.Basis (Fin (p + 3)) ℤ M)
    (S : Set M) {i : Fin (p + 2)} (hi : i ≠ Fin.last (p + 1))
    (hmem : e i.succ - e (Fin.succ (Fin.last (p + 1))) ∉ S) :
    swapLastBasis e S i.succ = e 0 - e i.succ := by
  classical
  unfold swapLastBasis
  rw [Module.Basis.map_apply]
  change (e.constr ℤ _) (e i.succ) = _
  rw [Module.Basis.constr_basis, Fin.cases_succ]
  simp only [hi, ↓reduceIte]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hmem

private theorem swapLastBasis_typeASet {p : ℕ} (e : Module.Basis (Fin (p + 3)) ℤ M)
    {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (he : ∀ k, e k ∈ S) (hstar : ∀ i : Fin (p + 2), e 0 - e i.succ ∈ S)
    (hcard : (p + 3) * (p + 4) ≤ S.ncard)
    (hgen : ∀ v : Fin (p + 3) → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    (∀ k, swapLastBasis e S k ∈ S) ∧ S = typeASetOfBasis (swapLastBasis e S) := by
  have hxor := (classification_of_basis_with_star e h0 hneg he hstar hcard hgen).2
  let last : Fin (p + 2) := Fin.last (p + 1)
  let e' := swapLastBasis e S
  have he' : ∀ k, e' k ∈ S := fun k ↦ by
    refine Fin.cases ?_ ?_ k
    · rw [swapLastBasis_zero]
      exact he 0
    · intro i
      by_cases hil : i = last
      · subst hil
        rw [swapLastBasis_last]
        exact he (Fin.succ last)
      · by_cases hmem : e i.succ - e (Fin.succ last) ∈ S
        · rw [swapLastBasis_succ_of_ne_mem e S hil hmem]
          exact he i.succ
        · rw [swapLastBasis_succ_of_ne_notMem e S hil hmem]
          exact hstar i
  have hstar' : ∀ i : Fin (p + 2), e' 0 - e' i.succ ∈ S := fun i ↦ by
    rw [swapLastBasis_zero]
    by_cases hil : i = last
    · subst hil
      rw [swapLastBasis_last]
      exact hstar last
    · by_cases hmem : e i.succ - e (Fin.succ last) ∈ S
      · rw [swapLastBasis_succ_of_ne_mem e S hil hmem]
        exact hstar i
      · rw [swapLastBasis_succ_of_ne_notMem e S hil hmem, sub_sub_cancel]
        exact he i.succ
  have hlast_col : ∀ i : Fin (p + 2), i < last → e' i.succ - e' (Fin.succ last) ∈ S :=
    fun i hil ↦ by
      rw [swapLastBasis_last]
      by_cases hmem : e i.succ - e (Fin.succ last) ∈ S
      · rw [swapLastBasis_succ_of_ne_mem e S hil.ne hmem]
        exact hmem
      · rw [swapLastBasis_succ_of_ne_notMem e S hil.ne hmem]
        have h3 : e 0 - e i.succ - e (Fin.succ last) ∈ S := by
          by_contra hno
          exact hmem ((hxor i last hil).mpr hno)
        exact h3
  obtain ⟨hclass', hxor'⟩ := classification_of_basis_with_star e' h0 hneg he' hstar' hcard hgen
  have hall_sub : ∀ i j : Fin (p + 2), i < j → e' i.succ - e' j.succ ∈ S := by
    intro i j hij
    by_cases hjl : j = last
    · subst hjl
      exact hlast_col i hij
    · have hjlt : j < last := lt_of_le_of_ne (Fin.le_last j) hjl
      have hilt : i < last := lt_trans hij hjlt
      by_contra hno
      have h3 : e' 0 - e' i.succ - e' j.succ ∈ S := by
        by_contra h3'
        exact hno ((hxor' i j hij).mpr h3')
      have h1 : e' i.succ - e' (Fin.succ last) ∈ S := hlast_col i hilt
      have h2 : e' j.succ - e' (Fin.succ last) ∈ S := hlast_col j hjlt
      let rowFn : Fin 3 → Fin (p + 3) := fun a ↦ match a with
        | 0 => i.succ | 1 => j.succ | 2 => Fin.succ last
      let row : Fin 3 ↪ Fin (p + 3) := ⟨rowFn, fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp [rowFn] at hab
        · rfl
        · exact absurd (Fin.succ_inj.mp hab) hij.ne
        · exact absurd (Fin.succ_inj.mp hab) hilt.ne
        · exact absurd (Fin.succ_inj.mp hab) hij.ne'
        · rfl
        · exact absurd (Fin.succ_inj.mp hab) hjlt.ne
        · exact absurd (Fin.succ_inj.mp hab) hilt.ne'
        · exact absurd (Fin.succ_inj.mp hab) hjlt.ne'
        · rfl⟩
      let col : Fin 3 → M := fun a ↦ match a with
        | 0 => e' 0 - e' i.succ - e' j.succ
        | 1 => e' i.succ - e' (Fin.succ last)
        | 2 => e' j.succ - e' (Fin.succ last)
      have hr0 : row 0 = i.succ := rfl
      have hr1 : row 1 = j.succ := rfl
      have hr2 : row 2 = Fin.succ last := rfl
      have hc0 : col 0 = e' 0 - e' i.succ - e' j.succ := rfl
      have hc1 : col 1 = e' i.succ - e' (Fin.succ last) := rfl
      have hc2 : col 2 = e' j.succ - e' (Fin.succ last) := rfl
      have hminor : |charMinor e' row col| ≤ 1 :=
        abs_charMinor_le_one e' he' hgen row (fun a ↦ by
          fin_cases a <;> [exact h3; exact h1; exact h2])
      rw [charMinor_def, Matrix.det_fin_three] at hminor
      simp only [Matrix.of_apply, hr0, hr1, hr2, hc0, hc1, hc2,
        map_sub, Module.Basis.repr_self, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.succ_injective (p + 2) |>.ne hij.ne),
        Finsupp.single_eq_of_ne (Fin.succ_injective (p + 2) |>.ne hij.ne'),
        Finsupp.single_eq_of_ne (Fin.succ_injective (p + 2) |>.ne hilt.ne),
        Finsupp.single_eq_of_ne (Fin.succ_injective (p + 2) |>.ne hilt.ne'),
        Finsupp.single_eq_of_ne (Fin.succ_injective (p + 2) |>.ne hjlt.ne),
        Finsupp.single_eq_of_ne (Fin.succ_injective (p + 2) |>.ne hjlt.ne'),
        sub_zero, zero_sub] at hminor
      norm_num at hminor
  refine ⟨he', Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
  · rcases hclass' y hy with hA | ⟨i, j, hij, rfl | rfl⟩
    · exact hA
    · exact absurd hy ((hxor' i j hij).mp (hall_sub i j hij))
    · have hy' : e' 0 - e' i.succ - e' j.succ ∈ S :=
        neg_neg (e' 0 - e' i.succ - e' j.succ) ▸ hneg _ hy
      exact absurd hy' ((hxor' i j hij).mp (hall_sub i j hij))
  · rw [mem_typeASetOfBasis_iff] at hy
    rcases hy with ⟨k, rfl | rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
    · exact he' k
    · exact hneg _ (he' k)
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
        exact hstar' j
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
        exact hall_sub i j (Fin.succ_lt_succ_iff.mp hab)
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
        exact hneg _ (hstar' j)
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (pos_of_gt hab))
        exact hneg _ (hall_sub i j (Fin.succ_lt_succ_iff.mp hab))

end SimultaneousSwap

section MainTheorem

private theorem ncard_eq_of_hypotheses {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {n : ℕ} (hrank : Module.finrank ℤ M = n) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = n)
    (hcard : n * (n + 1) ≤ S.ncard)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = n * (n + 1) := by
  induction n generalizing M with
  | zero =>
    exact (typeACharacterization_zero hrank h0 hneg hspan hgen).1
  | succ m ih =>
    obtain ⟨B, hB⟩ := exists_basis_mem_of_hypotheses hrank hspan hgen
    obtain ⟨hp0, hpneg, hpspan, hpcard, hpgen⟩ :=
      projectedSet_satisfies_hypotheses B h0 hneg hB hcard hgen
    have hproj_card := ih (finrank_submodTail B) hp0 hpneg hpspan hpcard hpgen
    exact (exists_basis_sub_mem_of_projectedSet_ncard B h0 hneg hB hcard hgen hproj_card).1

/-- Under the five combinatorial hypotheses on a free `ℤ`-module `M` of positive rank `m + 1`,
`S` has cardinality `(m + 1) * (m + 2)` and contains a `ℤ`-basis `e` of `M` such that
`e 0 - e i.succ ∈ S` for every `i : Fin m`. -/
theorem exists_basis_sub_mem {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {m : ℕ} (hrank : Module.finrank ℤ M = m + 1) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = m + 1)
    (hcard : (m + 1) * (m + 2) ≤ S.ncard)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = (m + 1) * (m + 2) ∧
      ∃ e : Module.Basis (Fin (m + 1)) ℤ M,
        (∀ k, e k ∈ S) ∧ (∀ i : Fin m, e 0 - e i.succ ∈ S) := by
  obtain ⟨B, hB⟩ := exists_basis_mem_of_hypotheses hrank hspan hgen
  obtain ⟨hp0, hpneg, hpspan, hpcard, hpgen⟩ :=
    projectedSet_satisfies_hypotheses B h0 hneg hB hcard hgen
  have hproj_card :=
    ncard_eq_of_hypotheses (finrank_submodTail B) hp0 hpneg hpspan hpcard hpgen
  exact exists_basis_sub_mem_of_projectedSet_ncard B h0 hneg hB hcard hgen hproj_card

/-- **Combinatorial characterization of type-`A_n` minimal vectors**:
Let `M` be a free `ℤ`-module of rank `n` and `S ⊆ M` satisfy:
1. `0 ∉ S`;
2. `x ∈ S → -x ∈ S`;
3. `Submodule.span ℤ S` has rank `n`;
4. `n * (n + 1) ≤ S.ncard`;
5. every `n` `ℤ`-linearly independent elements of `S` generate `M`.
Then `S.ncard = n * (n + 1)`, every half-system `H` of `S` has cardinality `n * (n + 1) / 2`,
and there exists a `ℤ`-basis `e : Module.Basis (Fin n) ℤ M` of `M` contained in `S` such that
`S = {±e_i} ∪ {±(e_i - e_j) | i < j}`. -/
theorem typeACharacterization {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {n : ℕ} (hrank : Module.finrank ℤ M = n) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = n)
    (hcard : n * (n + 1) ≤ S.ncard)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = n * (n + 1) ∧
      (∀ H : Set M, IsHalfSystem S H → H.ncard = n * (n + 1) / 2) ∧
      ∃ e : Module.Basis (Fin n) ℤ M, (∀ i, e i ∈ S) ∧ S = typeASetOfBasis e := by
  rcases n with _ | m
  · exact typeACharacterization_zero hrank h0 hneg hspan hgen
  · obtain ⟨hcard_eq, e, he, hstar⟩ :=
      exists_basis_sub_mem hrank h0 hneg hspan hcard hgen
    refine ⟨hcard_eq, fun H hH ↦ ?_, ?_⟩
    · have hmul := hH.ncard_eq_two_mul hneg
      rw [hcard_eq] at hmul
      change H.ncard = (m + 1) * (m + 2) / 2
      omega
    · rcases m with _ | m'
      · obtain ⟨hclass, _⟩ := classification_of_basis_with_star e h0 hneg he hstar hcard hgen
        refine ⟨e, he, Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
        · rcases hclass y hy with hA | ⟨i, _, _, _⟩
          · exact hA
          · exact Fin.elim0 i
        · rw [mem_typeASetOfBasis_iff] at hy
          rcases hy with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, _⟩
          · exact he i
          · exact hneg _ (he i)
          · exfalso; omega
      · rcases m' with _ | p
        · obtain ⟨hclass, _⟩ := classification_of_basis_with_star e h0 hneg he hstar hcard hgen
          refine ⟨e, he, Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
          · rcases hclass y hy with hA | ⟨i, j, hij, _⟩
            · exact hA
            · fin_cases i; fin_cases j; exact absurd hij (by decide)
          · rw [mem_typeASetOfBasis_iff] at hy
            rcases hy with ⟨i, rfl | rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
            · exact he i
            · exact hneg _ (he i)
            · fin_cases a <;> fin_cases b <;> dsimp <;>
                first | exact absurd hab (by decide) | exact hstar 0
            · fin_cases a <;> fin_cases b <;> dsimp <;>
                first | exact absurd hab (by decide) | exact hneg _ (hstar 0)
        · exact ⟨swapLastBasis e S,
            swapLastBasis_typeASet e h0 hneg he hstar hcard hgen⟩

/-- Companion formulation of the combinatorial characterization explicitly exhibiting both a
half-system of cardinality `n * (n + 1) / 2` and the type-`A_n` root basis. -/
theorem exists_halfSystem_card_and_basis {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {n : ℕ} (hrank : Module.finrank ℤ M = n) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = n)
    (hcard : n * (n + 1) ≤ S.ncard)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = n * (n + 1) ∧
      (∃ H : Set M, IsHalfSystem S H ∧ H.ncard = n * (n + 1) / 2) ∧
      ∃ e : Module.Basis (Fin n) ℤ M, (∀ i, e i ∈ S) ∧ S = typeASetOfBasis e := by
  obtain ⟨hcard_eq, hhalf, he⟩ := typeACharacterization hrank h0 hneg hspan hcard hgen
  obtain ⟨H, hH⟩ := exists_isHalfSystem h0 hneg (fun _ hx ↦ ne_neg_of_ne_zero hx)
  exact ⟨hcard_eq, ⟨H, hH, hhalf H hH⟩, he⟩

end MainTheorem

end Papers.arxiv_2307_00512
