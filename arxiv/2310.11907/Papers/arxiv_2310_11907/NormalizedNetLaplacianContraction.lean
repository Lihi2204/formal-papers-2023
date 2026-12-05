/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Title: Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed
Graphs
Authors: Satyam Guragain, Ravi Srivastava
Source: arXiv:2310.11907 (2023-10-18), https://arxiv.org/abs/2310.11907
Copyright: Copyright (c) 2023 Satyam Guragain, Ravi Srivastava
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2310_11907.NormalizedNetLaplacian

/-!
# Normalized Net-Laplacian Vertex-Contraction Interlacing of Signed Graphs

This module formalizes Subsection 4.1 (`\label{sec4}`, lines 466–497) of Guragain and Srivastava
(`arXiv:2310.11907`, `main.tex`), establishing normalized
net-Laplacian eigenvalue interlacing under vertex contraction of non-adjacent vertices with disjoint
neighborhoods (Theorem 4.3) together with an adjacent-vertex counterexample.

## Main declarations

- **Vertex-contraction isometric lift and quadratic-form pullback**:
  `SignedSimpleGraph.contractNormLift`,
  `SignedSimpleGraph.dotProduct_contractNormLift`,
  `SignedSimpleGraph.contractNormLift_injective`,
  `SignedSimpleGraph.dotProduct_normNetLapMatrix_contractNormLift`.
- **Vertex-contraction interlacing and adjacent-vertex counterexample**:
  `SignedSimpleGraph.normNetLaplacian_stepInterlaces_contract`,
  `SignedSimpleGraph.normNetLaplacian_interlacing_contract`,
  `SignedSimpleGraph.exists_normNetLaplacian_contract_adj_right_counterexample`.

## Source correspondence

Corresponds to Subsection 4.1 (`\label{sec4}`, lines 466–497) of `arXiv:2310.11907`
(`main.tex`):
- Degree-weighted isometric lift and quadratic-form pullback: `contractNormLift`,
  `dotProduct_contractNormLift`, `contractNormLift_injective`,
  `dotProduct_normNetLapMatrix_contractNormLift`.
- Theorem 4.3 (lines 482–488): `normNetLaplacian_stepInterlaces_contract`,
  `normNetLaplacian_interlacing_contract`, and
  `exists_normNetLaplacian_contract_adj_right_counterexample`.

## Formalization Notes

In `main.tex` (`arXiv:2310.11907`):
- Theorem 4.3 (lines 482–488) omits the non-adjacency hypothesis `¬(a ~ b)` (which is used
  implicitly in line 490 of its proof). When `a ~ b` with `N(a) ∩ N(b) = ∅`, `β_p ≤ α_{p+1}` fails
  on `C₄⁺` (`exists_normNetLaplacian_contract_adj_right_counterexample`, where
  `α_2 ≤ 1 < 3/2 ≤ β_1`).
-/

@[expose] public section

namespace Papers.arxiv_2310_11907

open Finset Matrix SimpleGraph

namespace SignedSimpleGraph

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hnonneg : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ x j * x j := fun j _ ↦ mul_self_nonneg (x j)
  exact Finset.sum_pos' hnonneg ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-! ### 1. Vertex-Contraction Interlacing and Adjacent-Vertex Counterexample -/

section VertexContraction

/-- Degree-weighted isometric lift from `Option {w : V // w ≠ a ∧ w ≠ b} → ℝ` to `V → ℝ` used in
normalized net-Laplacian vertex contraction. -/
noncomputable def contractNormLift {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V) :
    (Option {w : V // w ≠ a ∧ w ≠ b} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun z u :=
    if ha : u = a then
      if Γ.graph.degree a + Γ.graph.degree b = 0 then z none
      else Real.sqrt (Γ.graph.degree a : ℝ) /
        Real.sqrt (Γ.graph.degree a + Γ.graph.degree b : ℝ) * z none
    else if hb : u = b then
      if Γ.graph.degree a + Γ.graph.degree b = 0 then 0
      else Real.sqrt (Γ.graph.degree b : ℝ) /
        Real.sqrt (Γ.graph.degree a + Γ.graph.degree b : ℝ) * z none
    else z (some ⟨u, ⟨ha, hb⟩⟩)
  map_add' z₁ z₂ := by
    ext u
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma sum_eq_apply_a_add_b_add_sub {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] {a b : V} (hne : a ≠ b) (f : V → M) :
    ∑ u : V, f u = f a + (f b + ∑ w : {w : V // w ≠ a ∧ w ≠ b}, f w.1) := by
  let e : Option (Option {w : V // w ≠ a ∧ w ≠ b}) ≃ V :=
    { toFun := fun o ↦ match o with
        | none => a
        | some none => b
        | some (some w) => w.1
      invFun := fun x ↦
        if ha : x = a then none
        else if hb : x = b then some none
        else some (some ⟨x, ⟨ha, hb⟩⟩)
      left_inv := fun o ↦ by
        rcases o with _ | _ | w
        · simp
        · simp [hne.symm]
        · simp [w.2.1, w.2.2]
      right_inv := fun x ↦ by
        dsimp only
        by_cases ha : x = a
        · simp [ha]
        · by_cases hb : x = b
          · simp [hne.symm, hb]
          · simp [ha, hb] }
  rw [← Fintype.sum_equiv e (fun o ↦ f (e o)) f (fun _ ↦ rfl), Fintype.sum_option,
    Fintype.sum_option]
  rfl

/-- `contractNormLift Γ a b` preserves the Euclidean `dotProduct` whenever `a ≠ b`. -/
theorem dotProduct_contractNormLift {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V} (hne : a ≠ b)
    (z : Option {w : V // w ≠ a ∧ w ≠ b} → ℝ) :
    (contractNormLift Γ a b z) ⬝ᵥ (contractNormLift Γ a b z) = z ⬝ᵥ z := by
  simp only [dotProduct, sum_eq_apply_a_add_b_add_sub hne, Fintype.sum_option,
    contractNormLift, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, hne.symm]
  have hw :
      ∑ w : {w : V // w ≠ a ∧ w ≠ b},
          (if ha : w.1 = a then
              if Γ.graph.degree a + Γ.graph.degree b = 0 then z none
              else Real.sqrt (Γ.graph.degree a : ℝ) /
                Real.sqrt (Γ.graph.degree a + Γ.graph.degree b : ℝ) * z none
            else if hb : w.1 = b then
              if Γ.graph.degree a + Γ.graph.degree b = 0 then 0
              else Real.sqrt (Γ.graph.degree b : ℝ) /
                Real.sqrt (Γ.graph.degree a + Γ.graph.degree b : ℝ) * z none
            else z (some ⟨w.1, ⟨ha, hb⟩⟩)) *
          (if ha : w.1 = a then
              if Γ.graph.degree a + Γ.graph.degree b = 0 then z none
              else Real.sqrt (Γ.graph.degree a : ℝ) /
                Real.sqrt (Γ.graph.degree a + Γ.graph.degree b : ℝ) * z none
            else if hb : w.1 = b then
              if Γ.graph.degree a + Γ.graph.degree b = 0 then 0
              else Real.sqrt (Γ.graph.degree b : ℝ) /
                Real.sqrt (Γ.graph.degree a + Γ.graph.degree b : ℝ) * z none
            else z (some ⟨w.1, ⟨ha, hb⟩⟩)) =
        ∑ w : {w : V // w ≠ a ∧ w ≠ b}, z (some w) * z (some w) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [w.2.1, w.2.2]
  rw [hw]
  by_cases h0 : Γ.graph.degree a + Γ.graph.degree b = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : (0 : ℝ) < (Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hne_s : Real.sqrt ((Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    have hsq_a : Real.sqrt (Γ.graph.degree a : ℝ) * Real.sqrt (Γ.graph.degree a : ℝ) =
        (Γ.graph.degree a : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hsq_b : Real.sqrt (Γ.graph.degree b : ℝ) * Real.sqrt (Γ.graph.degree b : ℝ) =
        (Γ.graph.degree b : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hsq_ab :
        Real.sqrt ((Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ)) *
          Real.sqrt ((Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ)) =
        (Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ) := Real.mul_self_sqrt hpos.le
    have hab :
        (Real.sqrt (Γ.graph.degree a : ℝ) /
            Real.sqrt ((Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ)) * z none) *
          (Real.sqrt (Γ.graph.degree a : ℝ) /
            Real.sqrt ((Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ)) * z none) +
        (Real.sqrt (Γ.graph.degree b : ℝ) /
            Real.sqrt ((Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ)) * z none) *
          (Real.sqrt (Γ.graph.degree b : ℝ) /
            Real.sqrt ((Γ.graph.degree a : ℝ) + (Γ.graph.degree b : ℝ)) * z none) =
        z none * z none := by
      field_simp [hne_s]
      nlinarith [hsq_a, hsq_b, hsq_ab]
    linarith

/-- `contractNormLift Γ a b` is injective whenever `a ≠ b`. -/
theorem contractNormLift_injective {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V} (hne : a ≠ b) :
    Function.Injective (contractNormLift Γ a b) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  have hnorm : (contractNormLift Γ a b z) ⬝ᵥ (contractNormLift Γ a b z) = 0 := by
    rw [hz]; simp
  rw [Γ.dotProduct_contractNormLift hne z] at hnorm
  by_contra hz0
  exact (dotProduct_self_pos hz0).ne' hnorm

private lemma contract_degree_none {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V}
    (hnadj : ¬Γ.graph.Adj a b)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b)) :
    (Γ.contract a b).graph.degree none = Γ.graph.degree a + Γ.graph.degree b := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  let f : Option {w : V // w ≠ a ∧ w ≠ b} → V := fun o ↦ match o with
    | none => a
    | some w => w.1
  have hinj : Set.InjOn f ((Γ.contract a b).graph.neighborFinset none : Set _) := by
    intro o₁ ho₁ o₂ ho₂ heq
    rcases o₁ with _ | w₁ <;> rcases o₂ with _ | w₂
    · rfl
    · have h1 := ((Γ.contract a b).graph.mem_neighborFinset none none).mp ho₁
      simp at h1
    · have h2 := ((Γ.contract a b).graph.mem_neighborFinset none none).mp ho₂
      simp at h2
    · exact congrArg some (Subtype.ext heq)
  have himg : ((Γ.contract a b).graph.neighborFinset none).image f =
      Γ.graph.neighborFinset a ∪ Γ.graph.neighborFinset b := by
    ext u
    simp only [Finset.mem_image, mem_neighborFinset, f, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨o, ho, rfl⟩
      rcases o with _ | w
      · simp at ho
      · exact ((Γ.contract_adj_none_some a b w).mp ho).imp Adj.symm Adj.symm
    · rintro (hua | hub)
      · have hne_a : u ≠ a := fun h ↦ Γ.graph.loopless.irrefl a (h ▸ hua)
        have hne_b : u ≠ b := fun h ↦ hnadj (h ▸ hua)
        exact ⟨some ⟨u, ⟨hne_a, hne_b⟩⟩, Or.inl hua.symm, rfl⟩
      · have hne_a : u ≠ a := fun h ↦ hnadj (h ▸ hub.symm)
        have hne_b : u ≠ b := fun h ↦ Γ.graph.loopless.irrefl b (h ▸ hub)
        exact ⟨some ⟨u, ⟨hne_a, hne_b⟩⟩, Or.inr hub.symm, rfl⟩
  have hdisjF : Disjoint (Γ.graph.neighborFinset a) (Γ.graph.neighborFinset b) := by
    rw [Finset.disjoint_left]
    intro u hua hub
    exact Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a u).mpr
      ((Γ.graph.mem_neighborFinset a u).mp hua))
      ((Γ.graph.mem_neighborSet b u).mpr ((Γ.graph.mem_neighborFinset b u).mp hub))
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_union_of_disjoint hdisjF]

private lemma contract_degree_some {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b))
    (w : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).graph.degree (some w) = Γ.graph.degree w.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let f : Option {w : V // w ≠ a ∧ w ≠ b} → V := fun o ↦ match o with
    | none => if Γ.graph.Adj w.1 a then a else b
    | some w' => w'.1
  have hinj : Set.InjOn f ((Γ.contract a b).graph.neighborFinset (some w) : Set _) := by
    intro o₁ _ o₂ _ heq
    rcases o₁ with _ | w₁ <;> rcases o₂ with _ | w₂
    · rfl
    · dsimp only [f] at heq
      split_ifs at heq
      · exact (w₂.2.1 heq.symm).elim
      · exact (w₂.2.2 heq.symm).elim
    · dsimp only [f] at heq
      split_ifs at heq
      · exact (w₁.2.1 heq).elim
      · exact (w₁.2.2 heq).elim
    · exact congrArg some (Subtype.ext heq)
  have himg : ((Γ.contract a b).graph.neighborFinset (some w)).image f =
      Γ.graph.neighborFinset w.1 := by
    ext u
    simp only [Finset.mem_image, mem_neighborFinset, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨o, ho, rfl⟩
      rcases o with _ | w'
      · rw [contract_adj_some_none] at ho
        split_ifs with hwa
        · exact hwa
        · exact ho.resolve_left hwa
      · rw [contract_adj_some_some] at ho
        exact ho
    · intro hwu
      by_cases hua : u = a
      · subst hua
        refine ⟨none, ?_, by simp [hwu]⟩
        rw [contract_adj_some_none]
        exact Or.inl hwu
      · by_cases hub : u = b
        · rw [hub]
          have hwb : Γ.graph.Adj w.1 b := hub ▸ hwu
          have hnwa : ¬Γ.graph.Adj w.1 a := fun hwa ↦
            Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a w.1).mpr hwa.symm)
              ((Γ.graph.mem_neighborSet b w.1).mpr hwb.symm)
          refine ⟨none, ?_, by simp [hnwa]⟩
          rw [contract_adj_some_none]
          exact Or.inr hwb
        · refine ⟨some ⟨u, ⟨hua, hub⟩⟩, ?_, rfl⟩
          rw [contract_adj_some_some]
          exact hwu
  rw [← Finset.card_image_of_injOn hinj, himg]

private lemma contract_negDegree_none {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V}
    (hnadj : ¬Γ.graph.Adj a b)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b)) :
    (Γ.contract a b).negDegree none = Γ.negDegree a + Γ.negDegree b := by
  rw [negDegree_def, ← card_neighborFinset_eq_degree, negDegree_def,
    ← card_neighborFinset_eq_degree, negDegree_def, ← card_neighborFinset_eq_degree]
  let f : Option {w : V // w ≠ a ∧ w ≠ b} → V := fun o ↦ match o with
    | none => a
    | some w => w.1
  have hinj : Set.InjOn f ((Γ.contract a b).negGraph.neighborFinset none : Set _) := by
    intro o₁ ho₁ o₂ ho₂ heq
    rcases o₁ with _ | w₁ <;> rcases o₂ with _ | w₂
    · rfl
    · have h1 := ((Γ.contract a b).negGraph.mem_neighborFinset none none).mp ho₁
      simp at h1
    · have h2 := ((Γ.contract a b).negGraph.mem_neighborFinset none none).mp ho₂
      simp at h2
    · exact congrArg some (Subtype.ext heq)
  have himg : ((Γ.contract a b).negGraph.neighborFinset none).image f =
      Γ.negGraph.neighborFinset a ∪ Γ.negGraph.neighborFinset b := by
    ext u
    simp only [Finset.mem_image, mem_neighborFinset, negGraph_adj, f, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨o, ⟨hadj, hs⟩, rfl⟩
      rcases o with _ | w
      · simp at hadj
      · rw [contract_adj_none_some] at hadj
        rw [contract_sign_none_some] at hs
        by_cases hwa : Γ.graph.Adj w.1 a
        · simp only [hwa, ↓reduceIte] at hs
          exact Or.inl ⟨hwa.symm, by rw [Sym2.eq_swap]; exact hs⟩
        · simp only [hwa, ↓reduceIte] at hs
          have hwb : Γ.graph.Adj w.1 b := hadj.resolve_left hwa
          exact Or.inr ⟨hwb.symm, by rw [Sym2.eq_swap]; exact hs⟩
    · rintro (⟨hua, hs⟩ | ⟨hub, hs⟩)
      · have hne_a : u ≠ a := fun h ↦ Γ.graph.loopless.irrefl a (h ▸ hua)
        have hne_b : u ≠ b := fun h ↦ hnadj (h ▸ hua)
        refine ⟨some ⟨u, ⟨hne_a, hne_b⟩⟩, ⟨Or.inl hua.symm, ?_⟩, rfl⟩
        simp only [contract_sign_none_some, hua.symm, ↓reduceIte, Sym2.eq_swap]
        exact hs
      · have hne_a : u ≠ a := fun h ↦ hnadj (h ▸ hub.symm)
        have hne_b : u ≠ b := fun h ↦ Γ.graph.loopless.irrefl b (h ▸ hub)
        have hnua : ¬Γ.graph.Adj u a := fun hua ↦
          Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a u).mpr hua.symm)
            ((Γ.graph.mem_neighborSet b u).mpr hub)
        refine ⟨some ⟨u, ⟨hne_a, hne_b⟩⟩, ⟨Or.inr hub.symm, ?_⟩, rfl⟩
        simp only [contract_sign_none_some, hnua, ↓reduceIte, Sym2.eq_swap]
        exact hs
  have hdisjF : Disjoint (Γ.negGraph.neighborFinset a) (Γ.negGraph.neighborFinset b) := by
    rw [Finset.disjoint_left]
    intro u hua hub
    have hua' := ((Γ.negGraph.mem_neighborFinset a u).mp hua).1
    have hub' := ((Γ.negGraph.mem_neighborFinset b u).mp hub).1
    exact Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a u).mpr hua')
      ((Γ.graph.mem_neighborSet b u).mpr hub')
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_union_of_disjoint hdisjF]

private lemma contract_negDegree_some {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b))
    (w : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).negDegree (some w) = Γ.negDegree w.1 := by
  rw [negDegree_def, ← card_neighborFinset_eq_degree, negDegree_def,
    ← card_neighborFinset_eq_degree]
  let f : Option {w : V // w ≠ a ∧ w ≠ b} → V := fun o ↦ match o with
    | none => if Γ.graph.Adj w.1 a then a else b
    | some w' => w'.1
  have hinj : Set.InjOn f ((Γ.contract a b).negGraph.neighborFinset (some w) : Set _) := by
    intro o₁ _ o₂ _ heq
    rcases o₁ with _ | w₁ <;> rcases o₂ with _ | w₂
    · rfl
    · dsimp only [f] at heq; split_ifs at heq
      · exact (w₂.2.1 heq.symm).elim
      · exact (w₂.2.2 heq.symm).elim
    · dsimp only [f] at heq; split_ifs at heq
      · exact (w₁.2.1 heq).elim
      · exact (w₁.2.2 heq).elim
    · exact congrArg some (Subtype.ext heq)
  have himg : ((Γ.contract a b).negGraph.neighborFinset (some w)).image f =
      Γ.negGraph.neighborFinset w.1 := by
    ext u
    simp only [Finset.mem_image, mem_neighborFinset, negGraph_adj, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨o, ⟨hadj, hs⟩, rfl⟩
      rcases o with _ | w'
      · rw [contract_adj_some_none] at hadj
        rw [contract_sign_some_none] at hs
        split_ifs at hs ⊢ with hwa
        · exact ⟨hwa, hs⟩
        · exact ⟨hadj.resolve_left hwa, hs⟩
      · rw [contract_adj_some_some] at hadj
        rw [contract_sign_some_some] at hs
        exact ⟨hadj, hs⟩
    · rintro ⟨hwu, hs⟩
      by_cases hua : u = a
      · subst hua
        refine ⟨none, ⟨?_, ?_⟩, by simp [hwu]⟩
        · rw [contract_adj_some_none]; exact Or.inl hwu
        · rw [contract_sign_some_none]; simp [hwu, hs]
      · by_cases hub : u = b
        · rw [hub]
          have hwb : Γ.graph.Adj w.1 b := hub ▸ hwu
          have hsb : Γ.sign s(w.1, b) = .neg := hub ▸ hs
          have hnwa : ¬Γ.graph.Adj w.1 a := fun hwa ↦
            Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a w.1).mpr hwa.symm)
              ((Γ.graph.mem_neighborSet b w.1).mpr hwb.symm)
          refine ⟨none, ⟨?_, ?_⟩, by simp [hnwa]⟩
          · rw [contract_adj_some_none]; exact Or.inr hwb
          · rw [contract_sign_some_none]; simp [hnwa, hsb]
        · refine ⟨some ⟨u, ⟨hua, hub⟩⟩, ⟨?_, ?_⟩, rfl⟩
          · rw [contract_adj_some_some]; exact hwu
          · rw [contract_sign_some_some]; exact hs
  rw [← Finset.card_image_of_injOn hinj, himg]

private lemma dotProduct_netLapMatrix_contract_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V}
    (hne : a ≠ b) (hnadj : ¬Γ.graph.Adj a b)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b))
    (x : Option {w : V // w ≠ a ∧ w ≠ b} → ℝ) :
    let xtilde : V → ℝ := fun u ↦
      if ha : u = a then x none
      else if hb : u = b then x none
      else x (some ⟨u, ⟨ha, hb⟩⟩)
    xtilde ⬝ᵥ Γ.netLapMatrix *ᵥ xtilde = x ⬝ᵥ (Γ.contract a b).netLapMatrix *ᵥ x := by
  intro xtilde
  rw [Γ.dotProduct_netLapMatrix_mulVec_eq_lap_sub xtilde,
    (Γ.contract a b).dotProduct_netLapMatrix_mulVec_eq_lap_sub x,
    Γ.dotProduct_lapMatrix_mulVec_eq_half_sum xtilde,
    (Γ.contract a b).dotProduct_lapMatrix_mulVec_eq_half_sum x]
  have hneg_eq :
      ∑ u : V, (Γ.negDegree u : ℝ) * xtilde u ^ 2 =
        ∑ o : Option {w : V // w ≠ a ∧ w ≠ b}, ((Γ.contract a b).negDegree o : ℝ) * x o ^ 2 := by
    rw [sum_eq_apply_a_add_b_add_sub hne, Fintype.sum_option]
    simp only [xtilde, ↓reduceDIte, hne.symm, Γ.contract_negDegree_none hnadj hdisj,
      Nat.cast_add]
    have hw :
        ∑ w : {w : V // w ≠ a ∧ w ≠ b},
            (Γ.negDegree w.1 : ℝ) *
              (if ha : w.1 = a then x none else if hb : w.1 = b then x none
                else x (some ⟨w.1, ⟨ha, hb⟩⟩)) ^ 2 =
          ∑ w : {w : V // w ≠ a ∧ w ≠ b},
            ((Γ.contract a b).negDegree (some w) : ℝ) * x (some w) ^ 2 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [w.2.1, w.2.2, Γ.contract_negDegree_some a b hdisj w]
    rw [hw]
    ring
  have hlap_eq :
      ∑ u : V, ∑ v : V,
          (if Γ.graph.Adj u v then
            (xtilde u - Sign.toReal (Γ.sign s(u, v)) * xtilde v) ^ 2 else 0) =
        ∑ o₁ : Option {w : V // w ≠ a ∧ w ≠ b}, ∑ o₂ : Option {w : V // w ≠ a ∧ w ≠ b},
          (if (Γ.contract a b).graph.Adj o₁ o₂ then
            (x o₁ - Sign.toReal ((Γ.contract a b).sign s(o₁, o₂)) * x o₂) ^ 2 else 0) := by
    have hnadj' : ¬Γ.graph.Adj b a := fun h ↦ hnadj h.symm
    have hrow_a :
        ∑ v : V, (if Γ.graph.Adj a v then
            (xtilde a - Sign.toReal (Γ.sign s(a, v)) * xtilde v) ^ 2 else 0) =
          ∑ w : {w : V // w ≠ a ∧ w ≠ b}, (if Γ.graph.Adj a w.1 then
            (x none - Sign.toReal (Γ.sign s(a, w.1)) * x (some w)) ^ 2 else 0) := by
      rw [sum_eq_apply_a_add_b_add_sub hne]
      simp only [Γ.graph.loopless.irrefl a, hnadj, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [xtilde, w.2.1, w.2.2]
    have hrow_b :
        ∑ v : V, (if Γ.graph.Adj b v then
            (xtilde b - Sign.toReal (Γ.sign s(b, v)) * xtilde v) ^ 2 else 0) =
          ∑ w : {w : V // w ≠ a ∧ w ≠ b}, (if Γ.graph.Adj b w.1 then
            (x none - Sign.toReal (Γ.sign s(b, w.1)) * x (some w)) ^ 2 else 0) := by
      rw [sum_eq_apply_a_add_b_add_sub hne]
      simp only [Γ.graph.loopless.irrefl b, hnadj', ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [xtilde, hne.symm, w.2.1, w.2.2]
    have hrow_w : ∀ w₁ : {w : V // w ≠ a ∧ w ≠ b},
        ∑ v : V, (if Γ.graph.Adj w₁.1 v then
            (xtilde w₁.1 - Sign.toReal (Γ.sign s(w₁.1, v)) * xtilde v) ^ 2 else 0) =
          ∑ o₂ : Option {w : V // w ≠ a ∧ w ≠ b},
            (if (Γ.contract a b).graph.Adj (some w₁) o₂ then
              (x (some w₁) - Sign.toReal ((Γ.contract a b).sign s(some w₁, o₂)) * x o₂) ^ 2
            else 0) := fun w₁ ↦ by
      rw [sum_eq_apply_a_add_b_add_sub hne, ← add_assoc, Fintype.sum_option]
      congr 1
      · simp only [xtilde, ↓reduceDIte, w₁.2.1, w₁.2.2, contract_adj_some_none,
          contract_sign_some_none]
        by_cases hwa : Γ.graph.Adj w₁.1 a
        · have hnwb : ¬Γ.graph.Adj w₁.1 b := fun hwb ↦
            Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a w₁.1).mpr hwa.symm)
              ((Γ.graph.mem_neighborSet b w₁.1).mpr hwb.symm)
          simp [hwa, hnwb]
        · by_cases hwb : Γ.graph.Adj w₁.1 b
          · simp [hwa, hwb]
          · simp [hwa, hwb]
      · refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
        simp [xtilde, w₁.2.1, w₁.2.2, w₂.2.1, w₂.2.2]
    rw [sum_eq_apply_a_add_b_add_sub hne, ← add_assoc, Fintype.sum_option, hrow_a, hrow_b,
      ← Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_option]
      simp only [contract_adj_none_none, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [contract_adj_none_some, contract_sign_none_some]
      by_cases hwa : Γ.graph.Adj w.1 a
      · have hnwb : ¬Γ.graph.Adj w.1 b := fun hwb ↦
          Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a w.1).mpr hwa.symm)
            ((Γ.graph.mem_neighborSet b w.1).mpr hwb.symm)
        have haw : Γ.graph.Adj a w.1 := hwa.symm
        have hnbw : ¬Γ.graph.Adj b w.1 := fun hbw ↦ hnwb hbw.symm
        simp [hwa, haw, hnbw, Sym2.eq_swap]
      · have hnaw : ¬Γ.graph.Adj a w.1 := fun haw ↦ hwa haw.symm
        by_cases hwb : Γ.graph.Adj w.1 b
        · have hbw : Γ.graph.Adj b w.1 := hwb.symm
          simp [hwa, hnaw, hwb, hbw, Sym2.eq_swap]
        · have hnbw : ¬Γ.graph.Adj b w.1 := fun hbw ↦ hwb hbw.symm
          simp [hwa, hnaw, hwb, hnbw]
    · exact Finset.sum_congr rfl fun w₁ _ ↦ hrow_w w₁
  rw [hlap_eq, hneg_eq]

/-- Exact quadratic-form pullback along `contractNormLift Γ a b` for contracting two distinct
non-adjacent vertices `a` and `b` with disjoint neighborhoods:
`(contractNormLift Γ a b z) ⬝ᵥ N̄(Γ) *ᵥ (contractNormLift Γ a b z) = z ⬝ᵥ N̄(Γ / {a, b}) *ᵥ z`. -/
theorem dotProduct_normNetLapMatrix_contractNormLift {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V}
    (hne : a ≠ b) (hnadj : ¬Γ.graph.Adj a b)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b))
    (z : Option {w : V // w ≠ a ∧ w ≠ b} → ℝ) :
    (contractNormLift Γ a b z) ⬝ᵥ Γ.normNetLapMatrix *ᵥ (contractNormLift Γ a b z) =
      z ⬝ᵥ (Γ.contract a b).normNetLapMatrix *ᵥ z := by
  rw [Γ.dotProduct_normNetLapMatrix_mulVec, (Γ.contract a b).dotProduct_normNetLapMatrix_mulVec]
  let x : V → ℝ := Γ.graph.invSqrtDegMatrix *ᵥ contractNormLift Γ a b z
  let x' : Option {w : V // w ≠ a ∧ w ≠ b} → ℝ := (Γ.contract a b).graph.invSqrtDegMatrix *ᵥ z
  let xtilde : V → ℝ := fun u ↦
    if ha : u = a then x' none
    else if hb : u = b then x' none
    else x' (some ⟨u, ⟨ha, hb⟩⟩)
  have hmain := Γ.dotProduct_netLapMatrix_contract_eq hne hnadj hdisj x'
  have hx_w : ∀ w : {w : V // w ≠ a ∧ w ≠ b}, x w.1 = xtilde w.1 := fun w ↦ by
    simp only [x, x', xtilde, invSqrtDegMatrix_def, mulVec_diagonal, contractNormLift,
      LinearMap.coe_mk, AddHom.coe_mk, w.2.1, w.2.2, ↓reduceDIte,
      Γ.contract_degree_some a b hdisj w]
  have hx_a : Γ.graph.degree a ≠ 0 → x a = xtilde a := fun hda ↦ by
    have hdab : Γ.graph.degree a + Γ.graph.degree b ≠ 0 := by omega
    have hdeg_none : (Γ.contract a b).graph.degree none = Γ.graph.degree a + Γ.graph.degree b :=
      Γ.contract_degree_none hnadj hdisj
    have hpos_a : (0 : ℝ) < Γ.graph.degree a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hda)
    have hne_sa : Real.sqrt (Γ.graph.degree a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos_a).ne'
    simp only [x, x', xtilde, invSqrtDegMatrix_def, mulVec_diagonal, contractNormLift,
      LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, hdab, hdeg_none, Nat.cast_add]
    simp only [↓reduceIte]
    field_simp [hne_sa]
  have hx_b : Γ.graph.degree b ≠ 0 → x b = xtilde b := fun hdb ↦ by
    have hdab : Γ.graph.degree a + Γ.graph.degree b ≠ 0 := by omega
    have hdeg_none : (Γ.contract a b).graph.degree none = Γ.graph.degree a + Γ.graph.degree b :=
      Γ.contract_degree_none hnadj hdisj
    have hpos_b : (0 : ℝ) < Γ.graph.degree b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdb)
    have hne_sb : Real.sqrt (Γ.graph.degree b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos_b).ne'
    simp only [x, x', xtilde, invSqrtDegMatrix_def, mulVec_diagonal, contractNormLift,
      LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, hne.symm, hdab, hdeg_none, Nat.cast_add]
    simp only [↓reduceIte]
    field_simp [hne_sb]
  have hiso_eq : x ⬝ᵥ Γ.netLapMatrix *ᵥ x = xtilde ⬝ᵥ Γ.netLapMatrix *ᵥ xtilde := by
    rw [Γ.dotProduct_netLapMatrix_mulVec_eq_lap_sub x,
      Γ.dotProduct_netLapMatrix_mulVec_eq_lap_sub xtilde,
      Γ.dotProduct_lapMatrix_mulVec_eq_half_sum x,
      Γ.dotProduct_lapMatrix_mulVec_eq_half_sum xtilde]
    have hneg_same :
        ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 = ∑ u : V, (Γ.negDegree u : ℝ) * xtilde u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hua : u = a
      · subst hua
        by_cases hda : Γ.graph.degree u = 0
        · simp [Γ.negDegree_eq_zero_of_degree_eq_zero hda]
        · rw [hx_a hda]
      · by_cases hub : u = b
        · subst hub
          by_cases hdb : Γ.graph.degree u = 0
          · simp [Γ.negDegree_eq_zero_of_degree_eq_zero hdb]
          · rw [hx_b hdb]
        · rw [hx_w ⟨u, ⟨hua, hub⟩⟩]
    have hcoord_adj : ∀ u v : V, Γ.graph.Adj u v → x u = xtilde u := fun u v hadj ↦ by
      have hdu : Γ.graph.degree u ≠ 0 := by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨v, (Γ.graph.mem_neighborFinset u v).mpr hadj⟩).ne'
      by_cases hua : u = a
      · subst hua; exact hx_a hdu
      · by_cases hub : u = b
        · subst hub; exact hx_b hdu
        · exact hx_w ⟨u, ⟨hua, hub⟩⟩
    have hlap_same :
        ∑ u : V, ∑ v : V,
            (if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) =
          ∑ u : V, ∑ v : V,
            (if Γ.graph.Adj u v then
              (xtilde u - Sign.toReal (Γ.sign s(u, v)) * xtilde v) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hadj
      · rw [hcoord_adj u v hadj, hcoord_adj v u hadj.symm]
      · rfl
    rw [hneg_same, hlap_same]
  exact hiso_eq.trans hmain

/-- Single-step normalized net-Laplacian interlacing under contracting two distinct non-adjacent
vertices `a` and `b` with disjoint neighborhoods:
`α_p ≤ β_p ≤ α_{p+1}` for all `p`. -/
theorem normNetLaplacian_stepInterlaces_contract {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V}
    (hne : a ≠ b) (hnadj : ¬Γ.graph.Adj a b)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b)) :
    Matrix.StepInterlaces
      (Γ.contract a b).isHermitian_normNetLapMatrix Γ.isHermitian_normNetLapMatrix := by
  have hcard : Fintype.card (Option {w : V // w ≠ a ∧ w ≠ b}) + 1 = Fintype.card V := by
    have hsum := sum_eq_apply_a_add_b_add_sub hne (fun _ : V ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_option]
      at hsum ⊢
    omega
  rw [Matrix.stepInterlaces_iff]
  refine ⟨hcard, fun p ↦ ⟨?_, ?_⟩⟩
  · have hlow := eigenvaluesInc_le_of_rayleigh_le
      (Γ.contract a b).isHermitian_normNetLapMatrix Γ.isHermitian_normNetLapMatrix
      (Γ.contractNormLift_injective hne) (fun z _ ↦ by
        rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def,
          Γ.dotProduct_contractNormLift hne z,
          Γ.dotProduct_normNetLapMatrix_contractNormLift hne hnadj hdisj z]) p
    exact (le_of_eq (congrArg Γ.isHermitian_normNetLapMatrix.eigenvaluesInc (Fin.ext rfl))).trans
      hlow
  · have hhigh := le_eigenvaluesInc_of_le_rayleigh
      (Γ.contract a b).isHermitian_normNetLapMatrix Γ.isHermitian_normNetLapMatrix
      (Γ.contractNormLift_injective hne) (fun z _ ↦ by
        rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def,
          Γ.dotProduct_contractNormLift hne z,
          Γ.dotProduct_normNetLapMatrix_contractNormLift hne hnadj hdisj z]) p
    exact hhigh.trans (le_of_eq (congrArg Γ.isHermitian_normNetLapMatrix.eigenvaluesInc
      (Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]; omega))))

/-- Vertex-contraction normalized net-Laplacian interlacing (Theorem 4.3, with the required
non-adjacency condition `¬Γ.graph.Adj a b`):
`α_{p-1} ≤ β_p ≤ α_{p+1}`, with the boundary convention `α_{-1} = -2`. -/
theorem normNetLaplacian_interlacing_contract {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {a b : V}
    (hne : a ≠ b) (hnadj : ¬Γ.graph.Adj a b)
    (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b))
    (hcard : Fintype.card (Option {w : V // w ≠ a ∧ w ≠ b}) + 1 = Fintype.card V)
    (p : Fin (Fintype.card (Option {w : V // w ≠ a ∧ w ≠ b}))) :
    (if h : 0 < p.1 then
        Γ.isHermitian_normNetLapMatrix.eigenvaluesInc
          (Fin.cast hcard ⟨p.1 - 1, by have := p.2; omega⟩)
      else -2) ≤
        (Γ.contract a b).isHermitian_normNetLapMatrix.eigenvaluesInc p ∧
      (Γ.contract a b).isHermitian_normNetLapMatrix.eigenvaluesInc p ≤
        Γ.isHermitian_normNetLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) := by
  have hstep := Γ.normNetLaplacian_stepInterlaces_contract hne hnadj hdisj
  rw [Matrix.stepInterlaces_iff] at hstep
  obtain ⟨_, hstep'⟩ := hstep
  refine ⟨?_, (hstep' p).2⟩
  split_ifs with hp
  · refine (le_trans ?_ (hstep' p).1)
    exact Γ.isHermitian_normNetLapMatrix.eigenvaluesInc_mono
      (by simp only [Fin.le_def, Fin.val_cast, Fin.val_castSucc]; omega)
  · exact ((Γ.contract a b).normNetLaplacian_eigenvaluesInc_bounds p).1

/-- Counterexample refuting Theorem 4.3 when non-adjacency `¬Γ.graph.Adj a b` is omitted: on the
all-positive `4`-cycle `C₄⁺`, contracting adjacent vertices `a = 2` and `b = 3` (which have
disjoint open neighborhoods) yields `K₃⁺` with `α_2 ≤ 1 < 3/2 ≤ β_1`. -/
theorem exists_normNetLaplacian_contract_adj_right_counterexample :
    ∃ (Γ : SignedSimpleGraph (Fin 4)) (_ : DecidableRel Γ.graph.Adj)
      (a b : Fin 4)
      (hcard : Fintype.card (Option {w : Fin 4 // w ≠ a ∧ w ≠ b}) + 1 = Fintype.card (Fin 4))
      (p : Fin (Fintype.card (Option {w : Fin 4 // w ≠ a ∧ w ≠ b}))),
      a ≠ b ∧ Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b) ∧
        ¬ ((Γ.contract a b).isHermitian_normNetLapMatrix.eigenvaluesInc p ≤
          Γ.isHermitian_normNetLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ)) := by
  let Γ : SignedSimpleGraph (Fin 4) := ⟨cycleGraph 4, fun _ ↦ .pos⟩
  have hne : (2 : Fin 4) ≠ 3 := by decide
  have hdisj : Disjoint (Γ.graph.neighborSet 2) (Γ.graph.neighborSet 3) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [mem_neighborSet, Γ] at hx1 hx2
    revert x hx1 hx2
    decide
  have hcard : Fintype.card (Option {w : Fin 4 // w ≠ (2 : Fin 4) ∧ w ≠ 3}) + 1 =
      Fintype.card (Fin 4) := by decide
  let p : Fin (Fintype.card (Option {w : Fin 4 // w ≠ (2 : Fin 4) ∧ w ≠ 3})) := ⟨1, by decide⟩
  refine ⟨Γ, inferInstance, 2, 3, hcard, p, hne, hdisj, ?_⟩
  intro hle
  have hα2 : Γ.isHermitian_normNetLapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) ≤ 1 := by
    let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y 0 - y 1 + y 2 - y 3
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring }
    let H : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker f
    have hrange : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨![r, 0, 0, 0], ?_⟩
      simp [f]
    have hHdim : Module.finrank ℝ H = 3 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      have hcardV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, hcardV] at hrk
      exact Nat.add_left_cancel (hrk.trans (by rfl : 4 = 1 + 3))
    have hup := eigenvaluesInc_le_of_subspace_rayleigh_le Γ.isHermitian_normNetLapMatrix H
      (by decide) hHdim (c := 1) (fun y hyH hy0 ↦ by
        rw [Matrix.rayleighQuotient_le_iff hy0]
        have hker : y 0 - y 1 + y 2 - y 3 = 0 := by
          have hz : f y = 0 := hyH
          simpa [f] using hz
        have hdeg : ∀ w : Fin 4, Γ.graph.degree w = 2 := fun w ↦ by
          rw [← card_neighborFinset_eq_degree]; fin_cases w <;> decide
        have hsdeg : ∀ w : Fin 4, Γ.signedDegree w = 2 := fun w ↦ by
          have hn : Γ.negDegree w = 0 := by
            rw [negDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro z hz; have hz' := (Γ.negGraph.mem_neighborFinset w z).mp hz
            simp [negGraph_adj, Γ] at hz'
          have hp : Γ.posDegree w = 2 := by
            have hsum := Γ.posDegree_add_negDegree_eq_degree w
            have hw := hdeg w
            omega
          rw [signedDegree_def, hp, hn]; norm_num
        have hN00 : Γ.normNetLapMatrix 0 0 = 1 := by
          rw [Γ.normNetLapMatrix_apply_self 0]; simp [hdeg, hsdeg]
        have hN11 : Γ.normNetLapMatrix 1 1 = 1 := by
          rw [Γ.normNetLapMatrix_apply_self 1]; simp [hdeg, hsdeg]
        have hN22 : Γ.normNetLapMatrix 2 2 = 1 := by
          rw [Γ.normNetLapMatrix_apply_self 2]; simp [hdeg, hsdeg]
        have hN33 : Γ.normNetLapMatrix 3 3 = 1 := by
          rw [Γ.normNetLapMatrix_apply_self 3]; simp [hdeg, hsdeg]
        have hN01 : Γ.normNetLapMatrix 0 1 = -1 / 2 := by
          rw [Γ.normNetLapMatrix_apply_of_adj (by decide : Γ.graph.Adj 0 1)]
          simp [Γ, hdeg]
        have hN12 : Γ.normNetLapMatrix 1 2 = -1 / 2 := by
          rw [Γ.normNetLapMatrix_apply_of_adj (by decide : Γ.graph.Adj 1 2)]
          simp [Γ, hdeg]
        have hN23 : Γ.normNetLapMatrix 2 3 = -1 / 2 := by
          rw [Γ.normNetLapMatrix_apply_of_adj (by decide : Γ.graph.Adj 2 3)]
          simp [Γ, hdeg]
        have hN03 : Γ.normNetLapMatrix 0 3 = -1 / 2 := by
          rw [Γ.normNetLapMatrix_apply_of_adj (by decide : Γ.graph.Adj 0 3)]
          simp [Γ, hdeg]
        have hN02 : Γ.normNetLapMatrix 0 2 = 0 :=
          Γ.normNetLapMatrix_apply_of_ne_not_adj (by decide) (by decide)
        have hN13 : Γ.normNetLapMatrix 1 3 = 0 :=
          Γ.normNetLapMatrix_apply_of_ne_not_adj (by decide) (by decide)
        have hN10 : Γ.normNetLapMatrix 1 0 = -1 / 2 :=
          (Γ.isSymm_normNetLapMatrix.apply 1 0).symm.trans hN01
        have hN21 : Γ.normNetLapMatrix 2 1 = -1 / 2 :=
          (Γ.isSymm_normNetLapMatrix.apply 2 1).symm.trans hN12
        have hN32 : Γ.normNetLapMatrix 3 2 = -1 / 2 :=
          (Γ.isSymm_normNetLapMatrix.apply 3 2).symm.trans hN23
        have hN30 : Γ.normNetLapMatrix 3 0 = -1 / 2 :=
          (Γ.isSymm_normNetLapMatrix.apply 3 0).symm.trans hN03
        have hN20 : Γ.normNetLapMatrix 2 0 = 0 :=
          (Γ.isSymm_normNetLapMatrix.apply 2 0).symm.trans hN02
        have hN31 : Γ.normNetLapMatrix 3 1 = 0 :=
          (Γ.isSymm_normNetLapMatrix.apply 3 1).symm.trans hN13
        have hq : y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y = (y ⬝ᵥ y) - (y 0 + y 2) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
          rw [hN00, hN01, hN02, hN03, hN10, hN11, hN12, hN13,
            hN20, hN21, hN22, hN23, hN30, hN31, hN32, hN33]
          linear_combination (y 0 + y 2) * hker
        nlinarith [sq_nonneg (y 0 + y 2)])
    have hidx : (⟨3 - 1, by decide⟩ : Fin (Fintype.card (Fin 4))) = Fin.cast hcard p.succ := by
      ext; simp [p]
    rwa [hidx] at hup
  let Γ' := Γ.contract 2 3
  let V' := Option {w : Fin 4 // w ≠ (2 : Fin 4) ∧ w ≠ 3}
  have hβ1 : (3 / 2 : ℝ) ≤ Γ'.isHermitian_normNetLapMatrix.eigenvaluesInc p := by
    let f : (V' → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ ∑ o : V', z o
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
    let H : Submodule ℝ (V' → ℝ) := LinearMap.ker f
    have hrange : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨fun o ↦ if o = none then r else 0, ?_⟩
      simp [f]
    have hHdim : Module.finrank ℝ H = 2 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      have hcardV' : Fintype.card V' = 3 := by decide
      rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, hcardV'] at hrk
      exact Nat.add_left_cancel (hrk.trans (by rfl : 3 = 1 + 2))
    have hlow := le_eigenvaluesInc_of_subspace_rayleigh_ge Γ'.isHermitian_normNetLapMatrix H
      (by decide) hHdim (c := (3 / 2 : ℝ)) (fun z hzH hz0 ↦ by
        rw [Matrix.le_rayleighQuotient_iff hz0]
        have hsum0 : ∑ o : V', z o = 0 := by
          have hz : f z = 0 := hzH
          simpa [f] using hz
        let w₀ : {w : Fin 4 // w ≠ (2 : Fin 4) ∧ w ≠ 3} := ⟨0, by decide⟩
        let w₁ : {w : Fin 4 // w ≠ (2 : Fin 4) ∧ w ≠ 3} := ⟨1, by decide⟩
        have hunivV' : (Finset.univ : Finset V') = {none, some w₀, some w₁} := by decide
        have hnot1 : (none : V') ∉ ({some w₀, some w₁} : Finset V') := by decide
        have hnot2 : (some w₀ : V') ∉ ({some w₁} : Finset V') := by decide
        have hsum0' : z none + z (some w₀) + z (some w₁) = 0 := by
          rw [hunivV', Finset.sum_insert hnot1,
            Finset.sum_pair (by decide : (some w₀ : V') ≠ some w₁)] at hsum0
          linarith
        have hdeg : ∀ o : V', Γ'.graph.degree o = 2 := fun o ↦ by
          rw [← card_neighborFinset_eq_degree]
          rcases o with _ | w
          · decide
          · fin_cases w <;> decide
        have hsdeg : ∀ o : V', Γ'.signedDegree o = 2 := fun o ↦ by
          have hn : Γ'.negDegree o = 0 := by
            rw [negDegree_def, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro o' ho'; have ho'' := (Γ'.negGraph.mem_neighborFinset o o').mp ho'
            rcases o with _ | w <;> rcases o' with _ | w' <;>
              simp [negGraph_adj, Γ', Γ] at ho''
          have hp : Γ'.posDegree o = 2 := by
            have hsum := Γ'.posDegree_add_negDegree_eq_degree o
            have ho := hdeg o
            omega
          rw [signedDegree_def, hp, hn]; norm_num
        have hN_nn : Γ'.normNetLapMatrix none none = 1 := by
          rw [Γ'.normNetLapMatrix_apply_self none]; simp [hdeg, hsdeg]
        have hN_00 : Γ'.normNetLapMatrix (some w₀) (some w₀) = 1 := by
          rw [Γ'.normNetLapMatrix_apply_self (some w₀)]; simp [hdeg, hsdeg]
        have hN_11 : Γ'.normNetLapMatrix (some w₁) (some w₁) = 1 := by
          rw [Γ'.normNetLapMatrix_apply_self (some w₁)]; simp [hdeg, hsdeg]
        have hN_n0 : Γ'.normNetLapMatrix none (some w₀) = -1 / 2 := by
          rw [Γ'.normNetLapMatrix_apply_of_adj (by decide : Γ'.graph.Adj none (some w₀))]
          simp [Γ', Γ, hdeg]
        have hN_n1 : Γ'.normNetLapMatrix none (some w₁) = -1 / 2 := by
          rw [Γ'.normNetLapMatrix_apply_of_adj (by decide : Γ'.graph.Adj none (some w₁))]
          simp [Γ', Γ, hdeg]
        have hN_01 : Γ'.normNetLapMatrix (some w₀) (some w₁) = -1 / 2 := by
          rw [Γ'.normNetLapMatrix_apply_of_adj (by decide : Γ'.graph.Adj (some w₀) (some w₁))]
          simp [Γ', Γ, hdeg]
        have hN_0n : Γ'.normNetLapMatrix (some w₀) none = -1 / 2 :=
          (Γ'.isSymm_normNetLapMatrix.apply (some w₀) none).symm.trans hN_n0
        have hN_1n : Γ'.normNetLapMatrix (some w₁) none = -1 / 2 :=
          (Γ'.isSymm_normNetLapMatrix.apply (some w₁) none).symm.trans hN_n1
        have hN_10 : Γ'.normNetLapMatrix (some w₁) (some w₀) = -1 / 2 :=
          (Γ'.isSymm_normNetLapMatrix.apply (some w₁) (some w₀)).symm.trans hN_01
        have hzz : z ⬝ᵥ z =
            z none * z none + z (some w₀) * z (some w₀) + z (some w₁) * z (some w₁) := by
          simp only [dotProduct, hunivV', Finset.sum_insert hnot1, Finset.sum_insert hnot2,
            Finset.sum_singleton]
          ring
        have hzNz : z ⬝ᵥ Γ'.normNetLapMatrix *ᵥ z =
            (3 / 2 : ℝ) * (z ⬝ᵥ z) - (1 / 2 : ℝ) * (z none + z (some w₀) + z (some w₁)) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, hunivV', Finset.sum_insert hnot1,
            Finset.sum_insert hnot2, Finset.sum_singleton]
          rw [hN_nn, hN_n0, hN_n1, hN_0n, hN_00, hN_01, hN_1n, hN_10, hN_11]
          ring
        rw [hzNz, hsum0']
        ring_nf
        exact le_rfl)
    have hidx : (⟨Fintype.card V' - 2, by decide⟩ : Fin (Fintype.card V')) = p := by
      ext
      have hcardV' : Fintype.card V' = 3 := by decide
      simp [p, hcardV']
    rwa [hidx] at hlow
  linarith

end VertexContraction

end SignedSimpleGraph

end Papers.arxiv_2310_11907
