module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.InsertionAssoc

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import all Papers.arxiv_2309_05009.InsertionAssoc

/-!
# Nested Multi-Vertex Insertion, Converse Correspondence, and Componentwise Splitting

Formalizes Proposition 3.5 (Equation (3.7)) and componentwise `SymMat.sigmaSum` splitting from
Section 3 of Zhou Mai (`arXiv:2309.05009v1`): inner and outer decomposing maps, forward and converse
matrix isomorphisms, the exact decomposing-map bijection for Equation (3.7), and general
componentwise splitting of `insertMulti` into an indexed direct sum `SymMat.sigmaSum`.
Proposition 3.6 (Equation (3.8)) and Remark 3.2 are formalized in `InsertionFourPart.lean`.

## Main declarations

- `Papers.arxiv_2309_05009.prop35InnerDecomp`, `prop35OuterDecomp`,
  `Papers.arxiv_2309_05009.prop_3_5_insertMulti_nested_single`,
  `Papers.arxiv_2309_05009.prop_3_5_insertMulti_converse`,
  `Papers.arxiv_2309_05009.prop_3_5_decompEquiv`: Proposition 3.5 (Equation (3.7)) and its
  forward/converse decomposing-map equivalence.
- `Papers.arxiv_2309_05009.sigmaSum_insertMulti_partition`: general componentwise splitting of
  `insertMulti` on an indexed direct sum `SymMat.sigmaSum`.

## Source correspondence

Formalizes Proposition 3.5 (Equation (3.7)) of Zhou Mai, *Dual of the Hopf Algebra Consisting of
the Adjacency Matrices*, `arXiv:2309.05009v1` (`main.tex`, lines
2696–2814). Proposition 3.6 (Equation (3.8)) and Remark 3.2 (`main.tex`, lines 2816–3114) are
formalized in `InsertionFourPart.lean`.

## Formalization Notes

1. Proposition 3.5 (`main.tex`:2697–2698) states connectedness and `n ≥ m` (`|S_N| ≥ |S_M|`);
   neither hypothesis is required, and both are dropped throughout.
2. In the proof (`main.tex`:2743), `[n] = Γ ∪ Γᶜ` is a typographical slip for `[n] = Λ ∪ Λᶜ`.
-/

public section

namespace Papers.arxiv_2309_05009

universe u

open scoped BigOperators

/-! ### Helper equivalences for embedding complements and `MultiDecompMap` transport -/

private lemma liftInnerM_val {V_Q S_M S_N : Type*} {V_M : S_M → Type*} [Fintype S_N]
    {pos_M : S_M ↪ V_Q} {pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M} (i : S_M)
    (wM : {w : V_M i // ∀ j : insertFiberInM pos_M pos_N i, w ≠ fiberMVertPos pos_M pos_N i j}) :
    (liftInnerM i wM).1 = Sum.inl ⟨i, wM.1⟩ := rfl

private lemma liftOuterU_val {V_Q S_M : Type*} {S_N : Type u} {V_M : S_M → Type u}
    [Fintype S_M] [Fintype S_N] {pos_M : S_M ↪ V_Q}
    {pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M}
    (u : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s}) :
    (liftOuterU u).1 = u.1 := rfl

private lemma liftInnerU_val {V_Q S_M : Type*} {S_N : Type u} {V_M : S_M → Type u}
    [Fintype S_M] [Fintype S_N] {pos_M : S_M ↪ V_Q}
    {pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M}
    (u : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s}) :
    (liftInnerU u).1 = Sum.inr (liftOuterU u) := rfl

private lemma liftInactiveM_val {V_Q S_M : Type*} {S_N : Type u} {V_M : S_M → Type u}
    [Fintype S_M] [Fintype S_N] {pos_M : S_M ↪ V_Q}
    {pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M}
    (i : inactiveTargetM pos_M pos_N) (wM : V_M i.1) :
    (liftInactiveM i wM).1 = Sum.inl ⟨i.1, wM⟩ := rfl

private noncomputable def sumComplEquiv {A W : Type*} (e : A ↪ W) :
    A ⊕ {w : W // ∀ a : A, w ≠ e a} ≃ W := by
  classical
  refine
    { toFun := Sum.elim e Subtype.val
      invFun := fun w ↦
        if h : ∃ a : A, e a = w then Sum.inl h.choose
        else Sum.inr ⟨w, fun a ha ↦ h ⟨a, ha.symm⟩⟩
      left_inv := fun
        | Sum.inl a => by
          have hex : ∃ b : A, e b = e a := ⟨a, rfl⟩
          simp only [Sum.elim_inl, hex, ↓reduceDIte]
          exact congrArg Sum.inl (e.injective hex.choose_spec)
        | Sum.inr w => by
          have hex : ¬ ∃ a : A, e a = w.1 := fun ⟨a, ha⟩ ↦ w.2 a ha.symm
          simp [hex]
      right_inv := fun w ↦ by
        by_cases h : ∃ a : A, e a = w
        · simp [h, h.choose_spec]
        · simp [h] }

private lemma sum_eq_sum_emb_add_sum_compl {A W : Type*} [Fintype A] [Fintype W]
    (e : A ↪ W) [Fintype {w : W // ∀ a : A, w ≠ e a}] (f : W → ℕ) :
    ∑ w : W, f w = (∑ a : A, f (e a)) + ∑ w : {w : W // ∀ a : A, w ≠ e a}, f w.1 := by
  calc ∑ w : W, f w
      = ∑ x : A ⊕ {w : W // ∀ a : A, w ≠ e a}, f (sumComplEquiv e x) :=
          (Fintype.sum_equiv (sumComplEquiv e) _ f fun _ ↦ rfl).symm
    _ = (∑ a : A, f (e a)) + ∑ w : {w : W // ∀ a : A, w ≠ e a}, f w.1 := by
          rw [Fintype.sum_sum_type]; rfl

private lemma multiDecomp_heq {V_Q S_M S_N : Type*} {V_M : S_M → Type*} {W_N : S_N → Type*}
    [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)] (Q : SymMat V_Q)
    (M_fam : ∀ i : S_M, SymMat (V_M i)) (pos_M : S_M ↪ V_Q)
    (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)
    {τ₁ τ₂ : MultiDecompMap Q V_M pos_M} (h : τ₁ = τ₂)
    (f₁ : MultiDecompMap (Q.insertMulti M_fam pos_M τ₁) W_N pos_N)
    (f₂ : MultiDecompMap (Q.insertMulti M_fam pos_M τ₂) W_N pos_N)
    (hext : ∀ j z w, f₁.splitExt j z w = f₂.splitExt j z w)
    (hcr : ∀ j₁ j₂ w₁ w₂, f₁.splitCross j₁ j₂ w₁ w₂ = f₂.splitCross j₁ j₂ w₁ w₂) :
    f₁ ≍ f₂ := by
  subst h
  exact heq_of_eq (MultiDecompMap.ext
    (funext fun j ↦ funext fun z ↦ funext (hext j z))
    (funext fun j₁ ↦ funext fun j₂ ↦ funext fun w₁ ↦ funext (hcr j₁ j₂ w₁)))

/-! ### Proposition 3.5 / Equation (3.7): Forward nested isomorphism
(`main.tex` lines 2696–2814) -/

/-- Inner decomposing map `κ_i` on `M_i` (`i ∈ Γ`) extracted from `(τ, ι)`. -/
noncomputable def prop35InnerDecomp {V_Q S_M : Type*} {S_N : Type u}
    [Fintype S_M] [Fintype S_N] {V_M : S_M → Type u} {W_N : S_N → Type u}
    (Q : SymMat V_Q) (M_fam : ∀ i : S_M, SymMat (V_M i)) [∀ i, Fintype (V_M i)]
    [∀ j, Fintype (W_N j)] (pos_M : S_M ↪ V_Q) (τ : MultiDecompMap Q V_M pos_M)
    (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)
    (ι : MultiDecompMap (Q.insertMulti M_fam pos_M τ) W_N pos_N)
    (i : activeTargetM pos_M pos_N) :
    MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
      (fiberMVertPos pos_M pos_N i.1) where
  splitExt j wM wN := ι.splitExt j.1 (liftInnerM i.1 wM) wN
  sum_splitExt j wM := by
    refine (ι.sum_splitExt j.1 _).trans ?_
    rw [pos_N_targetMVert i.1 j, liftInnerM_val, fiberMVertPos_apply]
    exact SymMat.insertMulti_mat_inl_same Q M_fam pos_M τ i.1 _ wM.1
  splitCross j₁ j₂ w₁ w₂ := ι.splitCross j₁.1 j₂.1 w₁ w₂
  symm_splitCross j₁ j₂ w₁ w₂ := ι.symm_splitCross j₁.1 j₂.1 w₁ w₂
  sum_splitCross j₁ j₂ := by
    refine (ι.sum_splitCross j₁.1 j₂.1).trans ?_
    rw [pos_N_targetMVert i.1 j₁, pos_N_targetMVert i.1 j₂,
      fiberMVertPos_apply, fiberMVertPos_apply]
    exact SymMat.insertMulti_mat_inl_same Q M_fam pos_M τ i.1 _ _

section Prop35ForwardHelpers

variable {V_Q S_M : Type*} {S_N : Type u} [Fintype S_M] [Fintype S_N]
  {V_M : S_M → Type u} (W_N : S_N → Type u) [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
  (Q : SymMat V_Q) (M_fam : ∀ i : S_M, SymMat (V_M i)) (N_fam : ∀ j : S_N, SymMat (W_N j))
  (pos_M : S_M ↪ V_Q) (τ : MultiDecompMap Q V_M pos_M)
  (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)
  (ι : MultiDecompMap (Q.insertMulti M_fam pos_M τ) W_N pos_N)

omit [Fintype S_M] [Fintype S_N] in
private lemma nested_sum_inl_inr (j : S_N)
    (y : {z : MultiInsertVert V_Q V_M pos_M // ∀ t : S_N, z ≠ pos_N t}) :
    (∑ wN : W_N j,
      ((Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
        (Sum.inl ⟨j, wN⟩) (Sum.inr y)) =
      (Q.insertMulti M_fam pos_M τ).mat (pos_N j) y.1 :=
  (Finset.sum_congr rfl fun wN _ ↦
    SymMat.insertMulti_mat_inl_inr _ N_fam pos_N ι j wN y).trans (ι.sum_splitExt j y)

omit [Fintype S_M] [Fintype S_N] in
private lemma nested_sum_inl_inl_ne {j₁ j₂ : S_N} (hne : j₁ ≠ j₂) :
    (∑ w₁ : W_N j₁, ∑ w₂ : W_N j₂,
      ((Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
        (Sum.inl ⟨j₁, w₁⟩) (Sum.inl ⟨j₂, w₂⟩)) =
      (Q.insertMulti M_fam pos_M τ).mat (pos_N j₁) (pos_N j₂) :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    SymMat.insertMulti_mat_inl_ne _ N_fam pos_N ι hne _ _).trans (ι.sum_splitCross j₁ j₂)

private lemma nested_sum_fiber_M (i : activeTargetM pos_M pos_N)
    [instF : Fintype (nestedVertFamily V_M W_N pos_M pos_N (Sum.inr (Sum.inl i)))]
    (f : V_M i.1 → ℕ)
    (g : nestedVertFamily V_M W_N pos_M pos_N (Sum.inr (Sum.inl i)) → ℕ)
    (h1 : ∀ j : insertFiberInM pos_M pos_N i.1,
      (∑ wN : W_N j.1, g (Sum.inl ⟨j, wN⟩)) = f (fiberMVertPos pos_M pos_N i.1 j))
    (h2 : ∀ wM : {w : V_M i.1 // ∀ j : insertFiberInM pos_M pos_N i.1,
      w ≠ fiberMVertPos pos_M pos_N i.1 j}, g (Sum.inr wM) = f wM.1) :
    (∑ z, g z) = ∑ w : V_M i.1, f w := by
  classical
  let instSum : Fintype (MultiInsertVert (V_M i.1)
      (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1) (fiberMVertPos pos_M pos_N i.1)) :=
    @instFintypeSum _ _ Sigma.instFintype (Subtype.fintype _)
  rw [Subsingleton.elim instF instSum, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp_rw [h1, h2]
  exact (sum_eq_sum_emb_add_sum_compl (fiberMVertPos pos_M pos_N i.1) f).symm

private lemma nested_sum_ext_right (s : NestedIdx pos_M pos_N)
    (u : {v : V_Q // ∀ t : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N t}) :
    (∑ z, ((Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
      ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s, z⟩))
      ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inr u))) =
      Q.mat (nestedPos pos_M pos_N s) u.1 := by
  classical
  rcases s with j | i | i
  · simp only [nestedVertEquiv_symm_inl_inl, nestedVertEquiv_symm_inr, nestedPos_inl]
    refine (nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ pos_N ι j.1 (liftInnerU u)).trans ?_
    rw [pos_N_targetQVert j, liftInnerU_val, SymMat.insertMulti_mat_inr_inr, liftOuterU_val]
  · simp only [nestedVertEquiv_symm_inr, nestedPos_inr_inl]
    refine (nested_sum_fiber_M W_N pos_M pos_N i (fun w ↦ τ.splitExt i.1 (liftOuterU u) w) _
      (fun j ↦ ?_) (fun wM ↦ ?_)).trans
      ((τ.sum_splitExt i.1 (liftOuterU u)).trans (by rw [liftOuterU_val]))
    · simp only [nestedVertEquiv_symm_inl_inr_inl_inl]
      refine (nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ pos_N ι j.1 (liftInnerU u)).trans ?_
      rw [pos_N_targetMVert i.1 j, liftInnerU_val, SymMat.insertMulti_mat_inl_inr,
        fiberMVertPos_apply]
    · simp only [nestedVertEquiv_symm_inl_inr_inl_inr]
      rw [SymMat.insertMulti_mat_inr_inr, liftInnerM_val, liftInnerU_val,
        SymMat.insertMulti_mat_inl_inr]
  · simp only [nestedVertEquiv_symm_inr, nestedPos_inr_inr]
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans
      ((τ.sum_splitExt i.1 (liftOuterU u)).trans (by rw [liftOuterU_val]))
    simp only [nestedVertEquiv_symm_inl_inr_inr]
    rw [SymMat.insertMulti_mat_inr_inr, liftInactiveM_val, liftInnerU_val,
      SymMat.insertMulti_mat_inl_inr]

private noncomputable def midRowVal (s : NestedIdx pos_M pos_N)
    (v : MultiInsertVert V_Q V_M pos_M) : ℕ :=
  match s with
  | Sum.inl j => (Q.insertMulti M_fam pos_M τ).mat (Sum.inr (targetQVert j)) v
  | Sum.inr (Sum.inl i) => ∑ w : V_M i.1, (Q.insertMulti M_fam pos_M τ).mat (Sum.inl ⟨i.1, w⟩) v
  | Sum.inr (Sum.inr i) => ∑ w : V_M i.1, (Q.insertMulti M_fam pos_M τ).mat (Sum.inl ⟨i.1, w⟩) v

private lemma nested_sum_left_inr (s : NestedIdx pos_M pos_N)
    (y : {z : MultiInsertVert V_Q V_M pos_M // ∀ t : S_N, z ≠ pos_N t}) :
    (∑ z, ((Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
      ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s, z⟩)) (Sum.inr y)) =
      midRowVal Q M_fam pos_M τ pos_N s y.1 := by
  classical
  rcases s with j | i | i
  · simp only [nestedVertEquiv_symm_inl_inl, midRowVal]
    refine (nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ pos_N ι j.1 y).trans ?_
    rw [pos_N_targetQVert j]
  · refine nested_sum_fiber_M W_N pos_M pos_N i
      (fun w ↦ (Q.insertMulti M_fam pos_M τ).mat (Sum.inl ⟨i.1, w⟩) y.1) _
      (fun j ↦ ?_) (fun wM ↦ ?_)
    · simp only [nestedVertEquiv_symm_inl_inr_inl_inl]
      refine (nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ pos_N ι j.1 y).trans ?_
      rw [pos_N_targetMVert i.1 j, fiberMVertPos_apply]
    · simp only [nestedVertEquiv_symm_inl_inr_inl_inr]
      rw [SymMat.insertMulti_mat_inr_inr, liftInnerM_val]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [nestedVertEquiv_symm_inl_inr_inr]
    rw [SymMat.insertMulti_mat_inr_inr, liftInactiveM_val]

private lemma nested_sum_left_inl (s₁ : NestedIdx pos_M pos_N) {j₂ : S_N}
    (hne : match s₁ with
      | Sum.inl j₁ => j₁.1 ≠ j₂
      | Sum.inr (Sum.inl i₁) => j₂ ∉ insertFiberInM pos_M pos_N i₁.1
      | Sum.inr (Sum.inr _) => True) :
    (∑ z₁, ∑ w₂ : W_N j₂,
      ((Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
        ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s₁, z₁⟩)) (Sum.inl ⟨j₂, w₂⟩)) =
      midRowVal Q M_fam pos_M τ pos_N s₁ (pos_N j₂) := by
  classical
  let lhs := (Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι
  rcases s₁ with j₁ | i₁ | i₁
  · simp only [nestedVertEquiv_symm_inl_inl, midRowVal]
    refine (nested_sum_inl_inl_ne W_N Q M_fam N_fam pos_M τ pos_N ι hne).trans ?_
    rw [pos_N_targetQVert j₁]
  · refine nested_sum_fiber_M W_N pos_M pos_N i₁
      (fun w ↦ (Q.insertMulti M_fam pos_M τ).mat (Sum.inl ⟨i₁.1, w⟩) (pos_N j₂)) _
      (fun j₁ ↦ ?_) (fun wM ↦ ?_)
    · simp only [nestedVertEquiv_symm_inl_inr_inl_inl]
      have hnej : j₁.1 ≠ j₂ := fun e ↦ hne (e ▸ j₁.2)
      refine (nested_sum_inl_inl_ne W_N Q M_fam N_fam pos_M τ pos_N ι hnej).trans ?_
      rw [pos_N_targetMVert i₁.1 j₁, fiberMVertPos_apply]
    · simp only [nestedVertEquiv_symm_inl_inr_inl_inr]
      refine (Finset.sum_congr rfl fun w₂ _ ↦ lhs.mat_symm _ _).trans ?_
      refine (nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ pos_N ι j₂ _).trans ?_
      rw [liftInnerM_val]
      exact (Q.insertMulti M_fam pos_M τ).mat_symm _ _
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [nestedVertEquiv_symm_inl_inr_inr]
    refine (Finset.sum_congr rfl fun w₂ _ ↦ lhs.mat_symm _ _).trans ?_
    refine (nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ pos_N ι j₂ _).trans ?_
    rw [liftInactiveM_val]
    exact (Q.insertMulti M_fam pos_M τ).mat_symm _ _

private lemma nested_sum_cross {s₁ s₂ : NestedIdx pos_M pos_N} (hs : s₁ ≠ s₂) :
    (∑ z₁, ∑ z₂,
      ((Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
        ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s₁, z₁⟩))
        ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s₂, z₂⟩))) =
      Q.mat (nestedPos pos_M pos_N s₁) (nestedPos pos_M pos_N s₂) := by
  classical
  let lhs := (Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι
  have hmid : (∑ z₁, ∑ z₂, lhs.mat ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s₁, z₁⟩))
      ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s₂, z₂⟩))) =
      match s₂ with
      | Sum.inl j₂ => midRowVal Q M_fam pos_M τ pos_N s₁ (Sum.inr (targetQVert j₂))
      | Sum.inr (Sum.inl i₂) =>
          ∑ w₂ : V_M i₂.1, midRowVal Q M_fam pos_M τ pos_N s₁ (Sum.inl ⟨i₂.1, w₂⟩)
      | Sum.inr (Sum.inr i₂) =>
          ∑ w₂ : V_M i₂.1, midRowVal Q M_fam pos_M τ pos_N s₁ (Sum.inl ⟨i₂.1, w₂⟩) := by
    rcases s₂ with j₂ | i₂ | i₂
    · simp only [nestedVertEquiv_symm_inl_inl]
      rw [Subsingleton.elim (instFintypeNestedVertFamily V_M W_N pos_M pos_N (Sum.inl j₂))
        (inferInstance : Fintype (W_N j₂.1))]
      refine (nested_sum_left_inl W_N Q M_fam N_fam pos_M τ pos_N ι s₁ (j₂ := j₂.1) ?_).trans
        (by rw [pos_N_targetQVert j₂])
      rcases s₁ with j₁ | i₁ | i₁
      · exact fun e ↦ hs (congrArg Sum.inl (Subtype.ext e))
      · intro hf
        obtain ⟨u, hu⟩ := (mem_insertTargetInQ_iff pos_M pos_N j₂.1).mp j₂.2
        obtain ⟨w, hw⟩ := (mem_insertFiberInM_iff pos_M pos_N i₁.1 j₂.1).mp hf
        exact Sum.inl_ne_inr (hw.symm.trans hu)
      · trivial
    · refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans ?_
      rw [Finset.sum_comm]
      refine nested_sum_fiber_M W_N pos_M pos_N i₂
        (fun w₂ ↦ midRowVal Q M_fam pos_M τ pos_N s₁ (Sum.inl ⟨i₂.1, w₂⟩)) _
        (fun j₂ ↦ ?_) (fun wM₂ ↦ ?_)
      · simp only [nestedVertEquiv_symm_inl_inr_inl_inl]
        rw [Finset.sum_comm]
        refine (nested_sum_left_inl W_N Q M_fam N_fam pos_M τ pos_N ι s₁ (j₂ := j₂.1) ?_).trans
          (by rw [pos_N_targetMVert i₂.1 j₂, fiberMVertPos_apply])
        rcases s₁ with j₁ | i₁ | i₁
        · intro e
          obtain ⟨u, hu⟩ := (mem_insertTargetInQ_iff pos_M pos_N j₁.1).mp j₁.2
          obtain ⟨w, hw⟩ := (mem_insertFiberInM_iff pos_M pos_N i₂.1 j₂.1).mp j₂.2
          exact Sum.inl_ne_inr (hw.symm.trans (e ▸ hu))
        · intro hf
          obtain ⟨w₁, hw₁⟩ := (mem_insertFiberInM_iff pos_M pos_N i₁.1 j₂.1).mp hf
          obtain ⟨w₂, hw₂⟩ := (mem_insertFiberInM_iff pos_M pos_N i₂.1 j₂.1).mp j₂.2
          have hi : i₁ = i₂ := Subtype.ext (congrArg Sigma.fst (Sum.inl.inj (hw₁.symm.trans hw₂)))
          exact hs (congrArg (Sum.inr ∘ Sum.inl) hi)
        · trivial
      · simp only [nestedVertEquiv_symm_inl_inr_inl_inr]
        refine (nested_sum_left_inr W_N Q M_fam N_fam pos_M τ pos_N ι s₁
          (liftInnerM i₂.1 wM₂)).trans ?_
        rw [liftInnerM_val]
    · rw [Subsingleton.elim
        (instFintypeNestedVertFamily V_M W_N pos_M pos_N (Sum.inr (Sum.inr i₂)))
        (inferInstance : Fintype (V_M i₂.1)), Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      simp only [nestedVertEquiv_symm_inl_inr_inr]
      refine (nested_sum_left_inr W_N Q M_fam N_fam pos_M τ pos_N ι s₁
        (liftInactiveM i₂ w₂)).trans ?_
      rw [liftInactiveM_val]
  rw [hmid]
  rcases s₁ with j₁ | i₁ | i₁ <;> rcases s₂ with j₂ | i₂ | i₂ <;>
    simp only [midRowVal, nestedPos_inl, nestedPos_inr_inl, nestedPos_inr_inr]
  · exact SymMat.insertMulti_mat_inr_inr Q M_fam pos_M τ (targetQVert j₁) (targetQVert j₂)
  · refine (Finset.sum_congr rfl fun w₂ _ ↦ ?_).trans
      ((τ.sum_splitExt i₂.1 (targetQVert j₁)).trans (Q.mat_symm _ _))
    exact SymMat.insertMulti_mat_inr_inl Q M_fam pos_M τ (targetQVert j₁) i₂.1 w₂
  · refine (Finset.sum_congr rfl fun w₂ _ ↦ ?_).trans
      ((τ.sum_splitExt i₂.1 (targetQVert j₁)).trans (Q.mat_symm _ _))
    exact SymMat.insertMulti_mat_inr_inl Q M_fam pos_M τ (targetQVert j₁) i₂.1 w₂
  · refine (Finset.sum_congr rfl fun w₁ _ ↦ ?_).trans (τ.sum_splitExt i₁.1 (targetQVert j₂))
    exact SymMat.insertMulti_mat_inl_inr Q M_fam pos_M τ i₁.1 w₁ (targetQVert j₂)
  · have hne : i₁.1 ≠ i₂.1 := fun e ↦ hs (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext e))
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_).trans
      (by rw [Finset.sum_comm]; exact τ.sum_splitCross i₁.1 i₂.1)
    exact SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ hne _ _
  · have hne : i₁.1 ≠ i₂.1 := fun e ↦ (mem_inactiveTargetM_iff pos_M pos_N i₂.1).mp i₂.2
      (e ▸ (mem_activeTargetM_iff pos_M pos_N i₁.1).mp i₁.2)
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_).trans
      (by rw [Finset.sum_comm]; exact τ.sum_splitCross i₁.1 i₂.1)
    exact SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ hne _ _
  · refine (Finset.sum_congr rfl fun w₁ _ ↦ ?_).trans (τ.sum_splitExt i₁.1 (targetQVert j₂))
    exact SymMat.insertMulti_mat_inl_inr Q M_fam pos_M τ i₁.1 w₁ (targetQVert j₂)
  · have hne : i₁.1 ≠ i₂.1 := fun e ↦ (mem_inactiveTargetM_iff pos_M pos_N i₁.1).mp i₁.2
      (e.symm ▸ (mem_activeTargetM_iff pos_M pos_N i₂.1).mp i₂.2)
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_).trans
      (by rw [Finset.sum_comm]; exact τ.sum_splitCross i₁.1 i₂.1)
    exact SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ hne _ _
  · have hne : i₁.1 ≠ i₂.1 := fun e ↦ hs (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext e))
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_).trans
      (by rw [Finset.sum_comm]; exact τ.sum_splitCross i₁.1 i₂.1)
    exact SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ hne _ _

end Prop35ForwardHelpers

/-- Outer decomposing map on `Q` for the nested insertion RHS of Equation (3.7). -/
noncomputable def prop35OuterDecomp {V_Q S_M : Type*} {S_N : Type u}
    [Fintype S_M] [Fintype S_N] {V_M : S_M → Type u} (W_N : S_N → Type u)
    [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)] (Q : SymMat V_Q)
    (M_fam : ∀ i : S_M, SymMat (V_M i)) (N_fam : ∀ j : S_N, SymMat (W_N j))
    (pos_M : S_M ↪ V_Q) (τ : MultiDecompMap Q V_M pos_M)
    (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)
    (ι : MultiDecompMap (Q.insertMulti M_fam pos_M τ) W_N pos_N) :
    MultiDecompMap Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) := by
  classical
  let eqV := nestedVertEquiv V_M W_N pos_M pos_N
  let lhs := (Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι
  exact
    { splitExt := fun s u z ↦ lhs.mat (eqV.symm (Sum.inl ⟨s, z⟩)) (eqV.symm (Sum.inr u))
      sum_splitExt := fun s u ↦ nested_sum_ext_right W_N Q M_fam N_fam pos_M τ pos_N ι s u
      splitCross := fun s₁ s₂ z₁ z₂ ↦
        if s₁ = s₂ then 0 else lhs.mat (eqV.symm (Sum.inl ⟨s₁, z₁⟩)) (eqV.symm (Sum.inl ⟨s₂, z₂⟩))
      symm_splitCross := fun s₁ s₂ z₁ z₂ ↦ by
        by_cases h : s₁ = s₂
        · subst h; simp
        · have h' : s₂ ≠ s₁ := Ne.symm h
          simp only [h, h', ↓reduceIte]; exact lhs.mat_symm _ _
      sum_splitCross := fun s₁ s₂ ↦ by
        by_cases hs : s₁ = s₂
        · subst hs; simp
        · simp only [hs, ↓reduceIte]
          exact nested_sum_cross W_N Q M_fam N_fam pos_M τ pos_N ι hs }

/-- Proposition 3.5 (`main.tex` lines 2696–2814, Equation (3.7)): nested multi-vertex insertion
`((N)_{S_N} ↪ (M)_{S_M} ↪ Q)` is isomorphic to inserting `((N)_{Λᶜ}, (M)_{Γᶜ}, (N)_{Λ_i} ↪ M_i)`
into `Q` (without requiring `|S_N| ≥ |S_M|`). -/
noncomputable def prop_3_5_insertMulti_nested_single {V_Q S_M : Type*} {S_N : Type u}
    [Fintype S_M] [Fintype S_N] {V_M : S_M → Type u} {W_N : S_N → Type u}
    [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)] (Q : SymMat V_Q)
    (M_fam : ∀ i : S_M, SymMat (V_M i)) (N_fam : ∀ j : S_N, SymMat (W_N j))
    (pos_M : S_M ↪ V_Q) (τ : MultiDecompMap Q V_M pos_M)
    (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)
    (ι : MultiDecompMap (Q.insertMulti M_fam pos_M τ) W_N pos_N) :
    MatrixIso ((Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι)
      (Q.insertMulti
        (nestedMatFamily M_fam N_fam pos_M pos_N (prop35InnerDecomp Q M_fam pos_M τ pos_N ι))
        (nestedPos pos_M pos_N)
        (prop35OuterDecomp W_N Q M_fam N_fam pos_M τ pos_N ι)) := by
  let eqV := nestedVertEquiv V_M W_N pos_M pos_N
  let κ := prop35InnerDecomp Q M_fam pos_M τ pos_N ι
  let τ' := prop35OuterDecomp W_N Q M_fam N_fam pos_M τ pos_N ι
  let lhs := (Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι
  let rhs := Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ) (nestedPos pos_M pos_N) τ'
  have hsym : ∀ a b, lhs.mat (eqV.symm a) (eqV.symm b) = rhs.mat a b := by
    intro a b
    dsimp only [eqV, lhs, rhs]
    rcases a with ⟨s₁, z₁⟩ | u₁ <;> rcases b with ⟨s₂, z₂⟩ | u₂
    · by_cases hs : s₁ = s₂
      · subst hs
        rw [SymMat.insertMulti_mat_inl_same]
        rcases s₁ with j | i | i
        · simp only [nestedVertEquiv_symm_inl_inl]
          change lhs.mat (Sum.inl ⟨j.1, z₁⟩) (Sum.inl ⟨j.1, z₂⟩) = (N_fam j.1).mat z₁ z₂
          exact SymMat.insertMulti_mat_inl_same _ N_fam pos_N ι j.1 z₁ z₂
        · rcases z₁ with ⟨j₁, w₁⟩ | wM₁ <;> rcases z₂ with ⟨j₂, w₂⟩ | wM₂
          · by_cases hj : j₁ = j₂
            · subst hj; simp only [nestedVertEquiv_symm_inl_inr_inl_inl]
              change lhs.mat (Sum.inl ⟨j₁.1, w₁⟩) (Sum.inl ⟨j₁.1, w₂⟩) =
                ((M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
                  (fiberMVertPos pos_M pos_N i.1) (κ i)).mat
                  (Sum.inl ⟨j₁, w₁⟩) (Sum.inl ⟨j₁, w₂⟩)
              rw [SymMat.insertMulti_mat_inl_same, SymMat.insertMulti_mat_inl_same]
            · have hne : j₁.1 ≠ j₂.1 := fun e ↦ hj (Subtype.ext e)
              simp only [nestedVertEquiv_symm_inl_inr_inl_inl]
              change lhs.mat (Sum.inl ⟨j₁.1, w₁⟩) (Sum.inl ⟨j₂.1, w₂⟩) =
                ((M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
                  (fiberMVertPos pos_M pos_N i.1) (κ i)).mat
                  (Sum.inl ⟨j₁, w₁⟩) (Sum.inl ⟨j₂, w₂⟩)
              rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hne,
                SymMat.insertMulti_mat_inl_ne _ _ _ _ hj]; rfl
          · simp only [nestedVertEquiv_symm_inl_inr_inl_inl, nestedVertEquiv_symm_inl_inr_inl_inr]
            change lhs.mat (Sum.inl ⟨j₁.1, w₁⟩) (Sum.inr (liftInnerM i.1 wM₂)) =
              ((M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
                (fiberMVertPos pos_M pos_N i.1) (κ i)).mat (Sum.inl ⟨j₁, w₁⟩) (Sum.inr wM₂)
            rw [SymMat.insertMulti_mat_inl_inr, SymMat.insertMulti_mat_inl_inr]; rfl
          · simp only [nestedVertEquiv_symm_inl_inr_inl_inl, nestedVertEquiv_symm_inl_inr_inl_inr]
            change lhs.mat (Sum.inr (liftInnerM i.1 wM₁)) (Sum.inl ⟨j₂.1, w₂⟩) =
              ((M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
                (fiberMVertPos pos_M pos_N i.1) (κ i)).mat (Sum.inr wM₁) (Sum.inl ⟨j₂, w₂⟩)
            rw [SymMat.insertMulti_mat_inr_inl, SymMat.insertMulti_mat_inr_inl]; rfl
          · simp only [nestedVertEquiv_symm_inl_inr_inl_inr]
            change lhs.mat (Sum.inr (liftInnerM i.1 wM₁)) (Sum.inr (liftInnerM i.1 wM₂)) =
              ((M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
                (fiberMVertPos pos_M pos_N i.1) (κ i)).mat (Sum.inr wM₁) (Sum.inr wM₂)
            rw [SymMat.insertMulti_mat_inr_inr, SymMat.insertMulti_mat_inr_inr,
              liftInnerM_val, liftInnerM_val]
            exact SymMat.insertMulti_mat_inl_same Q M_fam pos_M τ i.1 wM₁.1 wM₂.1
        · simp only [nestedVertEquiv_symm_inl_inr_inr]
          change lhs.mat (Sum.inr (liftInactiveM i z₁)) (Sum.inr (liftInactiveM i z₂)) =
            (M_fam i.1).mat z₁ z₂
          rw [SymMat.insertMulti_mat_inr_inr, liftInactiveM_val, liftInactiveM_val]
          exact SymMat.insertMulti_mat_inl_same Q M_fam pos_M τ i.1 z₁ z₂
      · rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs]
        dsimp only [τ', prop35OuterDecomp]; simp [hs]
    · rw [SymMat.insertMulti_mat_inl_inr]; rfl
    · rw [SymMat.insertMulti_mat_inr_inl]; exact lhs.mat_symm _ _
    · simp only [nestedVertEquiv_symm_inr]
      rw [SymMat.insertMulti_mat_inr_inr, liftInnerU_val, liftInnerU_val,
        SymMat.insertMulti_mat_inr_inr, liftOuterU_val, liftOuterU_val]
      exact (SymMat.insertMulti_mat_inr_inr Q _ _ _ u₁ u₂).symm
  refine { toEquiv := eqV, map_mat := fun x y ↦ ?_ }
  have hxy := hsym (eqV x) (eqV y)
  simpa [eqV.left_inv x, eqV.left_inv y] using hxy

/-! ### Proposition 3.5 Converse & Decomposing-Map Bijection (`main.tex` lines 2696–2814) -/

section Prop35Converse

variable {V_Q S_M : Type*} {S_N : Type u} [Fintype S_M] [Fintype S_N]
  {V_M : S_M → Type u} (W_N : S_N → Type u) [∀ j, Fintype (W_N j)]
  (Q : SymMat V_Q) (M_fam : ∀ i : S_M, SymMat (V_M i)) (N_fam : ∀ j : S_N, SymMat (W_N j))
  (pos_M : S_M ↪ V_Q) (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)

private noncomputable def sumFiberMVal (i : S_M) (wM : V_M i)
    (f : MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) → ℕ) :
    ℕ := by
  classical
  exact if hi : i ∈ activeTargetM pos_M pos_N then
    if hj : ∃ j : insertFiberInM pos_M pos_N i, fiberMVertPos pos_M pos_N i j = wM then
      ∑ wN : W_N hj.choose.1,
        f (Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inl ⟨hj.choose, wN⟩⟩)
    else
      f (Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inr ⟨wM, fun j h ↦ hj ⟨j, h.symm⟩⟩⟩)
  else
    let hic : i ∈ inactiveTargetM pos_M pos_N :=
      (mem_inactiveTargetM_iff pos_M pos_N i).mpr fun h ↦
        hi ((mem_activeTargetM_iff pos_M pos_N i).mpr h)
    f (Sum.inl ⟨Sum.inr (Sum.inr ⟨i, hic⟩), wM⟩)

private noncomputable def sumOuterUVal (u : {v : V_Q // ∀ i : S_M, v ≠ pos_M i})
    (f : MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) → ℕ) :
    ℕ := by
  classical
  exact if hj : ∃ j : insertTargetInQ pos_M pos_N, (targetQVert j).1 = u.1 then
    ∑ wN : W_N hj.choose.1, f (Sum.inl ⟨Sum.inl hj.choose, wN⟩)
  else
    let u' : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s} :=
      ⟨u.1, fun
        | Sum.inl j, h => hj ⟨j, h.symm⟩
        | Sum.inr (Sum.inl i), h => u.2 i.1 h
        | Sum.inr (Sum.inr i), h => u.2 i.1 h⟩
    f (Sum.inr u')

private noncomputable def posSumVal :
    MultiInsertVert V_Q V_M pos_M →
    (MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) → ℕ) → ℕ
  | Sum.inl ⟨i, wM⟩, f => sumFiberMVal W_N pos_M pos_N i wM f
  | Sum.inr u, f => sumOuterUVal W_N pos_M pos_N u f

private lemma sumFiberMVal_hit (i : activeTargetM pos_M pos_N)
    (j : insertFiberInM pos_M pos_N i.1) (f) :
    sumFiberMVal W_N pos_M pos_N i.1 (fiberMVertPos pos_M pos_N i.1 j) f =
      ∑ wN : W_N j.1, f (Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j, wN⟩⟩) := by
  classical
  have hex : ∃ j' : insertFiberInM pos_M pos_N i.1,
      fiberMVertPos pos_M pos_N i.1 j' = fiberMVertPos pos_M pos_N i.1 j := ⟨j, rfl⟩
  dsimp only [sumFiberMVal]
  simp only [i.2, ↓reduceDIte, hex]
  have hch : ∀ j' : insertFiberInM pos_M pos_N i.1,
      fiberMVertPos pos_M pos_N i.1 j' = fiberMVertPos pos_M pos_N i.1 j →
      (∑ wN : W_N j'.1, f (Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j', wN⟩⟩)) =
      (∑ wN : W_N j.1, f (Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j, wN⟩⟩)) := by
    intro j' hj'; cases (fiberMVertPos pos_M pos_N i.1).injective hj'; rfl
  exact hch hex.choose hex.choose_spec

private lemma sumFiberMVal_miss (i : S_M) (wM : V_M i)
    (hne : ∀ t : S_N, (Sum.inl ⟨i, wM⟩ : MultiInsertVert V_Q V_M pos_M) ≠ pos_N t) (f) :
    sumFiberMVal W_N pos_M pos_N i wM f =
      f (nestedVertEquiv V_M W_N pos_M pos_N (Sum.inr ⟨Sum.inl ⟨i, wM⟩, hne⟩)) := by
  classical
  have hno : ¬ ∃ j : insertFiberInM pos_M pos_N i, fiberMVertPos pos_M pos_N i j = wM := by
    rintro ⟨j, hj⟩
    exact hne j.1 ((congrArg (fun w : V_M i ↦ (Sum.inl ⟨i, w⟩ : MultiInsertVert V_Q V_M pos_M))
      hj).symm.trans (pos_N_targetMVert i j).symm)
  dsimp only [sumFiberMVal]
  by_cases hi : i ∈ activeTargetM pos_M pos_N
  · simp only [hi, ↓reduceDIte, hno]
    have heq : (nestedVertEquiv V_M W_N pos_M pos_N).symm
        (Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inr ⟨wM, fun j h ↦ hno ⟨j, h.symm⟩⟩⟩) =
        Sum.inr ⟨Sum.inl ⟨i, wM⟩, hne⟩ := congrArg Sum.inr (Subtype.ext rfl)
    rw [(nestedVertEquiv V_M W_N pos_M pos_N).eq_symm_apply.mp heq.symm]
  · simp only [hi, ↓reduceDIte]
    have hic : i ∈ inactiveTargetM pos_M pos_N := (mem_inactiveTargetM_iff pos_M pos_N i).mpr
      fun h ↦ hi ((mem_activeTargetM_iff pos_M pos_N i).mpr h)
    have heq : (nestedVertEquiv V_M W_N pos_M pos_N).symm
        (Sum.inl ⟨Sum.inr (Sum.inr ⟨i, hic⟩), wM⟩) =
        Sum.inr ⟨Sum.inl ⟨i, wM⟩, hne⟩ := congrArg Sum.inr (Subtype.ext rfl)
    rw [(nestedVertEquiv V_M W_N pos_M pos_N).eq_symm_apply.mp heq.symm]

private lemma sumOuterUVal_hit (j : insertTargetInQ pos_M pos_N) (f) :
    sumOuterUVal W_N pos_M pos_N (targetQVert j) f =
      ∑ wN : W_N j.1, f (Sum.inl ⟨Sum.inl j, wN⟩) := by
  classical
  have hex : ∃ j' : insertTargetInQ pos_M pos_N, (targetQVert j').1 = (targetQVert j).1 :=
    ⟨j, rfl⟩
  dsimp only [sumOuterUVal]
  simp only [hex, ↓reduceDIte]
  have hch : ∀ j' : insertTargetInQ pos_M pos_N,
      (targetQVert j').1 = (targetQVert j).1 →
      (∑ wN : W_N j'.1, f (Sum.inl ⟨Sum.inl j', wN⟩)) =
      (∑ wN : W_N j.1, f (Sum.inl ⟨Sum.inl j, wN⟩)) := by
    intro j' hj'; cases targetQVert_injective hj'; rfl
  exact hch hex.choose hex.choose_spec

private lemma sumOuterUVal_miss (u : {v : V_Q // ∀ i : S_M, v ≠ pos_M i})
    (hne : ∀ t : S_N, (Sum.inr u : MultiInsertVert V_Q V_M pos_M) ≠ pos_N t) (f) :
    sumOuterUVal W_N pos_M pos_N u f =
      f (nestedVertEquiv V_M W_N pos_M pos_N (Sum.inr ⟨Sum.inr u, hne⟩)) := by
  classical
  have hno : ¬ ∃ j : insertTargetInQ pos_M pos_N, (targetQVert j).1 = u.1 := by
    rintro ⟨j, hj⟩
    exact hne j.1 ((congrArg Sum.inr (Subtype.ext hj)).symm.trans (pos_N_targetQVert j).symm)
  dsimp only [sumOuterUVal]
  simp only [hno, ↓reduceDIte]
  let u' : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s} :=
    ⟨u.1, fun
      | Sum.inl j, h => hno ⟨j, h.symm⟩
      | Sum.inr (Sum.inl i), h => u.2 i.1 h
      | Sum.inr (Sum.inr i), h => u.2 i.1 h⟩
  change f (Sum.inr u') = _
  have heq : (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inr u') =
      Sum.inr ⟨Sum.inr u, hne⟩ := by
    rw [nestedVertEquiv_symm_inr]
    refine congrArg Sum.inr (Subtype.ext ?_)
    rw [liftInnerU_val]
    exact congrArg Sum.inr (Subtype.ext (liftOuterU_val u'))
  rw [(nestedVertEquiv V_M W_N pos_M pos_N).eq_symm_apply.mp heq.symm]

private lemma sum_eqV_inl_eq_posSumVal (j : S_N) (f) :
    (∑ wN : W_N j, f (nestedVertEquiv V_M W_N pos_M pos_N (Sum.inl ⟨j, wN⟩))) =
      posSumVal W_N pos_M pos_N (pos_N j) f := by
  cases h : pos_N j with
  | inl p =>
    rcases p with ⟨i, w⟩
    have hi := (mem_activeTargetM_iff pos_M pos_N i).mpr ⟨j, w, h⟩
    have jf := (mem_insertFiberInM_iff pos_M pos_N i j).mpr ⟨w, h⟩
    have hw : fiberMVertPos pos_M pos_N i ⟨j, jf⟩ = w := targetMVert_of_eq h
    have heq : ∀ wN, nestedVertEquiv V_M W_N pos_M pos_N (Sum.inl ⟨j, wN⟩) =
        Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inl ⟨⟨j, jf⟩, wN⟩⟩ := fun _ ↦
      (nestedVertEquiv V_M W_N pos_M pos_N).eq_symm_apply.mp rfl
    simp_rw [heq, posSumVal, ← hw]
    exact (sumFiberMVal_hit W_N pos_M pos_N ⟨i, hi⟩ ⟨j, jf⟩ f).symm
  | inr u =>
    have jq := (mem_insertTargetInQ_iff pos_M pos_N j).mpr ⟨u, h⟩
    have hu : targetQVert ⟨j, jq⟩ = u := Sum.inr.inj ((pos_N_targetQVert ⟨j, jq⟩).symm.trans h)
    have heq : ∀ wN, nestedVertEquiv V_M W_N pos_M pos_N (Sum.inl ⟨j, wN⟩) =
        Sum.inl ⟨Sum.inl ⟨j, jq⟩, wN⟩ := fun _ ↦
      (nestedVertEquiv V_M W_N pos_M pos_N).eq_symm_apply.mp rfl
    simp_rw [heq, posSumVal, ← hu]
    exact (sumOuterUVal_hit W_N pos_M pos_N ⟨j, jq⟩ f).symm

private lemma eqV_inr_eq_posSumVal
    (z : {x : MultiInsertVert V_Q V_M pos_M // ∀ t : S_N, x ≠ pos_N t}) (f) :
    f (nestedVertEquiv V_M W_N pos_M pos_N (Sum.inr z)) =
      posSumVal W_N pos_M pos_N z.1 f := by
  rcases z with ⟨⟨i, wM⟩ | u, hne⟩
  · exact (sumFiberMVal_miss W_N pos_M pos_N i wM hne f).symm
  · exact (sumOuterUVal_miss W_N pos_M pos_N u hne f).symm

private lemma posSumVal_comm (v₁ v₂ : MultiInsertVert V_Q V_M pos_M)
    (g : MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) →
      MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) → ℕ)
    (hg : ∀ x y, g x y = g y x) :
    posSumVal W_N pos_M pos_N v₁ (fun x ↦ posSumVal W_N pos_M pos_N v₂ (fun y ↦ g x y)) =
      posSumVal W_N pos_M pos_N v₂ (fun y ↦ posSumVal W_N pos_M pos_N v₁ (fun x ↦ g y x)) := by
  classical
  rcases v₁ with ⟨i₁, w₁⟩ | u₁ <;> rcases v₂ with ⟨i₂, w₂⟩ | u₂ <;>
    dsimp only [posSumVal, sumFiberMVal, sumOuterUVal] <;> split_ifs <;>
    first
    | exact hg _ _
    | exact Finset.sum_congr rfl fun _ _ ↦ hg _ _
    | exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hg _ _)

variable [∀ i, Fintype (V_M i)]

private lemma sum_sumFiberMVal_act (i : activeTargetM pos_M pos_N)
    [instF : Fintype (nestedVertFamily V_M W_N pos_M pos_N (Sum.inr (Sum.inl i)))] (f) :
    (∑ wM : V_M i.1, sumFiberMVal W_N pos_M pos_N i.1 wM f) =
      ∑ z, f (Sum.inl ⟨Sum.inr (Sum.inl i), z⟩) := by
  classical
  let instSum : Fintype (MultiInsertVert (V_M i.1)
      (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1) (fiberMVertPos pos_M pos_N i.1)) :=
    @instFintypeSum _ _ Sigma.instFintype (Subtype.fintype _)
  rw [sum_eq_sum_emb_add_sum_compl (fiberMVertPos pos_M pos_N i.1)]
  have h1 : (∑ j : insertFiberInM pos_M pos_N i.1,
      sumFiberMVal W_N pos_M pos_N i.1 (fiberMVertPos pos_M pos_N i.1 j) f) =
      ∑ j : insertFiberInM pos_M pos_N i.1,
        ∑ wN : W_N j.1, f (Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j, wN⟩⟩) :=
    Finset.sum_congr rfl fun j _ ↦ sumFiberMVal_hit W_N pos_M pos_N i j f
  have h2 : (∑ wM : {w : V_M i.1 // ∀ j : insertFiberInM pos_M pos_N i.1,
      w ≠ fiberMVertPos pos_M pos_N i.1 j}, sumFiberMVal W_N pos_M pos_N i.1 wM.1 f) =
      ∑ wM, f (Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inr wM⟩) := by
    refine Finset.sum_congr rfl fun wM _ ↦ ?_
    have hno : ¬ ∃ j : insertFiberInM pos_M pos_N i.1,
        fiberMVertPos pos_M pos_N i.1 j = wM.1 := fun ⟨j, hj⟩ ↦ wM.2 j hj.symm
    dsimp only [sumFiberMVal]; simp only [i.2, ↓reduceDIte, hno]
  rw [h1, h2, Subsingleton.elim instF instSum, Fintype.sum_sum_type, Fintype.sum_sigma]

private lemma sum_sumFiberMVal_inact (i : inactiveTargetM pos_M pos_N) (f) :
    (∑ wM : V_M i.1, sumFiberMVal W_N pos_M pos_N i.1 wM f) =
      ∑ wM : V_M i.1, f (Sum.inl ⟨Sum.inr (Sum.inr i), wM⟩) := by
  classical
  have hnot : i.1 ∉ activeTargetM pos_M pos_N := fun hi ↦
    (mem_inactiveTargetM_iff pos_M pos_N i.1).mp i.2
      ((mem_activeTargetM_iff pos_M pos_N i.1).mp hi)
  refine Finset.sum_congr rfl fun wM _ ↦ ?_
  dsimp only [sumFiberMVal]; simp only [hnot, ↓reduceDIte]

/-- Reconstruct outer decomposing map `τ` on `Q` for `M_fam` from nested `(κ, τ')`. -/
noncomputable def prop35ConverseBase
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1))
    (τ' : MultiDecompMap Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N)) :
    MultiDecompMap Q V_M pos_M := by
  classical
  let R := Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ) (nestedPos pos_M pos_N) τ'
  exact
    { splitExt := fun i u wM ↦
        sumFiberMVal W_N pos_M pos_N i wM
          (fun x ↦ sumOuterUVal W_N pos_M pos_N u (fun y ↦ R.mat x y))
      sum_splitExt := fun i u ↦ by
        have hOuter : ∀ (s : NestedIdx pos_M pos_N)
            [instF : Fintype (nestedVertFamily V_M W_N pos_M pos_N s)],
            nestedPos pos_M pos_N s = pos_M i →
            (∑ z, sumOuterUVal W_N pos_M pos_N u (fun y ↦ R.mat (Sum.inl ⟨s, z⟩) y)) =
            Q.mat (pos_M i) u.1 := fun s instF hs ↦ by
          rw [Subsingleton.elim instF (instFintypeNestedVertFamily V_M W_N pos_M pos_N s)]
          dsimp only [sumOuterUVal]
          by_cases hj : ∃ j : insertTargetInQ pos_M pos_N, (targetQVert j).1 = u.1
          · simp only [hj, ↓reduceDIte]
            have hne : s ≠ Sum.inl hj.choose := fun e ↦ by
              have he := congrArg (nestedPos pos_M pos_N) e
              rw [hs, nestedPos_inl, hj.choose_spec] at he
              exact u.2 i he.symm
            refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              SymMat.insertMulti_mat_inl_ne _ _ _ _ hne _ _).trans ?_
            exact (τ'.sum_splitCross s (Sum.inl hj.choose)).trans
              (by rw [hs, nestedPos_inl, hj.choose_spec])
          · simp only [hj, ↓reduceDIte]
            refine (Finset.sum_congr rfl fun _ _ ↦
              SymMat.insertMulti_mat_inl_inr _ _ _ _ _ _ _).trans ?_
            exact (τ'.sum_splitExt s _).trans (by rw [hs])
        by_cases hi : i ∈ activeTargetM pos_M pos_N
        · exact (sum_sumFiberMVal_act W_N pos_M pos_N ⟨i, hi⟩ _).trans
            (hOuter (Sum.inr (Sum.inl ⟨i, hi⟩)) rfl)
        · have hic : i ∈ inactiveTargetM pos_M pos_N := (mem_inactiveTargetM_iff pos_M pos_N i).mpr
            fun h ↦ hi ((mem_activeTargetM_iff pos_M pos_N i).mpr h)
          exact (sum_sumFiberMVal_inact W_N pos_M pos_N ⟨i, hic⟩ _).trans
            (hOuter (Sum.inr (Sum.inr ⟨i, hic⟩)) rfl)
      splitCross := fun i₁ i₂ w₁ w₂ ↦
        if i₁ = i₂ then 0
        else sumFiberMVal W_N pos_M pos_N i₁ w₁
          (fun x ↦ sumFiberMVal W_N pos_M pos_N i₂ w₂ (fun y ↦ R.mat x y))
      symm_splitCross := fun i₁ i₂ w₁ w₂ ↦ by
        by_cases h : i₁ = i₂
        · subst h; simp
        · have h' : i₂ ≠ i₁ := Ne.symm h
          simp only [h, h', ↓reduceIte]
          exact posSumVal_comm W_N pos_M pos_N (Sum.inl ⟨i₁, w₁⟩) (Sum.inl ⟨i₂, w₂⟩)
            R.mat (fun x y ↦ R.mat_symm y x)
      sum_splitCross := fun i₁ i₂ ↦ by
        by_cases hi : i₁ = i₂
        · subst hi; simp
        · simp only [hi, ↓reduceIte]
          have hsum : ∀ {s₁ s₂ : NestedIdx pos_M pos_N}
              [instF₁ : Fintype (nestedVertFamily V_M W_N pos_M pos_N s₁)]
              [instF₂ : Fintype (nestedVertFamily V_M W_N pos_M pos_N s₂)],
              s₁ ≠ s₂ → nestedPos pos_M pos_N s₁ = pos_M i₁ →
              nestedPos pos_M pos_N s₂ = pos_M i₂ →
              (∑ z₁, ∑ z₂, R.mat (Sum.inl ⟨s₁, z₁⟩) (Sum.inl ⟨s₂, z₂⟩)) =
                Q.mat (pos_M i₁) (pos_M i₂) := by
            intro s₁ s₂ instF₁ instF₂ hne h1 h2
            rw [Subsingleton.elim instF₁ (instFintypeNestedVertFamily V_M W_N pos_M pos_N s₁),
              Subsingleton.elim instF₂ (instFintypeNestedVertFamily V_M W_N pos_M pos_N s₂)]
            exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              SymMat.insertMulti_mat_inl_ne _ _ _ _ hne _ _).trans
              ((τ'.sum_splitCross _ _).trans (by rw [h1, h2]))
          rw [Finset.sum_comm]
          by_cases h1 : i₁ ∈ activeTargetM pos_M pos_N <;>
            by_cases h2 : i₂ ∈ activeTargetM pos_M pos_N
          · simp_rw [sum_sumFiberMVal_act
              (instF := instFintypeNestedVertFamily V_M W_N pos_M pos_N _)
              W_N pos_M pos_N ⟨i₁, h1⟩]
            rw [Finset.sum_comm]
            simp_rw [sum_sumFiberMVal_act
              (instF := instFintypeNestedVertFamily V_M W_N pos_M pos_N _)
              W_N pos_M pos_N ⟨i₂, h2⟩]
            exact hsum (fun e ↦ hi (congrArg (fun x : activeTargetM pos_M pos_N ↦ x.1)
              (Sum.inl.inj (Sum.inr.inj e)))) rfl rfl
          · have h2c : i₂ ∈ inactiveTargetM pos_M pos_N :=
              (mem_inactiveTargetM_iff pos_M pos_N i₂).mpr
                fun h ↦ h2 ((mem_activeTargetM_iff pos_M pos_N i₂).mpr h)
            simp_rw [sum_sumFiberMVal_act
              (instF := instFintypeNestedVertFamily V_M W_N pos_M pos_N _)
              W_N pos_M pos_N ⟨i₁, h1⟩]
            rw [Finset.sum_comm]
            simp_rw [sum_sumFiberMVal_inact W_N pos_M pos_N ⟨i₂, h2c⟩]
            exact hsum (s₁ := Sum.inr (Sum.inl ⟨i₁, h1⟩)) (s₂ := Sum.inr (Sum.inr ⟨i₂, h2c⟩))
              (fun e ↦ Sum.inl_ne_inr (Sum.inr.inj e)) rfl rfl
          · have h1c : i₁ ∈ inactiveTargetM pos_M pos_N :=
              (mem_inactiveTargetM_iff pos_M pos_N i₁).mpr
                fun h ↦ h1 ((mem_activeTargetM_iff pos_M pos_N i₁).mpr h)
            simp_rw [sum_sumFiberMVal_inact W_N pos_M pos_N ⟨i₁, h1c⟩]
            rw [Finset.sum_comm]
            simp_rw [sum_sumFiberMVal_act
              (instF := instFintypeNestedVertFamily V_M W_N pos_M pos_N _)
              W_N pos_M pos_N ⟨i₂, h2⟩]
            exact hsum (s₁ := Sum.inr (Sum.inr ⟨i₁, h1c⟩)) (s₂ := Sum.inr (Sum.inl ⟨i₂, h2⟩))
              (fun e ↦ Sum.inl_ne_inr (Sum.inr.inj e).symm) rfl rfl
          · have h1c : i₁ ∈ inactiveTargetM pos_M pos_N :=
              (mem_inactiveTargetM_iff pos_M pos_N i₁).mpr
                fun h ↦ h1 ((mem_activeTargetM_iff pos_M pos_N i₁).mpr h)
            have h2c : i₂ ∈ inactiveTargetM pos_M pos_N :=
              (mem_inactiveTargetM_iff pos_M pos_N i₂).mpr
                fun h ↦ h2 ((mem_activeTargetM_iff pos_M pos_N i₂).mpr h)
            simp_rw [sum_sumFiberMVal_inact W_N pos_M pos_N ⟨i₁, h1c⟩]
            rw [Finset.sum_comm]
            simp_rw [sum_sumFiberMVal_inact W_N pos_M pos_N ⟨i₂, h2c⟩]
            exact hsum (fun e ↦ hi (congrArg (fun x : inactiveTargetM pos_M pos_N ↦ x.1)
              (Sum.inr.inj (Sum.inr.inj e)))) rfl rfl }

/-- Reconstruct outer decomposing map `ι` on `Q.insertMulti M_fam pos_M τ` from `(κ, τ')`. -/
noncomputable def prop35ConverseTop
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1))
    (τ' : MultiDecompMap Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N)) :
    MultiDecompMap
      (Q.insertMulti M_fam pos_M (prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N κ τ'))
      W_N pos_N := by
  classical
  let eqV := nestedVertEquiv V_M W_N pos_M pos_N
  let R := Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ) (nestedPos pos_M pos_N) τ'
  let τ := prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N κ τ'
  exact
    { splitExt := fun j z wN ↦ R.mat (eqV (Sum.inl ⟨j, wN⟩)) (eqV (Sum.inr z))
      sum_splitExt := fun j z ↦ by
        have hcase : (∃ i w, pos_N j = Sum.inl ⟨i, w⟩) ∨ (∃ u, pos_N j = Sum.inr u) := by
          generalize pos_N j = p
          rcases p with ⟨i, w⟩ | u
          · exact Or.inl ⟨i, w, rfl⟩
          · exact Or.inr ⟨u, rfl⟩
        rcases hcase with ⟨i, w, h⟩ | ⟨u, h⟩
        · rcases z with ⟨⟨i', w'⟩ | u', hne⟩
          · by_cases hii : i = i'
            · subst hii
              have hi := (mem_activeTargetM_iff pos_M pos_N i).mpr ⟨j, w, h⟩
              have jf := (mem_insertFiberInM_iff pos_M pos_N i j).mpr ⟨w, h⟩
              have hw : fiberMVertPos pos_M pos_N i ⟨j, jf⟩ = w := targetMVert_of_eq h
              let wSub : {x : V_M i // ∀ t : insertFiberInM pos_M pos_N i,
                  x ≠ fiberMVertPos pos_M pos_N i t} :=
                ⟨w', fun t ht ↦ hne t.1
                  ((congrArg (fun x : V_M i ↦ (Sum.inl ⟨i, x⟩ : MultiInsertVert V_Q V_M pos_M))
                    ht).trans (pos_N_targetMVert i t).symm)⟩
              have e1 : ∀ wN, eqV (Sum.inl ⟨j, wN⟩) =
                  Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inl ⟨⟨j, jf⟩, wN⟩⟩ := fun _ ↦
                eqV.eq_symm_apply.mp rfl
              have e2 : eqV (Sum.inr ⟨Sum.inl ⟨i, w'⟩, hne⟩) =
                  Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inr wSub⟩ :=
                eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
              simp_rw [e1]; rw [e2, h, SymMat.insertMulti_mat_inl_same Q M_fam pos_M τ i w w']
              refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans
                ((κ ⟨i, hi⟩).sum_splitExt ⟨j, jf⟩ wSub |>.trans (by rw [← hw]))
              rw [SymMat.insertMulti_mat_inl_same]
              exact SymMat.insertMulti_mat_inl_inr _ _ _ _ _ _ _
            · refine (Finset.sum_congr rfl fun wN _ ↦
                eqV_inr_eq_posSumVal W_N pos_M pos_N ⟨Sum.inl ⟨i', w'⟩, hne⟩
                  (fun y ↦ R.mat (eqV (Sum.inl ⟨j, wN⟩)) y)).trans ?_
              refine (sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j
                (fun x ↦ posSumVal W_N pos_M pos_N (Sum.inl ⟨i', w'⟩)
                  (fun y ↦ R.mat x y))).trans ?_
              rw [h, SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ hii]
              dsimp only [τ, prop35ConverseBase, posSumVal]
              simp only [hii, ↓reduceIte]; rfl
          · refine (Finset.sum_congr rfl fun wN _ ↦
              eqV_inr_eq_posSumVal W_N pos_M pos_N ⟨Sum.inr u', hne⟩
                (fun y ↦ R.mat (eqV (Sum.inl ⟨j, wN⟩)) y)).trans ?_
            refine (sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j
              (fun x ↦ posSumVal W_N pos_M pos_N (Sum.inr u')
                (fun y ↦ R.mat x y))).trans ?_
            rw [h, SymMat.insertMulti_mat_inl_inr]; rfl
        · rcases z with ⟨⟨i', w'⟩ | u', hne⟩
          · refine (Finset.sum_congr rfl fun wN _ ↦
              eqV_inr_eq_posSumVal W_N pos_M pos_N ⟨Sum.inl ⟨i', w'⟩, hne⟩
                (fun y ↦ R.mat (eqV (Sum.inl ⟨j, wN⟩)) y)).trans ?_
            refine (sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j
              (fun x ↦ posSumVal W_N pos_M pos_N (Sum.inl ⟨i', w'⟩)
                (fun y ↦ R.mat x y))).trans ?_
            rw [h, SymMat.insertMulti_mat_inr_inl]
            exact posSumVal_comm W_N pos_M pos_N (Sum.inr u) (Sum.inl ⟨i', w'⟩)
              R.mat (fun x y ↦ R.mat_symm y x)
          · have jq := (mem_insertTargetInQ_iff pos_M pos_N j).mpr ⟨u, h⟩
            have hu : targetQVert ⟨j, jq⟩ = u :=
              Sum.inr.inj ((pos_N_targetQVert ⟨j, jq⟩).symm.trans h)
            have e1 : ∀ wN, eqV (Sum.inl ⟨j, wN⟩) = Sum.inl ⟨Sum.inl ⟨j, jq⟩, wN⟩ := fun _ ↦
              eqV.eq_symm_apply.mp rfl
            have e2 : eqV (Sum.inr ⟨Sum.inr u', hne⟩) = Sum.inr ⟨u'.1, fun
                | Sum.inl t, ht => hne t.1
                    (by rw [pos_N_targetQVert t]; exact congrArg Sum.inr (Subtype.ext ht))
                | Sum.inr (Sum.inl t), ht => u'.2 t.1 ht
                | Sum.inr (Sum.inr t), ht => u'.2 t.1 ht⟩ :=
              eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
            simp_rw [e1]; rw [e2, h, SymMat.insertMulti_mat_inr_inr]
            refine (Finset.sum_congr rfl fun _ _ ↦
              SymMat.insertMulti_mat_inl_inr _ _ _ _ _ _ _).trans ?_
            exact (τ'.sum_splitExt (Sum.inl ⟨j, jq⟩) _).trans (by rw [nestedPos_inl, hu])
      splitCross := fun j₁ j₂ w₁ w₂ ↦
        if j₁ = j₂ then 0 else R.mat (eqV (Sum.inl ⟨j₁, w₁⟩)) (eqV (Sum.inl ⟨j₂, w₂⟩))
      symm_splitCross := fun j₁ j₂ w₁ w₂ ↦ by
        by_cases h : j₁ = j₂
        · subst h; simp
        · have h' : j₂ ≠ j₁ := Ne.symm h
          simp only [h, h', ↓reduceIte]; exact R.mat_symm _ _
      sum_splitCross := fun j₁ j₂ ↦ by
        by_cases hj : j₁ = j₂
        · subst hj; simp
        · simp only [hj, ↓reduceIte]
          have hcase : ∀ j, (∃ i w, pos_N j = Sum.inl ⟨i, w⟩) ∨ (∃ u, pos_N j = Sum.inr u) := by
            intro j
            generalize pos_N j = p
            rcases p with ⟨i, w⟩ | u
            · exact Or.inl ⟨i, w, rfl⟩
            · exact Or.inr ⟨u, rfl⟩
          rcases hcase j₁ with ⟨i₁, w₁, h1⟩ | ⟨u₁, h1⟩ <;>
            rcases hcase j₂ with ⟨i₂, w₂, h2⟩ | ⟨u₂, h2⟩
          · by_cases hii : i₁ = i₂
            · subst hii
              have hi := (mem_activeTargetM_iff pos_M pos_N i₁).mpr ⟨j₁, w₁, h1⟩
              have jf₁ := (mem_insertFiberInM_iff pos_M pos_N i₁ j₁).mpr ⟨w₁, h1⟩
              have jf₂ := (mem_insertFiberInM_iff pos_M pos_N i₁ j₂).mpr ⟨w₂, h2⟩
              have hw₁ : fiberMVertPos pos_M pos_N i₁ ⟨j₁, jf₁⟩ = w₁ := targetMVert_of_eq h1
              have hw₂ : fiberMVertPos pos_M pos_N i₁ ⟨j₂, jf₂⟩ = w₂ := targetMVert_of_eq h2
              have e1 : ∀ wN, eqV (Sum.inl ⟨j₁, wN⟩) =
                  Sum.inl ⟨Sum.inr (Sum.inl ⟨i₁, hi⟩), Sum.inl ⟨⟨j₁, jf₁⟩, wN⟩⟩ := fun _ ↦
                eqV.eq_symm_apply.mp rfl
              have e2 : ∀ wN, eqV (Sum.inl ⟨j₂, wN⟩) =
                  Sum.inl ⟨Sum.inr (Sum.inl ⟨i₁, hi⟩), Sum.inl ⟨⟨j₂, jf₂⟩, wN⟩⟩ := fun _ ↦
                eqV.eq_symm_apply.mp rfl
              have hne : (⟨j₁, jf₁⟩ : insertFiberInM pos_M pos_N i₁) ≠ ⟨j₂, jf₂⟩ := fun e ↦
                hj (congrArg Subtype.val e)
              simp_rw [e1, e2]
              rw [h1, h2, SymMat.insertMulti_mat_inl_same Q M_fam pos_M τ i₁ w₁ w₂]
              refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_).trans
                ((κ ⟨i₁, hi⟩).sum_splitCross ⟨j₁, jf₁⟩ ⟨j₂, jf₂⟩ |>.trans
                  (by rw [← hw₁, ← hw₂]))
              rw [SymMat.insertMulti_mat_inl_same]
              exact SymMat.insertMulti_mat_inl_ne _ _ _ _ hne _ _
            · refine (Finset.sum_congr rfl fun wN₁ _ ↦
                sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₂
                  (fun y ↦ R.mat (eqV (Sum.inl ⟨j₁, wN₁⟩)) y)).trans ?_
              refine (sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₁
                (fun x ↦ posSumVal W_N pos_M pos_N (pos_N j₂)
                  (fun y ↦ R.mat x y))).trans ?_
              rw [h1, h2, SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ hii]
              dsimp only [τ, prop35ConverseBase, posSumVal]
              simp only [hii, ↓reduceIte]; rfl
          · refine (Finset.sum_congr rfl fun wN₁ _ ↦
              sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₂
                (fun y ↦ R.mat (eqV (Sum.inl ⟨j₁, wN₁⟩)) y)).trans ?_
            refine (sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₁
              (fun x ↦ posSumVal W_N pos_M pos_N (pos_N j₂)
                (fun y ↦ R.mat x y))).trans ?_
            rw [h1, h2, SymMat.insertMulti_mat_inl_inr]; rfl
          · refine (Finset.sum_congr rfl fun wN₁ _ ↦
              sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₂
                (fun y ↦ R.mat (eqV (Sum.inl ⟨j₁, wN₁⟩)) y)).trans ?_
            refine (sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₁
              (fun x ↦ posSumVal W_N pos_M pos_N (pos_N j₂)
                (fun y ↦ R.mat x y))).trans ?_
            rw [h1, h2, SymMat.insertMulti_mat_inr_inl]
            exact posSumVal_comm W_N pos_M pos_N (Sum.inr u₁) (Sum.inl ⟨i₂, w₂⟩)
              R.mat (fun x y ↦ R.mat_symm y x)
          · have jq₁ := (mem_insertTargetInQ_iff pos_M pos_N j₁).mpr ⟨u₁, h1⟩
            have hu₁ : targetQVert ⟨j₁, jq₁⟩ = u₁ :=
              Sum.inr.inj ((pos_N_targetQVert ⟨j₁, jq₁⟩).symm.trans h1)
            have jq₂ := (mem_insertTargetInQ_iff pos_M pos_N j₂).mpr ⟨u₂, h2⟩
            have hu₂ : targetQVert ⟨j₂, jq₂⟩ = u₂ :=
              Sum.inr.inj ((pos_N_targetQVert ⟨j₂, jq₂⟩).symm.trans h2)
            have e1 : ∀ wN, eqV (Sum.inl ⟨j₁, wN⟩) = Sum.inl ⟨Sum.inl ⟨j₁, jq₁⟩, wN⟩ := fun _ ↦
              eqV.eq_symm_apply.mp rfl
            have e2 : ∀ wN, eqV (Sum.inl ⟨j₂, wN⟩) = Sum.inl ⟨Sum.inl ⟨j₂, jq₂⟩, wN⟩ := fun _ ↦
              eqV.eq_symm_apply.mp rfl
            have hne : (Sum.inl ⟨j₁, jq₁⟩ : NestedIdx pos_M pos_N) ≠ Sum.inl ⟨j₂, jq₂⟩ := fun e ↦
              hj (congrArg Subtype.val (Sum.inl.inj e))
            simp_rw [e1, e2]; rw [h1, h2, SymMat.insertMulti_mat_inr_inr]
            refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              SymMat.insertMulti_mat_inl_ne _ _ _ _ hne _ _).trans ?_
            exact (τ'.sum_splitCross (Sum.inl ⟨j₁, jq₁⟩) (Sum.inl ⟨j₂, jq₂⟩)).trans
              (by rw [nestedPos_inl, nestedPos_inl, hu₁, hu₂]) }

private lemma prop35Converse_map_mat
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1))
    (τ' : MultiDecompMap Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N))
    (x y : MultiInsertVert (MultiInsertVert V_Q V_M pos_M) W_N pos_N) :
    (Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ) (nestedPos pos_M pos_N) τ').mat
        (nestedVertEquiv V_M W_N pos_M pos_N x) (nestedVertEquiv V_M W_N pos_M pos_N y) =
      ((Q.insertMulti M_fam pos_M
          (prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N κ τ')).insertMulti
        N_fam pos_N (prop35ConverseTop W_N Q M_fam N_fam pos_M pos_N κ τ')).mat x y := by
  let τ := prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N κ τ'
  let ι := prop35ConverseTop W_N Q M_fam N_fam pos_M pos_N κ τ'
  let R := Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ) (nestedPos pos_M pos_N) τ'
  let eqV := nestedVertEquiv V_M W_N pos_M pos_N
  rcases x with ⟨j₁, w₁⟩ | z₁ <;> rcases y with ⟨j₂, w₂⟩ | z₂
  · by_cases hj : j₁ = j₂
    · subst hj; rw [SymMat.insertMulti_mat_inl_same]
      cases h : pos_N j₁ with
      | inl p =>
        rcases p with ⟨i, w⟩
        have hi := (mem_activeTargetM_iff pos_M pos_N i).mpr ⟨j₁, w, h⟩
        have jf := (mem_insertFiberInM_iff pos_M pos_N i j₁).mpr ⟨w, h⟩
        have e1 : ∀ wN, eqV (Sum.inl ⟨j₁, wN⟩) =
            Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inl ⟨⟨j₁, jf⟩, wN⟩⟩ := fun _ ↦
          eqV.eq_symm_apply.mp rfl
        rw [e1 w₁, e1 w₂, SymMat.insertMulti_mat_inl_same]
        exact SymMat.insertMulti_mat_inl_same (M_fam i) _ _ (κ ⟨i, hi⟩) ⟨j₁, jf⟩ w₁ w₂
      | inr u =>
        have jq := (mem_insertTargetInQ_iff pos_M pos_N j₁).mpr ⟨u, h⟩
        have e1 : ∀ wN, eqV (Sum.inl ⟨j₁, wN⟩) = Sum.inl ⟨Sum.inl ⟨j₁, jq⟩, wN⟩ := fun _ ↦
          eqV.eq_symm_apply.mp rfl
        rw [e1 w₁, e1 w₂, SymMat.insertMulti_mat_inl_same]
    · rw [SymMat.insertMulti_mat_inl_ne _ N_fam pos_N ι hj]
      dsimp only [ι, prop35ConverseTop]
      simp only [hj, ↓reduceIte]
  · rw [SymMat.insertMulti_mat_inl_inr]; rfl
  · rw [SymMat.insertMulti_mat_inr_inl]; exact R.mat_symm _ _
  · rw [SymMat.insertMulti_mat_inr_inr]
    rcases z₁ with ⟨⟨i₁, w₁⟩ | u₁, hne₁⟩ <;> rcases z₂ with ⟨⟨i₂, w₂⟩ | u₂, hne₂⟩
    · by_cases hi : i₁ = i₂
      · subst hi; rw [SymMat.insertMulti_mat_inl_same]
        by_cases hact : i₁ ∈ activeTargetM pos_M pos_N
        · let w₁Sub : {w : V_M i₁ // ∀ s : insertFiberInM pos_M pos_N i₁,
              w ≠ fiberMVertPos pos_M pos_N i₁ s} :=
            ⟨w₁, fun s hs ↦ hne₁ s.1 ((congrArg (fun x : V_M i₁ ↦
              (Sum.inl ⟨i₁, x⟩ : MultiInsertVert V_Q V_M pos_M)) hs).trans
              (pos_N_targetMVert i₁ s).symm)⟩
          let w₂Sub : {w : V_M i₁ // ∀ s : insertFiberInM pos_M pos_N i₁,
              w ≠ fiberMVertPos pos_M pos_N i₁ s} :=
            ⟨w₂, fun s hs ↦ hne₂ s.1 ((congrArg (fun x : V_M i₁ ↦
              (Sum.inl ⟨i₁, x⟩ : MultiInsertVert V_Q V_M pos_M)) hs).trans
              (pos_N_targetMVert i₁ s).symm)⟩
          have e1 : eqV (Sum.inr ⟨Sum.inl ⟨i₁, w₁⟩, hne₁⟩) =
              Sum.inl ⟨Sum.inr (Sum.inl ⟨i₁, hact⟩), Sum.inr w₁Sub⟩ :=
            eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
          have e2 : eqV (Sum.inr ⟨Sum.inl ⟨i₁, w₂⟩, hne₂⟩) =
              Sum.inl ⟨Sum.inr (Sum.inl ⟨i₁, hact⟩), Sum.inr w₂Sub⟩ :=
            eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
          rw [e1, e2, SymMat.insertMulti_mat_inl_same]
          exact SymMat.insertMulti_mat_inr_inr (M_fam i₁) _ _ (κ ⟨i₁, hact⟩) w₁Sub w₂Sub
        · have hic := (mem_inactiveTargetM_iff pos_M pos_N i₁).mpr fun h ↦
            hact ((mem_activeTargetM_iff pos_M pos_N i₁).mpr h)
          have e1 : eqV (Sum.inr ⟨Sum.inl ⟨i₁, w₁⟩, hne₁⟩) =
              Sum.inl ⟨Sum.inr (Sum.inr ⟨i₁, hic⟩), w₁⟩ :=
            eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
          have e2 : eqV (Sum.inr ⟨Sum.inl ⟨i₁, w₂⟩, hne₂⟩) =
              Sum.inl ⟨Sum.inr (Sum.inr ⟨i₁, hic⟩), w₂⟩ :=
            eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
          rw [e1, e2, SymMat.insertMulti_mat_inl_same]
      · rw [SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ hi]
        dsimp only [τ, prop35ConverseBase]
        simp only [hi, ↓reduceIte, sumFiberMVal_miss W_N pos_M pos_N i₁ w₁ hne₁,
          sumFiberMVal_miss W_N pos_M pos_N i₂ w₂ hne₂]
    · rw [SymMat.insertMulti_mat_inl_inr]
      dsimp only [τ, prop35ConverseBase]
      rw [sumFiberMVal_miss W_N pos_M pos_N i₁ w₁ hne₁, sumOuterUVal_miss W_N pos_M pos_N u₂ hne₂]
    · rw [SymMat.insertMulti_mat_inr_inl]
      dsimp only [τ, prop35ConverseBase]
      rw [sumFiberMVal_miss W_N pos_M pos_N i₂ w₂ hne₂, sumOuterUVal_miss W_N pos_M pos_N u₁ hne₁,
        R.mat_symm]
    · rw [SymMat.insertMulti_mat_inr_inr]
      let u₁Sub : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s} :=
        ⟨u₁.1, fun
          | Sum.inl t, ht => hne₁ t.1
              (by rw [pos_N_targetQVert t]; exact congrArg Sum.inr (Subtype.ext ht))
          | Sum.inr (Sum.inl t), ht => u₁.2 t.1 ht
          | Sum.inr (Sum.inr t), ht => u₁.2 t.1 ht⟩
      let u₂Sub : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s} :=
        ⟨u₂.1, fun
          | Sum.inl t, ht => hne₂ t.1
              (by rw [pos_N_targetQVert t]; exact congrArg Sum.inr (Subtype.ext ht))
          | Sum.inr (Sum.inl t), ht => u₂.2 t.1 ht
          | Sum.inr (Sum.inr t), ht => u₂.2 t.1 ht⟩
      have e1 : eqV (Sum.inr ⟨Sum.inr u₁, hne₁⟩) = Sum.inr u₁Sub :=
        eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
      have e2 : eqV (Sum.inr ⟨Sum.inr u₂, hne₂⟩) = Sum.inr u₂Sub :=
        eqV.eq_symm_apply.mp (congrArg Sum.inr (Subtype.ext rfl))
      rw [e1, e2, SymMat.insertMulti_mat_inr_inr]

/-- Converse isomorphism for Proposition 3.5 (Equation (3.7)). -/
noncomputable def prop_3_5_insertMulti_converse
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1))
    (τ' : MultiDecompMap Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N)) :
    MatrixIso
      (Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ) (nestedPos pos_M pos_N) τ')
      ((Q.insertMulti M_fam pos_M
          (prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N κ τ')).insertMulti
        N_fam pos_N (prop35ConverseTop W_N Q M_fam N_fam pos_M pos_N κ τ')) where
  toEquiv := (nestedVertEquiv V_M W_N pos_M pos_N).symm
  map_mat a b := by
    have h := prop35Converse_map_mat W_N Q M_fam N_fam pos_M pos_N κ τ'
      ((nestedVertEquiv V_M W_N pos_M pos_N).symm a)
      ((nestedVertEquiv V_M W_N pos_M pos_N).symm b)
    simpa [(nestedVertEquiv V_M W_N pos_M pos_N).apply_symm_apply] using h

/-- Exact decomposing-map bijection between two-step insertion `(τ, ι)` and nested `(κ, τ')`
for Equation (3.7). -/
noncomputable def prop_3_5_decompEquiv :
    (Σ τ : MultiDecompMap Q V_M pos_M,
      MultiDecompMap (Q.insertMulti M_fam pos_M τ) W_N pos_N) ≃
    (∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1)) ×
    MultiDecompMap Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) where
  toFun p := ⟨prop35InnerDecomp Q M_fam pos_M p.1 pos_N p.2,
    prop35OuterDecomp W_N Q M_fam N_fam pos_M p.1 pos_N p.2⟩
  invFun q := ⟨prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N q.1 q.2,
    prop35ConverseTop W_N Q M_fam N_fam pos_M pos_N q.1 q.2⟩
  left_inv := fun ⟨τ₀, ι₀⟩ ↦ by
    classical
    let eqV := nestedVertEquiv V_M W_N pos_M pos_N
    let κ₀ := prop35InnerDecomp Q M_fam pos_M τ₀ pos_N ι₀
    let τ'₀ := prop35OuterDecomp W_N Q M_fam N_fam pos_M τ₀ pos_N ι₀
    let R₀ := Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ₀) (nestedPos pos_M pos_N) τ'₀
    let lhs₀ := (Q.insertMulti M_fam pos_M τ₀).insertMulti N_fam pos_N ι₀
    have hmat : ∀ x y, R₀.mat (eqV x) (eqV y) = lhs₀.mat x y := fun x y ↦
      ((prop_3_5_insertMulti_nested_single Q M_fam N_fam pos_M τ₀ pos_N ι₀).map_mat x y).symm
    have hEval : ∀ (v₁ v₂ : MultiInsertVert V_Q V_M pos_M), v₁ ≠ v₂ →
        posSumVal W_N pos_M pos_N v₁ (fun x ↦ posSumVal W_N pos_M pos_N v₂ (fun y ↦ R₀.mat x y)) =
          (Q.insertMulti M_fam pos_M τ₀).mat v₁ v₂ := fun v₁ v₂ hne ↦ by
      by_cases h1 : ∃ j₁ : S_N, pos_N j₁ = v₁ <;> by_cases h2 : ∃ j₂ : S_N, pos_N j₂ = v₂
      · obtain ⟨j₁, rfl⟩ := h1; obtain ⟨j₂, rfl⟩ := h2
        have hj : j₁ ≠ j₂ := fun e ↦ hne (congrArg pos_N e)
        simp_rw [← sum_eqV_inl_eq_posSumVal W_N pos_M pos_N]
        refine (Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦
          hmat (Sum.inl ⟨j₁, w₁⟩) (Sum.inl ⟨j₂, w₂⟩)).trans ?_
        exact nested_sum_inl_inl_ne W_N Q M_fam N_fam pos_M τ₀ pos_N ι₀ hj
      · obtain ⟨j₁, rfl⟩ := h1
        have hv₂ : ∀ t : S_N, v₂ ≠ pos_N t := fun t ht ↦ h2 ⟨t, ht.symm⟩
        rw [← sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₁]
        refine (Finset.sum_congr rfl fun wN _ ↦
          (eqV_inr_eq_posSumVal W_N pos_M pos_N ⟨v₂, hv₂⟩ _).symm.trans
            (hmat (Sum.inl ⟨j₁, wN⟩) (Sum.inr ⟨v₂, hv₂⟩))).trans ?_
        exact nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ₀ pos_N ι₀ j₁ ⟨v₂, hv₂⟩
      · obtain ⟨j₂, rfl⟩ := h2
        have hv₁ : ∀ t : S_N, v₁ ≠ pos_N t := fun t ht ↦ h1 ⟨t, ht.symm⟩
        rw [← eqV_inr_eq_posSumVal W_N pos_M pos_N ⟨v₁, hv₁⟩,
          ← sum_eqV_inl_eq_posSumVal W_N pos_M pos_N j₂]
        refine (Finset.sum_congr rfl fun w₂ _ ↦ (hmat _ _).trans (lhs₀.mat_symm _ _)).trans ?_
        exact (nested_sum_inl_inr W_N Q M_fam N_fam pos_M τ₀ pos_N ι₀ j₂ ⟨v₁, hv₁⟩).trans
          ((Q.insertMulti M_fam pos_M τ₀).mat_symm _ _)
      · have hv₁ : ∀ t : S_N, v₁ ≠ pos_N t := fun t ht ↦ h1 ⟨t, ht.symm⟩
        have hv₂ : ∀ t : S_N, v₂ ≠ pos_N t := fun t ht ↦ h2 ⟨t, ht.symm⟩
        rw [← eqV_inr_eq_posSumVal W_N pos_M pos_N ⟨v₁, hv₁⟩,
          ← eqV_inr_eq_posSumVal W_N pos_M pos_N ⟨v₂, hv₂⟩, hmat]
        exact SymMat.insertMulti_mat_inr_inr _ N_fam pos_N ι₀ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
    have hτ : prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N κ₀ τ'₀ = τ₀ := by
      ext i
      · exact (hEval _ _ Sum.inl_ne_inr).trans
          (SymMat.insertMulti_mat_inl_inr Q M_fam pos_M τ₀ i _ _)
      · rename_i i₂ w₁ w₂
        by_cases hi : i = i₂
        · subst hi; simp
        · dsimp only [prop35ConverseBase]; simp only [hi, ↓reduceIte]
          exact (hEval _ _ (fun e ↦ hi (congrArg Sigma.fst (Sum.inl.inj e)))).trans
            (SymMat.insertMulti_mat_inl_ne Q M_fam pos_M τ₀ hi _ _)
    refine Sigma.ext hτ (multiDecomp_heq Q M_fam pos_M pos_N hτ _ _ (fun j z w ↦ ?_)
      (fun j₁ j₂ w₁ w₂ ↦ ?_))
    · exact (hmat (Sum.inl ⟨j, w⟩) (Sum.inr z)).trans
        (SymMat.insertMulti_mat_inl_inr _ N_fam pos_N ι₀ j w z)
    · by_cases hj : j₁ = j₂
      · subst hj; simp
      · dsimp only [prop35ConverseTop]; simp only [hj, ↓reduceIte]
        exact (hmat (Sum.inl ⟨j₁, w₁⟩) (Sum.inl ⟨j₂, w₂⟩)).trans
          (SymMat.insertMulti_mat_inl_ne _ N_fam pos_N ι₀ hj w₁ w₂)
  right_inv := fun ⟨κ, τ'⟩ ↦ by
    classical
    let eqV := nestedVertEquiv V_M W_N pos_M pos_N
    let τ := prop35ConverseBase W_N Q M_fam N_fam pos_M pos_N κ τ'
    let ι := prop35ConverseTop W_N Q M_fam N_fam pos_M pos_N κ τ'
    let R := Q.insertMulti (nestedMatFamily M_fam N_fam pos_M pos_N κ) (nestedPos pos_M pos_N) τ'
    let lhs := (Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι
    have hsym : ∀ a b, lhs.mat (eqV.symm a) (eqV.symm b) = R.mat a b := fun a b ↦
      ((prop_3_5_insertMulti_converse W_N Q M_fam N_fam pos_M pos_N κ τ').map_mat a b).symm
    ext : 1
    · funext i; ext j
      · rename_i wM wN
        have e1 : eqV (Sum.inl ⟨j.1, wN⟩) =
            Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j, wN⟩⟩ := eqV.eq_symm_apply.mp rfl
        have e2 : eqV (Sum.inr (liftInnerM i.1 wM)) =
            Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inr wM⟩ :=
          eqV.eq_symm_apply.mp rfl
        change R.mat (eqV (Sum.inl ⟨j.1, wN⟩)) (eqV (Sum.inr (liftInnerM i.1 wM))) = _
        rw [e1, e2, SymMat.insertMulti_mat_inl_same]
        exact SymMat.insertMulti_mat_inl_inr _ _ _ _ _ _ _
      · rename_i j₂ w₁ w₂
        by_cases hj : j = j₂
        · subst hj; simp
        · have hj' : j.1 ≠ j₂.1 := fun e ↦ hj (Subtype.ext e)
          have e1 : eqV (Sum.inl ⟨j.1, w₁⟩) = Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j, w₁⟩⟩ :=
            eqV.eq_symm_apply.mp rfl
          have e2 : eqV (Sum.inl ⟨j₂.1, w₂⟩) = Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j₂, w₂⟩⟩ :=
            eqV.eq_symm_apply.mp rfl
          change (if j.1 = j₂.1 then 0 else R.mat (eqV (Sum.inl ⟨j.1, w₁⟩))
            (eqV (Sum.inl ⟨j₂.1, w₂⟩))) = _
          simp only [hj', ↓reduceIte]
          rw [e1, e2, SymMat.insertMulti_mat_inl_same]
          exact SymMat.insertMulti_mat_inl_ne (M_fam i.1) _ _ (κ i) hj w₁ w₂
    · ext s
      · rename_i u z
        exact (hsym (Sum.inl ⟨s, z⟩) (Sum.inr u)).trans
          (SymMat.insertMulti_mat_inl_inr Q _ _ τ' s z u)
      · rename_i s₂ z₁ z₂
        by_cases hs : s = s₂
        · subst hs; simp
        · dsimp only [prop35OuterDecomp]; simp only [hs, ↓reduceIte]
          exact (hsym (Sum.inl ⟨s, z₁⟩) (Sum.inl ⟨s₂, z₂⟩)).trans
            (SymMat.insertMulti_mat_inl_ne Q _ _ τ' hs z₁ z₂)

end Prop35Converse

/-! ### Componentwise splitting of `insertMulti` on `SymMat.sigmaSum` -/

section SigmaSumPartition

variable {S_Q α : Type*} {V_Q : S_Q → Type*} (Q_fam : ∀ k : S_Q, SymMat (V_Q k))
  {S : Type*} {W : S → Type*} [∀ s, Fintype (W s)] (N_fam : ∀ s : S, SymMat (W s))
  (cls : S_Q → α)

private lemma sigmaSum_part_mat (a : α) (k₁ k₂ : {k : S_Q // cls k = a})
    (v₁ : V_Q k₁.1) (v₂ : V_Q k₂.1) :
    (SymMat.sigmaSum fun k : {k : S_Q // cls k = a} ↦ Q_fam k.1).mat ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ =
      (SymMat.sigmaSum Q_fam).mat ⟨k₁.1, v₁⟩ ⟨k₂.1, v₂⟩ := by
  classical
  by_cases hk : k₁.1 = k₂.1
  · have hke : k₁ = k₂ := Subtype.ext hk; subst hke; simp
  · have hne : k₁ ≠ k₂ := fun e ↦ hk (congrArg Subtype.val e)
    rw [SymMat.sigmaSum_mat_ne _ hne, SymMat.sigmaSum_mat_ne _ hk]

/-- Embedding of the `a`-classified subset `{s : S // cls (pos s).1 = a}` into the `a`-block of
`SymMat.sigmaSum Q_fam`. -/
def partSigmaPos (pos : S ↪ Σ k : S_Q, V_Q k) (a : α) :
    {s : S // cls (pos s).1 = a} ↪ Σ k : {k : S_Q // cls k = a}, V_Q k.1 where
  toFun s := ⟨⟨(pos s.1).1, s.2⟩, (pos s.1).2⟩
  inj' _ _ h := Subtype.ext (pos.injective (Sigma.ext
    (congrArg Subtype.val (congrArg Sigma.fst h)) (Sigma.ext_iff.mp h).2))

/-- Restricted decomposing map on the `a`-component of `SymMat.sigmaSum Q_fam`. -/
def partSigmaDecomp {pos : S ↪ Σ k : S_Q, V_Q k}
    (ι : MultiDecompMap (SymMat.sigmaSum Q_fam) W pos) (a : α) :
    MultiDecompMap (SymMat.sigmaSum fun k : {k : S_Q // cls k = a} ↦ Q_fam k.1)
      (fun s : {s : S // cls (pos s).1 = a} ↦ W s.1) (partSigmaPos cls pos a) where
  splitExt s u w := ι.splitExt s.1 ⟨⟨u.1.1.1, u.1.2⟩, fun t ht ↦ by
    classical
    by_cases hct : cls (pos t).1 = a
    · exact u.2 ⟨t, hct⟩ (Sigma.ext (Subtype.ext (congrArg Sigma.fst ht)) (Sigma.ext_iff.mp ht).2)
    · have hc : cls u.1.1.1 = cls (pos t).1 := congrArg (cls ∘ Sigma.fst) ht
      exact hct (hc.symm.trans u.1.1.2)⟩ w
  sum_splitExt s u := (ι.sum_splitExt s.1 _).trans
    (sigmaSum_part_mat Q_fam cls a ⟨(pos s.1).1, s.2⟩ u.1.1 (pos s.1).2 u.1.2).symm
  splitCross s₁ s₂ w₁ w₂ := ι.splitCross s₁.1 s₂.1 w₁ w₂
  symm_splitCross s₁ s₂ w₁ w₂ := ι.symm_splitCross s₁.1 s₂.1 w₁ w₂
  sum_splitCross s₁ s₂ := (ι.sum_splitCross s₁.1 s₂.1).trans
    (sigmaSum_part_mat Q_fam cls a ⟨(pos s₁.1).1, s₁.2⟩ ⟨(pos s₂.1).1, s₂.2⟩
      (pos s₁.1).2 (pos s₂.1).2).symm

/-- General componentwise splitting of `insertMulti` into an indexed direct sum `SymMat.sigmaSum`
along any vertex-component classification `cls : S_Q → α`. -/
noncomputable def sigmaSum_insertMulti_partition {pos : S ↪ Σ k : S_Q, V_Q k}
    (ι : MultiDecompMap (SymMat.sigmaSum Q_fam) W pos) :
    MatrixIso ((SymMat.sigmaSum Q_fam).insertMulti N_fam pos ι)
      (SymMat.sigmaSum fun a : α ↦
        (SymMat.sigmaSum fun k : {k : S_Q // cls k = a} ↦ Q_fam k.1).insertMulti
          (fun s : {s : S // cls (pos s).1 = a} ↦ N_fam s.1)
          (partSigmaPos cls pos a) (partSigmaDecomp Q_fam cls ι a)) := by
  classical
  let eqV : MultiInsertVert (Σ k : S_Q, V_Q k) W pos ≃
      Σ a : α, MultiInsertVert (Σ k : {k : S_Q // cls k = a}, V_Q k.1)
        (fun s : {s : S // cls (pos s).1 = a} ↦ W s.1) (partSigmaPos cls pos a) :=
    { toFun := fun
        | Sum.inl ⟨s, w⟩ => ⟨cls (pos s).1, Sum.inl ⟨⟨s, rfl⟩, w⟩⟩
        | Sum.inr ⟨⟨k, v⟩, hne⟩ => ⟨cls k, Sum.inr ⟨⟨⟨k, rfl⟩, v⟩, fun s hs ↦ hne s.1
            (Sigma.ext (congrArg Subtype.val (congrArg Sigma.fst hs)) (Sigma.ext_iff.mp hs).2)⟩⟩
      invFun := fun
        | ⟨_, Sum.inl ⟨s, w⟩⟩ => Sum.inl ⟨s.1, w⟩
        | ⟨a, Sum.inr ⟨⟨⟨k, hk⟩, v⟩, hne⟩⟩ => Sum.inr ⟨⟨k, v⟩, fun s hs ↦ by
            by_cases hcs : cls (pos s).1 = a
            · exact hne ⟨s, hcs⟩
                (Sigma.ext (Subtype.ext (congrArg Sigma.fst hs)) (Sigma.ext_iff.mp hs).2)
            · exact hcs (congrArg (cls ∘ Sigma.fst) hs.symm |>.trans hk)⟩
      left_inv := fun | Sum.inl ⟨_, _⟩ | Sum.inr ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun
        | ⟨_, Sum.inl ⟨⟨s, hs⟩, _⟩⟩ => by cases hs; rfl
        | ⟨_, Sum.inr ⟨⟨⟨k, hk⟩, _⟩, _⟩⟩ => by cases hk; rfl }
  have hExtZero : ∀ (s : S) (u : {v : Σ k : S_Q, V_Q k // ∀ t : S, v ≠ pos t})
      (hne : cls (pos s).1 ≠ cls u.1.1) (w : W s), ι.splitExt s u w = 0 := fun s u hne w ↦ by
    have hsum : ∑ w' : W s, ι.splitExt s u w' = 0 :=
      (ι.sum_splitExt s u).trans (SymMat.sigmaSum_mat_ne Q_fam
        (fun e ↦ hne (congrArg cls e)) (pos s).2 u.1.2)
    exact Finset.sum_eq_zero_iff.mp hsum w (Finset.mem_univ w)
  have hCrossZero : ∀ (s₁ s₂ : S) (hne : cls (pos s₁).1 ≠ cls (pos s₂).1)
      (w₁ : W s₁) (w₂ : W s₂), ι.splitCross s₁ s₂ w₁ w₂ = 0 := fun s₁ s₂ hne w₁ w₂ ↦ by
    have hsum : ∑ a : W s₁, ∑ b : W s₂, ι.splitCross s₁ s₂ a b = 0 :=
      (ι.sum_splitCross s₁ s₂).trans (SymMat.sigmaSum_mat_ne Q_fam
        (fun e ↦ hne (congrArg cls e)) (pos s₁).2 (pos s₂).2)
    exact Finset.sum_eq_zero_iff.mp
      (Finset.sum_eq_zero_iff.mp hsum w₁ (Finset.mem_univ w₁)) w₂ (Finset.mem_univ w₂)
  let lhsMat := (SymMat.sigmaSum Q_fam).insertMulti N_fam pos ι
  let partMat := SymMat.sigmaSum fun b : α ↦
    (SymMat.sigmaSum fun k : {k : S_Q // cls k = b} ↦ Q_fam k.1).insertMulti
      (fun s : {s : S // cls (pos s).1 = b} ↦ N_fam s.1)
      (partSigmaPos cls pos b) (partSigmaDecomp Q_fam cls ι b)
  refine { toEquiv := eqV, map_mat := fun x y ↦ ?_ }
  rcases x with ⟨s₁, w₁⟩ | ⟨⟨k₁, v₁⟩, hx⟩ <;> rcases y with ⟨s₂, w₂⟩ | ⟨⟨k₂, v₂⟩, hy⟩
  · by_cases hcls : cls (pos s₁).1 = cls (pos s₂).1
    · have hc : ∀ {a₁ a₂ : α} (hab : a₁ = a₂)
          (ha₁ : cls (pos s₁).1 = a₁) (ha₂ : cls (pos s₂).1 = a₂),
          lhsMat.mat (Sum.inl ⟨s₁, w₁⟩) (Sum.inl ⟨s₂, w₂⟩) =
            partMat.mat ⟨a₁, Sum.inl ⟨⟨s₁, ha₁⟩, w₁⟩⟩ ⟨a₂, Sum.inl ⟨⟨s₂, ha₂⟩, w₂⟩⟩ := by
        intro a₁ a₂ hab ha₁ ha₂; subst hab
        dsimp only [partMat, lhsMat]
        rw [SymMat.sigmaSum_mat_same]
        by_cases hs : s₁ = s₂
        · subst hs; simp
        · have hne : (⟨s₁, ha₁⟩ : {s : S // cls (pos s).1 = a₁}) ≠ ⟨s₂, ha₂⟩ := fun e ↦
            hs (congrArg Subtype.val e)
          rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs, SymMat.insertMulti_mat_inl_ne _ _ _ _ hne]
          dsimp only [partSigmaDecomp]
      exact hc hcls rfl rfl
    · have hne : s₁ ≠ s₂ := fun e ↦ hcls (congrArg (fun s ↦ cls (pos s).1) e)
      rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hne, hCrossZero s₁ s₂ hcls w₁ w₂]
      exact (SymMat.sigmaSum_mat_ne _ hcls _ _).symm
  · by_cases hcls : cls (pos s₁).1 = cls k₂
    · have hc : ∀ {a₁ a₂ : α} (hab : a₁ = a₂)
          (ha₁ : cls (pos s₁).1 = a₁) (ha₂ : cls k₂ = a₂)
          (hpy : ∀ s : {s : S // cls (pos s).1 = a₂},
            (⟨⟨k₂, ha₂⟩, v₂⟩ : Σ k : {k : S_Q // cls k = a₂}, V_Q k.1) ≠
              partSigmaPos cls pos a₂ s),
          lhsMat.mat (Sum.inl ⟨s₁, w₁⟩) (Sum.inr ⟨⟨k₂, v₂⟩, hy⟩) =
            partMat.mat ⟨a₁, Sum.inl ⟨⟨s₁, ha₁⟩, w₁⟩⟩
              ⟨a₂, Sum.inr ⟨⟨⟨k₂, ha₂⟩, v₂⟩, hpy⟩⟩ := by
        intro a₁ a₂ hab ha₁ ha₂ hpy; subst hab
        dsimp only [partMat, lhsMat]
        rw [SymMat.sigmaSum_mat_same, SymMat.insertMulti_mat_inl_inr,
          SymMat.insertMulti_mat_inl_inr]
        dsimp only [partSigmaDecomp]
      exact hc hcls rfl rfl _
    · rw [SymMat.insertMulti_mat_inl_inr, hExtZero s₁ ⟨⟨k₂, v₂⟩, hy⟩ hcls w₁]
      exact (SymMat.sigmaSum_mat_ne _ hcls _ _).symm
  · by_cases hcls : cls k₁ = cls (pos s₂).1
    · have hc : ∀ {a₁ a₂ : α} (hab : a₁ = a₂)
          (ha₁ : cls k₁ = a₁) (ha₂ : cls (pos s₂).1 = a₂)
          (hpx : ∀ s : {s : S // cls (pos s).1 = a₁},
            (⟨⟨k₁, ha₁⟩, v₁⟩ : Σ k : {k : S_Q // cls k = a₁}, V_Q k.1) ≠
              partSigmaPos cls pos a₁ s),
          lhsMat.mat (Sum.inr ⟨⟨k₁, v₁⟩, hx⟩) (Sum.inl ⟨s₂, w₂⟩) =
            partMat.mat ⟨a₁, Sum.inr ⟨⟨⟨k₁, ha₁⟩, v₁⟩, hpx⟩⟩
              ⟨a₂, Sum.inl ⟨⟨s₂, ha₂⟩, w₂⟩⟩ := by
        intro a₁ a₂ hab ha₁ ha₂ hpx; subst hab
        dsimp only [partMat, lhsMat]
        rw [SymMat.sigmaSum_mat_same, SymMat.insertMulti_mat_inr_inl,
          SymMat.insertMulti_mat_inr_inl]
        dsimp only [partSigmaDecomp]
      exact hc hcls rfl rfl _
    · rw [SymMat.insertMulti_mat_inr_inl, hExtZero s₂ ⟨⟨k₁, v₁⟩, hx⟩ (Ne.symm hcls) w₂]
      exact (SymMat.sigmaSum_mat_ne _ hcls _ _).symm
  · by_cases hcls : cls k₁ = cls k₂
    · have hc : ∀ {a₁ a₂ : α} (hab : a₁ = a₂) (ha₁ : cls k₁ = a₁) (ha₂ : cls k₂ = a₂)
          (hpx : ∀ s : {s : S // cls (pos s).1 = a₁},
            (⟨⟨k₁, ha₁⟩, v₁⟩ : Σ k : {k : S_Q // cls k = a₁}, V_Q k.1) ≠
              partSigmaPos cls pos a₁ s)
          (hpy : ∀ s : {s : S // cls (pos s).1 = a₂},
            (⟨⟨k₂, ha₂⟩, v₂⟩ : Σ k : {k : S_Q // cls k = a₂}, V_Q k.1) ≠
              partSigmaPos cls pos a₂ s),
          lhsMat.mat (Sum.inr ⟨⟨k₁, v₁⟩, hx⟩) (Sum.inr ⟨⟨k₂, v₂⟩, hy⟩) =
            partMat.mat ⟨a₁, Sum.inr ⟨⟨⟨k₁, ha₁⟩, v₁⟩, hpx⟩⟩
              ⟨a₂, Sum.inr ⟨⟨⟨k₂, ha₂⟩, v₂⟩, hpy⟩⟩ := by
        intro a₁ a₂ hab ha₁ ha₂ hpx hpy; subst hab
        dsimp only [partMat, lhsMat]
        rw [SymMat.sigmaSum_mat_same, SymMat.insertMulti_mat_inr_inr,
          SymMat.insertMulti_mat_inr_inr]
        exact (sigmaSum_part_mat Q_fam cls a₁ ⟨k₁, ha₁⟩ ⟨k₂, ha₂⟩ v₁ v₂).symm
      exact hc hcls rfl rfl _ _
    · have hne : k₁ ≠ k₂ := fun e ↦ hcls (congrArg cls e)
      rw [SymMat.insertMulti_mat_inr_inr, SymMat.sigmaSum_mat_ne Q_fam hne]
      exact (SymMat.sigmaSum_mat_ne _ hcls _ _).symm

/-- Matrix isomorphism between two indexed direct sums along an index bijection and fiber isos. -/
noncomputable def MatrixIso.sigmaSumCongr {ι ι' : Type*} {X : ι → Type*} {X' : ι' → Type*}
    {F : ∀ a, SymMat (X a)} {F' : ∀ a', SymMat (X' a')}
    (eI : ι ≃ ι') (eX : ∀ a, MatrixIso (F a) (F' (eI a))) :
    MatrixIso (SymMat.sigmaSum F) (SymMat.sigmaSum F') where
  toEquiv := Equiv.sigmaCongr eI fun a ↦ (eX a).toEquiv
  map_mat x y := by
    rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩
    by_cases hab : a = b
    · subst hab
      change (SymMat.sigmaSum F).mat ⟨a, u⟩ ⟨a, v⟩ =
        (SymMat.sigmaSum F').mat ⟨eI a, (eX a).toEquiv u⟩ ⟨eI a, (eX a).toEquiv v⟩
      rw [SymMat.sigmaSum_mat_same, SymMat.sigmaSum_mat_same]
      exact (eX a).map_mat u v
    · have h' : eI a ≠ eI b := fun h ↦ hab (eI.injective h)
      change (SymMat.sigmaSum F).mat ⟨a, u⟩ ⟨b, v⟩ =
        (SymMat.sigmaSum F').mat ⟨eI a, (eX a).toEquiv u⟩ ⟨eI b, (eX b).toEquiv v⟩
      rw [SymMat.sigmaSum_mat_ne _ hab, SymMat.sigmaSum_mat_ne _ h']

private noncomputable def sigmaSumFin4Iso {X : Fin 4 → Type*} (F : ∀ a : Fin 4, SymMat (X a)) :
    MatrixIso (SymMat.sigmaSum F) ((((F 0).sum (F 1)).sum (F 2)).sum (F 3)) where
  toEquiv :=
    { toFun := fun ⟨a, x⟩ ↦ match a with
        | ⟨0, _⟩ => Sum.inl (Sum.inl (Sum.inl x))
        | ⟨1, _⟩ => Sum.inl (Sum.inl (Sum.inr x))
        | ⟨2, _⟩ => Sum.inl (Sum.inr x)
        | ⟨3, _⟩ => Sum.inr x
      invFun
        | Sum.inl (Sum.inl (Sum.inl x)) => ⟨0, x⟩
        | Sum.inl (Sum.inl (Sum.inr x)) => ⟨1, x⟩
        | Sum.inl (Sum.inr x) => ⟨2, x⟩
        | Sum.inr x => ⟨3, x⟩
      left_inv := fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl
      right_inv := fun
        | Sum.inl (Sum.inl (Sum.inl _)) | Sum.inl (Sum.inl (Sum.inr _))
        | Sum.inl (Sum.inr _) | Sum.inr _ => rfl }
  map_mat := fun ⟨a, x⟩ ⟨b, y⟩ ↦ by
    fin_cases a <;> fin_cases b <;>
      first
      | exact SymMat.sigmaSum_mat_same F _ x y
      | exact SymMat.sigmaSum_mat_ne F (by decide) x y

private noncomputable def sigmaSumBoolIso {X : Bool → Type*} (F : ∀ b : Bool, SymMat (X b)) :
    MatrixIso (SymMat.sigmaSum F) ((F true).sum (F false)) where
  toEquiv :=
    { toFun := fun | ⟨true, x⟩ => Sum.inl x | ⟨false, x⟩ => Sum.inr x
      invFun := fun | Sum.inl x => ⟨true, x⟩ | Sum.inr x => ⟨false, x⟩
      left_inv := fun | ⟨true, _⟩ | ⟨false, _⟩ => rfl
      right_inv := fun | Sum.inl _ | Sum.inr _ => rfl }
  map_mat := fun ⟨a, x⟩ ⟨b, y⟩ ↦ by
    cases a <;> cases b <;>
      first
      | exact SymMat.sigmaSum_mat_same F _ x y
      | exact SymMat.sigmaSum_mat_ne F (by decide) x y

end SigmaSumPartition

end Papers.arxiv_2309_05009
