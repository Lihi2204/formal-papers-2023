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

public import Papers.arxiv_2309_05009.InsertionDuality
public import Papers.arxiv_2309_05009.InsertionNested

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import all Papers.arxiv_2309_05009.Insertion
import all Papers.arxiv_2309_05009.InsertionAssoc
import all Papers.arxiv_2309_05009.InsertionDuality
import all Papers.arxiv_2309_05009.InsertionNested

/-!
# Four-Part Decomposition of Nested Multi-Vertex Insertion

Formalizes Proposition 3.6 (Equation (3.8)) and Remark 3.2 from Section 3 of Zhou Mai
(`arXiv:2309.05009v1`): the four-part partition `{Ξ₁, Ξ₂, Ξ₃, Ξ₄}` of `S_Q` and induced
three-part partitions `{Γ₁, Γ₂, Γ₃}` of `S_M` and `{Λ₁, Λ₂, Λ₃}` of `S_N`, the four-part
matrix isomorphism (`prop_3_6_insertMulti_iso`) and `AdjClass` identity (`prop_3_6_eq_3_8`),
and the coarsened two-part reduction of Remark 3.2
(`remark_3_2_insertMulti_iso`, `remark_3_2_eq`).

## Main declarations

- `Papers.arxiv_2309_05009.fourPartXi₁`, `fourPartXi₂`, `fourPartXi₃`, `fourPartXi₄`,
  `Papers.arxiv_2309_05009.fourPartXi_partition`: four-part partition of `S_Q`.
- `Papers.arxiv_2309_05009.fourPartGamma₁`, `fourPartGamma₂`, `fourPartGamma₃`,
  `Papers.arxiv_2309_05009.fourPartGamma_partition`: three-part partition of `S_M`.
- `Papers.arxiv_2309_05009.fourPartLambda₁`, `fourPartLambda₂`, `fourPartLambda₃`,
  `Papers.arxiv_2309_05009.fourPartLambda_partition`: three-part partition of `S_N`.
- `Papers.arxiv_2309_05009.prop_3_6_insertMulti_iso`,
  `Papers.arxiv_2309_05009.prop_3_6_eq_3_8`: Proposition 3.6 / Equation (3.8) in `MatrixIso`
  and `AdjClass` form (without connectedness or `|S_N| ≥ |S_M|`).
- `Papers.arxiv_2309_05009.remark_3_2_insertMulti_iso`,
  `Papers.arxiv_2309_05009.remark_3_2_eq`: coarsened two-part decomposition of Remark 3.2.

## Source correspondence

Formalizes Proposition 3.6 (Equation (3.8)) and Remark 3.2 of Zhou Mai, *Dual of the Hopf
Algebra Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`
(`main.tex`, lines 2816–3114).

## Formalization Notes

1. Proposition 3.6 (`main.tex`:2817–2820) states connectedness and `n ≥ m` (`|S_N| ≥ |S_M|`);
   neither hypothesis is needed, and both are dropped in `prop_3_6_insertMulti_iso` (while
   `prop_3_6_eq_3_8` uses only `NoIsolated`).
2. In the proof (`main.tex`:3050–3054), `J'_k ∩ J''_k ≠ ∅` and `I'_k ∩ I''_k ≠ ∅` are
   typographical slips for `J'_k ∩ J''_k = ∅` and `I'_k ∩ I''_k = ∅`.
-/

public section

namespace Papers.arxiv_2309_05009

universe u

open scoped BigOperators

section SigmaCastHelpers

private lemma sigma_ext_mk {α : Type*} {β : α → Type*} {p : Σ a, β a} {a : α} (h : p.1 = a) :
    p = ⟨a, h ▸ p.2⟩ := by
  rcases p with ⟨x, y⟩; dsimp only at h; subst h; rfl

private lemma sigmaSum_mat_eq_of_fst_eq_right {ι : Type*} {X : ι → Type*} (F : ∀ a, SymMat (X a))
    {x y : Σ a, X a} (h : y.1 = x.1) :
    (SymMat.sigmaSum F).mat x y = (F x.1).mat x.2 (h ▸ y.2) := by
  rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩; dsimp only at h; subst h; simp

private lemma sigma_pred_mat_sub {S_Q : Type*} {V_Q : S_Q → Type*}
    (Q_fam : ∀ k : S_Q, SymMat (V_Q k)) {P : S_Q → Prop} (p q : Σ k : {k : S_Q // P k}, V_Q k.1) :
    (SymMat.sigmaSum fun k : {k : S_Q // P k} ↦ Q_fam k.1).mat p q =
      (SymMat.sigmaSum Q_fam).mat ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩ := by
  rcases p with ⟨⟨k₁, _⟩, v₁⟩; rcases q with ⟨⟨k₂, _⟩, v₂⟩
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · rw [SymMat.sigmaSum_mat_ne _ (fun e ↦ hk (congrArg Subtype.val e)),
      SymMat.sigmaSum_mat_ne _ hk]

private lemma liftInnerM_subtype_eq {V_Q S_M S_N : Type*} {V_M : S_M → Type*}
    {pos_M : S_M ↪ V_Q} [Fintype S_N] {pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M}
    {P : S_M → Prop} {i₁ i₂ : {i : S_M // P i}} (h : i₁ = i₂)
    (u : {w : V_M i₁.1 //
      ∀ j : insertFiberInM pos_M pos_N i₁.1, w ≠ fiberMVertPos pos_M pos_N i₁.1 j})
    (v : {w : V_M i₂.1 //
      ∀ j : insertFiberInM pos_M pos_N i₂.1, w ≠ fiberMVertPos pos_M pos_N i₂.1 j})
    (hv : h ▸ u.1 = v.1) : liftInnerM i₂.1 v = liftInnerM i₁.1 u := by
  subst h; exact Subtype.ext (congrArg
    (fun w ↦ (Sum.inl ⟨i₁.1, w⟩ : MultiInsertVert V_Q V_M pos_M)) hv.symm)

private noncomputable def sigmaSumCongrSame {ι : Type*} {X X' : ι → Type*}
    {F : ∀ a, SymMat (X a)} {F' : ∀ a, SymMat (X' a)} (eX : ∀ a, MatrixIso (F a) (F' a)) :
    MatrixIso (SymMat.sigmaSum F) (SymMat.sigmaSum F') :=
  MatrixIso.sigmaSumCongr (Equiv.refl _) eX

private noncomputable def sigmaSumSumIso {α β : Type*} {X : α ⊕ β → Type*}
    (F : ∀ s, SymMat (X s)) : MatrixIso (SymMat.sigmaSum F)
      ((SymMat.sigmaSum fun a : α ↦ F (Sum.inl a)).sum
        (SymMat.sigmaSum fun b : β ↦ F (Sum.inr b))) where
  toEquiv :=
    { toFun := fun | ⟨Sum.inl a, x⟩ => Sum.inl ⟨a, x⟩ | ⟨Sum.inr b, x⟩ => Sum.inr ⟨b, x⟩
      invFun := fun | Sum.inl ⟨a, x⟩ => ⟨Sum.inl a, x⟩ | Sum.inr ⟨b, x⟩ => ⟨Sum.inr b, x⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ | ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun | Sum.inl ⟨_, _⟩ | Sum.inr ⟨_, _⟩ => rfl }
  map_mat := fun ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ ↦ by
    classical
    rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
    exacts [if h : a₁ = a₂ then by subst h; simp else
        (SymMat.sigmaSum_mat_ne F (fun e ↦ h (Sum.inl.inj e)) x₁ x₂).trans
          (SymMat.sigmaSum_mat_ne (fun a : α ↦ F (Sum.inl a)) h x₁ x₂).symm,
      SymMat.sigmaSum_mat_ne F Sum.inl_ne_inr x₁ x₂,
      SymMat.sigmaSum_mat_ne F Sum.inr_ne_inl x₁ x₂,
      if h : b₁ = b₂ then by subst h; simp else
        (SymMat.sigmaSum_mat_ne F (fun e ↦ h (Sum.inr.inj e)) x₁ x₂).trans
          (SymMat.sigmaSum_mat_ne (fun b : β ↦ F (Sum.inr b)) h x₁ x₂).symm]

private noncomputable def sigmaSumFin4Iso {X : Fin 4 → Type*} (F : ∀ a : Fin 4, SymMat (X a)) :
    MatrixIso (SymMat.sigmaSum F) ((((F 0).sum (F 1)).sum (F 2)).sum (F 3)) where
  toEquiv :=
    { toFun := fun ⟨a, x⟩ ↦ match a with
        | ⟨0, _⟩ => Sum.inl (Sum.inl (Sum.inl x)) | ⟨1, _⟩ => Sum.inl (Sum.inl (Sum.inr x))
        | ⟨2, _⟩ => Sum.inl (Sum.inr x) | ⟨3, _⟩ => Sum.inr x
      invFun
        | Sum.inl (Sum.inl (Sum.inl x)) => ⟨0, x⟩ | Sum.inl (Sum.inl (Sum.inr x)) => ⟨1, x⟩
        | Sum.inl (Sum.inr x) => ⟨2, x⟩ | Sum.inr x => ⟨3, x⟩
      left_inv := fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl
      right_inv := fun
        | Sum.inl (Sum.inl (Sum.inl _)) | Sum.inl (Sum.inl (Sum.inr _))
        | Sum.inl (Sum.inr _) | Sum.inr _ => rfl }
  map_mat := fun ⟨a, x⟩ ⟨b, y⟩ ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact SymMat.sigmaSum_mat_same F _ x y | exact SymMat.sigmaSum_mat_ne F (by decide) x y

private noncomputable def insertMultiDecompEqIso {V S : Type*} {M : SymMat V} {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] {pos : S ↪ V}
    {ι₁ ι₂ : MultiDecompMap M W pos} (h : ι₁ = ι₂) :
    MatrixIso (M.insertMulti N pos ι₁) (M.insertMulti N pos ι₂) where
  toEquiv := Equiv.refl _; map_mat _ _ := by cases h; rfl

private noncomputable def insertMultiIsoOfDecomp {V V' S S' : Type*} {M : SymMat V}
    {M' : SymMat V'} {W : S → Type*} [∀ s, Fintype (W s)] {W' : S' → Type*} [∀ s', Fintype (W' s')]
    {N : ∀ s : S, SymMat (W s)} (N' : ∀ s' : S', SymMat (W' s')) {pos : S ↪ V} {pos' : S' ↪ V'}
    (eM : MatrixIso M M') (eS : S ≃ S') (eN : ∀ s : S, MatrixIso (N s) (N' (eS s)))
    (hpos : ∀ s : S, eM.toEquiv (pos s) = pos' (eS s)) (ι : MultiDecompMap M W pos)
    {ι' : MultiDecompMap M' W' pos'} (hι : ι.equivOfIso eM eS (fun s ↦ (eN s).toEquiv) hpos = ι') :
    MatrixIso (M.insertMulti N pos ι) (M'.insertMulti N' pos' ι') :=
  (MatrixIso.insertMultiIso eM eS eN hpos ι).trans (insertMultiDecompEqIso N' hι)

private lemma equivOfIso_splitExt {V V' S S' : Type*} {M : SymMat V} {M' : SymMat V'}
    {W : S → Type*} [∀ s, Fintype (W s)] {W' : S' → Type*} [∀ s', Fintype (W' s')]
    {pos : S ↪ V} {pos' : S' ↪ V'} (eM : MatrixIso M M') (eS : S ≃ S')
    (eW : ∀ s : S, W s ≃ W' (eS s)) (hpos : ∀ s : S, eM.toEquiv (pos s) = pos' (eS s))
    (ι : MultiDecompMap M W pos) s' u' w' : (ι.equivOfIso eM eS eW hpos).splitExt s' u' w' =
      ι.splitExt (eS.symm s') ⟨eM.toEquiv.symm u'.1, fun t ht ↦ u'.2 (eS t)
        (by have := congrArg eM.toEquiv ht; simpa [hpos t] using this)⟩
        ((eW (eS.symm s')).symm (cast (congrArg W' (eS.apply_symm_apply s')).symm w')) := rfl

private lemma equivOfIso_splitCross {V V' S S' : Type*} {M : SymMat V} {M' : SymMat V'}
    {W : S → Type*} [∀ s, Fintype (W s)] {W' : S' → Type*} [∀ s', Fintype (W' s')]
    {pos : S ↪ V} {pos' : S' ↪ V'} (eM : MatrixIso M M') (eS : S ≃ S')
    (eW : ∀ s : S, W s ≃ W' (eS s)) (hpos : ∀ s : S, eM.toEquiv (pos s) = pos' (eS s))
    (ι : MultiDecompMap M W pos) s₁' s₂' w₁' w₂' :
    (ι.equivOfIso eM eS eW hpos).splitCross s₁' s₂' w₁' w₂' =
      ι.splitCross (eS.symm s₁') (eS.symm s₂')
        ((eW (eS.symm s₁')).symm (cast (congrArg W' (eS.apply_symm_apply s₁')).symm w₁'))
        ((eW (eS.symm s₂')).symm (cast (congrArg W' (eS.apply_symm_apply s₂')).symm w₂')) := rfl

end SigmaCastHelpers

/-! ### Four-part index partitions of `S_Q`, `S_M`, and `S_N` -/

section FourPartPartitions

variable {S_Q S_M : Type*} {S_N : Type u} {V_Q : S_Q → Type*} {V_M : S_M → Type u}
  (pos_M : S_M ↪ Σ k : S_Q, V_Q k)
  (pos_N : S_N ↪ MultiInsertVert (Σ k : S_Q, V_Q k) V_M pos_M)

/-- Active indices `i : S_M` receiving at least one `N_j` block (`Γ₂ = Γ`). -/
noncomputable def fourPartGamma₂ [Fintype S_M] [Fintype S_N] : Finset S_M :=
  activeTargetM pos_M pos_N

/-- Indices `j : S_N` inserting into some block `M_i` (`i ∈ Γ₂`) (`Λ₃ = Λ`). -/
def fourPartLambda₃ [Fintype S_N] : Finset S_N := insertTargetInM pos_M pos_N

@[simp] lemma mem_fourPartGamma₂_iff [Fintype S_M] [Fintype S_N] (i : S_M) :
    i ∈ fourPartGamma₂ pos_M pos_N ↔ ∃ j w, pos_N j = Sum.inl ⟨i, w⟩ :=
  mem_activeTargetM_iff pos_M pos_N i

lemma fourPartGamma₂_eq_activeTargetM [Fintype S_M] [Fintype S_N] :
    fourPartGamma₂ pos_M pos_N = activeTargetM pos_M pos_N := by rfl

lemma mem_activeTargetM_of_mem_fourPartGamma₂ [Fintype S_M] [Fintype S_N] {i : S_M}
    (hi : i ∈ fourPartGamma₂ pos_M pos_N) : i ∈ activeTargetM pos_M pos_N :=
  (fourPartGamma₂_eq_activeTargetM pos_M pos_N) ▸ hi

lemma mem_fourPartGamma₂_of_mem_activeTargetM [Fintype S_M] [Fintype S_N] {i : S_M}
    (hi : i ∈ activeTargetM pos_M pos_N) : i ∈ fourPartGamma₂ pos_M pos_N :=
  (fourPartGamma₂_eq_activeTargetM pos_M pos_N).symm ▸ hi

@[simp] lemma mem_fourPartLambda₃_iff [Fintype S_N] (j : S_N) :
    j ∈ fourPartLambda₃ pos_M pos_N ↔ ∃ i w, pos_N j = Sum.inl ⟨i, w⟩ :=
  mem_insertTargetInM_iff pos_M pos_N j

lemma fourPartLambda₃_eq_insertTargetInM [Fintype S_N] :
    fourPartLambda₃ pos_M pos_N = insertTargetInM pos_M pos_N := by rfl

/-- Embedding of `Λ₃` into the `Γ₂`-block vertices of `M`. -/
def fourPartLambda₃Pos [Fintype S_M] [Fintype S_N] :
    ↥(fourPartLambda₃ pos_M pos_N) ↪ Σ i : ↥(fourPartGamma₂ pos_M pos_N), V_M i.1 where
  toFun j :=
    let p := targetMPair ⟨j.1, j.2⟩
    ⟨⟨p.1, (mem_fourPartGamma₂_iff pos_M pos_N p.1).mpr
      ⟨j.1, p.2, pos_N_targetMPair ⟨j.1, j.2⟩⟩⟩, p.2⟩
  inj' j₁ j₂ h := Subtype.ext (pos_N.injective (by
    rw [pos_N_targetMPair ⟨j₁.1, j₁.2⟩, pos_N_targetMPair ⟨j₂.1, j₂.2⟩]
    exact congrArg Sum.inl (Sigma.ext
      (congrArg (fun p : Σ i : ↥(fourPartGamma₂ pos_M pos_N), V_M i.1 ↦ p.1.1) h)
      (Sigma.ext_iff.mp h).2)))

private lemma fourPartLambda₃_sigma_eq [Fintype S_M] [Fintype S_N]
    {t : fourPartLambda₃ pos_M pos_N} {i : fourPartGamma₂ pos_M pos_N} {w : V_M i.1}
    (h : pos_N t.1 = Sum.inl ⟨i.1, w⟩) : fourPartLambda₃Pos pos_M pos_N t = ⟨i, w⟩ :=
  have hp := Sum.inl.inj ((pos_N_targetMPair ⟨t.1, t.2⟩).symm.trans h)
  Sigma.ext (Subtype.ext (congrArg Sigma.fst hp)) (Sigma.ext_iff.mp hp).2

private lemma mem_insertFiberInM_of_fourPartLambda₃Pos [Fintype S_M] [Fintype S_N]
    {j : fourPartLambda₃ pos_M pos_N} {i : fourPartGamma₂ pos_M pos_N}
    (h : (fourPartLambda₃Pos pos_M pos_N j).1 = i) : j.1 ∈ insertFiberInM pos_M pos_N i.1 := by
  have hfst : (targetMPair ⟨j.1, j.2⟩).1 = i.1 := congrArg Subtype.val h
  exact (mem_insertFiberInM_iff pos_M pos_N i.1 j.1).mpr ⟨hfst ▸ (targetMPair ⟨j.1, j.2⟩).2,
    (pos_N_targetMPair ⟨j.1, j.2⟩).trans (congrArg Sum.inl (sigma_ext_mk hfst))⟩

section FullFintype

variable [Fintype S_Q] [Fintype S_M] [Fintype S_N]

/-- Components `k : S_Q` untouched by both `M` and `N`. -/
noncomputable def fourPartXi₁ : Finset S_Q := by
  classical exact Finset.univ.filter fun k ↦
    (¬ ∃ i : S_M, (pos_M i).1 = k) ∧ (¬ ∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k)

/-- Components `k : S_Q` hit directly by `N` only (untouched by `M`). -/
noncomputable def fourPartXi₂ : Finset S_Q := by
  classical exact Finset.univ.filter fun k ↦
    (¬ ∃ i : S_M, (pos_M i).1 = k) ∧ (∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k)

/-- Components `k : S_Q` hit by `M` only, with neither `Q_k` directly nor any `M_i` targeting
`Q_k` hit by `N`. -/
noncomputable def fourPartXi₃ : Finset S_Q := by
  classical exact Finset.univ.filter fun k ↦
    (∃ i : S_M, (pos_M i).1 = k) ∧ (¬ ∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k) ∧
    (¬ ∃ (i : S_M) (w : V_M i) (j : S_N), (pos_M i).1 = k ∧ pos_N j = Sum.inl ⟨i, w⟩)

/-- Components `k : S_Q` hit by `M` and also hit by `N` (directly in `Q_k` or inside some `M_i`
targeting `Q_k`). -/
noncomputable def fourPartXi₄ : Finset S_Q := by
  classical exact Finset.univ.filter fun k ↦ (∃ i : S_M, (pos_M i).1 = k) ∧
    ((∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k) ∨
      (∃ (i : S_M) (w : V_M i) (j : S_N), (pos_M i).1 = k ∧ pos_N j = Sum.inl ⟨i, w⟩))

@[simp] lemma mem_fourPartXi₁_iff (k : S_Q) : k ∈ fourPartXi₁ pos_M pos_N ↔
    (¬ ∃ i : S_M, (pos_M i).1 = k) ∧ (¬ ∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k) := by
  classical simp [fourPartXi₁]

@[simp] lemma mem_fourPartXi₂_iff (k : S_Q) : k ∈ fourPartXi₂ pos_M pos_N ↔
    (¬ ∃ i : S_M, (pos_M i).1 = k) ∧ (∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k) := by
  classical simp [fourPartXi₂]

@[simp] lemma mem_fourPartXi₃_iff (k : S_Q) : k ∈ fourPartXi₃ pos_M pos_N ↔
    (∃ i : S_M, (pos_M i).1 = k) ∧ (¬ ∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k) ∧
    (¬ ∃ (i : S_M) (w : V_M i) (j : S_N), (pos_M i).1 = k ∧ pos_N j = Sum.inl ⟨i, w⟩) := by
  classical simp [fourPartXi₃]

@[simp] lemma mem_fourPartXi₄_iff (k : S_Q) : k ∈ fourPartXi₄ pos_M pos_N ↔
    (∃ i : S_M, (pos_M i).1 = k) ∧ ((∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k) ∨
      (∃ (i : S_M) (w : V_M i) (j : S_N), (pos_M i).1 = k ∧ pos_N j = Sum.inl ⟨i, w⟩)) := by
  classical simp [fourPartXi₄]

lemma mem_fourPartXi₂_iff_targetQVert (k : S_Q) :
    k ∈ fourPartXi₂ pos_M pos_N ↔ (¬ ∃ i : S_M, (pos_M i).1 = k) ∧
      (∃ j : insertTargetInQ pos_M pos_N, (targetQVert j).1.1 = k) := by
  rw [mem_fourPartXi₂_iff]; refine and_congr_right fun _ ↦ ⟨fun ⟨j, u, hj, hu⟩ ↦ ?_,
    fun ⟨j, hj⟩ ↦ ⟨j.1, targetQVert j, pos_N_targetQVert j, hj⟩⟩
  exact ⟨⟨j, (mem_insertTargetInQ_iff pos_M pos_N j).mpr ⟨u, hj⟩⟩,
    by rw [Sum.inr.inj ((pos_N_targetQVert _).symm.trans hj), hu]⟩

/-- The four subsets `Ξ₁, Ξ₂, Ξ₃, Ξ₄` form a pairwise disjoint partition of `S_Q`. -/
theorem fourPartXi_partition [DecidableEq S_Q] :
    Disjoint (fourPartXi₁ pos_M pos_N) (fourPartXi₂ pos_M pos_N) ∧
    Disjoint (fourPartXi₁ pos_M pos_N) (fourPartXi₃ pos_M pos_N) ∧
    Disjoint (fourPartXi₁ pos_M pos_N) (fourPartXi₄ pos_M pos_N) ∧
    Disjoint (fourPartXi₂ pos_M pos_N) (fourPartXi₃ pos_M pos_N) ∧
    Disjoint (fourPartXi₂ pos_M pos_N) (fourPartXi₄ pos_M pos_N) ∧
    Disjoint (fourPartXi₃ pos_M pos_N) (fourPartXi₄ pos_M pos_N) ∧
    fourPartXi₁ pos_M pos_N ∪ fourPartXi₂ pos_M pos_N ∪
      fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N = Finset.univ := by
  simp only [Finset.disjoint_left, Finset.ext_iff, Finset.mem_union, Finset.mem_univ, iff_true,
    mem_fourPartXi₁_iff, mem_fourPartXi₂_iff, mem_fourPartXi₃_iff, mem_fourPartXi₄_iff]
  refine ⟨fun _ h1 h2 ↦ h1.2 h2.2, fun _ h1 h3 ↦ h1.1 h3.1, fun _ h1 h4 ↦ h1.1 h4.1,
    fun _ h2 h3 ↦ h2.1 h3.1, fun _ h2 h4 ↦ h2.1 h4.1,
    fun _ ⟨_, hq, hm⟩ ⟨_, h⟩ ↦ h.elim hq hm, fun k ↦ ?_⟩
  by_cases hM : ∃ i : S_M, (pos_M i).1 = k <;>
    by_cases hQ : ∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = k
  · exact Or.inr ⟨hM, Or.inl hQ⟩
  · by_cases hN : ∃ (i : S_M) (w : V_M i) (j : S_N),
        (pos_M i).1 = k ∧ pos_N j = Sum.inl ⟨i, w⟩
    exacts [Or.inr ⟨hM, Or.inr hN⟩, Or.inl (Or.inr ⟨hM, hQ, hN⟩)]
  exacts [Or.inl (Or.inl (Or.inr ⟨hM, hQ⟩)), Or.inl (Or.inl (Or.inl ⟨hM, hQ⟩))]

/-- Indices `i : S_M` targeting a component in `Ξ₃` (untouched by `N`, along with its host
`Q_k`). -/
noncomputable def fourPartGamma₁ : Finset S_M := by
  classical exact Finset.univ.filter fun i ↦ (pos_M i).1 ∈ fourPartXi₃ pos_M pos_N

/-- Indices `i : S_M` untouched by `N` whose host component `Q_{(pos_M i).1}` lies in `Ξ₄`
(`Γ₃`). -/
noncomputable def fourPartGamma₃ : Finset S_M := by
  classical exact Finset.univ.filter fun i ↦
    (pos_M i).1 ∈ fourPartXi₄ pos_M pos_N ∧ i ∈ inactiveTargetM pos_M pos_N

@[simp] lemma mem_fourPartGamma₁_iff (i : S_M) :
    i ∈ fourPartGamma₁ pos_M pos_N ↔ (pos_M i).1 ∈ fourPartXi₃ pos_M pos_N := by
  classical simp [fourPartGamma₁]

@[simp] lemma mem_fourPartGamma₃_iff (i : S_M) : i ∈ fourPartGamma₃ pos_M pos_N ↔
    (pos_M i).1 ∈ fourPartXi₄ pos_M pos_N ∧ i ∈ inactiveTargetM pos_M pos_N := by
  classical simp [fourPartGamma₃]

lemma mem_inactiveTargetM_of_mem_fourPartGamma₁ {i : S_M}
    (hi : i ∈ fourPartGamma₁ pos_M pos_N) : i ∈ inactiveTargetM pos_M pos_N := by
  rw [mem_inactiveTargetM_iff]; rintro ⟨j, w, hj⟩
  exact ((mem_fourPartXi₃_iff pos_M pos_N (pos_M i).1).mp
    ((mem_fourPartGamma₁_iff pos_M pos_N i).mp hi)).2.2 ⟨i, w, j, rfl, hj⟩

lemma mem_fourPartXi₄_of_mem_fourPartGamma₂ {i : S_M}
    (hi : i ∈ fourPartGamma₂ pos_M pos_N) : (pos_M i).1 ∈ fourPartXi₄ pos_M pos_N :=
  let ⟨j, w, hj⟩ := (mem_fourPartGamma₂_iff pos_M pos_N i).mp hi
  (mem_fourPartXi₄_iff pos_M pos_N (pos_M i).1).mpr ⟨⟨i, rfl⟩, Or.inr ⟨i, w, j, rfl, hj⟩⟩

/-- The three subsets `Γ₁, Γ₂, Γ₃` form a pairwise disjoint partition of `S_M`. -/
theorem fourPartGamma_partition [DecidableEq S_M] :
    Disjoint (fourPartGamma₁ pos_M pos_N) (fourPartGamma₂ pos_M pos_N) ∧
    Disjoint (fourPartGamma₁ pos_M pos_N) (fourPartGamma₃ pos_M pos_N) ∧
    Disjoint (fourPartGamma₂ pos_M pos_N) (fourPartGamma₃ pos_M pos_N) ∧
    fourPartGamma₁ pos_M pos_N ∪ fourPartGamma₂ pos_M pos_N ∪
      fourPartGamma₃ pos_M pos_N = Finset.univ := by
  simp only [Finset.disjoint_left, Finset.ext_iff, Finset.mem_union, Finset.mem_univ, iff_true,
    mem_fourPartGamma₁_iff, mem_fourPartGamma₂_iff, mem_fourPartGamma₃_iff,
    mem_inactiveTargetM_iff, mem_fourPartXi₃_iff, mem_fourPartXi₄_iff]
  refine ⟨fun i h1 ⟨j, w, hj⟩ ↦ h1.2.2 ⟨i, w, j, rfl, hj⟩,
    fun i h1 h3 ↦ h3.1.2.elim h1.2.1 h1.2.2, fun i h2 h3 ↦ h3.2 h2, fun i ↦ ?_⟩
  by_cases hact : ∃ j w, pos_N j = Sum.inl ⟨i, w⟩
  · exact Or.inl (Or.inr hact)
  · by_cases hq : ∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = (pos_M i).1
    · exact Or.inr ⟨⟨⟨i, rfl⟩, Or.inl hq⟩, hact⟩
    · by_cases hm : ∃ (i' : S_M) (w : V_M i') (j : S_N),
          (pos_M i').1 = (pos_M i).1 ∧ pos_N j = Sum.inl ⟨i', w⟩
      exacts [Or.inr ⟨⟨⟨i, rfl⟩, Or.inr hm⟩, hact⟩, Or.inl (Or.inl ⟨⟨i, rfl⟩, hq, hm⟩)]

/-- Indices `j : S_N` inserting directly into a component of `Ξ₂` (`Λ₁`). -/
noncomputable def fourPartLambda₁ : Finset S_N := by
  classical exact Finset.univ.filter fun j ↦
    ∃ u, pos_N j = Sum.inr u ∧ u.1.1 ∈ fourPartXi₂ pos_M pos_N

/-- Indices `j : S_N` inserting directly into a component of `Ξ₄` (`Λ₂`). -/
noncomputable def fourPartLambda₂ : Finset S_N := by
  classical exact Finset.univ.filter fun j ↦
    ∃ u, pos_N j = Sum.inr u ∧ u.1.1 ∈ fourPartXi₄ pos_M pos_N

@[simp] lemma mem_fourPartLambda₁_iff (j : S_N) : j ∈ fourPartLambda₁ pos_M pos_N ↔
    ∃ u, pos_N j = Sum.inr u ∧ u.1.1 ∈ fourPartXi₂ pos_M pos_N := by
  classical simp [fourPartLambda₁]

@[simp] lemma mem_fourPartLambda₂_iff (j : S_N) : j ∈ fourPartLambda₂ pos_M pos_N ↔
    ∃ u, pos_N j = Sum.inr u ∧ u.1.1 ∈ fourPartXi₄ pos_M pos_N := by
  classical simp [fourPartLambda₂]

/-- The three subsets `Λ₁, Λ₂, Λ₃` form a pairwise disjoint partition of `S_N`. -/
theorem fourPartLambda_partition [DecidableEq S_N] :
    Disjoint (fourPartLambda₁ pos_M pos_N) (fourPartLambda₂ pos_M pos_N) ∧
    Disjoint (fourPartLambda₁ pos_M pos_N) (fourPartLambda₃ pos_M pos_N) ∧
    Disjoint (fourPartLambda₂ pos_M pos_N) (fourPartLambda₃ pos_M pos_N) ∧
    fourPartLambda₁ pos_M pos_N ∪ fourPartLambda₂ pos_M pos_N ∪
      fourPartLambda₃ pos_M pos_N = Finset.univ := by
  simp only [Finset.disjoint_left, Finset.ext_iff, Finset.mem_union, Finset.mem_univ, iff_true,
    mem_fourPartLambda₁_iff, mem_fourPartLambda₂_iff, mem_fourPartLambda₃_iff]
  refine ⟨fun _ ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩ ↦ ?_,
    fun _ ⟨_, hu, _⟩ ⟨_, _, hi⟩ ↦ Sum.inl_ne_inr (hi.symm.trans hu),
    fun _ ⟨_, hu, _⟩ ⟨_, _, hi⟩ ↦ Sum.inl_ne_inr (hi.symm.trans hu), fun j ↦ ?_⟩
  · cases hu₁.symm.trans hu₂
    exact ((mem_fourPartXi₂_iff pos_M pos_N u₁.1.1).mp hx₁).1
      ((mem_fourPartXi₄_iff pos_M pos_N u₁.1.1).mp hx₂).1
  · cases h : pos_N j with
    | inl p => exact Or.inr ⟨p.1, p.2, rfl⟩
    | inr u =>
      by_cases hm : ∃ i : S_M, (pos_M i).1 = u.1.1
      exacts [Or.inl (Or.inr ⟨u, rfl, (mem_fourPartXi₄_iff pos_M pos_N u.1.1).mpr
          ⟨hm, Or.inl ⟨j, u, h, rfl⟩⟩⟩),
        Or.inl (Or.inl ⟨u, rfl,
          (mem_fourPartXi₂_iff pos_M pos_N u.1.1).mpr ⟨hm, ⟨j, u, h, rfl⟩⟩⟩)]

lemma fourPartLambda₁_union_two [DecidableEq S_N] :
    fourPartLambda₁ pos_M pos_N ∪ fourPartLambda₂ pos_M pos_N = insertTargetInQ pos_M pos_N := by
  ext j; simp only [Finset.mem_union, mem_fourPartLambda₁_iff, mem_fourPartLambda₂_iff,
    mem_insertTargetInQ_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨u, h, _⟩ ↦ ⟨u, h⟩) (fun ⟨u, h, _⟩ ↦ ⟨u, h⟩), fun ⟨u, h⟩ ↦ ?_⟩
  by_cases hm : ∃ i : S_M, (pos_M i).1 = u.1.1
  exacts [Or.inr ⟨u, h, (mem_fourPartXi₄_iff pos_M pos_N u.1.1).mpr ⟨hm, Or.inl ⟨j, u, h, rfl⟩⟩⟩,
    Or.inl ⟨u, h, (mem_fourPartXi₂_iff pos_M pos_N u.1.1).mpr ⟨hm, ⟨j, u, h, rfl⟩⟩⟩]

lemma fourPartGamma₁_union_three [DecidableEq S_M] :
    fourPartGamma₁ pos_M pos_N ∪ fourPartGamma₃ pos_M pos_N = inactiveTargetM pos_M pos_N := by
  ext i; simp only [Finset.mem_union, mem_fourPartGamma₁_iff, mem_fourPartGamma₃_iff,
    mem_inactiveTargetM_iff, mem_fourPartXi₃_iff, mem_fourPartXi₄_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, _, hm⟩ ⟨j, w, hj⟩ ↦ hm ⟨i, w, j, rfl, hj⟩) And.right,
    fun hi ↦ ?_⟩
  by_cases h4 : (∃ j : S_N, ∃ u, pos_N j = Sum.inr u ∧ u.1.1 = (pos_M i).1) ∨
      (∃ (i' : S_M) (w : V_M i') (j : S_N),
        (pos_M i').1 = (pos_M i).1 ∧ pos_N j = Sum.inl ⟨i', w⟩)
  exacts [Or.inr ⟨⟨⟨i, rfl⟩, h4⟩, hi⟩,
    Or.inl ⟨⟨i, rfl⟩, fun h ↦ h4 (Or.inl h), fun h ↦ h4 (Or.inr h)⟩]

lemma mem_activeIdx_nestedPos_iff (k : S_Q) : k ∈ activeIdx (nestedPos pos_M pos_N) ↔
    k ∈ fourPartXi₂ pos_M pos_N ∨ k ∈ fourPartXi₃ pos_M pos_N ∨
      k ∈ fourPartXi₄ pos_M pos_N := by
  rw [mem_activeIdx_iff]; constructor
  · rintro ⟨j | i | i, hs⟩
    · rw [nestedPos_inl] at hs; by_cases hm : ∃ i : S_M, (pos_M i).1 = k
      exacts [Or.inr (Or.inr ((mem_fourPartXi₄_iff pos_M pos_N k).mpr
          ⟨hm, Or.inl ⟨j.1, targetQVert j, pos_N_targetQVert j, hs⟩⟩)),
        Or.inl ((mem_fourPartXi₂_iff_targetQVert pos_M pos_N k).mpr ⟨hm, j, hs⟩)]
    · rw [nestedPos_inr_inl] at hs
      obtain ⟨j, w, hj⟩ := (mem_activeTargetM_iff pos_M pos_N i.1).mp i.2
      exact Or.inr (Or.inr ((mem_fourPartXi₄_iff pos_M pos_N k).mpr
        ⟨⟨i.1, hs⟩, Or.inr ⟨i.1, w, j, hs, hj⟩⟩))
    · rw [nestedPos_inr_inr] at hs; by_cases h4 : k ∈ fourPartXi₄ pos_M pos_N
      · exact Or.inr (Or.inr h4)
      · simp only [mem_fourPartXi₄_iff] at h4
        exact Or.inr (Or.inl ((mem_fourPartXi₃_iff pos_M pos_N k).mpr ⟨⟨i.1, hs⟩,
          fun hq ↦ h4 ⟨⟨i.1, hs⟩, Or.inl hq⟩, fun hm ↦ h4 ⟨⟨i.1, hs⟩, Or.inr hm⟩⟩))
  · rintro (h2 | h3 | h4)
    · obtain ⟨_, j, hj⟩ := (mem_fourPartXi₂_iff_targetQVert pos_M pos_N k).mp h2
      exact ⟨Sum.inl j, by rw [nestedPos_inl, hj]⟩
    all_goals
      obtain ⟨i, hi⟩ := by first
        | exact ((mem_fourPartXi₃_iff pos_M pos_N k).mp h3).1
        | exact ((mem_fourPartXi₄_iff pos_M pos_N k).mp h4).1
      classical by_cases hact : i ∈ activeTargetM pos_M pos_N
      exacts [⟨Sum.inr (Sum.inl ⟨i, hact⟩), by rw [nestedPos_inr_inl, hi]⟩,
        ⟨Sum.inr (Sum.inr ⟨i, (mem_inactiveTargetM_iff pos_M pos_N i).mpr fun h ↦
          hact ((mem_activeTargetM_iff pos_M pos_N i).mpr h)⟩), by rw [nestedPos_inr_inr, hi]⟩]

lemma fourPartXi₂_union_three_union_four [DecidableEq S_Q] :
    fourPartXi₂ pos_M pos_N ∪ fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N =
      activeIdx (nestedPos pos_M pos_N) := by
  ext k; simp only [Finset.mem_union, mem_activeIdx_nestedPos_iff, or_assoc]

lemma mem_fourPartXi₁_iff_notMem_activeIdx (k : S_Q) :
    k ∈ fourPartXi₁ pos_M pos_N ↔ k ∉ activeIdx (nestedPos pos_M pos_N) := by
  classical have hp := fourPartXi_partition pos_M pos_N
  have hk := (Finset.ext_iff.mp hp.2.2.2.2.2.2 k).mpr (Finset.mem_univ k)
  simp only [Finset.mem_union, or_assoc] at hk
  rw [mem_activeIdx_nestedPos_iff]; exact ⟨fun h1 h ↦ h.elim (Finset.disjoint_left.mp hp.1 h1)
    fun h' ↦ h'.elim (Finset.disjoint_left.mp hp.2.1 h1) (Finset.disjoint_left.mp hp.2.2.1 h1),
    fun h ↦ hk.resolve_right h⟩

private lemma mem_insertTargetInQ_of_mem_fourPartLambda₁ {j : S_N}
    (hj : j ∈ fourPartLambda₁ pos_M pos_N) : j ∈ insertTargetInQ pos_M pos_N :=
  let ⟨u, hu, _⟩ := (mem_fourPartLambda₁_iff pos_M pos_N j).mp hj
  (mem_insertTargetInQ_iff pos_M pos_N j).mpr ⟨u, hu⟩

private lemma targetQVert_fst_mem_fourPartXi₂ (j : fourPartLambda₁ pos_M pos_N) :
    (targetQVert ⟨j.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j.2⟩).1.1 ∈
      fourPartXi₂ pos_M pos_N :=
  let ⟨_, hu, h2⟩ := (mem_fourPartLambda₁_iff pos_M pos_N j.1).mp j.2
  Sum.inr.inj ((pos_N_targetQVert ⟨j.1, _⟩).symm.trans hu) ▸ h2

private lemma mem_insertTargetInQ_of_mem_fourPartLambda₂ {j : S_N}
    (hj : j ∈ fourPartLambda₂ pos_M pos_N) : j ∈ insertTargetInQ pos_M pos_N :=
  let ⟨u, hu, _⟩ := (mem_fourPartLambda₂_iff pos_M pos_N j).mp hj
  (mem_insertTargetInQ_iff pos_M pos_N j).mpr ⟨u, hu⟩

private lemma targetQVert_fst_mem_fourPartXi₄ (j : fourPartLambda₂ pos_M pos_N) :
    (targetQVert ⟨j.1, mem_insertTargetInQ_of_mem_fourPartLambda₂ pos_M pos_N j.2⟩).1.1 ∈
      fourPartXi₄ pos_M pos_N :=
  let ⟨_, hu, h4⟩ := (mem_fourPartLambda₂_iff pos_M pos_N j.1).mp j.2
  Sum.inr.inj ((pos_N_targetQVert ⟨j.1, _⟩).symm.trans hu) ▸ h4

end FullFintype

end FourPartPartitions

/-! ### Four-part embeddings, decomposing maps, and Proposition 3.6 / Equation (3.8) -/

section FourPartIndices

variable {S_Q S_M : Type*} {S_N : Type u} [Fintype S_Q] [Fintype S_M] [Fintype S_N]
  {V_Q : S_Q → Type*} {V_M : S_M → Type u}
  (pos_M : S_M ↪ Σ k : S_Q, V_Q k)
  (pos_N : S_N ↪ MultiInsertVert (Σ k : S_Q, V_Q k) V_M pos_M)

private noncomputable def fourPartQCls (k : S_Q) : Fin 4 := by
  classical exact if k ∈ fourPartXi₁ pos_M pos_N then 0 else if k ∈ fourPartXi₂ pos_M pos_N
    then 1 else if k ∈ fourPartXi₃ pos_M pos_N then 2 else 3

private lemma fourPartQCls_eq_zero_iff (k : S_Q) :
    fourPartQCls pos_M pos_N k = 0 ↔ k ∈ fourPartXi₁ pos_M pos_N := by
  classical dsimp only [fourPartQCls]; split_ifs with h1 <;> simp [h1]

private lemma fourPartQCls_eq_one_iff (k : S_Q) :
    fourPartQCls pos_M pos_N k = 1 ↔ k ∈ fourPartXi₂ pos_M pos_N := by
  classical have h12 := Finset.disjoint_left.mp (fourPartXi_partition pos_M pos_N).1
  dsimp only [fourPartQCls]; split_ifs with h1 h2 <;> simp [*]

private lemma fourPartQCls_eq_two_iff (k : S_Q) :
    fourPartQCls pos_M pos_N k = 2 ↔ k ∈ fourPartXi₃ pos_M pos_N := by
  classical have hp := fourPartXi_partition pos_M pos_N
  have h13 := Finset.disjoint_left.mp hp.2.1
  have h23 := Finset.disjoint_left.mp hp.2.2.2.1
  dsimp only [fourPartQCls]; split_ifs with h1 h2 h3 <;> simp [*]

private lemma fourPartQCls_eq_three_iff (k : S_Q) :
    fourPartQCls pos_M pos_N k = 3 ↔ k ∈ fourPartXi₄ pos_M pos_N := by
  classical have hp := fourPartXi_partition pos_M pos_N
  have hk := (Finset.ext_iff.mp hp.2.2.2.2.2.2 k).mpr (Finset.mem_univ k)
  dsimp only [fourPartQCls]; split_ifs with h1 h2 h3
  · exact ⟨(absurd · (by decide)), fun h ↦ (Finset.disjoint_left.mp hp.2.2.1 h1 h).elim⟩
  · exact ⟨(absurd · (by decide)), fun h ↦ (Finset.disjoint_left.mp hp.2.2.2.2.1 h2 h).elim⟩
  · exact ⟨(absurd · (by decide)), fun h ↦ (Finset.disjoint_left.mp hp.2.2.2.2.2.1 h3 h).elim⟩
  · simp only [Finset.mem_union, h1, h2, h3, false_or] at hk; exact ⟨fun _ ↦ hk, fun _ ↦ rfl⟩

/-- Embedding of `Λ₁` into the `Ξ₂`-block vertices of `Q`. -/
def fourPartLambda₁Pos :
    ↥(fourPartLambda₁ pos_M pos_N) ↪ Σ k : ↥(fourPartXi₂ pos_M pos_N), V_Q k.1 where
  toFun j :=
    let q := (targetQVert ⟨j.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j.2⟩).1
    ⟨⟨q.1, targetQVert_fst_mem_fourPartXi₂ pos_M pos_N j⟩, q.2⟩
  inj' j₁ j₂ h := Subtype.ext (pos_N.injective (by
    rw [pos_N_targetQVert ⟨j₁.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j₁.2⟩,
      pos_N_targetQVert ⟨j₂.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j₂.2⟩]
    exact congrArg Sum.inr (Subtype.ext (Sigma.ext
      (congrArg (fun p : Σ k : ↥(fourPartXi₂ pos_M pos_N), V_Q k.1 ↦ p.1.1) h)
      (Sigma.ext_iff.mp h).2))))

/-- Embedding of `Γ₁` into the `Ξ₃`-block vertices of `Q`. -/
def fourPartGamma₁Pos :
    ↥(fourPartGamma₁ pos_M pos_N) ↪ Σ k : ↥(fourPartXi₃ pos_M pos_N), V_Q k.1 where
  toFun i := ⟨⟨(pos_M i.1).1, (mem_fourPartGamma₁_iff pos_M pos_N i.1).mp i.2⟩, (pos_M i.1).2⟩
  inj' _ _ h := Subtype.ext (pos_M.injective (Sigma.ext
    (congrArg (fun p : Σ k : ↥(fourPartXi₃ pos_M pos_N), V_Q k.1 ↦ p.1.1) h)
    (Sigma.ext_iff.mp h).2))

/-- Index type `Λ₂ ⊕ Γ₂ ⊕ Γ₃` of the composite blocks inserted into `(Q)_{Ξ₄}`. -/
abbrev FourPartInnerIdx : Type _ :=
  ↥(fourPartLambda₂ pos_M pos_N) ⊕ ↥(fourPartGamma₂ pos_M pos_N) ⊕
    ↥(fourPartGamma₃ pos_M pos_N)

/-- Position embedding `Λ₂ ⊕ Γ₂ ⊕ Γ₃ ↪ V((Q)_{Ξ₄})` into the `Ξ₄`-block vertices of `Q`. -/
def fourPartXi₄Pos :
    FourPartInnerIdx pos_M pos_N ↪ Σ k : ↥(fourPartXi₄ pos_M pos_N), V_Q k.1 where
  toFun
    | Sum.inl j =>
        let hj := mem_insertTargetInQ_of_mem_fourPartLambda₂ pos_M pos_N j.2
        ⟨⟨(targetQVert ⟨j.1, hj⟩).1.1, targetQVert_fst_mem_fourPartXi₄ pos_M pos_N j⟩,
          (targetQVert ⟨j.1, hj⟩).1.2⟩
    | Sum.inr (Sum.inl i) =>
        ⟨⟨(pos_M i.1).1, mem_fourPartXi₄_of_mem_fourPartGamma₂ pos_M pos_N i.2⟩, (pos_M i.1).2⟩
    | Sum.inr (Sum.inr i) =>
        ⟨⟨(pos_M i.1).1, ((mem_fourPartGamma₃_iff pos_M pos_N i.1).mp i.2).1⟩, (pos_M i.1).2⟩
  inj' a b h := by
    have hval := congrArg (fun x : Σ k : ↥(fourPartXi₄ pos_M pos_N), V_Q k.1 ↦
      (⟨x.1.1, x.2⟩ : Σ k : S_Q, V_Q k)) h
    rcases a with j₁ | i₁ | i₁ <;> rcases b with j₂ | i₂ | i₂ <;> dsimp only at hval
    exacts [congrArg Sum.inl (Subtype.ext
        (congrArg (fun p : insertTargetInQ pos_M pos_N ↦ p.1) (targetQVert_injective hval))),
      ((targetQVert ⟨j₁.1, _⟩).2 i₂.1 hval).elim, ((targetQVert ⟨j₁.1, _⟩).2 i₂.1 hval).elim,
      ((targetQVert ⟨j₂.1, _⟩).2 i₁.1 hval.symm).elim,
      congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (pos_M.injective hval)),
      ((mem_inactiveTargetM_iff pos_M pos_N i₂.1).mp ((mem_fourPartGamma₃_iff pos_M pos_N
        i₂.1).mp i₂.2).2 (pos_M.injective hval ▸
        (mem_fourPartGamma₂_iff pos_M pos_N i₁.1).mp i₁.2)).elim,
      ((targetQVert ⟨j₂.1, _⟩).2 i₁.1 hval.symm).elim,
      ((mem_inactiveTargetM_iff pos_M pos_N i₁.1).mp ((mem_fourPartGamma₃_iff pos_M pos_N
        i₁.1).mp i₁.2).2 ((pos_M.injective hval).symm ▸
        (mem_fourPartGamma₂_iff pos_M pos_N i₂.1).mp i₂.2)).elim,
      congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (pos_M.injective hval))]

private lemma part₀_isEmpty : IsEmpty {s : NestedIdx pos_M pos_N //
    fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 0} := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩; rw [fourPartQCls_eq_zero_iff] at hs
  rcases s with j | i | i <;> simp only [nestedPos_inl, nestedPos_inr_inl, nestedPos_inr_inr,
    mem_fourPartXi₁_iff] at hs
  exacts [hs.2 ⟨j.1, _, pos_N_targetQVert j, rfl⟩, hs.1 ⟨i.1, rfl⟩, hs.1 ⟨i.1, rfl⟩]

private lemma part₁_ne_inr_inl {i : activeTargetM pos_M pos_N}
    (h : fourPartQCls pos_M pos_N (nestedPos pos_M pos_N (Sum.inr (Sum.inl i))).1 = 1) : False :=
  ((mem_fourPartXi₂_iff pos_M pos_N _).mp ((fourPartQCls_eq_one_iff pos_M pos_N _).mp
    (by simpa [nestedPos_inr_inl] using h))).1 ⟨i.1, rfl⟩

private lemma part₁_ne_inr_inr {i : inactiveTargetM pos_M pos_N}
    (h : fourPartQCls pos_M pos_N (nestedPos pos_M pos_N (Sum.inr (Sum.inr i))).1 = 1) : False :=
  ((mem_fourPartXi₂_iff pos_M pos_N _).mp ((fourPartQCls_eq_one_iff pos_M pos_N _).mp
    (by simpa [nestedPos_inr_inr] using h))).1 ⟨i.1, rfl⟩

private lemma part₂_ne_inl {j : insertTargetInQ pos_M pos_N}
    (h : fourPartQCls pos_M pos_N (nestedPos pos_M pos_N (Sum.inl j)).1 = 2) : False :=
  ((mem_fourPartXi₃_iff pos_M pos_N _).mp ((fourPartQCls_eq_two_iff pos_M pos_N _).mp
    (by simpa [nestedPos_inl] using h))).2.1 ⟨j.1, targetQVert j, pos_N_targetQVert j, rfl⟩

private lemma part₂_ne_inr_inl {i : activeTargetM pos_M pos_N}
    (h : fourPartQCls pos_M pos_N (nestedPos pos_M pos_N (Sum.inr (Sum.inl i))).1 = 2) : False :=
  let ⟨j, w, hj⟩ := (mem_activeTargetM_iff pos_M pos_N i.1).mp i.2
  ((mem_fourPartXi₃_iff pos_M pos_N _).mp ((fourPartQCls_eq_two_iff pos_M pos_N _).mp
    (by simpa [nestedPos_inr_inl] using h))).2.2 ⟨i.1, w, j, rfl, hj⟩

private noncomputable def part₁IdxEquiv :
    {s : NestedIdx pos_M pos_N // fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 1} ≃
      ↥(fourPartLambda₁ pos_M pos_N) where
  toFun := fun
    | ⟨Sum.inl j, hs⟩ => ⟨j.1, (mem_fourPartLambda₁_iff pos_M pos_N j.1).mpr ⟨targetQVert j,
        pos_N_targetQVert j, by simpa [nestedPos_inl] using
          (fourPartQCls_eq_one_iff pos_M pos_N _).mp hs⟩⟩
    | ⟨Sum.inr (Sum.inl _), hs⟩ => (part₁_ne_inr_inl pos_M pos_N hs).elim
    | ⟨Sum.inr (Sum.inr _), hs⟩ => (part₁_ne_inr_inr pos_M pos_N hs).elim
  invFun j := ⟨Sum.inl ⟨j.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j.2⟩,
    (fourPartQCls_eq_one_iff pos_M pos_N _).mpr
      (by rw [nestedPos_inl]; exact targetQVert_fst_mem_fourPartXi₂ pos_M pos_N j)⟩
  left_inv := fun ⟨s, hs⟩ ↦ by rcases s with _ | _ | _; exacts
    [rfl, (part₁_ne_inr_inl pos_M pos_N hs).elim, (part₁_ne_inr_inr pos_M pos_N hs).elim]
  right_inv _ := rfl

private noncomputable def part₂IdxEquiv :
    {s : NestedIdx pos_M pos_N // fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 2} ≃
      ↥(fourPartGamma₁ pos_M pos_N) where
  toFun := fun
    | ⟨Sum.inr (Sum.inr i), hs⟩ => ⟨i.1, (mem_fourPartGamma₁_iff pos_M pos_N i.1).mpr
        (by simpa [nestedPos_inr_inr] using (fourPartQCls_eq_two_iff pos_M pos_N _).mp hs)⟩
    | ⟨Sum.inl _, hs⟩ => (part₂_ne_inl pos_M pos_N hs).elim
    | ⟨Sum.inr (Sum.inl _), hs⟩ => (part₂_ne_inr_inl pos_M pos_N hs).elim
  invFun i := ⟨Sum.inr (Sum.inr ⟨i.1, mem_inactiveTargetM_of_mem_fourPartGamma₁ pos_M pos_N i.2⟩),
    (fourPartQCls_eq_two_iff pos_M pos_N _).mpr
      (by rw [nestedPos_inr_inr]; exact (mem_fourPartGamma₁_iff pos_M pos_N i.1).mp i.2)⟩
  left_inv := fun ⟨s, hs⟩ ↦ by rcases s with _ | _ | _; exacts
    [(part₂_ne_inl pos_M pos_N hs).elim, (part₂_ne_inr_inl pos_M pos_N hs).elim, rfl]
  right_inv _ := rfl

private noncomputable def part₃IdxEquiv :
    {s : NestedIdx pos_M pos_N // fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 3} ≃
      FourPartInnerIdx pos_M pos_N where
  toFun := fun
    | ⟨Sum.inl j, hs⟩ => Sum.inl ⟨j.1, (mem_fourPartLambda₂_iff pos_M pos_N j.1).mpr ⟨targetQVert j,
        pos_N_targetQVert j, by simpa [nestedPos_inl] using
          (fourPartQCls_eq_three_iff pos_M pos_N _).mp hs⟩⟩
    | ⟨Sum.inr (Sum.inl i), _⟩ =>
        Sum.inr (Sum.inl ⟨i.1, mem_fourPartGamma₂_of_mem_activeTargetM pos_M pos_N i.2⟩)
    | ⟨Sum.inr (Sum.inr i), hs⟩ => Sum.inr (Sum.inr ⟨i.1, (mem_fourPartGamma₃_iff pos_M pos_N
        i.1).mpr ⟨by simpa [nestedPos_inr_inr] using
          (fourPartQCls_eq_three_iff pos_M pos_N _).mp hs, i.2⟩⟩)
  invFun := fun
    | Sum.inl j => ⟨Sum.inl ⟨j.1, mem_insertTargetInQ_of_mem_fourPartLambda₂ pos_M pos_N j.2⟩,
        (fourPartQCls_eq_three_iff pos_M pos_N _).mpr
          (by rw [nestedPos_inl]; exact targetQVert_fst_mem_fourPartXi₄ pos_M pos_N j)⟩
    | Sum.inr (Sum.inl i) =>
        ⟨Sum.inr (Sum.inl ⟨i.1, mem_activeTargetM_of_mem_fourPartGamma₂ pos_M pos_N i.2⟩),
          (fourPartQCls_eq_three_iff pos_M pos_N _).mpr (by
            rw [nestedPos_inr_inl]; exact mem_fourPartXi₄_of_mem_fourPartGamma₂ pos_M pos_N i.2)⟩
    | Sum.inr (Sum.inr i) =>
        ⟨Sum.inr (Sum.inr ⟨i.1, ((mem_fourPartGamma₃_iff pos_M pos_N i.1).mp i.2).2⟩),
          (fourPartQCls_eq_three_iff pos_M pos_N _).mpr
            (by rw [nestedPos_inr_inr]; exact ((mem_fourPartGamma₃_iff pos_M pos_N i.1).mp i.2).1)⟩
  left_inv := fun ⟨s, _⟩ ↦ by rcases s with _ | _ | _ <;> rfl
  right_inv := fun s ↦ by rcases s with _ | _ | _ <;> rfl

/-- Coarsened inner index type `(Λ₁ ∪ Λ₂) ⊕ Γ₂ ⊕ (Γ₁ ∪ Γ₃)`. -/
abbrev Remark32InnerIdx [DecidableEq S_M] [DecidableEq S_N] : Type _ :=
  ↥(fourPartLambda₁ pos_M pos_N ∪ fourPartLambda₂ pos_M pos_N) ⊕
    ↥(fourPartGamma₂ pos_M pos_N) ⊕ ↥(fourPartGamma₁ pos_M pos_N ∪ fourPartGamma₃ pos_M pos_N)

private noncomputable def remark32IdxEquiv [DecidableEq S_M] [DecidableEq S_N] :
    NestedIdx pos_M pos_N ≃ Remark32InnerIdx pos_M pos_N where
  toFun := fun
    | Sum.inl j => Sum.inl ⟨j.1, by rw [fourPartLambda₁_union_two]; exact j.2⟩
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl ⟨i.1, i.2⟩)
    | Sum.inr (Sum.inr i) =>
        Sum.inr (Sum.inr ⟨i.1, by rw [fourPartGamma₁_union_three]; exact i.2⟩)
  invFun := fun
    | Sum.inl j => Sum.inl ⟨j.1, by rw [← fourPartLambda₁_union_two]; exact j.2⟩
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl ⟨i.1, i.2⟩)
    | Sum.inr (Sum.inr i) =>
        Sum.inr (Sum.inr ⟨i.1, by rw [← fourPartGamma₁_union_three]; exact i.2⟩)
  left_inv := fun | Sum.inl _ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl
  right_inv := fun | Sum.inl _ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl

private noncomputable def remark32XiEquiv [DecidableEq S_Q] :
    ↥(activeIdx (nestedPos pos_M pos_N)) ≃
      ↥(fourPartXi₂ pos_M pos_N ∪ fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N) where
  toFun k := ⟨k.1, by rw [fourPartXi₂_union_three_union_four]; exact k.2⟩
  invFun k := ⟨k.1, by rw [← fourPartXi₂_union_three_union_four]; exact k.2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Coarsened embedding `(Λ₁ ∪ Λ₂) ⊕ Γ₂ ⊕ (Γ₁ ∪ Γ₃) ↪ V((Q)_{Ξ₂ ∪ Ξ₃ ∪ Ξ₄})`. -/
noncomputable def remark32Pos [DecidableEq S_Q] [DecidableEq S_M] [DecidableEq S_N] :
    Remark32InnerIdx pos_M pos_N ↪
      Σ k : ↥(fourPartXi₂ pos_M pos_N ∪ fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N),
        V_Q k.1 :=
  (remark32IdxEquiv pos_M pos_N).symm.toEmbedding.trans ((activePos (nestedPos pos_M pos_N)).trans
    (Equiv.sigmaCongr (remark32XiEquiv pos_M pos_N) (β₂ := fun k ↦ V_Q k.1)
      fun _ ↦ Equiv.refl _).toEmbedding)

end FourPartIndices

section FourPartDecompAndIso

variable {S_Q S_M : Type*} {S_N : Type u} [Fintype S_Q] [Fintype S_M] [Fintype S_N]
  {V_Q : S_Q → Type*} {V_M : S_M → Type u} {W_N : S_N → Type u}
  (Q_fam : ∀ k : S_Q, SymMat (V_Q k))
  (M_fam : ∀ i : S_M, SymMat (V_M i))
  (N_fam : ∀ j : S_N, SymMat (W_N j))
  (pos_M : S_M ↪ Σ k : S_Q, V_Q k)
  (pos_N : S_N ↪ MultiInsertVert (Σ k : S_Q, V_Q k) V_M pos_M)

/-- Dependent vertex family `(N)_{Λ_out} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ_out}` parameterized
by exterior subsets `Λ_out ⊆ S_N` and `Γ_out ⊆ S_M`. -/
noncomputable abbrev insertedVertFamily (Λ_out : Finset S_N) (Γ_out : Finset S_M) :
    ↥Λ_out ⊕ ↥(fourPartGamma₂ pos_M pos_N) ⊕ ↥Γ_out → Type u
  | Sum.inl j => W_N j.1
  | Sum.inr (Sum.inl i) =>
      MultiInsertVert (V_M i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1)
  | Sum.inr (Sum.inr i) => V_M i.1

/-- `Fintype` instance on `insertedVertFamily`. -/
noncomputable instance instFintypeInsertedVertFamily
    [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (Λ_out : Finset S_N) (Γ_out : Finset S_M)
    (s : ↥Λ_out ⊕ ↥(fourPartGamma₂ pos_M pos_N) ⊕ ↥Γ_out) :
    Fintype (insertedVertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N Λ_out Γ_out s) := by
  classical cases s with | inl _ => infer_instance | inr s => cases s <;> infer_instance

/-- Dependent matrix family `(N)_{Λ_out} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ_out}` parameterized
by exterior subsets `Λ_out ⊆ S_N` and `Γ_out ⊆ S_M`. -/
noncomputable abbrev insertedMatFamily [∀ j, Fintype (W_N j)]
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1))
    (Λ_out : Finset S_N) (Γ_out : Finset S_M) :
    ∀ s : ↥Λ_out ⊕ ↥(fourPartGamma₂ pos_M pos_N) ⊕ ↥Γ_out,
      SymMat (insertedVertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N Λ_out Γ_out s)
  | Sum.inl j => N_fam j.1
  | Sum.inr (Sum.inl i) =>
      (M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
        (fiberMVertPos pos_M pos_N i.1)
        (κ ⟨i.1, mem_activeTargetM_of_mem_fourPartGamma₂ pos_M pos_N i.2⟩)
  | Sum.inr (Sum.inr i) => M_fam i.1

/-- Dependent vertex family for `(N)_{Λ₂} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ₃}`. -/
noncomputable abbrev fourPartXi₄VertFamily : FourPartInnerIdx pos_M pos_N → Type u :=
  insertedVertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N
    (fourPartLambda₂ pos_M pos_N) (fourPartGamma₃ pos_M pos_N)

/-- Dependent matrix family `(N)_{Λ₂} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ₃}` inserted into
`(Q)_{Ξ₄}`. -/
noncomputable abbrev fourPartXi₄MatFamily [∀ j, Fintype (W_N j)]
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1)) :
    ∀ s : FourPartInnerIdx pos_M pos_N,
      SymMat (fourPartXi₄VertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N s) :=
  insertedMatFamily M_fam N_fam pos_M pos_N κ
    (fourPartLambda₂ pos_M pos_N) (fourPartGamma₃ pos_M pos_N)

private def liftXi₂U
    (u : {v : Σ k : ↥(fourPartXi₂ pos_M pos_N), V_Q k.1 //
      ∀ t : fourPartLambda₁ pos_M pos_N, v ≠ fourPartLambda₁Pos pos_M pos_N t}) :
    {z : MultiInsertVert (Σ k : S_Q, V_Q k) V_M pos_M // ∀ t : S_N, z ≠ pos_N t} :=
  ⟨Sum.inr ⟨⟨u.1.1.1, u.1.2⟩, fun i hi ↦
      ((mem_fourPartXi₂_iff pos_M pos_N u.1.1.1).mp u.1.1.2).1 ⟨i, congrArg Sigma.fst hi.symm⟩⟩,
    fun t ht ↦ by
      have ht1 : t ∈ fourPartLambda₁ pos_M pos_N :=
        (mem_fourPartLambda₁_iff pos_M pos_N t).mpr ⟨⟨⟨u.1.1.1, u.1.2⟩, _⟩, ht.symm, u.1.1.2⟩
      have hqt := congrArg Subtype.val (Sum.inr.inj ((pos_N_targetQVert ⟨t,
        mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N ht1⟩).symm.trans ht.symm))
      exact u.2 ⟨t, ht1⟩ (Sigma.ext (Subtype.ext (congrArg Sigma.fst hqt.symm))
        (Sigma.ext_iff.mp hqt.symm).2)⟩

/-- Restricted decomposing map on `(Q)_{Ξ₂}` for inserting `(N)_{Λ₁}`. -/
noncomputable def fourPartLambda₁Decomp [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MultiDecompMap (SymMat.sigmaSum fun k : fourPartXi₂ pos_M pos_N ↦ Q_fam k.1)
      (fun j : fourPartLambda₁ pos_M pos_N ↦ W_N j.1) (fourPartLambda₁Pos pos_M pos_N) where
  splitExt j u w := ι.splitExt j.1 (liftXi₂U pos_M pos_N u) w
  sum_splitExt j u := (ι.sum_splitExt j.1 (liftXi₂U pos_M pos_N u)).trans (by
    rw [pos_N_targetQVert ⟨j.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j.2⟩,
      liftXi₂U, SymMat.insertMulti_mat_inr_inr]
    exact (sigma_pred_mat_sub Q_fam (fourPartLambda₁Pos pos_M pos_N j) u.1).symm)
  splitCross j₁ j₂ w₁ w₂ := ι.splitCross j₁.1 j₂.1 w₁ w₂
  symm_splitCross j₁ j₂ w₁ w₂ := ι.symm_splitCross j₁.1 j₂.1 w₁ w₂
  sum_splitCross j₁ j₂ := (ι.sum_splitCross j₁.1 j₂.1).trans (by
    rw [pos_N_targetQVert ⟨j₁.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j₁.2⟩,
      pos_N_targetQVert ⟨j₂.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j₂.2⟩,
      SymMat.insertMulti_mat_inr_inr]
    exact (sigma_pred_mat_sub Q_fam
      (fourPartLambda₁Pos pos_M pos_N j₁) (fourPartLambda₁Pos pos_M pos_N j₂)).symm)

private def liftXi₃U
    (u : {v : Σ k : ↥(fourPartXi₃ pos_M pos_N), V_Q k.1 //
      ∀ t : fourPartGamma₁ pos_M pos_N, v ≠ fourPartGamma₁Pos pos_M pos_N t}) :
    {v : Σ k : S_Q, V_Q k // ∀ t : S_M, v ≠ pos_M t} :=
  ⟨⟨u.1.1.1, u.1.2⟩, fun t ht ↦ u.2 ⟨t, (mem_fourPartGamma₁_iff pos_M pos_N t).mpr
    (congrArg Sigma.fst ht ▸ u.1.1.2)⟩
    (Sigma.ext (Subtype.ext (congrArg Sigma.fst ht)) (Sigma.ext_iff.mp ht).2)⟩

/-- Restricted decomposing map on `(Q)_{Ξ₃}` for inserting `(M)_{Γ₁}`. -/
noncomputable def fourPartGamma₁Decomp [∀ i, Fintype (V_M i)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M) :
    MultiDecompMap (SymMat.sigmaSum fun k : fourPartXi₃ pos_M pos_N ↦ Q_fam k.1)
      (fun i : fourPartGamma₁ pos_M pos_N ↦ V_M i.1) (fourPartGamma₁Pos pos_M pos_N) where
  splitExt i u w := τ.splitExt i.1 (liftXi₃U pos_M pos_N u) w
  sum_splitExt i u := (τ.sum_splitExt i.1 _).trans
    (sigma_pred_mat_sub Q_fam (fourPartGamma₁Pos pos_M pos_N i) u.1).symm
  splitCross i₁ i₂ w₁ w₂ := τ.splitCross i₁.1 i₂.1 w₁ w₂
  symm_splitCross i₁ i₂ w₁ w₂ := τ.symm_splitCross i₁.1 i₂.1 w₁ w₂
  sum_splitCross i₁ i₂ := (τ.sum_splitCross i₁.1 i₂.1).trans
    (sigma_pred_mat_sub Q_fam
      (fourPartGamma₁Pos pos_M pos_N i₁) (fourPartGamma₁Pos pos_M pos_N i₂)).symm

private noncomputable def xiSigmaIso {a : Fin 4} (ξ : Finset S_Q)
    (hiff : ∀ k : S_Q, fourPartQCls pos_M pos_N k = a ↔ k ∈ ξ) :
    MatrixIso
      (SymMat.sigmaSum fun k : {k : S_Q // fourPartQCls pos_M pos_N k = a} ↦ Q_fam k.1)
      (SymMat.sigmaSum fun k : ↥ξ ↦ Q_fam k.1) where
  toEquiv :=
    { toFun := fun ⟨k, v⟩ ↦ ⟨⟨k.1, (hiff k.1).mp k.2⟩, v⟩
      invFun := fun ⟨k, v⟩ ↦ ⟨⟨k.1, (hiff k.1).mpr k.2⟩, v⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  map_mat _ _ := by rw [sigma_pred_mat_sub Q_fam, sigma_pred_mat_sub Q_fam]; rfl

private abbrev InnerKappa [∀ j, Fintype (W_N j)] :=
  ∀ i : activeTargetM pos_M pos_N,
    MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
      (fiberMVertPos pos_M pos_N i.1)

private noncomputable def part₁BlockIso [∀ j, Fintype (W_N j)]
    (κ : InnerKappa M_fam pos_M pos_N) :
    ∀ s : {s : NestedIdx pos_M pos_N //
      fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 1},
    MatrixIso (nestedMatFamily M_fam N_fam pos_M pos_N κ s.1)
      (N_fam (part₁IdxEquiv pos_M pos_N s).1)
  | ⟨Sum.inl _, _⟩ => MatrixIso.refl _
  | ⟨Sum.inr (Sum.inl _), hs⟩ => (part₁_ne_inr_inl pos_M pos_N hs).elim
  | ⟨Sum.inr (Sum.inr _), hs⟩ => (part₁_ne_inr_inr pos_M pos_N hs).elim

private noncomputable def part₂BlockIso [∀ j, Fintype (W_N j)]
    (κ : InnerKappa M_fam pos_M pos_N) :
    ∀ s : {s : NestedIdx pos_M pos_N //
      fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 2},
    MatrixIso (nestedMatFamily M_fam N_fam pos_M pos_N κ s.1)
      (M_fam (part₂IdxEquiv pos_M pos_N s).1)
  | ⟨Sum.inr (Sum.inr _), _⟩ => MatrixIso.refl _
  | ⟨Sum.inl _, hs⟩ => (part₂_ne_inl pos_M pos_N hs).elim
  | ⟨Sum.inr (Sum.inl _), hs⟩ => (part₂_ne_inr_inl pos_M pos_N hs).elim

private noncomputable def part₃BlockIso [∀ j, Fintype (W_N j)]
    (κ : InnerKappa M_fam pos_M pos_N) (s : {s : NestedIdx pos_M pos_N //
      fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 3}) :
    MatrixIso (nestedMatFamily M_fam N_fam pos_M pos_N κ s.1)
      (fourPartXi₄MatFamily M_fam N_fam pos_M pos_N κ (part₃IdxEquiv pos_M pos_N s)) := by
  rcases s with ⟨_ | _ | _, _⟩ <;> exact MatrixIso.refl _

private lemma hpos₁_spec (s : {s : NestedIdx pos_M pos_N //
    fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 1}) :
    (xiSigmaIso Q_fam pos_M pos_N (fourPartXi₂ pos_M pos_N)
        (fourPartQCls_eq_one_iff pos_M pos_N)).toEquiv
        (partSigmaPos (fourPartQCls pos_M pos_N) (nestedPos pos_M pos_N) 1 s) =
      fourPartLambda₁Pos pos_M pos_N (part₁IdxEquiv pos_M pos_N s) := by
  rcases s with ⟨_ | _ | _, hs⟩; exacts [rfl,
    (part₁_ne_inr_inl pos_M pos_N hs).elim, (part₁_ne_inr_inr pos_M pos_N hs).elim]

private lemma hpos₂_spec (s : {s : NestedIdx pos_M pos_N //
    fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 2}) :
    (xiSigmaIso Q_fam pos_M pos_N (fourPartXi₃ pos_M pos_N)
        (fourPartQCls_eq_two_iff pos_M pos_N)).toEquiv
        (partSigmaPos (fourPartQCls pos_M pos_N) (nestedPos pos_M pos_N) 2 s) =
      fourPartGamma₁Pos pos_M pos_N (part₂IdxEquiv pos_M pos_N s) := by
  rcases s with ⟨_ | _ | _, hs⟩; exacts [(part₂_ne_inl pos_M pos_N hs).elim,
    (part₂_ne_inr_inl pos_M pos_N hs).elim, rfl]

private lemma hpos₃_spec (s : {s : NestedIdx pos_M pos_N //
    fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 3}) :
    (xiSigmaIso Q_fam pos_M pos_N (fourPartXi₄ pos_M pos_N)
        (fourPartQCls_eq_three_iff pos_M pos_N)).toEquiv
        (partSigmaPos (fourPartQCls pos_M pos_N) (nestedPos pos_M pos_N) 3 s) =
      fourPartXi₄Pos pos_M pos_N (part₃IdxEquiv pos_M pos_N s) := by
  rcases s with ⟨_ | _ | _, _⟩ <;> exact Sigma.ext (Subtype.ext rfl) (heq_of_eq rfl)

/-- Restricted decomposing map on `(Q)_{Ξ₄}` for inserting
`(N)_{Λ₂} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ₃}`. -/
noncomputable def fourPartXi₄Decomp [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MultiDecompMap (SymMat.sigmaSum fun k : fourPartXi₄ pos_M pos_N ↦ Q_fam k.1)
      (fourPartXi₄VertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N)
      (fourPartXi₄Pos pos_M pos_N) :=
  (partSigmaDecomp Q_fam (fourPartQCls pos_M pos_N)
      (prop35OuterDecomp W_N (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι) 3).equivOfIso
    (xiSigmaIso Q_fam pos_M pos_N (fourPartXi₄ pos_M pos_N) (fourPartQCls_eq_three_iff pos_M pos_N))
    (part₃IdxEquiv pos_M pos_N)
    (fun s ↦ (part₃BlockIso M_fam N_fam pos_M pos_N
      (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι) s).toEquiv)
    (hpos₃_spec Q_fam pos_M pos_N)

private lemma nestedVert_symm_part₁ [∀ j, Fintype (W_N j)]
    (κ : InnerKappa M_fam pos_M pos_N) (j : fourPartLambda₁ pos_M pos_N) (w : W_N j.1)
    (h : W_N j.1 = W_N (part₁IdxEquiv pos_M pos_N ((part₁IdxEquiv pos_M pos_N).symm j)).1) :
    (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl
      ⟨((part₁IdxEquiv pos_M pos_N).symm j).1, (part₁BlockIso M_fam N_fam pos_M pos_N κ
        ((part₁IdxEquiv pos_M pos_N).symm j)).toEquiv.symm (cast h w)⟩) = Sum.inl ⟨j.1, w⟩ := by
  change (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨Sum.inl
    ⟨j.1, mem_insertTargetInQ_of_mem_fourPartLambda₁ pos_M pos_N j.2⟩,
    (MatrixIso.refl (N_fam j.1)).toEquiv.symm (cast rfl w)⟩) = _
  simp [nestedVertEquiv_symm_inl_inl]

private lemma nestedVert_symm_part₂ [∀ j, Fintype (W_N j)]
    (κ : InnerKappa M_fam pos_M pos_N) (i : fourPartGamma₁ pos_M pos_N) (w : V_M i.1)
    (h : V_M i.1 = V_M (part₂IdxEquiv pos_M pos_N ((part₂IdxEquiv pos_M pos_N).symm i)).1) :
    (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl
      ⟨((part₂IdxEquiv pos_M pos_N).symm i).1, (part₂BlockIso M_fam N_fam pos_M pos_N κ
        ((part₂IdxEquiv pos_M pos_N).symm i)).toEquiv.symm (cast h w)⟩) = Sum.inr
        (liftInactiveM ⟨i.1, mem_inactiveTargetM_of_mem_fourPartGamma₁ pos_M pos_N i.2⟩ w) := by
  change (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨Sum.inr (Sum.inr
    ⟨i.1, mem_inactiveTargetM_of_mem_fourPartGamma₁ pos_M pos_N i.2⟩),
    (MatrixIso.refl (M_fam i.1)).toEquiv.symm (cast rfl w)⟩) = _
  simp [nestedVertEquiv_symm_inl_inr_inr]

private lemma partSigma_outer_splitExt [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) (b : Fin 4)
    s u z : (partSigmaDecomp Q_fam (fourPartQCls pos_M pos_N) (prop35OuterDecomp W_N
      (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι) b).splitExt s u z =
      (((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
        ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s.1, z⟩))
        ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inr ⟨⟨u.1.1.1, u.1.2⟩, fun t ht ↦
          if h : fourPartQCls pos_M pos_N (nestedPos pos_M pos_N t).1 = b then
            u.2 ⟨t, h⟩ (Sigma.ext (Subtype.ext (congrArg Sigma.fst ht)) (Sigma.ext_iff.mp ht).2)
          else h ((congrArg (fourPartQCls pos_M pos_N ∘ Sigma.fst) ht).symm.trans u.1.1.2)⟩)) :=
  rfl

private lemma partSigma_outer_splitCross_ne [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N)
    (b : Fin 4) {s₁ s₂ : {s : NestedIdx pos_M pos_N //
      fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = b}} (hne : s₁.1 ≠ s₂.1) z₁ z₂ :
    (partSigmaDecomp Q_fam (fourPartQCls pos_M pos_N) (prop35OuterDecomp W_N
      (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι) b).splitCross s₁ s₂ z₁ z₂ =
      (((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι).mat
        ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s₁.1, z₁⟩))
        ((nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨s₂.1, z₂⟩)) := by
  classical exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne :
    (if s₁.1 = s₂.1 then (0 : ℕ) else _) = _)

private lemma fiberDecomp_splitExt {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (M_f : ∀ i : I₀, SymMat (V i)) {W : S → Type*} [∀ s, Fintype (W s)] (pos : S ↪ Σ i : I₀, V i)
    (ι : MultiDecompMap (SymMat.sigmaSum M_f) W pos) (i : I₀) s u w :
    (fiberDecomp M_f pos ι i).splitExt s u w = ι.splitExt s.1 ⟨⟨i, u.1⟩, fun t h ↦ u.2
      ⟨t, (mem_fiberS_iff pos i t).mpr (congrArg Sigma.fst h).symm⟩ (eq_of_heq (Sigma.ext_iff.mp
        (h.trans (fiberPos_spec pos i ⟨t, _⟩).symm)).2)⟩ w := rfl

private lemma fiberDecomp_splitCross {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (M_f : ∀ i : I₀, SymMat (V i)) {W : S → Type*} [∀ s, Fintype (W s)] (pos : S ↪ Σ i : I₀, V i)
    (ι : MultiDecompMap (SymMat.sigmaSum M_f) W pos) (i : I₀) s₁ s₂ w₁ w₂ :
    (fiberDecomp M_f pos ι i).splitCross s₁ s₂ w₁ w₂ = ι.splitCross s₁.1 s₂.1 w₁ w₂ := rfl

omit [Fintype S_Q] in
private lemma prop35InnerDecomp_splitExt [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M) (ι : MultiDecompMap
      ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) i j wM wN :
    (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι i).splitExt j wM wN =
      ι.splitExt j.1 (liftInnerM i.1 wM) wN := rfl

omit [Fintype S_Q] in
private lemma prop35InnerDecomp_splitCross [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M) (ι : MultiDecompMap
      ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) i j₁ j₂ w₁ w₂ :
    (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι i).splitCross j₁ j₂ w₁ w₂ =
      ι.splitCross j₁.1 j₂.1 w₁ w₂ := rfl

private lemma fourPartLambda₁Decomp_eq [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    ((partSigmaDecomp Q_fam (fourPartQCls pos_M pos_N) (prop35OuterDecomp W_N
        (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι) 1).equivOfIso
      (xiSigmaIso Q_fam pos_M pos_N (fourPartXi₂ pos_M pos_N) (fourPartQCls_eq_one_iff pos_M pos_N))
      (part₁IdxEquiv pos_M pos_N) (fun s ↦ (part₁BlockIso M_fam N_fam pos_M pos_N
        (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι) s).toEquiv)
      (hpos₁_spec Q_fam pos_M pos_N)) = fourPartLambda₁Decomp Q_fam M_fam pos_M pos_N τ ι := by
  classical ext j
  · rename_i u w; rcases u with ⟨⟨⟨k, hk⟩, v⟩, hu⟩
    rw [equivOfIso_splitExt, partSigma_outer_splitExt, nestedVert_symm_part₁,
      nestedVertEquiv_symm_inr, SymMat.insertMulti_mat_inl_inr]
    dsimp only [fourPartLambda₁Decomp]
    exact congrArg (fun z ↦ ι.splitExt j.1 z w) (Subtype.ext (congrArg Sum.inr (Subtype.ext rfl)))
  · rename_i j₂ w₁ w₂; by_cases heq : j = j₂
    · subst heq; rw [MultiDecompMap.splitCross_self, MultiDecompMap.splitCross_self]
    · have hne : ((part₁IdxEquiv pos_M pos_N).symm j).1 ≠
          ((part₁IdxEquiv pos_M pos_N).symm j₂).1 :=
        fun e ↦ heq ((part₁IdxEquiv pos_M pos_N).symm.injective (Subtype.ext e))
      rw [equivOfIso_splitCross, partSigma_outer_splitCross_ne Q_fam M_fam N_fam pos_M pos_N τ ι 1
        hne, nestedVert_symm_part₁, nestedVert_symm_part₁]
      exact SymMat.insertMulti_mat_inl_ne _ N_fam pos_N ι (fun e ↦ heq (Subtype.ext e)) w₁ w₂

private lemma fourPartGamma₁Decomp_eq [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    ((partSigmaDecomp Q_fam (fourPartQCls pos_M pos_N) (prop35OuterDecomp W_N
        (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι) 2).equivOfIso
      (xiSigmaIso Q_fam pos_M pos_N (fourPartXi₃ pos_M pos_N) (fourPartQCls_eq_two_iff pos_M pos_N))
      (part₂IdxEquiv pos_M pos_N) (fun s ↦ (part₂BlockIso M_fam N_fam pos_M pos_N
        (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι) s).toEquiv)
      (hpos₂_spec Q_fam pos_M pos_N)) = fourPartGamma₁Decomp Q_fam pos_M pos_N τ := by
  classical ext i
  · rename_i u w; rcases u with ⟨⟨⟨k, hk⟩, v⟩, hu⟩
    rw [equivOfIso_splitExt, partSigma_outer_splitExt, nestedVert_symm_part₂,
      nestedVertEquiv_symm_inr, SymMat.insertMulti_mat_inr_inr, liftInactiveM_val,
      liftInnerU_val, SymMat.insertMulti_mat_inl_inr]
    dsimp only [fourPartGamma₁Decomp]; exact congrArg (fun z ↦ τ.splitExt i.1 z w) (Subtype.ext rfl)
  · rename_i i₂ w₁ w₂; by_cases heq : i = i₂
    · subst heq; rw [MultiDecompMap.splitCross_self, MultiDecompMap.splitCross_self]
    · have hne : ((part₂IdxEquiv pos_M pos_N).symm i).1 ≠
          ((part₂IdxEquiv pos_M pos_N).symm i₂).1 :=
        fun e ↦ heq ((part₂IdxEquiv pos_M pos_N).symm.injective (Subtype.ext e))
      have hi' : i.1 ≠ i₂.1 := fun e ↦ heq (Subtype.ext e)
      rw [equivOfIso_splitCross, partSigma_outer_splitCross_ne Q_fam M_fam N_fam pos_M pos_N τ ι 2
        hne, nestedVert_symm_part₂, nestedVert_symm_part₂, SymMat.insertMulti_mat_inr_inr,
        liftInactiveM_val, liftInactiveM_val]
      exact SymMat.insertMulti_mat_inl_ne _ M_fam pos_M τ hi' w₁ w₂

omit [Fintype S_Q] in
private lemma fiberMVertPos_eq_snd {j : fourPartLambda₃ pos_M pos_N}
    {i : fourPartGamma₂ pos_M pos_N} (h : (fourPartLambda₃Pos pos_M pos_N j).1 = i)
    (jf : j.1 ∈ insertFiberInM pos_M pos_N i.1) :
    fiberMVertPos pos_M pos_N i.1 ⟨j.1, jf⟩ = h ▸ (fourPartLambda₃Pos pos_M pos_N j).2 := by
  have hsig : (targetMPair ⟨j.1, j.2⟩ : Σ s : S_M, V_M s) =
      ⟨i.1, h ▸ (fourPartLambda₃Pos pos_M pos_N j).2⟩ :=
    Sigma.ext (congrArg Subtype.val h) (by cases h; rfl)
  rw [fiberMVertPos_apply, targetMVert_of_eq ((pos_N_targetMPair ⟨j.1, j.2⟩).trans
    (congrArg Sum.inl hsig))]

/-- Componentwise-decoupled decomposing map for inserting `(N)_{Λ₃}` into `(M)_{Γ₂}`. -/
noncomputable def fourPartLambda₃Decomp [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MultiDecompMap (SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1)
      (fun j : ↥(fourPartLambda₃ pos_M pos_N) ↦ W_N j.1) (fourPartLambda₃Pos pos_M pos_N) := by
  classical
  let κ := prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι
  let pos₃ := fourPartLambda₃Pos pos_M pos_N
  exact
    { splitExt := fun j u w ↦ if h : u.1.1 = (pos₃ j).1 then
        (κ ⟨_, mem_activeTargetM_of_mem_fourPartGamma₂ pos_M pos_N (pos₃ j).1.2⟩).splitExt
          ⟨j.1, mem_insertFiberInM_of_fourPartLambda₃Pos pos_M pos_N rfl⟩
          ⟨h ▸ u.1.2, fun t ht ↦ u.2 ⟨t.1, (mem_fourPartLambda₃_iff pos_M pos_N t.1).mpr
              ⟨_, targetMVert _ t, pos_N_targetMVert _ t⟩⟩ ((sigma_ext_mk h).trans
            ((congrArg (Sigma.mk (pos₃ j).1) (ht.trans
              (fiberMVertPos_apply pos_M pos_N _ t))).trans
              (fourPartLambda₃_sigma_eq pos_M pos_N (pos_N_targetMVert _ t)).symm))⟩ w
        else 0
      sum_splitExt := fun j u ↦ by
        dsimp only; split_ifs with h
        · refine ((κ ⟨_, (pos₃ j).1.2⟩).sum_splitExt
            ⟨j.1, mem_insertFiberInM_of_fourPartLambda₃Pos pos_M pos_N rfl⟩ _).trans ?_
          rw [fiberMVertPos_apply, targetMVert_of_eq (pos_N_targetMPair ⟨j.1, j.2⟩)]
          exact (sigmaSum_mat_eq_of_fst_eq_right
            (fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1) h).symm
        · simp only [Finset.sum_const_zero]; exact (SymMat.sigmaSum_mat_ne _ (Ne.symm h) _ _).symm
      splitCross := fun j₁ j₂ w₁ w₂ ↦ if h : (pos₃ j₁).1 = (pos₃ j₂).1 then
        (κ ⟨_, mem_activeTargetM_of_mem_fourPartGamma₂ pos_M pos_N (pos₃ j₁).1.2⟩).splitCross
          ⟨j₁.1, mem_insertFiberInM_of_fourPartLambda₃Pos pos_M pos_N rfl⟩
          ⟨j₂.1, mem_insertFiberInM_of_fourPartLambda₃Pos pos_M pos_N h.symm⟩ w₁ w₂
        else 0
      symm_splitCross := fun j₁ j₂ w₁ w₂ ↦ by
        dsimp only; split_ifs with h₁ h₂ h₂
        exacts [ι.symm_splitCross j₁.1 j₂.1 w₁ w₂, (h₂ h₁.symm).elim, (h₁ h₂.symm).elim, rfl]
      sum_splitCross := fun j₁ j₂ ↦ by
        dsimp only; split_ifs with h
        · refine ((κ ⟨_, (pos₃ j₁).1.2⟩).sum_splitCross
            ⟨j₁.1, mem_insertFiberInM_of_fourPartLambda₃Pos pos_M pos_N rfl⟩
            ⟨j₂.1, mem_insertFiberInM_of_fourPartLambda₃Pos pos_M pos_N h.symm⟩).trans ?_
          rw [fiberMVertPos_eq_snd pos_M pos_N rfl, fiberMVertPos_eq_snd pos_M pos_N h.symm]
          exact (sigmaSum_mat_eq_of_fst_eq_right
            (fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1) h.symm).symm
        · simp only [Finset.sum_const_zero]; exact (SymMat.sigmaSum_mat_ne _ h _ _).symm }

/-- Componentwise factorization of `((N)_{Λ₃} ↪ (M)_{Γ₂})` over `i ∈ Γ₂`. -/
noncomputable def fourPartGamma₂_insertMulti_iso [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MatrixIso
      ((SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1).insertMulti
        (fun j : ↥(fourPartLambda₃ pos_M pos_N) ↦ N_fam j.1)
        (fourPartLambda₃Pos pos_M pos_N)
        (fourPartLambda₃Decomp Q_fam M_fam pos_M pos_N τ ι))
      (SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦
        (M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
          (fiberMVertPos pos_M pos_N i.1)
          (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι
            ⟨i.1, mem_activeTargetM_of_mem_fourPartGamma₂ pos_M pos_N i.2⟩)) := by
  let M_Γ₂ := fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1
  let pos₃ := fourPartLambda₃Pos pos_M pos_N
  let d₃ := fourPartLambda₃Decomp Q_fam M_fam pos_M pos_N τ ι
  refine (insertMulti_sigmaSum_fibers M_Γ₂ _ pos₃ d₃).trans (sigmaSumCongrSame fun i ↦ ?_)
  let fibEq : fiberS pos₃ i ≃ insertFiberInM pos_M pos_N i.1 :=
    { toFun := fun j ↦ ⟨j.1.1, mem_insertFiberInM_of_fourPartLambda₃Pos pos_M pos_N
        ((mem_fiberS_iff pos₃ i j.1).mp j.2)⟩
      invFun := fun j ↦ ⟨⟨j.1, (mem_fourPartLambda₃_iff pos_M pos_N j.1).mpr
          ⟨i.1, targetMVert i.1 j, pos_N_targetMVert i.1 j⟩⟩, (mem_fiberS_iff pos₃ i _).mpr
        (congrArg Sigma.fst (fourPartLambda₃_sigma_eq pos_M pos_N (pos_N_targetMVert i.1 j)))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hposFib : ∀ j : fiberS pos₃ i, (MatrixIso.refl (M_Γ₂ i)).toEquiv (fiberPos pos₃ i j) =
      fiberMVertPos pos_M pos_N i.1 (fibEq j) := fun j ↦ by
    have h1 := (fiberPos_spec pos₃ i j).symm
    have hsig : targetMPair ⟨j.1.1, j.1.2⟩ = ⟨i.1, fiberPos pos₃ i j⟩ := Sigma.ext
      (congrArg (fun p : Σ s : ↥(fourPartGamma₂ pos_M pos_N), V_M s.1 ↦ p.1.1) h1)
      (Sigma.ext_iff.mp h1).2
    rw [MatrixIso.refl_toEquiv]; exact (targetMVert_of_eq
      ((pos_N_targetMPair ⟨j.1.1, j.1.2⟩).trans (congrArg Sum.inl hsig))).symm
  refine (MatrixIso.insertMultiIso (MatrixIso.refl (M_Γ₂ i)) fibEq
    (fun s ↦ MatrixIso.refl (N_fam s.1.1)) hposFib (fiberDecomp M_Γ₂ pos₃ d₃ i)).trans
    (insertMultiDecompEqIso _ ?_)
  ext j
  · rename_i u w; rw [equivOfIso_splitExt, fiberDecomp_splitExt]
    simp only [MatrixIso.refl_toEquiv, Equiv.refl_symm, cast_eq]
    dsimp only [d₃, pos₃, M_Γ₂, fourPartLambda₃Decomp]; split_ifs with heq
    · rw [prop35InnerDecomp_splitExt, prop35InnerDecomp_splitExt,
        liftInnerM_subtype_eq heq u _ rfl]; rfl
    · exact (heq ((mem_fiberS_iff pos₃ i _).mp (fibEq.symm j).2).symm).elim
  · rename_i j₂ w₁ w₂; rw [equivOfIso_splitCross, fiberDecomp_splitCross]
    simp only [MatrixIso.refl_toEquiv, Equiv.refl_symm, cast_eq]
    dsimp only [d₃, pos₃, M_Γ₂, fourPartLambda₃Decomp]; split_ifs with heq
    · rw [prop35InnerDecomp_splitCross, prop35InnerDecomp_splitCross]; rfl
    · exact (heq (((mem_fiberS_iff pos₃ i _).mp (fibEq.symm j).2).trans
        ((mem_fiberS_iff pos₃ i _).mp (fibEq.symm j₂).2).symm)).elim

private noncomputable def insertedSumIso [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N)
    (Λ_out : Finset S_N) (Γ_out : Finset S_M) : MatrixIso
      (((SymMat.sigmaSum fun j : ↥Λ_out ↦ N_fam j.1).sum
        ((SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1).insertMulti
          (fun j : ↥(fourPartLambda₃ pos_M pos_N) ↦ N_fam j.1) (fourPartLambda₃Pos pos_M pos_N)
          (fourPartLambda₃Decomp Q_fam M_fam pos_M pos_N τ ι))).sum
        (SymMat.sigmaSum fun i : ↥Γ_out ↦ M_fam i.1))
      (SymMat.sigmaSum (insertedMatFamily M_fam N_fam pos_M pos_N
        (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι) Λ_out Γ_out)) :=
  let F := insertedMatFamily M_fam N_fam pos_M pos_N
    (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι) Λ_out Γ_out
  ((MatrixIso.sumAssoc _ _ _).trans (MatrixIso.sumCongr (MatrixIso.refl _)
    (MatrixIso.sumCongr (fourPartGamma₂_insertMulti_iso Q_fam M_fam N_fam pos_M pos_N τ ι)
      (MatrixIso.refl _)))).trans ((MatrixIso.sumCongr (MatrixIso.refl _) (sigmaSumSumIso
    (fun s : ↥(fourPartGamma₂ pos_M pos_N) ⊕ ↥Γ_out ↦ F (Sum.inr s))).symm).trans
    (sigmaSumSumIso F).symm)

/-- Direct-sum equivalence `(N)_{Λ₂} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ₃}` matching the inner
block family inserted into `(Q)_{Ξ₄}`. -/
noncomputable def fourPartXi₄_insertedSum_iso [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MatrixIso
      (((SymMat.sigmaSum fun j : ↥(fourPartLambda₂ pos_M pos_N) ↦ N_fam j.1).sum
        ((SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1).insertMulti
          (fun j : ↥(fourPartLambda₃ pos_M pos_N) ↦ N_fam j.1)
          (fourPartLambda₃Pos pos_M pos_N)
          (fourPartLambda₃Decomp Q_fam M_fam pos_M pos_N τ ι))).sum
        (SymMat.sigmaSum fun i : ↥(fourPartGamma₃ pos_M pos_N) ↦ M_fam i.1))
      (SymMat.sigmaSum (fourPartXi₄MatFamily M_fam N_fam pos_M pos_N
        (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι))) :=
  insertedSumIso Q_fam M_fam N_fam pos_M pos_N τ ι _ _

/-- Four-part decomposition isomorphism for nested multi-vertex insertion into `SymMat.sigmaSum`. -/
noncomputable def prop_3_6_insertMulti_iso [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MatrixIso
      (((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι)
      ((((SymMat.sigmaSum fun k : ↥(fourPartXi₁ pos_M pos_N) ↦ Q_fam k.1).sum
        ((SymMat.sigmaSum fun k : ↥(fourPartXi₂ pos_M pos_N) ↦ Q_fam k.1).insertMulti
          (fun j : ↥(fourPartLambda₁ pos_M pos_N) ↦ N_fam j.1)
          (fourPartLambda₁Pos pos_M pos_N)
          (fourPartLambda₁Decomp Q_fam M_fam pos_M pos_N τ ι))).sum
        ((SymMat.sigmaSum fun k : ↥(fourPartXi₃ pos_M pos_N) ↦ Q_fam k.1).insertMulti
          (fun i : ↥(fourPartGamma₁ pos_M pos_N) ↦ M_fam i.1)
          (fourPartGamma₁Pos pos_M pos_N)
          (fourPartGamma₁Decomp Q_fam pos_M pos_N τ))).sum
        ((SymMat.sigmaSum fun k : ↥(fourPartXi₄ pos_M pos_N) ↦ Q_fam k.1).insertMulti
          (fourPartXi₄MatFamily M_fam N_fam pos_M pos_N
            (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι))
          (fourPartXi₄Pos pos_M pos_N)
          (fourPartXi₄Decomp Q_fam M_fam N_fam pos_M pos_N τ ι))) :=
  let κ := prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι
  let F (b : Fin 4) := (SymMat.sigmaSum fun k :
      {k : S_Q // fourPartQCls pos_M pos_N k = b} ↦ Q_fam k.1).insertMulti
    (fun s ↦ nestedMatFamily M_fam N_fam pos_M pos_N κ s.1)
    (partSigmaPos (fourPartQCls pos_M pos_N) (nestedPos pos_M pos_N) b)
    (partSigmaDecomp Q_fam (fourPartQCls pos_M pos_N)
      (prop35OuterDecomp W_N (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι) b)
  let : IsEmpty {s : NestedIdx pos_M pos_N //
      fourPartQCls pos_M pos_N (nestedPos pos_M pos_N s).1 = 0} := part₀_isEmpty pos_M pos_N
  let hb₀ := (SymMat.insertMultiEmptyIso _ _ _ _).trans
    (xiSigmaIso Q_fam pos_M pos_N _ (fourPartQCls_eq_zero_iff pos_M pos_N))
  let hb₁ := insertMultiIsoOfDecomp (fun j : ↥(fourPartLambda₁ pos_M pos_N) ↦ N_fam j.1)
    (xiSigmaIso Q_fam pos_M pos_N _ (fourPartQCls_eq_one_iff pos_M pos_N))
    (part₁IdxEquiv pos_M pos_N) (part₁BlockIso M_fam N_fam pos_M pos_N κ)
    (hpos₁_spec Q_fam pos_M pos_N) _ (fourPartLambda₁Decomp_eq Q_fam M_fam N_fam pos_M pos_N τ ι)
  let hb₂ := insertMultiIsoOfDecomp (fun i : ↥(fourPartGamma₁ pos_M pos_N) ↦ M_fam i.1)
    (xiSigmaIso Q_fam pos_M pos_N _ (fourPartQCls_eq_two_iff pos_M pos_N))
    (part₂IdxEquiv pos_M pos_N) (part₂BlockIso M_fam N_fam pos_M pos_N κ)
    (hpos₂_spec Q_fam pos_M pos_N) _ (fourPartGamma₁Decomp_eq Q_fam M_fam N_fam pos_M pos_N τ ι)
  let hb₃ := MatrixIso.insertMultiIso
    (xiSigmaIso Q_fam pos_M pos_N _ (fourPartQCls_eq_three_iff pos_M pos_N))
    (part₃IdxEquiv pos_M pos_N) (part₃BlockIso M_fam N_fam pos_M pos_N κ)
    (hpos₃_spec Q_fam pos_M pos_N) _
  ((prop_3_5_insertMulti_nested_single (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι).trans
    (sigmaSum_insertMulti_partition Q_fam (nestedMatFamily M_fam N_fam pos_M pos_N κ)
      (fourPartQCls pos_M pos_N) _)).trans
    ((sigmaSumFin4Iso F).trans
      (MatrixIso.sumCongr (MatrixIso.sumCongr (MatrixIso.sumCongr hb₀ hb₁) hb₂) hb₃))

/-! ### Coarsened two-part reduction (Remark 3.2) -/

/-- Dependent vertex family for `(N)_{Λ₁ ∪ Λ₂} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ₁ ∪ Γ₃}`. -/
noncomputable abbrev remark32VertFamily [DecidableEq S_M] [DecidableEq S_N] :
    Remark32InnerIdx pos_M pos_N → Type u :=
  insertedVertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N
    (fourPartLambda₁ pos_M pos_N ∪ fourPartLambda₂ pos_M pos_N)
    (fourPartGamma₁ pos_M pos_N ∪ fourPartGamma₃ pos_M pos_N)

/-- Dependent matrix family `(N)_{Λ₁ ∪ Λ₂} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ₁ ∪ Γ₃}` inserted
into `(Q)_{Ξ₂ ∪ Ξ₃ ∪ Ξ₄}`. -/
noncomputable abbrev remark32MatFamily [DecidableEq S_M] [DecidableEq S_N] [∀ j, Fintype (W_N j)]
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1)) :
    ∀ s : Remark32InnerIdx pos_M pos_N,
      SymMat (remark32VertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N s) :=
  insertedMatFamily M_fam N_fam pos_M pos_N κ
    (fourPartLambda₁ pos_M pos_N ∪ fourPartLambda₂ pos_M pos_N)
    (fourPartGamma₁ pos_M pos_N ∪ fourPartGamma₃ pos_M pos_N)

private noncomputable def remark32QSigmaIso [DecidableEq S_Q] :
    MatrixIso
      (SymMat.sigmaSum fun k : ↥(activeIdx (nestedPos pos_M pos_N)) ↦ Q_fam k.1)
      (SymMat.sigmaSum fun k :
        ↥(fourPartXi₂ pos_M pos_N ∪ fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N) ↦
          Q_fam k.1) where
  toEquiv := Equiv.sigmaCongr (remark32XiEquiv pos_M pos_N) (β₂ := fun k ↦ V_Q k.1)
    fun _ ↦ Equiv.refl _
  map_mat _ _ := by rw [sigma_pred_mat_sub Q_fam, sigma_pred_mat_sub Q_fam]; rfl

private noncomputable def remark32BlockIso [DecidableEq S_M] [DecidableEq S_N]
    [∀ j, Fintype (W_N j)]
    (κ : InnerKappa M_fam pos_M pos_N) (s : NestedIdx pos_M pos_N) :
    MatrixIso (nestedMatFamily M_fam N_fam pos_M pos_N κ s)
      (remark32MatFamily M_fam N_fam pos_M pos_N κ (remark32IdxEquiv pos_M pos_N s)) := by
  rcases s with _ | _ | _ <;> exact MatrixIso.refl _

private lemma remark32Decomp_hpos [DecidableEq S_Q] [DecidableEq S_M] [DecidableEq S_N]
    (s : NestedIdx pos_M pos_N) :
    (remark32QSigmaIso Q_fam pos_M pos_N).toEquiv (activePos (nestedPos pos_M pos_N) s) =
      remark32Pos pos_M pos_N (remark32IdxEquiv pos_M pos_N s) := by
  simp [remark32Pos, remark32QSigmaIso]; rfl

/-- Outer decomposing map on `(Q)_{Ξ₂ ∪ Ξ₃ ∪ Ξ₄}` for the coarsened two-part reduction. -/
noncomputable def remark32Decomp [DecidableEq S_Q] [DecidableEq S_M] [DecidableEq S_N]
    [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MultiDecompMap
      (SymMat.sigmaSum fun k :
        ↥(fourPartXi₂ pos_M pos_N ∪ fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N) ↦
          Q_fam k.1)
      (remark32VertFamily (V_M := V_M) (W_N := W_N) pos_M pos_N)
      (remark32Pos pos_M pos_N) :=
  let κ := prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι
  (activeDecomp Q_fam (nestedPos pos_M pos_N)
      (prop35OuterDecomp W_N (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι)).equivOfIso
    (remark32QSigmaIso Q_fam pos_M pos_N) (remark32IdxEquiv pos_M pos_N)
    (fun s ↦ (remark32BlockIso M_fam N_fam pos_M pos_N κ s).toEquiv)
    (remark32Decomp_hpos Q_fam pos_M pos_N)

/-- Direct-sum equivalence `(N)_{Λ₁ ∪ Λ₂} ⊕ ((N)_{Λ₃} ↪ (M)_{Γ₂}) ⊕ (M)_{Γ₁ ∪ Γ₃}` matching
the inner block family in the coarsened reduction. -/
noncomputable def remark32_insertedSum_iso [DecidableEq S_M] [DecidableEq S_N]
    [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MatrixIso
      (((SymMat.sigmaSum fun j : ↥(fourPartLambda₁ pos_M pos_N ∪ fourPartLambda₂ pos_M pos_N) ↦
          N_fam j.1).sum
        ((SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1).insertMulti
          (fun j : ↥(fourPartLambda₃ pos_M pos_N) ↦ N_fam j.1)
          (fourPartLambda₃Pos pos_M pos_N)
          (fourPartLambda₃Decomp Q_fam M_fam pos_M pos_N τ ι))).sum
        (SymMat.sigmaSum fun i : ↥(fourPartGamma₁ pos_M pos_N ∪ fourPartGamma₃ pos_M pos_N) ↦
          M_fam i.1))
      (SymMat.sigmaSum (remark32MatFamily M_fam N_fam pos_M pos_N
        (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι))) :=
  insertedSumIso Q_fam M_fam N_fam pos_M pos_N τ ι _ _

/-- Coarsened two-part matrix isomorphism with `Ξ = Ξ₂ ∪ Ξ₃ ∪ Ξ₄` and `Ξᶜ = Ξ₁`. -/
noncomputable def remark_3_2_insertMulti_iso [DecidableEq S_Q] [DecidableEq S_M] [DecidableEq S_N]
    [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    MatrixIso
      (((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι)
      (((SymMat.sigmaSum fun k :
          ↥(fourPartXi₂ pos_M pos_N ∪ fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N) ↦
            Q_fam k.1).insertMulti
        (remark32MatFamily M_fam N_fam pos_M pos_N
          (prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι))
        (remark32Pos pos_M pos_N) (remark32Decomp Q_fam M_fam N_fam pos_M pos_N τ ι)).sum
        (SymMat.sigmaSum fun k : ↥(fourPartXi₁ pos_M pos_N) ↦ Q_fam k.1)) :=
  let κ := prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι
  ((prop_3_5_insertMulti_nested_single (SymMat.sigmaSum Q_fam) M_fam N_fam pos_M τ pos_N ι).trans
    (prop_3_3_insertMulti_active_split Q_fam (nestedMatFamily M_fam N_fam pos_M pos_N _)
      (nestedPos pos_M pos_N) _)).trans
    (MatrixIso.sumCongr (MatrixIso.insertMultiIso (remark32QSigmaIso Q_fam pos_M pos_N)
        (remark32IdxEquiv pos_M pos_N) (remark32BlockIso M_fam N_fam pos_M pos_N κ)
        (remark32Decomp_hpos Q_fam pos_M pos_N) _)
      (MatrixIso.sigmaSumCongr
        { toFun := fun k ↦ ⟨k.1, (mem_fourPartXi₁_iff_notMem_activeIdx pos_M pos_N k.1).mpr k.2⟩
          invFun := fun k ↦ ⟨k.1, (mem_fourPartXi₁_iff_notMem_activeIdx pos_M pos_N k.1).mp k.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } fun _ ↦ MatrixIso.refl _))

end FourPartDecompAndIso

section FourPartAdjClass

variable {S_Q S_M : Type*} {S_N : Type u} [Fintype S_Q] [Fintype S_M] [Fintype S_N]
  {V_Q : S_Q → Type*} {V_M : S_M → Type u} {W_N : S_N → Type u}
  [∀ k, Fintype (V_Q k)] [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
  (Q_fam : ∀ k : S_Q, SymMat (V_Q k))
  (M_fam : ∀ i : S_M, SymMat (V_M i))
  (N_fam : ∀ j : S_N, SymMat (W_N j))
  (pos_M : S_M ↪ Σ k : S_Q, V_Q k)
  (pos_N : S_N ↪ MultiInsertVert (Σ k : S_Q, V_Q k) V_M pos_M)

/-- Four-part `AdjClass` decomposition identity for nested multi-vertex insertion of non-isolated
matrices (without requiring connectedness or `|S_N| ≥ |S_M|`). -/
theorem prop_3_6_eq_3_8 [DecidableEq S_Q] [∀ k, DecidableEq (V_Q k)]
    [DecidableEq S_M] [∀ i, DecidableEq (V_M i)]
    (hQ : ∀ k : S_Q, (Q_fam k).NoIsolated)
    (hM : ∀ i : S_M, (M_fam i).NoIsolated)
    (hN : ∀ j : S_N, (N_fam j).NoIsolated)
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    let κ := prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι
    let lhs := ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι
    let b₁ := SymMat.sigmaSum fun k : ↥(fourPartXi₁ pos_M pos_N) ↦ Q_fam k.1
    let b₂ := (SymMat.sigmaSum fun k : ↥(fourPartXi₂ pos_M pos_N) ↦ Q_fam k.1).insertMulti
      (fun j : ↥(fourPartLambda₁ pos_M pos_N) ↦ N_fam j.1)
      (fourPartLambda₁Pos pos_M pos_N) (fourPartLambda₁Decomp Q_fam M_fam pos_M pos_N τ ι)
    let b₃ := (SymMat.sigmaSum fun k : ↥(fourPartXi₃ pos_M pos_N) ↦ Q_fam k.1).insertMulti
      (fun i : ↥(fourPartGamma₁ pos_M pos_N) ↦ M_fam i.1)
      (fourPartGamma₁Pos pos_M pos_N) (fourPartGamma₁Decomp Q_fam pos_M pos_N τ)
    let b₄ := (SymMat.sigmaSum fun k : ↥(fourPartXi₄ pos_M pos_N) ↦ Q_fam k.1).insertMulti
      (fourPartXi₄MatFamily M_fam N_fam pos_M pos_N κ)
      (fourPartXi₄Pos pos_M pos_N) (fourPartXi₄Decomp Q_fam M_fam N_fam pos_M pos_N τ ι)
    let s₄ := SymMat.sigmaSum (fourPartXi₄MatFamily M_fam N_fam pos_M pos_N κ)
    let n₂ := SymMat.sigmaSum fun j : ↥(fourPartLambda₂ pos_M pos_N) ↦ N_fam j.1
    let g₂ := (SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1).insertMulti
      (fun j : ↥(fourPartLambda₃ pos_M pos_N) ↦ N_fam j.1)
      (fourPartLambda₃Pos pos_M pos_N) (fourPartLambda₃Decomp Q_fam M_fam pos_M pos_N τ ι)
    let m₃ := SymMat.sigmaSum fun i : ↥(fourPartGamma₃ pos_M pos_N) ↦ M_fam i.1
    let hXi4Mat : ∀ s, (fourPartXi₄MatFamily M_fam N_fam pos_M pos_N κ s).NoIsolated := fun
      | Sum.inl j => hN j.1
      | Sum.inr (Sum.inl i) => SymMat.noIsolated_insertMulti (hM i.1) (fun j ↦ hN j.1) _ _
      | Sum.inr (Sum.inr i) => hM i.1
    AdjClass.ofSymMat lhs (SymMat.noIsolated_insertMulti
        (SymMat.noIsolated_insertMulti ((SymMat.noIsolated_sigmaSum_iff Q_fam).mpr hQ) hM pos_M τ)
        hN pos_N ι) =
      AdjClass.ofSymMat b₁ ((SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1) *
      AdjClass.ofSymMat b₂ (SymMat.noIsolated_insertMulti
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1) (fun j ↦ hN j.1) _ _) *
      AdjClass.ofSymMat b₃ (SymMat.noIsolated_insertMulti
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1) (fun i ↦ hM i.1) _ _) *
      AdjClass.ofSymMat b₄ (SymMat.noIsolated_insertMulti
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1) hXi4Mat _ _) ∧
    AdjClass.ofSymMat s₄ ((SymMat.noIsolated_sigmaSum_iff _).mpr hXi4Mat) =
      AdjClass.ofSymMat n₂ ((SymMat.noIsolated_sigmaSum_iff _).mpr fun j ↦ hN j.1) *
      AdjClass.ofSymMat g₂ (SymMat.noIsolated_insertMulti
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1) (fun j ↦ hN j.1) _ _) *
      AdjClass.ofSymMat m₃ ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1) := by
  intro κ lhs b₁ b₂ b₃ b₄ s₄ n₂ g₂ m₃ hXi4Mat
  have hQ₁ : ∀ ξ : Finset S_Q, (SymMat.sigmaSum fun k : ↥ξ ↦ Q_fam k.1).NoIsolated := fun _ ↦
    (SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1
  have hb₂ : b₂.NoIsolated := SymMat.noIsolated_insertMulti (hQ₁ _) (fun j ↦ hN j.1) _ _
  have hb₃ : b₃.NoIsolated := SymMat.noIsolated_insertMulti (hQ₁ _) (fun i ↦ hM i.1) _ _
  have hN₂ : n₂.NoIsolated := (SymMat.noIsolated_sigmaSum_iff _).mpr fun j ↦ hN j.1
  have hΓ₂ : g₂.NoIsolated := SymMat.noIsolated_insertMulti
    ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1) (fun j ↦ hN j.1) _ _
  refine ⟨?_, ?_⟩
  · rw [← AdjClass.ofSymMat_sum _ _ (hQ₁ _) hb₂, ← AdjClass.ofSymMat_sum _ _
        ((SymMat.noIsolated_sum_iff _ _).mpr ⟨hQ₁ _, hb₂⟩) hb₃, ← AdjClass.ofSymMat_sum _ _
        ((SymMat.noIsolated_sum_iff _ _).mpr ⟨(SymMat.noIsolated_sum_iff _ _).mpr
          ⟨hQ₁ _, hb₂⟩, hb₃⟩) (SymMat.noIsolated_insertMulti (hQ₁ _) hXi4Mat _ _),
      AdjClass.ofSymMat_eq_iff]; exact ⟨prop_3_6_insertMulti_iso Q_fam M_fam N_fam pos_M pos_N τ ι⟩
  · rw [← AdjClass.ofSymMat_sum _ _ hN₂ hΓ₂, ← AdjClass.ofSymMat_sum _ _
        ((SymMat.noIsolated_sum_iff _ _).mpr ⟨hN₂, hΓ₂⟩)
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1), AdjClass.ofSymMat_eq_iff]
    exact ⟨(fourPartXi₄_insertedSum_iso Q_fam M_fam N_fam pos_M pos_N τ ι).symm⟩

/-- Coarsened two-part `AdjClass` identity for nested multi-vertex insertion of non-isolated
matrices. -/
theorem remark_3_2_eq [DecidableEq S_Q] [∀ k, DecidableEq (V_Q k)]
    [DecidableEq S_M] [∀ i, DecidableEq (V_M i)] [DecidableEq S_N]
    (hQ : ∀ k : S_Q, (Q_fam k).NoIsolated)
    (hM : ∀ i : S_M, (M_fam i).NoIsolated)
    (hN : ∀ j : S_N, (N_fam j).NoIsolated)
    (τ : MultiDecompMap (SymMat.sigmaSum Q_fam) V_M pos_M)
    (ι : MultiDecompMap ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ) W_N pos_N) :
    let κ := prop35InnerDecomp (SymMat.sigmaSum Q_fam) M_fam pos_M τ pos_N ι
    let lhs := ((SymMat.sigmaSum Q_fam).insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι
    let bΞ := (SymMat.sigmaSum fun k :
        ↥(fourPartXi₂ pos_M pos_N ∪ fourPartXi₃ pos_M pos_N ∪ fourPartXi₄ pos_M pos_N) ↦
          Q_fam k.1).insertMulti
      (remark32MatFamily M_fam N_fam pos_M pos_N κ)
      (remark32Pos pos_M pos_N) (remark32Decomp Q_fam M_fam N_fam pos_M pos_N τ ι)
    let b₁ := SymMat.sigmaSum fun k : ↥(fourPartXi₁ pos_M pos_N) ↦ Q_fam k.1
    let sR := SymMat.sigmaSum (remark32MatFamily M_fam N_fam pos_M pos_N κ)
    let nc := SymMat.sigmaSum fun j : ↥(fourPartLambda₁ pos_M pos_N ∪ fourPartLambda₂ pos_M pos_N) ↦
      N_fam j.1
    let g₂ := (SymMat.sigmaSum fun i : ↥(fourPartGamma₂ pos_M pos_N) ↦ M_fam i.1).insertMulti
      (fun j : ↥(fourPartLambda₃ pos_M pos_N) ↦ N_fam j.1)
      (fourPartLambda₃Pos pos_M pos_N) (fourPartLambda₃Decomp Q_fam M_fam pos_M pos_N τ ι)
    let mc := SymMat.sigmaSum fun i : ↥(fourPartGamma₁ pos_M pos_N ∪ fourPartGamma₃ pos_M pos_N) ↦
      M_fam i.1
    let hR32Mat : ∀ s, (remark32MatFamily M_fam N_fam pos_M pos_N κ s).NoIsolated := fun
      | Sum.inl j => hN j.1
      | Sum.inr (Sum.inl i) => SymMat.noIsolated_insertMulti (hM i.1) (fun j ↦ hN j.1) _ _
      | Sum.inr (Sum.inr i) => hM i.1
    AdjClass.ofSymMat lhs (SymMat.noIsolated_insertMulti
        (SymMat.noIsolated_insertMulti ((SymMat.noIsolated_sigmaSum_iff Q_fam).mpr hQ) hM pos_M τ)
        hN pos_N ι) =
      AdjClass.ofSymMat bΞ (SymMat.noIsolated_insertMulti
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1) hR32Mat _ _) *
      AdjClass.ofSymMat b₁ ((SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1) ∧
    AdjClass.ofSymMat sR ((SymMat.noIsolated_sigmaSum_iff _).mpr hR32Mat) =
      AdjClass.ofSymMat nc ((SymMat.noIsolated_sigmaSum_iff _).mpr fun j ↦ hN j.1) *
      AdjClass.ofSymMat g₂ (SymMat.noIsolated_insertMulti
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1) (fun j ↦ hN j.1) _ _) *
      AdjClass.ofSymMat mc ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1) := by
  intro κ lhs bΞ b₁ sR nc g₂ mc hR32Mat
  have hNc : nc.NoIsolated := (SymMat.noIsolated_sigmaSum_iff _).mpr fun j ↦ hN j.1
  have hΓ₂ : g₂.NoIsolated := SymMat.noIsolated_insertMulti
    ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1) (fun j ↦ hN j.1) _ _
  refine ⟨?_, ?_⟩
  · rw [← AdjClass.ofSymMat_sum _ _ (SymMat.noIsolated_insertMulti ((SymMat.noIsolated_sigmaSum_iff
        _).mpr fun k ↦ hQ k.1) hR32Mat _ _) ((SymMat.noIsolated_sigmaSum_iff _).mpr fun k ↦ hQ k.1),
      AdjClass.ofSymMat_eq_iff]
    exact ⟨remark_3_2_insertMulti_iso Q_fam M_fam N_fam pos_M pos_N τ ι⟩
  · rw [← AdjClass.ofSymMat_sum _ _ hNc hΓ₂, ← AdjClass.ofSymMat_sum _ _ ((SymMat.noIsolated_sum_iff
        _ _).mpr ⟨hNc, hΓ₂⟩) ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1),
      AdjClass.ofSymMat_eq_iff]
    exact ⟨(remark32_insertedSum_iso Q_fam M_fam N_fam pos_M pos_N τ ι).symm⟩

end FourPartAdjClass

end Papers.arxiv_2309_05009
