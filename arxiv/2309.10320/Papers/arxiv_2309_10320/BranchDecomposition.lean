module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Jana, "Inverse Formulae for
   $q$-analogues of Bipartite Distance Matrix", arXiv:2309.10320,
   https://arxiv.org/abs/2309.10320. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10320.Defs
public import Papers.arxiv_2309_10320.TreePeeling

public import Papers.arxiv_2309_10320.BranchGluing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Prefix Trees, Single-Branch Gluing, and Branch Decomposition

This module formalizes the remaining parts of Remark `remark: understanding` and the trunk
identity
$\mathfrak{L}_q(T_1) \mathbf{e}_k = {}^q\boldsymbol{\mu}_{l_k}(T_1) - q^2 \mathbf{e}_k$
from Jana (arXiv:2309.10320):

1. Intermediate prefix trees `attachBranchesPrefix` ($F_1, \dots, F_s$)
   (`attachBranchesPrefix_properties`).
2. Single-branch gluing (`attachBranch`, `attachBranchBipartition`,
   `qSignedDegVec_attachBranch_l`, `qBipartiteLaplacian_attachBranch`).
3. Branch decomposition of an arbitrary finite tree with a standard bipartition at a matching
   edge `[B.l k, B.r k]` (`exists_sBranch_decomposition`, `exists_twoBlock_branchDecomposition`).
4. Degree-1 column action (`qBipartiteLaplacian_mulVec_single_of_ncard_one`).
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix

section Helpers

private lemma qSignedDegVec_comp_iso {V W S : Type*} [CommRing S] {m n : ℕ}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (B₁ : StandardBipartition G₁ m) (B₂ : StandardBipartition G₂ n)
    (e : G₂ ≃g G₁) (σ : Fin n ≃ Fin m)
    (hl : ∀ i : Fin n, B₁.l (σ i) = e (B₂.l i)) (hr : ∀ i : Fin n, B₁.r (σ i) = e (B₂.r i))
    (q : S) (v : W) : qSignedDegVec G₁ B₁ q (e v) ∘ σ = qSignedDegVec G₂ B₂ q v := by
  have hp : n = m := by simpa using Fintype.card_congr σ
  subst hp; have hiso : B₁.reindex σ = B₂.isoMap e := by ext i <;> simp [hl i, hr i]
  rw [← qSignedDegVec_reindex, hiso, qSignedDegVec_isoMap]

private lemma qBipartiteLaplacian_submatrix_iso {V W S : Type*} [CommRing S] {m n : ℕ}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (B₁ : StandardBipartition G₁ m) (B₂ : StandardBipartition G₂ n)
    (e : G₂ ≃g G₁) (σ : Fin n ≃ Fin m)
    (hl : ∀ i : Fin n, B₁.l (σ i) = e (B₂.l i)) (hr : ∀ i : Fin n, B₁.r (σ i) = e (B₂.r i))
    (q : S) : (qBipartiteLaplacian G₁ B₁ q).submatrix σ σ = qBipartiteLaplacian G₂ B₂ q := by
  have hp : n = m := by simpa using Fintype.card_congr σ
  subst hp; have hiso : B₁.reindex σ = B₂.isoMap e := by ext i <;> simp [hl i, hr i]
  have h1 : (qBipartiteLaplacian G₁ B₁ q).submatrix σ σ =
      qBipartiteLaplacian G₁ (B₁.reindex σ) q := by rw [qBipartiteLaplacian_reindex]; rfl
  rw [h1, hiso, qBipartiteLaplacian_isoMap]

private lemma dist_eq_length_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : T.dist u v = (hT.uniquePath u v).length := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u v
  rw [← hqlen, ← hT.uniquePath_eq_of_isPath hq]

end Helpers

/-! ### 1. Prefix Trees (`F_j`) -/

section PrefixTrees

/-- The intermediate prefix tree `F_{j+1}` obtained by gluing the first `j ≤ m` branches to `T₁`
(`F_1 = T₁` for `j = 0`, `F_s = T` for `j = m`). -/
def attachBranchesPrefix {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    (T₁ : SimpleGraph V₁) (v₁ : V₁)
    (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i)
    (j : ℕ) (hj : j ≤ m) :
    SimpleGraph (V₁ ⊕ (t : Fin j) × V_br (t.castLE hj)) :=
  attachBranches T₁ v₁ (fun t ↦ T_br (t.castLE hj)) (fun t ↦ r_br (t.castLE hj))

/-- Standard bipartition on the prefix tree `attachBranchesPrefix` (`F_{j+1}`). -/
noncomputable def attachBranchesPrefixBipartition {V₁ : Type*} {p₁ m : ℕ}
    {V_br : Fin m → Type*} {p_br : Fin m → ℕ}
    {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}
    (B₁ : StandardBipartition T₁ p₁) (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (j : ℕ) (hj : j ≤ m) :
    StandardBipartition
      (attachBranchesPrefix T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩) j hj)
      (p₁ + ∑ t : Fin j, p_br (t.castLE hj)) :=
  attachBranchesBipartition B₁ (fun t : Fin j ↦ B_br (t.castLE hj)) k₁
    (fun t : Fin j ↦ hp_br (t.castLE hj))

theorem attachBranchesPrefix_isTree {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (v₁ : V₁)
    {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (r_br : ∀ i : Fin m, V_br i) (j : ℕ) (hj : j ≤ m) :
    (attachBranchesPrefix T₁ v₁ T_br r_br j hj).IsTree :=
  attachBranches_isTree hT₁ v₁ (fun t ↦ hT_br (t.castLE hj)) (fun t ↦ r_br (t.castLE hj))

/-- Block decomposition of `qBipartiteLaplacian` and `qSignedDegVec` for every intermediate
prefix tree `F_{j+1}` (`j ≤ m`), matching Remark `remark: understanding`. -/
theorem attachBranchesPrefix_properties {V₁ R : Type*} [CommRing R] {p₁ m : ℕ}
    {V_br : Fin m → Type*} {p_br : Fin m → ℕ}
    {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}
    (hT₁ : T₁.IsTree) (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (B₁ : StandardBipartition T₁ p₁) (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (j : ℕ) (hj : j ≤ m) (q : R) :
    let F := attachBranchesPrefix T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩) j hj
    let BF := attachBranchesPrefixBipartition B₁ B_br k₁ hp_br j hj
    let idx := branchFinEquiv p₁ (fun t : Fin j ↦ p_br (t.castLE hj))
    let M := (qBipartiteLaplacian F BF q).submatrix idx idx
    (qSignedDegVec F BF q (.inl (B₁.l k₁)) ∘ idx =
      Sum.elim (qSignedDegVec T₁ B₁ q (B₁.l k₁)) 0) ∧
    (M.submatrix Sum.inl Sum.inl = qBipartiteLaplacian T₁ B₁ q +
      ((j : R) * q ^ 2) • Matrix.vecMulVec (qSignedDegVec T₁ B₁ q (B₁.l k₁)) (Pi.single k₁ 1)) ∧
    (∀ a : Fin j, M.submatrix Sum.inl (fun b ↦ Sum.inr ⟨a, b⟩) =
      -Matrix.vecMulVec (qSignedDegVec T₁ B₁ q (B₁.l k₁))
        (qSignedDegVec (T_br (a.castLE hj)) (B_br (a.castLE hj)) q
          ((B_br (a.castLE hj)).r ⟨0, hp_br (a.castLE hj)⟩))) ∧
    (∀ a : Fin j, M.submatrix (fun b ↦ Sum.inr ⟨a, b⟩) Sum.inl =
      -q ^ 2 • Matrix.vecMulVec (Pi.single ⟨0, hp_br (a.castLE hj)⟩ 1) (Pi.single k₁ 1)) ∧
    (∀ a : Fin j, M.submatrix (fun b ↦ Sum.inr ⟨a, b⟩) (fun b ↦ Sum.inr ⟨a, b⟩) =
      qBipartiteLaplacian (T_br (a.castLE hj)) (B_br (a.castLE hj)) q +
        q ^ 2 • Matrix.vecMulVec (Pi.single ⟨0, hp_br (a.castLE hj)⟩ 1)
          (qSignedDegVec (T_br (a.castLE hj)) (B_br (a.castLE hj)) q
            ((B_br (a.castLE hj)).r ⟨0, hp_br (a.castLE hj)⟩))) ∧
    (∀ {a₁ a₂ : Fin j}, a₁ ≠ a₂ →
      M.submatrix (fun b ↦ Sum.inr ⟨a₁, b⟩) (fun b ↦ Sum.inr ⟨a₂, b⟩) = 0) :=
  ⟨qSignedDegVec_attachBranches_l hT₁ (fun t ↦ hT_br (t.castLE hj)) B₁
    (fun t ↦ B_br (t.castLE hj)) k₁ (fun t ↦ hp_br (t.castLE hj)) q,
   qBipartiteLaplacian_attachBranches hT₁ (fun t ↦ hT_br (t.castLE hj)) B₁
    (fun t ↦ B_br (t.castLE hj)) k₁ (fun t ↦ hp_br (t.castLE hj)) q⟩

end PrefixTrees


/-! ### 2. Single-Branch Gluing (`attachBranch`, `attachBranchBipartition`) -/

section AttachBranch

/-- Glue two graphs `T₁` and `T₂` by adding the single bridge edge `[.inl v₁, .inr r₂]`. -/
def attachBranch {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (v₁ : V₁) (r₂ : V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | .inl a, .inl b => T₁.Adj a b
    | .inl a, .inr b => a = v₁ ∧ b = r₂
    | .inr a, .inl b => a = r₂ ∧ b = v₁
    | .inr a, .inr b => T₂.Adj a b
  symm := ⟨by rintro (a | a) (b | b) h; exacts [h.symm, ⟨h.2, h.1⟩, ⟨h.2, h.1⟩, h.symm]⟩
  loopless := ⟨by rintro (a | a) h; exacts [T₁.loopless.irrefl a h, T₂.loopless.irrefl a h]⟩

@[simp, grind =] theorem attachBranch_adj_inl_inl {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (v₁ : V₁) (r₂ : V₂) (a b : V₁) :
    (attachBranch T₁ T₂ v₁ r₂).Adj (.inl a) (.inl b) ↔ T₁.Adj a b := by rfl
@[simp, grind =] theorem attachBranch_adj_inl_inr {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (v₁ : V₁) (r₂ : V₂) (a : V₁) (b : V₂) :
    (attachBranch T₁ T₂ v₁ r₂).Adj (.inl a) (.inr b) ↔ a = v₁ ∧ b = r₂ := by rfl
@[simp, grind =] theorem attachBranch_adj_inr_inl {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (v₁ : V₁) (r₂ : V₂) (a : V₂) (b : V₁) :
    (attachBranch T₁ T₂ v₁ r₂).Adj (.inr a) (.inl b) ↔ a = r₂ ∧ b = v₁ := by rfl
@[simp, grind =] theorem attachBranch_adj_inr_inr {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (v₁ : V₁) (r₂ : V₂) (a b : V₂) :
    (attachBranch T₁ T₂ v₁ r₂).Adj (.inr a) (.inr b) ↔ T₂.Adj a b := by rfl

private def attachBranchIsoBranchesOne {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (v₁ : V₁) (r₂ : V₂) :
    attachBranch T₁ T₂ v₁ r₂ ≃g attachBranches T₁ v₁ (fun _ : Fin 1 ↦ T₂) (fun _ ↦ r₂) where
  toFun | .inl a => .inl a | .inr b => .inr ⟨0, b⟩
  invFun | .inl a => .inl a | .inr ⟨_, b⟩ => .inr b
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | .inl _ => rfl | .inr ⟨i, _⟩ => by fin_cases i; rfl
  map_rel_iff' := by rintro (a | a) (b | b) <;> simp

/-- Attaching one tree `T₂` at `r₂` to another tree `T₁` at `v₁` produces a tree. -/
theorem attachBranch_isTree {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (v₁ : V₁) (r₂ : V₂) :
    (attachBranch T₁ T₂ v₁ r₂).IsTree :=
  (attachBranchIsoBranchesOne T₁ T₂ v₁ r₂).isTree_iff.mpr
    (attachBranches_isTree hT₁ v₁ (fun _ : Fin 1 ↦ hT₂) (fun _ ↦ r₂))

theorem attachBranch_dist_inl_inl {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (v₁ : V₁) (r₂ : V₂) (a b : V₁) :
    (attachBranch T₁ T₂ v₁ r₂).dist (.inl a) (.inl b) = T₁.dist a b :=
  ((attachBranchIsoBranchesOne T₁ T₂ v₁ r₂).dist_eq (.inl a) (.inl b)).symm.trans
    (attachBranches_dist_inl_inl hT₁ v₁ (fun _ : Fin 1 ↦ hT₂) (fun _ ↦ r₂) a b)

theorem attachBranch_dist_inr_inr {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (v₁ : V₁) (r₂ : V₂) (a b : V₂) :
    (attachBranch T₁ T₂ v₁ r₂).dist (.inr a) (.inr b) = T₂.dist a b :=
  ((attachBranchIsoBranchesOne T₁ T₂ v₁ r₂).dist_eq (.inr a) (.inr b)).symm.trans
    (attachBranches_dist_inr_inr_same hT₁ v₁ (fun _ : Fin 1 ↦ hT₂) (fun _ ↦ r₂) 0 a b)

theorem attachBranch_dist_inl_inr {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (v₁ : V₁) (r₂ : V₂) (a : V₁) (b : V₂) :
    (attachBranch T₁ T₂ v₁ r₂).dist (.inl a) (.inr b) = T₁.dist a v₁ + 1 + T₂.dist r₂ b :=
  ((attachBranchIsoBranchesOne T₁ T₂ v₁ r₂).dist_eq (.inl a) (.inr b)).symm.trans
    (attachBranches_dist_inl_inr hT₁ v₁ (fun _ : Fin 1 ↦ hT₂) (fun _ ↦ r₂) a 0 b)

private abbrev oneBranchIdxEquiv (p₁ p₂ : ℕ) : Fin (p₁ + p₂) ≃ Fin (p₁ + ∑ _ : Fin 1, p₂) :=
  finCongr (by simp)
private lemma oneBranchIdxEquiv_inl (p₁ p₂ : ℕ) (i : Fin p₁) :
    oneBranchIdxEquiv p₁ p₂ (finSumFinEquiv (.inl i)) =
      branchFinEquiv p₁ (fun _ : Fin 1 ↦ p₂) (.inl i) :=
  Fin.ext (by simp [oneBranchIdxEquiv, branchFinEquiv_val_inl])
private lemma oneBranchIdxEquiv_inr (p₁ p₂ : ℕ) (j : Fin p₂) :
    oneBranchIdxEquiv p₁ p₂ (finSumFinEquiv (.inr j)) =
      branchFinEquiv p₁ (fun _ : Fin 1 ↦ p₂) (.inr ⟨0, j⟩) :=
  Fin.ext (by simp [oneBranchIdxEquiv, branchFinEquiv_val_inr])

private def reindexGen {V : Type*} {T : SimpleGraph V} {p q : ℕ}
    (B : StandardBipartition T p) (σ : Fin q ≃ Fin p) : StandardBipartition T q where
  l := B.l ∘ σ; r := B.r ∘ σ
  bij := by
    have hc : Sum.elim (B.l ∘ σ) (B.r ∘ σ) = Sum.elim B.l B.r ∘ Equiv.sumCongr σ σ := by
      ext (i | i) <;> rfl
    rw [hc]; exact B.bij.comp (Equiv.sumCongr σ σ).bijective
  isBipartiteWith := by
    rw [σ.surjective.range_comp, σ.surjective.range_comp]; exact B.isBipartiteWith
  adj_diag i := B.adj_diag (σ i)

/-- Standard bipartition on `attachBranch T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)` indexed via
`finSumFinEquiv : Fin p₁ ⊕ Fin p₂ ≃ Fin (p₁ + p₂)`. -/
noncomputable def attachBranchBipartition {V₁ V₂ : Type*} {p₁ p₂ : ℕ}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (B₁ : StandardBipartition T₁ p₁) (B₂ : StandardBipartition T₂ p₂)
    (k₁ : Fin p₁) (hp₂ : 0 < p₂) :
    StandardBipartition (attachBranch T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)) (p₁ + p₂) :=
  reindexGen ((attachBranchesBipartition B₁ (fun _ : Fin 1 ↦ B₂) k₁ (fun _ ↦ hp₂)).isoMap
    (attachBranchIsoBranchesOne T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)).symm)
    (oneBranchIdxEquiv p₁ p₂)

section AttachBranchAPI
variable {V₁ V₂ : Type*} {p₁ p₂ : ℕ} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

@[simp, grind =] theorem attachBranchBipartition_l_castAdd (B₁ : StandardBipartition T₁ p₁)
    (B₂ : StandardBipartition T₂ p₂) (k₁ : Fin p₁) (hp₂ : 0 < p₂) (i : Fin p₁) :
    (attachBranchBipartition B₁ B₂ k₁ hp₂).l (Fin.castAdd p₂ i) = .inl (B₁.l i) := by
  dsimp [attachBranchBipartition, reindexGen]
  rw [StandardBipartition.isoMap_l, ← finSumFinEquiv_apply_left, oneBranchIdxEquiv_inl,
    attachBranchesBipartition_l_inl]; rfl

@[simp, grind =] theorem attachBranchBipartition_l_natAdd (B₁ : StandardBipartition T₁ p₁)
    (B₂ : StandardBipartition T₂ p₂) (k₁ : Fin p₁) (hp₂ : 0 < p₂) (j : Fin p₂) :
    (attachBranchBipartition B₁ B₂ k₁ hp₂).l (Fin.natAdd p₁ j) = .inr (B₂.l j) := by
  dsimp [attachBranchBipartition, reindexGen]
  rw [StandardBipartition.isoMap_l, ← finSumFinEquiv_apply_right, oneBranchIdxEquiv_inr,
    attachBranchesBipartition_l_inr]; rfl

@[simp, grind =] theorem attachBranchBipartition_r_castAdd (B₁ : StandardBipartition T₁ p₁)
    (B₂ : StandardBipartition T₂ p₂) (k₁ : Fin p₁) (hp₂ : 0 < p₂) (i : Fin p₁) :
    (attachBranchBipartition B₁ B₂ k₁ hp₂).r (Fin.castAdd p₂ i) = .inl (B₁.r i) := by
  dsimp [attachBranchBipartition, reindexGen]
  rw [StandardBipartition.isoMap_r, ← finSumFinEquiv_apply_left, oneBranchIdxEquiv_inl,
    attachBranchesBipartition_r_inl]; rfl

@[simp, grind =] theorem attachBranchBipartition_r_natAdd (B₁ : StandardBipartition T₁ p₁)
    (B₂ : StandardBipartition T₂ p₂) (k₁ : Fin p₁) (hp₂ : 0 < p₂) (j : Fin p₂) :
    (attachBranchBipartition B₁ B₂ k₁ hp₂).r (Fin.natAdd p₁ j) = .inr (B₂.r j) := by
  dsimp [attachBranchBipartition, reindexGen]
  rw [StandardBipartition.isoMap_r, ← finSumFinEquiv_apply_right, oneBranchIdxEquiv_inr,
    attachBranchesBipartition_r_inr]; rfl

private lemma attachBranch_isoOne_l (B₁ : StandardBipartition T₁ p₁)
    (B₂ : StandardBipartition T₂ p₂) (k₁ : Fin p₁) (hp₂ : 0 < p₂) (x : Fin (p₁ + p₂)) :
    (attachBranchesBipartition B₁ (fun _ : Fin 1 ↦ B₂) k₁ (fun _ ↦ hp₂)).l
        (oneBranchIdxEquiv p₁ p₂ x) =
      attachBranchIsoBranchesOne T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)
        ((attachBranchBipartition B₁ B₂ k₁ hp₂).l x) := by
  dsimp [attachBranchBipartition, reindexGen]; rw [StandardBipartition.isoMap_l]
  exact ((attachBranchIsoBranchesOne _ _ _ _).apply_symm_apply _).symm

private lemma attachBranch_isoOne_r (B₁ : StandardBipartition T₁ p₁)
    (B₂ : StandardBipartition T₂ p₂) (k₁ : Fin p₁) (hp₂ : 0 < p₂) (x : Fin (p₁ + p₂)) :
    (attachBranchesBipartition B₁ (fun _ : Fin 1 ↦ B₂) k₁ (fun _ ↦ hp₂)).r
        (oneBranchIdxEquiv p₁ p₂ x) =
      attachBranchIsoBranchesOne T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)
        ((attachBranchBipartition B₁ B₂ k₁ hp₂).r x) := by
  dsimp [attachBranchBipartition, reindexGen]; rw [StandardBipartition.isoMap_r]
  exact ((attachBranchIsoBranchesOne _ _ _ _).apply_symm_apply _).symm

theorem qSignedDegVec_attachBranch_l {R : Type*} [CommRing R] (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (B₁ : StandardBipartition T₁ p₁) (B₂ : StandardBipartition T₂ p₂)
    (k₁ : Fin p₁) (hp₂ : 0 < p₂) (q : R) :
    let G := attachBranch T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)
    let B := attachBranchBipartition B₁ B₂ k₁ hp₂
    qSignedDegVec G B q (.inl (B₁.l k₁)) ∘ finSumFinEquiv =
      Sum.elim (qSignedDegVec T₁ B₁ q (B₁.l k₁)) 0 := by
  have heq := qSignedDegVec_comp_iso (attachBranchesBipartition B₁ (fun _ : Fin 1 ↦ B₂) k₁
      (fun _ ↦ hp₂)) (attachBranchBipartition B₁ B₂ k₁ hp₂)
    (attachBranchIsoBranchesOne T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)) (oneBranchIdxEquiv p₁ p₂)
    (attachBranch_isoOne_l B₁ B₂ k₁ hp₂) (attachBranch_isoOne_r B₁ B₂ k₁ hp₂) q (.inl (B₁.l k₁))
  have hbr := qSignedDegVec_attachBranches_l hT₁ (fun _ : Fin 1 ↦ hT₂) B₁ (fun _ : Fin 1 ↦ B₂)
    k₁ (fun _ ↦ hp₂) q
  ext (i | j)
  · have h1 := congrFun heq (finSumFinEquiv (.inl i))
    rw [Function.comp_apply, oneBranchIdxEquiv_inl] at h1
    exact h1.symm.trans (congrFun hbr (.inl i))
  · have h1 := congrFun heq (finSumFinEquiv (.inr j))
    rw [Function.comp_apply, oneBranchIdxEquiv_inr] at h1
    exact h1.symm.trans (congrFun hbr (.inr ⟨0, j⟩))

/-- Exact `2 × 2` block decomposition of `qBipartiteLaplacian` for `attachBranch`
(the inductive step in Remark `remark: understanding`). -/
theorem qBipartiteLaplacian_attachBranch {R : Type*} [CommRing R] (hT₁ : T₁.IsTree)
    (hT₂ : T₂.IsTree) (B₁ : StandardBipartition T₁ p₁) (B₂ : StandardBipartition T₂ p₂)
    (k₁ : Fin p₁) (hp₂ : 0 < p₂) (q : R) :
    let j₀ : Fin p₂ := ⟨0, hp₂⟩
    let G := attachBranch T₁ T₂ (B₁.l k₁) (B₂.r j₀)
    let B := attachBranchBipartition B₁ B₂ k₁ hp₂
    (qBipartiteLaplacian G B q).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (qBipartiteLaplacian T₁ B₁ q +
          q ^ 2 • Matrix.vecMulVec (qSignedDegVec T₁ B₁ q (B₁.l k₁)) (Pi.single k₁ 1))
        (-Matrix.vecMulVec (qSignedDegVec T₁ B₁ q (B₁.l k₁))
          (qSignedDegVec T₂ B₂ q (B₂.r j₀)))
        (-q ^ 2 • Matrix.vecMulVec (Pi.single j₀ 1) (Pi.single k₁ 1))
        (qBipartiteLaplacian T₂ B₂ q +
          q ^ 2 • Matrix.vecMulVec (Pi.single j₀ 1) (qSignedDegVec T₂ B₂ q (B₂.r j₀))) := by
  have hL := qBipartiteLaplacian_submatrix_iso
    (attachBranchesBipartition B₁ (fun _ : Fin 1 ↦ B₂) k₁ (fun _ ↦ hp₂))
    (attachBranchBipartition B₁ B₂ k₁ hp₂)
    (attachBranchIsoBranchesOne T₁ T₂ (B₁.l k₁) (B₂.r ⟨0, hp₂⟩)) (oneBranchIdxEquiv p₁ p₂)
    (attachBranch_isoOne_l B₁ B₂ k₁ hp₂) (attachBranch_isoOne_r B₁ B₂ k₁ hp₂) q
  obtain ⟨h11, h12, h21, h22, _⟩ := qBipartiteLaplacian_attachBranches hT₁
    (fun _ : Fin 1 ↦ hT₂) B₁ (fun _ : Fin 1 ↦ B₂) k₁ (fun _ ↦ hp₂) q
  ext (i | i) (j | j)
  · have he := congrFun (congrFun hL (finSumFinEquiv (.inl i))) (finSumFinEquiv (.inl j))
    have hb := congrFun (congrFun h11 i) j
    simp only [Matrix.submatrix_apply, oneBranchIdxEquiv_inl, Nat.cast_one, one_mul] at he hb
    exact he.symm.trans hb
  · have he := congrFun (congrFun hL (finSumFinEquiv (.inl i))) (finSumFinEquiv (.inr j))
    have hb := congrFun (congrFun (h12 0) i) j
    simp only [Matrix.submatrix_apply, oneBranchIdxEquiv_inl, oneBranchIdxEquiv_inr] at he hb
    exact he.symm.trans hb
  · have he := congrFun (congrFun hL (finSumFinEquiv (.inr i))) (finSumFinEquiv (.inl j))
    have hb := congrFun (congrFun (h21 0) i) j
    simp only [Matrix.submatrix_apply, oneBranchIdxEquiv_inr, oneBranchIdxEquiv_inl] at he hb
    exact he.symm.trans hb
  · have he := congrFun (congrFun hL (finSumFinEquiv (.inr i))) (finSumFinEquiv (.inr j))
    have hb := congrFun (congrFun (h22 0) i) j
    simp only [Matrix.submatrix_apply, oneBranchIdxEquiv_inr] at he hb; exact he.symm.trans hb

end AttachBranchAPI

end AttachBranch

/-! ### 3. Branch Decomposition of an Arbitrary Tree (`exists_branchDecomposition`) -/

section BranchDecomposition

section TreeBranches
variable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)

private lemma uniquePath_eq_cons_of_ne {l₀ w : V} (hw : w ≠ l₀) :
    ∃ y, ∃ (hly : T.Adj l₀ y) (q : T.Walk y w), hT.uniquePath l₀ w = Walk.cons hly q := by
  generalize hT.uniquePath l₀ w = p
  cases p with | nil => exact (hw rfl).elim | cons h q => exact ⟨_, h, q, rfl⟩

private lemma uniquePath_snd_eq_of_adj (l₀ : V) {x y : V} (hxy : T.Adj x y)
    (hx : x ≠ l₀) (hy : y ≠ l₀) : (hT.uniquePath l₀ x).snd = (hT.uniquePath l₀ y).snd := by
  classical
  obtain ⟨z, hlz, qx, hpx_eq⟩ := uniquePath_eq_cons_of_ne hT hx
  have hpx : (Walk.cons hlz qx).IsPath := hpx_eq ▸ hT.uniquePath_isPath l₀ x
  have hqx := (Walk.cons_isPath_iff hlz qx).mp hpx
  by_cases hym : y ∈ (Walk.cons hlz qx).support
  · have hyq : y ∈ qx.support := (List.mem_cons.mp (Walk.support_cons hlz qx ▸ hym)).resolve_left hy
    let r : T.Walk l₀ y := Walk.cons hlz (qx.takeUntil y hyq)
    have hr : r.IsPath := (Walk.cons_isPath_iff hlz _).mpr
      ⟨hqx.1.takeUntil hyq, fun hl ↦ hqx.2 (qx.support_takeUntil_subset_support hyq hl)⟩
    rw [hpx_eq, ← hT.uniquePath_eq_of_isPath hr]; simp [r]
  · let r : T.Walk l₀ y := (Walk.cons hlz qx).concat hxy
    have hr : r.IsPath := (Walk.isPath_concat hxy).mpr ⟨hpx, hym⟩
    rw [hpx_eq, ← hT.uniquePath_eq_of_isPath hr]; simp [r]

private lemma uniquePath_snd_mem_neighborSet (l₀ w : V) (hw : w ≠ l₀) :
    T.Adj l₀ (hT.uniquePath l₀ w).snd := by
  obtain ⟨y, hly, _, hp⟩ := uniquePath_eq_cons_of_ne hT hw; simpa [hp] using hly

private lemma uniquePath_eq_cons_of_adj {l₀ y : V} (hy : T.Adj l₀ y) :
    hT.uniquePath l₀ y = Walk.cons hy Walk.nil :=
  (hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hy)).symm

private lemma uniquePath_tail_support_snd (l₀ : V) {a b : V} (r : T.Walk a b)
    (hr : ∀ z ∈ r.support, z ≠ l₀) (ha0 : a ≠ l₀) :
    ∀ v ∈ r.support, (hT.uniquePath l₀ v).snd = (hT.uniquePath l₀ a).snd := by
  intro v hv; induction r with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hv; rw [hv]
  | @cons a₁ a₂ _ ha₁₂ r' ih =>
    have ha₂0 : a₂ ≠ l₀ :=
      hr a₂ (Walk.support_cons ha₁₂ r' ▸ List.mem_cons_of_mem _ r'.start_mem_support)
    rcases List.mem_cons.mp (Walk.support_cons ha₁₂ r' ▸ hv) with rfl | hv'
    · rfl
    · exact (ih (fun z hz ↦ hr z (Walk.support_cons ha₁₂ r' ▸ List.mem_cons_of_mem _ hz))
        ha₂0 hv').trans (uniquePath_snd_eq_of_adj hT l₀ ha₁₂.symm ha₂0 ha0)

private lemma uniquePath_cons_tail_branch {l₀ y w : V} {hly : T.Adj l₀ y} {q : T.Walk y w}
    (hp : hT.uniquePath l₀ w = Walk.cons hly q) :
    ∀ z ∈ q.support, z ≠ l₀ ∧ (hT.uniquePath l₀ z).snd = y := by
  have hqp := (Walk.cons_isPath_iff hly q).mp (hp ▸ hT.uniquePath_isPath l₀ w)
  intro z hz; refine ⟨fun h ↦ hqp.2 (h ▸ hz), ?_⟩
  rw [uniquePath_tail_support_snd hT l₀ q (fun u hu h ↦ hqp.2 (h ▸ hu)) hly.ne.symm z hz,
    uniquePath_eq_cons_of_adj hT hly]; simp

private lemma isTree_induce_branchComp {l₀ y : V} (hly : T.Adj l₀ y) :
    (T.induce {w : V | w ≠ l₀ ∧ (hT.uniquePath l₀ w).snd = y}).IsTree := by
  let S : Set V := {w : V | w ≠ l₀ ∧ (hT.uniquePath l₀ w).snd = y}
  have hyS : y ∈ S := ⟨hly.ne.symm, by rw [uniquePath_eq_cons_of_adj hT hly]; simp⟩
  have hreach : ∀ w : S, (T.induce S).Reachable ⟨y, hyS⟩ w := fun ⟨w, hw0, hws⟩ ↦ by
    obtain ⟨y', hly', q, hp⟩ := uniquePath_eq_cons_of_ne hT hw0
    obtain rfl : y' = y := by rw [← hws, hp]; simp
    exact ⟨q.induce S (uniquePath_cons_tail_branch hT hp)⟩
  have : Nonempty S := ⟨⟨y, hyS⟩⟩
  exact ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩, hT.isAcyclic.induce S⟩

private lemma isTree_induce_S1 (l₀ r₀ : V) :
    (T.induce {w : V | w = l₀ ∨ (hT.uniquePath l₀ w).snd = r₀}).IsTree := by
  let S₁ : Set V := {w : V | w = l₀ ∨ (hT.uniquePath l₀ w).snd = r₀}
  have hlS : l₀ ∈ S₁ := Or.inl rfl
  have hreach : ∀ w : S₁, (T.induce S₁).Reachable ⟨l₀, hlS⟩ w := by
    rintro ⟨w, rfl | hws⟩; · exact Reachable.refl _
    · by_cases hw0 : w = l₀; · subst hw0; exact Reachable.refl _
      obtain ⟨y, hly, q, hp⟩ := uniquePath_eq_cons_of_ne hT hw0
      obtain rfl : y = r₀ := by rw [← hws, hp]; simp
      exact ⟨(Walk.cons hly q).induce S₁ fun z hz ↦ (List.mem_cons.mp
        (Walk.support_cons hly q ▸ hz)).elim (fun h ↦ Or.inl h)
        (fun h ↦ Or.inr (uniquePath_cons_tail_branch hT hp z h).2)⟩
  have : Nonempty S₁ := ⟨⟨l₀, hlS⟩⟩
  exact ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩, hT.isAcyclic.induce S₁⟩

end TreeBranches

private noncomputable def induceStandardBipartition {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (B : StandardBipartition T p) (S : Set V)
    (hS : ∀ i : Fin p, B.l i ∈ S ↔ B.r i ∈ S)
    {q : ℕ} (eIdx : Fin q ≃ {i : Fin p // B.l i ∈ S}) :
    StandardBipartition (T.induce S) q where
  l i := ⟨B.l (eIdx i).1, (eIdx i).2⟩
  r i := ⟨B.r (eIdx i).1, (hS (eIdx i).1).mp (eIdx i).2⟩
  bij := by
    refine ⟨?_, fun s ↦ ?_⟩
    · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.ext_iff] at hij
      · exact congrArg Sum.inl (eIdx.injective (Subtype.ext (B.l_injective hij)))
      · exact absurd hij (B.l_ne_r _ _)
      · exact absurd hij (B.r_ne_l _ _)
      · exact congrArg Sum.inr (eIdx.injective (Subtype.ext (B.r_injective hij)))
    · obtain ⟨i | i, hi⟩ := B.bij.surjective s.1
      · exact ⟨.inl (eIdx.symm ⟨i, (by simpa using hi : B.l i = s.1) ▸ s.2⟩),
          Subtype.ext (by simpa using hi)⟩
      · exact ⟨.inr (eIdx.symm ⟨i, (hS i).mpr ((by simpa using hi : B.r i = s.1) ▸ s.2)⟩),
          Subtype.ext (by simpa using hi)⟩
  isBipartiteWith := by
    refine ⟨Set.disjoint_left.mpr fun s ⟨i, hi⟩ ⟨j, hj⟩ ↦
        B.l_ne_r _ _ ((congrArg Subtype.val hi).trans (congrArg Subtype.val hj.symm)),
      fun a b hab ↦ ?_⟩
    rcases B.isBipartiteWith.mem_of_adj hab with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · exact Or.inl ⟨⟨eIdx.symm ⟨i, hi ▸ a.2⟩, Subtype.ext (by simp [hi])⟩,
        ⟨eIdx.symm ⟨j, (hS j).mpr (hj ▸ b.2)⟩, Subtype.ext (by simp [hj])⟩⟩
    · exact Or.inr ⟨⟨eIdx.symm ⟨i, (hS i).mpr (hi ▸ a.2)⟩, Subtype.ext (by simp [hi])⟩,
        ⟨eIdx.symm ⟨j, hj ▸ b.2⟩, Subtype.ext (by simp [hj])⟩⟩
  adj_diag i := B.adj_diag (eIdx i).1

/-- Full $s$-branch decomposition of an arbitrary finite tree `T` with standard bipartition `B`
at the matching edge `[B.l k, B.r k]` (Remark `remark: understanding`). -/
theorem exists_sBranch_decomposition {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p) :
    ∃ (S₁ : Set V) (p₁ : ℕ) (B₁ : StandardBipartition (T.induce S₁) p₁) (k₁ : Fin p₁)
      (m : ℕ) (S_br : Fin m → Set V) (p_br : Fin m → ℕ)
      (B_br : ∀ i : Fin m, StandardBipartition (T.induce (S_br i)) (p_br i))
      (hp_br : ∀ i : Fin m, 0 < p_br i)
      (e : attachBranches (T.induce S₁) (B₁.l k₁) (fun i ↦ T.induce (S_br i))
        (fun i ↦ (B_br i).r ⟨0, hp_br i⟩) ≃g T)
      (σ : Fin (p₁ + ∑ i : Fin m, p_br i) ≃ Fin p),
      (T.induce S₁).IsTree ∧ (∀ i : Fin m, (T.induce (S_br i)).IsTree) ∧
      (B₁.l k₁).1 = B.l k ∧ (B₁.r k₁).1 = B.r k ∧
      ((T.induce S₁).neighborSet (B₁.l k₁)).ncard = 1 ∧
      m = (T.neighborSet (B.l k)).ncard - 1 ∧
      (∀ x : S₁, e (.inl x) = x.1) ∧ (∀ (i : Fin m) (y : S_br i), e (.inr ⟨i, y⟩) = y.1) ∧
      σ (branchFinEquiv p₁ p_br (.inl k₁)) = k ∧
      (∀ x, B.l (σ x) = e ((attachBranchesBipartition B₁ B_br k₁ hp_br).l x)) ∧
      (∀ x, B.r (σ x) = e ((attachBranchesBipartition B₁ B_br k₁ hp_br).r x)) := by
  have := Fintype.ofEquiv _ B.equiv; classical
  let l₀ := B.l k; let r₀ := B.r k
  let S₁ : Set V := {w : V | w = l₀ ∨ (hT.uniquePath l₀ w).snd = r₀}
  have hS₁_match : ∀ i : Fin p, B.l i ∈ S₁ ↔ B.r i ∈ S₁ := fun i ↦ by
    by_cases hik : i = k
    · subst hik
      exact ⟨fun _ ↦ Or.inr (by rw [uniquePath_eq_cons_of_adj hT (B.adj_diag i)]; simp [r₀]),
        fun _ ↦ Or.inl rfl⟩
    · have hli : B.l i ≠ l₀ := fun h ↦ hik (B.l_injective h)
      have hri : B.r i ≠ l₀ := B.r_ne_l i k
      simp only [S₁, Set.mem_ofPred_eq, hli, hri, false_or,
        uniquePath_snd_eq_of_adj hT l₀ (B.adj_diag i) hli hri]
  let I₁ := {i : Fin p // B.l i ∈ S₁}
  let p₁ := Fintype.card I₁; let e₁ : Fin p₁ ≃ I₁ := (Fintype.equivFin I₁).symm
  let B₁ := induceStandardBipartition B S₁ hS₁_match e₁
  let k₁ : Fin p₁ := e₁.symm ⟨k, Or.inl rfl⟩
  have hk₁_l : (B₁.l k₁).1 = B.l k := by simp [B₁, induceStandardBipartition, k₁]
  have hk₁_r : (B₁.r k₁).1 = B.r k := by simp [B₁, induceStandardBipartition, k₁]
  let N_br : Finset V := (T.neighborFinset l₀).erase r₀
  let m := Fintype.card N_br; let enum_br : Fin m ≃ N_br := (Fintype.equivFin N_br).symm
  let y_br : Fin m → V := fun a ↦ (enum_br a).1
  have hy_adj : ∀ a : Fin m, T.Adj l₀ (y_br a) := fun a ↦
    (mem_neighborFinset T l₀ (y_br a)).mp (Finset.mem_of_mem_erase (enum_br a).2)
  have hy_ne_r₀ : ∀ a : Fin m, y_br a ≠ r₀ := fun a ↦ (Finset.mem_erase.mp (enum_br a).2).1
  have hy_inj : Function.Injective y_br := fun _ _ h ↦ enum_br.injective (Subtype.ext h)
  let S_br : Fin m → Set V := fun a ↦ {w : V | w ≠ l₀ ∧ (hT.uniquePath l₀ w).snd = y_br a}
  have hS_br_match : ∀ (a : Fin m) (i : Fin p), B.l i ∈ S_br a ↔ B.r i ∈ S_br a := fun a i ↦ by
    by_cases hik : i = k
    · subst hik; refine iff_of_false (fun h ↦ h.1 rfl) fun h ↦ hy_ne_r₀ a ?_
      have h2 := h.2; rw [uniquePath_eq_cons_of_adj hT (B.adj_diag i), Walk.snd_cons] at h2
      exact h2.symm
    · have hli : B.l i ≠ l₀ := fun h ↦ hik (B.l_injective h)
      have hri : B.r i ≠ l₀ := B.r_ne_l i k
      simp only [S_br, Set.mem_ofPred_eq, hli, hri, ne_eq, not_false_eq_true, true_and,
        uniquePath_snd_eq_of_adj hT l₀ (B.adj_diag i) hli hri]
  have hy_idx : ∀ a : Fin m, ∃ j : Fin p, B.r j = y_br a := fun a ↦
    B.isBipartiteWith.mem_of_mem_adj (B.l_mem_range_l k) (hy_adj a)
  have hj_mem : ∀ (a : Fin m) (j : Fin p), B.r j = y_br a → B.l j ∈ S_br a := fun a j hj ↦
    (hS_br_match a j).mpr ⟨hj ▸ (hy_adj a).ne.symm,
      by rw [hj, uniquePath_eq_cons_of_adj hT (hy_adj a)]; simp⟩
  let I_br := fun a : Fin m ↦ {i : Fin p // B.l i ∈ S_br a}
  let p_br : Fin m → ℕ := fun a ↦ Fintype.card (I_br a)
  have hp_br : ∀ a : Fin m, 0 < p_br a := fun a ↦
    let ⟨j, hj⟩ := hy_idx a; Fintype.card_pos_iff.mpr ⟨⟨j, hj_mem a j hj⟩⟩
  let e_br : ∀ a : Fin m, Fin (p_br a) ≃ I_br a := fun a ↦
    let j := (hy_idx a).choose; let e₀ := (Fintype.equivFin (I_br a)).symm
    (Equiv.swap ⟨0, hp_br a⟩ (e₀.symm ⟨j, hj_mem a j (hy_idx a).choose_spec⟩)).trans e₀
  let B_br : ∀ a : Fin m, StandardBipartition (T.induce (S_br a)) (p_br a) :=
    fun a ↦ induceStandardBipartition B (S_br a) (hS_br_match a) (e_br a)
  have hr_br_eq : ∀ a : Fin m, ((B_br a).r ⟨0, hp_br a⟩).1 = y_br a := fun a ↦ by
    simp [B_br, induceStandardBipartition, e_br, (hy_idx a).choose_spec]
  have hdisj_S : ∀ (a : Fin m) (v : V), v ∈ S₁ → v ∈ S_br a → False := fun a v hv1 hv2 ↦
    hv1.elim hv2.1 (fun h1 ↦ hy_ne_r₀ a (hv2.2.symm.trans h1))
  have hdisj_br : ∀ (a₁ a₂ : Fin m) (v : V), v ∈ S_br a₁ → v ∈ S_br a₂ → a₁ = a₂ :=
    fun _ _ _ h1 h2 ↦ hy_inj (h1.2.symm.trans h2.2)
  have hpart_V : ∀ v : V, (v ∈ S₁) ∨ (∃ a : Fin m, v ∈ S_br a) := fun v ↦ by
    by_cases hv0 : v = l₀; · exact Or.inl (Or.inl hv0)
    · by_cases hyr : (hT.uniquePath l₀ v).snd = r₀; · exact Or.inl (Or.inr hyr)
      · exact Or.inr ⟨enum_br.symm ⟨_, Finset.mem_erase.mpr
          ⟨hyr, (mem_neighborFinset T l₀ _).mpr (uniquePath_snd_mem_neighborSet hT l₀ v hv0)⟩⟩,
          hv0, by simp [y_br]⟩
  let toV : S₁ ⊕ (a : Fin m) × S_br a → V | .inl x => x.1 | .inr ⟨_, y⟩ => y.1
  have htoV_bij : Function.Bijective toV := by
    refine ⟨?_, fun v ↦ (hpart_V v).elim (fun h ↦ ⟨.inl ⟨v, h⟩, rfl⟩)
      fun ⟨a, ha⟩ ↦ ⟨.inr ⟨a, ⟨v, ha⟩⟩, rfl⟩⟩
    rintro (x₁ | ⟨a₁, y₁⟩) (x₂ | ⟨a₂, y₂⟩) h <;> simp only [toV] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hdisj_S a₂ x₁.1 x₁.2 (h ▸ y₂.2)).elim
    · exact (hdisj_S a₁ x₂.1 x₂.2 (h.symm ▸ y₁.2)).elim
    · obtain rfl := hdisj_br a₁ a₂ y₁.1 y₁.2 (h ▸ y₂.2)
      exact congrArg (fun u ↦ Sum.inr (⟨a₁, u⟩ : (a : Fin m) × S_br a)) (Subtype.ext h)
  let eEquiv := Equiv.ofBijective toV htoV_bij
  have hadj_cross : ∀ (x : S₁) (a : Fin m) (y : S_br a),
      T.Adj x.1 y.1 ↔ x = B₁.l k₁ ∧ y = (B_br a).r ⟨0, hp_br a⟩ := fun x a y ↦ by
    rw [Subtype.ext_iff, Subtype.ext_iff, hk₁_l, hr_br_eq a]
    refine ⟨fun hadj ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hy_adj a⟩
    have hx1 : x.1 = l₀ := by
      by_contra hx0; rcases x.2 with hxl | hxr; · exact hx0 hxl
      · exact hy_ne_r₀ a (y.2.2.symm.trans
          ((uniquePath_snd_eq_of_adj hT l₀ hadj hx0 y.2.1).symm.trans hxr))
    refine ⟨hx1, ?_⟩; rw [← y.2.2, uniquePath_eq_cons_of_adj hT (hx1 ▸ hadj)]; simp
  let G_att := attachBranches (T.induce S₁) (B₁.l k₁) (fun a ↦ T.induce (S_br a))
    (fun a ↦ (B_br a).r ⟨0, hp_br a⟩)
  let e : G_att ≃g T :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        rintro (x₁ | ⟨a₁, y₁⟩) (x₂ | ⟨a₂, y₂⟩)
        · simp [eEquiv, toV, G_att]
        · simpa [G_att, eEquiv, toV] using hadj_cross x₁ a₂ y₂
        · simp only [G_att, attachBranches_adj_inr_inl, eEquiv, Equiv.ofBijective_apply, toV]
          rw [SimpleGraph.adj_comm]; exact (hadj_cross x₂ a₁ y₁).trans and_comm
        · by_cases ha : a₁ = a₂
          · subst ha; simp [eEquiv, toV, G_att]
          · refine ⟨fun (hadj : T.Adj (eEquiv (.inr ⟨a₁, y₁⟩)) (eEquiv (.inr ⟨a₂, y₂⟩))) ↦ ?_,
              fun h ↦ (attachBranches_not_adj_inr_inr_of_ne (T.induce S₁) (B₁.l k₁)
                (fun i ↦ T.induce (S_br i)) (fun i ↦ (B_br i).r ⟨0, hp_br i⟩) ha y₁ y₂ h).elim⟩
            simp only [eEquiv, Equiv.ofBijective_apply, toV] at hadj
            exact (ha (hy_inj (y₁.2.2.symm.trans
              ((uniquePath_snd_eq_of_adj hT l₀ hadj y₁.2.1 y₂.2.1).trans y₂.2.2)))).elim }
  let fIdx : Fin p₁ ⊕ (a : Fin m) × Fin (p_br a) → Fin p
    | .inl i => (e₁ i).1 | .inr ⟨a, b⟩ => (e_br a b).1
  have hfIdx_bij : Function.Bijective fIdx := by
    refine ⟨?_, fun i ↦ (hpart_V (B.l i)).elim
      (fun h ↦ let ⟨j, hj⟩ := e₁.surjective ⟨i, h⟩; ⟨.inl j, congrArg Subtype.val hj⟩)
      (fun ⟨a, ha⟩ ↦ let ⟨b, hb⟩ := (e_br a).surjective ⟨i, ha⟩
        ⟨.inr ⟨a, b⟩, congrArg Subtype.val hb⟩)⟩
    rintro (i₁ | ⟨a₁, b₁⟩) (i₂ | ⟨a₂, b₂⟩) h <;> simp only [fIdx] at h
    · exact congrArg Sum.inl (e₁.injective (Subtype.ext h))
    · exact (hdisj_S a₂ (B.l (e₁ i₁).1) (e₁ i₁).2 (h ▸ (e_br a₂ b₂).2)).elim
    · exact (hdisj_S a₁ (B.l (e₁ i₂).1) (e₁ i₂).2 (h.symm ▸ (e_br a₁ b₁).2)).elim
    · obtain rfl := hdisj_br a₁ a₂ (B.l (e_br a₁ b₁).1) (e_br a₁ b₁).2 (h ▸ (e_br a₂ b₂).2)
      exact congrArg (fun u ↦ Sum.inr (⟨a₁, u⟩ : (a : Fin m) × Fin (p_br a)))
        ((e_br a₁).injective (Subtype.ext h))
  let σ : Fin (p₁ + ∑ i : Fin m, p_br i) ≃ Fin p :=
    (branchFinEquiv p₁ p_br).symm.trans (Equiv.ofBijective fIdx hfIdx_bij)
  have hσ_inl : ∀ i : Fin p₁, σ (branchFinEquiv p₁ p_br (.inl i)) = (e₁ i).1 := fun i ↦ by
    simp [σ, fIdx]
  have hσ_inr : ∀ (a : Fin m) (b : Fin (p_br a)),
      σ (branchFinEquiv p₁ p_br (.inr ⟨a, b⟩)) = (e_br a b).1 := fun a b ↦ by simp [σ, fIdx]
  have hncard_one : ((T.induce S₁).neighborSet (B₁.l k₁)).ncard = 1 := by
    have hs : (T.induce S₁).neighborSet (B₁.l k₁) = {B₁.r k₁} := by
      ext ⟨w, hw⟩; simp only [mem_neighborSet, induce_adj, hk₁_l, Set.mem_singleton_iff,
        Subtype.ext_iff, hk₁_r]
      refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ B.adj_diag k⟩
      rcases hw with rfl | hwr; · exact (T.loopless.irrefl _ hadj).elim
      · dsimp only [r₀] at hwr; rw [← hwr, uniquePath_eq_cons_of_adj hT hadj]; simp
    rw [hs, Set.ncard_singleton]
  have hm_eq : m = (T.neighborSet (B.l k)).ncard - 1 := by
    have hns : (T.neighborSet l₀).ncard = (T.neighborFinset l₀).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [show m = N_br.card from Fintype.card_coe N_br,
      Finset.card_erase_of_mem ((mem_neighborFinset T l₀ r₀).mpr (B.adj_diag k)), ← hns]
  have hl_eq : ∀ x, B.l (σ x) = e ((attachBranchesBipartition B₁ B_br k₁ hp_br).l x) := fun x ↦ by
    obtain ⟨i | ⟨a, b⟩, rfl⟩ := (branchFinEquiv p₁ p_br).surjective x <;>
      simp [hσ_inl, hσ_inr, B₁, B_br, induceStandardBipartition, e, eEquiv, toV]
  have hr_eq : ∀ x, B.r (σ x) = e ((attachBranchesBipartition B₁ B_br k₁ hp_br).r x) := fun x ↦ by
    obtain ⟨i | ⟨a, b⟩, rfl⟩ := (branchFinEquiv p₁ p_br).surjective x <;>
      simp [hσ_inl, hσ_inr, B₁, B_br, induceStandardBipartition, e, eEquiv, toV]
  exact ⟨S₁, p₁, B₁, k₁, m, S_br, p_br, B_br, hp_br, e, σ, isTree_induce_S1 hT l₀ r₀,
    fun a ↦ isTree_induce_branchComp hT (hy_adj a), hk₁_l, hk₁_r, hncard_one, hm_eq,
    fun _ ↦ rfl, fun _ _ ↦ rfl, by simp [hσ_inl, k₁], hl_eq, hr_eq⟩

/-- Clean 2-block branch decomposition summary for an arbitrary finite tree `(T, B)` at `B.l k`. -/
theorem exists_twoBlock_branchDecomposition {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p) :
    ∃ (S₁ : Set V) (p₁ p₂ : ℕ) (B₁ : StandardBipartition (T.induce S₁) p₁) (k₁ : Fin p₁)
      (σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p),
      (T.induce S₁).IsTree ∧
      (B₁.l k₁).1 = B.l k ∧ (B₁.r k₁).1 = B.r k ∧ σ (.inl k₁) = k ∧
      (∀ i : Fin p₁, B.l (σ (.inl i)) = (B₁.l i).1) ∧
      (∀ i : Fin p₁, B.r (σ (.inl i)) = (B₁.r i).1) ∧
      ((T.induce S₁).neighborSet (B₁.l k₁)).ncard = 1 ∧
      (∀ a b : S₁, (T.induce S₁).dist a b = T.dist a.1 b.1) ∧
      (∀ i : Fin p₁, i ≠ k₁ →
        T.dist (B.l (σ (.inl i))) (B.l k) = T.dist (B.l (σ (.inl i))) (B.r k) + 1) ∧
      (∀ j : Fin p₂,
        T.dist (B.l (σ (.inr j))) (B.r k) = T.dist (B.l (σ (.inr j))) (B.l k) + 1) ∧
      (∀ {R : Type*} [CommRing R] (q : R),
        qSignedDegVec T B q (B.l k) ∘ σ =
          Sum.elim (qSignedDegVec (T.induce S₁) B₁ q (B₁.l k₁)) 0) ∧
      (∀ {R : Type*} [CommRing R] (q : R),
        ((qBipartiteLaplacian T B q).submatrix σ σ).submatrix Sum.inl Sum.inl =
          qBipartiteLaplacian (T.induce S₁) B₁ q +
            (((T.neighborSet (B.l k)).ncard - 1 : ℕ) * q ^ 2) •
              Matrix.vecMulVec (qSignedDegVec (T.induce S₁) B₁ q (B₁.l k₁)) (Pi.single k₁ 1)) ∧
      (∀ {R : Type*} [CommRing R] (q : R) (j : Fin p₂) (i : Fin p₁), i ≠ k₁ →
        (qBipartiteLaplacian T B q).submatrix σ σ (.inr j) (.inl i) = 0) := by
  classical
  obtain ⟨S₁, p₁, B₁, k₁, m, S_br, p_br, B_br, hp_br, e, σ_s, hT₁, hT_br, hkl, hkr,
      hncard, hm, he_inl, _, hσk, hl_eq, hr_eq⟩ := exists_sBranch_decomposition hT B k
  let p₂ := ∑ i : Fin m, p_br i
  let σ : Fin p₁ ⊕ Fin p₂ ≃ Fin p :=
    (Equiv.sumCongr (Equiv.refl (Fin p₁)) finSigmaFinEquiv.symm).trans
      ((branchFinEquiv p₁ p_br).trans σ_s)
  have hσ_inl : ∀ i : Fin p₁, σ (.inl i) = σ_s (branchFinEquiv p₁ p_br (.inl i)) := fun _ ↦ rfl
  have hσ_inr : ∀ j : Fin p₂,
      σ (.inr j) = σ_s (branchFinEquiv p₁ p_br (.inr (finSigmaFinEquiv.symm j))) := fun _ ↦ rfl
  have hl_inl : ∀ i : Fin p₁, B.l (σ (.inl i)) = (B₁.l i).1 := fun i ↦ by
    rw [hσ_inl, hl_eq]; simp [he_inl]
  have hr_inl : ∀ i : Fin p₁, B.r (σ (.inl i)) = (B₁.r i).1 := fun i ↦ by
    rw [hσ_inl, hr_eq]; simp [he_inl]
  have hdist_S₁ : ∀ a b : S₁, (T.induce S₁).dist a b = T.dist a.1 b.1 := fun a b ↦ by
    rw [← he_inl a, ← he_inl b, e.dist_eq]
    exact (attachBranches_dist_inl_inl hT₁ (B₁.l k₁) hT_br _ a b).symm
  have hdist_inl : ∀ i : Fin p₁, i ≠ k₁ →
      T.dist (B.l (σ (.inl i))) (B.l k) = T.dist (B.l (σ (.inl i))) (B.r k) + 1 := by
    intro i hik
    rw [hl_inl i, ← hkl, ← hkr, ← hdist_S₁ (B₁.l i) (B₁.l k₁), ← hdist_S₁ (B₁.l i) (B₁.r k₁)]
    have hns : (T.induce S₁).neighborSet (B₁.l k₁) = {B₁.r k₁} := by
      rcases Set.ncard_eq_one.mp hncard with ⟨w, hw⟩
      have hrw : B₁.r k₁ ∈ (T.induce S₁).neighborSet (B₁.l k₁) := B₁.adj_diag k₁
      rw [hw, Set.mem_singleton_iff] at hrw; rw [hw, hrw]
    obtain ⟨y, hly, q_tail, hq_eq⟩ := uniquePath_eq_cons_of_ne hT₁ (fun h ↦ hik (B₁.l_injective h))
    have hq_p := hq_eq ▸ hT₁.uniquePath_isPath (B₁.l k₁) (B₁.l i)
    obtain rfl : y = B₁.r k₁ := by
      have hm' : y ∈ (T.induce S₁).neighborSet (B₁.l k₁) := hly; rwa [hns] at hm'
    rw [SimpleGraph.dist_comm (G := T.induce S₁) (u := B₁.l i) (v := B₁.l k₁),
      SimpleGraph.dist_comm (G := T.induce S₁) (u := B₁.l i) (v := B₁.r k₁),
      dist_eq_length_uniquePath hT₁, dist_eq_length_uniquePath hT₁, hq_eq, Walk.length_cons,
      ← hT₁.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff hly q_tail).mp hq_p).1]
  have hdist_inr : ∀ j : Fin p₂,
      T.dist (B.l (σ (.inr j))) (B.r k) = T.dist (B.l (σ (.inr j))) (B.l k) + 1 := by
    intro j; rcases h_ab : finSigmaFinEquiv.symm j with ⟨a, b⟩
    have hj_l : B.l (σ (.inr j)) = e (.inr ⟨a, (B_br a).l b⟩) := by
      rw [hσ_inr, h_ab, hl_eq, attachBranchesBipartition_l_inr]
    rw [hj_l, show B.r k = e (.inl (B₁.r k₁)) from ((he_inl (B₁.r k₁)).trans hkr).symm,
      show B.l k = e (.inl (B₁.l k₁)) from ((he_inl (B₁.l k₁)).trans hkl).symm,
      e.dist_eq, e.dist_eq,
      attachBranches_dist_inr_inl hT₁ (B₁.l k₁) hT_br _ a ((B_br a).l b) (B₁.r k₁),
      attachBranches_dist_inr_inl hT₁ (B₁.l k₁) hT_br _ a ((B_br a).l b) (B₁.l k₁),
      SimpleGraph.dist_self, zero_add, dist_eq_one_iff_adj.mpr (B₁.adj_diag k₁).symm]; omega
  refine ⟨S₁, p₁, p₂, B₁, k₁, σ, hT₁, hkl, hkr, by simpa [hσ_inl] using hσk, hl_inl, hr_inl,
    hncard, hdist_S₁, hdist_inl, hdist_inr, ?_, ?_, ?_⟩
  · intro R _ q
    have hsdv := qSignedDegVec_attachBranches_l hT₁ hT_br B₁ B_br k₁ hp_br q
    have heq := qSignedDegVec_comp_iso B (attachBranchesBipartition B₁ B_br k₁ hp_br)
      e σ_s hl_eq hr_eq q (.inl (B₁.l k₁))
    rw [he_inl, hkl] at heq; ext (i | j)
    · simpa [hσ_inl] using (congrFun heq _).trans (congrFun hsdv (.inl i))
    · simpa [hσ_inr] using (congrFun heq _).trans (congrFun hsdv (.inr (finSigmaFinEquiv.symm j)))
  · intro R _ q
    have hL := qBipartiteLaplacian_submatrix_iso B (attachBranchesBipartition B₁ B_br k₁ hp_br)
      e σ_s hl_eq hr_eq q
    have hblk := (qBipartiteLaplacian_attachBranches hT₁ hT_br B₁ B_br k₁ hp_br q).1
    ext i₁ i₂
    have h1 := congrFun (congrFun hblk i₁) i₂
    have h2 := congrFun (congrFun hL (branchFinEquiv p₁ p_br (.inl i₁)))
      (branchFinEquiv p₁ p_br (.inl i₂))
    simp only [Matrix.submatrix_apply, hσ_inl] at h1 h2 ⊢; rw [h2]; simpa [hm] using h1
  · intro R _ q j i hik
    have hL := qBipartiteLaplacian_submatrix_iso B (attachBranchesBipartition B₁ B_br k₁ hp_br)
      e σ_s hl_eq hr_eq q
    let ab := finSigmaFinEquiv.symm j
    have h1 := congrFun (congrFun
      ((qBipartiteLaplacian_attachBranches hT₁ hT_br B₁ B_br k₁ hp_br q).2.2.1 ab.1) ab.2) i
    have h2 := congrFun (congrFun hL (branchFinEquiv p₁ p_br (.inr ab)))
      (branchFinEquiv p₁ p_br (.inl i))
    simp only [Matrix.submatrix_apply, hσ_inr, hσ_inl, ab] at h1 h2 ⊢
    rw [h2, h1]; simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hik]

end BranchDecomposition

/-! ### 4. Action on `Pi.single k₁ 1` when Degree is 1 -/

section DegreeOneColumn

/-- **Trunk identity**: whenever `B₁.l k₁` has degree `1` in `T₁`,
`qBipartiteLaplacian T₁ B₁ q *ᵥ Pi.single k₁ 1 =
  qSignedDegVec T₁ B₁ q (B₁.l k₁) - q ^ 2 • Pi.single k₁ 1`. -/
theorem qBipartiteLaplacian_mulVec_single_of_ncard_one {V₁ R : Type*} [CommRing R] {p₁ : ℕ}
    {T₁ : SimpleGraph V₁} (B₁ : StandardBipartition T₁ p₁) (q : R) (k₁ : Fin p₁)
    (hdeg : (T₁.neighborSet (B₁.l k₁)).ncard = 1) :
    qBipartiteLaplacian T₁ B₁ q *ᵥ Pi.single k₁ 1 =
      qSignedDegVec T₁ B₁ q (B₁.l k₁) - q ^ 2 • Pi.single k₁ 1 := by
  classical
  have hns : T₁.neighborSet (B₁.l k₁) = {B₁.r k₁} := by
    rcases Set.ncard_eq_one.mp hdeg with ⟨w, hw⟩
    have hrw : B₁.r k₁ ∈ T₁.neighborSet (B₁.l k₁) := B₁.adj_diag k₁
    rw [hw, Set.mem_singleton_iff] at hrw; rw [hw, hrw]
  ext i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hik : i = k₁
  · subst hik; rw [qBipartiteLaplacian_apply_diag, hdeg, qDeg_of_one, mul_one,
      qSignedDegVec_apply_of_mem_l_odd T₁ B₁ q (B₁.l_mem_range_l i)
        (isOddAltPath_of_matching_adj ((B₁.matching_adj_l_r i i).mpr rfl)),
      Pi.single_eq_same, mul_one]
  · have hnadj : ¬T₁.Adj (B₁.r i) (B₁.l k₁) := fun hadj ↦ by
      have hmem : B₁.r i ∈ T₁.neighborSet (B₁.l k₁) := hadj.symm
      rw [hns, Set.mem_singleton_iff] at hmem; exact hik (B₁.r_injective hmem)
    rw [Pi.single_eq_of_ne hik, mul_zero, sub_zero]
    by_cases ho : IsOddAltPath T₁ B₁.matching (B₁.r i) (B₁.l k₁)
    · rw [qBipartiteLaplacian_apply_of_odd T₁ B₁ q hik ho,
        qSignedDegVec_apply_of_mem_l_odd T₁ B₁ q (B₁.l_mem_range_l k₁)
          ((isOddAltPath_comm T₁ B₁.matching _ _).mp ho), hdeg, qDeg_of_one, mul_one]
    · by_cases he : IsEvenAltPath T₁ B₁.matching (B₁.r i) (B₁.l k₁)
      · have hno : ¬IsOddAltPath T₁ B₁.matching (B₁.l k₁) (B₁.r i) := fun h ↦
          ho ((isOddAltPath_comm T₁ B₁.matching _ _).mp h)
        have he' : IsEvenAltPath T₁ B₁.matching (B₁.l k₁) (B₁.r i) :=
          (isEvenAltPath_comm T₁ B₁.matching _ _).mp he
        rw [qBipartiteLaplacian_apply_of_even T₁ B₁ q hik ho he,
          qSignedDegVec_apply_of_mem_l T₁ B₁ q (B₁.l_mem_range_l k₁) i, hdeg, qDeg_of_one,
          mul_one]; simp only [hno, he', ↓reduceIte]
      · have hna : ¬IsAltPath T₁ B₁.matching (B₁.r i) (B₁.l k₁) := fun h ↦
          (isEvenAltPath_or_isOddAltPath_of_isAltPath h).elim he ho
        rw [qBipartiteLaplacian_apply_of_else T₁ B₁ q hik hna hnadj,
          qSignedDegVec_apply_of_mem_l_not_alt T₁ B₁ q (B₁.l_mem_range_l k₁)
            (fun h ↦ hna h.symm)]

end DegreeOneColumn

end Papers.arxiv_2309_10320
