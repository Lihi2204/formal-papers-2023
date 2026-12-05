module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07455.Bipartition.Tree

/-!
# Hierarchical Tensor Network Contraction, Forward Unfolding Rank, and Storage Bound

Formalization of binary-tree hierarchical tensor networks (`HierarchicalTensorNetwork`),
bottom-up subtree contractions (`subtreeVec`), top-down environment vectors (`envVec`),
full network contraction (`contractTensor`, `evalFHT`), the forward low-rank bipartition
unfolding theorem (`rank_bipartitionUnfold_contractTensor_le`), and the `O(d r^3)` scalar
parameter storage bound (`paramCount_le`) from Section 2.2 of Xun Tang and Lexing Ying,
*Solving high-dimensional Fokker-Planck equation with functional hierarchical tensor*.

## Main declarations

* `Papers.arxiv_2312_07455.leafRank`, `Papers.arxiv_2312_07455.rank_congr`:
  leaf bond rank accessor and congruence helper.
* `Papers.arxiv_2312_07455.HierarchicalTensorNetwork`: binary-tree hierarchical tensor network.
* `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.subtreeVec`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.envVec`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.contractTensor`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.evalFHT`:
  subtree, environment, and full FHT contractions.
* `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.rank_bipartitionUnfold_contractTensor_le`:
  every non-root dyadic unfolding of `contractTensor` has rank at most `r l k`.
* `Papers.arxiv_2312_07455.htnParamCount`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.paramCount`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.paramCount_le`:
  exact parameter count and `O(d r^3)` storage bound.

## Source correspondence

* Section 2.2: `HierarchicalTensorNetwork`, `subtreeVec`, `envVec`, `contractTensor`, `evalFHT`,
  `rank_bipartitionUnfold_contractTensor_le`, `htnParamCount`, `paramCount`, `paramCount_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_07455

section HierarchicalTensor

/-- Leaf bond rank at leaf `k : Fin (2 ^ L)` of a rank profile `r` (`0 < L`). -/
abbrev leafRank {L : ℕ} (hL : 0 < L) (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ)
    (k : Fin (2 ^ L)) : ℕ :=
  r ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ (finCongr (by rw [Nat.sub_add_cancel hL]) k)

/-- Definitional formula for `leafRank`. -/
theorem leafRank_def {L : ℕ} (hL : 0 < L) (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ)
    (k : Fin (2 ^ L)) :
    leafRank hL r k =
      r ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ (finCongr (by rw [Nat.sub_add_cancel hL]) k) := rfl

/-- Congruence lemma for dependent bond-rank profiles `r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ`.
-/
theorem rank_congr {L : ℕ} (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ)
    {l₁ l₂ : Fin L} (hl : l₁ = l₂) {k₁ : Fin (2 ^ (l₁.1 + 1))}
    {k₂ : Fin (2 ^ (l₂.1 + 1))} (hk : k₁.1 = k₂.1) : r l₁ k₁ = r l₂ k₂ := by
  subst hl
  rw [Fin.ext hk]

/-- A binary-tree hierarchical tensor network of depth `L ≥ 1` on `d = 2 ^ L` variables with
local basis size `n` and non-root bond dimensions `r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ`. -/
structure HierarchicalTensorNetwork (L n : ℕ)
    (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ) where
  /-- Depth `L ≥ 1` ensuring a root node with two branches. -/
  hL : 0 < L
  /-- Leaf cores at level `L` mapping `(i_k, θ)` to `ℝ`. -/
  leafCore : (k : Fin (2 ^ L)) → Fin n → Fin (leafRank hL r k) → ℝ
  /-- Internal transfer cores at levels `1 ≤ l + 1 < L` mapping `(α, β, θ)` to `ℝ`. -/
  internalCore : (l : Fin (L - 1)) → (k : Fin (2 ^ (l.1 + 1))) →
    Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)) →
    Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k)) →
    Fin (r ⟨l.1, by omega⟩ k) → ℝ
  /-- Root core at level `0` contracting the two level-1 bonds `(α, β)`. -/
  rootCore : Fin (r ⟨0, hL⟩ 0) → Fin (r ⟨0, hL⟩ 1) → ℝ

@[ext]
theorem HierarchicalTensorNetwork.ext {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    {htn₁ htn₂ : HierarchicalTensorNetwork L n r}
    (hleaf : htn₁.leafCore = htn₂.leafCore)
    (hint : htn₁.internalCore = htn₂.internalCore)
    (hroot : htn₁.rootCore = htn₂.rootCore) : htn₁ = htn₂ := by
  rcases htn₁ with ⟨hL₁, l₁, i₁, r₁⟩
  rcases htn₂ with ⟨hL₂, l₂, i₂, r₂⟩
  cases hleaf
  cases hint
  cases hroot
  rfl

namespace HierarchicalTensorNetwork

/-- Structural helper for `subtreeVec` by subtree height `m` (`l.1 + m + 1 = L`). -/
noncomputable def subtreeVecAux {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) :
    (m : ℕ) → (l : Fin L) → l.1 + m + 1 = L → (k : Fin (2 ^ (l.1 + 1))) →
      (Fin (2 ^ L) → Fin n) → Fin (r l k) → ℝ
  | 0, l, hm, k, I, θ =>
    have heqL : l.1 + 1 = L := by omega
    htn.leafCore (finCongr (congrArg (2 ^ ·) heqL) k) (I (finCongr (congrArg (2 ^ ·) heqL) k))
      (finCongr (rank_congr r (Fin.ext (by have := htn.hL; dsimp; omega)) (by simp)).symm θ)
  | m + 1, l, hm, k, I, θ =>
    have hlt : l.1 + 1 < L := by omega
    ∑ α : Fin (r ⟨l.1 + 1, hlt⟩ (leftChild k)),
    ∑ β : Fin (r ⟨l.1 + 1, hlt⟩ (rightChild k)),
      htn.subtreeVecAux m ⟨l.1 + 1, hlt⟩ (by dsimp; omega) (leftChild k) I α *
      htn.subtreeVecAux m ⟨l.1 + 1, hlt⟩ (by dsimp; omega) (rightChild k) I β *
      htn.internalCore ⟨l.1, by omega⟩ k α β θ

/-- Bottom-up contracted subtree vector at non-root node `(l, k)` (`l : Fin L` represents tree
level `l.1 + 1`), evaluated on multi-index `I : Fin (2 ^ L) → Fin n`. -/
noncomputable def subtreeVec {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) : Fin (r l k) → ℝ :=
  htn.subtreeVecAux (L - 1 - l.1) l (by have := l.2; omega) k I

private lemma subtreeVecAux_eq_of_eq {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (l : Fin L) (h₁ : l.1 + m₁ + 1 = L) (h₂ : l.1 + m₂ + 1 = L)
    (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin n) :
    htn.subtreeVecAux m₁ l h₁ k I = htn.subtreeVecAux m₂ l h₂ k I := by
  subst hm; rfl

/-- Recursive step equation for `subtreeVec` at an internal node `l.1 + 1 < L`. -/
theorem subtreeVec_step {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {l : Fin L} (hlt : l.1 + 1 < L)
    (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin n) (θ : Fin (r l k)) :
    htn.subtreeVec l k I θ =
      ∑ α : Fin (r ⟨l.1 + 1, hlt⟩ (leftChild k)),
      ∑ β : Fin (r ⟨l.1 + 1, hlt⟩ (rightChild k)),
        htn.subtreeVec ⟨l.1 + 1, hlt⟩ (leftChild k) I α *
        htn.subtreeVec ⟨l.1 + 1, hlt⟩ (rightChild k) I β *
        htn.internalCore ⟨l.1, by omega⟩ k α β θ := by
  rw [subtreeVec]
  have hm : L - 1 - l.1 = (L - 1 - (l.1 + 1)) + 1 := by omega
  rw [subtreeVecAux_eq_of_eq htn hm l (by omega) (by omega), subtreeVecAux]
  rfl

private lemma leafCore_congr {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (I : Fin (2 ^ L) → Fin n)
    {k₁ k₂ : Fin (2 ^ L)} (hk : k₁ = k₂)
    {θ₁ : Fin (leafRank htn.hL r k₁)} {θ₂ : Fin (leafRank htn.hL r k₂)} (hθ : θ₁.1 = θ₂.1) :
    htn.leafCore k₁ (I k₁) θ₁ = htn.leafCore k₂ (I k₂) θ₂ := by
  subst hk; rw [Fin.ext hθ]

/-- Leaf equation for `subtreeVec` when `l.1 + 1 = L`. -/
theorem subtreeVec_leaf {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (k : Fin (2 ^ L)) (I : Fin (2 ^ L) → Fin n)
    (θ : Fin (leafRank htn.hL r k)) :
    htn.subtreeVec ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
      (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) I θ =
      htn.leafCore k (I k) θ := by
  rw [subtreeVec]
  have hm : L - 1 - (⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ : Fin L).1 = 0 := by dsimp; omega
  rw [subtreeVecAux_eq_of_eq htn hm _ _ (by have := htn.hL; dsimp; omega), subtreeVecAux.eq_def]
  dsimp only
  exact leafCore_congr htn I (by ext; simp) (by simp)

/-- `subtreeVec htn l k I` depends only on coordinates inside `dyadicBlock L (l.1 + 1) l.2 k`. -/
theorem subtreeVec_eq_of_eq_on_block {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) :
    ∀ (m : ℕ) (l : Fin L), L - 1 - l.1 = m →
      ∀ (k : Fin (2 ^ (l.1 + 1))) (I₁ I₂ : Fin (2 ^ L) → Fin n),
        (∀ j ∈ dyadicBlock L (l.1 + 1) l.2 k, I₁ j = I₂ j) →
        htn.subtreeVec l k I₁ = htn.subtreeVec l k I₂ := by
  intro m
  induction m with
  | zero =>
    intro l hm k I₁ I₂ hI
    have hk_eq : l = ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ :=
      Fin.ext (by have := l.2; have := htn.hL; dsimp; omega)
    subst hk_eq
    let k' : Fin (2 ^ L) := finCongr (by rw [Nat.sub_add_cancel htn.hL]) k
    have hkk' : k = finCongr (by rw [Nat.sub_add_cancel htn.hL]) k' := by ext; simp [k']
    rw [hkk']
    have hkmem : k' ∈ dyadicBlock L ((⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt htn.hL Nat.one_pos) (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k') := by
      rw [mem_dyadicBlock]
      simp [show (⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ : Fin L).1 + 1 = L by
        have := htn.hL; dsimp; omega]
    ext θ
    exact (htn.subtreeVec_leaf k' I₁ θ).trans
      ((congrArg (fun idx ↦ htn.leafCore k' idx θ) (hI k' hkmem)).trans
        (htn.subtreeVec_leaf k' I₂ θ).symm)
  | succ m ih =>
    intro l hm k I₁ I₂ hI
    have hlt : l.1 + 1 < L := by have := l.2; omega
    let l' : Fin L := ⟨l.1 + 1, hlt⟩
    have hunion : dyadicBlock L (l.1 + 1) l.2 k =
        dyadicBlock L (l'.1 + 1) l'.2 (leftChild k) ∪
          dyadicBlock L (l'.1 + 1) l'.2 (rightChild k) :=
      dyadicBlock_eq_union_children l'.2 k
    have hL_eq := ih l' (by simp [l']; omega) (leftChild k) I₁ I₂ fun j hj ↦
      hI j (hunion ▸ Finset.mem_union_left _ hj)
    have hR_eq := ih l' (by simp [l']; omega) (rightChild k) I₁ I₂ fun j hj ↦
      hI j (hunion ▸ Finset.mem_union_right _ hj)
    ext θ
    rw [subtreeVec_step htn hlt, subtreeVec_step htn hlt, hL_eq, hR_eq]

/-- Two networks that agree on `leafCore` and on `internalCore` at all levels `≥ l.1` produce the
same `subtreeVec` at `(l, k)`. -/
theorem subtreeVec_eq_of_cores_ge_eq {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn₁ htn₂ : HierarchicalTensorNetwork L n r) (hleaf : htn₁.leafCore = htn₂.leafCore) :
    ∀ (m : ℕ) (l : Fin L), L - 1 - l.1 = m →
      (∀ l' : Fin (L - 1), l.1 ≤ l'.1 → htn₁.internalCore l' = htn₂.internalCore l') →
      ∀ (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin n),
        htn₁.subtreeVec l k I = htn₂.subtreeVec l k I := by
  intro m
  induction m with
  | zero =>
    intro l hm _ k I
    have hk_eq : l = ⟨L - 1, Nat.sub_lt htn₁.hL Nat.one_pos⟩ :=
      Fin.ext (by have := l.2; have := htn₁.hL; dsimp; omega)
    subst hk_eq
    let k' : Fin (2 ^ L) := finCongr (by rw [Nat.sub_add_cancel htn₁.hL]) k
    have hkk' : k = finCongr (by rw [Nat.sub_add_cancel htn₁.hL]) k' := by ext; simp [k']
    rw [hkk']
    ext θ
    exact (htn₁.subtreeVec_leaf k' I θ).trans
      ((congrFun (congrFun (congrFun hleaf k') (I k')) θ).trans
        (htn₂.subtreeVec_leaf k' I θ).symm)
  | succ m ih =>
    intro l hm hint k I
    have hlt : l.1 + 1 < L := by have := l.2; omega
    let l' : Fin L := ⟨l.1 + 1, hlt⟩
    have hint' : ∀ j : Fin (L - 1), l'.1 ≤ j.1 →
        htn₁.internalCore j = htn₂.internalCore j :=
      fun j hj ↦ hint j (by dsimp [l'] at hj; omega)
    have hL := ih l' (by simp [l']; omega) hint' (leftChild k) I
    have hR := ih l' (by simp [l']; omega) hint' (rightChild k) I
    have hcore : htn₁.internalCore ⟨l.1, by omega⟩ = htn₂.internalCore ⟨l.1, by omega⟩ :=
      hint ⟨l.1, by omega⟩ (le_refl _)
    ext θ
    rw [subtreeVec_step htn₁ hlt, subtreeVec_step htn₂ hlt, hL, hR, hcore]

/-- Full tensor contraction `htn.contractTensor : (Fin (2 ^ L) → Fin n) → ℝ` at the root. -/
noncomputable def contractTensor {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (I : Fin (2 ^ L) → Fin n) : ℝ :=
  ∑ α : Fin (r ⟨0, htn.hL⟩ 0), ∑ β : Fin (r ⟨0, htn.hL⟩ 1),
    htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * htn.subtreeVec ⟨0, htn.hL⟩ 1 I β * htn.rootCore α β

/-- Definitional formula for `contractTensor`. -/
theorem contractTensor_def {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (I : Fin (2 ^ L) → Fin n) :
    htn.contractTensor I =
      ∑ α : Fin (r ⟨0, htn.hL⟩ 0), ∑ β : Fin (r ⟨0, htn.hL⟩ 1),
        htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * htn.subtreeVec ⟨0, htn.hL⟩ 1 I β *
          htn.rootCore α β := rfl

/-- Functional hierarchical tensor evaluation `p(x) = ∑ I, C I * ∏ j, ψ (I j) (x j)`. -/
noncomputable def evalFHT {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (ψ : Fin n → ℝ → ℝ) (htn : HierarchicalTensorNetwork L n r)
    (x : Fin (2 ^ L) → ℝ) : ℝ :=
  functionalTensorEval ψ htn.contractTensor x

/-- Definitional formula for `evalFHT`. -/
theorem evalFHT_def {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (ψ : Fin n → ℝ → ℝ) (htn : HierarchicalTensorNetwork L n r) (x : Fin (2 ^ L) → ℝ) :
    htn.evalFHT ψ x = functionalTensorEval ψ htn.contractTensor x := rfl

/-- Parent index `k / 2` at level `m + 1` of node `k` at level `m + 2`. -/
def parentIdx {m : ℕ} (k : Fin (2 ^ (m + 2))) : Fin (2 ^ (m + 1)) :=
  ⟨k.1 / 2, by
    rw [Nat.div_lt_iff_lt_mul (by decide), mul_comm, ← pow_succ']
    exact k.2⟩

/-- `parentIdx` of a left child returns the parent index. -/
@[simp]
theorem parentIdx_leftChild {m : ℕ} (kp : Fin (2 ^ (m + 1))) :
    parentIdx (leftChild kp) = kp :=
  Fin.ext (by simp [parentIdx])

/-- `parentIdx` of a right child returns the parent index. -/
@[simp]
theorem parentIdx_rightChild {m : ℕ} (kp : Fin (2 ^ (m + 1))) :
    parentIdx (rightChild kp) = kp :=
  Fin.ext (by simp [parentIdx]; omega)

/-- Structural helper for `envVec` by node level `m < L`. -/
noncomputable def envVecAux {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) :
    (m : ℕ) → (hm : m < L) → (k : Fin (2 ^ (m + 1))) →
      (Fin (2 ^ L) → Fin n) → Fin (r ⟨m, hm⟩ k) → ℝ
  | 0, hm, k, I, θ =>
    if hk0 : k.1 = 0 then
      ∑ β : Fin (r ⟨0, htn.hL⟩ 1),
        htn.subtreeVec ⟨0, htn.hL⟩ 1 I β *
          htn.rootCore (finCongr (rank_congr r rfl (by simp [hk0])) θ) β
    else
      ∑ α : Fin (r ⟨0, htn.hL⟩ 0),
        htn.subtreeVec ⟨0, htn.hL⟩ 0 I α *
          htn.rootCore α (finCongr (rank_congr r rfl (by
            have hk2 := k.2; simp only [zero_add, pow_one] at hk2
            simp [show k.1 = 1 by omega])) θ)
  | m + 1, hm, k, I, θ =>
    if hpar : k.1 % 2 = 0 then
      ∑ β : Fin (r ⟨m + 1, hm⟩ (rightChild (parentIdx k))),
        ∑ γ : Fin (r ⟨m, Nat.lt_of_succ_lt hm⟩ (parentIdx k)),
          htn.subtreeVec ⟨m + 1, hm⟩ (rightChild (parentIdx k)) I β *
            htn.internalCore ⟨m, by omega⟩ (parentIdx k)
              (finCongr (rank_congr r rfl (by simp [parentIdx]; omega)) θ) β γ *
            htn.envVecAux m (Nat.lt_of_succ_lt hm) (parentIdx k) I γ
    else
      ∑ α : Fin (r ⟨m + 1, hm⟩ (leftChild (parentIdx k))),
        ∑ γ : Fin (r ⟨m, Nat.lt_of_succ_lt hm⟩ (parentIdx k)),
          htn.subtreeVec ⟨m + 1, hm⟩ (leftChild (parentIdx k)) I α *
            htn.internalCore ⟨m, by omega⟩ (parentIdx k) α
              (finCongr (rank_congr r rfl (by simp [parentIdx]; omega)) θ) γ *
            htn.envVecAux m (Nat.lt_of_succ_lt hm) (parentIdx k) I γ

/-- Top-down contracted environment vector `C_f(θ, i_f)` for non-root node `(l, k)`. -/
noncomputable def envVec {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) : Fin (r l k) → ℝ :=
  htn.envVecAux l.1 l.2 k I

/-- `envVec` at level `0` (`k = 0`). -/
theorem envVec_zero_left {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (I : Fin (2 ^ L) → Fin n)
    (α : Fin (r ⟨0, htn.hL⟩ 0)) :
    htn.envVec ⟨0, htn.hL⟩ 0 I α =
      ∑ β : Fin (r ⟨0, htn.hL⟩ 1), htn.subtreeVec ⟨0, htn.hL⟩ 1 I β * htn.rootCore α β := by
  simp [envVec, envVecAux]

/-- `envVec` at level `0` (`k = 1`). -/
theorem envVec_zero_right {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (I : Fin (2 ^ L) → Fin n)
    (β : Fin (r ⟨0, htn.hL⟩ 1)) :
    htn.envVec ⟨0, htn.hL⟩ 1 I β =
      ∑ α : Fin (r ⟨0, htn.hL⟩ 0), htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * htn.rootCore α β := by
  simp [envVec, envVecAux]

private lemma envVecAux_succ_left_gen {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {m : ℕ} (hm1 : m + 1 < L)
    (k : Fin (2 ^ (m + 2))) (hk : k.1 % 2 = 0)
    (q : Fin (2 ^ (m + 1))) (hq : q = parentIdx k)
    (I : Fin (2 ^ L) → Fin n) (α : Fin (r ⟨m + 1, hm1⟩ k)) :
    htn.envVecAux (m + 1) hm1 k I α =
      ∑ β : Fin (r ⟨m + 1, hm1⟩ (rightChild q)),
        ∑ θ : Fin (r ⟨m, Nat.lt_of_succ_lt hm1⟩ q),
          htn.subtreeVec ⟨m + 1, hm1⟩ (rightChild q) I β *
            htn.internalCore ⟨m, by omega⟩ q
              (finCongr (rank_congr r rfl (by simp [hq, parentIdx]; omega)) α) β θ *
            htn.envVecAux m (Nat.lt_of_succ_lt hm1) q I θ := by
  subst hq
  rw [envVecAux, dite_eq_left hk]

/-- `envVec` step formula for a left child `leftChild kp` at level `m + 1`. -/
theorem envVec_leftChild {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {m : ℕ} (hm1 : m + 1 < L)
    (kp : Fin (2 ^ (m + 1))) (I : Fin (2 ^ L) → Fin n)
    (α : Fin (r ⟨m + 1, hm1⟩ (leftChild kp))) :
    htn.envVec ⟨m + 1, hm1⟩ (leftChild kp) I α =
      ∑ β : Fin (r ⟨m + 1, hm1⟩ (rightChild kp)),
        ∑ θ : Fin (r ⟨m, Nat.lt_of_succ_lt hm1⟩ kp),
          htn.subtreeVec ⟨m + 1, hm1⟩ (rightChild kp) I β *
            htn.internalCore ⟨m, by omega⟩ kp α β θ *
            htn.envVec ⟨m, Nat.lt_of_succ_lt hm1⟩ kp I θ :=
  htn.envVecAux_succ_left_gen hm1 (leftChild kp) (by simp) kp
    (parentIdx_leftChild kp).symm I α

private lemma envVecAux_succ_right_gen {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {m : ℕ} (hm1 : m + 1 < L)
    (k : Fin (2 ^ (m + 2))) (hk : ¬ k.1 % 2 = 0)
    (q : Fin (2 ^ (m + 1))) (hq : q = parentIdx k)
    (I : Fin (2 ^ L) → Fin n) (β : Fin (r ⟨m + 1, hm1⟩ k)) :
    htn.envVecAux (m + 1) hm1 k I β =
      ∑ α : Fin (r ⟨m + 1, hm1⟩ (leftChild q)),
        ∑ θ : Fin (r ⟨m, Nat.lt_of_succ_lt hm1⟩ q),
          htn.subtreeVec ⟨m + 1, hm1⟩ (leftChild q) I α *
            htn.internalCore ⟨m, by omega⟩ q α
              (finCongr (rank_congr r rfl (by simp [hq, parentIdx]; omega)) β) θ *
            htn.envVecAux m (Nat.lt_of_succ_lt hm1) q I θ := by
  subst hq
  rw [envVecAux, dite_eq_right hk]

/-- `envVec` step formula for a right child `rightChild kp` at level `m + 1`. -/
theorem envVec_rightChild {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {m : ℕ} (hm1 : m + 1 < L)
    (kp : Fin (2 ^ (m + 1))) (I : Fin (2 ^ L) → Fin n)
    (β : Fin (r ⟨m + 1, hm1⟩ (rightChild kp))) :
    htn.envVec ⟨m + 1, hm1⟩ (rightChild kp) I β =
      ∑ α : Fin (r ⟨m + 1, hm1⟩ (leftChild kp)),
        ∑ θ : Fin (r ⟨m, Nat.lt_of_succ_lt hm1⟩ kp),
          htn.subtreeVec ⟨m + 1, hm1⟩ (leftChild kp) I α *
            htn.internalCore ⟨m, by omega⟩ kp α β θ *
            htn.envVec ⟨m, Nat.lt_of_succ_lt hm1⟩ kp I θ :=
  htn.envVecAux_succ_right_gen hm1 (rightChild kp) (by simp) kp
    (parentIdx_rightChild kp).symm I β

/-- `envVec htn l k I` depends only on coordinates in `(dyadicBlock L (l.1 + 1) l.2 k)ᶜ`. -/
theorem envVec_eq_of_eq_on_compl {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) :
    ∀ (m : ℕ) (l : Fin L), l.1 = m →
      ∀ (k : Fin (2 ^ (l.1 + 1))) (I₁ I₂ : Fin (2 ^ L) → Fin n),
        (∀ j ∈ (dyadicBlock L (l.1 + 1) l.2 k)ᶜ, I₁ j = I₂ j) →
        htn.envVec l k I₁ = htn.envVec l k I₂ := by
  intro m
  induction m with
  | zero =>
    intro l hm k I₁ I₂ hI
    have hl0 : l = ⟨0, htn.hL⟩ := Fin.ext hm
    subst hl0
    have hdisj : ∀ (k' : Fin 2), k' ≠ k →
        dyadicBlock L 1 htn.hL k' ⊆ (dyadicBlock L 1 htn.hL k)ᶜ := by
      intro k' hk' j hj
      rw [Finset.mem_compl]
      exact fun hj' ↦ Finset.disjoint_left.mp (disjoint_dyadicBlock htn.hL hk'.symm) hj' hj
    ext θ
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      rw [envVec_zero_left, envVec_zero_left]
      have hsub := htn.subtreeVec_eq_of_eq_on_block (L - 1) ⟨0, htn.hL⟩ rfl 1 I₁ I₂
        fun j hj ↦ hI j (hdisj 1 (fun h ↦ absurd (congrArg Fin.val h) (by omega)) hj)
      rw [hsub]
    · have hk1 : k.1 = 1 := by have := k.2; simp only [zero_add, pow_one] at this; omega
      have hk_eq : k = 1 := Fin.ext hk1
      subst hk_eq
      rw [envVec_zero_right, envVec_zero_right]
      have hsub := htn.subtreeVec_eq_of_eq_on_block (L - 1) ⟨0, htn.hL⟩ rfl 0 I₁ I₂
        fun j hj ↦ hI j (hdisj 0 (fun h ↦ absurd (congrArg Fin.val h) (by omega)) hj)
      rw [hsub]
  | succ m ih =>
    intro l hm k I₁ I₂ hI
    have hm1 : m + 1 < L := hm ▸ l.2
    have hl_eq : l = ⟨m + 1, hm1⟩ := Fin.ext hm
    subst hl_eq
    let l' : Fin L := ⟨m, Nat.lt_of_succ_lt hm1⟩
    have hpow_l : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
    let kp : Fin (2 ^ (m + 1)) := ⟨k.1 / 2, by
      rw [Nat.div_lt_iff_lt_mul (by decide), mul_comm, ← hpow_l]
      exact k.2⟩
    have hunion : dyadicBlock L (l'.1 + 1) l'.2 kp =
        dyadicBlock L (m + 1 + 1) hm1 (leftChild kp) ∪
          dyadicBlock L (m + 1 + 1) hm1 (rightChild kp) :=
      dyadicBlock_eq_union_children hm1 kp
    have hcompl : (dyadicBlock L (l'.1 + 1) l'.2 kp)ᶜ ⊆
        (dyadicBlock L (m + 1 + 1) hm1 k)ᶜ := by
      intro j hj
      rw [Finset.mem_compl] at hj ⊢
      intro hjk
      apply hj
      rw [hunion, Finset.mem_union]
      by_cases hpar : k.1 % 2 = 0
      · exact Or.inl (by
          have hk_eq : leftChild kp = k := Fin.ext (by simp [kp]; omega)
          rwa [hk_eq])
      · exact Or.inr (by
          have hk_eq : rightChild kp = k := Fin.ext (by simp [kp]; omega)
          rwa [hk_eq])
    have henv_eq : htn.envVec l' kp I₁ = htn.envVec l' kp I₂ :=
      ih l' rfl kp I₁ I₂ fun j hj ↦ hI j (hcompl hj)
    by_cases hpar : k.1 % 2 = 0
    · have hk_eq : k = leftChild kp := Fin.ext (by simp [kp]; omega)
      rw [hk_eq]
      have hsib : dyadicBlock L (m + 1 + 1) hm1 (rightChild kp) ⊆
          (dyadicBlock L (m + 1 + 1) hm1 (leftChild kp))ᶜ := by
        intro j hj
        rw [Finset.mem_compl]
        exact fun hj' ↦ Finset.disjoint_left.mp
          (disjoint_dyadicBlock_children hm1 kp) hj' hj
      have hsub := htn.subtreeVec_eq_of_eq_on_block (L - 1 - (m + 1)) ⟨m + 1, hm1⟩ rfl
        (rightChild kp) I₁ I₂ fun j hj ↦ hI j (by simpa [hk_eq] using hsib hj)
      ext α
      rw [envVec_leftChild, envVec_leftChild, hsub, henv_eq]
    · have hk_eq : k = rightChild kp := Fin.ext (by simp [kp]; omega)
      rw [hk_eq]
      have hsib : dyadicBlock L (m + 1 + 1) hm1 (leftChild kp) ⊆
          (dyadicBlock L (m + 1 + 1) hm1 (rightChild kp))ᶜ := by
        intro j hj
        rw [Finset.mem_compl]
        exact fun hj' ↦ Finset.disjoint_left.mp
          (disjoint_dyadicBlock_children hm1 kp).symm hj' hj
      have hsub := htn.subtreeVec_eq_of_eq_on_block (L - 1 - (m + 1)) ⟨m + 1, hm1⟩ rfl
        (leftChild kp) I₁ I₂ fun j hj ↦ hI j (by simpa [hk_eq] using hsib hj)
      ext β
      rw [envVec_rightChild, envVec_rightChild, hsub, henv_eq]

/-- Splitting contraction at any non-root node `(l, k)`:
`htn.contractTensor I = ∑ θ, htn.subtreeVec l k I θ * htn.envVec l k I θ`. -/
theorem contractTensor_eq_sum_subtreeVec_mul_envVec {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) :
    ∀ (m : ℕ) (l : Fin L), l.1 = m →
      ∀ (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin n),
        htn.contractTensor I = ∑ θ : Fin (r l k), htn.subtreeVec l k I θ * htn.envVec l k I θ := by
  intro m
  induction m with
  | zero =>
    intro l hm k I
    have hl0 : l = ⟨0, htn.hL⟩ := Fin.ext hm
    subst hl0
    rw [contractTensor_def]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [envVec_zero_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    · have hk1 : k.1 = 1 := by
        have hk2 := k.2
        simp only [zero_add, pow_one] at hk2
        omega
      have hk_eq : k = 1 := Fin.ext hk1
      subst hk_eq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [envVec_zero_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
  | succ m ih =>
    intro l hm k I
    have hm1 : m + 1 < L := hm ▸ l.2
    have hl_eq : l = ⟨m + 1, hm1⟩ := Fin.ext hm
    subst hl_eq
    let l' : Fin L := ⟨m, Nat.lt_of_succ_lt hm1⟩
    have hpow_l : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
    let kp : Fin (2 ^ (m + 1)) := ⟨k.1 / 2, by
      rw [Nat.div_lt_iff_lt_mul (by decide), mul_comm, ← hpow_l]
      exact k.2⟩
    have hparent := ih l' rfl kp I
    have hstep (θ : Fin (r l' kp)) :
        htn.subtreeVec l' kp I θ =
          ∑ α : Fin (r ⟨m + 1, hm1⟩ (leftChild kp)),
          ∑ β : Fin (r ⟨m + 1, hm1⟩ (rightChild kp)),
            htn.subtreeVec ⟨m + 1, hm1⟩ (leftChild kp) I α *
            htn.subtreeVec ⟨m + 1, hm1⟩ (rightChild kp) I β *
            htn.internalCore ⟨m, by omega⟩ kp α β θ :=
      htn.subtreeVec_step (l := l') hm1 kp I θ
    simp_rw [hstep, Finset.sum_mul] at hparent
    rw [hparent]
    by_cases hpar : k.1 % 2 = 0
    · have hk_eq : k = leftChild kp := Fin.ext (by simp [kp]; omega)
      rw [hk_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [envVec_leftChild, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ ↦ by ring
    · have hk_eq : k = rightChild kp := Fin.ext (by simp [kp]; omega)
      rw [hk_eq, Finset.sum_comm]
      have hswap :
          (∑ α : Fin (r ⟨m + 1, hm1⟩ (leftChild kp)),
            ∑ θ : Fin (r l' kp),
              (∑ β : Fin (r ⟨m + 1, hm1⟩ (rightChild kp)),
                htn.subtreeVec ⟨m + 1, hm1⟩ (leftChild kp) I α *
                  htn.subtreeVec ⟨m + 1, hm1⟩ (rightChild kp) I β *
                  htn.internalCore ⟨m, by omega⟩ kp α β θ *
                  htn.envVec l' kp I θ)) =
          ∑ β : Fin (r ⟨m + 1, hm1⟩ (rightChild kp)),
            ∑ α : Fin (r ⟨m + 1, hm1⟩ (leftChild kp)),
              ∑ θ : Fin (r l' kp),
                htn.subtreeVec ⟨m + 1, hm1⟩ (leftChild kp) I α *
                  htn.subtreeVec ⟨m + 1, hm1⟩ (rightChild kp) I β *
                  htn.internalCore ⟨m, by omega⟩ kp α β θ *
                  htn.envVec l' kp I θ := by
        calc
          _ = ∑ α : Fin (r ⟨m + 1, hm1⟩ (leftChild kp)),
                ∑ β : Fin (r ⟨m + 1, hm1⟩ (rightChild kp)),
                  ∑ θ : Fin (r l' kp),
                    htn.subtreeVec ⟨m + 1, hm1⟩ (leftChild kp) I α *
                      htn.subtreeVec ⟨m + 1, hm1⟩ (rightChild kp) I β *
                      htn.internalCore ⟨m, by omega⟩ kp α β θ *
                      htn.envVec l' kp I θ :=
            Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [envVec_rightChild, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ ↦ by ring

/-- Three-way internal node contraction formula (`\eqref{eqn: unsketched linear system for G}`).
-/
theorem contractTensor_eq_sum_internalCore {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) :
    htn.contractTensor I =
      ∑ α : Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)),
      ∑ β : Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k)),
      ∑ θ : Fin (r ⟨l.1, by omega⟩ k),
        htn.subtreeVec ⟨l.1 + 1, by omega⟩ (leftChild k) I α *
        htn.subtreeVec ⟨l.1 + 1, by omega⟩ (rightChild k) I β *
        htn.internalCore l k α β θ *
        htn.envVec ⟨l.1, by omega⟩ k I θ := by
  have hl2 := l.2
  have hl1 : (⟨l.1, by omega⟩ : Fin L).1 + 1 < L := by dsimp; omega
  rw [htn.contractTensor_eq_sum_subtreeVec_mul_envVec l.1 ⟨l.1, by omega⟩ rfl k I]
  have hstep (θ : Fin (r ⟨l.1, by omega⟩ k)) :=
    htn.subtreeVec_step (l := ⟨l.1, by omega⟩) hl1 k I θ
  simp_rw [hstep, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]

/-- Low-rank unfolding theorem (forward direction): every non-root dyadic bipartition unfolding
of `htn.contractTensor` has rank at most the corresponding bond dimension `r l k`. -/
theorem rank_bipartitionUnfold_contractTensor_le {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
    (bipartitionUnfold (dyadicBlock L (l.1 + 1) l.2 k) htn.contractTensor).rank ≤ r l k := by
  let S := dyadicBlock L (l.1 + 1) l.2 k
  obtain ⟨j₀, hj₀⟩ := dyadicBlock_nonempty L (l.1 + 1) l.2 k
  rw [rank_bipartitionUnfold_le_iff_exists_sum]
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun u _ ↦ Fin.elim0 (u ⟨j₀, hj₀⟩), fun _ _ ↦ 0, fun I ↦ Fin.elim0 (I j₀)⟩
  · let defIdx : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let C_bar : (S → Fin n) → Fin (r l k) → ℝ :=
      fun u θ ↦ htn.subtreeVec l k (glueSubvec S u (fun _ ↦ defIdx)) θ
    let C_rest : Fin (r l k) → ((Sᶜ : Finset (Fin (2 ^ L))) → Fin n) → ℝ :=
      fun θ v ↦ htn.envVec l k (glueSubvec S (fun _ ↦ defIdx) v) θ
    refine ⟨C_bar, C_rest, fun I ↦ ?_⟩
    rw [htn.contractTensor_eq_sum_subtreeVec_mul_envVec l.1 l rfl k I]
    refine Finset.sum_congr rfl fun θ _ ↦ congrArg₂ (· * ·) ?_ ?_
    · have hsub := htn.subtreeVec_eq_of_eq_on_block (L - 1 - l.1) l rfl k I
        (glueSubvec S (subvec S I) (fun _ ↦ defIdx))
        fun j hj ↦ (glueSubvec_of_mem S (subvec S I) _ hj).symm
      exact congrFun hsub θ
    · have henv := htn.envVec_eq_of_eq_on_compl l.1 l rfl k I
        (glueSubvec S (fun _ ↦ defIdx) (subvec Sᶜ I))
        fun j hj ↦ (glueSubvec_of_not_mem S _ (subvec Sᶜ I) (Finset.mem_compl.mp hj)).symm
      exact congrFun henv θ

/-- Scalar parameter count of a bond-rank profile `r` of depth `L ≥ 1` and basis size `n`. -/
def htnParamCount (L n : ℕ) (hL : 0 < L) (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ) : ℕ :=
  (∑ k : Fin (2 ^ L), n * leafRank hL r k) +
    (∑ l : Fin (L - 1), ∑ k : Fin (2 ^ (l.1 + 1)),
      r ⟨l.1 + 1, by omega⟩ (leftChild k) * r ⟨l.1 + 1, by omega⟩ (rightChild k) *
        r ⟨l.1, by omega⟩ k) +
    r ⟨0, hL⟩ 0 * r ⟨0, hL⟩ 1

/-- Definitional formula for `htnParamCount`. -/
theorem htnParamCount_def (L n : ℕ) (hL : 0 < L)
    (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ) :
    htnParamCount L n hL r =
      (∑ k : Fin (2 ^ L), n * leafRank hL r k) +
        (∑ l : Fin (L - 1), ∑ k : Fin (2 ^ (l.1 + 1)),
          r ⟨l.1 + 1, by omega⟩ (leftChild k) * r ⟨l.1 + 1, by omega⟩ (rightChild k) *
            r ⟨l.1, by omega⟩ k) +
        r ⟨0, hL⟩ 0 * r ⟨0, hL⟩ 1 := rfl

/-- Exact scalar parameter count of a `HierarchicalTensorNetwork`. -/
def paramCount {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) : ℕ :=
  htnParamCount L n htn.hL r

/-- Definitional formula for `paramCount`. -/
theorem paramCount_def {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) :
    htn.paramCount = htnParamCount L n htn.hL r := rfl

private lemma sum_two_pow_succ (m : ℕ) :
    1 + ∑ l : Fin m, 2 ^ (l.1 + 1) = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have hsucc : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
    omega

/-- Exact internal-plus-root parameter count bound `(2 ^ L - 1) * r_max ^ 3`. -/
theorem htnParamCount_internal_root_le {L : ℕ} (hL : 0 < L)
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ} {r_max : ℕ}
    (hr : ∀ l k, r l k ≤ r_max) :
    (∑ l : Fin (L - 1), ∑ k : Fin (2 ^ (l.1 + 1)),
      r ⟨l.1 + 1, by omega⟩ (leftChild k) * r ⟨l.1 + 1, by omega⟩ (rightChild k) *
        r ⟨l.1, by omega⟩ k) + r ⟨0, hL⟩ 0 * r ⟨0, hL⟩ 1 ≤ (2 ^ L - 1) * r_max ^ 3 := by
  have hint :
      (∑ l : Fin (L - 1), ∑ k : Fin (2 ^ (l.1 + 1)),
        r ⟨l.1 + 1, by omega⟩ (leftChild k) * r ⟨l.1 + 1, by omega⟩ (rightChild k) *
          r ⟨l.1, by omega⟩ k) ≤ (∑ l : Fin (L - 1), 2 ^ (l.1 + 1)) * r_max ^ 3 := by
    calc (∑ l : Fin (L - 1), ∑ k : Fin (2 ^ (l.1 + 1)),
          r ⟨l.1 + 1, by omega⟩ (leftChild k) * r ⟨l.1 + 1, by omega⟩ (rightChild k) *
            r ⟨l.1, by omega⟩ k)
        ≤ ∑ l : Fin (L - 1), ∑ _k : Fin (2 ^ (l.1 + 1)), r_max ^ 3 := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          calc r ⟨l.1 + 1, by omega⟩ (leftChild k) * r ⟨l.1 + 1, by omega⟩ (rightChild k) *
                r ⟨l.1, by omega⟩ k
              ≤ r_max * r_max * r_max := Nat.mul_le_mul
                (Nat.mul_le_mul (hr _ _) (hr _ _)) (hr _ _)
            _ = r_max ^ 3 := by ring
      _ = (∑ l : Fin (L - 1), 2 ^ (l.1 + 1)) * r_max ^ 3 := by
          simp [Finset.sum_mul]
  have hroot : r ⟨0, hL⟩ 0 * r ⟨0, hL⟩ 1 ≤ r_max ^ 3 := by
    calc r ⟨0, hL⟩ 0 * r ⟨0, hL⟩ 1 ≤ r_max * r_max := Nat.mul_le_mul (hr _ _) (hr _ _)
      _ ≤ r_max * r_max * r_max := by
          by_cases h0 : r_max = 0
          · simp [h0]
          · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
      _ = r_max ^ 3 := by ring
  have hgeom : 1 + ∑ l : Fin (L - 1), 2 ^ (l.1 + 1) = 2 ^ L - 1 := by
    have hs := sum_two_pow_succ (L - 1)
    rwa [Nat.sub_add_cancel hL] at hs
  calc _ ≤ (∑ l : Fin (L - 1), 2 ^ (l.1 + 1)) * r_max ^ 3 + r_max ^ 3 := Nat.add_le_add hint hroot
    _ = (1 + ∑ l : Fin (L - 1), 2 ^ (l.1 + 1)) * r_max ^ 3 := by ring
    _ = (2 ^ L - 1) * r_max ^ 3 := by rw [hgeom]

/-- Sharp `O(d r^3)` parameter storage bound for a hierarchical tensor network with `d = 2 ^ L`. -/
theorem paramCount_le_sub_one {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {r_max : ℕ} (hr : ∀ l k, r l k ≤ r_max) :
    htn.paramCount ≤ 2 ^ L * n * r_max + (2 ^ L - 1) * r_max ^ 3 := by
  have hleaf : ∑ k : Fin (2 ^ L), n * leafRank htn.hL r k ≤ 2 ^ L * n * r_max := by
    calc ∑ k : Fin (2 ^ L), n * leafRank htn.hL r k
        ≤ ∑ _k : Fin (2 ^ L), n * r_max :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left n (hr _ _)
      _ = 2 ^ L * n * r_max := by simp [mul_assoc]
  have hir := htnParamCount_internal_root_le htn.hL hr
  rw [paramCount_def, htnParamCount_def, add_assoc]
  exact Nat.add_le_add hleaf hir

/-- `O(d r^3)` parameter storage bound: `paramCount ≤ 2 ^ L * n * r_max + 2 ^ L * r_max ^ 3`. -/
theorem paramCount_le {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) {r_max : ℕ} (hr : ∀ l k, r l k ≤ r_max) :
    htn.paramCount ≤ 2 ^ L * n * r_max + 2 ^ L * r_max ^ 3 := by
  have h1 := htn.paramCount_le_sub_one hr
  have h2 : (2 ^ L - 1) * r_max ^ 3 ≤ 2 ^ L * r_max ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

end HierarchicalTensorNetwork

end HierarchicalTensor

end Papers.arxiv_2312_07455
