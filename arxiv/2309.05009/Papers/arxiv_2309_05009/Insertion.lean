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

public import Papers.arxiv_2309_05009.QuotientRefinement

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Insertion of Adjacency Matrices: Decomposing Maps, Equivariance, and Connectedness

Formalizes the first part of Section 3 of Zhou Mai (`arXiv:2309.05009v1`): integer and multi-index
decomposing maps, single-vertex and multi-vertex insertion for ordinary and extended adjacency
matrices (Definition 3.1 and Remark 3.1(1)), sequential vs. simultaneous insertion, permutation and
isomorphism equivariance (Proposition 3.1), and preservation of connectedness (Proposition 3.2).

## Main declarations

- `Papers.arxiv_2309_05009.DecompMap`, `NatDecompMap`, `VecDecompMap`, `SingleDecompMap`,
  `ExtSingleDecompMap`, `MultiDecompMap`, `ExtMultiDecompMap`, `SeqDecompMap`: decomposing maps
  with `Fintype` instances and canonical sequential-to-simultaneous equivalence.
- `Papers.arxiv_2309_05009.SymMat.insertSingle`, `SymMat.finInsertSingle`,
  `ExtSymMat.insertSingle`, `ExtSymMat.finInsertSingle`, `SymMat.insertMulti`,
  `ExtSymMat.insertMulti`, `SymMat.insertSeq`, `ExtSymMat.insertSeq`: Definition 3.1 (Eqs.
  (3.1)–(3.4)).
- `Papers.arxiv_2309_05009.prop_3_1_permAct_insertSingle`, `MatrixIso.insertSingleIso`,
  `MatrixIso.insertMultiIso`: Proposition 3.1 (Equation (3.5)).
- `Papers.arxiv_2309_05009.prop_3_2_insertSingle_isConn`, `prop_3_2_finInsertSingle_isConn`,
  `SymMat.insertMulti_isConn`: Proposition 3.2.

## Source correspondence

Formalizes Definition 3.1, Remark 3.1(1), and Propositions 3.1–3.2 (Equations (3.1)–(3.5)) of Zhou
Mai, *Dual of the Hopf Algebra Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`
(`main.tex`, lines 1890–2395). Componentwise splitting, duality
with contraction, and iterated-insertion associativity (Remark 3.1(2), Lemma 3.1, Propositions
3.3–3.6, Remark 3.2) appear in `InsertionDuality.lean` and `InsertionAssoc.lean`.

## Formalization Notes

1. Definition 3.1(2) (`main.tex`:2041–2054) writes sequential insertion at original indices
   `i_1, …, i_k ∈ [m]`; in `Fin` coordinates inserting `N_1` shifts indices `> i_1` by `n_1 - 1`.
   Formalized coordinate-free via both simultaneous `insertMulti` and sequential `insertSeq`
   tracking uninserted vertices of `M`, proved canonically equivalent (`insertSeqIsoMulti`).
-/

public section

namespace Papers.arxiv_2309_05009

universe u v

open scoped BigOperators

/-! ### Integer and multi-index decomposing maps (`main.tex` lines 1898–1932) -/

/-- A decomposing map of `a : ℕ` across a finite type `W`: `f : W → ℕ` with `∑ w, f w = a`. -/
@[ext]
structure DecompMap (W : Type*) [Fintype W] (a : ℕ) where
  /-- Component values of the decomposition. -/
  toFun : W → ℕ
  /-- Sum of components equals `a`. -/
  sum_eq : ∑ w : W, toFun w = a

/-- Concrete `l`-part decomposing tuple `(a₁, …, a_l) ∈ ℕ^l` (`main.tex` lines 1903–1908). -/
abbrev NatDecompMap (l : ℕ) (a : ℕ) : Type := DecompMap (Fin l) a

/-- Multi-index decomposing matrix `(a_{ij})_{k × l}` with row sums `m i`
(`main.tex` L1912–1931). -/
abbrev VecDecompMap (k l : ℕ) (m : Fin k → ℕ) : Type := ∀ i : Fin k, NatDecompMap l (m i)

noncomputable instance DecompMap.instFintype (W : Type*) [Fintype W] (a : ℕ) :
    Fintype (DecompMap W a) := by
  classical
  refine Fintype.ofEquiv {g : W → Fin (a + 1) // ∑ w : W, (g w).val = a}
    { toFun := fun g ↦ ⟨fun w ↦ (g.1 w).val, g.2⟩
      invFun := fun f ↦ ⟨fun w ↦ ⟨f.toFun w, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)).trans_eq
          f.sum_eq)⟩, f.sum_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-! ### Single-vertex decomposing maps and insertion (`main.tex` Def. 3.1(1), Eqs. (3.1)–(3.2)) -/

/-- Coordinate-free decomposing map `ι` at vertex `v₀ : V` of `M : SymMat V` across `W`. -/
@[ext]
structure SingleDecompMap {V W : Type*} [Fintype W] (M : SymMat V) (v₀ : V) where
  /-- Split edge multiplicities between `u ≠ v₀` and `w : W`. -/
  split : {u : V // u ≠ v₀} → W → ℕ
  /-- Row-sum identity recovering column `v₀` of `M`. -/
  sum_split : ∀ u : {u : V // u ≠ v₀}, ∑ w : W, split u w = M.mat u.1 v₀

noncomputable instance SingleDecompMap.instFintype {V W : Type*} [Fintype V] [Fintype W]
    (M : SymMat V) (v₀ : V) : Fintype (SingleDecompMap (W := W) M v₀) := by
  classical
  refine Fintype.ofEquiv (∀ u : {u : V // u ≠ v₀}, DecompMap W (M.mat u.1 v₀))
    { toFun := fun f ↦ ⟨fun u w ↦ (f u).toFun w, fun u ↦ (f u).sum_eq⟩
      invFun := fun ι u ↦ ⟨ι.split u, ι.sum_split u⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

lemma SingleDecompMap.nonempty_of_nonempty {V W : Type*} [Fintype W] [Nonempty W]
    (M : SymMat V) (v₀ : V) : Nonempty (SingleDecompMap (W := W) M v₀) := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty W›
  exact ⟨⟨fun u w ↦ if w = w₀ then M.mat u.1 v₀ else 0, fun _ ↦ by simp⟩⟩

/-- Vertex type `W ⊕ {u : V // u ≠ v₀}` of `(N ↪_{(v₀, ι)} M)`. -/
abbrev SingleInsertVert (V W : Type*) (v₀ : V) : Type _ := W ⊕ {u : V // u ≠ v₀}

/-- Coordinate-free single-vertex insertion `(N ↪_{(v₀, ι)} M)` (`main.tex` Def. 3.1(1)). -/
def SymMat.insertSingle {V W : Type*} [Fintype W] (M : SymMat V) (N : SymMat W)
    (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) : SymMat (SingleInsertVert V W v₀) where
  mat := Matrix.of fun x y ↦ match x, y with
    | Sum.inl w₁, Sum.inl w₂ => N.mat w₁ w₂
    | Sum.inl w, Sum.inr u => ι.split u w
    | Sum.inr u, Sum.inl w => ι.split u w
    | Sum.inr u₁, Sum.inr u₂ => M.mat u₁.1 u₂.1
  isSymm := by ext x y; cases x <;> cases y <;> simp [N.mat_symm, M.mat_symm]
  diag_zero x := by cases x with | inl w => exact N.diag_zero w | inr u => exact M.diag_zero u.1

namespace SymMat

@[simp] lemma insertSingle_mat_inl_inl {V W : Type*} [Fintype W] (M : SymMat V) (N : SymMat W)
    (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) (w₁ w₂ : W) :
    (M.insertSingle N v₀ ι).mat (Sum.inl w₁) (Sum.inl w₂) = N.mat w₁ w₂ := by rfl

@[simp] lemma insertSingle_mat_inl_inr {V W : Type*} [Fintype W] (M : SymMat V) (N : SymMat W)
    (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) (w : W) (u : {u : V // u ≠ v₀}) :
    (M.insertSingle N v₀ ι).mat (Sum.inl w) (Sum.inr u) = ι.split u w := by rfl

@[simp] lemma insertSingle_mat_inr_inl {V W : Type*} [Fintype W] (M : SymMat V) (N : SymMat W)
    (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) (u : {u : V // u ≠ v₀}) (w : W) :
    (M.insertSingle N v₀ ι).mat (Sum.inr u) (Sum.inl w) = ι.split u w := by rfl

@[simp] lemma insertSingle_mat_inr_inr {V W : Type*} [Fintype W] (M : SymMat V) (N : SymMat W)
    (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) (u₁ u₂ : {u : V // u ≠ v₀}) :
    (M.insertSingle N v₀ ι).mat (Sum.inr u₁) (Sum.inr u₂) = M.mat u₁.1 u₂.1 := by rfl

lemma degree_insertSingle {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (M : SymMat V) (N : SymMat W) (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) :
    (M.insertSingle N v₀ ι).degree = M.degree + N.degree := by
  have hQ := two_mul_degree (M.insertSingle N v₀ ι)
  have hM := two_mul_degree M
  have hN := two_mul_degree N
  have hsp : ∀ f : V → ℕ, (∑ v : V, f v) = f v₀ + ∑ u : {u : V // u ≠ v₀}, f u.1 := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    exact congrArg (f v₀ + ·)
      (Finset.sum_subtype (Finset.univ.erase v₀) (fun _ ↦ by simp) f)
  have hcomm : (∑ w : W, ∑ u : {u : V // u ≠ v₀}, ι.split u w) =
      ∑ u : {u : V // u ≠ v₀}, M.mat u.1 v₀ :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ ↦ ι.sum_split u)
  have hrow : (∑ u : {u : V // u ≠ v₀}, ∑ w : W, ι.split u w) =
      ∑ u : {u : V // u ≠ v₀}, M.mat u.1 v₀ :=
    Finset.sum_congr rfl fun u _ ↦ ι.sum_split u
  simp only [Fintype.sum_sum_type, insertSingle_mat_inl_inl, insertSingle_mat_inl_inr,
    insertSingle_mat_inr_inl, insertSingle_mat_inr_inr, Finset.sum_add_distrib, hcomm, hrow] at hQ
  rw [hsp] at hM
  have hv₀ : (∑ v₂ : V, M.mat v₀ v₂) = ∑ u : {u : V // u ≠ v₀}, M.mat u.1 v₀ := by
    rw [hsp, M.diag_zero v₀, zero_add]
    exact Finset.sum_congr rfl fun u _ ↦ M.mat_symm u.1 v₀
  have hrest : (∑ u₁ : {u : V // u ≠ v₀}, ∑ v₂ : V, M.mat u₁.1 v₂) =
      (∑ u₁ : {u : V // u ≠ v₀}, M.mat u₁.1 v₀) +
      (∑ u₁ : {u : V // u ≠ v₀}, ∑ u₂ : {u : V // u ≠ v₀}, M.mat u₁.1 u₂.1) := by
    simp_rw [hsp, Finset.sum_add_distrib]
  omega

lemma noIsolated_insertSingle {V W : Type*} [Fintype W] {M : SymMat V} {N : SymMat W}
    (hM : M.NoIsolated) (hN : N.NoIsolated) (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) :
    (M.insertSingle N v₀ ι).NoIsolated := by
  rw [noIsolated_iff]
  rintro (w | u)
  · obtain ⟨w', hw'⟩ := (noIsolated_iff N).mp hN w; exact ⟨Sum.inl w', hw'⟩
  · obtain ⟨v, hv⟩ := (noIsolated_iff M).mp hM u.1
    by_cases hvv : v = v₀
    · subst hvv
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [ι.sum_split u]; exact Nat.ne_of_gt hv)
      exact ⟨Sum.inl w, Nat.pos_of_ne_zero hw⟩
    · exact ⟨Sum.inr ⟨v, hvv⟩, hv⟩

/-- Equivalence `Fin (m + n - 1) ≃ SingleInsertVert (Fin m) (Fin n) i` for Equation (3.1). -/
def finInsertEquiv {m : ℕ} (n : ℕ) (i : Fin m) :
    Fin (m + n - 1) ≃ SingleInsertVert (Fin m) (Fin n) i where
  toFun k :=
    if h1 : k.val < i.val then
      Sum.inr ⟨⟨k.val, Nat.lt_trans h1 i.isLt⟩, fun e ↦ Nat.ne_of_lt h1 (congrArg Fin.val e)⟩
    else if h2 : k.val < i.val + n then Sum.inl ⟨k.val - i.val, by omega⟩
    else Sum.inr ⟨⟨k.val - n + 1, by omega⟩, fun e ↦ by
      have he : k.val - n + 1 = i.val := congrArg Fin.val e
      omega⟩
  invFun
    | Sum.inl w => ⟨i.val + w.val, by omega⟩
    | Sum.inr u =>
      if h : u.1 < i then ⟨u.1.val, by omega⟩
      else ⟨u.1.val + n - 1, by
        have hne : u.1.val ≠ i.val := fun e ↦ u.2 (Fin.ext e)
        have hgt : i.val < u.1.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h) hne.symm
        omega⟩
  left_inv k := by
    ext
    by_cases h1 : k.val < i.val
    · have hk : (⟨k.val, Nat.lt_trans h1 i.isLt⟩ : Fin m) < i := h1; simp [h1, hk]
    · by_cases h2 : k.val < i.val + n
      · simp [h1, h2]; omega
      · have hgt : ¬ ((⟨k.val - n + 1, by omega⟩ : Fin m) < i) := by
          change ¬ (k.val - n + 1 < i.val); omega
        simp [h1, h2, hgt]; omega
  right_inv x := by
    cases x with
    | inl w =>
      have h1 : ¬ (i.val + w.val < i.val) := by omega
      have h2 : i.val + w.val < i.val + n := by omega
      simp [h1, h2]
    | inr u =>
      by_cases h : u.1 < i
      · have h' : u.1.val < i.val := h; simp [h, h']
      · have hne : u.1.val ≠ i.val := fun e ↦ u.2 (Fin.ext e)
        have hnot : ¬ (u.1.val < i.val) := h
        have h1 : ¬ (u.1.val + n - 1 < i.val) := by omega
        have h2 : ¬ (u.1.val + n - 1 < i.val + n) := by omega
        simp only [h, h1, ↓reduceDIte, h2, Sum.inr.injEq]; ext; dsimp; omega

/-- Concrete `Fin (m + n - 1)` block-matrix insertion realizing Equation (3.1). -/
def finInsertSingle {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i) : AdjMatrix (m + n - 1) :=
  (M.insertSingle N i ι).reindex (finInsertEquiv n i)

/-- Canonical isomorphism between `finInsertSingle` (Eq. (3.1)) and `insertSingle`. -/
def finInsertSingleIso {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i) :
    MatrixIso (M.finInsertSingle N i ι) (M.insertSingle N i ι) :=
  MatrixIso.ofReindex (finInsertEquiv n i) (M.insertSingle N i ι)

lemma finInsertSingle_mat_mid_mid {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i) (w₁ w₂ : Fin n) :
    (M.finInsertSingle N i ι).mat ⟨i.val + w₁.val, by omega⟩ ⟨i.val + w₂.val, by omega⟩ =
      N.mat w₁ w₂ := by
  have hw : ∀ w : Fin n, finInsertEquiv n i ⟨i.val + w.val, by omega⟩ = Sum.inl w := fun w ↦
    (finInsertEquiv n i).apply_symm_apply (Sum.inl w)
  simp [finInsertSingle, hw]

lemma finInsertSingle_mat_lt_mid {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i) (u : Fin m) (hu : u < i) (w : Fin n) :
    (M.finInsertSingle N i ι).mat ⟨u.val, by omega⟩ ⟨i.val + w.val, by omega⟩ =
      ι.split ⟨u, ne_of_lt hu⟩ w := by
  have hu' : finInsertEquiv n i ⟨u.val, by omega⟩ = Sum.inr ⟨u, ne_of_lt hu⟩ := by
    have hval : u.val < i.val := hu; simp [finInsertEquiv, hval]
  have hw : finInsertEquiv n i ⟨i.val + w.val, by omega⟩ = Sum.inl w :=
    (finInsertEquiv n i).apply_symm_apply (Sum.inl w)
  simp [finInsertSingle, hu', hw]

lemma finInsertSingle_mat_gt_mid {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i) (u : Fin m) (hu : i < u) (w : Fin n) :
    (M.finInsertSingle N i ι).mat ⟨u.val + n - 1, by omega⟩ ⟨i.val + w.val, by omega⟩ =
      ι.split ⟨u, ne_of_gt hu⟩ w := by
  let uSub : {v : Fin m // v ≠ i} := ⟨u, ne_of_gt hu⟩
  have hsym : (finInsertEquiv n i).symm (Sum.inr uSub) = ⟨u.val + n - 1, by omega⟩ := by
    simp [finInsertEquiv, uSub, not_lt_of_gt hu]
  have hu' : finInsertEquiv n i ⟨u.val + n - 1, by omega⟩ = Sum.inr uSub :=
    hsym ▸ (finInsertEquiv n i).apply_symm_apply (Sum.inr uSub)
  have hw : finInsertEquiv n i ⟨i.val + w.val, by omega⟩ = Sum.inl w :=
    (finInsertEquiv n i).apply_symm_apply (Sum.inl w)
  simp [finInsertSingle, hu', hw, uSub]

end SymMat

/-- Extended single-vertex decomposing map at `v₀ : V` (`main.tex` Eq. (3.2)). -/
@[ext]
structure ExtSingleDecompMap {V W : Type*} [Fintype W] (E : ExtSymMat V) (v₀ : V) where
  /-- Decomposition of internal incident edges. -/
  matMap : SingleDecompMap (W := W) E.mat v₀
  /-- Decomposition of external lines `E.extVec v₀` across `W`. -/
  extSplit : W → ℕ
  /-- Sum of `extSplit` recovers `E.extVec v₀`. -/
  sum_extSplit : ∑ w : W, extSplit w = E.extVec v₀

noncomputable instance ExtSingleDecompMap.instFintype {V W : Type*} [Fintype V] [Fintype W]
    (E : ExtSymMat V) (v₀ : V) : Fintype (ExtSingleDecompMap (W := W) E v₀) := by
  classical
  refine Fintype.ofEquiv (SingleDecompMap (W := W) E.mat v₀ × DecompMap W (E.extVec v₀))
    { toFun := fun p ↦ ⟨p.1, p.2.toFun, p.2.sum_eq⟩
      invFun := fun ι ↦ ⟨ι.matMap, ⟨ι.extSplit, ι.sum_extSplit⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Extended single-vertex insertion `(N ↪_{(v₀, ι)} (M, a))` (`main.tex` Eq. (3.2)). -/
def ExtSymMat.insertSingle {V W : Type*} [Fintype W] (E : ExtSymMat V) (N : SymMat W)
    (v₀ : V) (ι : ExtSingleDecompMap (W := W) E v₀) : ExtSymMat (SingleInsertVert V W v₀) where
  mat := E.mat.insertSingle N v₀ ι.matMap
  extVec | Sum.inl w => ι.extSplit w | Sum.inr u => E.extVec u.1

/-- `Fin`-indexed extended single insertion realizing Equation (3.2). -/
def ExtSymMat.finInsertSingle {m n : ℕ} (E : ExtAdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (ι : ExtSingleDecompMap (W := Fin n) E i) : ExtAdjMatrix (m + n - 1) :=
  (E.insertSingle N i ι).reindex (SymMat.finInsertEquiv n i)

lemma ExtSymMat.extLineCount_insertSingle {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (E : ExtSymMat V) (N : SymMat W) (v₀ : V) (ι : ExtSingleDecompMap (W := W) E v₀) :
    (E.insertSingle N v₀ ι).extLineCount = E.extLineCount := by
  rw [extLineCount_def, extLineCount_def, Fintype.sum_sum_type]
  change (∑ w : W, ι.extSplit w) + (∑ u : {u : V // u ≠ v₀}, E.extVec u.1) = ∑ v : V, E.extVec v
  rw [ι.sum_extSplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
  exact congrArg (E.extVec v₀ + ·)
    (Finset.sum_subtype (Finset.univ.erase v₀) (fun _ ↦ by simp) E.extVec).symm

/-! ### Simultaneous and sequential multi-vertex insertion
(`main.tex` Def. 3.1(2), Eqs. (3.3)–(3.4)) -/

/-- Vertex type `(Σ s : S, W s) ⊕ {u : V // ∀ s : S, u ≠ pos s}` of multi-insertion. -/
abbrev MultiInsertVert (V : Type*) {S : Type*} (W : S → Type*) (pos : S ↪ V) : Type _ :=
  (Σ s : S, W s) ⊕ {u : V // ∀ s : S, u ≠ pos s}

/-- Simultaneous multi-vertex decomposing map for inserting `(W s)_{s : S}` at `pos : S ↪ V`. -/
@[ext]
structure MultiDecompMap {V S : Type*} (M : SymMat V) (W : S → Type*) [∀ s, Fintype (W s)]
    (pos : S ↪ V) where
  /-- Edge multiplicities between block `s : S` and uninserted vertex `u`. -/
  splitExt : ∀ (s : S), {u : V // ∀ t : S, u ≠ pos t} → W s → ℕ
  /-- Row-sum identity recovering `M.mat (pos s) u.1`. -/
  sum_splitExt : ∀ (s : S) (u : {u : V // ∀ t : S, u ≠ pos t}),
    ∑ w : W s, splitExt s u w = M.mat (pos s) u.1
  /-- Cross-block edge multiplicities between `W s₁` and `W s₂`. -/
  splitCross : ∀ (s₁ s₂ : S), W s₁ → W s₂ → ℕ
  /-- Symmetry of `splitCross`. -/
  symm_splitCross : ∀ (s₁ s₂ : S) (w₁ : W s₁) (w₂ : W s₂),
    splitCross s₁ s₂ w₁ w₂ = splitCross s₂ s₁ w₂ w₁
  /-- Double-sum identity recovering `M.mat (pos s₁) (pos s₂)`. -/
  sum_splitCross : ∀ (s₁ s₂ : S),
    ∑ w₁ : W s₁, ∑ w₂ : W s₂, splitCross s₁ s₂ w₁ w₂ = M.mat (pos s₁) (pos s₂)

@[simp]
lemma MultiDecompMap.splitCross_self {V S : Type*} {M : SymMat V} {W : S → Type*}
    [∀ s, Fintype (W s)] {pos : S ↪ V} (ι : MultiDecompMap M W pos) (s : S) (w₁ w₂ : W s) :
    ι.splitCross s s w₁ w₂ = 0 := by
  have h0 : ∑ a : W s, ∑ b : W s, ι.splitCross s s a b = 0 := by
    rw [ι.sum_splitCross, M.diag_zero]
  exact Finset.sum_eq_zero_iff.mp
    (Finset.sum_eq_zero_iff.mp h0 w₁ (Finset.mem_univ w₁)) w₂ (Finset.mem_univ w₂)

noncomputable instance MultiDecompMap.instFintype {V S : Type*} [Fintype V] [Fintype S]
    (M : SymMat V) (W : S → Type*) [∀ s, Fintype (W s)] (pos : S ↪ V) :
    Fintype (MultiDecompMap M W pos) := by
  classical
  let ExtB := ∀ (s : S) (u : {u : V // ∀ t : S, u ≠ pos t}), W s → Fin (M.mat (pos s) u.1 + 1)
  let CrossB := ∀ (s₁ s₂ : S), W s₁ → W s₂ → Fin (M.mat (pos s₁) (pos s₂) + 1)
  refine Fintype.ofEquiv {p : ExtB × CrossB //
      (∀ s u, ∑ w : W s, (p.1 s u w).val = M.mat (pos s) u.1) ∧
      (∀ s₁ s₂ w₁ w₂, (p.2 s₁ s₂ w₁ w₂).val = (p.2 s₂ s₁ w₂ w₁).val) ∧
      (∀ s₁ s₂, ∑ w₁ : W s₁, ∑ w₂ : W s₂, (p.2 s₁ s₂ w₁ w₂).val = M.mat (pos s₁) (pos s₂))}
    { toFun := fun p ↦ ⟨fun s u w ↦ (p.1.1 s u w).val, p.2.1,
        fun s₁ s₂ w₁ w₂ ↦ (p.1.2 s₁ s₂ w₁ w₂).val, p.2.2.1, p.2.2.2⟩
      invFun := fun ι ↦ ⟨(fun s u w ↦ ⟨ι.splitExt s u w, Nat.lt_succ_of_le (ι.sum_splitExt s u ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))⟩,
        fun s₁ s₂ w₁ w₂ ↦ ⟨ι.splitCross s₁ s₂ w₁ w₂, Nat.lt_succ_of_le (by
          rw [← ι.sum_splitCross s₁ s₂]
          exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w₂))
            (Finset.single_le_sum (f := fun a ↦ ∑ b : W s₂, ι.splitCross s₁ s₂ a b)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w₁)))⟩),
        ⟨ι.sum_splitExt, ι.symm_splitCross, ι.sum_splitCross⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

instance MultiDecompMap.instUniqueOfIsEmpty {V S : Type*} [IsEmpty S]
    (M : SymMat V) (W : S → Type*) [∀ s, Fintype (W s)] (pos : S ↪ V) :
    Unique (MultiDecompMap M W pos) where
  default := ⟨fun s ↦ isEmptyElim s, fun s ↦ isEmptyElim s, fun s ↦ isEmptyElim s,
    fun s ↦ isEmptyElim s, fun s ↦ isEmptyElim s⟩
  uniq ι := by cases ι; congr <;> (funext s; exact isEmptyElim s)

/-- Simultaneous multi-vertex insertion `((N)_S ↪_{(pos, ι)} M)` (`main.tex` Def. 3.1(2)). -/
noncomputable def SymMat.insertMulti {V S : Type*} (M : SymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V)
    (ι : MultiDecompMap M W pos) : SymMat (MultiInsertVert V W pos) where
  mat := Matrix.of fun x y ↦ match x, y with
    | Sum.inl p₁, Sum.inl p₂ => (SymMat.sigmaSum N).mat p₁ p₂ + ι.splitCross p₁.1 p₂.1 p₁.2 p₂.2
    | Sum.inl p, Sum.inr u => ι.splitExt p.1 u p.2
    | Sum.inr u, Sum.inl p => ι.splitExt p.1 u p.2
    | Sum.inr u₁, Sum.inr u₂ => M.mat u₁.1 u₂.1
  isSymm := by
    ext x y; cases x with
    | inl p₁ => cases y with
      | inl p₂ =>
        change (SymMat.sigmaSum N).mat p₂ p₁ + ι.splitCross p₂.1 p₁.1 p₂.2 p₁.2 = _
        rw [(SymMat.sigmaSum N).mat_symm, ι.symm_splitCross]; rfl
      | inr _ => rfl
    | inr u₁ => cases y with | inl _ => rfl | inr u₂ => exact M.mat_symm u₁.1 u₂.1
  diag_zero := fun | Sum.inl ⟨s, w⟩ => by change (SymMat.sigmaSum N).mat _ _ + _ = 0; simp
                   | Sum.inr u => M.diag_zero u.1

namespace SymMat

@[simp] lemma insertMulti_mat_inl_same {V S : Type*} (M : SymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V) (ι : MultiDecompMap M W pos)
    (s : S) (w₁ w₂ : W s) :
    (M.insertMulti N pos ι).mat (Sum.inl ⟨s, w₁⟩) (Sum.inl ⟨s, w₂⟩) = (N s).mat w₁ w₂ := by
  change (SymMat.sigmaSum N).mat ⟨s, w₁⟩ ⟨s, w₂⟩ + ι.splitCross s s w₁ w₂ = (N s).mat w₁ w₂; simp

lemma insertMulti_mat_inl_ne {V S : Type*} (M : SymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V) (ι : MultiDecompMap M W pos)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂) (w₁ : W s₁) (w₂ : W s₂) :
    (M.insertMulti N pos ι).mat (Sum.inl ⟨s₁, w₁⟩) (Sum.inl ⟨s₂, w₂⟩) =
      ι.splitCross s₁ s₂ w₁ w₂ := by
  change (SymMat.sigmaSum N).mat ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ + _ = _
  rw [SymMat.sigmaSum_mat_ne N hne, zero_add]

@[simp] lemma insertMulti_mat_inl_inr {V S : Type*} (M : SymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V) (ι : MultiDecompMap M W pos)
    (s : S) (w : W s) (u : {v : V // ∀ t : S, v ≠ pos t}) :
    (M.insertMulti N pos ι).mat (Sum.inl ⟨s, w⟩) (Sum.inr u) = ι.splitExt s u w := by rfl

@[simp] lemma insertMulti_mat_inr_inl {V S : Type*} (M : SymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V) (ι : MultiDecompMap M W pos)
    (u : {v : V // ∀ t : S, v ≠ pos t}) (s : S) (w : W s) :
    (M.insertMulti N pos ι).mat (Sum.inr u) (Sum.inl ⟨s, w⟩) = ι.splitExt s u w := by rfl

@[simp] lemma insertMulti_mat_inr_inr {V S : Type*} (M : SymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V) (ι : MultiDecompMap M W pos)
    (u₁ u₂ : {v : V // ∀ t : S, v ≠ pos t}) :
    (M.insertMulti N pos ι).mat (Sum.inr u₁) (Sum.inr u₂) = M.mat u₁.1 u₂.1 := by rfl

lemma noIsolated_insertMulti {V S : Type*} {M : SymMat V} {W : S → Type*}
    {N : ∀ s : S, SymMat (W s)} [∀ s, Fintype (W s)] (hM : M.NoIsolated)
    (hN : ∀ s, (N s).NoIsolated) (pos : S ↪ V) (ι : MultiDecompMap M W pos) :
    (M.insertMulti N pos ι).NoIsolated := by
  classical
  rw [noIsolated_iff]
  rintro (⟨s, w⟩ | u)
  · obtain ⟨w', hw'⟩ := (noIsolated_iff (N s)).mp (hN s) w
    exact ⟨Sum.inl ⟨s, w'⟩, by simpa using hw'⟩
  · obtain ⟨v, hv⟩ := (noIsolated_iff M).mp hM u.1
    by_cases hex : ∃ s : S, v = pos s
    · obtain ⟨s, rfl⟩ := hex
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [ι.sum_splitExt, M.mat_symm]; exact Nat.ne_of_gt hv)
      exact ⟨Sum.inl ⟨s, w⟩, Nat.pos_of_ne_zero hw⟩
    · exact ⟨Sum.inr ⟨v, fun s hs ↦ hex ⟨s, hs⟩⟩, hv⟩

/-- Zero-matrix boundary convention `(0 ↪ M) ≃ M` (`main.tex` line 2026). -/
noncomputable def insertMultiEmptyIso {V S : Type*} [IsEmpty S] (M : SymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V)
    (ι : MultiDecompMap M W pos) : MatrixIso (M.insertMulti N pos ι) M where
  toEquiv :=
    { toFun := fun | Sum.inl p => isEmptyElim p.1 | Sum.inr u => u.1
      invFun := fun v ↦ Sum.inr ⟨v, fun s ↦ isEmptyElim s⟩
      left_inv := fun | Sum.inl p => isEmptyElim p.1 | Sum.inr _ => rfl
      right_inv := fun _ ↦ rfl }
  map_mat := fun | Sum.inl p, _ => isEmptyElim p.1
                 | Sum.inr _, Sum.inl p => isEmptyElim p.1
                 | Sum.inr _, Sum.inr _ => rfl

end SymMat

/-- Extended multi-vertex decomposing map (`main.tex` Eq. (3.4)). -/
@[ext]
structure ExtMultiDecompMap {V S : Type*} (E : ExtSymMat V) (W : S → Type*) [∀ s, Fintype (W s)]
    (pos : S ↪ V) where
  /-- Decomposition of internal edges. -/
  matMap : MultiDecompMap E.mat W pos
  /-- Decomposition of external line counts `E.extVec (pos s)` across `W s`. -/
  extSplit : ∀ s : S, W s → ℕ
  /-- Sum of `extSplit s` recovers `E.extVec (pos s)`. -/
  sum_extSplit : ∀ s : S, ∑ w : W s, extSplit s w = E.extVec (pos s)

/-- Extended simultaneous multi-insertion `((N)_S ↪_{(pos, ι)} (M, b))` (`main.tex` Eq. (3.4)). -/
noncomputable def ExtSymMat.insertMulti {V S : Type*} (E : ExtSymMat V) {W : S → Type*}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V)
    (ι : ExtMultiDecompMap E W pos) : ExtSymMat (MultiInsertVert V W pos) where
  mat := E.mat.insertMulti N pos ι.matMap
  extVec | Sum.inl p => ι.extSplit p.1 p.2 | Sum.inr u => E.extVec u.1

/-- Extended zero-matrix convention `(0 ↪ (M, b)) ≃ (M, b)` (`main.tex` line 2028). -/
noncomputable def ExtSymMat.insertMultiEmptyIso {V S : Type*} [IsEmpty S] (E : ExtSymMat V)
    {W : S → Type*} (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V)
    (ι : ExtMultiDecompMap E W pos) : ExtMatrixIso (E.insertMulti N pos ι) E where
  toMatrixIso := E.mat.insertMultiEmptyIso N pos ι.matMap
  map_extVec := fun | Sum.inl p => isEmptyElim p.1 | Sum.inr _ => rfl

/-- Singleton embedding `Unit ↪ V` sending `()` to `v₀`. -/
def singletonPos {V : Type*} (v₀ : V) : Unit ↪ V := ⟨fun _ ↦ v₀, fun _ _ _ ↦ rfl⟩

/-- Equivalence between `SingleDecompMap M v₀` and `Unit`-indexed `MultiDecompMap`. -/
def SingleDecompMap.equivMultiUnit {V W : Type*} [Fintype W] (M : SymMat V) (v₀ : V) :
    SingleDecompMap (W := W) M v₀ ≃ MultiDecompMap M (fun _ : Unit ↦ W) (singletonPos v₀) where
  toFun ι := ⟨fun _ u w ↦ ι.split ⟨u.1, u.2 ()⟩ w,
    fun _ u ↦ (ι.sum_split ⟨u.1, u.2 ()⟩).trans (M.mat_symm v₀ u.1),
    fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ rfl, fun _ _ ↦ by simp [singletonPos]⟩
  invFun μ := ⟨fun u w ↦ μ.splitExt () ⟨u.1, fun _ ↦ u.2⟩ w,
    fun u ↦ (μ.sum_splitExt () ⟨u.1, fun _ ↦ u.2⟩).trans (M.mat_symm u.1 v₀)⟩
  left_inv _ := rfl
  right_inv μ := by
    ext ⟨⟩
    · rfl
    · rename_i s₂ w₁ w₂; cases s₂; exact (μ.splitCross_self () w₁ w₂).symm

/-- Canonical isomorphism between `M.insertSingle N v₀ ι` and `Unit`-indexed `M.insertMulti`. -/
noncomputable def SymMat.insertSingleIsoMultiUnit {V W : Type*} [Fintype W]
    (M : SymMat V) (N : SymMat W) (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) :
    MatrixIso (M.insertSingle N v₀ ι)
      (M.insertMulti (fun _ : Unit ↦ N) (singletonPos v₀)
        (SingleDecompMap.equivMultiUnit M v₀ ι)) where
  toEquiv := Equiv.sumCongr
    ⟨fun w ↦ ⟨(), w⟩, fun p ↦ p.2, fun _ ↦ rfl, fun ⟨⟨⟩, _⟩ ↦ rfl⟩
    ⟨fun u ↦ ⟨u.1, fun _ ↦ u.2⟩, fun u ↦ ⟨u.1, u.2 ()⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_mat x y := by
    cases x with
    | inl w₁ => cases y with
      | inl w₂ =>
        exact (SymMat.insertMulti_mat_inl_same M (fun _ : Unit ↦ N) (singletonPos v₀)
          (SingleDecompMap.equivMultiUnit M v₀ ι) () w₁ w₂).symm
      | inr _ => rfl
    | inr _ => cases y <;> rfl

/-- Extending `pos : S ↪ V` by `v₀ : V` (`∀ s, v₀ ≠ pos s`) at `none : Option S`. -/
abbrev optionPos {V S : Type*} (pos : S ↪ V) (v₀ : V) (hv₀ : ∀ s : S, v₀ ≠ pos s) :
    Option S ↪ V where
  toFun | none => v₀ | some s => pos s
  inj'
    | none, none, _ => rfl
    | none, some s, h => (hv₀ s h).elim
    | some s, none, h => (hv₀ s h.symm).elim
    | some _, some _, h => congrArg some (pos.injective h)

/-- Extending `W : S → Type u` to `Option S` by `W₀` at `none`. -/
abbrev optionFamily {S : Type*} (W₀ : Type u) (W : S → Type u) : Option S → Type u
  | none => W₀ | some s => W s

/-- Dependent matrix family on `Option S` extending `N` by `N₀` at `none`. -/
abbrev optionMatFamily {S : Type*} {W₀ : Type u} {W : S → Type u}
    (N₀ : SymMat W₀) (N : ∀ s : S, SymMat (W s)) : ∀ o : Option S, SymMat (optionFamily W₀ W o)
  | none => N₀ | some s => N s

noncomputable instance instFintypeOptionFamily {S : Type*} (W₀ : Type u) [Fintype W₀]
    (W : S → Type u) [∀ s, Fintype (W s)] (o : Option S) : Fintype (optionFamily W₀ W o) :=
  match o with | none => ‹Fintype W₀› | some _ => inferInstance

/-- One-step unrolling equivalence for `MultiDecompMap` along `Option S`. -/
noncomputable def MultiDecompMap.stepOptionEquiv {V S : Type*} (M : SymMat V)
    (W₀ : Type u) [Fintype W₀] {W : S → Type u} (N : ∀ s : S, SymMat (W s))
    [∀ s, Fintype (W s)] (pos : S ↪ V) (v₀ : V) (hv₀ : ∀ s : S, v₀ ≠ pos s) :
    (Σ ι : MultiDecompMap M W pos,
      SingleDecompMap (W := W₀) (M.insertMulti N pos ι) (Sum.inr ⟨v₀, hv₀⟩)) ≃
    MultiDecompMap M (optionFamily W₀ W) (optionPos pos v₀ hv₀) := by
  classical
  let fwd : (Σ ι : MultiDecompMap M W pos,
      SingleDecompMap (W := W₀) (M.insertMulti N pos ι) (Sum.inr ⟨v₀, hv₀⟩)) →
      MultiDecompMap M (optionFamily W₀ W) (optionPos pos v₀ hv₀) := fun p ↦
    { splitExt := fun
        | none, u, w₀ => p.2.split ⟨Sum.inr ⟨u.1, fun s ↦ u.2 (some s)⟩,
            fun e ↦ u.2 none (congrArg Subtype.val (Sum.inr.inj e))⟩ w₀
        | some s, u, w => p.1.splitExt s ⟨u.1, fun t ↦ u.2 (some t)⟩ w
      sum_splitExt := fun
        | none, u => (p.2.sum_split _).trans (M.mat_symm v₀ u.1)
        | some s, u => p.1.sum_splitExt s ⟨u.1, fun t ↦ u.2 (some t)⟩
      splitCross := fun
        | none, none => fun _ _ ↦ 0
        | none, some s => fun w₀ w ↦ p.2.split ⟨Sum.inl ⟨s, w⟩, Sum.inl_ne_inr⟩ w₀
        | some s, none => fun w w₀ ↦ p.2.split ⟨Sum.inl ⟨s, w⟩, Sum.inl_ne_inr⟩ w₀
        | some s₁, some s₂ => p.1.splitCross s₁ s₂
      symm_splitCross := fun o₁ o₂ w₁ w₂ ↦ by
        cases o₁ <;> cases o₂ <;> first | rfl | exact p.1.symm_splitCross _ _ w₁ w₂
      sum_splitCross := fun
        | none, none => by simp [optionPos]
        | none, some s => Finset.sum_comm.trans
            ((Finset.sum_congr rfl fun _ _ ↦ p.2.sum_split ⟨Sum.inl ⟨s, _⟩, Sum.inl_ne_inr⟩).trans
              ((p.1.sum_splitExt s ⟨v₀, hv₀⟩).trans (M.mat_symm v₀ (pos s))))
        | some s, none =>
            (Finset.sum_congr rfl fun _ _ ↦ p.2.sum_split ⟨Sum.inl ⟨s, _⟩, Sum.inl_ne_inr⟩).trans
              (p.1.sum_splitExt s ⟨v₀, hv₀⟩)
        | some s₁, some s₂ => p.1.sum_splitCross s₁ s₂ }
  let bwd : MultiDecompMap M (optionFamily W₀ W) (optionPos pos v₀ hv₀) →
      (Σ ι : MultiDecompMap M W pos,
        SingleDecompMap (W := W₀) (M.insertMulti N pos ι) (Sum.inr ⟨v₀, hv₀⟩)) := fun ν ↦
    let ι : MultiDecompMap M W pos :=
      { splitExt := fun s u w ↦
          if _hu : u.1 = v₀ then ∑ w₀ : W₀, ν.splitCross (some s) none w w₀
          else ν.splitExt (some s) ⟨u.1, fun | none => _hu | some t => u.2 t⟩ w
        sum_splitExt := fun s u ↦ by
          by_cases hu : u.1 = v₀
          · simp only [hu, ↓reduceDIte]; exact ν.sum_splitCross (some s) none
          · simp only [hu, ↓reduceDIte]; exact ν.sum_splitExt (some s) _
        splitCross := fun s₁ s₂ ↦ ν.splitCross (some s₁) (some s₂)
        symm_splitCross := fun s₁ s₂ ↦ ν.symm_splitCross (some s₁) (some s₂)
        sum_splitCross := fun s₁ s₂ ↦ ν.sum_splitCross (some s₁) (some s₂) }
    ⟨ι,
      { split := fun
          | ⟨Sum.inl ⟨s, w⟩, _⟩, w₀ => ν.splitCross (some s) none w w₀
          | ⟨Sum.inr u, hne⟩, w₀ => ν.splitExt none ⟨u.1, fun
              | none => fun e ↦ hne (congrArg Sum.inr (Subtype.ext e))
              | some t => u.2 t⟩ w₀
        sum_split := fun
          | ⟨Sum.inl ⟨s, w⟩, _⟩ => by
            change (∑ w₀ : W₀, ν.splitCross (some s) none w w₀) = ι.splitExt s ⟨v₀, hv₀⟩ w
            simp [ι]
          | ⟨Sum.inr u, _⟩ => (ν.sum_splitExt none _).trans (M.mat_symm u.1 v₀) }⟩
  refine ⟨fwd, bwd, fun ⟨ι, μ⟩ ↦ ?_, fun ν ↦ ?_⟩
  · have hfst : (bwd (fwd ⟨ι, μ⟩)).1 = ι := by
      ext s
      · rename_i u w
        change (if _hu : u.1 = v₀ then ∑ w₀ : W₀, μ.split ⟨Sum.inl ⟨s, w⟩, Sum.inl_ne_inr⟩ w₀
          else ι.splitExt s ⟨u.1, fun t ↦ u.2 t⟩ w) = ι.splitExt s u w
        by_cases hu : u.1 = v₀
        · have hu' : u = ⟨v₀, hv₀⟩ := Subtype.ext hu
          subst hu'
          simp only [↓reduceDIte]
          exact μ.sum_split ⟨Sum.inl ⟨s, w⟩, Sum.inl_ne_inr⟩
        · simp [hu]
      · rfl
    have heqSnd : ∀ {ι₁ ι₂ : MultiDecompMap M W pos} (h : ι₁ = ι₂)
        (f₁ : SingleDecompMap (W := W₀) (M.insertMulti N pos ι₁) (Sum.inr ⟨v₀, hv₀⟩))
        (f₂ : SingleDecompMap (W := W₀) (M.insertMulti N pos ι₂) (Sum.inr ⟨v₀, hv₀⟩)),
        (∀ x w₀, f₁.split x w₀ = f₂.split x w₀) → f₁ ≍ f₂ := by
      intro ι₁ ι₂ h f₁ f₂ hs
      subst h
      exact heq_of_eq (SingleDecompMap.ext (funext fun x ↦ funext (hs x)))
    refine Sigma.ext hfst (heqSnd hfst _ _ fun ⟨x, hne⟩ w₀ ↦ ?_)
    cases x <;> rfl
  · ext o
    · cases o with
      | none => rfl
      | some s =>
        rename_i u w
        change (bwd ν).1.splitExt s ⟨u.1, fun t ↦ u.2 (some t)⟩ w = ν.splitExt (some s) u w
        have hu : u.1 ≠ v₀ := u.2 none
        simp [bwd, hu]
    · rename_i o₂ w₁ w₂
      cases o with
      | none => cases o₂ with
        | none => exact (ν.splitCross_self none w₁ w₂).symm
        | some s => exact ν.symm_splitCross (some s) none w₂ w₁
      | some _ => cases o₂ <;> rfl

/-- Canonical matrix isomorphism accompanying `MultiDecompMap.stepOptionEquiv`. -/
noncomputable def SymMat.insertMultiStepOptionIso {V S : Type*} (M : SymMat V)
    {W₀ : Type u} (N₀ : SymMat W₀) [Fintype W₀] {W : S → Type u}
    (N : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ V) (v₀ : V)
    (hv₀ : ∀ s : S, v₀ ≠ pos s) (ι : MultiDecompMap M W pos)
    (μ : SingleDecompMap (W := W₀) (M.insertMulti N pos ι) (Sum.inr ⟨v₀, hv₀⟩)) :
    MatrixIso ((M.insertMulti N pos ι).insertSingle N₀ (Sum.inr ⟨v₀, hv₀⟩) μ)
      (M.insertMulti (optionMatFamily N₀ N) (optionPos pos v₀ hv₀)
        (MultiDecompMap.stepOptionEquiv M W₀ N pos v₀ hv₀ ⟨ι, μ⟩)) where
  toEquiv :=
    { toFun := fun
        | Sum.inl w₀ => Sum.inl ⟨none, w₀⟩
        | Sum.inr ⟨Sum.inl ⟨s, w⟩, _⟩ => Sum.inl ⟨some s, w⟩
        | Sum.inr ⟨Sum.inr u, hne⟩ => Sum.inr ⟨u.1, fun
            | none => fun e ↦ hne (congrArg Sum.inr (Subtype.ext e)) | some t => u.2 t⟩
      invFun := fun
        | Sum.inl ⟨none, w₀⟩ => Sum.inl w₀
        | Sum.inl ⟨some s, w⟩ => Sum.inr ⟨Sum.inl ⟨s, w⟩, Sum.inl_ne_inr⟩
        | Sum.inr u => Sum.inr ⟨Sum.inr ⟨u.1, fun t ↦ u.2 (some t)⟩,
            fun e ↦ u.2 none (congrArg Subtype.val (Sum.inr.inj e))⟩
      left_inv := fun | Sum.inl _ | Sum.inr ⟨Sum.inl _, _⟩ | Sum.inr ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun | Sum.inl ⟨none, _⟩ | Sum.inl ⟨some _, _⟩ | Sum.inr _ => rfl }
  map_mat z₁ z₂ := by
    let ν := MultiDecompMap.stepOptionEquiv M W₀ N pos v₀ hv₀ ⟨ι, μ⟩
    rcases z₁ with w₁ | ⟨⟨s₁, w₁⟩ | u₁, hne₁⟩ <;>
      rcases z₂ with w₂ | ⟨⟨s₂, w₂⟩ | u₂, hne₂⟩
    · change N₀.mat w₁ w₂ = (M.insertMulti (optionMatFamily N₀ N) (optionPos pos v₀ hv₀) ν).mat
        (Sum.inl ⟨none, w₁⟩) (Sum.inl ⟨none, w₂⟩)
      exact (SymMat.insertMulti_mat_inl_same M (optionMatFamily N₀ N)
        (optionPos pos v₀ hv₀) ν none w₁ w₂).symm
    · change μ.split ⟨Sum.inl ⟨s₂, w₂⟩, hne₂⟩ w₁ =
        (M.insertMulti (optionMatFamily N₀ N) (optionPos pos v₀ hv₀) ν).mat
          (Sum.inl ⟨none, w₁⟩) (Sum.inl ⟨some s₂, w₂⟩)
      exact (SymMat.insertMulti_mat_inl_ne M (optionMatFamily N₀ N)
        (optionPos pos v₀ hv₀) ν (s₁ := none) (s₂ := some s₂)
        (by simp) w₁ w₂).symm
    · rfl
    · change μ.split ⟨Sum.inl ⟨s₁, w₁⟩, hne₁⟩ w₂ =
        (M.insertMulti (optionMatFamily N₀ N) (optionPos pos v₀ hv₀) ν).mat
          (Sum.inl ⟨some s₁, w₁⟩) (Sum.inl ⟨none, w₂⟩)
      exact (SymMat.insertMulti_mat_inl_ne M (optionMatFamily N₀ N)
        (optionPos pos v₀ hv₀) ν (s₁ := some s₁) (s₂ := none)
        (by simp) w₁ w₂).symm
    · by_cases hs : s₁ = s₂
      · subst hs
        change (M.insertMulti N pos ι).mat (Sum.inl ⟨s₁, w₁⟩) (Sum.inl ⟨s₁, w₂⟩) =
          (M.insertMulti (optionMatFamily N₀ N) (optionPos pos v₀ hv₀) ν).mat
            (Sum.inl ⟨some s₁, w₁⟩) (Sum.inl ⟨some s₁, w₂⟩)
        exact (SymMat.insertMulti_mat_inl_same M N pos ι s₁ w₁ w₂).trans
          (SymMat.insertMulti_mat_inl_same M (optionMatFamily N₀ N)
            (optionPos pos v₀ hv₀) ν (some s₁) w₁ w₂).symm
      · change (M.insertMulti N pos ι).mat (Sum.inl ⟨s₁, w₁⟩) (Sum.inl ⟨s₂, w₂⟩) =
          (M.insertMulti (optionMatFamily N₀ N) (optionPos pos v₀ hv₀) ν).mat
            (Sum.inl ⟨some s₁, w₁⟩) (Sum.inl ⟨some s₂, w₂⟩)
        exact (SymMat.insertMulti_mat_inl_ne M N pos ι hs w₁ w₂).trans
          (SymMat.insertMulti_mat_inl_ne M (optionMatFamily N₀ N)
            (optionPos pos v₀ hv₀) ν (s₁ := some s₁) (s₂ := some s₂)
            (fun e ↦ hs (Option.some.inj e)) w₁ w₂).symm
    · rfl
    · rfl
    · rfl
    · rfl

/-! ### Proposition 3.1: Equivariance of insertion (`main.tex` lines 2123–2280, Eq. (3.5)) -/

/-- Transport `SingleDecompMap` along `eM : MatrixIso M M'` and `eW : W ≃ W'`. -/
def SingleDecompMap.equivOfIso {V V' W W' : Type*} [Fintype W] [Fintype W']
    {M : SymMat V} {M' : SymMat V'} (eM : MatrixIso M M') (eW : W ≃ W')
    {v₀ : V} {v₀' : V'} (hv : eM.toEquiv v₀ = v₀') :
    SingleDecompMap (W := W) M v₀ ≃ SingleDecompMap (W := W') M' v₀' where
  toFun ι :=
    { split := fun u' w' ↦ ι.split ⟨eM.toEquiv.symm u'.1, fun h ↦ u'.2
        ((eM.toEquiv.apply_symm_apply u'.1).symm.trans ((congrArg eM.toEquiv h).trans hv))⟩
        (eW.symm w')
      sum_split := fun u' ↦ (Fintype.sum_equiv eW.symm _ _ fun _ ↦ rfl).trans
        ((ι.sum_split _).trans (by
          dsimp only; rw [eM.map_mat, eM.toEquiv.apply_symm_apply, hv])) }
  invFun ι' :=
    { split := fun u w ↦
        ι'.split ⟨eM.toEquiv u.1, fun h ↦ u.2 (eM.toEquiv.injective (h.trans hv.symm))⟩ (eW w)
      sum_split := fun u ↦ (Fintype.sum_equiv eW _ _ fun _ ↦ rfl).trans
        ((ι'.sum_split _).trans (by dsimp only; rw [← hv, ← eM.map_mat])) }
  left_inv ι := by ext u w; simp
  right_inv ι' := by ext u' w'; simp

/-- Coordinate-free Proposition 3.1: matrix isomorphisms induce an isomorphism on `insertSingle`. -/
def MatrixIso.insertSingleIso {V V' W W' : Type*} [Fintype W] [Fintype W']
    {M : SymMat V} {M' : SymMat V'} {N : SymMat W} {N' : SymMat W'}
    (eM : MatrixIso M M') (eN : MatrixIso N N') {v₀ : V} {v₀' : V'} (hv : eM.toEquiv v₀ = v₀')
    (ι : SingleDecompMap (W := W) M v₀) :
    MatrixIso (M.insertSingle N v₀ ι)
      (M'.insertSingle N' v₀' (ι.equivOfIso eM eN.toEquiv hv)) where
  toEquiv := Equiv.sumCongr eN.toEquiv
    { toFun := fun u ↦ ⟨eM.toEquiv u.1, fun h ↦ u.2 (eM.toEquiv.injective (h.trans hv.symm))⟩
      invFun := fun u' ↦ ⟨eM.toEquiv.symm u'.1, fun h ↦ u'.2
        ((eM.toEquiv.apply_symm_apply u'.1).symm.trans ((congrArg eM.toEquiv h).trans hv))⟩
      left_inv := fun u ↦ Subtype.ext (eM.toEquiv.symm_apply_apply u.1)
      right_inv := fun u' ↦ Subtype.ext (eM.toEquiv.apply_symm_apply u'.1) }
  map_mat := fun
    | Sum.inl w₁, Sum.inl w₂ => eN.map_mat w₁ w₂
    | Sum.inl _, Sum.inr _ => by simp [SingleDecompMap.equivOfIso]
    | Sum.inr _, Sum.inl _ => by simp [SingleDecompMap.equivOfIso]
    | Sum.inr u₁, Sum.inr u₂ => eM.map_mat u₁.1 u₂.1

private def permActIso {m : ℕ} (τ : Equiv.Perm (Fin m)) (M : AdjMatrix m) :
    MatrixIso M (M.permAct τ) where
  toEquiv := τ.symm
  map_mat a b := by simp

/-- Action `σ(ι_i)` of `(σ, τ) ∈ S_n × S_m` on `ι : SingleDecompMap M i` (`main.tex` L2134–2139). -/
def SingleDecompMap.permAct {m n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    {M : AdjMatrix m} {i : Fin m} (ι : SingleDecompMap (W := Fin n) M i) :
    SingleDecompMap (W := Fin n) (M.permAct τ) (τ.symm i) :=
  ι.equivOfIso (permActIso τ M) (permActIso σ (0 : AdjMatrix n)).toEquiv rfl

@[simp]
lemma SingleDecompMap.permAct_split {m n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    {M : AdjMatrix m} {i : Fin m} (ι : SingleDecompMap (W := Fin n) M i)
    (u : {a : Fin m // a ≠ τ.symm i}) (w : Fin n) :
    (ι.permAct σ τ).split u w =
      ι.split ⟨τ u.1, fun h ↦ u.2 ((τ.symm_apply_apply u.1).symm.trans (congrArg τ.symm h))⟩
        (σ w) := by
  rfl

/-- Proposition 3.1 (`main.tex` lines 2123–2140, Equation (3.5)):
`(N ↪_{(i, ι_i)} M) ∼ (σ(N) ↪_{(τ⁻¹(i), σ(ι_i))} τ(M))`. -/
theorem prop_3_1_permAct_insertSingle {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    Nonempty (MatrixIso (M.finInsertSingle N i ι)
      ((M.permAct τ).finInsertSingle (N.permAct σ) (τ.symm i) (ι.permAct σ τ))) :=
  ⟨(M.finInsertSingleIso N i ι).trans
    ((MatrixIso.insertSingleIso (permActIso τ M) (permActIso σ N) rfl ι).trans
      ((M.permAct τ).finInsertSingleIso (N.permAct σ) (τ.symm i) (ι.permAct σ τ)).symm)⟩

private lemma sigma_cast_eq {α : Type*} {F : α → Type*} {a b : α} (h : a = b) (x : F b) :
    (⟨a, Equiv.cast (congrArg F h.symm) x⟩ : Σ c, F c) = ⟨b, x⟩ := by
  subst h; rfl

/-- Transport `MultiDecompMap` along `eM : MatrixIso M M'`, `eS : S ≃ S'`, and `eW`. -/
def MultiDecompMap.equivOfIso {V V' S S' : Type*} {M : SymMat V} {M' : SymMat V'}
    {W : S → Type*} [∀ s, Fintype (W s)] {W' : S' → Type*} [∀ s', Fintype (W' s')]
    {pos : S ↪ V} {pos' : S' ↪ V'}
    (eM : MatrixIso M M') (eS : S ≃ S') (eW : ∀ s : S, W s ≃ W' (eS s))
    (hpos : ∀ s : S, eM.toEquiv (pos s) = pos' (eS s)) :
    MultiDecompMap M W pos ≃ MultiDecompMap M' W' pos' := by
  let eqSig : (Σ s : S, W s) ≃ Σ s' : S', W' s' := Equiv.sigmaCongr eS eW
  let fibEquiv : ∀ s' : S', W' s' ≃ W (eS.symm s') := fun s' ↦
    (Equiv.cast (congrArg W' (eS.apply_symm_apply s')).symm).trans (eW (eS.symm s')).symm
  have hfib_eq : ∀ (s' : S') (w' : W' s'),
      eqSig.symm ⟨s', w'⟩ = ⟨eS.symm s', fibEquiv s' w'⟩ := by
    intro s' w'; apply eqSig.injective; rw [eqSig.apply_symm_apply]; symm
    change (⟨eS (eS.symm s'), eW (eS.symm s') (fibEquiv s' w')⟩ : Σ t, W' t) = ⟨s', w'⟩
    dsimp only [fibEquiv, Equiv.trans_apply]; rw [(eW (eS.symm s')).apply_symm_apply]
    exact sigma_cast_eq (eS.apply_symm_apply s') w'
  refine
    { toFun := fun ι ↦
        { splitExt := fun s' u' w' ↦ ι.splitExt (eS.symm s')
            ⟨eM.toEquiv.symm u'.1, fun t ht ↦ u'.2 (eS t)
              (by have := congrArg eM.toEquiv ht; simpa [hpos t] using this)⟩ (fibEquiv s' w')
          sum_splitExt := fun s' u' ↦
            (Fintype.sum_equiv (fibEquiv s') _ _ fun _ ↦ rfl).trans
              ((ι.sum_splitExt (eS.symm s') ⟨eM.toEquiv.symm u'.1, fun t ht ↦ u'.2 (eS t)
                (by have := congrArg eM.toEquiv ht; simpa [hpos t] using this)⟩).trans (by
                  dsimp only
                  rw [eM.map_mat, hpos (eS.symm s'), eS.apply_symm_apply,
                    eM.toEquiv.apply_symm_apply]))
          splitCross := fun s₁' s₂' w₁' w₂' ↦
            ι.splitCross (eS.symm s₁') (eS.symm s₂') (fibEquiv s₁' w₁') (fibEquiv s₂' w₂')
          symm_splitCross := fun _ _ _ _ ↦ ι.symm_splitCross _ _ _ _
          sum_splitCross := fun s₁' s₂' ↦
            (Fintype.sum_equiv (fibEquiv s₁') _ _ fun _ ↦
              Fintype.sum_equiv (fibEquiv s₂') _ _ fun _ ↦ rfl).trans
              ((ι.sum_splitCross _ _).trans (by
                rw [eM.map_mat, hpos (eS.symm s₁'), hpos (eS.symm s₂'),
                  eS.apply_symm_apply, eS.apply_symm_apply])) }
      invFun := fun ι' ↦
        { splitExt := fun s u w ↦ ι'.splitExt (eS s) ⟨eM.toEquiv u.1, fun s' hs' ↦ u.2 (eS.symm s')
            (eM.toEquiv.injective (by rw [hs', hpos (eS.symm s'), eS.apply_symm_apply]))⟩ (eW s w)
          sum_splitExt := fun s u ↦ (Fintype.sum_equiv (eW s) _ _ fun _ ↦ rfl).trans
            ((ι'.sum_splitExt (eS s) ⟨eM.toEquiv u.1, fun s' hs' ↦ u.2 (eS.symm s')
              (eM.toEquiv.injective (by rw [hs', hpos (eS.symm s'), eS.apply_symm_apply]))⟩).trans
              (by dsimp only; rw [← hpos s, ← eM.map_mat]))
          splitCross := fun s₁ s₂ w₁ w₂ ↦ ι'.splitCross (eS s₁) (eS s₂) (eW s₁ w₁) (eW s₂ w₂)
          symm_splitCross := fun _ _ _ _ ↦ ι'.symm_splitCross _ _ _ _
          sum_splitCross := fun s₁ s₂ ↦
            (Fintype.sum_equiv (eW s₁) _ _ fun _ ↦
              Fintype.sum_equiv (eW s₂) _ _ fun _ ↦ rfl).trans
              ((ι'.sum_splitCross (eS s₁) (eS s₂)).trans
                (by rw [← hpos s₁, ← hpos s₂, ← eM.map_mat])) }
      left_inv := fun ι ↦ by
        ext s
        · rename_i u w
          have hp := (hfib_eq (eS s) (eW s w)).symm.trans (eqSig.symm_apply_apply ⟨s, w⟩)
          have hu : ∀ hpf,
              (⟨eM.toEquiv.symm (eM.toEquiv u.1), hpf⟩ : {v : V // ∀ t, v ≠ pos t}) = u :=
            fun _ ↦ Subtype.ext (eM.toEquiv.symm_apply_apply u.1)
          dsimp only; rw [hu]
          exact congrArg (fun p : Σ t, W t ↦ ι.splitExt p.1 u p.2) hp
        · rename_i s₂ w₁ w₂
          exact congrArg₂ (fun (p₁ p₂ : Σ t, W t) ↦ ι.splitCross p₁.1 p₂.1 p₁.2 p₂.2)
            ((hfib_eq (eS s) (eW s w₁)).symm.trans (eqSig.symm_apply_apply ⟨s, w₁⟩))
            ((hfib_eq (eS s₂) (eW s₂ w₂)).symm.trans (eqSig.symm_apply_apply ⟨s₂, w₂⟩))
      right_inv := fun ι' ↦ by
        ext s'
        · rename_i u' w'
          have hp := (congrArg eqSig (hfib_eq s' w')).symm.trans (eqSig.apply_symm_apply ⟨s', w'⟩)
          have hu : ∀ hpf,
              (⟨eM.toEquiv (eM.toEquiv.symm u'.1), hpf⟩ : {v' : V' // ∀ t, v' ≠ pos' t}) = u' :=
            fun _ ↦ Subtype.ext (eM.toEquiv.apply_symm_apply u'.1)
          dsimp only; rw [hu]
          exact congrArg (fun p : Σ t, W' t ↦ ι'.splitExt p.1 u' p.2) hp
        · rename_i s₂' w₁' w₂'
          exact congrArg₂ (fun (p₁ p₂ : Σ t, W' t) ↦ ι'.splitCross p₁.1 p₂.1 p₁.2 p₂.2)
            ((congrArg eqSig (hfib_eq s' w₁')).symm.trans (eqSig.apply_symm_apply ⟨s', w₁'⟩))
            ((congrArg eqSig (hfib_eq s₂' w₂')).symm.trans (eqSig.apply_symm_apply ⟨s₂', w₂'⟩)) }

/-- Multi-insertion congruence along `MatrixIso` and index bijection `eS : S ≃ S'`. -/
noncomputable def MatrixIso.insertMultiIso {V V' S S' : Type*} {M : SymMat V} {M' : SymMat V'}
    {W : S → Type*} [∀ s, Fintype (W s)] {W' : S' → Type*} [∀ s', Fintype (W' s')]
    {N : ∀ s : S, SymMat (W s)} {N' : ∀ s' : S', SymMat (W' s')}
    {pos : S ↪ V} {pos' : S' ↪ V'}
    (eM : MatrixIso M M') (eS : S ≃ S') (eN : ∀ s : S, MatrixIso (N s) (N' (eS s)))
    (hpos : ∀ s : S, eM.toEquiv (pos s) = pos' (eS s)) (ι : MultiDecompMap M W pos) :
    MatrixIso (M.insertMulti N pos ι)
      (M'.insertMulti N' pos' (ι.equivOfIso eM eS (fun s ↦ (eN s).toEquiv) hpos)) := by
  let eqObj := MultiDecompMap.equivOfIso (M := M) (M' := M') eM eS (fun s ↦ (eN s).toEquiv) hpos
  let ι' := eqObj ι
  have hback : eqObj.symm ι' = ι := eqObj.symm_apply_apply ι
  let eqRem : {u : V // ∀ s : S, u ≠ pos s} ≃ {u' : V' // ∀ s' : S', u' ≠ pos' s'} :=
    { toFun := fun u ↦ ⟨eM.toEquiv u.1, fun s' hs' ↦ u.2 (eS.symm s')
        (eM.toEquiv.injective (by rw [hs', hpos (eS.symm s'), eS.apply_symm_apply]))⟩
      invFun := fun u' ↦ ⟨eM.toEquiv.symm u'.1, fun s hs ↦ u'.2 (eS s)
        (by have := congrArg eM.toEquiv hs; simpa [hpos s] using this)⟩
      left_inv := fun u ↦ Subtype.ext (eM.toEquiv.symm_apply_apply u.1)
      right_inv := fun u' ↦ Subtype.ext (eM.toEquiv.apply_symm_apply u'.1) }
  refine { toEquiv := Equiv.sumCongr (Equiv.sigmaCongr eS fun s ↦ (eN s).toEquiv) eqRem
           map_mat := fun x y ↦ ?_ }
  rcases x with ⟨s₁, w₁⟩ | u₁ <;> rcases y with ⟨s₂, w₂⟩ | u₂
  · by_cases hs : s₁ = s₂
    · subst hs
      change (M.insertMulti N pos ι).mat (Sum.inl ⟨s₁, w₁⟩) (Sum.inl ⟨s₁, w₂⟩) =
        (M'.insertMulti N' pos' ι').mat
          (Sum.inl ⟨eS s₁, (eN s₁).toEquiv w₁⟩) (Sum.inl ⟨eS s₁, (eN s₁).toEquiv w₂⟩)
      exact (SymMat.insertMulti_mat_inl_same M N pos ι s₁ w₁ w₂).trans
        (((eN s₁).map_mat w₁ w₂).trans
          (SymMat.insertMulti_mat_inl_same M' N' pos' ι' (eS s₁) _ _).symm)
    · change (M.insertMulti N pos ι).mat (Sum.inl ⟨s₁, w₁⟩) (Sum.inl ⟨s₂, w₂⟩) =
        (M'.insertMulti N' pos' ι').mat
          (Sum.inl ⟨eS s₁, (eN s₁).toEquiv w₁⟩) (Sum.inl ⟨eS s₂, (eN s₂).toEquiv w₂⟩)
      have hcr : ι.splitCross s₁ s₂ w₁ w₂ =
          ι'.splitCross (eS s₁) (eS s₂) ((eN s₁).toEquiv w₁) ((eN s₂).toEquiv w₂) := by
        simpa [eqObj, MultiDecompMap.equivOfIso] using
          (congrFun (congrFun (congrFun (congrFun (congrArg MultiDecompMap.splitCross hback) s₁)
            s₂) w₁) w₂).symm
      exact (SymMat.insertMulti_mat_inl_ne M N pos ι hs w₁ w₂).trans
        (hcr.trans (SymMat.insertMulti_mat_inl_ne M' N' pos' ι' (fun e ↦ hs (eS.injective e))
          ((eN s₁).toEquiv w₁) ((eN s₂).toEquiv w₂)).symm)
  · change ι.splitExt s₁ u₂ w₁ = ι'.splitExt (eS s₁) (eqRem u₂) ((eN s₁).toEquiv w₁)
    simpa [eqObj, MultiDecompMap.equivOfIso, eqRem] using
      (congrFun (congrFun (congrFun (congrArg MultiDecompMap.splitExt hback) s₁) u₂) w₁).symm
  · change ι.splitExt s₂ u₁ w₂ = ι'.splitExt (eS s₂) (eqRem u₁) ((eN s₂).toEquiv w₂)
    simpa [eqObj, MultiDecompMap.equivOfIso, eqRem] using
      (congrFun (congrFun (congrFun (congrArg MultiDecompMap.splitExt hback) s₂) u₁) w₂).symm
  · exact eM.map_mat u₁.1 u₂.1

/-! ### Sequential insertion (`insertSeq`) and equivalence with `insertMulti` (Eqs. (3.3)–(3.4)) -/

/-- Initial prefix `Fin k ↪ V` of `pos : Fin (k + 1) ↪ V`. -/
@[expose] def finPosInit {V : Type*} {k : ℕ} (pos : Fin (k + 1) ↪ V) : Fin k ↪ V :=
  ⟨fun r ↦ pos r.castSucc, fun _ _ h ↦ Fin.castSucc_injective k (pos.injective h)⟩

@[simp]
lemma finPosInit_apply {V : Type*} {k : ℕ} (pos : Fin (k + 1) ↪ V) (r : Fin k) :
    finPosInit pos r = pos r.castSucc := by rfl

/-- Bundled vertex set and uninserted-vertex embedding for `k`-step sequential insertion. -/
@[expose] def seqVertPkg (V : Type u) : ∀ (k : ℕ), (Fin k → Type u) → ∀ (pos : Fin k ↪ V),
    Σ U : Type u, ({u : V // ∀ r : Fin k, u ≠ pos r} ↪ U)
  | 0, _, _ => ⟨V, ⟨Subtype.val, Subtype.val_injective⟩⟩
  | k + 1, W, pos =>
    let prev := seqVertPkg V k (fun r ↦ W r.castSucc) (finPosInit pos)
    let hvLast : ∀ r : Fin k, pos (Fin.last k) ≠ finPosInit pos r := fun r h ↦
      Fin.ne_of_gt (Fin.castSucc_lt_last r) (pos.injective h)
    ⟨SingleInsertVert prev.1 (W (Fin.last k)) (prev.2 ⟨pos (Fin.last k), hvLast⟩),
      ⟨fun u ↦ Sum.inr ⟨prev.2 ⟨u.1, fun r ↦ u.2 r.castSucc⟩,
          fun h ↦ u.2 (Fin.last k) (Subtype.mk.inj (prev.2.injective h))⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (prev.2.injective
          (Subtype.mk.inj (Sum.inr.inj h))))⟩⟩

/-- Vertex set of `k`-step sequential insertion `(N_{k-1} ↪ (⋯ (N_0 ↪ M) ⋯))` (Eq. (3.3)). -/
abbrev SeqInsertVert (V : Type u) {k : ℕ} (W : Fin k → Type u) (pos : Fin k ↪ V) : Type u :=
  (seqVertPkg V k W pos).1

/-- Bundled sequential decomposing maps and insertion for ordinary matrices. -/
noncomputable def seqDecompAndInsert {V : Type u} (M : SymMat V) :
    ∀ (k : ℕ) {W : Fin k → Type u} (_N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)]
      (pos : Fin k ↪ V), Σ D : Type u, D → SymMat (SeqInsertVert V W pos)
  | 0, _, _, _, _ => ⟨PUnit, fun _ ↦ M⟩
  | k + 1, W, N, _, pos =>
    let prevVert := seqVertPkg V k (fun r ↦ W r.castSucc) (finPosInit pos)
    let prevPkg := seqDecompAndInsert M k (fun r ↦ N r.castSucc) (finPosInit pos)
    let vLast := prevVert.2 ⟨pos (Fin.last k), fun r h ↦
      Fin.ne_of_gt (Fin.castSucc_lt_last r) (pos.injective h)⟩
    ⟨Σ d : prevPkg.1, SingleDecompMap (W := W (Fin.last k)) (prevPkg.2 d) vLast,
      fun p ↦ (prevPkg.2 p.1).insertSingle (N (Fin.last k)) vLast p.2⟩

/-- Iterated decomposing map type for `k`-step sequential insertion (Equation (3.3)). -/
abbrev SeqDecompMap {V : Type u} (M : SymMat V) {k : ℕ} {W : Fin k → Type u}
    (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)] (pos : Fin k ↪ V) : Type u :=
  (seqDecompAndInsert M k N pos).1

/-- Sequential multi-vertex insertion `(N_{k-1} ↪ (⋯ (N_0 ↪ M) ⋯))` (Equation (3.3)). -/
noncomputable def SymMat.insertSeq {V : Type u} (M : SymMat V) {k : ℕ} {W : Fin k → Type u}
    (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)] (pos : Fin k ↪ V)
    (σ : SeqDecompMap M N pos) : SymMat (SeqInsertVert V W pos) :=
  (seqDecompAndInsert M k N pos).2 σ

/-- Bundled sequential extended decomposing maps and extended sequential insertion (Eq. (3.4)). -/
noncomputable def extSeqDecompAndInsert {V : Type u} (E : ExtSymMat V) :
    ∀ (k : ℕ) {W : Fin k → Type u} (_N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)]
      (pos : Fin k ↪ V), Σ D : Type u, D → ExtSymMat (SeqInsertVert V W pos)
  | 0, _, _, _, _ => ⟨PUnit, fun _ ↦ E⟩
  | k + 1, W, N, _, pos =>
    let prevVert := seqVertPkg V k (fun r ↦ W r.castSucc) (finPosInit pos)
    let prevPkg := extSeqDecompAndInsert E k (fun r ↦ N r.castSucc) (finPosInit pos)
    let vLast := prevVert.2 ⟨pos (Fin.last k), fun r h ↦
      Fin.ne_of_gt (Fin.castSucc_lt_last r) (pos.injective h)⟩
    ⟨Σ d : prevPkg.1, ExtSingleDecompMap (W := W (Fin.last k)) (prevPkg.2 d) vLast,
      fun p ↦ (prevPkg.2 p.1).insertSingle (N (Fin.last k)) vLast p.2⟩

/-- Extended sequential decomposing map type (Equation (3.4)). -/
abbrev ExtSeqDecompMap {V : Type u} (E : ExtSymMat V) {k : ℕ} {W : Fin k → Type u}
    (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)] (pos : Fin k ↪ V) : Type u :=
  (extSeqDecompAndInsert E k N pos).1

/-- Extended sequential insertion `((N_k ↪ (⋯ (N_1 ↪ (M, b)) ⋯)))` (Equation (3.4)). -/
noncomputable def ExtSymMat.insertSeq {V : Type u} (E : ExtSymMat V) {k : ℕ} {W : Fin k → Type u}
    (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)] (pos : Fin k ↪ V)
    (σ : ExtSeqDecompMap E N pos) : ExtSymMat (SeqInsertVert V W pos) :=
  (extSeqDecompAndInsert E k N pos).2 σ

private def optionEquivFinSucc (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun | none => Fin.last k | some r => r.castSucc
  invFun := Fin.lastCases none some
  left_inv | none => Fin.lastCases_last | some r => Fin.lastCases_castSucc r
  right_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)

private structure SeqMultiBundle {V : Type u} (M : SymMat V) {k : ℕ} {W : Fin k → Type u}
    (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)] (pos : Fin k ↪ V) where
  equiv : SeqDecompMap M N pos ≃ MultiDecompMap M W pos
  iso : ∀ σ : SeqDecompMap M N pos, MatrixIso (M.insertSeq N pos σ) (M.insertMulti N pos (equiv σ))
  map_rem : ∀ (σ : SeqDecompMap M N pos) (u : {v : V // ∀ r : Fin k, v ≠ pos r}),
    (iso σ).toEquiv ((seqVertPkg V k W pos).2 u) = Sum.inr u

private lemma matrixIso_trans3_toEquiv_apply {V₁ V₂ V₃ V₄ : Type*}
    {M₁ : SymMat V₁} {M₂ : SymMat V₂} {M₃ : SymMat V₃} {M₄ : SymMat V₄}
    (e₁ : MatrixIso M₁ M₂) (e₂ : MatrixIso M₂ M₃) (e₃ : MatrixIso M₃ M₄) (x : V₁) :
    (e₁.trans (e₂.trans e₃)).toEquiv x = e₃.toEquiv (e₂.toEquiv (e₁.toEquiv x)) := by
  rw [MatrixIso.trans_toEquiv, Equiv.trans_apply, MatrixIso.trans_toEquiv, Equiv.trans_apply]

private noncomputable def buildSeqMultiBundle {V : Type u} (M : SymMat V) :
    ∀ (k : ℕ) {W : Fin k → Type u} (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)]
      (pos : Fin k ↪ V), SeqMultiBundle M N pos
  | 0, W, N, _, pos =>
    { equiv := ⟨fun _ ↦ default, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun ι ↦ Subsingleton.elim _ ι⟩
      iso := fun _ ↦ (M.insertMultiEmptyIso N pos default).symm
      map_rem := fun _ _ ↦ by
        rw [MatrixIso.symm_toEquiv]; exact congrArg Sum.inr (Subtype.ext rfl) }
  | k + 1, W, N, _, pos =>
    let Winit : Fin k → Type u := fun r ↦ W r.castSucc
    let Ninit : ∀ r : Fin k, SymMat (Winit r) := fun r ↦ N r.castSucc
    let pInit := finPosInit pos
    let ih := buildSeqMultiBundle M k Ninit pInit
    let hvLast : ∀ r : Fin k, pos (Fin.last k) ≠ pInit r := fun r h ↦
      Fin.ne_of_gt (Fin.castSucc_lt_last r) (pos.injective h)
    let uLast : {v : V // ∀ r : Fin k, v ≠ pInit r} := ⟨pos (Fin.last k), hvLast⟩
    let fibEq : ∀ σ₀ : SeqDecompMap M Ninit pInit,
        SingleDecompMap (W := W (Fin.last k)) (M.insertSeq Ninit pInit σ₀)
          ((seqVertPkg V k Winit pInit).2 uLast) ≃
        SingleDecompMap (W := W (Fin.last k)) (M.insertMulti Ninit pInit (ih.equiv σ₀))
          (Sum.inr uLast) := fun σ₀ ↦
      SingleDecompMap.equivOfIso (ih.iso σ₀) (MatrixIso.refl (N (Fin.last k))).toEquiv
        (ih.map_rem σ₀ uLast)
    let sigEq : SeqDecompMap M N pos ≃
        Σ ι₀ : MultiDecompMap M Winit pInit,
          SingleDecompMap (W := W (Fin.last k)) (M.insertMulti Ninit pInit ι₀) (Sum.inr uLast) :=
      Equiv.sigmaCongr ih.equiv fibEq
    let stepEq := MultiDecompMap.stepOptionEquiv M (W (Fin.last k)) Ninit pInit
      (pos (Fin.last k)) hvLast
    let eOpt := optionEquivFinSucc k
    let eN : ∀ o : Option (Fin k),
        MatrixIso (optionMatFamily (N (Fin.last k)) Ninit o) (N (eOpt o))
      | none => MatrixIso.refl _ | some _ => MatrixIso.refl _
    have hposOpt : ∀ o : Option (Fin k),
        (MatrixIso.refl M).toEquiv (optionPos pInit (pos (Fin.last k)) hvLast o) = pos (eOpt o) :=
      fun o ↦ by rw [MatrixIso.refl_toEquiv]; cases o <;> rfl
    let reidxEq := MultiDecompMap.equivOfIso (MatrixIso.refl M) eOpt (fun o ↦ (eN o).toEquiv)
      hposOpt
    { equiv := (sigEq.trans stepEq).trans reidxEq
      iso := fun p ↦
        (MatrixIso.insertSingleIso (ih.iso p.1) (MatrixIso.refl (N (Fin.last k)))
          (ih.map_rem p.1 uLast) p.2).trans
          ((M.insertMultiStepOptionIso (N (Fin.last k)) Ninit pInit (pos (Fin.last k)) hvLast
            (ih.equiv p.1) (fibEq p.1 p.2)).trans
            (MatrixIso.insertMultiIso (MatrixIso.refl M) eOpt eN hposOpt
              (stepEq ⟨ih.equiv p.1, fibEq p.1 p.2⟩)))
      map_rem := fun p u ↦
        let uInit : {v : V // ∀ r : Fin k, v ≠ pInit r} := ⟨u.1, fun r ↦ u.2 r.castSucc⟩
        let e₁ := (ih.iso p.1).insertSingleIso (MatrixIso.refl (N (Fin.last k)))
          (ih.map_rem p.1 uLast) p.2
        let e₂ := M.insertMultiStepOptionIso (N (Fin.last k)) Ninit pInit (pos (Fin.last k)) hvLast
          (ih.equiv p.1) (fibEq p.1 p.2)
        let e₃ := (MatrixIso.refl M).insertMultiIso eOpt eN hposOpt
          (stepEq ⟨ih.equiv p.1, fibEq p.1 p.2⟩)
        let hstep1 : e₁.toEquiv ((seqVertPkg V (k + 1) W pos).2 u) =
            Sum.inr ⟨Sum.inr uInit, fun h ↦
              u.2 (Fin.last k) (congrArg Subtype.val (Sum.inr.inj h))⟩ :=
          congrArg Sum.inr (Subtype.ext (ih.map_rem p.1 uInit))
        (matrixIso_trans3_toEquiv_apply e₁ e₂ e₃ ((seqVertPkg V (k + 1) W pos).2 u)).trans
          ((congrArg (fun x ↦ e₃.toEquiv (e₂.toEquiv x)) hstep1).trans
            (congrArg Sum.inr (Subtype.ext (by
              change (MatrixIso.refl M).toEquiv u.1 = u.1; simp)))) }

/-- Canonical bijection between `k`-step `SeqDecompMap` (Eq. (3.3)) and `MultiDecompMap`. -/
noncomputable def SeqDecompMap.equivMulti {V : Type u} (M : SymMat V) {k : ℕ}
    {W : Fin k → Type u} (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)]
    (pos : Fin k ↪ V) : SeqDecompMap M N pos ≃ MultiDecompMap M W pos :=
  (buildSeqMultiBundle M k N pos).equiv

/-- Canonical isomorphism between `k`-step `insertSeq` (Eq. (3.3)) and `insertMulti`. -/
noncomputable def SymMat.insertSeqIsoMulti {V : Type u} (M : SymMat V) {k : ℕ}
    {W : Fin k → Type u} (N : ∀ r : Fin k, SymMat (W r)) [∀ r, Fintype (W r)]
    (pos : Fin k ↪ V) (σ : SeqDecompMap M N pos) :
    MatrixIso (M.insertSeq N pos σ) (M.insertMulti N pos (SeqDecompMap.equivMulti M N pos σ)) :=
  (buildSeqMultiBundle M k N pos).iso σ

/-! ### Proposition 3.2: Connectedness of insertion (`main.tex` lines 2281–2395) -/

/-- Proposition 3.2 (`main.tex` lines 2281–2395): if `M` and `N` are both connected, then
`(N ↪_{(v₀, ι)} M)` is connected. -/
theorem prop_3_2_insertSingle_isConn {V W : Type*} [Fintype W] {M : SymMat V} {N : SymMat W}
    (hM : M.IsConn) (hN : N.IsConn) (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) :
    (M.insertSingle N v₀ ι).IsConn := by
  rw [SymMat.isConn_iff]
  obtain ⟨w₁, w₂, hw₁₂⟩ := hN.nontrivial
  have hnt : Nontrivial (SingleInsertVert V W v₀) :=
    ⟨⟨Sum.inl w₁, Sum.inl w₂, fun e ↦ hw₁₂ (Sum.inl.inj e)⟩⟩
  have : Nonempty (SingleInsertVert V W v₀) := ⟨Sum.inl w₁⟩
  have hWreach : ∀ a b : W,
      (M.insertSingle N v₀ ι).supportGraph.Reachable (Sum.inl a) (Sum.inl b) := fun a b ↦ by
    obtain ⟨p⟩ := ((SymMat.isGraphConnected_iff N).mp hN.isGraphConnected).preconnected a b
    induction p with
    | nil => exact .rfl
    | @cons x y _ hadj _ ih =>
      exact (((SymMat.supportGraph_adj _ (Sum.inl x) (Sum.inl y)).mpr
        ((SymMat.supportGraph_adj N x y).mp hadj)).reachable).trans ih
  have hUwalk : ∀ {a b : V}, M.supportGraph.Walk a b → b = v₀ → ∀ (ha : a ≠ v₀),
      (M.insertSingle N v₀ ι).supportGraph.Reachable (Sum.inr ⟨a, ha⟩) (Sum.inl w₁) := by
    intro a b p; induction p with
    | nil => intro hb ha; exact (ha hb).elim
    | @cons a c _ hadj _ ih =>
      intro hb ha
      by_cases hc : c = v₀
      · have hpos : 0 < M.mat a v₀ := hc ▸ (SymMat.supportGraph_adj M a c).mp hadj
        obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by rw [ι.sum_split ⟨a, ha⟩]; exact Nat.ne_of_gt hpos)
        exact (((SymMat.supportGraph_adj _ (Sum.inr ⟨a, ha⟩) (Sum.inl w)).mpr
          (Nat.pos_of_ne_zero hw)).reachable).trans (hWreach w w₁)
      · exact (((SymMat.supportGraph_adj _
            (Sum.inr (⟨a, ha⟩ : {u : V // u ≠ v₀}))
            (Sum.inr (⟨c, hc⟩ : {u : V // u ≠ v₀}))).mpr
          ((SymMat.supportGraph_adj M a c).mp hadj)).reachable).trans (ih hb hc)
  have htoW₁ : ∀ z : SingleInsertVert V W v₀,
      (M.insertSingle N v₀ ι).supportGraph.Reachable z (Sum.inl w₁) := fun
    | Sum.inl w => hWreach w w₁
    | Sum.inr u =>
      let ⟨p⟩ := ((SymMat.isGraphConnected_iff M).mp hM.isGraphConnected).preconnected u.1 v₀
      hUwalk p rfl u.2
  exact ⟨hnt, ⟨fun x y ↦ (htoW₁ x).trans (htoW₁ y).symm⟩⟩

/-- `Fin`-indexed Proposition 3.2: if `M` and `N` are connected, `M.finInsertSingle N i ι` is
connected. -/
theorem prop_3_2_finInsertSingle_isConn {m n : ℕ} {M : AdjMatrix m} {N : AdjMatrix n}
    (hM : M.IsConn) (hN : N.IsConn) (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i) :
    (M.finInsertSingle N i ι).IsConn :=
  (M.finInsertSingleIso N i ι).isConn_iff.mpr (prop_3_2_insertSingle_isConn hM hN i ι)

/-- Multi-vertex generalization of Proposition 3.2: if `M` and every `N s` (`[Finite S]`) are
connected, then `M.insertMulti N pos ι` is connected. -/
theorem SymMat.insertMulti_isConn {V : Type u} {S : Type*} [Finite S] {M : SymMat V}
    {W : S → Type u} {N : ∀ s : S, SymMat (W s)} [∀ s, Fintype (W s)]
    (hM : M.IsConn) (hN : ∀ s, (N s).IsConn) (pos : S ↪ V) (ι : MultiDecompMap M W pos) :
    (M.insertMulti N pos ι).IsConn := by
  cases nonempty_fintype S
  let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let WFin : Fin (Fintype.card S) → Type u := fun r ↦ W (eS r)
  let posFin : Fin (Fintype.card S) ↪ V := eS.toEmbedding.trans pos
  let NFin : ∀ r : Fin (Fintype.card S), SymMat (WFin r) := fun r ↦ N (eS r)
  have hpos : ∀ s : S, (MatrixIso.refl M).toEquiv (pos s) = posFin (eS.symm s) := fun s ↦ by
    simp [posFin]
  let eN : ∀ s : S, MatrixIso (N s) (NFin (eS.symm s)) := fun s ↦
    { toEquiv := Equiv.cast (congrArg W (eS.apply_symm_apply s)).symm
      map_mat := fun w₁ w₂ ↦ by
        let hs := eS.apply_symm_apply s
        have h : ∀ {a b : S} (hab : a = b) (A : ∀ t, SymMat (W t)) (x y : W b),
            (A b).mat x y =
              (A a).mat (Equiv.cast (congrArg W hab.symm) x)
                (Equiv.cast (congrArg W hab.symm) y) := by
          intro a b hab A x y; subst hab; rfl
        exact h hs N w₁ w₂ }
  let eqD := MultiDecompMap.equivOfIso (W := W) (W' := WFin) (MatrixIso.refl M) eS.symm
    (fun s ↦ (eN s).toEquiv) hpos
  have hiso1 : MatrixIso (M.insertMulti N pos ι) (M.insertMulti NFin posFin (eqD ι)) :=
    MatrixIso.insertMultiIso (MatrixIso.refl M) eS.symm eN hpos ι
  let σ := (SeqDecompMap.equivMulti M NFin posFin).symm (eqD ι)
  have hiso2 : MatrixIso (M.insertSeq NFin posFin σ) (M.insertMulti NFin posFin (eqD ι)) := by
    simpa [σ] using M.insertSeqIsoMulti NFin posFin σ
  rw [hiso1.isConn_iff, ← hiso2.isConn_iff]
  have hseq : ∀ (k : ℕ) {Wk : Fin k → Type u} (Nk : ∀ r : Fin k, SymMat (Wk r))
      [∀ r, Fintype (Wk r)] (hk : ∀ r, (Nk r).IsConn) (pk : Fin k ↪ V)
      (σk : SeqDecompMap M Nk pk), (M.insertSeq Nk pk σk).IsConn := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ _; exact hM
    | succ m ihm =>
      intro Wk Nk _ hk pk p
      exact prop_3_2_insertSingle_isConn
        (ihm (fun r ↦ Nk r.castSucc) (fun r ↦ hk r.castSucc) (finPosInit pk) p.1)
        (hk (Fin.last m)) _ p.2
  exact hseq (Fintype.card S) NFin (fun r ↦ hN (eS r)) posFin σ

end Papers.arxiv_2309_05009
