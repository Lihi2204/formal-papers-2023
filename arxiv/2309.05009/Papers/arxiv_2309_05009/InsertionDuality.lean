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

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2309_05009.Insertion

/-!
# Insertion Duality, Direct-Sum Splitting, and Quotient Inversion

Formalizes componentwise splitting of single-vertex and multi-vertex insertion and the duality
between single-vertex insertion and single-block quotient contraction in Section 3 of Zhou Mai
(`arXiv:2309.05009v1`).

## Main declarations

- `Papers.arxiv_2309_05009.SingleDecompMap.restrictSumInl`,
  `SingleDecompMap.restrictSumInr`, `SingleDecompMap.restrictSigma`,
  `remark_3_1_insertSingle_sum_inl`, `remark_3_1_insertSingle_sum_inr`,
  `remark_3_1_insertSingle_sigmaSum`: Remark 3.1(2) componentwise splitting of single-vertex
  insertion into direct sums.
- `Papers.arxiv_2309_05009.activeIdx`, `fiberS`, `fiberPos`, `fiberDecomp`,
  `prop_3_3_insertMulti_sum_split`, `prop_3_3_insertMulti_active_split`,
  `prop_3_3_insertMulti_active_fibers`, `prop_3_3_insertMulti_sigmaSum`, `prop_3_3_eq_3_6`:
  Proposition 3.3 and Equation (3.6) splitting multi-vertex insertion into direct sums.
- `Papers.arxiv_2309_05009.insertSingle_submat_inl_iso`, `insertSingle_contractSingle_iso`,
  `prop_3_4_quotient_iff_insertSingle`, `prop_3_4_fin_quotient_iff_insertSingle`:
  forward quotient recovery and Proposition 3.4 duality between quotient and single-vertex
  insertion.

## Source correspondence

Formalizes Remark 3.1(2) (`main.tex` lines 2106–2119), Proposition 3.3 and Equation (3.6)
(`main.tex` lines 2401–2471), and Proposition 3.4 (`main.tex` lines 2476–2553) of Zhou Mai,
*Dual of the Hopf Algebra Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Remark 3.1(2): componentwise splitting of single-vertex insertion
(`main.tex` lines 2106–2119) -/

/-- Restrict a decomposing map at `Sum.inl v₁` of `M₁.sum M₂` to `M₁` at `v₁`. -/
def SingleDecompMap.restrictSumInl {V₁ V₂ W : Type*} [Fintype W]
    {M₁ : SymMat V₁} {M₂ : SymMat V₂} {v₁ : V₁}
    (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inl v₁)) :
    SingleDecompMap (W := W) M₁ v₁ where
  split u w := ι.split ⟨Sum.inl u.1, fun h ↦ u.2 (Sum.inl.inj h)⟩ w
  sum_split u := ι.sum_split ⟨Sum.inl u.1, fun h ↦ u.2 (Sum.inl.inj h)⟩

@[simp] lemma SingleDecompMap.restrictSumInl_split {V₁ V₂ W : Type*} [Fintype W]
    {M₁ : SymMat V₁} {M₂ : SymMat V₂} {v₁ : V₁}
    (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inl v₁))
    (u : {u : V₁ // u ≠ v₁}) (w : W) :
    ι.restrictSumInl.split u w = ι.split ⟨Sum.inl u.1, fun h ↦ u.2 (Sum.inl.inj h)⟩ w := by
  rfl

/-- Restrict a decomposing map at `Sum.inr v₂` of `M₁.sum M₂` to `M₂` at `v₂`. -/
def SingleDecompMap.restrictSumInr {V₁ V₂ W : Type*} [Fintype W]
    {M₁ : SymMat V₁} {M₂ : SymMat V₂} {v₂ : V₂}
    (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inr v₂)) :
    SingleDecompMap (W := W) M₂ v₂ where
  split u w := ι.split ⟨Sum.inr u.1, fun h ↦ u.2 (Sum.inr.inj h)⟩ w
  sum_split u := ι.sum_split ⟨Sum.inr u.1, fun h ↦ u.2 (Sum.inr.inj h)⟩

@[simp] lemma SingleDecompMap.restrictSumInr_split {V₁ V₂ W : Type*} [Fintype W]
    {M₁ : SymMat V₁} {M₂ : SymMat V₂} {v₂ : V₂}
    (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inr v₂))
    (u : {u : V₂ // u ≠ v₂}) (w : W) :
    ι.restrictSumInr.split u w = ι.split ⟨Sum.inr u.1, fun h ↦ u.2 (Sum.inr.inj h)⟩ w := by
  rfl

private lemma singleSplit_eq_zero {V W : Type*} [Fintype W] {M : SymMat V} {v₀ : V}
    (ι : SingleDecompMap (W := W) M v₀) (u : {u : V // u ≠ v₀})
    (h0 : M.mat u.1 v₀ = 0) (w : W) : ι.split u w = 0 :=
  Finset.sum_eq_zero_iff.mp ((ι.sum_split u).trans h0) w (Finset.mem_univ w)

/-- Binary left-summand splitting (Remark 3.1(2)): single-vertex insertion into `M₁.sum M₂` at
`Sum.inl v₁` is isomorphic to `(M₁.insertSingle N v₁ ι.restrictSumInl).sum M₂`. -/
def remark_3_1_insertSingle_sum_inl {V₁ V₂ W : Type*} [Fintype W]
    (M₁ : SymMat V₁) (M₂ : SymMat V₂) (N : SymMat W) (v₁ : V₁)
    (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inl v₁)) :
    MatrixIso ((M₁.sum M₂).insertSingle N (Sum.inl v₁) ι)
      ((M₁.insertSingle N v₁ ι.restrictSumInl).sum M₂) where
  toEquiv :=
    { toFun := fun
        | Sum.inl w => Sum.inl (Sum.inl w)
        | Sum.inr ⟨Sum.inl u, h⟩ => Sum.inl (Sum.inr ⟨u, fun e ↦ h (congrArg Sum.inl e)⟩)
        | Sum.inr ⟨Sum.inr v₂, _⟩ => Sum.inr v₂
      invFun := fun
        | Sum.inl (Sum.inl w) => Sum.inl w
        | Sum.inl (Sum.inr u) => Sum.inr ⟨Sum.inl u.1, fun h ↦ u.2 (Sum.inl.inj h)⟩
        | Sum.inr v₂ => Sum.inr ⟨Sum.inr v₂, Sum.inr_ne_inl⟩
      left_inv := fun | Sum.inl _ | Sum.inr ⟨Sum.inl _, _⟩ | Sum.inr ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr _) | Sum.inr _ => rfl }
  map_mat x y := by
    rcases x with w₁ | ⟨u₁ | v₂, h₁⟩ <;> rcases y with w₂ | ⟨u₂ | v₂', h₂⟩ <;>
      simp [singleSplit_eq_zero]

/-- Binary right-summand splitting (Remark 3.1(2)): single-vertex insertion into `M₁.sum M₂` at
`Sum.inr v₂` is isomorphic to `M₁.sum (M₂.insertSingle N v₂ ι.restrictSumInr)`. -/
def remark_3_1_insertSingle_sum_inr {V₁ V₂ W : Type*} [Fintype W]
    (M₁ : SymMat V₁) (M₂ : SymMat V₂) (N : SymMat W) (v₂ : V₂)
    (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inr v₂)) :
    MatrixIso ((M₁.sum M₂).insertSingle N (Sum.inr v₂) ι)
      (M₁.sum (M₂.insertSingle N v₂ ι.restrictSumInr)) where
  toEquiv :=
    { toFun := fun
        | Sum.inl w => Sum.inr (Sum.inl w)
        | Sum.inr ⟨Sum.inl v₁, _⟩ => Sum.inl v₁
        | Sum.inr ⟨Sum.inr u, h⟩ => Sum.inr (Sum.inr ⟨u, fun e ↦ h (congrArg Sum.inr e)⟩)
      invFun := fun
        | Sum.inl v₁ => Sum.inr ⟨Sum.inl v₁, Sum.inl_ne_inr⟩
        | Sum.inr (Sum.inl w) => Sum.inl w
        | Sum.inr (Sum.inr u) => Sum.inr ⟨Sum.inr u.1, fun h ↦ u.2 (Sum.inr.inj h)⟩
      left_inv := fun | Sum.inl _ | Sum.inr ⟨Sum.inl _, _⟩ | Sum.inr ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun | Sum.inl _ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl }
  map_mat x y := by
    rcases x with w₁ | ⟨v₁ | u₁, h₁⟩ <;> rcases y with w₂ | ⟨v₁' | u₂, h₂⟩ <;>
      simp [singleSplit_eq_zero]

/-- `AdjClass` identity induced by `remark_3_1_insertSingle_sum_inl`. -/
theorem remark_3_1_insertSingle_sum_inl_adjClass {V₁ V₂ W : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype W]
    {M₁ : SymMat V₁} {M₂ : SymMat V₂} {N : SymMat W}
    (hM₁ : M₁.NoIsolated) (hM₂ : M₂.NoIsolated) (hN : N.NoIsolated)
    (v₁ : V₁) (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inl v₁)) :
    AdjClass.ofSymMat ((M₁.sum M₂).insertSingle N (Sum.inl v₁) ι)
      (SymMat.noIsolated_insertSingle ((SymMat.noIsolated_sum_iff M₁ M₂).mpr ⟨hM₁, hM₂⟩)
        hN (Sum.inl v₁) ι) =
      AdjClass.ofSymMat (M₁.insertSingle N v₁ ι.restrictSumInl)
        (SymMat.noIsolated_insertSingle hM₁ hN v₁ ι.restrictSumInl) *
      AdjClass.ofSymMat M₂ hM₂ := by
  rw [← AdjClass.ofSymMat_sum, AdjClass.ofSymMat_eq_iff]
  exact ⟨remark_3_1_insertSingle_sum_inl M₁ M₂ N v₁ ι⟩

/-- `AdjClass` identity induced by `remark_3_1_insertSingle_sum_inr`. -/
theorem remark_3_1_insertSingle_sum_inr_adjClass {V₁ V₂ W : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype W]
    {M₁ : SymMat V₁} {M₂ : SymMat V₂} {N : SymMat W}
    (hM₁ : M₁.NoIsolated) (hM₂ : M₂.NoIsolated) (hN : N.NoIsolated)
    (v₂ : V₂) (ι : SingleDecompMap (W := W) (M₁.sum M₂) (Sum.inr v₂)) :
    AdjClass.ofSymMat ((M₁.sum M₂).insertSingle N (Sum.inr v₂) ι)
      (SymMat.noIsolated_insertSingle ((SymMat.noIsolated_sum_iff M₁ M₂).mpr ⟨hM₁, hM₂⟩)
        hN (Sum.inr v₂) ι) =
      AdjClass.ofSymMat M₁ hM₁ *
      AdjClass.ofSymMat (M₂.insertSingle N v₂ ι.restrictSumInr)
        (SymMat.noIsolated_insertSingle hM₂ hN v₂ ι.restrictSumInr) := by
  rw [← AdjClass.ofSymMat_sum, AdjClass.ofSymMat_eq_iff]
  exact ⟨remark_3_1_insertSingle_sum_inr M₁ M₂ N v₂ ι⟩

/-- Restrict a decomposing map at `⟨j, v₀⟩` of `SymMat.sigmaSum M_fam` to `M_fam j` at `v₀`. -/
def SingleDecompMap.restrictSigma {I₀ : Type*} {V : I₀ → Type*} {W : Type*} [Fintype W]
    (M_fam : ∀ i : I₀, SymMat (V i)) (j : I₀) (v₀ : V j)
    (ι : SingleDecompMap (W := W) (SymMat.sigmaSum M_fam) ⟨j, v₀⟩) :
    SingleDecompMap (W := W) (M_fam j) v₀ where
  split u w := ι.split ⟨⟨j, u.1⟩, fun h ↦ u.2 (eq_of_heq (Sigma.ext_iff.mp h).2)⟩ w
  sum_split u := (ι.sum_split _).trans (SymMat.sigmaSum_mat_same M_fam j u.1 v₀)

@[simp] lemma SingleDecompMap.restrictSigma_split {I₀ : Type*} {V : I₀ → Type*} {W : Type*}
    [Fintype W] (M_fam : ∀ i : I₀, SymMat (V i)) (j : I₀) (v₀ : V j)
    (ι : SingleDecompMap (W := W) (SymMat.sigmaSum M_fam) ⟨j, v₀⟩)
    (u : {u : V j // u ≠ v₀}) (w : W) :
    (ι.restrictSigma M_fam j v₀).split u w =
      ι.split ⟨⟨j, u.1⟩, fun h ↦ u.2 (eq_of_heq (Sigma.ext_iff.mp h).2)⟩ w := by
  rfl

private lemma sigma_cast_eq' {I₀ : Type*} {V : I₀ → Type*} {i j : I₀} (h : i = j) (v : V i) :
    (⟨j, h ▸ v⟩ : Σ k : I₀, V k) = ⟨i, v⟩ := by subst h; rfl

/-- Remark 3.1(2) (`main.tex` lines 2106–2119): inserting `N` at `⟨j, v₀⟩` into
`SymMat.sigmaSum M_fam` is canonically isomorphic to the direct sum of the untouched summands
`i ≠ j` and `(M_fam j).insertSingle N v₀ (ι.restrictSigma M_fam j v₀)`. -/
noncomputable def remark_3_1_insertSingle_sigmaSum {I₀ : Type*} {V : I₀ → Type*} {W : Type*}
    [Fintype W] (M_fam : ∀ i : I₀, SymMat (V i)) (N : SymMat W) (j : I₀) (v₀ : V j)
    (ι : SingleDecompMap (W := W) (SymMat.sigmaSum M_fam) ⟨j, v₀⟩) :
    MatrixIso ((SymMat.sigmaSum M_fam).insertSingle N ⟨j, v₀⟩ ι)
      ((SymMat.sigmaSum fun i : {i : I₀ // i ≠ j} ↦ M_fam i.1).sum
        ((M_fam j).insertSingle N v₀ (ι.restrictSigma M_fam j v₀))) := by
  classical
  let e : SingleInsertVert (Σ i : I₀, V i) W ⟨j, v₀⟩ ≃
      (Σ i : {i : I₀ // i ≠ j}, V i.1) ⊕ SingleInsertVert (V j) W v₀ :=
    { toFun := fun
        | Sum.inl w => Sum.inr (Sum.inl w)
        | Sum.inr ⟨⟨i, v⟩, hne⟩ =>
          if h : i = j then Sum.inr (Sum.inr ⟨h ▸ v, fun e ↦
            hne ((sigma_cast_eq' h v).symm.trans (congrArg (Sigma.mk j) e))⟩)
          else Sum.inl ⟨⟨i, h⟩, v⟩
      invFun := fun
        | Sum.inl ⟨⟨i, h⟩, v⟩ => Sum.inr ⟨⟨i, v⟩, fun e ↦ h (congrArg Sigma.fst e)⟩
        | Sum.inr (Sum.inl w) => Sum.inl w
        | Sum.inr (Sum.inr u) =>
          Sum.inr ⟨⟨j, u.1⟩, fun e ↦ u.2 (eq_of_heq (Sigma.ext_iff.mp e).2)⟩
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr ⟨⟨i, _⟩, _⟩ => by by_cases h : i = j <;> simp [h]
      right_inv := fun
        | Sum.inl ⟨⟨i, h⟩, _⟩ => by simp [h]
        | Sum.inr (Sum.inl _) => rfl
        | Sum.inr (Sum.inr _) => by simp }
  refine { toEquiv := e, map_mat := fun x y ↦ ?_ }
  rcases x with w₁ | ⟨⟨i₁, v₁⟩, h₁⟩ <;> rcases y with w₂ | ⟨⟨i₂, v₂⟩, h₂⟩
  · simp [e]
  · by_cases hi₂ : i₂ = j
    · subst hi₂; simp [e]
    · simp [e, hi₂, singleSplit_eq_zero ι ⟨⟨i₂, v₂⟩, h₂⟩
        (SymMat.sigmaSum_mat_ne M_fam hi₂ v₂ v₀) w₁]
  · by_cases hi₁ : i₁ = j
    · subst hi₁; simp [e]
    · simp [e, hi₁, singleSplit_eq_zero ι ⟨⟨i₁, v₁⟩, h₁⟩
        (SymMat.sigmaSum_mat_ne M_fam hi₁ v₁ v₀) w₂]
  · by_cases hi₁ : i₁ = j <;> by_cases hi₂ : i₂ = j
    · subst hi₁ hi₂; simp [e]
    · subst hi₁; simp [e, hi₂, SymMat.sigmaSum_mat_ne M_fam (Ne.symm hi₂) v₁ v₂]
    · subst hi₂; simp [e, hi₁, SymMat.sigmaSum_mat_ne M_fam hi₁ v₁ v₂]
    · by_cases h12 : i₁ = i₂
      · subst h12; simp [e, hi₁]
      · have hne : (⟨i₁, hi₁⟩ : {i : I₀ // i ≠ j}) ≠ ⟨i₂, hi₂⟩ :=
          fun h ↦ h12 (congrArg Subtype.val h)
        dsimp only [e, Equiv.coe_fn_mk]; split_ifs
        rw [SymMat.insertSingle_mat_inr_inr, SymMat.sum_mat_inl_inl,
          SymMat.sigmaSum_mat_ne M_fam h12, SymMat.sigmaSum_mat_ne _ hne]

/-- `AdjClass` identity for Remark 3.1(2) (`main.tex` lines 2115–2118). -/
theorem remark_3_1_insertSingle_sigmaSum_adjClass {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {V : I₀ → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {W : Type*} [Fintype W]
    (M_fam : ∀ i : I₀, SymMat (V i)) (N : SymMat W)
    (hM : ∀ i : I₀, (M_fam i).NoIsolated) (hN : N.NoIsolated)
    (j : I₀) (v₀ : V j) (ι : SingleDecompMap (W := W) (SymMat.sigmaSum M_fam) ⟨j, v₀⟩) :
    AdjClass.ofSymMat ((SymMat.sigmaSum M_fam).insertSingle N ⟨j, v₀⟩ ι)
      (SymMat.noIsolated_insertSingle ((SymMat.noIsolated_sigmaSum_iff M_fam).mpr hM)
        hN ⟨j, v₀⟩ ι) =
      (∏ i : {i : I₀ // i ≠ j}, AdjClass.ofSymMat (M_fam i.1) (hM i.1)) *
      AdjClass.ofSymMat ((M_fam j).insertSingle N v₀ (ι.restrictSigma M_fam j v₀))
        (SymMat.noIsolated_insertSingle (hM j) hN v₀ (ι.restrictSigma M_fam j v₀)) := by
  have h1 : (SymMat.sigmaSum fun i : {i : I₀ // i ≠ j} ↦ M_fam i.1).NoIsolated :=
    (SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1
  have h2 : ((M_fam j).insertSingle N v₀ (ι.restrictSigma M_fam j v₀)).NoIsolated :=
    SymMat.noIsolated_insertSingle (hM j) hN v₀ (ι.restrictSigma M_fam j v₀)
  rw [← AdjClass.ofSymMat_sigmaSum (fun i : {i : I₀ // i ≠ j} ↦ M_fam i.1) fun i ↦ hM i.1,
    ← AdjClass.ofSymMat_sum _ _ h1 h2, AdjClass.ofSymMat_eq_iff]
  exact ⟨remark_3_1_insertSingle_sigmaSum M_fam N j v₀ ι⟩

/-! ### Proposition 3.3 and Equation (3.6): multi-vertex insertion into direct sums
(`main.tex` lines 2401–2471) -/

private lemma splitExt_eq_zero {V S : Type*} {M : SymMat V} {W : S → Type*} [∀ s, Fintype (W s)]
    {pos : S ↪ V} (ι : MultiDecompMap M W pos) (s : S)
    (u : {v : V // ∀ t : S, v ≠ pos t}) (h0 : M.mat (pos s) u.1 = 0) (w : W s) :
    ι.splitExt s u w = 0 :=
  Finset.sum_eq_zero_iff.mp ((ι.sum_splitExt s u).trans h0) w (Finset.mem_univ w)

private lemma splitCross_eq_zero {V S : Type*} {M : SymMat V} {W : S → Type*} [∀ s, Fintype (W s)]
    {pos : S ↪ V} (ι : MultiDecompMap M W pos) (s₁ s₂ : S)
    (h0 : M.mat (pos s₁) (pos s₂) = 0) (w₁ : W s₁) (w₂ : W s₂) :
    ι.splitCross s₁ s₂ w₁ w₂ = 0 :=
  Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp
    ((ι.sum_splitCross s₁ s₂).trans h0) w₁ (Finset.mem_univ w₁)) w₂ (Finset.mem_univ w₂)

private def leftVal {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂)
    (s : {s : S // (pos s).isLeft = true}) : V₁ :=
  match h : pos s.1 with
  | Sum.inl v₁ => v₁
  | Sum.inr _ => False.elim (by have hs := s.2; simp [h] at hs)

private lemma leftVal_spec {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂)
    (s : {s : S // (pos s).isLeft = true}) : pos s.1 = Sum.inl (leftVal pos s) := by
  dsimp only [leftVal]
  split
  · assumption
  · have hs := s.2; simp [*] at hs

/-- Left-summand restriction of an embedding `pos : S ↪ V₁ ⊕ V₂`. -/
def multiLeftPos {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂) :
    {s : S // (pos s).isLeft = true} ↪ V₁ where
  toFun := leftVal pos
  inj' s₁ s₂ h := Subtype.ext (pos.injective
    ((leftVal_spec pos s₁).trans ((congrArg Sum.inl h).trans (leftVal_spec pos s₂).symm)))

private def rightVal {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂)
    (s : {s : S // (pos s).isLeft = false}) : V₂ :=
  match h : pos s.1 with
  | Sum.inr v₂ => v₂
  | Sum.inl _ => False.elim (by have hs := s.2; simp [h] at hs)

private lemma rightVal_spec {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂)
    (s : {s : S // (pos s).isLeft = false}) : pos s.1 = Sum.inr (rightVal pos s) := by
  dsimp only [rightVal]
  split
  · assumption
  · have hs := s.2; simp [*] at hs

/-- Right-summand restriction of an embedding `pos : S ↪ V₁ ⊕ V₂`. -/
def multiRightPos {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂) :
    {s : S // (pos s).isLeft = false} ↪ V₂ where
  toFun := rightVal pos
  inj' s₁ s₂ h := Subtype.ext (pos.injective
    ((rightVal_spec pos s₁).trans ((congrArg Sum.inr h).trans (rightVal_spec pos s₂).symm)))

private lemma inl_ne_pos {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂)
    (u : {v : V₁ // ∀ t : {s : S // (pos s).isLeft = true}, v ≠ multiLeftPos pos t}) (s : S) :
    Sum.inl u.1 ≠ pos s := fun h ↦ by
  have his : (pos s).isLeft = true := by simp [← h]
  exact u.2 ⟨s, his⟩ (Sum.inl.inj ((leftVal_spec pos ⟨s, his⟩).symm.trans h.symm)).symm

private lemma inr_ne_pos {V₁ V₂ S : Type*} (pos : S ↪ V₁ ⊕ V₂)
    (u : {v : V₂ // ∀ t : {s : S // (pos s).isLeft = false}, v ≠ multiRightPos pos t}) (s : S) :
    Sum.inr u.1 ≠ pos s := fun h ↦ by
  have his : (pos s).isLeft = false := by simp [← h]
  exact u.2 ⟨s, his⟩ (Sum.inr.inj ((rightVal_spec pos ⟨s, his⟩).symm.trans h.symm)).symm

/-- Restrict `MultiDecompMap` on `M₁.sum M₂` to the left summand `M₁`. -/
def MultiDecompMap.restrictSumLeft {V₁ V₂ S : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    {W : S → Type*} [∀ s, Fintype (W s)] {pos : S ↪ V₁ ⊕ V₂}
    (ι : MultiDecompMap (M₁.sum M₂) W pos) :
    MultiDecompMap M₁ (fun s : {s : S // (pos s).isLeft = true} ↦ W s.1) (multiLeftPos pos) where
  splitExt s u w := ι.splitExt s.1 ⟨Sum.inl u.1, inl_ne_pos pos u⟩ w
  sum_splitExt s u := (ι.sum_splitExt s.1 _).trans
    (by rw [leftVal_spec pos s, SymMat.sum_mat_inl_inl]; rfl)
  splitCross s₁ s₂ := ι.splitCross s₁.1 s₂.1
  symm_splitCross s₁ s₂ := ι.symm_splitCross s₁.1 s₂.1
  sum_splitCross s₁ s₂ := (ι.sum_splitCross s₁.1 s₂.1).trans
    (by rw [leftVal_spec pos s₁, leftVal_spec pos s₂, SymMat.sum_mat_inl_inl]; rfl)

/-- Restrict `MultiDecompMap` on `M₁.sum M₂` to the right summand `M₂`. -/
def MultiDecompMap.restrictSumRight {V₁ V₂ S : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    {W : S → Type*} [∀ s, Fintype (W s)] {pos : S ↪ V₁ ⊕ V₂}
    (ι : MultiDecompMap (M₁.sum M₂) W pos) :
    MultiDecompMap M₂ (fun s : {s : S // (pos s).isLeft = false} ↦ W s.1)
      (multiRightPos pos) where
  splitExt s u w := ι.splitExt s.1 ⟨Sum.inr u.1, inr_ne_pos pos u⟩ w
  sum_splitExt s u := (ι.sum_splitExt s.1 _).trans
    (by rw [rightVal_spec pos s, SymMat.sum_mat_inr_inr]; rfl)
  splitCross s₁ s₂ := ι.splitCross s₁.1 s₂.1
  symm_splitCross s₁ s₂ := ι.symm_splitCross s₁.1 s₂.1
  sum_splitCross s₁ s₂ := (ι.sum_splitCross s₁.1 s₂.1).trans
    (by rw [rightVal_spec pos s₁, rightVal_spec pos s₂, SymMat.sum_mat_inr_inr]; rfl)

/-- Binary direct-sum splitting of simultaneous multi-vertex insertion (`main.tex` Prop. 3.3). -/
noncomputable def prop_3_3_insertMulti_sum_split {V₁ V₂ S : Type*}
    (M₁ : SymMat V₁) (M₂ : SymMat V₂) {W : S → Type*} (N : ∀ s : S, SymMat (W s))
    [∀ s, Fintype (W s)] (pos : S ↪ V₁ ⊕ V₂) (ι : MultiDecompMap (M₁.sum M₂) W pos) :
    MatrixIso ((M₁.sum M₂).insertMulti N pos ι)
      ((M₁.insertMulti (fun s ↦ N s.1) (multiLeftPos pos) ι.restrictSumLeft).sum
        (M₂.insertMulti (fun s ↦ N s.1) (multiRightPos pos) ι.restrictSumRight)) := by
  let e : MultiInsertVert (V₁ ⊕ V₂) W pos ≃
      MultiInsertVert V₁ (fun s : {s : S // (pos s).isLeft = true} ↦ W s.1) (multiLeftPos pos) ⊕
      MultiInsertVert V₂ (fun s : {s : S // (pos s).isLeft = false} ↦ W s.1)
        (multiRightPos pos) :=
    { toFun := fun
        | Sum.inl ⟨s, w⟩ =>
          if h : (pos s).isLeft = true then Sum.inl (Sum.inl ⟨⟨s, h⟩, w⟩)
          else Sum.inr (Sum.inl ⟨⟨s, Bool.eq_false_iff.mpr h⟩, w⟩)
        | Sum.inr ⟨Sum.inl v₁, hv⟩ => Sum.inl (Sum.inr ⟨v₁, fun s hs ↦
            hv s.1 ((congrArg Sum.inl hs).trans (leftVal_spec pos s).symm)⟩)
        | Sum.inr ⟨Sum.inr v₂, hv⟩ => Sum.inr (Sum.inr ⟨v₂, fun s hs ↦
            hv s.1 ((congrArg Sum.inr hs).trans (rightVal_spec pos s).symm)⟩)
      invFun := fun
        | Sum.inl (Sum.inl ⟨s, w⟩) => Sum.inl ⟨s.1, w⟩
        | Sum.inl (Sum.inr u) => Sum.inr ⟨Sum.inl u.1, inl_ne_pos pos u⟩
        | Sum.inr (Sum.inl ⟨s, w⟩) => Sum.inl ⟨s.1, w⟩
        | Sum.inr (Sum.inr u) => Sum.inr ⟨Sum.inr u.1, inr_ne_pos pos u⟩
      left_inv := fun
        | Sum.inl ⟨s, _⟩ => by by_cases h : (pos s).isLeft = true <;> simp [h]
        | Sum.inr ⟨Sum.inl _, _⟩ | Sum.inr ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun
        | Sum.inl (Sum.inl ⟨⟨_, h⟩, _⟩) | Sum.inr (Sum.inl ⟨⟨_, h⟩, _⟩) => by simp [h]
        | Sum.inl (Sum.inr _) | Sum.inr (Sum.inr _) => rfl }
  refine { toEquiv := e, map_mat := fun x y ↦ ?_ }
  rcases x with ⟨s₁, w₁⟩ | ⟨u₁ | v₁, h₁⟩ <;> rcases y with ⟨s₂, w₂⟩ | ⟨u₂ | v₂, h₂⟩
  · dsimp only [e, Equiv.coe_fn_mk]
    split_ifs with hs₁ hs₂ hs₂
    · rw [SymMat.sum_mat_inl_inl]
      by_cases hs : s₁ = s₂
      · subst hs; simp
      · have hs' : (⟨s₁, hs₁⟩ : {s : S // (pos s).isLeft = true}) ≠ ⟨s₂, hs₂⟩ :=
          fun h ↦ hs (congrArg Subtype.val h)
        rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs, SymMat.insertMulti_mat_inl_ne _ _ _ _ hs']
        rfl
    · have hs : s₁ ≠ s₂ := fun h ↦ hs₂ (h ▸ hs₁)
      have h0 : (M₁.sum M₂).mat (pos s₁) (pos s₂) = 0 := by
        rw [leftVal_spec pos ⟨s₁, hs₁⟩,
          rightVal_spec pos ⟨s₂, Bool.eq_false_iff.mpr hs₂⟩]; simp
      rw [SymMat.sum_mat_inl_inr, SymMat.insertMulti_mat_inl_ne _ _ _ _ hs]
      exact splitCross_eq_zero ι s₁ s₂ h0 w₁ w₂
    · have hs : s₁ ≠ s₂ := fun h ↦ hs₁ (h ▸ hs₂)
      have h0 : (M₁.sum M₂).mat (pos s₁) (pos s₂) = 0 := by
        rw [rightVal_spec pos ⟨s₁, Bool.eq_false_iff.mpr hs₁⟩,
          leftVal_spec pos ⟨s₂, hs₂⟩]; simp
      rw [SymMat.sum_mat_inr_inl, SymMat.insertMulti_mat_inl_ne _ _ _ _ hs]
      exact splitCross_eq_zero ι s₁ s₂ h0 w₁ w₂
    · rw [SymMat.sum_mat_inr_inr]
      by_cases hs : s₁ = s₂
      · subst hs; simp
      · have hs' : (⟨s₁, Bool.eq_false_iff.mpr hs₁⟩ : {s : S // (pos s).isLeft = false}) ≠
            ⟨s₂, Bool.eq_false_iff.mpr hs₂⟩ := fun h ↦ hs (congrArg Subtype.val h)
        rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs, SymMat.insertMulti_mat_inl_ne _ _ _ _ hs']
        rfl
  · dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hs₁
    · rw [SymMat.sum_mat_inl_inl, SymMat.insertMulti_mat_inl_inr,
        SymMat.insertMulti_mat_inl_inr]; rfl
    · have h0 : (M₁.sum M₂).mat (pos s₁) (Sum.inl u₂) = 0 := by
        rw [rightVal_spec pos ⟨s₁, Bool.eq_false_iff.mpr hs₁⟩]; simp
      rw [SymMat.insertMulti_mat_inl_inr, SymMat.sum_mat_inr_inl]
      exact splitExt_eq_zero ι s₁ ⟨Sum.inl u₂, h₂⟩ h0 w₁
  · dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hs₁
    · have h0 : (M₁.sum M₂).mat (pos s₁) (Sum.inr v₂) = 0 := by
        rw [leftVal_spec pos ⟨s₁, hs₁⟩]; simp
      rw [SymMat.insertMulti_mat_inl_inr, SymMat.sum_mat_inl_inr]
      exact splitExt_eq_zero ι s₁ ⟨Sum.inr v₂, h₂⟩ h0 w₁
    · rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inl_inr,
        SymMat.insertMulti_mat_inl_inr]; rfl
  · dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hs₂
    · rw [SymMat.sum_mat_inl_inl, SymMat.insertMulti_mat_inr_inl,
        SymMat.insertMulti_mat_inr_inl]; rfl
    · have h0 : (M₁.sum M₂).mat (pos s₂) (Sum.inl u₁) = 0 := by
        rw [rightVal_spec pos ⟨s₂, Bool.eq_false_iff.mpr hs₂⟩]; simp
      rw [SymMat.insertMulti_mat_inr_inl, SymMat.sum_mat_inl_inr]
      exact splitExt_eq_zero ι s₂ ⟨Sum.inl u₁, h₁⟩ h0 w₂
  · simp [e]
  · simp [e]
  · dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hs₂
    · have h0 : (M₁.sum M₂).mat (pos s₂) (Sum.inr v₁) = 0 := by
        rw [leftVal_spec pos ⟨s₂, hs₂⟩]; simp
      rw [SymMat.insertMulti_mat_inr_inl, SymMat.sum_mat_inr_inl]
      exact splitExt_eq_zero ι s₂ ⟨Sum.inr v₁, h₁⟩ h0 w₂
    · rw [SymMat.sum_mat_inr_inr, SymMat.insertMulti_mat_inr_inl,
        SymMat.insertMulti_mat_inr_inl]; rfl
  · simp [e]
  · simp [e]

/-- Active component indices `I = {i ∈ I₀ | ∃ s : S, (pos s).1 = i}` (`main.tex` line 2437). -/
noncomputable def activeIdx {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) : Finset I₀ := by
  classical exact Finset.univ.filter fun i ↦ ∃ s : S, (pos s).1 = i

@[simp] lemma mem_activeIdx_iff {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*} {S : Type*}
    [Fintype S] (pos : S ↪ Σ i : I₀, V i) (i : I₀) :
    i ∈ activeIdx pos ↔ ∃ s : S, (pos s).1 = i := by
  classical simp [activeIdx]

/-- Fiber subset `J_i = {s : S | (pos s).1 = i}` over component `i` (`main.tex` line 2458). -/
noncomputable def fiberS {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) (i : I₀) : Finset S := by
  classical exact Finset.univ.filter fun s : S ↦ (pos s).1 = i

@[simp] lemma mem_fiberS_iff {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) (i : I₀) (s : S) : s ∈ fiberS pos i ↔ (pos s).1 = i := by
  classical simp [fiberS]

lemma fiberS_nonempty_of_mem_activeIdx {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] (pos : S ↪ Σ i : I₀, V i) {i : I₀} (hi : i ∈ activeIdx pos) :
    (fiberS pos i).Nonempty := by
  obtain ⟨s, hs⟩ := (mem_activeIdx_iff pos i).mp hi
  exact ⟨s, (mem_fiberS_iff pos i s).mpr hs⟩

lemma fiberS_disjoint {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) {i j : I₀} (hne : i ≠ j) :
    Disjoint (fiberS pos i) (fiberS pos j) := by
  rw [Finset.disjoint_left]
  intro s hsi hsj
  exact hne (((mem_fiberS_iff pos i s).mp hsi).symm.trans ((mem_fiberS_iff pos j s).mp hsj))

/-- Partition `{J_i}_{i ∈ I}` of `Finset.univ : Finset S` (`main.tex` line 2406). -/
noncomputable def fiberFinpartition {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] [DecidableEq S] (pos : S ↪ Σ i : I₀, V i) :
    Finpartition (Finset.univ : Finset S) where
  parts := by classical exact (activeIdx pos).image (fiberS pos)
  supIndep := by
    classical
    refine Set.PairwiseDisjoint.supIndep fun _ h₁ _ h₂ hne ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₂
    exact fiberS_disjoint pos fun h ↦ hne (congrArg (fiberS pos) h)
  sup_parts := by
    classical
    rw [Finset.sup_eq_biUnion]; ext s
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_activeIdx_iff, id_eq, Finset.mem_univ,
      iff_true]
    exact ⟨fiberS pos (pos s).1, ⟨(pos s).1, ⟨s, rfl⟩, rfl⟩, (mem_fiberS_iff pos _ s).mpr rfl⟩
  bot_notMem := by
    classical
    intro h0; obtain ⟨i, hi, hem⟩ := Finset.mem_image.mp h0
    obtain ⟨s, hs⟩ := fiberS_nonempty_of_mem_activeIdx pos hi
    rw [hem] at hs; exact Finset.notMem_empty s hs

private lemma sigma_eq_of_fst_eq {I₀ : Type*} {V : I₀ → Type*} {p : Σ j : I₀, V j} {i : I₀}
    (h : p.1 = i) : (⟨i, h ▸ p.2⟩ : Σ j : I₀, V j) = p := by
  rcases p with ⟨a, v⟩; dsimp only at h; subst h; rfl

private lemma sigmaSum_mat_pair_eq {I₀ : Type*} {X : I₀ → Type*} (F : ∀ i, SymMat (X i))
    {i₁ i₂ : I₀} (h : i₁ = i₂) (u : X i₁) (v : X i₂) :
    (SymMat.sigmaSum F).mat ⟨i₁, u⟩ ⟨i₂, v⟩ = (F i₁).mat u (h ▸ v) := by
  subst h; simp

/-- Embedding of `S` into the active components `Σ i : activeIdx pos, V i.1`. -/
noncomputable def activePos {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) : S ↪ Σ i : activeIdx pos, V i.1 where
  toFun s := ⟨⟨(pos s).1, (mem_activeIdx_iff pos _).mpr ⟨s, rfl⟩⟩, (pos s).2⟩
  inj' _ _ h := pos.injective (Sigma.ext
    (congrArg (fun p : Σ i : activeIdx pos, V i.1 ↦ p.1.1) h) (Sigma.ext_iff.mp h).2)

private lemma active_sigmaSum_mat {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] (M_fam : ∀ i : I₀, SymMat (V i)) (pos : S ↪ Σ i : I₀, V i)
    (p q : Σ i : activeIdx pos, V i.1) :
    (SymMat.sigmaSum M_fam).mat ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩ =
      (SymMat.sigmaSum fun i : activeIdx pos ↦ M_fam i.1).mat p q := by
  rcases p with ⟨⟨i₁, hi₁⟩, v₁⟩; rcases q with ⟨⟨i₂, hi₂⟩, v₂⟩
  by_cases h : i₁ = i₂
  · subst h; simp
  · have h' : (⟨i₁, hi₁⟩ : activeIdx pos) ≠ ⟨i₂, hi₂⟩ := fun e ↦ h (congrArg Subtype.val e)
    rw [SymMat.sigmaSum_mat_ne M_fam h, SymMat.sigmaSum_mat_ne _ h']

/-- Restrict `ι` to the active direct sum `SymMat.sigmaSum fun i : activeIdx pos ↦ M_fam i.1`. -/
noncomputable def activeDecomp {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] (M_fam : ∀ i : I₀, SymMat (V i))
    {W : S → Type*} [∀ s, Fintype (W s)] (pos : S ↪ Σ i : I₀, V i)
    (ι : MultiDecompMap (SymMat.sigmaSum M_fam) W pos) :
    MultiDecompMap (SymMat.sigmaSum fun i : activeIdx pos ↦ M_fam i.1) W (activePos pos) where
  splitExt s u w := ι.splitExt s ⟨⟨u.1.1.1, u.1.2⟩, fun t ht ↦ u.2 t (Sigma.ext
    (Subtype.ext (congrArg Sigma.fst ht)) (Sigma.ext_iff.mp ht).2)⟩ w
  sum_splitExt s u := (ι.sum_splitExt s _).trans
    (active_sigmaSum_mat M_fam pos (activePos pos s) u.1)
  splitCross := ι.splitCross
  symm_splitCross := ι.symm_splitCross
  sum_splitCross s₁ s₂ := (ι.sum_splitCross s₁ s₂).trans
    (active_sigmaSum_mat M_fam pos (activePos pos s₁) (activePos pos s₂))

/-- Embedding of the `i`-fiber `fiberS pos i` into `V i`. -/
noncomputable def fiberPos {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) (i : I₀) : fiberS pos i ↪ V i where
  toFun s := (mem_fiberS_iff pos i s.1).mp s.2 ▸ (pos s.1).2
  inj' s₁ s₂ h := Subtype.ext (pos.injective
    ((sigma_eq_of_fst_eq ((mem_fiberS_iff pos i s₁.1).mp s₁.2)).symm.trans
      ((congrArg (Sigma.mk i) h).trans
        (sigma_eq_of_fst_eq ((mem_fiberS_iff pos i s₂.1).mp s₂.2)))))

private lemma fiberPos_spec {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) (i : I₀) (s : fiberS pos i) :
    (⟨i, fiberPos pos i s⟩ : Σ j : I₀, V j) = pos s.1 :=
  sigma_eq_of_fst_eq ((mem_fiberS_iff pos i s.1).mp s.2)

private lemma sigma_mk_ne_fiber {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (pos : S ↪ Σ i : I₀, V i) (i : I₀)
    (u : {v : V i // ∀ t : fiberS pos i, v ≠ fiberPos pos i t}) (s : S) :
    (⟨i, u.1⟩ : Σ j : I₀, V j) ≠ pos s := fun h ↦ by
  have hs : s ∈ fiberS pos i := (mem_fiberS_iff pos i s).mpr (congrArg Sigma.fst h).symm
  exact u.2 ⟨s, hs⟩ (eq_of_heq (Sigma.ext_iff.mp (h.trans (fiberPos_spec pos i ⟨s, hs⟩).symm)).2)

/-- Restrict `MultiDecompMap` on `SymMat.sigmaSum M_fam` to the `i`-th summand `M_fam i`
along `fiberPos pos i`. -/
noncomputable def fiberDecomp {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (M_fam : ∀ i : I₀, SymMat (V i)) {W : S → Type*} [∀ s, Fintype (W s)]
    (pos : S ↪ Σ i : I₀, V i) (ι : MultiDecompMap (SymMat.sigmaSum M_fam) W pos) (i : I₀) :
    MultiDecompMap (M_fam i) (fun s : fiberS pos i ↦ W s.1) (fiberPos pos i) where
  splitExt s u w := ι.splitExt s.1 ⟨⟨i, u.1⟩, sigma_mk_ne_fiber pos i u⟩ w
  sum_splitExt s u := (ι.sum_splitExt s.1 _).trans
    (by rw [← fiberPos_spec pos i s, SymMat.sigmaSum_mat_same])
  splitCross s₁ s₂ := ι.splitCross s₁.1 s₂.1
  symm_splitCross s₁ s₂ := ι.symm_splitCross s₁.1 s₂.1
  sum_splitCross s₁ s₂ := (ι.sum_splitCross s₁.1 s₂.1).trans
    (by rw [← fiberPos_spec pos i s₁, ← fiberPos_spec pos i s₂, SymMat.sigmaSum_mat_same])

/-- First identity of Equation (3.6) (`main.tex` lines 2410–2416, `MatrixIso` form):
multi-insertion into `SymMat.sigmaSum M_fam` splits into the active-component insertion plus
the direct sum of all untouched components `i ∉ activeIdx pos`. -/
noncomputable def prop_3_3_insertMulti_active_split {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] (M_fam : ∀ i : I₀, SymMat (V i)) {W : S → Type*}
    (N_fam : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ Σ i : I₀, V i)
    (ι : MultiDecompMap (SymMat.sigmaSum M_fam) W pos) :
    MatrixIso ((SymMat.sigmaSum M_fam).insertMulti N_fam pos ι)
      (((SymMat.sigmaSum fun i : activeIdx pos ↦ M_fam i.1).insertMulti N_fam (activePos pos)
          (activeDecomp M_fam pos ι)).sum
        (SymMat.sigmaSum fun i : {i : I₀ // i ∉ activeIdx pos} ↦ M_fam i.1)) := by
  classical
  let e : MultiInsertVert (Σ i : I₀, V i) W pos ≃
      MultiInsertVert (Σ i : activeIdx pos, V i.1) W (activePos pos) ⊕
      Σ i : {i : I₀ // i ∉ activeIdx pos}, V i.1 :=
    { toFun := fun
        | Sum.inl p => Sum.inl (Sum.inl p)
        | Sum.inr ⟨⟨i, v⟩, hv⟩ =>
          if hi : i ∈ activeIdx pos then Sum.inl (Sum.inr ⟨⟨⟨i, hi⟩, v⟩, fun s hs ↦
            hv s (Sigma.ext (congrArg (fun p : Σ j : activeIdx pos, V j.1 ↦ p.1.1) hs)
              (Sigma.ext_iff.mp hs).2)⟩)
          else Sum.inr ⟨⟨i, hi⟩, v⟩
      invFun := fun
        | Sum.inl (Sum.inl p) => Sum.inl p
        | Sum.inl (Sum.inr ⟨⟨i, v⟩, hv⟩) => Sum.inr ⟨⟨i.1, v⟩, fun s hs ↦
            hv s (Sigma.ext (Subtype.ext (congrArg Sigma.fst hs)) (Sigma.ext_iff.mp hs).2)⟩
        | Sum.inr ⟨i, v⟩ => Sum.inr ⟨⟨i.1, v⟩, fun s hs ↦
            i.2 ((mem_activeIdx_iff pos i.1).mpr ⟨s, (congrArg Sigma.fst hs).symm⟩)⟩
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr ⟨⟨i, _⟩, _⟩ => by by_cases hi : i ∈ activeIdx pos <;> simp [hi]
      right_inv := fun
        | Sum.inl (Sum.inl _) => rfl
        | Sum.inl (Sum.inr ⟨⟨⟨_, hi⟩, _⟩, _⟩) => by simp [hi]
        | Sum.inr ⟨⟨_, hi⟩, _⟩ => by simp [hi] }
  refine { toEquiv := e, map_mat := fun x y ↦ ?_ }
  rcases x with ⟨s₁, w₁⟩ | ⟨⟨i₁, v₁⟩, h₁⟩ <;> rcases y with ⟨s₂, w₂⟩ | ⟨⟨i₂, v₂⟩, h₂⟩
  · dsimp only [e, Equiv.coe_fn_mk]; rw [SymMat.sum_mat_inl_inl]
    by_cases hs : s₁ = s₂
    · subst hs; simp
    · rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs, SymMat.insertMulti_mat_inl_ne _ _ _ _ hs]; rfl
  · dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hi₂
    · rw [SymMat.sum_mat_inl_inl, SymMat.insertMulti_mat_inl_inr,
        SymMat.insertMulti_mat_inl_inr]; rfl
    · have hne : (pos s₁).1 ≠ i₂ := fun h ↦ hi₂ ((mem_activeIdx_iff pos i₂).mpr ⟨s₁, h⟩)
      rw [SymMat.sum_mat_inl_inr, SymMat.insertMulti_mat_inl_inr]
      exact splitExt_eq_zero ι s₁ ⟨⟨i₂, v₂⟩, h₂⟩ (SymMat.sigmaSum_mat_ne M_fam hne _ v₂) w₁
  · dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hi₁
    · rw [SymMat.sum_mat_inl_inl, SymMat.insertMulti_mat_inr_inl,
        SymMat.insertMulti_mat_inr_inl]; rfl
    · have hne : (pos s₂).1 ≠ i₁ := fun h ↦ hi₁ ((mem_activeIdx_iff pos i₁).mpr ⟨s₂, h⟩)
      rw [SymMat.sum_mat_inr_inl, SymMat.insertMulti_mat_inr_inl]
      exact splitExt_eq_zero ι s₂ ⟨⟨i₁, v₁⟩, h₁⟩ (SymMat.sigmaSum_mat_ne M_fam hne _ v₁) w₂
  · dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hi₁ hi₂ hi₂
    · rw [SymMat.sum_mat_inl_inl, SymMat.insertMulti_mat_inr_inr, SymMat.insertMulti_mat_inr_inr]
      exact active_sigmaSum_mat M_fam pos ⟨⟨i₁, hi₁⟩, v₁⟩ ⟨⟨i₂, hi₂⟩, v₂⟩
    · have h12 : i₁ ≠ i₂ := fun h ↦ hi₂ (h ▸ hi₁)
      rw [SymMat.insertMulti_mat_inr_inr, SymMat.sum_mat_inl_inr, SymMat.sigmaSum_mat_ne M_fam h12]
    · have h12 : i₁ ≠ i₂ := fun h ↦ hi₁ (h.symm ▸ hi₂)
      rw [SymMat.insertMulti_mat_inr_inr, SymMat.sum_mat_inr_inl, SymMat.sigmaSum_mat_ne M_fam h12]
    · rw [SymMat.insertMulti_mat_inr_inr, SymMat.sum_mat_inr_inr]
      by_cases h12 : i₁ = i₂
      · subst h12; simp
      · have hne : (⟨i₁, hi₁⟩ : {i : I₀ // i ∉ activeIdx pos}) ≠ ⟨i₂, hi₂⟩ :=
          fun h ↦ h12 (congrArg Subtype.val h)
        rw [SymMat.sigmaSum_mat_ne M_fam h12, SymMat.sigmaSum_mat_ne _ hne]

private lemma cast_fiberInl {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    {W : S → Type*} (pos : S ↪ Σ i : I₀, V i) {i₁ i₂ : I₀} (h : i₁ = i₂)
    (s : fiberS pos i₂) (w : W s.1) :
    (h ▸ (Sum.inl ⟨s, w⟩ :
      MultiInsertVert (V i₂) (fun t : fiberS pos i₂ ↦ W t.1) (fiberPos pos i₂))) =
      Sum.inl ⟨⟨s.1, (mem_fiberS_iff pos i₁ s.1).mpr
        (((mem_fiberS_iff pos i₂ s.1).mp s.2).trans h.symm)⟩, w⟩ := by subst h; rfl

private lemma cast_fiberInr {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    {W : S → Type*} (pos : S ↪ Σ i : I₀, V i) {i₁ i₂ : I₀} (h : i₁ = i₂)
    (u : {v : V i₂ // ∀ t : fiberS pos i₂, v ≠ fiberPos pos i₂ t}) :
    (h ▸ (Sum.inr u :
      MultiInsertVert (V i₂) (fun t : fiberS pos i₂ ↦ W t.1) (fiberPos pos i₂))) =
      Sum.inr ⟨h ▸ u.1, fun t ht ↦ by subst h; exact u.2 t ht⟩ := by subst h; rfl

/-- Componentwise fiber factorization of `insertMulti` into `SymMat.sigmaSum M_fam`. -/
noncomputable def insertMulti_sigmaSum_fibers {I₀ : Type*} {V : I₀ → Type*} {S : Type*} [Fintype S]
    (M_fam : ∀ i : I₀, SymMat (V i)) {W : S → Type*} (N_fam : ∀ s : S, SymMat (W s))
    [∀ s, Fintype (W s)] (pos : S ↪ Σ i : I₀, V i)
    (ι : MultiDecompMap (SymMat.sigmaSum M_fam) W pos) :
    MatrixIso ((SymMat.sigmaSum M_fam).insertMulti N_fam pos ι)
      (SymMat.sigmaSum fun i : I₀ ↦
        (M_fam i).insertMulti (fun s : fiberS pos i ↦ N_fam s.1)
          (fiberPos pos i) (fiberDecomp M_fam pos ι i)) := by
  let e : MultiInsertVert (Σ i : I₀, V i) W pos ≃
      Σ i : I₀, MultiInsertVert (V i) (fun s : fiberS pos i ↦ W s.1) (fiberPos pos i) :=
    { toFun := fun
        | Sum.inl ⟨s, w⟩ => ⟨(pos s).1, Sum.inl ⟨⟨s, (mem_fiberS_iff pos _ s).mpr rfl⟩, w⟩⟩
        | Sum.inr ⟨⟨i, v⟩, hv⟩ => ⟨i, Sum.inr ⟨v, fun s hs ↦
            hv s.1 ((congrArg (Sigma.mk i) hs).trans (fiberPos_spec pos i s))⟩⟩
      invFun := fun
        | ⟨_, Sum.inl ⟨s, w⟩⟩ => Sum.inl ⟨s.1, w⟩
        | ⟨i, Sum.inr u⟩ => Sum.inr ⟨⟨i, u.1⟩, sigma_mk_ne_fiber pos i u⟩
      left_inv := fun | Sum.inl _ | Sum.inr ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun
        | ⟨i, Sum.inl ⟨⟨s, hs⟩, _⟩⟩ => by
          have hi : (pos s).1 = i := (mem_fiberS_iff pos i s).mp hs; subst hi; rfl
        | ⟨_, Sum.inr _⟩ => rfl }
  refine { toEquiv := e, map_mat := fun x y ↦ ?_ }
  rcases x with ⟨s₁, w₁⟩ | ⟨⟨i₁, v₁⟩, h₁⟩ <;> rcases y with ⟨s₂, w₂⟩ | ⟨⟨i₂, v₂⟩, h₂⟩
  · dsimp only [e, Equiv.coe_fn_mk]
    by_cases h : (pos s₁).1 = (pos s₂).1
    · rw [sigmaSum_mat_pair_eq _ h, cast_fiberInl pos h]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [SymMat.insertMulti_mat_inl_same]
      · have hs' : (⟨s₁, (mem_fiberS_iff pos (pos s₁).1 s₁).mpr rfl⟩ : fiberS pos (pos s₁).1) ≠
            ⟨s₂, (mem_fiberS_iff pos (pos s₁).1 s₂).mpr h.symm⟩ :=
          fun e' ↦ hs (congrArg Subtype.val e')
        rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs, SymMat.insertMulti_mat_inl_ne _ _ _ _ hs']
        rfl
    · have hs : s₁ ≠ s₂ := fun e' ↦ h (congrArg (fun s ↦ (pos s).1) e')
      rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs, SymMat.sigmaSum_mat_ne _ h]
      exact splitCross_eq_zero ι s₁ s₂ (SymMat.sigmaSum_mat_ne M_fam h _ _) w₁ w₂
  · dsimp only [e, Equiv.coe_fn_mk]
    by_cases h : (pos s₁).1 = i₂
    · rw [sigmaSum_mat_pair_eq _ h, cast_fiberInr pos h]
      subst h; simp only [SymMat.insertMulti_mat_inl_inr]; rfl
    · rw [SymMat.insertMulti_mat_inl_inr, SymMat.sigmaSum_mat_ne _ h]
      exact splitExt_eq_zero ι s₁ ⟨⟨i₂, v₂⟩, h₂⟩ (SymMat.sigmaSum_mat_ne M_fam h _ v₂) w₁
  · dsimp only [e, Equiv.coe_fn_mk]
    by_cases h : i₁ = (pos s₂).1
    · rw [sigmaSum_mat_pair_eq _ h, cast_fiberInl pos h]
      subst h; simp only [SymMat.insertMulti_mat_inr_inl]; rfl
    · rw [SymMat.insertMulti_mat_inr_inl, SymMat.sigmaSum_mat_ne _ h]
      exact splitExt_eq_zero ι s₂ ⟨⟨i₁, v₁⟩, h₁⟩ (SymMat.sigmaSum_mat_ne M_fam (Ne.symm h) _ v₁) w₂
  · dsimp only [e, Equiv.coe_fn_mk]
    by_cases h : i₁ = i₂
    · subst h; simp
    · rw [SymMat.insertMulti_mat_inr_inr, SymMat.sigmaSum_mat_ne M_fam h,
        SymMat.sigmaSum_mat_ne _ h]

private noncomputable def activeFiberEquiv {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] (pos : S ↪ Σ i : I₀, V i) (i : activeIdx pos) :
    fiberS (activePos pos) i ≃ fiberS pos i.1 where
  toFun s := ⟨s.1, (mem_fiberS_iff pos i.1 s.1).mpr
    (congrArg Subtype.val ((mem_fiberS_iff (activePos pos) i s.1).mp s.2))⟩
  invFun s := ⟨s.1, (mem_fiberS_iff (activePos pos) i s.1).mpr
    (Subtype.ext ((mem_fiberS_iff pos i.1 s.1).mp s.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Second identity of Proposition 3.3 (`main.tex` lines 2420–2425, `MatrixIso` form):
multi-insertion into the active sum `M_I` factors as `SymMat.sigmaSum` over `i : activeIdx pos`. -/
noncomputable def prop_3_3_insertMulti_active_fibers {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] (M_fam : ∀ i : I₀, SymMat (V i)) {W : S → Type*}
    (N_fam : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ Σ i : I₀, V i)
    (ι : MultiDecompMap (SymMat.sigmaSum M_fam) W pos) :
    MatrixIso
      ((SymMat.sigmaSum fun i : activeIdx pos ↦ M_fam i.1).insertMulti N_fam (activePos pos)
        (activeDecomp M_fam pos ι))
      (SymMat.sigmaSum fun i : activeIdx pos ↦
        (M_fam i.1).insertMulti (fun s : fiberS pos i.1 ↦ N_fam s.1)
          (fiberPos pos i.1) (fiberDecomp M_fam pos ι i.1)) := by
  have hpos : ∀ i : activeIdx pos, ∀ s : fiberS (activePos pos) i,
      fiberPos (activePos pos) i s = fiberPos pos i.1 (activeFiberEquiv pos i s) := fun i s ↦
    eq_of_heq (Sigma.ext_iff.mp
      ((congrArg (fun p : Σ j : activeIdx pos, V j.1 ↦ (⟨p.1.1, p.2⟩ : Σ j : I₀, V j))
        (fiberPos_spec (activePos pos) i s)).trans
        (fiberPos_spec pos i.1 (activeFiberEquiv pos i s)).symm)).2
  let eFib : ∀ i : activeIdx pos,
      MultiInsertVert (V i.1) (fun s : fiberS (activePos pos) i ↦ W s.1)
        (fiberPos (activePos pos) i) ≃
      MultiInsertVert (V i.1) (fun s : fiberS pos i.1 ↦ W s.1) (fiberPos pos i.1) := fun i ↦
    { toFun := fun
        | Sum.inl ⟨s, w⟩ => Sum.inl ⟨⟨s.1, (mem_fiberS_iff pos i.1 s.1).mpr
            (congrArg Subtype.val ((mem_fiberS_iff (activePos pos) i s.1).mp s.2))⟩, w⟩
        | Sum.inr u => Sum.inr ⟨u.1, fun s hs ↦
            u.2 ((activeFiberEquiv pos i).symm s) (by simp [hpos i, hs])⟩
      invFun := fun
        | Sum.inl ⟨s, w⟩ => Sum.inl ⟨⟨s.1, (mem_fiberS_iff (activePos pos) i s.1).mpr
            (Subtype.ext ((mem_fiberS_iff pos i.1 s.1).mp s.2))⟩, w⟩
        | Sum.inr u => Sum.inr ⟨u.1, fun s hs ↦
            u.2 (activeFiberEquiv pos i s) (by simp [← hpos i, hs])⟩
      left_inv := fun | Sum.inl _ | Sum.inr _ => rfl
      right_inv := fun | Sum.inl _ | Sum.inr _ => rfl }
  have heFib_inl : ∀ i (s : fiberS (activePos pos) i) (w : W s.1),
      eFib i (Sum.inl ⟨s, w⟩) = Sum.inl ⟨⟨s.1, (mem_fiberS_iff pos i.1 s.1).mpr
        (congrArg Subtype.val ((mem_fiberS_iff (activePos pos) i s.1).mp s.2))⟩, w⟩ :=
    fun _ _ _ ↦ rfl
  have heFib_inr : ∀ i u, eFib i (Sum.inr u) =
      Sum.inr ⟨u.1, fun s hs ↦ u.2 ((activeFiberEquiv pos i).symm s) (by simp [hpos i, hs])⟩ :=
    fun _ _ ↦ rfl
  let fibIso : ∀ i : activeIdx pos,
      MatrixIso
        ((M_fam i.1).insertMulti (fun s : fiberS (activePos pos) i ↦ N_fam s.1)
          (fiberPos (activePos pos) i)
          (fiberDecomp (fun j : activeIdx pos ↦ M_fam j.1) (activePos pos)
            (activeDecomp M_fam pos ι) i))
        ((M_fam i.1).insertMulti (fun s : fiberS pos i.1 ↦ N_fam s.1)
          (fiberPos pos i.1) (fiberDecomp M_fam pos ι i.1)) := fun i ↦
    { toEquiv := eFib i
      map_mat := fun x y ↦ by
        rcases x with ⟨s₁, w₁⟩ | u₁ <;> rcases y with ⟨s₂, w₂⟩ | u₂
        · rw [heFib_inl, heFib_inl]
          by_cases hs : s₁ = s₂
          · subst hs; simp only [SymMat.insertMulti_mat_inl_same]
          · have hs' : (⟨s₁.1, (mem_fiberS_iff pos i.1 s₁.1).mpr
                (congrArg Subtype.val ((mem_fiberS_iff (activePos pos) i s₁.1).mp s₁.2))⟩ :
                fiberS pos i.1) ≠
                ⟨s₂.1, (mem_fiberS_iff pos i.1 s₂.1).mpr
                  (congrArg Subtype.val ((mem_fiberS_iff (activePos pos) i s₂.1).mp s₂.2))⟩ :=
              fun e ↦ hs (Subtype.ext (congrArg (fun t : fiberS pos i.1 ↦ t.1) e))
            rw [SymMat.insertMulti_mat_inl_ne _ _ _ _ hs,
              SymMat.insertMulti_mat_inl_ne _ _ _ _ hs']; rfl
        · rw [heFib_inl, heFib_inr, SymMat.insertMulti_mat_inl_inr,
            SymMat.insertMulti_mat_inl_inr]; rfl
        · rw [heFib_inr, heFib_inl, SymMat.insertMulti_mat_inr_inl,
            SymMat.insertMulti_mat_inr_inl]; rfl
        · rw [heFib_inr, heFib_inr, SymMat.insertMulti_mat_inr_inr,
            SymMat.insertMulti_mat_inr_inr] }
  refine (insertMulti_sigmaSum_fibers (fun i : activeIdx pos ↦ M_fam i.1) N_fam
    (activePos pos) (activeDecomp M_fam pos ι)).trans ?_
  refine { toEquiv := Equiv.sigmaCongrRight fun i ↦ (fibIso i).toEquiv, map_mat := fun x y ↦ ?_ }
  rcases x with ⟨i₁, x₁⟩; rcases y with ⟨i₂, x₂⟩
  by_cases h : i₁ = i₂
  · subst h; simp only [Equiv.sigmaCongrRight_apply, SymMat.sigmaSum_mat_same]
    exact (fibIso i₁).map_mat x₁ x₂
  · rw [SymMat.sigmaSum_mat_ne _ h]; symm; exact SymMat.sigmaSum_mat_ne _ h _ _

/-- Proposition 3.3 (`main.tex` lines 2401–2471, `MatrixIso` form): multi-vertex insertion into
`SymMat.sigmaSum M_fam` decomposes as the direct sum of componentwise insertions over
`activeIdx pos` and the untouched components `i ∉ activeIdx pos`. -/
noncomputable def prop_3_3_insertMulti_sigmaSum {I₀ : Type*} [Fintype I₀] {V : I₀ → Type*}
    {S : Type*} [Fintype S] (M_fam : ∀ i : I₀, SymMat (V i)) {W : S → Type*}
    (N_fam : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)] (pos : S ↪ Σ i : I₀, V i)
    (ι : MultiDecompMap (SymMat.sigmaSum M_fam) W pos) :
    MatrixIso ((SymMat.sigmaSum M_fam).insertMulti N_fam pos ι)
      ((SymMat.sigmaSum fun i : activeIdx pos ↦
          (M_fam i.1).insertMulti (fun s : fiberS pos i.1 ↦ N_fam s.1)
            (fiberPos pos i.1) (fiberDecomp M_fam pos ι i.1)).sum
        (SymMat.sigmaSum fun i : {i : I₀ // i ∉ activeIdx pos} ↦ M_fam i.1)) :=
  (prop_3_3_insertMulti_active_split M_fam N_fam pos ι).trans
    (MatrixIso.sumCongr (prop_3_3_insertMulti_active_fibers M_fam N_fam pos ι)
      (MatrixIso.refl _))

/-- Proposition 3.3 / Equation (3.6) (`main.tex` lines 2409–2425): `AdjClass` identities for
multi-vertex insertion into an indexed direct sum of non-isolated matrices. -/
theorem prop_3_3_eq_3_6 {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {V : I₀ → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {S : Type*} [Fintype S]
    (M_fam : ∀ i : I₀, SymMat (V i)) {W : S → Type*}
    (N_fam : ∀ s : S, SymMat (W s)) [∀ s, Fintype (W s)]
    (hM : ∀ i : I₀, (M_fam i).NoIsolated) (hN : ∀ s : S, (N_fam s).NoIsolated)
    (pos : S ↪ Σ i : I₀, V i) (ι : MultiDecompMap (SymMat.sigmaSum M_fam) W pos) :
    let M := SymMat.sigmaSum M_fam
    let M_act := SymMat.sigmaSum fun i : activeIdx pos ↦ M_fam i.1
    let M_inact := SymMat.sigmaSum fun i : {i : I₀ // i ∉ activeIdx pos} ↦ M_fam i.1
    let hNoM : (M.insertMulti N_fam pos ι).NoIsolated :=
      SymMat.noIsolated_insertMulti ((SymMat.noIsolated_sigmaSum_iff M_fam).mpr hM) hN pos ι
    let hNoAct : (M_act.insertMulti N_fam (activePos pos) (activeDecomp M_fam pos ι)).NoIsolated :=
      SymMat.noIsolated_insertMulti
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1) hN _ _
    let hNoInact : M_inact.NoIsolated := (SymMat.noIsolated_sigmaSum_iff _).mpr fun i ↦ hM i.1
    let hNoFib : ∀ i : activeIdx pos,
        ((M_fam i.1).insertMulti (fun s : fiberS pos i.1 ↦ N_fam s.1)
          (fiberPos pos i.1) (fiberDecomp M_fam pos ι i.1)).NoIsolated := fun i ↦
      SymMat.noIsolated_insertMulti (hM i.1) (fun s ↦ hN s.1) _ _
    AdjClass.ofSymMat (M.insertMulti N_fam pos ι) hNoM =
      AdjClass.ofSymMat (M_act.insertMulti N_fam (activePos pos) (activeDecomp M_fam pos ι))
        hNoAct *
      AdjClass.ofSymMat M_inact hNoInact ∧
    AdjClass.ofSymMat (M_act.insertMulti N_fam (activePos pos) (activeDecomp M_fam pos ι))
        hNoAct =
      ∏ i : activeIdx pos,
        AdjClass.ofSymMat ((M_fam i.1).insertMulti (fun s : fiberS pos i.1 ↦ N_fam s.1)
          (fiberPos pos i.1) (fiberDecomp M_fam pos ι i.1)) (hNoFib i) := by
  intro M M_act M_inact hNoM hNoAct hNoInact hNoFib
  refine ⟨?_, ?_⟩
  · rw [← AdjClass.ofSymMat_sum _ _ hNoAct hNoInact, AdjClass.ofSymMat_eq_iff]
    exact ⟨prop_3_3_insertMulti_active_split M_fam N_fam pos ι⟩
  · rw [← AdjClass.ofSymMat_sigmaSum _ hNoFib, AdjClass.ofSymMat_eq_iff]
    exact ⟨prop_3_3_insertMulti_active_fibers M_fam N_fam pos ι⟩

/-! ### Proposition 3.4: duality between single-vertex insertion and quotient
(`main.tex` lines 2476–2553) -/

private lemma inr_notMem_inl_map {V W : Type*} [Fintype W] {v₀ : V} {u : {u : V // u ≠ v₀}}
    (h : Sum.inr u ∈ (Finset.univ : Finset W).map ⟨Sum.inl, Sum.inl_injective⟩) : False := by
  obtain ⟨_, _, hw⟩ := Finset.mem_map.mp h; exact Sum.inl_ne_inr hw

/-- Forward submatrix recovery (`main.tex` Prop. 3.4): the principal submatrix of
`M.insertSingle N v₀ ι` on the inserted `W`-block is canonically isomorphic to `N`. -/
def insertSingle_submat_inl_iso {V W : Type*} [Fintype W] (M : SymMat V) (N : SymMat W)
    (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) :
    MatrixIso ((M.insertSingle N v₀ ι).submat
      ((Finset.univ : Finset W).map ⟨Sum.inl, Sum.inl_injective⟩)) N where
  toEquiv :=
    { toFun := fun | ⟨Sum.inl w, _⟩ => w | ⟨Sum.inr _, hx⟩ => (inr_notMem_inl_map hx).elim
      invFun := fun w ↦ ⟨Sum.inl w, Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hx⟩ => (inr_notMem_inl_map hx).elim
      right_inv := fun _ ↦ rfl }
  map_mat := fun
    | ⟨Sum.inl _, _⟩, ⟨Sum.inl _, _⟩ => by simp
    | ⟨Sum.inr _, hx⟩, _ => (inr_notMem_inl_map hx).elim
    | _, ⟨Sum.inr _, hy⟩ => (inr_notMem_inl_map hy).elim

/-- Forward quotient recovery `(N ↪_{(v₀, ι)} M) / N ≃ M` (`main.tex` Prop. 3.4, L2499–2500). -/
noncomputable def insertSingle_contractSingle_iso {V W : Type*} [Fintype W]
    (M : SymMat V) (N : SymMat W) (v₀ : V) (ι : SingleDecompMap (W := W) M v₀) :
    MatrixIso ((M.insertSingle N v₀ ι).contractSingle
      ((Finset.univ : Finset W).map ⟨Sum.inl, Sum.inl_injective⟩)) M := by
  classical
  let I : Finset (SingleInsertVert V W v₀) :=
    (Finset.univ : Finset W).map ⟨Sum.inl, Sum.inl_injective⟩
  let e : SingleQuotVert I ≃ V :=
    { toFun := fun
        | Sum.inl () => v₀
        | Sum.inr ⟨Sum.inl w, hw⟩ => (hw (Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩)).elim
        | Sum.inr ⟨Sum.inr u, _⟩ => u.1
      invFun := fun v ↦ if hv : v = v₀ then Sum.inl ()
        else Sum.inr ⟨Sum.inr ⟨v, hv⟩, fun h ↦ inr_notMem_inl_map h⟩
      left_inv := fun
        | Sum.inl () => by simp
        | Sum.inr ⟨Sum.inl w, hw⟩ => (hw (Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩)).elim
        | Sum.inr ⟨Sum.inr u, _⟩ => by simp [u.2]
      right_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv] }
  refine { toEquiv := e, map_mat := fun z₁ z₂ ↦ ?_ }
  rcases z₁ with ⟨⟩ | ⟨w₁ | u₁, hz₁⟩ <;> rcases z₂ with ⟨⟩ | ⟨w₂ | u₂, hz₂⟩
  · rw [SymMat.contractSingle_mat_inl_inl]; exact (M.diag_zero v₀).symm
  · exact (hz₂ (Finset.mem_map.mpr ⟨w₂, Finset.mem_univ w₂, rfl⟩)).elim
  · dsimp only [e, Equiv.coe_fn_mk]
    rw [SymMat.contractSingle_mat_inl_inr, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, SymMat.insertSingle_mat_inl_inr]
    exact (ι.sum_split u₂).trans (M.mat_symm u₂.1 v₀).symm
  · exact (hz₁ (Finset.mem_map.mpr ⟨w₁, Finset.mem_univ w₁, rfl⟩)).elim
  · exact (hz₁ (Finset.mem_map.mpr ⟨w₁, Finset.mem_univ w₁, rfl⟩)).elim
  · exact (hz₁ (Finset.mem_map.mpr ⟨w₁, Finset.mem_univ w₁, rfl⟩)).elim
  · dsimp only [e, Equiv.coe_fn_mk]
    rw [SymMat.contractSingle_mat_inr_inl, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, SymMat.insertSingle_mat_inr_inl]
    exact ι.sum_split u₁
  · exact (hz₂ (Finset.mem_map.mpr ⟨w₂, Finset.mem_univ w₂, rfl⟩)).elim
  · simp [e]

private def matrixIso_submat_map {V₁ V₂ : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    (e : MatrixIso M₁ M₂) (J : Finset V₂) :
    MatrixIso (M₁.submat (J.map e.toEquiv.symm.toEmbedding)) (M₂.submat J) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e.toEquiv x.1, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp x.2
        change e.toEquiv.symm y = x.1 at hyx; simpa [← hyx] using hy⟩
      invFun := fun y ↦ ⟨e.toEquiv.symm y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1) }
  map_mat x y := e.map_mat x.1 y.1

private def matrixIso_contractSingle_map {V₁ V₂ : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    (e : MatrixIso M₁ M₂) (J : Finset V₂) :
    MatrixIso (M₁.contractSingle (J.map e.toEquiv.symm.toEmbedding)) (M₂.contractSingle J) := by
  let I := J.map e.toEquiv.symm.toEmbedding
  let eqV : SingleQuotVert I ≃ SingleQuotVert J :=
    { toFun := fun
        | Sum.inl () => Sum.inl ()
        | Sum.inr x => Sum.inr ⟨e.toEquiv x.1, fun h ↦
            x.2 (Finset.mem_map.mpr ⟨e.toEquiv x.1, h, e.toEquiv.symm_apply_apply x.1⟩)⟩
      invFun := fun
        | Sum.inl () => Sum.inl ()
        | Sum.inr y => Sum.inr ⟨e.toEquiv.symm y.1, fun h ↦ by
            obtain ⟨u, hu, huy⟩ := Finset.mem_map.mp h
            exact y.2 (e.toEquiv.symm.injective huy ▸ hu)⟩
      left_inv := fun
        | Sum.inl () => rfl
        | Sum.inr x => congrArg Sum.inr (Subtype.ext (e.toEquiv.symm_apply_apply x.1))
      right_inv := fun
        | Sum.inl () => rfl
        | Sum.inr y => congrArg Sum.inr (Subtype.ext (e.toEquiv.apply_symm_apply y.1)) }
  refine { toEquiv := eqV, map_mat := fun z₁ z₂ ↦ ?_ }
  rcases z₁ with ⟨⟩ | x <;> rcases z₂ with ⟨⟩ | y
  · change (M₁.contractSingle I).mat (Sum.inl ()) (Sum.inl ()) =
      (M₂.contractSingle J).mat (Sum.inl ()) (Sum.inl ())
    rw [SymMat.contractSingle_mat_inl_inl, SymMat.contractSingle_mat_inl_inl]
  · change (M₁.contractSingle I).mat (Sum.inl ()) (Sum.inr y) =
      (M₂.contractSingle J).mat (Sum.inl ()) (Sum.inr _)
    rw [SymMat.contractSingle_mat_inl_inr, SymMat.contractSingle_mat_inl_inr, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ by simpa using e.map_mat (e.toEquiv.symm u) y.1
  · change (M₁.contractSingle I).mat (Sum.inr x) (Sum.inl ()) =
      (M₂.contractSingle J).mat (Sum.inr _) (Sum.inl ())
    rw [SymMat.contractSingle_mat_inr_inl, SymMat.contractSingle_mat_inr_inl, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ by simpa using e.map_mat x.1 (e.toEquiv.symm u)
  · simp [eqV, e.map_mat x.1 y.1]

/-- Proposition 3.4 (`main.tex` lines 2476–2553, coordinate-free): `Q` admits a block `I` with
`Q_I ≃ N` and `Q / Q_I ≃ M` iff `Q ≃ (N ↪_{(v₀, ι)} M)` for some `v₀ : V` and `ι`. -/
theorem prop_3_4_quotient_iff_insertSingle {V W U : Type*} [Fintype W]
    (M : SymMat V) (N : SymMat W) (Q : SymMat U) :
    (∃ (I : Finset U),
      Nonempty (MatrixIso (Q.submat I) N) ∧ Nonempty (MatrixIso (Q.contractSingle I) M)) ↔
    (∃ (v₀ : V) (ι : SingleDecompMap (W := W) M v₀),
      Nonempty (MatrixIso Q (M.insertSingle N v₀ ι))) := by
  classical
  constructor
  · rintro ⟨I, ⟨eN⟩, ⟨eM⟩⟩
    let v₀ : V := eM.toEquiv (Sum.inl ())
    let invRem : {u : V // u ≠ v₀} → {x : U // x ∉ I} := fun u ↦
      match h : eM.toEquiv.symm u.1 with
      | Sum.inl () => False.elim (u.2 (eM.toEquiv.symm_apply_eq.mp h))
      | Sum.inr x => x
    let eRem : {u : V // u ≠ v₀} ≃ {x : U // x ∉ I} :=
      { toFun := invRem
        invFun := fun x ↦ ⟨eM.toEquiv (Sum.inr x), fun h ↦
          Sum.inl_ne_inr (eM.toEquiv.injective h).symm⟩
        left_inv := fun u ↦ by
          dsimp only [invRem]; split
          next h => exact False.elim (u.2 (eM.toEquiv.symm_apply_eq.mp h))
          next x h => exact Subtype.ext (eM.toEquiv.symm_apply_eq.mp h).symm
        right_inv := fun x ↦ by
          dsimp only [invRem]; split
          next h => exfalso; rw [eM.toEquiv.symm_apply_apply] at h; exact Sum.inl_ne_inr h.symm
          next y h => rw [eM.toEquiv.symm_apply_apply] at h; exact (Sum.inr.inj h).symm }
    have heRem_spec : ∀ u : {u : V // u ≠ v₀}, eM.toEquiv (Sum.inr (eRem u)) = u.1 := fun u ↦
      congrArg Subtype.val (eRem.left_inv u)
    let ι : SingleDecompMap (W := W) M v₀ :=
      { split := fun u w ↦ Q.mat (eRem u).1 (eN.toEquiv.symm w).1
        sum_split := fun u ↦ by
          calc (∑ w : W, Q.mat (eRem u).1 (eN.toEquiv.symm w).1)
              _ = ∑ z : I, Q.mat (eRem u).1 z.1 := Fintype.sum_equiv eN.toEquiv.symm _ _ fun _ ↦ rfl
              _ = ∑ z ∈ I, Q.mat (eRem u).1 z := Finset.sum_coe_sort I _
              _ = (Q.contractSingle I).mat (Sum.inr (eRem u)) (Sum.inl ()) :=
                (SymMat.contractSingle_mat_inr_inl Q I (eRem u)).symm
              _ = M.mat (eM.toEquiv (Sum.inr (eRem u))) (eM.toEquiv (Sum.inl ())) :=
                eM.map_mat (Sum.inr (eRem u)) (Sum.inl ())
              _ = M.mat u.1 v₀ := by rw [heRem_spec u] }
    let eVert : U ≃ SingleInsertVert V W v₀ :=
      { toFun := fun x ↦
          if hx : x ∈ I then Sum.inl (eN.toEquiv ⟨x, hx⟩) else Sum.inr (eRem.symm ⟨x, hx⟩)
        invFun := fun | Sum.inl w => (eN.toEquiv.symm w).1 | Sum.inr u => (eRem u).1
        left_inv := fun x ↦ by by_cases hx : x ∈ I <;> simp [hx]
        right_inv := fun
          | Sum.inl w => by simp [(eN.toEquiv.symm w).2]
          | Sum.inr u => by simp [(eRem u).2] }
    refine ⟨v₀, ι, ⟨{ toEquiv := eVert, map_mat := fun x y ↦ ?_ }⟩⟩
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · simp only [eVert, Equiv.coe_fn_mk, hx, ↓reduceDIte, hy, SymMat.insertSingle_mat_inl_inl]
      exact eN.map_mat ⟨x, hx⟩ ⟨y, hy⟩
    · simp only [eVert, Equiv.coe_fn_mk, hx, ↓reduceDIte, hy, SymMat.insertSingle_mat_inl_inr]
      change Q.mat x y = Q.mat (eRem (eRem.symm ⟨y, hy⟩)).1 (eN.toEquiv.symm (eN.toEquiv ⟨x, hx⟩)).1
      simp [Q.mat_symm x y]
    · simp only [eVert, Equiv.coe_fn_mk, hx, ↓reduceDIte, hy, SymMat.insertSingle_mat_inr_inl]
      change Q.mat x y = Q.mat (eRem (eRem.symm ⟨x, hx⟩)).1 (eN.toEquiv.symm (eN.toEquiv ⟨y, hy⟩)).1
      simp
    · simp only [eVert, Equiv.coe_fn_mk, hx, ↓reduceDIte, hy, SymMat.insertSingle_mat_inr_inr]
      exact ((SymMat.contractSingle_mat_inr_inr Q I ⟨x, hx⟩ ⟨y, hy⟩).symm.trans
        (eM.map_mat (Sum.inr ⟨x, hx⟩) (Sum.inr ⟨y, hy⟩)))
  · rintro ⟨v₀, ι, ⟨e⟩⟩
    let J : Finset (SingleInsertVert V W v₀) :=
      (Finset.univ : Finset W).map ⟨Sum.inl, Sum.inl_injective⟩
    refine ⟨J.map e.toEquiv.symm.toEmbedding,
      ⟨(matrixIso_submat_map e J).trans (insertSingle_submat_inl_iso M N v₀ ι)⟩,
      ⟨(matrixIso_contractSingle_map e J).trans (insertSingle_contractSingle_iso M N v₀ ι)⟩⟩

/-- Cardinality relation `1 ≤ |V|` and `|U| = |V| + |W| - 1` (`main.tex` line 2479) follows
automatically from Proposition 3.4's quotient isomorphism hypotheses. -/
theorem prop_3_4_card_eq {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    {M : SymMat V} {N : SymMat W} {Q : SymMat U} (I : Finset U)
    (hN : Nonempty (MatrixIso (Q.submat I) N))
    (hM : Nonempty (MatrixIso (Q.contractSingle I) M)) :
    1 ≤ Fintype.card V ∧ Fintype.card U = Fintype.card V + Fintype.card W - 1 := by
  classical
  obtain ⟨eN⟩ := hN; obtain ⟨eM⟩ := hM
  have h1 := eN.card_eq; have h2 := eM.card_eq
  simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_subtype_compl] at h1 h2
  have hsum := Finset.card_add_card_compl I; omega

/-- Proposition 3.4 (`main.tex` lines 2476–2492, `Fin`-indexed): `M ∼ Q / N` via some
`I ⊆ [q]` with `Q_I ∼ N` iff `Q ∼ (N ↪_{(i, ι)} M)` for some `i : Fin m` and
`ι : SingleDecompMap M i`. -/
theorem prop_3_4_fin_quotient_iff_insertSingle {m n q : ℕ}
    (M : AdjMatrix m) (N : AdjMatrix n) (Q : AdjMatrix q) :
    (∃ (I : Finset (Fin q)),
      Nonempty (MatrixIso (SymMat.finSubmatHom I Q) N) ∧
      Nonempty (MatrixIso (SymMat.quotMatrix I Q) M)) ↔
    (∃ (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i),
      Nonempty (MatrixIso Q (M.finInsertSingle N i ι))) := by
  have h1 : (∃ (I : Finset (Fin q)),
      Nonempty (MatrixIso (SymMat.finSubmatHom I Q) N) ∧
      Nonempty (MatrixIso (SymMat.quotMatrix I Q) M)) ↔
      (∃ (I : Finset (Fin q)),
        Nonempty (MatrixIso (Q.submat I) N) ∧ Nonempty (MatrixIso (Q.contractSingle I) M)) := by
    refine exists_congr fun I ↦ and_congr ?_ ?_
    · have hiso : MatrixIso (SymMat.finSubmatHom I Q) (Q.submat I) :=
        MatrixIso.ofReindex (I.orderIsoOfFin rfl).toEquiv (Q.submat I)
      exact ⟨fun ⟨e⟩ ↦ ⟨hiso.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨hiso.trans e⟩⟩
    · obtain ⟨hiso⟩ := SymMat.quotMatrix_iso_contractSingle I Q
      exact ⟨fun ⟨e⟩ ↦ ⟨hiso.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨hiso.trans e⟩⟩
  have h2 : (∃ (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i),
      Nonempty (MatrixIso Q (M.insertSingle N i ι))) ↔
      (∃ (i : Fin m) (ι : SingleDecompMap (W := Fin n) M i),
        Nonempty (MatrixIso Q (M.finInsertSingle N i ι))) := by
    refine exists_congr fun i ↦ exists_congr fun ι ↦ ?_
    have hiso := M.finInsertSingleIso N i ι
    exact ⟨fun ⟨e⟩ ↦ ⟨e.trans hiso.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans hiso⟩⟩
  exact h1.trans ((prop_3_4_quotient_iff_insertSingle M N Q).trans h2)

end Papers.arxiv_2309_05009
