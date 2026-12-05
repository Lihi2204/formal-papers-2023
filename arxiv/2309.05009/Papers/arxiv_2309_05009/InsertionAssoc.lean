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

public import Papers.arxiv_2309_05009.Insertion

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Iterated Insertion Associativity: Lemma 3.1 and Nested Vertex Equivalence

Formalizes the first half of iterated adjacency-matrix insertion from Section 3 of Zhou Mai
(`arXiv:2309.05009v1`): the two-step single-vertex insertion case split and decomposing-map
bijection (Lemma 3.1), together with the index partitions and canonical vertex equivalence for
Proposition 3.5 (Equation (3.7)). The inner and outer decomposing maps, forward and converse
isomorphisms for Proposition 3.5, Proposition 3.6 (Equation (3.8)), and Remark 3.2 appear in
`InsertionNested.lean`.

## Main declarations

- `Papers.arxiv_2309_05009.lemma_3_1_insertSingle_mem`,
  `Papers.arxiv_2309_05009.lemma_3_1_insertSingle_notMem`,
  `Papers.arxiv_2309_05009.stepSingleInsertEquiv`: Lemma 3.1 and its decomposing-map bijection.
- `Papers.arxiv_2309_05009.insertTargetInM`, `insertTargetInQ`, `insertFiberInM`,
  `activeTargetM`, `inactiveTargetM`: index partitions `Λ`, `Λᶜ`, `Λ_i`, `Γ`, `Γᶜ` for Eq. (3.7).
- `Papers.arxiv_2309_05009.nestedVertEquiv`: canonical vertex bijection for Proposition 3.5.

## Source correspondence

Formalizes Lemma 3.1 and the setup for Proposition 3.5 of Zhou Mai, *Dual of the Hopf Algebra
Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`
(`main.tex`, lines 2584–2762).

## Formalization Notes

1. Lemma 3.1 (`main.tex`:2598) writes `(N ⊕ N ↪_{(a, μ_a), (b, ν_b)} Q)` in the `a ∉ M` branch, a
   typographical slip for `(N ⊕ M ↪_{(a, μ_a), (b, ν_b)} Q)`.
2. Lemma 3.1 and Propositions 3.5–3.6 (`main.tex`:2585–2586, 2697–2698, 2817–2820) state
   connectedness and `n ≥ m` (`|S_N| ≥ |S_M|`); neither condition is needed, so the results are
   formalized for arbitrary finite symmetric zero-diagonal matrices without `|S_N| ≥ |S_M|`.
-/

public section

namespace Papers.arxiv_2309_05009

universe u

open scoped BigOperators

private lemma sum_singleton_add_compl {W : Type*} [Fintype W] [DecidableEq W]
    (a : W) (f : W → ℕ) : f a + ∑ w : {w : W // w ≠ a}, f w.1 = ∑ w : W, f w := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  exact congrArg (f a + ·) (Finset.sum_subtype (Finset.univ.erase a) (fun _ ↦ by simp) f).symm

private lemma singleDecomp_heq {V_Q V_M V_N : Type*} [Fintype V_M] [Fintype V_N]
    (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q) (a : SingleInsertVert V_Q V_M b)
    {ν₁ ν₂ : SingleDecompMap (W := V_M) Q b} (h : ν₁ = ν₂)
    (f₁ : SingleDecompMap (W := V_N) (Q.insertSingle M b ν₁) a)
    (f₂ : SingleDecompMap (W := V_N) (Q.insertSingle M b ν₂) a)
    (hs : ∀ x y, f₁.split x y = f₂.split x y) : f₁ ≍ f₂ := by
  subst h
  exact heq_of_eq (SingleDecompMap.ext (funext fun x ↦ funext (hs x)))

/-! ### Lemma 3.1: Two-step single-vertex insertion (`main.tex` lines 2584–2692) -/

section Lemma31Mem

variable {V_Q V_M V_N : Type*} [Fintype V_M] [Fintype V_N]

/-- Inner decomposing map `μ'` on `M` extracted from inserting `N` at `Sum.inl a'` inside
`Q.insertSingle M b ν`. -/
def lemma31MemInnerDecomp (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q)
    (ν : SingleDecompMap (W := V_M) Q b) (a' : V_M)
    (μ : SingleDecompMap (W := V_N) (Q.insertSingle M b ν) (Sum.inl a')) :
    SingleDecompMap (W := V_N) M a' where
  split w y := μ.split ⟨Sum.inl w.1, fun e ↦ w.2 (Sum.inl.inj e)⟩ y
  sum_split w := (μ.sum_split _).trans (SymMat.insertSingle_mat_inl_inl Q M b ν w.1 a')

variable [DecidableEq V_M]

/-- Outer decomposing map `ν'` on `Q` for inserting `M.insertSingle N a' μ'` at `b`, extracted
from `(Q.insertSingle M b ν).insertSingle N (Sum.inl a') μ`. -/
def lemma31MemOuterDecomp (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q)
    (ν : SingleDecompMap (W := V_M) Q b) (a' : V_M)
    (μ : SingleDecompMap (W := V_N) (Q.insertSingle M b ν) (Sum.inl a')) :
    SingleDecompMap (W := SingleInsertVert V_M V_N a') Q b where
  split u
    | Sum.inl y => μ.split ⟨Sum.inr u, Sum.inr_ne_inl⟩ y
    | Sum.inr w => ν.split u w.1
  sum_split u := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ y : V_N, μ.split ⟨Sum.inr u, Sum.inr_ne_inl⟩ y) = ν.split u a' :=
      (μ.sum_split _).trans (SymMat.insertSingle_mat_inr_inl Q M b ν u a')
    change (∑ y : V_N, μ.split ⟨Sum.inr u, Sum.inr_ne_inl⟩ y) +
        (∑ w : {w : V_M // w ≠ a'}, ν.split u w.1) = Q.mat u.1 b
    rw [h1, sum_singleton_add_compl a' (fun w ↦ ν.split u w)]
    exact ν.sum_split u

private noncomputable def stepMemInvBase (Q : SymMat V_Q) (b : V_Q) (a' : V_M)
    (ν' : SingleDecompMap (W := SingleInsertVert V_M V_N a') Q b) :
    SingleDecompMap (W := V_M) Q b where
  split u w :=
    if h : w = a' then ∑ y : V_N, ν'.split u (Sum.inl y) else ν'.split u (Sum.inr ⟨w, h⟩)
  sum_split u := by
    rw [← sum_singleton_add_compl a' (fun w ↦
      if h : w = a' then ∑ y : V_N, ν'.split u (Sum.inl y) else ν'.split u (Sum.inr ⟨w, h⟩))]
    have hrest : (∑ w : {w : V_M // w ≠ a'},
        if h : w.1 = a' then ∑ y : V_N, ν'.split u (Sum.inl y) else ν'.split u (Sum.inr ⟨w.1, h⟩)) =
        ∑ w : {w : V_M // w ≠ a'}, ν'.split u (Sum.inr w) :=
      Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
    simp only [↓reduceDIte, hrest, ← Fintype.sum_sum_type]
    exact ν'.sum_split u

private noncomputable def stepMemInvTop (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q) (a' : V_M)
    (μ' : SingleDecompMap (W := V_N) M a')
    (ν' : SingleDecompMap (W := SingleInsertVert V_M V_N a') Q b) :
    SingleDecompMap (W := V_N) (Q.insertSingle M b (stepMemInvBase Q b a' ν')) (Sum.inl a') where
  split
    | ⟨Sum.inl w, hne⟩, y => μ'.split ⟨w, fun e ↦ hne (congrArg Sum.inl e)⟩ y
    | ⟨Sum.inr u, _⟩, y => ν'.split u (Sum.inl y)
  sum_split
    | ⟨Sum.inl w, _⟩ =>
      (μ'.sum_split _).trans
        (SymMat.insertSingle_mat_inl_inl Q M b (stepMemInvBase Q b a' ν') w a').symm
    | ⟨Sum.inr u, _⟩ => by
      change (∑ y : V_N, ν'.split u (Sum.inl y)) =
        (Q.insertSingle M b (stepMemInvBase Q b a' ν')).mat (Sum.inr u) (Sum.inl a')
      rw [SymMat.insertSingle_mat_inr_inl]
      simp [stepMemInvBase]

/-- Decomposing-map bijection for inserting `N` into the `M`-block of `Q.insertSingle M b ν`. -/
noncomputable def stepSingleInsertMemEquiv (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q) (a' : V_M) :
    (Σ ν : SingleDecompMap (W := V_M) Q b,
      SingleDecompMap (W := V_N) (Q.insertSingle M b ν) (Sum.inl a')) ≃
    (Σ _μ' : SingleDecompMap (W := V_N) M a',
      SingleDecompMap (W := SingleInsertVert V_M V_N a') Q b) where
  toFun p := ⟨lemma31MemInnerDecomp Q M b p.1 a' p.2, lemma31MemOuterDecomp Q M b p.1 a' p.2⟩
  invFun p := ⟨stepMemInvBase Q b a' p.2, stepMemInvTop Q M b a' p.1 p.2⟩
  left_inv := fun ⟨ν, μ⟩ ↦ by
    have hν : stepMemInvBase Q b a' (lemma31MemOuterDecomp Q M b ν a' μ) = ν := by
      ext u w; dsimp only [stepMemInvBase, lemma31MemOuterDecomp]; split_ifs with hw
      · subst hw
        exact (μ.sum_split ⟨Sum.inr u, Sum.inr_ne_inl⟩).trans
          (SymMat.insertSingle_mat_inr_inl Q M b ν u w)
      · rfl
    refine Sigma.ext hν (singleDecomp_heq Q M b (Sum.inl a') hν _ _ fun ⟨x, _⟩ y ↦ ?_)
    cases x <;> rfl
  right_inv := fun ⟨μ', ν'⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq (SingleDecompMap.ext (funext fun u ↦ funext fun z ↦ ?_)))
    cases z with
    | inl _ => rfl
    | inr w => simp [lemma31MemOuterDecomp, stepMemInvBase, w.2]

/-- First case of two-step single-vertex insertion: inserting `N` at a vertex `Sum.inl a'` inside
the previously inserted block `M` yields `Q.insertSingle (M.insertSingle N a' μ') b ν'`. -/
def lemma_3_1_insertSingle_mem (Q : SymMat V_Q) (M : SymMat V_M) (N : SymMat V_N) (b : V_Q)
    (ν : SingleDecompMap (W := V_M) Q b) (a' : V_M)
    (μ : SingleDecompMap (W := V_N) (Q.insertSingle M b ν) (Sum.inl a')) :
    MatrixIso ((Q.insertSingle M b ν).insertSingle N (Sum.inl a') μ)
      (Q.insertSingle (M.insertSingle N a' (lemma31MemInnerDecomp Q M b ν a' μ)) b
        (lemma31MemOuterDecomp Q M b ν a' μ)) := by
  let eqV : SingleInsertVert (SingleInsertVert V_Q V_M b) V_N (Sum.inl a') ≃
      SingleInsertVert V_Q (SingleInsertVert V_M V_N a') b :=
    { toFun := fun
        | Sum.inl y => Sum.inl (Sum.inl y)
        | Sum.inr ⟨Sum.inl w, hw⟩ => Sum.inl (Sum.inr ⟨w, fun e ↦ hw (congrArg Sum.inl e)⟩)
        | Sum.inr ⟨Sum.inr u, _⟩ => Sum.inr u
      invFun := fun
        | Sum.inl (Sum.inl y) => Sum.inl y
        | Sum.inl (Sum.inr w) => Sum.inr ⟨Sum.inl w.1, fun e ↦ w.2 (Sum.inl.inj e)⟩
        | Sum.inr u => Sum.inr ⟨Sum.inr u, Sum.inr_ne_inl⟩
      left_inv := fun
        | Sum.inl _ | Sum.inr ⟨Sum.inl _, _⟩ | Sum.inr ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun
        | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr _) | Sum.inr _ => rfl }
  refine { toEquiv := eqV, map_mat := fun x y ↦ ?_ }
  rcases x with y₁ | ⟨w₁ | u₁, h₁⟩ <;> rcases y with y₂ | ⟨w₂ | u₂, h₂⟩ <;>
    simp [eqV, lemma31MemInnerDecomp, lemma31MemOuterDecomp]

end Lemma31Mem

/-- Two-point embedding `Fin 2 ↪ V` sending `0 ↦ x` and `1 ↦ y` for `x ≠ y`. -/
def pairPos {V : Type*} (x y : V) (hxy : x ≠ y) : Fin 2 ↪ V where
  toFun := ![x, y]
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hxy | exact absurd h.symm hxy

@[simp] lemma pairPos_zero {V : Type*} (x y : V) (hxy : x ≠ y) : pairPos x y hxy 0 = x := by rfl
@[simp] lemma pairPos_one {V : Type*} (x y : V) (hxy : x ≠ y) : pairPos x y hxy 1 = y := by rfl

/-- Two-element vertex type family realizing `![V₀, V₁] : Fin 2 → Type u`. -/
abbrev pairVert (V₀ V₁ : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => V₀
  | ⟨1, _⟩ => V₁

lemma pairVert_eq_vec (V₀ V₁ : Type u) : pairVert V₀ V₁ = ![V₀, V₁] := by
  funext i; fin_cases i <;> rfl

/-- `Fintype` instance on `pairVert V₀ V₁`. -/
instance instFintypePairVert (V₀ V₁ : Type u) [Fintype V₀] [Fintype V₁] (i : Fin 2) :
    Fintype (pairVert V₀ V₁ i) :=
  match i with | ⟨0, _⟩ => ‹Fintype V₀› | ⟨1, _⟩ => ‹Fintype V₁›

/-- Two-element dependent matrix family on `pairVert V₀ V₁`. -/
abbrev pairMat {V₀ V₁ : Type u} (A₀ : SymMat V₀) (A₁ : SymMat V₁) :
    ∀ i : Fin 2, SymMat (pairVert V₀ V₁ i)
  | ⟨0, _⟩ => A₀
  | ⟨1, _⟩ => A₁

section Lemma31NotMem

variable {V_Q : Type*} {V_M V_N : Type u} [Fintype V_M] [Fintype V_N]

/-- Two-block decomposing map on `Q` for inserting `N` and `M` simultaneously at `a'.1` and `b`,
extracted from `(Q.insertSingle M b ν).insertSingle N (Sum.inr a') μ`. -/
def lemma31NotMemDecomp (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q)
    (ν : SingleDecompMap (W := V_M) Q b) (a' : {u : V_Q // u ≠ b})
    (μ : SingleDecompMap (W := V_N) (Q.insertSingle M b ν) (Sum.inr a')) :
    MultiDecompMap Q (pairVert V_N V_M) (pairPos a'.1 b a'.2) where
  splitExt
    | ⟨0, _⟩, u, y => μ.split ⟨Sum.inr ⟨u.1, u.2 1⟩,
        fun e ↦ u.2 0 (congrArg Subtype.val (Sum.inr.inj e))⟩ y
    | ⟨1, _⟩, u, w => ν.split ⟨u.1, u.2 1⟩ w
  sum_splitExt
    | ⟨0, _⟩, u => (μ.sum_split _).trans
        ((SymMat.insertSingle_mat_inr_inr Q M b ν ⟨u.1, u.2 1⟩ a').trans (Q.mat_symm a'.1 u.1))
    | ⟨1, _⟩, u => (ν.sum_split ⟨u.1, u.2 1⟩).trans (Q.mat_symm b u.1)
  splitCross
    | ⟨0, _⟩, ⟨0, _⟩, _, _ => 0
    | ⟨0, _⟩, ⟨1, _⟩, y, w => μ.split ⟨Sum.inl w, Sum.inl_ne_inr⟩ y
    | ⟨1, _⟩, ⟨0, _⟩, w, y => μ.split ⟨Sum.inl w, Sum.inl_ne_inr⟩ y
    | ⟨1, _⟩, ⟨1, _⟩, _, _ => 0
  symm_splitCross i j _ _ := by fin_cases i <;> fin_cases j <;> rfl
  sum_splitCross i j := by
    fin_cases i <;> fin_cases j
    · simp [pairPos_zero]
    · rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun w _ ↦
        (μ.sum_split ⟨Sum.inl w, Sum.inl_ne_inr⟩).trans
          (SymMat.insertSingle_mat_inl_inr Q M b ν w a')).trans (ν.sum_split a')
    · exact (Finset.sum_congr rfl fun w _ ↦
        (μ.sum_split ⟨Sum.inl w, Sum.inl_ne_inr⟩).trans
          (SymMat.insertSingle_mat_inl_inr Q M b ν w a')).trans
        ((ν.sum_split a').trans (Q.mat_symm b a'.1))
    · simp [pairPos_one]

private noncomputable def stepNotMemInvBase (Q : SymMat V_Q) (b : V_Q) (a' : {u : V_Q // u ≠ b})
    (ι : MultiDecompMap Q (pairVert V_N V_M) (pairPos a'.1 b a'.2)) :
    SingleDecompMap (W := V_M) Q b := by
  classical
  exact
    { split := fun u w ↦
        if h : u.1 = a'.1 then ∑ y : V_N, ι.splitCross 1 0 w y
        else ι.splitExt 1 ⟨u.1, fun t ht ↦ match t with
          | ⟨0, _⟩ => h ht | ⟨1, _⟩ => u.2 ht⟩ w
      sum_split := fun u ↦ by
        by_cases h : u.1 = a'.1
        · simp only [h, ↓reduceDIte]
          exact (ι.sum_splitCross 1 0).trans (by simp [pairPos_zero, pairPos_one, Q.mat_symm])
        · simp only [h, ↓reduceDIte]
          exact (ι.sum_splitExt 1 _).trans (by simp [pairPos_one, Q.mat_symm]) }

private noncomputable def stepNotMemInvTop (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q)
    (a' : {u : V_Q // u ≠ b})
    (ι : MultiDecompMap Q (pairVert V_N V_M) (pairPos a'.1 b a'.2)) :
    SingleDecompMap (W := V_N) (Q.insertSingle M b (stepNotMemInvBase Q b a' ι)) (Sum.inr a')
    where
  split
    | ⟨Sum.inl w, _⟩, y => ι.splitCross 0 1 y w
    | ⟨Sum.inr u, hne⟩, y => ι.splitExt 0 ⟨u.1, fun t ht ↦ match t with
        | ⟨0, _⟩ => hne (congrArg Sum.inr (Subtype.ext ht))
        | ⟨1, _⟩ => u.2 ht⟩ y
  sum_split
    | ⟨Sum.inl w, _⟩ => by
      change (∑ y : V_N, ι.splitCross 0 1 y w) =
        (Q.insertSingle M b (stepNotMemInvBase Q b a' ι)).mat (Sum.inl w) (Sum.inr a')
      rw [SymMat.insertSingle_mat_inl_inr]
      simp only [stepNotMemInvBase, ↓reduceDIte]
      exact Finset.sum_congr rfl fun y _ ↦ ι.symm_splitCross 0 1 y w
    | ⟨Sum.inr u, _⟩ => by
      change (∑ y : V_N, ι.splitExt 0 _ y) =
        (Q.insertSingle M b (stepNotMemInvBase Q b a' ι)).mat (Sum.inr u) (Sum.inr a')
      rw [SymMat.insertSingle_mat_inr_inr]
      exact (ι.sum_splitExt 0 _).trans (by simp [pairPos_zero, Q.mat_symm])

/-- Decomposing-map bijection for inserting `N` at a vertex `Sum.inr a'` outside `M`. -/
noncomputable def stepSingleInsertNotMemEquiv (Q : SymMat V_Q) (M : SymMat V_M) (b : V_Q)
    (a' : {u : V_Q // u ≠ b}) :
    (Σ ν : SingleDecompMap (W := V_M) Q b,
      SingleDecompMap (W := V_N) (Q.insertSingle M b ν) (Sum.inr a')) ≃
    MultiDecompMap Q (pairVert V_N V_M) (pairPos a'.1 b a'.2) where
  toFun p := lemma31NotMemDecomp Q M b p.1 a' p.2
  invFun ι := ⟨stepNotMemInvBase Q b a' ι, stepNotMemInvTop Q M b a' ι⟩
  left_inv := fun ⟨ν, μ⟩ ↦ by
    have hν : stepNotMemInvBase Q b a' (lemma31NotMemDecomp Q M b ν a' μ) = ν := by
      ext u w; dsimp only [stepNotMemInvBase, lemma31NotMemDecomp]; split_ifs with hu
      · have hua : u = a' := Subtype.ext hu
        subst hua
        exact (μ.sum_split ⟨Sum.inl w, Sum.inl_ne_inr⟩).trans
          (SymMat.insertSingle_mat_inl_inr Q M b ν w u)
      · rfl
    refine Sigma.ext hν (singleDecomp_heq Q M b (Sum.inr a') hν _ _ fun ⟨x, _⟩ y ↦ ?_)
    cases x <;> rfl
  right_inv ι := by
    ext i
    · dsimp only; fin_cases i
      · rfl
      · rename_i u w
        have hua : u.1 ≠ a'.1 := u.2 0
        dsimp only [lemma31NotMemDecomp, stepNotMemInvBase]; simp [hua]
    · rename_i j x y; dsimp only
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (ι.splitCross_self _ x y).symm | exact ι.symm_splitCross 0 1 y x

/-- Second case of two-step single-vertex insertion: inserting `N` at a vertex `Sum.inr a'`
outside `M` yields the simultaneous two-block insertion of `N` and `M` into `Q` at `![a'.1, b]`. -/
def lemma_3_1_insertSingle_notMem (Q : SymMat V_Q) (M : SymMat V_M) (N : SymMat V_N) (b : V_Q)
    (ν : SingleDecompMap (W := V_M) Q b) (a' : {u : V_Q // u ≠ b})
    (μ : SingleDecompMap (W := V_N) (Q.insertSingle M b ν) (Sum.inr a')) :
    MatrixIso ((Q.insertSingle M b ν).insertSingle N (Sum.inr a') μ)
      (Q.insertMulti (pairMat N M) (pairPos a'.1 b a'.2)
        (lemma31NotMemDecomp Q M b ν a' μ)) := by
  let pos := pairPos a'.1 b a'.2
  let ι₂ := lemma31NotMemDecomp Q M b ν a' μ
  let eqV : SingleInsertVert (SingleInsertVert V_Q V_M b) V_N (Sum.inr a') ≃
      MultiInsertVert V_Q (pairVert V_N V_M) pos :=
    { toFun := fun
        | Sum.inl y => Sum.inl ⟨0, y⟩
        | Sum.inr ⟨Sum.inl w, _⟩ => Sum.inl ⟨1, w⟩
        | Sum.inr ⟨Sum.inr u, hne⟩ => Sum.inr ⟨u.1, fun t ht ↦ match t with
            | ⟨0, _⟩ => hne (congrArg Sum.inr (Subtype.ext (ht.trans (pairPos_zero a'.1 b a'.2))))
            | ⟨1, _⟩ => u.2 (ht.trans (pairPos_one a'.1 b a'.2))⟩
      invFun := fun
        | Sum.inl ⟨⟨0, _⟩, y⟩ => Sum.inl y
        | Sum.inl ⟨⟨1, _⟩, w⟩ => Sum.inr ⟨Sum.inl w, Sum.inl_ne_inr⟩
        | Sum.inr u => Sum.inr ⟨Sum.inr ⟨u.1, fun h ↦ u.2 1 (h.trans (pairPos_one _ _ _).symm)⟩,
            fun e ↦ u.2 0 ((congrArg Subtype.val (Sum.inr.inj e)).trans (pairPos_zero _ _ _).symm)⟩
      left_inv := fun | Sum.inl _ | Sum.inr ⟨Sum.inl _, _⟩ | Sum.inr ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun | Sum.inl ⟨⟨0, _⟩, _⟩ | Sum.inl ⟨⟨1, _⟩, _⟩ | Sum.inr _ => rfl }
  refine { toEquiv := eqV, map_mat := fun x y ↦ ?_ }
  rcases x with y₁ | ⟨w₁ | u₁, h₁⟩ <;> rcases y with y₂ | ⟨w₂ | u₂, h₂⟩
  · exact (SymMat.insertSingle_mat_inl_inl _ N _ μ y₁ y₂).trans
      (SymMat.insertMulti_mat_inl_same Q (pairMat N M) pos ι₂ 0 y₁ y₂).symm
  · exact (SymMat.insertSingle_mat_inl_inr _ N _ μ y₁ ⟨Sum.inl w₂, h₂⟩).trans
      (SymMat.insertMulti_mat_inl_ne Q (pairMat N M) pos ι₂ (s₁ := 0) (s₂ := 1)
        (by decide) y₁ w₂).symm
  · change _ = (Q.insertMulti (pairMat N M) pos ι₂).mat (Sum.inl ⟨0, y₁⟩) (Sum.inr _)
    rw [SymMat.insertSingle_mat_inl_inr, SymMat.insertMulti_mat_inl_inr]; rfl
  · exact (SymMat.insertSingle_mat_inr_inl _ N _ μ ⟨Sum.inl w₁, h₁⟩ y₂).trans
      (SymMat.insertMulti_mat_inl_ne Q (pairMat N M) pos ι₂ (s₁ := 1) (s₂ := 0)
        (by decide) w₁ y₂).symm
  · exact (SymMat.insertSingle_mat_inr_inr _ N _ μ _ _).trans
      ((SymMat.insertSingle_mat_inl_inl Q M b ν w₁ w₂).trans
        (SymMat.insertMulti_mat_inl_same Q (pairMat N M) pos ι₂ 1 w₁ w₂).symm)
  · change _ = (Q.insertMulti (pairMat N M) pos ι₂).mat (Sum.inl ⟨1, w₁⟩) (Sum.inr _)
    rw [SymMat.insertSingle_mat_inr_inr, SymMat.insertSingle_mat_inl_inr,
      SymMat.insertMulti_mat_inl_inr]; rfl
  · change _ = (Q.insertMulti (pairMat N M) pos ι₂).mat (Sum.inr _) (Sum.inl ⟨0, y₂⟩)
    rw [SymMat.insertSingle_mat_inr_inl, SymMat.insertMulti_mat_inr_inl]; rfl
  · change _ = (Q.insertMulti (pairMat N M) pos ι₂).mat (Sum.inr _) (Sum.inl ⟨1, w₂⟩)
    rw [SymMat.insertSingle_mat_inr_inr, SymMat.insertSingle_mat_inr_inl,
      SymMat.insertMulti_mat_inr_inl]; rfl
  · change _ = (Q.insertMulti (pairMat N M) pos ι₂).mat (Sum.inr _) (Sum.inr _)
    rw [SymMat.insertSingle_mat_inr_inr, SymMat.insertSingle_mat_inr_inr,
      SymMat.insertMulti_mat_inr_inr]

/-- Combined decomposing-map bijection for two-step single-vertex insertion over all target
vertices `a : SingleInsertVert V_Q V_M b`. -/
noncomputable def stepSingleInsertEquiv [DecidableEq V_M] (Q : SymMat V_Q) (M : SymMat V_M)
    (b : V_Q) :
    (Σ a : SingleInsertVert V_Q V_M b,
      Σ ν : SingleDecompMap (W := V_M) Q b,
        SingleDecompMap (W := V_N) (Q.insertSingle M b ν) a) ≃
    (Σ a' : V_M, Σ _μ' : SingleDecompMap (W := V_N) M a',
      SingleDecompMap (W := SingleInsertVert V_M V_N a') Q b) ⊕
    (Σ a' : {u : V_Q // u ≠ b},
      MultiDecompMap Q (pairVert V_N V_M) (pairPos a'.1 b a'.2)) where
  toFun
    | ⟨Sum.inl a', p⟩ => Sum.inl ⟨a', stepSingleInsertMemEquiv Q M b a' p⟩
    | ⟨Sum.inr a', p⟩ => Sum.inr ⟨a', stepSingleInsertNotMemEquiv Q M b a' p⟩
  invFun
    | Sum.inl ⟨a', q⟩ => ⟨Sum.inl a', (stepSingleInsertMemEquiv Q M b a').symm q⟩
    | Sum.inr ⟨a', q⟩ => ⟨Sum.inr a', (stepSingleInsertNotMemEquiv Q M b a').symm q⟩
  left_inv
    | ⟨Sum.inl a', p⟩ => congrArg (Sigma.mk (Sum.inl a'))
        ((stepSingleInsertMemEquiv Q M b a').left_inv p)
    | ⟨Sum.inr a', p⟩ => congrArg (Sigma.mk (Sum.inr a'))
        ((stepSingleInsertNotMemEquiv Q M b a').left_inv p)
  right_inv
    | Sum.inl ⟨a', q⟩ => by dsimp only; rw [(stepSingleInsertMemEquiv Q M b a').apply_symm_apply q]
    | Sum.inr ⟨a', q⟩ => by
        dsimp only; rw [(stepSingleInsertNotMemEquiv Q M b a').apply_symm_apply q]

end Lemma31NotMem

/-! ### Proposition 3.5 / Equation (3.7): Index partitions and vertex equivalence
(`main.tex` lines 2696–2814) -/

section Prop35Partitions

variable {V_Q S_M S_N : Type*} {V_M : S_M → Type*} [Fintype S_N]
  (pos_M : S_M ↪ V_Q) (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)

/-- Indices `j : S_N` whose insertion target lies inside some block `M_i` (`Λ` in Eq. (3.7)). -/
def insertTargetInM : Finset S_N :=
  Finset.univ.filter fun j ↦ (pos_N j).isLeft

/-- Indices `j : S_N` whose insertion target lies outside all `M_i`, i.e., in `Q` (`Λᶜ`). -/
def insertTargetInQ : Finset S_N :=
  Finset.univ.filter fun j ↦ (pos_N j).isRight

/-- Fiber `Λ_i` of indices `j : S_N` inserting into block `M_i`. -/
noncomputable def insertFiberInM (i : S_M) : Finset S_N := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ w : V_M i, pos_N j = Sum.inl ⟨i, w⟩

@[simp] lemma mem_insertTargetInM_iff (j : S_N) :
    j ∈ insertTargetInM pos_M pos_N ↔ ∃ i w, pos_N j = Sum.inl ⟨i, w⟩ := by
  simp only [insertTargetInM, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_iff]
  exact ⟨fun ⟨⟨i, w⟩, h⟩ ↦ ⟨i, w, h⟩, fun ⟨i, w, h⟩ ↦ ⟨⟨i, w⟩, h⟩⟩

@[simp] lemma mem_insertTargetInQ_iff (j : S_N) :
    j ∈ insertTargetInQ pos_M pos_N ↔ ∃ u, pos_N j = Sum.inr u := by
  simp only [insertTargetInQ, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isRight_iff]

@[simp] lemma mem_insertFiberInM_iff (i : S_M) (j : S_N) :
    j ∈ insertFiberInM pos_M pos_N i ↔ ∃ w : V_M i, pos_N j = Sum.inl ⟨i, w⟩ := by
  classical
  simp [insertFiberInM]

variable {pos_M pos_N}

/-- Uninserted `Q`-vertex targeted by `j ∈ insertTargetInQ pos_M pos_N`. -/
def targetQVert (j : insertTargetInQ pos_M pos_N) : {u : V_Q // ∀ i : S_M, u ≠ pos_M i} :=
  match h : pos_N j.1 with
  | Sum.inr u => u
  | Sum.inl _ => False.elim (by have hj := (Finset.mem_filter.mp j.2).2; simp [h] at hj)

/-- `pos_N j.1` equals `Sum.inr (targetQVert j)` for `j ∈ insertTargetInQ pos_M pos_N`. -/
lemma pos_N_targetQVert (j : insertTargetInQ pos_M pos_N) :
    pos_N j.1 = Sum.inr (targetQVert j) := by
  dsimp only [targetQVert]
  split <;> rename_i h
  · exact h
  · exfalso; have hj := (Finset.mem_filter.mp j.2).2; simp [h] at hj

/-- Injectivity of `j ↦ (targetQVert j).1` on `insertTargetInQ pos_M pos_N`. -/
lemma targetQVert_injective :
    Function.Injective (fun j : insertTargetInQ pos_M pos_N ↦ (targetQVert j).1) := by
  intro j₁ j₂ h
  apply Subtype.ext (pos_N.injective ?_)
  rw [pos_N_targetQVert j₁, pos_N_targetQVert j₂]
  exact congrArg Sum.inr (Subtype.ext h)

/-- Vertex of `M_i` targeted by `j ∈ insertFiberInM pos_M pos_N i`. -/
noncomputable def targetMVert (i : S_M) (j : insertFiberInM pos_M pos_N i) : V_M i := by
  classical
  exact ((mem_insertFiberInM_iff pos_M pos_N i j.1).mp j.2).choose

/-- `pos_N j.1` equals `Sum.inl ⟨i, targetMVert i j⟩` for `j ∈ insertFiberInM pos_M pos_N i`. -/
lemma pos_N_targetMVert (i : S_M) (j : insertFiberInM pos_M pos_N i) :
    pos_N j.1 = Sum.inl ⟨i, targetMVert i j⟩ := by
  classical
  exact ((mem_insertFiberInM_iff pos_M pos_N i j.1).mp j.2).choose_spec

variable (pos_M pos_N)

/-- Embedding of fiber `Λ_i = insertFiberInM pos_M pos_N i` into the vertex type `V_M i`. -/
noncomputable def fiberMVertPos (i : S_M) : insertFiberInM pos_M pos_N i ↪ V_M i where
  toFun := targetMVert i
  inj' j₁ j₂ h := Subtype.ext (pos_N.injective (by
    rw [pos_N_targetMVert i j₁, pos_N_targetMVert i j₂, h]))

@[simp] lemma fiberMVertPos_apply (i : S_M) (j : insertFiberInM pos_M pos_N i) :
    fiberMVertPos pos_M pos_N i j = targetMVert i j := by rfl

variable {pos_M pos_N}

/-- Block-and-vertex pair `⟨i, w⟩` in `M` targeted by `j ∈ insertTargetInM pos_M pos_N`. -/
def targetMPair (j : insertTargetInM pos_M pos_N) : Σ i : S_M, V_M i :=
  match h : pos_N j.1 with
  | Sum.inl p => p
  | Sum.inr _ => False.elim (by have := (Finset.mem_filter.mp j.2).2; simp [h] at this)

/-- `pos_N j.1` equals `Sum.inl (targetMPair j)` for `j ∈ insertTargetInM pos_M pos_N`. -/
lemma pos_N_targetMPair (j : insertTargetInM pos_M pos_N) :
    pos_N j.1 = Sum.inl (targetMPair j) := by
  dsimp only [targetMPair]
  split <;> rename_i h
  · exact h
  · exfalso; have := (Finset.mem_filter.mp j.2).2; simp [h] at this

/-- If `pos_N j.1 = Sum.inl ⟨i, w⟩`, then `targetMVert i j = w`. -/
lemma targetMVert_of_eq {i : S_M} {j : insertFiberInM pos_M pos_N i} {w : V_M i}
    (h : pos_N j.1 = Sum.inl ⟨i, w⟩) : targetMVert i j = w := by
  have heq : (⟨i, targetMVert i j⟩ : Σ s : S_M, V_M s) = ⟨i, w⟩ :=
    Sum.inl.inj ((pos_N_targetMVert i j).symm.trans h)
  exact eq_of_heq (Sigma.ext_iff.mp heq).2

/-- Lift an uninserted vertex of `M_i` to an uninserted vertex of `Q.insertMulti M_fam pos_M τ`. -/
noncomputable def liftInnerM (i : S_M)
    (wM : {w : V_M i // ∀ j : insertFiberInM pos_M pos_N i, w ≠ fiberMVertPos pos_M pos_N i j}) :
    {z : MultiInsertVert V_Q V_M pos_M // ∀ t : S_N, z ≠ pos_N t} :=
  ⟨Sum.inl ⟨i, wM.1⟩, fun t ht ↦ by
    classical
    by_cases htf : t ∈ insertFiberInM pos_M pos_N i
    · exact wM.2 ⟨t, htf⟩ (targetMVert_of_eq ht.symm).symm
    · exact htf ((mem_insertFiberInM_iff pos_M pos_N i t).mpr ⟨wM.1, ht.symm⟩)⟩

end Prop35Partitions

section Prop35Idx

variable {V_Q S_M S_N : Type*} {V_M : S_M → Type*} [Fintype S_M] [Fintype S_N]
  (pos_M : S_M ↪ V_Q) (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)

/-- Active indices `i : S_M` receiving at least one `N_j` block (`Γ` in Eq. (3.7)). -/
noncomputable def activeTargetM : Finset S_M := by
  classical
  exact Finset.univ.filter fun i ↦ (insertFiberInM pos_M pos_N i).Nonempty

/-- Inactive indices `i : S_M` untouched by `N` (`Γᶜ` in Eq. (3.7)). -/
noncomputable def inactiveTargetM : Finset S_M := by
  classical
  exact Finset.univ.filter fun i ↦ ¬ (insertFiberInM pos_M pos_N i).Nonempty

@[simp] lemma mem_activeTargetM_iff (i : S_M) :
    i ∈ activeTargetM pos_M pos_N ↔ ∃ j w, pos_N j = Sum.inl ⟨i, w⟩ := by
  classical
  simp [activeTargetM, Finset.Nonempty]

@[simp] lemma mem_inactiveTargetM_iff (i : S_M) :
    i ∈ inactiveTargetM pos_M pos_N ↔ ¬ ∃ j w, pos_N j = Sum.inl ⟨i, w⟩ := by
  classical
  simp [inactiveTargetM, Finset.Nonempty]

/-- Disjoint union `Λᶜ ⊕ Γ ⊕ Γᶜ` indexing the nested outer insertion into `Q`. -/
abbrev NestedIdx : Type _ :=
  ↥(insertTargetInQ pos_M pos_N) ⊕ ↥(activeTargetM pos_M pos_N) ⊕ ↥(inactiveTargetM pos_M pos_N)

/-- Outer insertion position embedding `Λᶜ ⊕ Γ ⊕ Γᶜ ↪ V_Q` for Equation (3.7). -/
def nestedPos : NestedIdx pos_M pos_N ↪ V_Q where
  toFun
    | Sum.inl j => (targetQVert j).1
    | Sum.inr (Sum.inl i) => pos_M i.1
    | Sum.inr (Sum.inr i) => pos_M i.1
  inj' a b h := by
    rcases a with j₁ | i₁ | i₁ <;> rcases b with j₂ | i₂ | i₂
    · exact congrArg Sum.inl (targetQVert_injective h)
    · exact ((targetQVert j₁).2 i₂.1 h).elim
    · exact ((targetQVert j₁).2 i₂.1 h).elim
    · exact ((targetQVert j₂).2 i₁.1 h.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (pos_M.injective h))
    · exfalso; rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩; cases pos_M.injective h
      obtain ⟨j, w, hj⟩ := (mem_activeTargetM_iff pos_M pos_N i₁).mp hi₁
      exact (mem_inactiveTargetM_iff pos_M pos_N i₁).mp hi₂ ⟨j, w, hj⟩
    · exact ((targetQVert j₂).2 i₁.1 h.symm).elim
    · exfalso; rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩; cases pos_M.injective h
      obtain ⟨j, w, hj⟩ := (mem_activeTargetM_iff pos_M pos_N i₁).mp hi₂
      exact (mem_inactiveTargetM_iff pos_M pos_N i₁).mp hi₁ ⟨j, w, hj⟩
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (pos_M.injective h))

@[simp] lemma nestedPos_inl (j : insertTargetInQ pos_M pos_N) :
    nestedPos pos_M pos_N (Sum.inl j) = (targetQVert j).1 := by rfl

@[simp] lemma nestedPos_inr_inl (i : activeTargetM pos_M pos_N) :
    nestedPos pos_M pos_N (Sum.inr (Sum.inl i)) = pos_M i.1 := by rfl

@[simp] lemma nestedPos_inr_inr (i : inactiveTargetM pos_M pos_N) :
    nestedPos pos_M pos_N (Sum.inr (Sum.inr i)) = pos_M i.1 := by rfl

end Prop35Idx

section Prop35Vert

variable {V_Q S_M : Type*} {S_N : Type u} [Fintype S_M] [Fintype S_N]
  (V_M : S_M → Type u) (W_N : S_N → Type u)
  (pos_M : S_M ↪ V_Q) (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)

/-- Dependent vertex family for the nested right-hand side of Equation (3.7). -/
noncomputable abbrev nestedVertFamily : NestedIdx pos_M pos_N → Type u
  | Sum.inl j => W_N j.1
  | Sum.inr (Sum.inl i) =>
      MultiInsertVert (V_M i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1)
  | Sum.inr (Sum.inr i) => V_M i.1

/-- `Fintype` instance on `nestedVertFamily`. -/
noncomputable instance instFintypeNestedVertFamily [∀ i, Fintype (V_M i)] [∀ j, Fintype (W_N j)]
    (s : NestedIdx pos_M pos_N) :
    Fintype (nestedVertFamily V_M W_N pos_M pos_N s) := by
  classical
  cases s with | inl j => infer_instance | inr s => cases s <;> infer_instance

/-- Dependent matrix family `(N)_{Λᶜ} ⊕ ((N)_Λ ↪_κ (M)_Γ) ⊕ (M)_{Γᶜ}` indexed by `NestedIdx`. -/
noncomputable abbrev nestedMatFamily {V_M : S_M → Type u} {W_N : S_N → Type u}
    (M_fam : ∀ i : S_M, SymMat (V_M i)) (N_fam : ∀ j : S_N, SymMat (W_N j))
    [∀ j, Fintype (W_N j)] (pos_M : S_M ↪ V_Q) (pos_N : S_N ↪ MultiInsertVert V_Q V_M pos_M)
    (κ : ∀ i : activeTargetM pos_M pos_N,
      MultiDecompMap (M_fam i.1) (fun j : insertFiberInM pos_M pos_N i.1 ↦ W_N j.1)
        (fiberMVertPos pos_M pos_N i.1)) :
    ∀ s : NestedIdx pos_M pos_N, SymMat (nestedVertFamily V_M W_N pos_M pos_N s)
  | Sum.inl j => N_fam j.1
  | Sum.inr (Sum.inl i) =>
      (M_fam i.1).insertMulti (fun j : insertFiberInM pos_M pos_N i.1 ↦ N_fam j.1)
        (fiberMVertPos pos_M pos_N i.1) (κ i)
  | Sum.inr (Sum.inr i) => M_fam i.1

variable {V_M W_N pos_M pos_N}

/-- Lift a vertex outside `nestedPos` to a vertex outside `pos_M`. -/
noncomputable def liftOuterU
    (u : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s}) :
    {v : V_Q // ∀ i : S_M, v ≠ pos_M i} :=
  ⟨u.1, fun i hi ↦ by
    classical
    by_cases hact : i ∈ activeTargetM pos_M pos_N
    · exact u.2 (Sum.inr (Sum.inl ⟨i, hact⟩)) hi
    · exact u.2 (Sum.inr (Sum.inr ⟨i, (mem_inactiveTargetM_iff pos_M pos_N i).mpr
        fun h ↦ hact ((mem_activeTargetM_iff pos_M pos_N i).mpr h)⟩)) hi⟩

/-- Lift a vertex outside `nestedPos` to an uninserted vertex of `Q.insertMulti M_fam pos_M τ`. -/
noncomputable def liftInnerU
    (u : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s}) :
    {z : MultiInsertVert V_Q V_M pos_M // ∀ j : S_N, z ≠ pos_N j} :=
  ⟨Sum.inr (liftOuterU u), fun j hj ↦ by
    classical
    by_cases hjQ : j ∈ insertTargetInQ pos_M pos_N
    · exact u.2 (Sum.inl ⟨j, hjQ⟩)
        (congrArg Subtype.val (Sum.inr.inj (hj.trans (pos_N_targetQVert ⟨j, hjQ⟩))))
    · cases h : pos_N j with
      | inl _ => exact Sum.inr_ne_inl (hj.trans h)
      | inr v => exact hjQ ((mem_insertTargetInQ_iff pos_M pos_N j).mpr ⟨v, h⟩)⟩

/-- Lift a vertex of inactive `M_i` (`i ∈ Γᶜ`) to an uninserted vertex of `Q.insertMulti`. -/
noncomputable def liftInactiveM (i : inactiveTargetM pos_M pos_N) (wM : V_M i.1) :
    {z : MultiInsertVert V_Q V_M pos_M // ∀ j : S_N, z ≠ pos_N j} :=
  ⟨Sum.inl ⟨i.1, wM⟩, fun j hj ↦
    (mem_inactiveTargetM_iff pos_M pos_N i.1).mp i.2 ⟨j, wM, hj.symm⟩⟩

variable (V_M W_N pos_M pos_N)

private noncomputable def nestedVertTo :
    MultiInsertVert (MultiInsertVert V_Q V_M pos_M) W_N pos_N →
      MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N)
  | Sum.inl ⟨j, wN⟩ => by
    classical
    exact if hj : j ∈ insertTargetInM pos_M pos_N then
      let p := targetMPair ⟨j, hj⟩
      have hi : p.1 ∈ activeTargetM pos_M pos_N :=
        (mem_activeTargetM_iff pos_M pos_N p.1).mpr ⟨j, p.2, pos_N_targetMPair ⟨j, hj⟩⟩
      have hjf : j ∈ insertFiberInM pos_M pos_N p.1 :=
        (mem_insertFiberInM_iff pos_M pos_N p.1 j).mpr ⟨p.2, pos_N_targetMPair ⟨j, hj⟩⟩
      Sum.inl ⟨Sum.inr (Sum.inl ⟨p.1, hi⟩), Sum.inl ⟨⟨j, hjf⟩, wN⟩⟩
    else
      have hjQ : j ∈ insertTargetInQ pos_M pos_N := by
        cases h : pos_N j with
        | inr u => exact (mem_insertTargetInQ_iff pos_M pos_N j).mpr ⟨u, h⟩
        | inl p => exact absurd ((mem_insertTargetInM_iff pos_M pos_N j).mpr ⟨p.1, p.2, h⟩) hj
      Sum.inl ⟨Sum.inl ⟨j, hjQ⟩, wN⟩
  | Sum.inr ⟨Sum.inl ⟨i, wM⟩, hne⟩ => by
    classical
    exact if hi : i ∈ activeTargetM pos_M pos_N then
      Sum.inl ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Sum.inr ⟨wM, fun j hj ↦
        hne j ((congrArg (fun w : V_M i ↦ (Sum.inl ⟨i, w⟩ : MultiInsertVert V_Q V_M pos_M))
          hj).trans (pos_N_targetMVert i j).symm)⟩⟩
    else
      have hic : i ∈ inactiveTargetM pos_M pos_N :=
        (mem_inactiveTargetM_iff pos_M pos_N i).mpr fun h ↦
          hi ((mem_activeTargetM_iff pos_M pos_N i).mpr h)
      Sum.inl ⟨Sum.inr (Sum.inr ⟨i, hic⟩), wM⟩
  | Sum.inr ⟨Sum.inr u, hne⟩ =>
    Sum.inr ⟨u.1, fun s hs ↦ by
      cases s with
      | inl j =>
        exact hne j.1 (by rw [pos_N_targetQVert j]; exact congrArg Sum.inr (Subtype.ext hs))
      | inr s => cases s with | inl i => exact u.2 i.1 hs | inr i => exact u.2 i.1 hs⟩

private noncomputable def nestedVertInv :
    MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) →
      MultiInsertVert (MultiInsertVert V_Q V_M pos_M) W_N pos_N
  | Sum.inl ⟨Sum.inl j, wN⟩ => Sum.inl ⟨j.1, wN⟩
  | Sum.inl ⟨Sum.inr (Sum.inl _), Sum.inl ⟨j, wN⟩⟩ => Sum.inl ⟨j.1, wN⟩
  | Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inr wM⟩ => Sum.inr (liftInnerM i.1 wM)
  | Sum.inl ⟨Sum.inr (Sum.inr i), wM⟩ => Sum.inr (liftInactiveM i wM)
  | Sum.inr u => Sum.inr (liftInnerU u)

private lemma nestedSigma_inl_ext {i₁ i₂ : activeTargetM pos_M pos_N} (hi : i₁.1 = i₂.1) {j : S_N}
    (hj₁ : j ∈ insertFiberInM pos_M pos_N i₁.1) (hj₂ : j ∈ insertFiberInM pos_M pos_N i₂.1)
    (w : W_N j) :
    (⟨Sum.inr (Sum.inl i₁), Sum.inl ⟨⟨j, hj₁⟩, w⟩⟩ :
      Σ s, nestedVertFamily V_M W_N pos_M pos_N s) =
    ⟨Sum.inr (Sum.inl i₂), Sum.inl ⟨⟨j, hj₂⟩, w⟩⟩ := by
  rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩; dsimp only at hi; subst hi; rfl

/-- Vertex bijection between `(Q.insertMulti M_fam pos_M τ).insertMulti N_fam pos_N ι` and the
nested RHS of Equation (3.7). -/
noncomputable def nestedVertEquiv :
    MultiInsertVert (MultiInsertVert V_Q V_M pos_M) W_N pos_N ≃
      MultiInsertVert V_Q (nestedVertFamily V_M W_N pos_M pos_N) (nestedPos pos_M pos_N) where
  toFun := nestedVertTo V_M W_N pos_M pos_N
  invFun := nestedVertInv V_M W_N pos_M pos_N
  left_inv := fun x ↦ by
    rcases x with ⟨j, wN⟩ | ⟨⟨i, wM⟩ | u, hne⟩
    · dsimp only [nestedVertTo]; split_ifs <;> rfl
    · dsimp only [nestedVertTo]; split_ifs <;> rfl
    · rfl
  right_inv := fun y ↦ by
    rcases y with ⟨j | i | i, z⟩ | u
    · have hj : j.1 ∉ insertTargetInM pos_M pos_N := by
        obtain ⟨u, hu⟩ := (mem_insertTargetInQ_iff pos_M pos_N j.1).mp j.2
        simp [hu]
      dsimp only [nestedVertInv, nestedVertTo]; split_ifs; rfl
    · rcases z with ⟨j, wN⟩ | wM
      · have hjM : j.1 ∈ insertTargetInM pos_M pos_N := by
          obtain ⟨w, hw⟩ := (mem_insertFiberInM_iff pos_M pos_N i.1 j.1).mp j.2
          exact (mem_insertTargetInM_iff pos_M pos_N j.1).mpr ⟨i.1, w, hw⟩
        dsimp only [nestedVertInv, nestedVertTo]; split_ifs
        obtain ⟨w, hw⟩ := (mem_insertFiberInM_iff pos_M pos_N i.1 j.1).mp j.2
        have hp : (targetMPair ⟨j.1, hjM⟩).1 = i.1 :=
          congrArg Sigma.fst (Sum.inl.inj ((pos_N_targetMPair ⟨j.1, hjM⟩).symm.trans hw))
        exact congrArg Sum.inl (nestedSigma_inl_ext V_M W_N pos_M pos_N hp _ j.2 wN)
      · dsimp only [nestedVertInv, nestedVertTo, liftInnerM]; split_ifs with h
        · rfl
        · exact absurd i.2 h
    · have hnot : i.1 ∉ activeTargetM pos_M pos_N := fun hi ↦
        (mem_inactiveTargetM_iff pos_M pos_N i.1).mp i.2
          ((mem_activeTargetM_iff pos_M pos_N i.1).mp hi)
      dsimp only [nestedVertInv, nestedVertTo, liftInactiveM]; split_ifs; rfl
    · rfl

@[simp] lemma nestedVertEquiv_symm_inl_inl (j : insertTargetInQ pos_M pos_N) (wN : W_N j.1) :
    (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨Sum.inl j, wN⟩) =
      Sum.inl ⟨j.1, wN⟩ := by
  rfl

@[simp] lemma nestedVertEquiv_symm_inl_inr_inl_inl (i : activeTargetM pos_M pos_N)
    (j : insertFiberInM pos_M pos_N i.1) (wN : W_N j.1) :
    (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inl ⟨j, wN⟩⟩) =
      Sum.inl ⟨j.1, wN⟩ := by
  rfl

@[simp] lemma nestedVertEquiv_symm_inl_inr_inl_inr (i : activeTargetM pos_M pos_N)
    (wM : {w : V_M i.1 // ∀ j : insertFiberInM pos_M pos_N i.1,
      w ≠ fiberMVertPos pos_M pos_N i.1 j}) :
    (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨Sum.inr (Sum.inl i), Sum.inr wM⟩) =
      Sum.inr (liftInnerM i.1 wM) := by
  rfl

@[simp] lemma nestedVertEquiv_symm_inl_inr_inr (i : inactiveTargetM pos_M pos_N) (wM : V_M i.1) :
    (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inl ⟨Sum.inr (Sum.inr i), wM⟩) =
      Sum.inr (liftInactiveM i wM) := by
  rfl

@[simp] lemma nestedVertEquiv_symm_inr
    (u : {v : V_Q // ∀ s : NestedIdx pos_M pos_N, v ≠ nestedPos pos_M pos_N s}) :
    (nestedVertEquiv V_M W_N pos_M pos_N).symm (Sum.inr u) = Sum.inr (liftInnerU u) := by
  rfl

end Prop35Vert

end Papers.arxiv_2309_05009
