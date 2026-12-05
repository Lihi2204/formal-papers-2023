module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.CrossWeights

import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Cross-Chain Complexes, Cross-Boundary Maps, and Simplicial Bridges

Cross-chain modules `C_{k,l}(X; R)`, top and bottom alternating cross-boundary operators with
`∂² = 0` and bisimplicial commutativity `∂^{(2)} ∘ ∂^{(1)} = ∂^{(1)} ∘ ∂^{(2)}`, chain
equivalences with `TauCeti.OrderedSimplicialChain` on horizontal complexes `X_{\bullet, -1}` and
`X_{-1, \bullet}`, and explicit `(0, 0)`-boundary computations.

## Main declarations

- `Papers.arxiv_2305_05860.CrossChain`, `Papers.arxiv_2305_05860.castChain`,
  `Papers.arxiv_2305_05860.swapChainEquiv`.
- `Papers.arxiv_2305_05860.topBoundaryCell`, `Papers.arxiv_2305_05860.botBoundaryCell`,
  `Papers.arxiv_2305_05860.topBoundary`, `Papers.arxiv_2305_05860.topIncBoundary`,
  `Papers.arxiv_2305_05860.botBoundary`, `Papers.arxiv_2305_05860.botIncBoundary`.
- `Papers.arxiv_2305_05860.topBoundary_comp_topBoundary`,
  `Papers.arxiv_2305_05860.topBoundary_comp_topIncBoundary`,
  `Papers.arxiv_2305_05860.botBoundary_comp_botBoundary`,
  `Papers.arxiv_2305_05860.botBoundary_comp_botIncBoundary`,
  `Papers.arxiv_2305_05860.botBoundary_comp_topBoundary`.
- `Papers.arxiv_2305_05860.cellTopEquiv`, `Papers.arxiv_2305_05860.cellBotEquiv`,
  `Papers.arxiv_2305_05860.topChainEquiv`, `Papers.arxiv_2305_05860.botChainEquiv`,
  `Papers.arxiv_2305_05860.topChainEquiv_topBoundary`,
  `Papers.arxiv_2305_05860.botChainEquiv_botBoundary`,
  `Papers.arxiv_2305_05860.botBoundary_zero_zero_ne_neg`.

## Source correspondence

- `cross-hom.tex`: cross-chains `C_{k,l}`, alternating boundaries,
  `∂² = 0`, low-degree examples (`cross-hom.tex:96–134`), and comparison with horizontal
  simplicial complexes (`cross-hom.tex:85–92`, `147–149`).

## Formalization Notes

- At `(0, 0)`, the boundary formula yields `+[v_0^1]` rather than `-[v_0^1]`
  (`cross-hom.tex:100`); proved in `botBoundary_zero_zero_single` and
  `botBoundary_zero_zero_ne_neg`.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2305_05860

section CrossChainComplex

variable {V₁ V₂ : Type*}

/-- Space `C_{k,l}(X; R)` of `(k, l)`-cross-chains with coefficients in `R`. -/
abbrev CrossChain (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] (k l : ℤ) : Type _ :=
  X.Cell k l →₀ R

/-- Reindex cross-chains along equal degree integers. -/
def castChain (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] {k k' l l' : ℤ}
    (hk : k = k') (hl : l = l') : CrossChain X R k l ≃ₗ[R] CrossChain X R k' l' :=
  Finsupp.domLCongr (CrossBicomplex.Cell.castEquiv X hk hl)

/-- Evaluation of `castChain` on a single basis chain. -/
@[simp]
theorem castChain_single (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R]
    {k k' l l' : ℤ} (hk : k = k') (hl : l = l') (a : X.Cell k l) (r : R) :
    castChain X R hk hl (Finsupp.single a r) =
      Finsupp.single (CrossBicomplex.Cell.cast hk hl a) r := by
  simp [castChain]

/-- Casting a cross-chain along `rfl, rfl` is the identity. -/
@[simp]
theorem castChain_rfl (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] {k l : ℤ}
    (x : CrossChain X R k l) : castChain X R rfl rfl x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a r => simp

/-- Linear equivalence `C_{k,l}(X; R) ≃ₗ[R] C_{l,k}(X.swap; R)` induced by layer swap. -/
def swapChainEquiv (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] (k l : ℤ) :
    CrossChain X R k l ≃ₗ[R] CrossChain X.swap R l k :=
  Finsupp.domLCongr (CrossBicomplex.Cell.swapEquiv X k l)

/-- Evaluation of `swapChainEquiv` on a single basis chain. -/
@[simp]
theorem swapChainEquiv_single (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R]
    {k l : ℤ} (a : X.Cell k l) (r : R) :
    swapChainEquiv X R k l (Finsupp.single a r) =
      Finsupp.single (CrossBicomplex.Cell.swap a) r := by
  simp [swapChainEquiv]

/-- Evaluation of `(swapChainEquiv X R k l).symm` on a single basis chain. -/
@[simp]
theorem swapChainEquiv_symm_single (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R]
    {k l : ℤ} (b : X.swap.Cell l k) (r : R) :
    (swapChainEquiv X R k l).symm (Finsupp.single b r) =
      Finsupp.single ((CrossBicomplex.Cell.swapEquiv X k l).symm b) r := by
  apply (swapChainEquiv X R k l).injective
  simp only [LinearEquiv.apply_symm_apply, swapChainEquiv_single]
  exact congrArg (fun c ↦ Finsupp.single c r) (CrossBicomplex.Cell.ext rfl)

/-- Evaluation of `(swapChainEquiv X R k l).symm y` at a cell `a` equals `y a.swap`. -/
@[simp]
theorem swapChainEquiv_symm_apply (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R]
    {k l : ℤ} (y : CrossChain X.swap R l k) (a : X.Cell k l) :
    (swapChainEquiv X R k l).symm y a = y (CrossBicomplex.Cell.swap a) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h1 h2 => simp [map_add, h1, h2]
  | single b r =>
    classical
    rw [swapChainEquiv_symm_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : (CrossBicomplex.Cell.swapEquiv X k l).symm b = a ↔
        b = CrossBicomplex.Cell.swap a :=
      (CrossBicomplex.Cell.swapEquiv X k l).symm_apply_eq
    simp [hiff]

/-- Top cross-boundary of a single `(k, l)`-cell `a` in `C_{k-1,l}(X; R)`. -/
def topBoundaryCell [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (a : X.Cell k l) : CrossChain X R (k - 1) l :=
  if hk : 1 ≤ k then
    let n := (k - 1).toNat
    let a' : X.Cell ((n + 1 : ℕ) : ℤ) l := CrossBicomplex.Cell.cast (by omega) rfl a
    ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) •
      Finsupp.single
        (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a' i)) (1 : R)
  else if hk0 : k = 0 then
    if hl : 0 ≤ l then
      Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
        (CrossBicomplex.Cell.botHoriz (CrossBicomplex.Cell.cast hk0 rfl a) hl)) (1 : R)
    else 0
  else 0

/-- Bottom cross-boundary of a single `(k, l)`-cell `a` in `C_{k,l-1}(X; R)`. -/
def botBoundaryCell [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (a : X.Cell k l) : CrossChain X R k (l - 1) :=
  (swapChainEquiv X R k (l - 1)).symm (topBoundaryCell X.swap R (CrossBicomplex.Cell.swap a))

/-- Definitional equation for `botBoundaryCell` via `swapChainEquiv` and `topBoundaryCell`. -/
theorem botBoundaryCell_def [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (a : X.Cell k l) :
    botBoundaryCell X R a =
      (swapChainEquiv X R k (l - 1)).symm
        (topBoundaryCell X.swap R (CrossBicomplex.Cell.swap a)) :=
  rfl

/-- Coordinate evaluation of `botBoundaryCell` via `topBoundaryCell` on `X.swap`. -/
@[simp]
theorem botBoundaryCell_apply [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (a : X.Cell k l) (b : X.Cell k (l - 1)) :
    botBoundaryCell X R a b =
      topBoundaryCell X.swap R (CrossBicomplex.Cell.swap a) (CrossBicomplex.Cell.swap b) := by
  rw [botBoundaryCell_def, swapChainEquiv_symm_apply]

/-- Top cross-boundary operator `∂^{(1)}_{k,l} : C_{k,l}(X; R) →ₗ[R] C_{k-1,l}(X; R)`. -/
def topBoundary [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (k l : ℤ) : CrossChain X R k l →ₗ[R] CrossChain X R (k - 1) l :=
  Finsupp.linearCombination R (topBoundaryCell X R)

/-- Incoming top cross-boundary `∂^{(1)}_{k+1,l} : C_{k+1,l}(X; R) →ₗ[R] C_{k,l}(X; R)`. -/
def topIncBoundary [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (k l : ℤ) : CrossChain X R (k + 1) l →ₗ[R] CrossChain X R k l :=
  (castChain X R (add_sub_cancel_right k 1) rfl).toLinearMap.comp (topBoundary X R (k + 1) l)

/-- Bottom cross-boundary operator `∂^{(2)}_{k,l} : C_{k,l}(X; R) →ₗ[R] C_{k,l-1}(X; R)`. -/
def botBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (k l : ℤ) : CrossChain X R k l →ₗ[R] CrossChain X R k (l - 1) :=
  Finsupp.linearCombination R (botBoundaryCell X R)

/-- Incoming bottom cross-boundary `∂^{(2)}_{k,l+1} : C_{k,l+1}(X; R) →ₗ[R] C_{k,l}(X; R)`. -/
def botIncBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (k l : ℤ) : CrossChain X R k (l + 1) →ₗ[R] CrossChain X R k l :=
  (castChain X R rfl (add_sub_cancel_right l 1)).toLinearMap.comp (botBoundary X R k (l + 1))

/-- Layer swap intertwines `botBoundary` on `X` with `topBoundary` on `X.swap`. -/
@[simp]
theorem swapChainEquiv_botBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) (x : CrossChain X R k l) :
    swapChainEquiv X R k (l - 1) (botBoundary X R k l x) =
      topBoundary X.swap R l k (swapChainEquiv X R k l x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a r =>
    simp [botBoundary, topBoundary, botBoundaryCell]

/-- Top cross-boundary of `Finsupp.single a r` is `r • topBoundaryCell X R a`. -/
@[simp]
theorem topBoundary_single [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (a : X.Cell k l) (r : R) :
    topBoundary X R k l (Finsupp.single a r) = r • topBoundaryCell X R a := by
  rw [topBoundary, Finsupp.linearCombination_single]

/-- Bottom cross-boundary of `Finsupp.single a r` is `r • botBoundaryCell X R a`. -/
@[simp]
theorem botBoundary_single [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (a : X.Cell k l) (r : R) :
    botBoundary X R k l (Finsupp.single a r) = r • botBoundaryCell X R a := by
  rw [botBoundary, Finsupp.linearCombination_single]

/-- For `k < 0`, `topBoundary X R k l = 0`. -/
@[simp]
theorem topBoundary_of_neg [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (hk : k < 0) : topBoundary X R k l = 0 := by
  have : IsEmpty (X.Cell (k - 1) l) := X.isEmpty_cell_of_le (Or.inr (Or.inl (by omega)))
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- For `l < 0`, `botBoundary X R k l = 0`. -/
@[simp]
theorem botBoundary_of_neg [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k l : ℤ} (hl : l < 0) : botBoundary X R k l = 0 := by
  have : IsEmpty (X.Cell k (l - 1)) := X.isEmpty_cell_of_le (Or.inr (Or.inr (by omega)))
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- At `(0, -1)`, `topBoundary X R 0 (-1) = 0` (`cross-hom.tex:136`). -/
@[simp]
theorem topBoundary_zero_neg_one [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] : topBoundary X R 0 (-1) = 0 := by
  have : IsEmpty (X.Cell ((0 : ℤ) - 1) (-1)) := X.isEmpty_cell_of_le (Or.inl ⟨by omega, rfl⟩)
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- At `(-1, 0)`, `botBoundary X R (-1) 0 = 0` (`cross-hom.tex:136`). -/
@[simp]
theorem botBoundary_neg_one_zero [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] : botBoundary X R (-1) 0 = 0 := by
  have : IsEmpty (X.Cell (-1) ((0 : ℤ) - 1)) := X.isEmpty_cell_of_le (Or.inl ⟨rfl, by omega⟩)
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- Explicit top cross-boundary of a `(0, l)`-cell with `0 ≤ l`. -/
@[simp]
theorem topBoundaryCell_zero_of_nonneg [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {l : ℤ} (hl : 0 ≤ l) (a : X.Cell 0 l) :
    topBoundaryCell X R a =
      Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
        (CrossBicomplex.Cell.botHoriz a hl)) (1 : R) := by
  dsimp only [topBoundaryCell]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hl)]
  rfl

/-- Explicit bottom cross-boundary of a `(k, 0)`-cell with `0 ≤ k`. -/
@[simp]
theorem botBoundaryCell_zero_of_nonneg [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k : ℤ} (hk : 0 ≤ k) (a : X.Cell k 0) :
    botBoundaryCell X R a =
      Finsupp.single (CrossBicomplex.Cell.cast rfl (by omega)
        (CrossBicomplex.Cell.topHoriz a hk)) (1 : R) := by
  dsimp only [botBoundaryCell]
  rw [topBoundaryCell_zero_of_nonneg X.swap R hk (CrossBicomplex.Cell.swap a),
    swapChainEquiv_symm_single]
  exact congrArg (fun c ↦ Finsupp.single c (1 : R)) (CrossBicomplex.Cell.ext rfl)

private theorem topBoundaryCell_succ_aux [LinearOrder V₁] {X : CrossBicomplex V₁ V₂}
    (R : Type*) [Ring R] {n m : ℕ} {l : ℤ} (hm : m = n)
    (hk1 : ((n + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ))
    (hk2 : (m : ℤ) = ((n + 1 : ℕ) : ℤ) - 1)
    (a : X.Cell ((n + 1 : ℕ) : ℤ) l) :
    (∑ i : Fin (m + 2), (-1 : R) ^ (i : ℕ) •
      Finsupp.single (CrossBicomplex.Cell.cast hk2 rfl
        (CrossBicomplex.Cell.topFace (CrossBicomplex.Cell.cast hk1 rfl a) i)) (1 : R)) =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) •
        Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
          (CrossBicomplex.Cell.topFace a i)) (1 : R) := by
  subst hm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg _ (congrArg (fun c ↦ Finsupp.single c (1 : R)) (CrossBicomplex.Cell.ext rfl))

/-- Explicit alternating sum formula for `topBoundaryCell` on an `(n + 1, l)`-cell. -/
@[simp]
theorem topBoundaryCell_succ [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {n : ℕ} {l : ℤ} (a : X.Cell ((n + 1 : ℕ) : ℤ) l) :
    topBoundaryCell X R a =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) •
        Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
          (CrossBicomplex.Cell.topFace a i)) (1 : R) := by
  dsimp only [topBoundaryCell]
  have hk : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  exact topBoundaryCell_succ_aux R (by omega) _ _ a

/-- Explicit alternating sum formula for `botBoundaryCell` on a `(k, m + 1)`-cell. -/
@[simp]
theorem botBoundaryCell_succ [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k : ℤ} {m : ℕ} (a : X.Cell k ((m + 1 : ℕ) : ℤ)) :
    botBoundaryCell X R a =
      ∑ j : Fin (m + 2), (-1 : R) ^ (j : ℕ) •
        Finsupp.single (CrossBicomplex.Cell.cast rfl (by omega)
          (CrossBicomplex.Cell.botFace a j)) (1 : R) := by
  dsimp only [botBoundaryCell]
  rw [topBoundaryCell_succ X.swap R (CrossBicomplex.Cell.swap a), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, swapChainEquiv_symm_single]
  exact congrArg _ (congrArg (fun c ↦ Finsupp.single c (1 : R)) (CrossBicomplex.Cell.ext rfl))

/-- Top cross-boundary vanishes on cells `b` that are not top crossfaces of `a`. -/
theorem topBoundaryCell_apply_eq_zero_of_not_mem [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k l : ℤ} (a : X.Cell k l) (b : X.Cell (k - 1) l)
    (hb : b ∉ CrossBicomplex.topFaces a) :
    topBoundaryCell X R a b = 0 := by
  by_cases hk1 : 1 ≤ k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [topBoundaryCell_succ, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : CrossBicomplex.Cell.cast (by omega) rfl
        (CrossBicomplex.Cell.topFace a i) ≠ b := fun h ↦
      hb (h ▸ ⟨rfl, Finset.erase_subset _ _⟩)
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
  · by_cases hk0 : k = 0
    · subst hk0
      by_cases hl : 0 ≤ l
      · rw [topBoundaryCell_zero_of_nonneg X R hl]
        have hne : CrossBicomplex.Cell.cast (by omega) rfl
            (CrossBicomplex.Cell.botHoriz a hl) ≠ b := fun h ↦
          hb (h ▸ ⟨rfl, Finset.empty_subset _⟩)
        exact Finsupp.single_eq_of_ne hne.symm
      · exfalso
        have := CrossBicomplex.Cell.neg_one_le_snd b
        have := CrossBicomplex.Cell.card_fst b
        rcases X.nonempty_of_mem b.2.1 with h1 | h2
        · have := Finset.card_pos.mpr h1; omega
        · have := Finset.card_pos.mpr h2; have := CrossBicomplex.Cell.card_snd b; omega
    · exfalso
      have := CrossBicomplex.Cell.card_fst b
      have := CrossBicomplex.Cell.card_fst a
      omega

/-- At `(n + 1, l)`, evaluating `topBoundaryCell X R a` at `a.topFace i` yields `(-1)^i`. -/
theorem topBoundaryCell_succ_apply_topFace [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {n : ℕ} {l : ℤ} (a : X.Cell ((n + 1 : ℕ) : ℤ) l)
    (i : Fin (n + 2)) :
    topBoundaryCell X R a
        (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a i)) =
      (-1 : R) ^ (i : ℕ) := by
  classical
  rw [topBoundaryCell_succ, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne ?_, smul_zero]
    rintro h
    exact hij (CrossBicomplex.Cell.topFace_injective a
      (CrossBicomplex.Cell.ext (congrArg (fun c ↦ c.1) h.symm)))
  · simp

/-- At `(k, m + 1)`, evaluating `botBoundaryCell X R a` at `a.botFace j` yields `(-1)^j`. -/
theorem botBoundaryCell_succ_apply_botFace [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k : ℤ} {m : ℕ} (a : X.Cell k ((m + 1 : ℕ) : ℤ))
    (j : Fin (m + 2)) :
    botBoundaryCell X R a
        (CrossBicomplex.Cell.cast rfl (by omega) (CrossBicomplex.Cell.botFace a j)) =
      (-1 : R) ^ (j : ℕ) := by
  classical
  rw [botBoundaryCell_succ, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne ?_, smul_zero]
    rintro h
    exact hij (CrossBicomplex.Cell.botFace_injective a
      (CrossBicomplex.Cell.ext (congrArg (fun c ↦ c.1) h.symm)))
  · simp

/-- Every top face `b ∈ topFaces a` has boundary coefficient `±1`. -/
theorem topBoundaryCell_apply_eq_one_or_neg_one [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k l : ℤ} (a : X.Cell k l) {b : X.Cell (k - 1) l}
    (hb : b ∈ CrossBicomplex.topFaces a) :
    topBoundaryCell X R a b = 1 ∨ topBoundaryCell X R a b = -1 := by
  have hk0 : 0 ≤ k := by have := CrossBicomplex.Cell.card_fst b; omega
  rcases eq_or_lt_of_le hk0 with hk | hkpos
  · subst hk
    have hl0 : 0 ≤ l := by
      rcases X.nonempty_of_mem b.2.1 with h1 | h2
      · have := Finset.card_pos.mpr h1; have := CrossBicomplex.Cell.card_fst b; omega
      · have := Finset.card_pos.mpr h2; have := CrossBicomplex.Cell.card_snd b; omega
    rw [topBoundaryCell_zero_of_nonneg X R hl0]
    have hbeq : b = CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.botHoriz a hl0) :=
      CrossBicomplex.Cell.ext
        (Prod.ext (Finset.card_eq_zero.mp (by have := CrossBicomplex.Cell.card_fst b; omega)) hb.1)
    rw [hbeq, Finsupp.single_eq_same]
    exact Or.inl rfl
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    let b' : X.Cell (n : ℤ) l := CrossBicomplex.Cell.cast (by omega) rfl b
    have hb' : CrossBicomplex.Cell.cast (by omega) rfl b' ∈ CrossBicomplex.topFaces a := hb
    obtain ⟨i, hi⟩ := CrossBicomplex.mem_topFaces_iff_exists_topFace.mp hb'
    have hbeq : b = CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a i) :=
      CrossBicomplex.Cell.ext (congrArg (fun c ↦ c.1) hi.symm)
    rw [hbeq, topBoundaryCell_succ_apply_topFace]
    rcases Nat.even_or_odd (i : ℕ) with he | ho
    · left; exact he.neg_one_pow
    · right; exact ho.neg_one_pow

/-- Every bottom face `b ∈ botFaces a` has boundary coefficient `±1`. -/
theorem botBoundaryCell_apply_eq_one_or_neg_one [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k l : ℤ} (a : X.Cell k l) {b : X.Cell k (l - 1)}
    (hb : b ∈ CrossBicomplex.botFaces a) :
    botBoundaryCell X R a b = 1 ∨ botBoundaryCell X R a b = -1 := by
  have h := topBoundaryCell_apply_eq_one_or_neg_one X.swap R (CrossBicomplex.Cell.swap a)
    (CrossBicomplex.mem_topFaces_swap_iff.mpr hb)
  simpa [botBoundaryCell] using h

private theorem topBoundaryCell_cast [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k k' l l' : ℤ} (hk : k = k') (hl : l = l') (a : X.Cell k l) :
    topBoundaryCell X R (CrossBicomplex.Cell.cast hk hl a) =
      castChain X R (by omega) hl (topBoundaryCell X R a) := by
  subst hk; subst hl; simp

private theorem topBoundary_castChain [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k k' l l' : ℤ} (hk : k = k') (hl : l = l')
    (x : CrossChain X R k l) :
    topBoundary X R k' l' (castChain X R hk hl x) =
      castChain X R (by omega) hl (topBoundary X R k l x) := by
  subst hk; subst hl; simp

private theorem botBoundary_castChain [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k k' l l' : ℤ} (hk : k = k') (hl : l = l')
    (x : CrossChain X R k l) :
    botBoundary X R k' l' (castChain X R hk hl x) =
      castChain X R hk (by omega) (botBoundary X R k l x) := by
  subst hk; subst hl; simp

/-- Top boundary squared vanishes: `∂^{(1)}_{k-1,l} ∘ ∂^{(1)}_{k,l} = 0` for all `k, l : ℤ`. -/
theorem topBoundary_comp_topBoundary [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) :
    (topBoundary X R (k - 1) l).comp (topBoundary X R k l) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.coe_comp, Function.comp_apply, map_add, LinearMap.zero_apply] at hx hy ⊢
    rw [hx, hy, add_zero]
  | single a r =>
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, topBoundary_single,
      map_smul]
    suffices h : topBoundary X R (k - 1) l (topBoundaryCell X R a) = 0 by rw [h, smul_zero]
    by_cases hk0 : k ≤ 0
    · have : IsEmpty (X.Cell ((k - 1) - 1) l) :=
        X.isEmpty_cell_of_le (Or.inr (Or.inl (by omega)))
      exact Subsingleton.elim _ _
    · by_cases hk1 : k = 1
      · subst hk1
        rw [topBoundaryCell_succ (n := 0) X R a, map_sum, Fin.sum_univ_two]
        by_cases hl : 0 ≤ l
        · simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
            map_neg, topBoundary_single]
          rw [topBoundaryCell_cast X R (by omega : ((0 : ℤ) = ((0 + 1 : ℕ) : ℤ) - 1)) rfl
              (CrossBicomplex.Cell.topFace a 0),
            topBoundaryCell_cast X R (by omega : ((0 : ℤ) = ((0 + 1 : ℕ) : ℤ) - 1)) rfl
              (CrossBicomplex.Cell.topFace a 1)]
          have h0 : topBoundaryCell X R (CrossBicomplex.Cell.topFace a 0) =
              topBoundaryCell X R (CrossBicomplex.Cell.topFace a 1) := by
            rw [topBoundaryCell_zero_of_nonneg X R hl, topBoundaryCell_zero_of_nonneg X R hl]
            exact congrArg (fun c ↦ Finsupp.single c (1 : R)) (CrossBicomplex.Cell.ext rfl)
          rw [h0, add_neg_cancel]
        · have : IsEmpty (X.Cell ((1 - 1 : ℤ) - 1) l) := ⟨fun b ↦ by
            have := CrossBicomplex.Cell.card_fst b; have := CrossBicomplex.Cell.card_snd b
            rcases X.nonempty_of_mem b.2.1 with h1 | h2
            · have := Finset.card_pos.mpr h1; omega
            · have := Finset.card_pos.mpr h2; omega⟩
          exact Subsingleton.elim _ _
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 2 : ℕ) : ℤ) := ⟨(k - 2).toNat, by omega⟩
        rw [topBoundaryCell_succ, map_sum]
        have hksub : ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) - 1 := by omega
        let F : Fin (n + 3) → Fin (n + 2) → CrossChain X R (((n + 2 : ℕ) : ℤ) - 1 - 1) l :=
          fun i j ↦ Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
            (CrossBicomplex.Cell.topFace (CrossBicomplex.Cell.topFace a i) j)) (1 : R)
        have hstep : ∀ i : Fin (n + 3),
            topBoundary X R (((n + 2 : ℕ) : ℤ) - 1) l
              ((-1 : R) ^ (i : ℕ) •
                Finsupp.single (CrossBicomplex.Cell.cast hksub rfl
                  (CrossBicomplex.Cell.topFace a i)) (1 : R)) =
            (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • F i j := by
          intro i
          rw [map_smul, topBoundary_single, one_smul, ← Int.cast_smul_eq_zsmul R,
            topBoundaryCell_cast X R hksub rfl (CrossBicomplex.Cell.topFace a i),
            topBoundaryCell_succ X R (CrossBicomplex.Cell.topFace a i), map_sum, Finset.smul_sum,
            Finset.smul_sum, Int.cast_pow, Int.cast_neg, Int.cast_one]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, castChain_single,
            ← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (j : ℕ)),
            Int.cast_pow, Int.cast_neg, Int.cast_one]
          exact congrArg _ (congrArg _ (congrArg (fun c ↦ Finsupp.single c (1 : R))
            (CrossBicomplex.Cell.ext rfl)))
        rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
        exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero F fun i j hij ↦
          congrArg (fun d ↦ Finsupp.single d (1 : R)) (by
            have hff := CrossBicomplex.Cell.topFace_topFace a i.castSucc j
            rw [Fin.succAbove_castSucc_of_le i j hij,
              Fin.predAbove_castSucc_of_le j i hij] at hff
            exact CrossBicomplex.Cell.ext hff.symm)

/-- Incoming boundary into `topBoundary` vanishes: `topBoundary ∘ topIncBoundary = 0`. -/
theorem topBoundary_comp_topIncBoundary [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) :
    (topBoundary X R k l).comp (topIncBoundary X R k l) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hc := congrArg (fun f ↦ f x) (topBoundary_comp_topBoundary X R (k + 1) l)
  dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, topIncBoundary,
    LinearEquiv.coe_coe] at hc ⊢
  rw [topBoundary_castChain]
  rw [hc, map_zero]

/-- Bottom boundary squared vanishes: `∂^{(2)}_{k,l-1} ∘ ∂^{(2)}_{k,l} = 0` for all `k, l : ℤ`. -/
theorem botBoundary_comp_botBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) :
    (botBoundary X R k (l - 1)).comp (botBoundary X R k l) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  apply (swapChainEquiv X R k ((l - 1) - 1)).injective
  rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, map_zero,
    swapChainEquiv_botBoundary, swapChainEquiv_botBoundary]
  exact congrArg (fun f ↦ f (swapChainEquiv X R k l x))
    (topBoundary_comp_topBoundary X.swap R l k)

/-- Incoming boundary into `botBoundary` vanishes: `botBoundary ∘ botIncBoundary = 0`. -/
theorem botBoundary_comp_botIncBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) :
    (botBoundary X R k l).comp (botIncBoundary X R k l) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hc := congrArg (fun f ↦ f x) (botBoundary_comp_botBoundary X R k (l + 1))
  dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, botIncBoundary,
    LinearEquiv.coe_coe] at hc ⊢
  rw [botBoundary_castChain]
  rw [hc, map_zero]

private theorem botBoundaryCell_cast [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {k k' l l' : ℤ} (hk : k = k') (hl : l = l') (a : X.Cell k l) :
    botBoundaryCell X R (CrossBicomplex.Cell.cast hk hl a) =
      castChain X R hk (by omega) (botBoundaryCell X R a) := by
  subst hk; subst hl; simp

/-- Top and bottom cross-boundaries commute: `∂^{(2)}_{k-1,l} ∘ ∂^{(1)}_{k,l} =
∂^{(1)}_{k,l-1} ∘ ∂^{(2)}_{k,l}` for all `k, l : ℤ`. -/
theorem botBoundary_comp_topBoundary [LinearOrder V₁] [LinearOrder V₂]
    (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] (k l : ℤ) :
    (botBoundary X R (k - 1) l).comp (topBoundary X R k l) =
      (topBoundary X R k (l - 1)).comp (botBoundary X R k l) := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.coe_comp, Function.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]
  | single a r =>
    simp only [LinearMap.coe_comp, Function.comp_apply, topBoundary_single, botBoundary_single,
      map_smul]
    congr 1
    by_cases hk : k < 0
    · have : IsEmpty (X.Cell (k - 1) (l - 1)) :=
        X.isEmpty_cell_of_le (Or.inr (Or.inl (by omega)))
      exact Subsingleton.elim _ _
    · by_cases hl : l < 0
      · have : IsEmpty (X.Cell (k - 1) (l - 1)) :=
          X.isEmpty_cell_of_le (Or.inr (Or.inr (by omega)))
        exact Subsingleton.elim _ _
      · by_cases hk0 : k = 0
        · subst hk0
          by_cases hl0 : l = 0
          · subst hl0
            have : IsEmpty (X.Cell ((0 : ℤ) - 1) ((0 : ℤ) - 1)) :=
              X.isEmpty_cell_of_le (Or.inl ⟨by omega, by omega⟩)
            exact Subsingleton.elim _ _
          · obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = ((m + 1 : ℕ) : ℤ) := ⟨(l - 1).toNat, by omega⟩
            rw [topBoundaryCell_zero_of_nonneg X R (by omega), botBoundaryCell_succ,
              botBoundary_single, one_smul, map_sum,
              botBoundaryCell_cast X R (by omega) rfl, botBoundaryCell_succ, map_sum]
            have hsum : ∀ j : Fin (m + 2),
                topBoundary X R 0 (((m + 1 : ℕ) : ℤ) - 1)
                  ((-1 : R) ^ (j : ℕ) • Finsupp.single (CrossBicomplex.Cell.cast rfl (by omega)
                    (CrossBicomplex.Cell.botFace a j)) (1 : R)) =
                (-1 : R) ^ (j : ℕ) • castChain X R (by omega) rfl
                  (Finsupp.single (CrossBicomplex.Cell.cast rfl (by omega)
                    (CrossBicomplex.Cell.botFace
                      (CrossBicomplex.Cell.botHoriz a (by omega)) j)) (1 : R)) := by
              intro j
              rw [map_smul, topBoundary_single, one_smul,
                topBoundaryCell_zero_of_nonneg X R (by omega), castChain_single]
              congr 1
            rw [Finset.sum_congr rfl fun j _ ↦ hsum j]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul]
        · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
          by_cases hl0 : l = 0
          · subst hl0
            rw [topBoundaryCell_succ, botBoundaryCell_zero_of_nonneg X R (by omega),
              topBoundary_single, one_smul, map_sum,
              topBoundaryCell_cast X R rfl (by omega), topBoundaryCell_succ, map_sum]
            have hsum : ∀ i : Fin (n + 2),
                botBoundary X R (((n + 1 : ℕ) : ℤ) - 1) 0
                  ((-1 : R) ^ (i : ℕ) • Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
                    (CrossBicomplex.Cell.topFace a i)) (1 : R)) =
                (-1 : R) ^ (i : ℕ) • castChain X R rfl (by omega)
                  (Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
                    (CrossBicomplex.Cell.topFace
                      (CrossBicomplex.Cell.topHoriz a (by omega)) i)) (1 : R)) := by
              intro i
              rw [map_smul, botBoundary_single, one_smul,
                botBoundaryCell_zero_of_nonneg X R (by omega), castChain_single]
              congr 1
            rw [Finset.sum_congr rfl fun i _ ↦ hsum i]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]
          · obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = ((m + 1 : ℕ) : ℤ) := ⟨(l - 1).toNat, by omega⟩
            rw [topBoundaryCell_succ, botBoundaryCell_succ, map_sum, map_sum]
            simp_rw [map_smul, botBoundary_single, topBoundary_single, one_smul]
            have hksub : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 := by omega
            have hlsub : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 := by omega
            have h1 : ∀ i : Fin (n + 2),
                (-1 : R) ^ (i : ℕ) • botBoundaryCell X R
                  (CrossBicomplex.Cell.cast hksub rfl (CrossBicomplex.Cell.topFace a i)) =
                ∑ j : Fin (m + 2), ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) •
                  (Finsupp.single (CrossBicomplex.Cell.cast hksub hlsub
                    (CrossBicomplex.Cell.botFace (CrossBicomplex.Cell.topFace a i) j)) (1 : R) :
                      CrossChain X R (((n + 1 : ℕ) : ℤ) - 1) (((m + 1 : ℕ) : ℤ) - 1)) := by
              intro i
              rw [botBoundaryCell_cast X R hksub rfl, botBoundaryCell_succ, map_sum,
                Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, castChain_single, smul_smul]
              exact congrArg _ (congrArg (fun c ↦ Finsupp.single c (1 : R))
                (CrossBicomplex.Cell.ext rfl))
            have h2 : ∀ j : Fin (m + 2),
                (-1 : R) ^ (j : ℕ) • topBoundaryCell X R
                  (CrossBicomplex.Cell.cast rfl hlsub (CrossBicomplex.Cell.botFace a j)) =
                ∑ i : Fin (n + 2), ((-1 : R) ^ (j : ℕ) * (-1 : R) ^ (i : ℕ)) •
                  (Finsupp.single (CrossBicomplex.Cell.cast hksub hlsub
                    (CrossBicomplex.Cell.topFace (CrossBicomplex.Cell.botFace a j) i)) (1 : R) :
                      CrossChain X R (((n + 1 : ℕ) : ℤ) - 1) (((m + 1 : ℕ) : ℤ) - 1)) := by
              intro j
              rw [topBoundaryCell_cast X R rfl hlsub, topBoundaryCell_succ, map_sum,
                Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, castChain_single, smul_smul]
              exact congrArg _ (congrArg (fun c ↦ Finsupp.single c (1 : R))
                (CrossBicomplex.Cell.ext rfl))
            rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_congr rfl fun j _ ↦ h2 j,
              Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← pow_add, add_comm (i : ℕ) (j : ℕ), pow_add]
            congr 2

/-- Bijection between `(n, -1)`-cells of `X` and `n`-cells of `X.topComplex`. -/
def cellTopEquiv (X : CrossBicomplex V₁ V₂) (n : ℕ) :
    X.Cell (n : ℤ) (-1) ≃ X.topComplex.RealizationCell n where
  toFun a :=
    have h0 : a.1.2 = ∅ := Finset.card_eq_zero.mp (by have := a.card_snd; omega)
    have h1 : a.1.1.card = n + 1 := by have := a.card_fst; omega
    ⟨⟨a.1.1, show (a.1.1, ∅) ∈ X by rw [← h0]; exact a.2.1⟩, h1⟩
  invFun c :=
    have hc : c.1.1.card = n + 1 := c.2
    ⟨(c.1.1, ∅), c.1.2, by simp [hc], by simp⟩
  left_inv a := CrossBicomplex.Cell.ext
    (Prod.ext rfl (Finset.card_eq_zero.mp (by have := a.card_snd; omega)).symm)
  right_inv _ := AbstractSimplicialComplex.RealizationCell.ext rfl

/-- Underlying finset of `cellTopEquiv X n a`. -/
@[simp, grind =]
theorem cellTopEquiv_val (X : CrossBicomplex V₁ V₂) (n : ℕ) (a : X.Cell (n : ℤ) (-1)) :
    (cellTopEquiv X n a).1.1 = a.1.1 :=
  rfl

/-- Bijection between `(-1, n)`-cells of `X` and `n`-cells of `X.botComplex`. -/
def cellBotEquiv (X : CrossBicomplex V₁ V₂) (n : ℕ) :
    X.Cell (-1) (n : ℤ) ≃ X.botComplex.RealizationCell n :=
  (CrossBicomplex.Cell.swapEquiv X (-1) (n : ℤ)).trans (cellTopEquiv X.swap n)

/-- Underlying finset of `cellBotEquiv X n a`. -/
@[simp, grind =]
theorem cellBotEquiv_val (X : CrossBicomplex V₁ V₂) (n : ℕ) (a : X.Cell (-1) (n : ℤ)) :
    (cellBotEquiv X n a).1.1 = a.1.2 :=
  rfl

/-- Linear isomorphism `C_{n,-1}(X; R) ≃ₗ[R] TauCeti.OrderedSimplicialChain X.topComplex R n`. -/
def topChainEquiv (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] (n : ℕ) :
    CrossChain X R (n : ℤ) (-1) ≃ₗ[R] TauCeti.OrderedSimplicialChain X.topComplex R n :=
  Finsupp.domLCongr (cellTopEquiv X n)

/-- Evaluation of `topChainEquiv` on a single basis chain. -/
@[simp]
theorem topChainEquiv_single (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] {n : ℕ}
    (a : X.Cell (n : ℤ) (-1)) (r : R) :
    topChainEquiv X R n (Finsupp.single a r) = Finsupp.single (cellTopEquiv X n a) r := by
  simp [topChainEquiv]

/-- Linear isomorphism `C_{-1,n}(X; R) ≃ₗ[R] TauCeti.OrderedSimplicialChain X.botComplex R n`. -/
def botChainEquiv (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] (n : ℕ) :
    CrossChain X R (-1) (n : ℤ) ≃ₗ[R] TauCeti.OrderedSimplicialChain X.botComplex R n :=
  Finsupp.domLCongr (cellBotEquiv X n)

/-- Evaluation of `botChainEquiv` on a single basis chain. -/
@[simp]
theorem botChainEquiv_single (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R] {n : ℕ}
    (a : X.Cell (-1) (n : ℤ)) (r : R) :
    botChainEquiv X R n (Finsupp.single a r) = Finsupp.single (cellBotEquiv X n a) r := by
  simp [botChainEquiv]

/-- `topChainEquiv` intertwines `∂^{(1)}_{n+1,-1}` with the ordered simplicial boundary of
`X.topComplex` (`cross-hom.tex:85–92`). -/
theorem topChainEquiv_topBoundary [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (n : ℕ) (x : CrossChain X R ((n + 1 : ℕ) : ℤ) (-1)) :
    topChainEquiv X R n (topIncBoundary X R (n : ℤ) (-1) x) =
      TauCeti.OrderedSimplicialChain.boundary R n (topChainEquiv X R (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a r =>
    dsimp only [topIncBoundary, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [topBoundary_single, map_smul, map_smul, topBoundaryCell_succ, map_sum, map_sum,
      topChainEquiv_single, TauCeti.OrderedSimplicialChain.boundary_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, castChain_single, topChainEquiv_single, smul_smul,
      ((Commute.neg_one_right r).pow_right (i : ℕ)).eq, ← smul_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 2
    apply AbstractSimplicialComplex.RealizationCell.ext
    have hc : a.1.1.card = n + 2 := by have := a.card_fst; omega
    have h1 : ⇑(cellTopEquiv X (n + 1) a).vertexEmbedding = a.1.1.orderEmbOfFin hc :=
      Finset.orderEmbOfFin_unique hc
        (fun j ↦ (cellTopEquiv_val X (n + 1) a) ▸
          AbstractSimplicialComplex.RealizationCell.vertexEmbedding_mem _ j)
        (AbstractSimplicialComplex.RealizationCell.strictMono_vertexEmbedding _)
    have h2 : ⇑(CrossBicomplex.Cell.topVertex a) = a.1.1.orderEmbOfFin hc :=
      Finset.orderEmbOfFin_unique hc (CrossBicomplex.Cell.topVertex_mem a)
        (CrossBicomplex.Cell.strictMono_topVertex a)
    have hve : (cellTopEquiv X (n + 1) a).vertexEmbedding i =
        CrossBicomplex.Cell.topVertex a i :=
      congrFun (h1.trans h2.symm) i
    rw [cellTopEquiv_val, AbstractSimplicialComplex.RealizationCell.face_val,
      cellTopEquiv_val X (n + 1) a, hve]
    simp

/-- `botChainEquiv` intertwines `∂^{(2)}_{-1,n+1}` with the ordered simplicial boundary of
`X.botComplex` (`cross-hom.tex:90–92`). -/
theorem botChainEquiv_botBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (n : ℕ) (x : CrossChain X R (-1) ((n + 1 : ℕ) : ℤ)) :
    botChainEquiv X R n (botIncBoundary X R (-1) (n : ℤ) x) =
      TauCeti.OrderedSimplicialChain.boundary R n (botChainEquiv X R (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a r =>
    have he : ∀ (m : ℕ) (c : X.Cell (-1) (m : ℤ)) (s : R),
        botChainEquiv X R m (Finsupp.single c s) =
          topChainEquiv X.swap R m (Finsupp.single (CrossBicomplex.Cell.swap c) s) := by
      intro m c s
      rw [botChainEquiv_single, topChainEquiv_single]
      rfl
    have he_lin : ∀ y : CrossChain X R (-1) (n : ℤ),
        botChainEquiv X R n y =
          topChainEquiv X.swap R n (swapChainEquiv X R (-1) (n : ℤ) y) := by
      intro y
      induction y using Finsupp.induction_linear with
      | zero => simp; rfl
      | add y₁ y₂ h1 h2 =>
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h1 h2
      | single c s =>
        rw [swapChainEquiv_single, he n c s]
    rw [he_lin, he (n + 1) a r, ← swapChainEquiv_single (X := X)]
    change (topChainEquiv X.swap R n) _ =
      TauCeti.OrderedSimplicialChain.boundary (K := X.swap.topComplex) R n _
    rw [← topChainEquiv_topBoundary X.swap R n]
    congr 1
    dsimp only [botIncBoundary, topIncBoundary, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    rw [swapChainEquiv_single, botBoundary_single, topBoundary_single, map_smul, map_smul,
      map_smul, botBoundaryCell_succ, topBoundaryCell_succ, map_sum, map_sum, map_sum,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, castChain_single, swapChainEquiv_single]
    exact congrArg _ (congrArg _ (congrArg (fun c ↦ Finsupp.single c (1 : R))
      (CrossBicomplex.Cell.ext rfl)))

/-- Explicit `(0, 0)` top boundary: `∂^{(1)}_{0,0}[v₁; v₂] = [v₂]`. -/
theorem topBoundary_zero_zero_single [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (a : X.Cell 0 0) {v₁ : V₁} {v₂ : V₂} (ha : a.1 = ({v₁}, {v₂})) :
    topBoundary X R 0 0 (Finsupp.single a 1) =
      Finsupp.single ((X.cellNegOneZeroEquiv).symm v₂) (1 : R) := by
  rw [topBoundary_single, one_smul, topBoundaryCell_zero_of_nonneg X R (le_refl 0)]
  congr 1
  apply CrossBicomplex.Cell.ext
  have h2 : a.1.2 = {v₂} := congrArg Prod.snd ha
  simp [h2]

/-- Explicit `(0, 0)` bottom boundary: `∂^{(2)}_{0,0}[v₁; v₂] = +[v₁]`. -/
theorem botBoundary_zero_zero_single [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (a : X.Cell 0 0) {v₁ : V₁} {v₂ : V₂} (ha : a.1 = ({v₁}, {v₂})) :
    botBoundary X R 0 0 (Finsupp.single a 1) =
      Finsupp.single ((X.cellZeroNegOneEquiv).symm v₁) (1 : R) := by
  rw [botBoundary_single, one_smul, botBoundaryCell_zero_of_nonneg X R (le_refl 0)]
  congr 1
  apply CrossBicomplex.Cell.ext
  have h1 : a.1.1 = {v₁} := congrArg Prod.fst ha
  simp [h1]

/-- Counterexample to `cross-hom.tex:100`: `∂^{(2)}_{0,0}[v₁; v₂] = +[v₁] ≠ -[v₁]` in
`C_{0,-1}(X; ℝ)`. -/
theorem botBoundary_zero_zero_ne_neg [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (a : X.Cell 0 0) {v₁ : V₁} {v₂ : V₂} (ha : a.1 = ({v₁}, {v₂})) :
    botBoundary X ℝ 0 0 (Finsupp.single a 1) ≠
      -Finsupp.single ((X.cellZeroNegOneEquiv).symm v₁) (1 : ℝ) := by
  rw [botBoundary_zero_zero_single X ℝ a ha]
  intro h
  have h0 := congrArg (fun f ↦ f ((X.cellZeroNegOneEquiv).symm v₁)) h
  simp only [Finsupp.single_eq_same, Finsupp.coe_neg, Pi.neg_apply] at h0
  linarith

end CrossChainComplex

end Papers.arxiv_2305_05860

end
