module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v2), https://arxiv.org/abs/2305.05860v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.CrossChains
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.FinCases

/-!
# Cross-Homology, Cross-Betti Vectors, and Simplicial Bridges

Top and bottom cross-homology `H^{(1)}_{k,l}(X; R)` and `H^{(2)}_{k,l}(X; R)`, cross-Betti
numbers, cross-Betti vectors and tables, horizontal simplicial homology at `-1`, and low-degree
combinatorial formulas.

## Main declarations

- `Papers.arxiv_2305_05860.TopCrossHomology`, `Papers.arxiv_2305_05860.BotCrossHomology`,
  `Papers.arxiv_2305_05860.topHomologyMk`, `Papers.arxiv_2305_05860.botHomologyMk`,
  `Papers.arxiv_2305_05860.swapCrossHomologyEquiv`.
- `Papers.arxiv_2305_05860.bettiTop`, `Papers.arxiv_2305_05860.bettiBot`,
  `Papers.arxiv_2305_05860.crossBettiVector`, `Papers.arxiv_2305_05860.crossBettiTable`,
  `Papers.arxiv_2305_05860.crossBettiTable_symm_of_isUndirected`.
- `Papers.arxiv_2305_05860.topCrossHomologyEquiv`,
  `Papers.arxiv_2305_05860.botCrossHomologyEquiv`,
  `Papers.arxiv_2305_05860.bettiTop_nat_neg_one`,
  `Papers.arxiv_2305_05860.bettiBot_neg_one_nat`,
  `Papers.arxiv_2305_05860.bettiTop_zero_neg_one`,
  `Papers.arxiv_2305_05860.bettiBot_neg_one_zero`,
  `Papers.arxiv_2305_05860.bettiBot_zero_neg_one`,
  `Papers.arxiv_2305_05860.bettiTop_neg_one_zero`,
  `Papers.arxiv_2305_05860.bettiBot_one_neg_one`,
  `Papers.arxiv_2305_05860.bettiTop_neg_one_one`.

## Source correspondence

- `cross-hom.tex`: `TopCrossHomology`, `BotCrossHomology`, `swapCrossHomologyEquiv`, `bettiTop`,
  `bettiBot`, `crossBettiVector`, `crossBettiTable`, simplicial bridges at `l = -1` / `k = -1`,
  and combinatorial formulas for `β_{0,-1}`, `β_{-1,0}`, `β_{1,-1}`, `β_{-1,1}`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Finset
namespace Papers.arxiv_2305_05860

/-! ### 1. Cross-homology modules, swap symmetry, and cross-Betti vectors -/

section CrossHomologyAndBetti
variable {V₁ V₂ : Type*}

/-- Every incoming top cross-boundary lies in the kernel of the outgoing top cross-boundary. -/
theorem range_topIncBoundary_le_ker_topBoundary [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) :
    LinearMap.range (topIncBoundary X R k l) ≤ LinearMap.ker (topBoundary X R k l) :=
  LinearMap.range_le_ker_iff.mpr (topBoundary_comp_topIncBoundary X R k l)
/-- Every incoming bottom cross-boundary lies in the kernel of the outgoing bottom boundary. -/
theorem range_botIncBoundary_le_ker_botBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) :
    LinearMap.range (botIncBoundary X R k l) ≤ LinearMap.ker (botBoundary X R k l) :=
  LinearMap.range_le_ker_iff.mpr (botBoundary_comp_botIncBoundary X R k l)

/-- Top `(k, l)`-cross-homology module `\ker ∂^{(1)}_{k,l} / \mathrm{im} ∂^{(1)}_{k+1,l}`. -/
abbrev TopCrossHomology (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] [LinearOrder V₁]
    (k l : ℤ) : Type _ :=
  LinearMap.ker (topBoundary X R k l) ⧸
    (LinearMap.range (topIncBoundary X R k l)).comap (LinearMap.ker (topBoundary X R k l)).subtype
/-- Bottom `(k, l)`-cross-homology module `\ker ∂^{(2)}_{k,l} / \mathrm{im} ∂^{(2)}_{k,l+1}`. -/
abbrev BotCrossHomology (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] [LinearOrder V₂]
    (k l : ℤ) : Type _ :=
  LinearMap.ker (botBoundary X R k l) ⧸
    (LinearMap.range (botIncBoundary X R k l)).comap (LinearMap.ker (botBoundary X R k l)).subtype
/-- Class of a top cross-cycle `z ∈ \ker ∂^{(1)}_{k,l}` in `TopCrossHomology X R k l`. -/
@[expose] def topHomologyMk (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] [LinearOrder V₁]
    {k l : ℤ} (z : CrossChain X R k l) (hz : z ∈ LinearMap.ker (topBoundary X R k l)) :
    TopCrossHomology X R k l := Submodule.Quotient.mk ⟨z, hz⟩
/-- Class of a bottom cross-cycle `z ∈ \ker ∂^{(2)}_{k,l}` in `BotCrossHomology X R k l`. -/
@[expose] def botHomologyMk (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] [LinearOrder V₂]
    {k l : ℤ} (z : CrossChain X R k l) (hz : z ∈ LinearMap.ker (botBoundary X R k l)) :
    BotCrossHomology X R k l := Submodule.Quotient.mk ⟨z, hz⟩

section HomologyMkAPI
variable (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] {k l : ℤ}
/-- Definitional equation for `topHomologyMk`. -/
theorem topHomologyMk_def [LinearOrder V₁] (z : CrossChain X R k l)
    (hz : z ∈ LinearMap.ker (topBoundary X R k l)) :
    topHomologyMk X R z hz = Submodule.Quotient.mk ⟨z, hz⟩ := rfl
/-- Definitional equation for `botHomologyMk`. -/
theorem botHomologyMk_def [LinearOrder V₂] (z : CrossChain X R k l)
    (hz : z ∈ LinearMap.ker (botBoundary X R k l)) :
    botHomologyMk X R z hz = Submodule.Quotient.mk ⟨z, hz⟩ := rfl
/-- The top homology class of the zero cycle is zero. -/
@[simp] theorem topHomologyMk_zero [LinearOrder V₁] :
    topHomologyMk X R (0 : CrossChain X R k l) (Submodule.zero_mem _) = 0 := rfl
/-- The bottom homology class of the zero cycle is zero. -/
@[simp] theorem botHomologyMk_zero [LinearOrder V₂] :
    botHomologyMk X R (0 : CrossChain X R k l) (Submodule.zero_mem _) = 0 := rfl
/-- `topHomologyMk` respects addition of cycles. -/
@[simp] theorem topHomologyMk_add [LinearOrder V₁] (z₁ z₂ : CrossChain X R k l)
    (hz₁ : z₁ ∈ LinearMap.ker (topBoundary X R k l))
    (hz₂ : z₂ ∈ LinearMap.ker (topBoundary X R k l)) :
    topHomologyMk X R (z₁ + z₂) (Submodule.add_mem _ hz₁ hz₂) =
      topHomologyMk X R z₁ hz₁ + topHomologyMk X R z₂ hz₂ := rfl
/-- `botHomologyMk` respects addition of cycles. -/
@[simp] theorem botHomologyMk_add [LinearOrder V₂] (z₁ z₂ : CrossChain X R k l)
    (hz₁ : z₁ ∈ LinearMap.ker (botBoundary X R k l))
    (hz₂ : z₂ ∈ LinearMap.ker (botBoundary X R k l)) :
    botHomologyMk X R (z₁ + z₂) (Submodule.add_mem _ hz₁ hz₂) =
      botHomologyMk X R z₁ hz₁ + botHomologyMk X R z₂ hz₂ := rfl
/-- `topHomologyMk` respects negation of cycles. -/
@[simp] theorem topHomologyMk_neg [LinearOrder V₁] (z : CrossChain X R k l)
    (hz : z ∈ LinearMap.ker (topBoundary X R k l)) :
    topHomologyMk X R (-z) (Submodule.neg_mem _ hz) = -topHomologyMk X R z hz := rfl
/-- `botHomologyMk` respects negation of cycles. -/
@[simp] theorem botHomologyMk_neg [LinearOrder V₂] (z : CrossChain X R k l)
    (hz : z ∈ LinearMap.ker (botBoundary X R k l)) :
    botHomologyMk X R (-z) (Submodule.neg_mem _ hz) = -botHomologyMk X R z hz := rfl
/-- `topHomologyMk` respects subtraction of cycles. -/
@[simp] theorem topHomologyMk_sub [LinearOrder V₁] (z₁ z₂ : CrossChain X R k l)
    (hz₁ : z₁ ∈ LinearMap.ker (topBoundary X R k l))
    (hz₂ : z₂ ∈ LinearMap.ker (topBoundary X R k l)) :
    topHomologyMk X R (z₁ - z₂) (Submodule.sub_mem _ hz₁ hz₂) =
      topHomologyMk X R z₁ hz₁ - topHomologyMk X R z₂ hz₂ := rfl
/-- `botHomologyMk` respects subtraction of cycles. -/
@[simp] theorem botHomologyMk_sub [LinearOrder V₂] (z₁ z₂ : CrossChain X R k l)
    (hz₁ : z₁ ∈ LinearMap.ker (botBoundary X R k l))
    (hz₂ : z₂ ∈ LinearMap.ker (botBoundary X R k l)) :
    botHomologyMk X R (z₁ - z₂) (Submodule.sub_mem _ hz₁ hz₂) =
      botHomologyMk X R z₁ hz₁ - botHomologyMk X R z₂ hz₂ := rfl
/-- `topHomologyMk` respects scalar multiplication of cycles. -/
@[simp] theorem topHomologyMk_smul [LinearOrder V₁] (r : R) (z : CrossChain X R k l)
    (hz : z ∈ LinearMap.ker (topBoundary X R k l)) :
    topHomologyMk X R (r • z) (Submodule.smul_mem _ r hz) = r • topHomologyMk X R z hz := rfl
/-- `botHomologyMk` respects scalar multiplication of cycles. -/
@[simp] theorem botHomologyMk_smul [LinearOrder V₂] (r : R) (z : CrossChain X R k l)
    (hz : z ∈ LinearMap.ker (botBoundary X R k l)) :
    botHomologyMk X R (r • z) (Submodule.smul_mem _ r hz) = r • botHomologyMk X R z hz := rfl
/-- A top cross-cycle represents zero iff it is a top boundary. -/
theorem topHomologyMk_eq_zero_iff [LinearOrder V₁] {z : CrossChain X R k l}
    (hz : z ∈ LinearMap.ker (topBoundary X R k l)) :
    topHomologyMk X R z hz = 0 ↔ z ∈ LinearMap.range (topIncBoundary X R k l) := by
  simp [topHomologyMk, Submodule.Quotient.mk_eq_zero]
/-- Two top cross-cycles are homologous iff their difference is a top boundary. -/
theorem topHomologyMk_eq_iff [LinearOrder V₁] {z₁ z₂ : CrossChain X R k l}
    (hz₁ : z₁ ∈ LinearMap.ker (topBoundary X R k l))
    (hz₂ : z₂ ∈ LinearMap.ker (topBoundary X R k l)) :
    topHomologyMk X R z₁ hz₁ = topHomologyMk X R z₂ hz₂ ↔
      z₁ - z₂ ∈ LinearMap.range (topIncBoundary X R k l) := by
  rw [← sub_eq_zero, ← topHomologyMk_sub, topHomologyMk_eq_zero_iff]
/-- Every element of `TopCrossHomology X R k l` is represented by a top cross-cycle. -/
theorem topHomologyMk_surjective [LinearOrder V₁] (c : TopCrossHomology X R k l) :
    ∃ (z : CrossChain X R k l) (hz : z ∈ LinearMap.ker (topBoundary X R k l)),
      c = topHomologyMk X R z hz := by
  rcases Submodule.Quotient.mk_surjective _ c with ⟨⟨z, hz⟩, rfl⟩; exact ⟨z, hz, rfl⟩
/-- A bottom cross-cycle represents zero iff it is a bottom boundary. -/
theorem botHomologyMk_eq_zero_iff [LinearOrder V₂] {z : CrossChain X R k l}
    (hz : z ∈ LinearMap.ker (botBoundary X R k l)) :
    botHomologyMk X R z hz = 0 ↔ z ∈ LinearMap.range (botIncBoundary X R k l) := by
  simp [botHomologyMk, Submodule.Quotient.mk_eq_zero]
/-- Two bottom cross-cycles are homologous iff their difference is a bottom boundary. -/
theorem botHomologyMk_eq_iff [LinearOrder V₂] {z₁ z₂ : CrossChain X R k l}
    (hz₁ : z₁ ∈ LinearMap.ker (botBoundary X R k l))
    (hz₂ : z₂ ∈ LinearMap.ker (botBoundary X R k l)) :
    botHomologyMk X R z₁ hz₁ = botHomologyMk X R z₂ hz₂ ↔
      z₁ - z₂ ∈ LinearMap.range (botIncBoundary X R k l) := by
  rw [← sub_eq_zero, ← botHomologyMk_sub, botHomologyMk_eq_zero_iff]
/-- Every element of `BotCrossHomology X R k l` is represented by a bottom cross-cycle. -/
theorem botHomologyMk_surjective [LinearOrder V₂] (c : BotCrossHomology X R k l) :
    ∃ (z : CrossChain X R k l) (hz : z ∈ LinearMap.ker (botBoundary X R k l)),
      c = botHomologyMk X R z hz := by
  rcases Submodule.Quotient.mk_surjective _ c with ⟨⟨z, hz⟩, rfl⟩; exact ⟨z, hz, rfl⟩
end HomologyMkAPI

private theorem swapChainEquiv_castChain (X : CrossBicomplex V₁ V₂) (R : Type*) [Semiring R]
    {k k' l l' : ℤ} (hk : k = k') (hl : l = l') (y : CrossChain X R k l) :
    swapChainEquiv X R k' l' (castChain X R hk hl y) =
      castChain X.swap R hl hk (swapChainEquiv X R k l y) := by subst hk; subst hl; simp
/-- Layer swap intertwines incoming bottom cross-boundaries with incoming top cross-boundaries. -/
@[simp] theorem swapChainEquiv_botIncBoundary [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (k l : ℤ) (x : CrossChain X R k (l + 1)) :
    swapChainEquiv X R k l (botIncBoundary X R k l x) =
      topIncBoundary X.swap R l k (swapChainEquiv X R k (l + 1) x) := by
  change swapChainEquiv X R k l
      (castChain X R rfl (add_sub_cancel_right l 1) (botBoundary X R k (l + 1) x)) =
    castChain X.swap R (add_sub_cancel_right l 1) rfl
      (topBoundary X.swap R (l + 1) k (swapChainEquiv X R k (l + 1) x))
  rw [swapChainEquiv_castChain, swapChainEquiv_botBoundary]

/-- Canonical `R`-linear isomorphism
`BotCrossHomology X R k l ≃ₗ[R] TopCrossHomology X.swap R l k`. -/
@[expose] def swapCrossHomologyEquiv (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    [LinearOrder V₂] (k l : ℤ) : BotCrossHomology X R k l ≃ₗ[R] TopCrossHomology X.swap R l k :=
  let hinv : ∀ y : CrossChain X.swap R l k, y ∈ LinearMap.ker (topBoundary X.swap R l k) →
      (swapChainEquiv X R k l).symm y ∈ LinearMap.ker (botBoundary X R k l) := fun y hy ↦
    LinearMap.mem_ker.mpr ((swapChainEquiv X R k (l - 1)).injective (by
      rw [swapChainEquiv_botBoundary, LinearEquiv.apply_symm_apply, map_zero]
      exact LinearMap.mem_ker.mp hy))
  let eK : LinearMap.ker (botBoundary X R k l) ≃ₗ[R] LinearMap.ker (topBoundary X.swap R l k) :=
    { toFun := fun z ↦ ⟨swapChainEquiv X R k l z.1, LinearMap.mem_ker.mpr (by
        rw [← swapChainEquiv_botBoundary, LinearMap.mem_ker.mp z.2, map_zero])⟩
      invFun := fun z ↦ ⟨(swapChainEquiv X R k l).symm z.1, hinv z.1 z.2⟩
      left_inv := fun z ↦ Subtype.ext ((swapChainEquiv X R k l).symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext ((swapChainEquiv X R k l).apply_symm_apply z.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  Submodule.Quotient.equiv _ _ eK (by
    ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, eK, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨⟨z, _⟩, ⟨w, hw⟩, hzy⟩ ↦ ⟨swapChainEquiv X R k (l + 1) w, by
        rw [← swapChainEquiv_botIncBoundary, hw]
        exact Subtype.ext_iff.mp hzy⟩,
      fun ⟨u, hu⟩ ↦ ⟨⟨(swapChainEquiv X R k l).symm y, hinv y hy⟩,
        ⟨(swapChainEquiv X R k (l + 1)).symm u, (swapChainEquiv X R k l).injective (by
          rw [swapChainEquiv_botIncBoundary, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, hu])⟩,
        Subtype.ext ((swapChainEquiv X R k l).apply_symm_apply y)⟩⟩)

/-- `swapCrossHomologyEquiv` maps `botHomologyMk` to `topHomologyMk` via `swapChainEquiv`. -/
@[simp] theorem swapCrossHomologyEquiv_botHomologyMk (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] [LinearOrder V₂] {k l : ℤ} (z : CrossChain X R k l)
    (hz : z ∈ LinearMap.ker (botBoundary X R k l)) :
    swapCrossHomologyEquiv X R k l (botHomologyMk X R z hz) =
      topHomologyMk X.swap R (swapChainEquiv X R k l z) (LinearMap.mem_ker.mpr (by
        rw [← swapChainEquiv_botBoundary, LinearMap.mem_ker.mp hz, map_zero])) := rfl

/-- Top `(k, l)`-cross-Betti number `\beta^{(1)}_{k,l}(X; \mathbb{F})`. -/
@[expose] def bettiTop (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] [LinearOrder V₁]
    (k l : ℤ) : ℕ := Module.finrank 𝔽 (TopCrossHomology X 𝔽 k l)
/-- Definitional equation for `bettiTop`. -/
theorem bettiTop_def (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] [LinearOrder V₁]
    (k l : ℤ) : bettiTop X 𝔽 k l = Module.finrank 𝔽 (TopCrossHomology X 𝔽 k l) := rfl
/-- Bottom `(k, l)`-cross-Betti number `\beta^{(2)}_{k,l}(X; \mathbb{F})`. -/
@[expose] def bettiBot (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] [LinearOrder V₂]
    (k l : ℤ) : ℕ := Module.finrank 𝔽 (BotCrossHomology X 𝔽 k l)
/-- Definitional equation for `bettiBot`. -/
theorem bettiBot_def (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] [LinearOrder V₂]
    (k l : ℤ) : bettiBot X 𝔽 k l = Module.finrank 𝔽 (BotCrossHomology X 𝔽 k l) := rfl
/-- Layer swap identifies `\beta^{(2)}_{k,l}(X)` with `\beta^{(1)}_{l,k}(X.\mathrm{swap})`. -/
theorem bettiBot_eq_bettiTop_swap (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽]
    [LinearOrder V₂] (k l : ℤ) : bettiBot X 𝔽 k l = bettiTop X.swap 𝔽 l k :=
  (swapCrossHomologyEquiv X 𝔽 k l).finrank_eq
/-- The `(k, l)`-cross-Betti vector `(\beta^{(1)}_{k,l}(X), \beta^{(2)}_{k,l}(X))`. -/
@[expose] def crossBettiVector (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽]
    [LinearOrder V₁] [LinearOrder V₂] (k l : ℤ) : ℕ × ℕ := (bettiTop X 𝔽 k l, bettiBot X 𝔽 k l)
/-- Definitional equation for `crossBettiVector`. -/
theorem crossBettiVector_def (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽]
    [LinearOrder V₁] [LinearOrder V₂] (k l : ℤ) :
    crossBettiVector X 𝔽 k l = (bettiTop X 𝔽 k l, bettiBot X 𝔽 k l) := rfl
/-- The `(k, l)`-cross-Betti table of a crossimplicial multicomplex `M`. -/
@[expose] def crossBettiTable {S : Set ℕ} (M : CrossMulticomplex S) (𝔽 : Type*) [DivisionRing 𝔽]
    [∀ s : S, LinearOrder (M.vertex s)] (k l : ℤ) {s t : S} (hst : s ≠ t) : ℕ × ℕ :=
  crossBettiVector (M.bicomplex hst) 𝔽 k l
/-- Definitional equation for `crossBettiTable`. -/
theorem crossBettiTable_def {S : Set ℕ} (M : CrossMulticomplex S) (𝔽 : Type*) [DivisionRing 𝔽]
    [∀ s : S, LinearOrder (M.vertex s)] (k l : ℤ) {s t : S} (hst : s ≠ t) :
    crossBettiTable M 𝔽 k l hst = crossBettiVector (M.bicomplex hst) 𝔽 k l := rfl
/-- Swapping indices and degrees on an undirected multicomplex swaps the cross-Betti vector. -/
theorem crossBettiTable_symm_of_isUndirected {S : Set ℕ} {M : CrossMulticomplex S}
    (hM : M.IsUndirected) (𝔽 : Type*) [DivisionRing 𝔽] [∀ s : S, LinearOrder (M.vertex s)]
    (k l : ℤ) {s t : S} (hst : s ≠ t) :
    crossBettiTable M 𝔽 l k hst.symm = (crossBettiTable M 𝔽 k l hst).swap := by
  simp only [crossBettiTable, crossBettiVector, hM hst, Prod.swap]
  exact Prod.ext (bettiBot_eq_bettiTop_swap (M.bicomplex hst) 𝔽 k l).symm
    (by rw [bettiBot_eq_bettiTop_swap, CrossBicomplex.swap_swap])
end CrossHomologyAndBetti

/-! ### 2. Simplicial homology bridges and low-degree combinatorial interpretations -/

section SimplicialAndCombinatorial
variable {V₁ V₂ : Type*}

private def kerTopQuotEquivOfKer {C D : Type*} (R : Type*) [Ring R]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    {K : Submodule R C} (hK : K = ⊤) (S : Submodule R C) (φ : C →ₗ[R] D)
    (hsurj : Function.Surjective φ) (hker : LinearMap.ker φ = S) :
    (K ⧸ S.comap K.subtype) ≃ₗ[R] D :=
  let eTop : K ≃ₗ[R] C :=
    { toFun := Subtype.val, invFun := fun z ↦ ⟨z, hK ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (Submodule.Quotient.equiv _ (LinearMap.ker φ) eTop (by
    ext z; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eTop,
      LinearMap.coe_mk, AddHom.coe_mk, hker]
    exact ⟨fun ⟨⟨_, _⟩, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨⟨z, hK ▸ Submodule.mem_top⟩, hz, rfl⟩⟩)).trans
    (φ.quotKerEquivOfSurjective hsurj)

/-- If a submodule `S` is contained in `ker (Finsupp.linearCombination R (single ∘ f))` and
contains `single a₁ 1 - single a₂ 1` whenever `f a₁ = f a₂`, then `S` equals that kernel. -/
theorem ker_linearCombination_single_eq_of_sub_mem {α β : Type*} (R : Type*) [Ring R]
    (f : α → β) (S : Submodule R (α →₀ R))
    (hS_le : S ≤ LinearMap.ker (Finsupp.linearCombination R fun a ↦ Finsupp.single (f a) (1 : R)))
    (hS_diff : ∀ a₁ a₂ : α, f a₁ = f a₂ →
      Finsupp.single a₁ (1 : R) - Finsupp.single a₂ (1 : R) ∈ S) :
    LinearMap.ker (Finsupp.linearCombination R fun a ↦ Finsupp.single (f a) (1 : R)) = S := by
  classical
  apply le_antisymm _ hS_le
  let φ : (α →₀ R) →ₗ[R] (β →₀ R) :=
    Finsupp.linearCombination R fun a ↦ Finsupp.single (f a) (1 : R)
  intro z hz; rw [LinearMap.mem_ker] at hz
  let rep (a : α) : α := (⟨a, rfl⟩ : ∃ x : α, f x = f a).choose
  have hrep_eq : ∀ a, f (rep a) = f a := fun a ↦ (⟨a, rfl⟩ : ∃ x : α, f x = f a).choose_spec
  have hrep_congr : ∀ a₁ a₂, f a₁ = f a₂ → rep a₁ = rep a₂ := fun a₁ a₂ h ↦ by
    dsimp only [rep]; simp_rw [h]
  have hdecomp : z = (∑ a ∈ z.support, z a • (Finsupp.single a 1 - Finsupp.single (rep a) 1)) +
      ∑ a ∈ z.support, z a • Finsupp.single (rep a) 1 := by
    conv_lhs => rw [← z.sum_single]
    simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib]; abel_nf
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hzero : (∑ a ∈ z.support, z a • Finsupp.single (rep a) (1 : R)) = 0 := by
    ext d; rw [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hd : ∃ a, d = rep a
    · obtain ⟨a₀, rfl⟩ := hd
      have hφ_apply : (φ z) (f a₀) = ∑ a ∈ z.support, if f a = f a₀ then z a else 0 := by
        conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, map_sum, φ, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [show Finsupp.single a (z a) = z a • Finsupp.single a 1 by simp, map_smul,
          Finsupp.linearCombination_single, Finsupp.smul_apply, one_smul, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hz0 : (φ z) (f a₀) = 0 := by rw [hz, Finsupp.coe_zero, Pi.zero_apply]
      rw [hφ_apply] at hz0; rw [← hz0]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hrep_eq a).symm.trans (h1 ▸ hrep_eq a₀)) h2
      · exact absurd (hrep_congr a a₀ h2) h1
      · rfl
    · exact Finset.sum_eq_zero fun a _ ↦ by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h ↦ hd ⟨a, h⟩), smul_zero]
  rw [hdecomp, hzero, add_zero]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hS_diff a (rep a) (hrep_eq a).symm)

private theorem topChainEquiv_mem_ker_iff [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (n : ℕ) (z : CrossChain X R (n : ℤ) (-1)) :
    topChainEquiv X R n z ∈ LinearMap.ker (X.topComplex.orderedOutBoundary R n) ↔
      z ∈ LinearMap.ker (topBoundary X R (n : ℤ) (-1)) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [LinearMap.mem_ker, LinearMap.mem_ker, AbstractSimplicialComplex.orderedOutBoundary_succ]
    change TauCeti.OrderedSimplicialChain.boundary R m (topChainEquiv X R (m + 1) z) = 0 ↔ _
    rw [← topChainEquiv_topBoundary X R m]
    change topChainEquiv X R m
      (castChain X R (add_sub_cancel_right (m : ℤ) 1) rfl
        (topBoundary X R ((m + 1 : ℕ) : ℤ) (-1) z)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- Canonical `R`-linear isomorphism identifying `TopCrossHomology X R n (-1)` with
`X.topComplex.SimplicialHomology R n`. -/
def topCrossHomologyEquiv [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (n : ℕ) : TopCrossHomology X R (n : ℤ) (-1) ≃ₗ[R] X.topComplex.SimplicialHomology R n :=
  let eK : LinearMap.ker (topBoundary X R (n : ℤ) (-1)) ≃ₗ[R]
      LinearMap.ker (X.topComplex.orderedOutBoundary R n) :=
    { toFun := fun z ↦ ⟨topChainEquiv X R n z.1, (topChainEquiv_mem_ker_iff X R n z.1).mpr z.2⟩
      invFun := fun z ↦ ⟨(topChainEquiv X R n).symm z.1,
        (topChainEquiv_mem_ker_iff X R n _).mp (by rw [LinearEquiv.apply_symm_apply]; exact z.2)⟩
      left_inv := fun z ↦ Subtype.ext ((topChainEquiv X R n).symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext ((topChainEquiv X R n).apply_symm_apply z.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  Submodule.Quotient.equiv _ _ eK (by
    ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, eK, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨⟨z, _⟩, ⟨w, hw⟩, hzy⟩ ↦ ⟨topChainEquiv X R (n + 1) w, by
        rw [← topChainEquiv_topBoundary X R n w, hw]
        exact Subtype.ext_iff.mp hzy⟩,
      fun ⟨u, hu⟩ ↦ ⟨⟨(topChainEquiv X R n).symm y, (topChainEquiv_mem_ker_iff X R n _).mp
          (by rw [LinearEquiv.apply_symm_apply]; exact hy)⟩,
        ⟨(topChainEquiv X R (n + 1)).symm u, (topChainEquiv X R n).injective (by
          rw [topChainEquiv_topBoundary, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, hu])⟩,
        Subtype.ext ((topChainEquiv X R n).apply_symm_apply y)⟩⟩)

/-- Canonical `R`-linear isomorphism identifying `BotCrossHomology X R (-1) n` with
`X.botComplex.SimplicialHomology R n`. -/
def botCrossHomologyEquiv [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (n : ℕ) : BotCrossHomology X R (-1) (n : ℤ) ≃ₗ[R] X.botComplex.SimplicialHomology R n :=
  (swapCrossHomologyEquiv X R (-1) (n : ℤ)).trans (topCrossHomologyEquiv X.swap R n)
/-- Top cross-Betti numbers at `l = -1` match the simplicial Betti numbers of `X.topComplex`. -/
theorem bettiTop_nat_neg_one [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (𝔽 : Type*)
    [DivisionRing 𝔽] (n : ℕ) : bettiTop X 𝔽 (n : ℤ) (-1) = X.topComplex.bettiNumber 𝔽 n :=
  (topCrossHomologyEquiv X 𝔽 n).finrank_eq
/-- Bottom cross-Betti numbers at `k = -1` match the simplicial Betti numbers of `X.botComplex`. -/
theorem bettiBot_neg_one_nat [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (𝔽 : Type*)
    [DivisionRing 𝔽] (n : ℕ) : bettiBot X 𝔽 (-1) (n : ℤ) = X.botComplex.bettiNumber 𝔽 n :=
  (botCrossHomologyEquiv X 𝔽 n).finrank_eq
/-- `\beta^{(1)}_{1,-1}(X)` equals the first Betti number `\beta_1(X_{\bullet,-1})`. -/
theorem bettiTop_one_neg_one [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (𝔽 : Type*)
    [DivisionRing 𝔽] : bettiTop X 𝔽 1 (-1) = X.topComplex.bettiNumber 𝔽 1 :=
  bettiTop_nat_neg_one X 𝔽 1
/-- `\beta^{(2)}_{-1,1}(X)` equals the first Betti number `\beta_1(X_{-1,\bullet})`. -/
theorem bettiBot_neg_one_one [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (𝔽 : Type*)
    [DivisionRing 𝔽] : bettiBot X 𝔽 (-1) 1 = X.botComplex.bettiNumber 𝔽 1 :=
  bettiBot_neg_one_nat X 𝔽 1

private theorem lt_vertex_sub_mem_range {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] {u v : ι} (huv : u < v)
    (hmem : ({u, v} : Finset ι) ∈ K) :
    Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v) (1 : R) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) (1 : R) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) := by
  have hlt' : ∀ a ∈ (AbstractSimplicialComplex.RealizationCell.vertex K u).1.1, a < v :=
    fun a ha ↦ (Finset.mem_singleton.mp (by simpa using ha)) ▸ huv
  have hmem' : insert v (AbstractSimplicialComplex.RealizationCell.vertex K u).1.1 ∈ K := by
    simpa [Finset.pair_comm] using hmem
  let e := (AbstractSimplicialComplex.RealizationCell.vertex K u).cone v hlt' hmem'
  refine ⟨Finsupp.single e 1, ?_⟩
  have hf1 : e.face 1 = AbstractSimplicialComplex.RealizationCell.vertex K u :=
    AbstractSimplicialComplex.RealizationCell.face_cone_last _ v hlt' hmem'
  rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
    AbstractSimplicialComplex.RealizationCell.face_cone_zero, hf1]; simp [sub_eq_add_neg]

private theorem walk_vertex_sub_mem_range {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] {u w : ι}
    (p : K.oneSkeleton.Walk u w) :
    Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K w) (1 : R) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) (1 : R) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) := by
  induction p with
  | nil => simp
  | @cons u x w hadj _ ih =>
    have hadj' : u ≠ x ∧ ({u, x} : Finset ι) ∈ K := K.oneSkeleton_adj.mp hadj
    have hstep : Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K x) (1 : R) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) (1 : R) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) := by
      rcases lt_trichotomy u x with hlt | heq | hgt
      · exact lt_vertex_sub_mem_range K R hlt hadj'.2
      · exact absurd heq hadj'.1
      · simpa using Submodule.neg_mem _
          (lt_vertex_sub_mem_range K R hgt (Finset.pair_comm x u ▸ hadj'.2))
    convert Submodule.add_mem _ ih hstep using 1; abel

private def simplicialHomologyZeroEquiv {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] :
    K.SimplicialHomology R 0 ≃ₗ[R] (K.oneSkeleton.ConnectedComponent →₀ R) := by
  let comp (c : K.RealizationCell 0) : K.oneSkeleton.ConnectedComponent :=
    K.oneSkeleton.connectedComponentMk (c.vertexEmbedding 0)
  let φ : TauCeti.OrderedSimplicialChain K R 0 →ₗ[R] (K.oneSkeleton.ConnectedComponent →₀ R) :=
    Finsupp.linearCombination R fun c ↦ Finsupp.single (comp c) (1 : R)
  have hsurj : Function.Surjective φ := fun y ↦ by
    refine ⟨∑ C ∈ y.support, y C •
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K C.exists_rep.choose) 1, ?_⟩
    rw [map_sum]
    calc ∑ C ∈ y.support, φ (y C • Finsupp.single _ 1)
        = ∑ C ∈ y.support, Finsupp.single C (y C) := Finset.sum_congr rfl fun C _ ↦ by
          rw [map_smul, Finsupp.linearCombination_single]
          have hc : comp (AbstractSimplicialComplex.RealizationCell.vertex K
              C.exists_rep.choose) = C := by
            dsimp only [comp]; rw [AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex]
            exact C.exists_rep.choose_spec
          simp [hc, Finsupp.smul_single]
      _ = y := y.sum_single
  have hle : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) ≤
      LinearMap.ker φ := by
    rw [LinearMap.range_le_ker_iff]; refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum, Fin.sum_univ_two, Fin.val_zero,
      pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul, map_neg]
    simp only [φ, Finsupp.linearCombination_single]
    have hadj : K.oneSkeleton.Adj (c.vertexEmbedding 0) (c.vertexEmbedding 1) := by
      rw [K.oneSkeleton_adj]
      refine ⟨(c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne, ?_⟩
      have hc : {c.vertexEmbedding 0, c.vertexEmbedding 1} = c.1.1 := by
        rw [← c.image_vertexEmbedding]; ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩),
          fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm]⟩
      exact hc ▸ c.1.2
    have hcomp : comp (c.face 0) = comp (c.face 1) := by
      dsimp only [comp]
      rw [show (c.face 0).vertexEmbedding 0 = c.vertexEmbedding 1 by simp,
        show (c.face 1).vertexEmbedding 0 = c.vertexEmbedding 0 by simp]
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    rw [hcomp, add_neg_cancel]
  have hker := ker_linearCombination_single_eq_of_sub_mem R comp _ hle fun c₁ c₂ heq ↦ by
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
    have h1 := walk_vertex_sub_mem_range K R p
    rw [← c₁.eq_vertex, ← c₂.eq_vertex] at h1; simpa using Submodule.neg_mem _ h1
  exact kerTopQuotEquivOfKer R (by ext x; simp) _ φ hsurj hker

/-- `TopCrossHomology X R 0 (-1)` is isomorphic to the free module on components of `X.topGraph`. -/
def topCrossHomology_zero_neg_one_equiv [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] : TopCrossHomology X R 0 (-1) ≃ₗ[R] (X.topGraph.ConnectedComponent →₀ R) :=
  (topCrossHomologyEquiv X R 0).trans (simplicialHomologyZeroEquiv X.topComplex R)
/-- `\beta^{(1)}_{0,-1}(X)` equals the number of connected components of `X.topGraph`. -/
theorem bettiTop_zero_neg_one [LinearOrder V₁] [Finite V₁] (X : CrossBicomplex V₁ V₂)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiTop X 𝔽 0 (-1) = Nat.card X.topGraph.ConnectedComponent := by
  let _ := Fintype.ofFinite X.topGraph.ConnectedComponent
  rw [bettiTop_def, (topCrossHomology_zero_neg_one_equiv X 𝔽).finrank_eq,
    Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
/-- `BotCrossHomology X R (-1) 0` is isomorphic to the free module on components of `X.botGraph`. -/
def botCrossHomology_neg_one_zero_equiv [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] : BotCrossHomology X R (-1) 0 ≃ₗ[R] (X.botGraph.ConnectedComponent →₀ R) :=
  (swapCrossHomologyEquiv X R (-1) 0).trans (topCrossHomology_zero_neg_one_equiv X.swap R)
/-- `\beta^{(2)}_{-1,0}(X)` equals the number of connected components of `X.botGraph`. -/
theorem bettiBot_neg_one_zero [LinearOrder V₂] [Finite V₂] (X : CrossBicomplex V₁ V₂)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiBot X 𝔽 (-1) 0 = Nat.card X.botGraph.ConnectedComponent := by
  let _ := Fintype.ofFinite X.botGraph.ConnectedComponent
  rw [bettiBot_def, (botCrossHomology_neg_one_zero_equiv X 𝔽).finrank_eq,
    Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

private theorem botIncBoundary_nat_neg_one_single [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (n : ℕ) (c : X.Cell (n : ℤ) ((-1 : ℤ) + 1)) :
    botIncBoundary X R (n : ℤ) (-1) (Finsupp.single c 1) =
      Finsupp.single (CrossBicomplex.Cell.cast rfl (by omega : ((0 : ℤ) - 1 = (-1 : ℤ) + 1 - 1))
        (CrossBicomplex.Cell.topHoriz c (by omega))) (1 : R) := by
  let c0 : X.Cell (n : ℤ) 0 := c
  change (castChain X R rfl (add_sub_cancel_right (-1 : ℤ) 1))
    (botBoundary X R (n : ℤ) ((-1 : ℤ) + 1) (Finsupp.single c 1)) = _
  rw [botBoundary_single, one_smul]
  change (castChain X R rfl (add_sub_cancel_right (-1 : ℤ) 1)) (botBoundaryCell X R c0) = _
  rw [botBoundaryCell_zero_of_nonneg X R (by omega : (0 : ℤ) ≤ (n : ℤ)) c0, castChain_single]
  exact congrArg (fun d ↦ Finsupp.single d (1 : R)) (CrossBicomplex.Cell.ext rfl)

private def botCrossHomology_nat_neg_one_equiv [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] (n : ℕ) :
    BotCrossHomology X R (n : ℤ) (-1) ≃ₗ[R]
      ({e : X.Cell (n : ℤ) (-1) // ∀ v₂ : V₂, (e.1.1, {v₂}) ∉ X} →₀ R) := by
  classical
  let P (e : X.Cell (n : ℤ) (-1)) : Prop := ∀ v₂ : V₂, (e.1.1, {v₂}) ∉ X
  let π : CrossChain X R (n : ℤ) (-1) →ₗ[R] ({e : X.Cell (n : ℤ) (-1) // P e} →₀ R) :=
    Finsupp.linearCombination R fun e ↦ if he : P e then Finsupp.single ⟨e, he⟩ 1 else 0
  have hπ_apply : ∀ z (u : {e : X.Cell (n : ℤ) (-1) // P e}), π z u = z u.1 := fun z u ↦ by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single e r =>
      rw [show Finsupp.single e r = r • Finsupp.single e 1 by simp, map_smul,
        Finsupp.linearCombination_single]
      split_ifs with he
      · simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (congrArg Subtype.val h1) h2
        · exact absurd (Subtype.ext h2) h1
        · rfl
      · have hne : u.1 ≠ e := fun h1 ↦ he (h1 ▸ u.2)
        simp [hne]
  have hsurj : Function.Surjective π := fun y ↦ ⟨Finsupp.lmapDomain R R Subtype.val y, by
    ext u; rw [hπ_apply]; simp [Finsupp.lmapDomain_apply, Subtype.val_injective]⟩
  have hker : LinearMap.ker π = LinearMap.range (botIncBoundary X R (n : ℤ) (-1)) := by
    apply le_antisymm
    · intro z hz; rw [LinearMap.mem_ker] at hz
      have hex : ∀ e ∈ z.support, ∃ v₂ : V₂, (e.1.1, {v₂}) ∈ X := fun e he ↦ by
        by_contra hno; push Not at hno
        have hu : (π z) ⟨e, hno⟩ = 0 := by rw [hz, Finsupp.coe_zero, Pi.zero_apply]
        rw [hπ_apply] at hu; exact (Finsupp.mem_support_iff.mp he) hu
      refine ⟨∑ e ∈ z.support, if he : e ∈ z.support then z e • Finsupp.single
          (⟨(e.1.1, {(hex e he).choose}), (hex e he).choose_spec, e.2.2.1, by simp⟩ :
            X.Cell (n : ℤ) ((-1 : ℤ) + 1)) 1 else 0, ?_⟩
      rw [map_sum]; conv_rhs => rw [← z.sum_single]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true he), map_smul, botIncBoundary_nat_neg_one_single,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1; exact CrossBicomplex.Cell.ext (Prod.ext rfl
        (Finset.card_eq_zero.mp (by have := e.card_snd; omega)).symm)
    · rw [LinearMap.range_le_ker_iff]; refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      ext ⟨e, he⟩; simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
      rw [hπ_apply, botIncBoundary_nat_neg_one_single, Finsupp.single_apply]
      split_ifs with hce
      · exfalso; let c0 : X.Cell (n : ℤ) 0 := CrossBicomplex.Cell.cast rfl (by omega) c
        obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp (by have := c0.card_snd; omega : c0.1.2.card = 1)
        have hc0e : c0.1.1 = e.1.1 := by simpa [c0] using congrArg (fun d ↦ d.1.1) hce
        exact he v₂ (hc0e ▸ hv₂ ▸ c0.2.1)
      · rfl
  exact kerTopQuotEquivOfKer R
    (by rw [botBoundary_of_neg X R (by omega : (-1 : ℤ) < 0), LinearMap.ker_zero])
    _ π hsurj hker

private theorem finrank_finsupp_eq_ncard {α M : Type*} (𝔽 : Type*) [DivisionRing 𝔽]
    [AddCommGroup M] [Module 𝔽 M] (s : Set α) [Finite s]
    (e : M ≃ₗ[𝔽] ({x : α // x ∈ s} →₀ 𝔽)) : Module.finrank 𝔽 M = s.ncard := by
  let _ := Fintype.ofFinite s
  rw [e.finrank_eq, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- `BotCrossHomology X R 0 (-1)` is isomorphic to the free module on isolated top vertices. -/
def botCrossHomology_zero_neg_one_equiv [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] :
    BotCrossHomology X R 0 (-1) ≃ₗ[R] ({v₁ : V₁ // ∀ v₂ : V₂, ({v₁}, {v₂}) ∉ X} →₀ R) :=
  let e : {e : X.Cell (0 : ℤ) (-1) // ∀ v₂ : V₂, (e.1.1, {v₂}) ∉ X} ≃
      {v₁ : V₁ // ∀ v₂ : V₂, ({v₁}, {v₂}) ∉ X} :=
    { toFun := fun e ↦ ⟨X.cellZeroNegOneEquiv e.1, fun v₂ h ↦ e.2 v₂
        ((congrArg Prod.fst ((X.cellZeroNegOneEquiv_apply_eq_iff (a := e.1)).mp rfl)) ▸ h)⟩
      invFun := fun v ↦ ⟨(X.cellZeroNegOneEquiv).symm v.1, fun v₂ h ↦ by simpa using v.2 v₂ h⟩
      left_inv := fun e ↦ Subtype.ext ((X.cellZeroNegOneEquiv).symm_apply_apply e.1)
      right_inv := fun v ↦ Subtype.ext ((X.cellZeroNegOneEquiv).apply_symm_apply v.1) }
  (botCrossHomology_nat_neg_one_equiv X R 0).trans (Finsupp.domLCongr e)
/-- `\beta^{(2)}_{0,-1}(X)` counts nodes `v₁ ∈ V₁` with no interconnections to `V₂`. -/
theorem bettiBot_zero_neg_one [LinearOrder V₂] [Finite V₁] (X : CrossBicomplex V₁ V₂)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiBot X 𝔽 0 (-1) = Set.ncard {v₁ : V₁ | ∀ v₂ : V₂, ({v₁}, {v₂}) ∉ X} :=
  finrank_finsupp_eq_ncard 𝔽 _ (botCrossHomology_zero_neg_one_equiv X 𝔽)
/-- `TopCrossHomology X R (-1) 0` is isomorphic to the free module on isolated bottom vertices. -/
def topCrossHomology_neg_one_zero_equiv [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] :
    TopCrossHomology X R (-1) 0 ≃ₗ[R] ({v₂ : V₂ // ∀ v₁ : V₁, ({v₁}, {v₂}) ∉ X} →₀ R) :=
  (swapCrossHomologyEquiv X.swap R 0 (-1)).symm.trans
    ((botCrossHomology_zero_neg_one_equiv X.swap R).trans
      (Finsupp.domLCongr (Equiv.subtypeEquivRight (by simp))))
/-- `\beta^{(1)}_{-1,0}(X)` counts nodes `v₂ ∈ V₂` with no interconnections to `V₁`. -/
theorem bettiTop_neg_one_zero [LinearOrder V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiTop X 𝔽 (-1) 0 = Set.ncard {v₂ : V₂ | ∀ v₁ : V₁, ({v₁}, {v₂}) ∉ X} :=
  finrank_finsupp_eq_ncard 𝔽 _ (topCrossHomology_neg_one_zero_equiv X 𝔽)
/-- `BotCrossHomology X R 1 (-1)` is isomorphic to the free module on top edges not forming a
cross-triangle with any `v₂ ∈ V₂`. -/
def botCrossHomology_one_neg_one_equiv [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] :
    BotCrossHomology X R 1 (-1) ≃ₗ[R] ({e : X.Cell 1 (-1) // ∀ v₂ : V₂, (e.1.1, {v₂}) ∉ X} →₀ R) :=
  botCrossHomology_nat_neg_one_equiv X R 1
/-- `\beta^{(2)}_{1,-1}(X)` counts top horizontal edges not forming cross-triangles with `V₂`. -/
theorem bettiBot_one_neg_one [LinearOrder V₂] [Finite V₁] (X : CrossBicomplex V₁ V₂)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiBot X 𝔽 1 (-1) = Set.ncard {e : X.Cell 1 (-1) | ∀ v₂ : V₂, (e.1.1, {v₂}) ∉ X} := by
  have hfin : Finite (X.Cell 1 (-1)) :=
    Finite.of_injective (fun e : X.Cell 1 (-1) ↦ e.1.1) fun a b hab ↦ CrossBicomplex.Cell.ext
      (Prod.ext hab ((Finset.card_eq_zero.mp (by have := a.card_snd; omega)).trans
        (Finset.card_eq_zero.mp (by have := b.card_snd; omega)).symm))
  exact finrank_finsupp_eq_ncard 𝔽 _ (botCrossHomology_one_neg_one_equiv X 𝔽)
/-- `TopCrossHomology X R (-1) 1` is isomorphic to the free module on bottom edges not forming a
cross-triangle with any `v₁ ∈ V₁`. -/
def topCrossHomology_neg_one_one_equiv [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] :
    TopCrossHomology X R (-1) 1 ≃ₗ[R]
      ({e : X.Cell (-1) 1 // ∀ v₁ : V₁, ({v₁}, e.1.2) ∉ X} →₀ R) :=
  (swapCrossHomologyEquiv X.swap R 1 (-1)).symm.trans
    ((botCrossHomology_one_neg_one_equiv X.swap R).trans
      (Finsupp.domLCongr (Equiv.subtypeEquiv (CrossBicomplex.Cell.swapEquiv X (-1) 1).symm
        (fun e ↦
          ⟨fun h v₁ hm ↦ h v₁ (by rw [CrossBicomplex.Cell.swapEquiv_symm_val] at hm; exact hm),
          fun h v₁ hm ↦ h v₁ (by rw [CrossBicomplex.Cell.swapEquiv_symm_val]; exact hm)⟩))))
/-- `\beta^{(1)}_{-1,1}(X)` counts bottom horizontal edges not forming cross-triangles with `V₁`. -/
theorem bettiTop_neg_one_one [LinearOrder V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiTop X 𝔽 (-1) 1 = Set.ncard {e : X.Cell (-1) 1 | ∀ v₁ : V₁, ({v₁}, e.1.2) ∉ X} := by
  have hfin : Finite (X.Cell (-1) 1) :=
    Finite.of_injective (fun e : X.Cell (-1) 1 ↦ e.1.2) fun a b hab ↦ CrossBicomplex.Cell.ext
      (Prod.ext ((Finset.card_eq_zero.mp (by have := a.card_fst; omega)).trans
        (Finset.card_eq_zero.mp (by have := b.card_fst; omega)).symm) hab)
  exact finrank_finsupp_eq_ncard 𝔽 _ (topCrossHomology_neg_one_one_equiv X 𝔽)
end SimplicialAndCombinatorial
end Papers.arxiv_2305_05860
end
end
