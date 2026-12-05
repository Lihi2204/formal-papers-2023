module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Int
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
public import TauCeti.Order.Hom.PowersetCard

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions, Half-Open Zonotopes, and Basic Tilings

This module formalizes in Lean under standard Lean axioms Sections 2 and 3.1–3.2 of Joseph
Doolittle and Alex McDonough, *Fragmenting any Parallelepiped into a Signed Tiling*
(`arXiv:2307.07900`):

1. **Vectors, projections, and block splitting**: integer lattice embedding `intVec`, coordinate
   projections `projFirst` ($p_r$) and `projLast` ($\widehat{p}_k$), `splitEquiv`, and orientation
   projections `wFirst` ($\mathbf{w}'$) and `wLast` ($\mathbf{w}''$).
2. **Subsets, complements, and shuffle signs**: `realSign`, `univCard`, `complCard`, fragment/facet
   index operations (`complFragment`, `complTau`, `complGamma`, `insertTau`, `eraseComplTau`,
   `eraseGamma`, `insertComplGamma`), and block shuffle permutations `twoPartPerm` and
   `threePartPerm` with their signs and five-element benchmark witness.
3. **Matrix decompositions and genericity**: column pieces `colFirst` ($\mathbf{c}_i$),
   `colLastNeg` ($\overline{\mathbf{c}}_i$), `colTopPad` ($\mathbf{b}_i$), `colBotPad`
   ($\overline{\mathbf{b}}_i$), `fragmentMatrix` ($S_\sigma(M)$), `topSubmatrix` ($C_s(M)$),
   `botSubmatrix` ($\overline{C}_s(M)$), `IsColGeneric`, `IsGenericDirection`, and universal
   existence `exists_isGenericDirection`.
4. **Zonotopes, parallelepipeds, basic tilings, and signed tile counts**: `closedZonotope`,
   `halfOpenZonotope`, `halfOpenParallelepiped`, `halfOpenCoordBox`, coordinate characterization
   and singular emptiness, lattice tiling by $\Pi(N) + N\mathbf{z}$, indicator-sum tiling
   characterization, fragment tiles, local finiteness of bounded intersections, and periodic
   `signedTileCount` ($f(\mathbf{p})$).

## Main declarations

* `Papers.arxiv_2307_07900.intVec`, `projFirst`, `projLast`, `splitEquiv`, `wFirst`, `wLast`
* `Papers.arxiv_2307_07900.realSign`, `univCard`, `complCard`, `complFragment`, `complTau`,
  `complGamma`, `insertTau`, `eraseComplTau`, `eraseGamma`, `insertComplGamma`, `twoPartPerm`,
  `threePartPerm`, `sign_twoPartPerm`, `sign_threePartPerm_example_five`
* `Papers.arxiv_2307_07900.colFirst`, `colLastNeg`, `colTopPad`, `colBotPad`, `fragmentMatrix`,
  `topSubmatrix`, `botSubmatrix`, `IsColGeneric`, `IsGenericDirection`, `exists_isGenericDirection`
* `Papers.arxiv_2307_07900.closedZonotope`, `halfOpenZonotope`, `halfOpenParallelepiped`,
  `halfOpenCoordBox`, `halfOpenParallelepiped_eq_of_isUnit_det`,
  `halfOpenParallelepiped_eq_empty_of_not_isUnit_det`,
  `existsUnique_mem_halfOpenParallelepiped_add`, `tiling_iff_tsum_supportInd_eq_one`
* `Papers.arxiv_2307_07900.tile`, `PosTileIndex`, `NegTileIndex`, `ActiveTileIndex`, `posTile`,
  `negTile`, `activeTile`, `posSumNegEquivActive`, `finite_intVec_translates_inter_of_isBounded`,
  `signedTileCount`, `signedTileCount_add_mulVec_intVec`

## Source correspondence

* Sections 2.2 & 5.1 -> `intVec`, `projFirst`,
  `projLast`, `splitEquiv`, `wFirst`, `wLast`, `IsColGeneric`, `IsGenericDirection`,
  `exists_isGenericDirection`
* Section 2.3 -> `realSign`, `complCard`, `twoPartPerm`, `threePartPerm`, `sign_twoPartPerm`,
  `sign_threePartPerm_example_five`
* Section 2.5 -> `closedZonotope`, `halfOpenZonotope`, `halfOpenParallelepiped`,
  `halfOpenCoordBox`, `halfOpenParallelepiped_eq_of_isUnit_det`,
  `halfOpenParallelepiped_eq_empty_of_not_isUnit_det`,
  `existsUnique_mem_halfOpenParallelepiped_add`, `supportInd`, `tiling_iff_tsum_supportInd_eq_one`
* Section 3.1 ->
  `colFirst`, `colLastNeg`, `colTopPad`, `colBotPad`, `fragmentMatrix`, `topSubmatrix`,
  `botSubmatrix`
* Section 3.2 -> `tile`,
  `PosTileIndex`, `NegTileIndex`, `ActiveTileIndex`, `posTile`, `negTile`, `activeTile`,
  `posSumNegEquivActive`, `finite_intVec_translates_inter_of_isBounded`, `signedTileCount`

## Formalization Notes

None.
-/

@[expose] public section

open Function Matrix

namespace Papers.arxiv_2307_07900

/-! ### 1. Vectors, Projections, and Block Splitting -/

/-- Entrywise coercion of an integer vector `z : Fin d → ℤ` to `Fin d → ℝ`. -/
def intVec {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ := fun i ↦ (z i : ℝ)

theorem intVec_def {d : ℕ} (z : Fin d → ℤ) : intVec z = fun i ↦ (z i : ℝ) := rfl
@[simp, grind =] theorem intVec_apply {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    intVec z i = (z i : ℝ) := rfl
@[simp] theorem intVec_zero {d : ℕ} : intVec (0 : Fin d → ℤ) = 0 := by ext i; simp
@[simp] theorem intVec_add {d : ℕ} (z₁ z₂ : Fin d → ℤ) :
    intVec (z₁ + z₂) = intVec z₁ + intVec z₂ := by ext i; simp
@[simp] theorem intVec_sub {d : ℕ} (z₁ z₂ : Fin d → ℤ) :
    intVec (z₁ - z₂) = intVec z₁ - intVec z₂ := by ext i; simp
@[simp] theorem intVec_neg {d : ℕ} (z : Fin d → ℤ) : intVec (-z) = -intVec z := by ext i; simp

theorem intVec_single {d : ℕ} (j : Fin d) (c : ℤ) :
    intVec (Pi.single j c) = Pi.single j (c : ℝ) := by
  ext i; by_cases h : i = j <;> simp [h]

theorem intVec_injective {d : ℕ} : Function.Injective (@intVec d) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrFun h i)

section BlockProj
variable {r k : ℕ}

/-- Linear projection $p_r : \mathbb{R}^{r+k} \to \mathbb{R}^r$ onto the first `r` coordinates. -/
def projFirst : (Fin (r + k) → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun p i := p (Fin.castAdd k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection $\widehat{p}_k : \mathbb{R}^{r+k} \to \mathbb{R}^k$ onto the last `k`
coordinates. -/
def projLast : (Fin (r + k) → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun p i := p (Fin.natAdd r i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem projFirst_apply (p : Fin (r + k) → ℝ) (i : Fin r) :
    projFirst p i = p (Fin.castAdd k i) := rfl
@[simp, grind =] theorem projLast_apply (p : Fin (r + k) → ℝ) (i : Fin k) :
    projLast p i = p (Fin.natAdd r i) := rfl

/-- Block-coordinate linear equivalence $\mathbb{R}^{r+k} \simeq_{\mathbb{R}} \mathbb{R}^r \times
\mathbb{R}^k$ inverse to `Fin.addCases`. -/
def splitEquiv : (Fin (r + k) → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) × (Fin k → ℝ) where
  toFun p := (projFirst p, projLast p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun uv := Fin.addCases uv.1 uv.2
  left_inv p := by ext idx; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) idx <;> simp
  right_inv _ := by ext i <;> simp

@[simp, grind =] theorem splitEquiv_apply (p : Fin (r + k) → ℝ) :
    splitEquiv p = (projFirst p, projLast p) := rfl
@[simp, grind =] theorem splitEquiv_symm_apply (uv : (Fin r → ℝ) × (Fin k → ℝ)) :
    splitEquiv.symm uv = Fin.addCases uv.1 uv.2 := rfl
@[simp] theorem addCases_projFirst_projLast (p : Fin (r + k) → ℝ) :
    Fin.addCases (projFirst p) (projLast p) = p := splitEquiv.symm_apply_apply p
@[simp] theorem projFirst_addCases (u : Fin r → ℝ) (v : Fin k → ℝ) :
    projFirst (Fin.addCases u v) = u := congrArg Prod.fst (splitEquiv.apply_symm_apply (u, v))
@[simp] theorem projLast_addCases (u : Fin r → ℝ) (v : Fin k → ℝ) :
    projLast (Fin.addCases u v) = v := congrArg Prod.snd (splitEquiv.apply_symm_apply (u, v))

theorem ext_projFirst_projLast {p q : Fin (r + k) → ℝ}
    (h₁ : projFirst p = projFirst q) (h₂ : projLast p = projLast q) : p = q :=
  splitEquiv.injective (Prod.ext h₁ h₂)

theorem projFirst_surjective : Function.Surjective (@projFirst r k) :=
  fun u ↦ ⟨Fin.addCases u 0, projFirst_addCases u 0⟩

theorem projLast_surjective : Function.Surjective (@projLast r k) :=
  fun v ↦ ⟨Fin.addCases 0 v, projLast_addCases 0 v⟩

/-- First `r` coordinates $\mathbf{w}' = p_r(\mathbf{w})$ of an orientation vector `w`. -/
def wFirst (w : Fin (r + k) → ℝ) : Fin r → ℝ := projFirst w

/-- Last `k` coordinates $\mathbf{w}'' = \widehat{p}_k(\mathbf{w})$ of an orientation vector `w`. -/
def wLast (w : Fin (r + k) → ℝ) : Fin k → ℝ := projLast w

theorem wFirst_def (w : Fin (r + k) → ℝ) : wFirst w = projFirst w := rfl
theorem wLast_def (w : Fin (r + k) → ℝ) : wLast w = projLast w := rfl
@[simp, grind =] theorem wFirst_apply (w : Fin (r + k) → ℝ) (i : Fin r) :
    wFirst w i = w (Fin.castAdd k i) := rfl
@[simp, grind =] theorem wLast_apply (w : Fin (r + k) → ℝ) (i : Fin k) :
    wLast w i = w (Fin.natAdd r i) := rfl
@[simp] theorem addCases_wFirst_wLast (w : Fin (r + k) → ℝ) :
    Fin.addCases (wFirst w) (wLast w) = w := addCases_projFirst_projLast w

end BlockProj

/-! ### 2. Subsets, Complements, and Permutation Signs -/

/-- Integer-valued trichotomous sign (`1` when `0 < x`, `-1` when `x < 0`, `0` when `x = 0`). -/
noncomputable def realSign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_def (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  rw [realSign_def, ite_eq_left hx]
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  rw [realSign_def, ite_eq_right (not_lt_of_gt hx), ite_eq_left hx]
@[simp, grind =] theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

@[simp] theorem cast_realSign_eq_sign (x : ℝ) : ((realSign x : ℤ) : ℝ) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, Real.sign_of_neg hx]; norm_num
  · simp
  · rw [realSign_of_pos hx, Real.sign_of_pos hx]; norm_num

theorem realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [realSign_of_neg hx, realSign_of_neg hy, realSign_of_pos (mul_pos_of_neg_of_neg hx hy)]
    norm_num
  · simp
  · rw [realSign_of_neg hx, realSign_of_pos hy, realSign_of_neg (mul_neg_of_neg_of_pos hx hy)]
    norm_num
  · simp
  · simp
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg hy, realSign_of_neg (mul_neg_of_pos_of_neg hx hy)]
    norm_num
  · simp
  · rw [realSign_of_pos hx, realSign_of_pos hy, realSign_of_pos (mul_pos hx hy)]
    norm_num

/-- The full index set `Fin d` as a `d`-element subset in `Set.powersetCard (Fin d) d`. -/
def univCard (d : ℕ) : Set.powersetCard (Fin d) d := ⟨Finset.univ, by simp⟩

theorem univCard_def (d : ℕ) : univCard d = ⟨Finset.univ, by simp⟩ := rfl
@[simp, grind =] theorem val_univCard (d : ℕ) : (univCard d).val = Finset.univ := rfl
@[simp] theorem mem_univCard {d : ℕ} (i : Fin d) : i ∈ univCard d := Finset.mem_univ i

theorem orderEmbOfFin_univ_apply {d : ℕ} (h : (Finset.univ : Finset (Fin d)).card = d)
    (i : Fin d) : (Finset.univ : Finset (Fin d)).orderEmbOfFin h i = i := by
  have hu := Finset.orderEmbOfFin_unique' h
    (f := (OrderIso.refl (Fin d)).toOrderEmbedding) fun x ↦ Finset.mem_univ x
  exact (congrFun (congrArg DFunLike.coe hu) i).symm

/-- Complement $\widehat{s} = [d] \setminus s$ of an `m`-subset `s` of `Fin d` when `m + l = d`. -/
def complCard {d m l : ℕ} (h : m + l = d) (s : Set.powersetCard (Fin d) m) :
    Set.powersetCard (Fin d) l :=
  ⟨s.valᶜ, by rw [Set.powersetCard.mem_iff, Finset.card_compl, Fintype.card_fin, s.prop]; omega⟩

@[simp, grind =] theorem val_complCard {d m l : ℕ} (h : m + l = d)
    (s : Set.powersetCard (Fin d) m) : (complCard h s).val = s.valᶜ := rfl
@[simp, grind =] theorem mem_complCard {d m l : ℕ} (h : m + l = d)
    (s : Set.powersetCard (Fin d) m) (i : Fin d) : i ∈ complCard h s ↔ i ∉ s := Finset.mem_compl
@[simp] theorem complCard_complCard {d m l : ℕ} (h : m + l = d) (h' : l + m = d)
    (s : Set.powersetCard (Fin d) m) : complCard h' (complCard h s) = s :=
  Subtype.ext (compl_compl s.val)
theorem disjoint_complCard {d m l : ℕ} (h : m + l = d) (s : Set.powersetCard (Fin d) m) :
    Disjoint s.val (complCard h s).val := disjoint_compl_right

section SubsetOps
variable {r k : ℕ}

/-- Complement $\widehat{\sigma}$ of a fragment index set $\sigma \in \binom{[r+k]}{r}$. -/
def complFragment (σ : Set.powersetCard (Fin (r + k)) r) : Set.powersetCard (Fin (r + k)) k :=
  complCard rfl σ

@[simp, grind =] theorem val_complFragment (σ : Set.powersetCard (Fin (r + k)) r) :
    (complFragment σ).val = σ.valᶜ := rfl
@[simp, grind =] theorem mem_complFragment (σ : Set.powersetCard (Fin (r + k)) r)
    (i : Fin (r + k)) : i ∈ complFragment σ ↔ i ∉ σ := Finset.mem_compl

/-- Complement $\widehat{\tau} \in \binom{[r+k]}{k+1}$ of $\tau \in \binom{[r+k]}{r-1}$. -/
def complTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    Set.powersetCard (Fin (r + k)) (k + 1) := complCard (by omega) τ

@[simp, grind =] theorem val_complTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    (complTau hr τ).val = τ.valᶜ := rfl
@[simp, grind =] theorem mem_complTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (i : Fin (r + k)) : i ∈ complTau hr τ ↔ i ∉ τ := Finset.mem_compl

/-- Complement $\widehat{\gamma} \in \binom{[r+k]}{k-1}$ of $\gamma \in \binom{[r+k]}{r+1}$. -/
def complGamma (hk : 0 < k) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    Set.powersetCard (Fin (r + k)) (k - 1) := complCard (by omega) γ

@[simp, grind =] theorem val_complGamma (hk : 0 < k) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    (complGamma hk γ).val = γ.valᶜ := rfl
@[simp, grind =] theorem mem_complGamma (hk : 0 < k) (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (i : Fin (r + k)) : i ∈ complGamma hk γ ↔ i ∉ γ := Finset.mem_compl

/-- The `r`-subset $\tau \cup \{j\}$ formed by inserting $j \in \widehat{\tau}$ into $\tau$. -/
def insertTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (j : Fin (r + k)) (hj : j ∈ complTau hr τ) : Set.powersetCard (Fin (r + k)) r :=
  ⟨insert j τ.val, by
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem ((mem_complTau hr τ j).mp hj),
      τ.prop]; omega⟩

@[simp, grind =] theorem val_insertTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (j : Fin (r + k)) (hj : j ∈ complTau hr τ) : (insertTau hr τ j hj).val = insert j τ.val := rfl
@[simp, grind =] theorem mem_insertTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (j : Fin (r + k)) (hj : j ∈ complTau hr τ) (i : Fin (r + k)) :
    i ∈ insertTau hr τ j hj ↔ i = j ∨ i ∈ τ := Finset.mem_insert

/-- The `k`-subset $\widehat{\tau} \setminus \{j\}$ formed by erasing $j \in \widehat{\tau}$. -/
def eraseComplTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (j : Fin (r + k)) (hj : j ∈ complTau hr τ) : Set.powersetCard (Fin (r + k)) k :=
  ⟨(complTau hr τ).val.erase j, by
    rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hj, (complTau hr τ).prop]; omega⟩

theorem val_eraseComplTau (hr : 0 < r) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (j : Fin (r + k)) (hj : j ∈ complTau hr τ) :
    (eraseComplTau hr τ j hj).val = (complTau hr τ).val.erase j := rfl

@[simp] theorem eraseComplTau_eq_complFragment_insertTau (hr : 0 < r)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ) :
    eraseComplTau hr τ j hj = complFragment (insertTau hr τ j hj) := by
  apply Subtype.ext; ext x; simp [val_eraseComplTau]

/-- The `r`-subset $\gamma \setminus \{j\}$ formed by erasing $j \in \gamma$. -/
def eraseGamma (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ) :
    Set.powersetCard (Fin (r + k)) r :=
  ⟨γ.val.erase j, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hj, γ.prop]; omega⟩

@[simp, grind =] theorem val_eraseGamma (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (j : Fin (r + k)) (hj : j ∈ γ) : (eraseGamma γ j hj).val = γ.val.erase j := rfl
@[simp, grind =] theorem mem_eraseGamma (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (j : Fin (r + k)) (hj : j ∈ γ) (i : Fin (r + k)) :
    i ∈ eraseGamma γ j hj ↔ i ≠ j ∧ i ∈ γ := Finset.mem_erase

/-- The `k`-subset $\widehat{\gamma} \cup \{j\}$ formed by inserting $j \in \gamma$ into
$\widehat{\gamma}$. -/
def insertComplGamma (hk : 0 < k) (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (j : Fin (r + k)) (hj : j ∈ γ) : Set.powersetCard (Fin (r + k)) k :=
  ⟨insert j (complGamma hk γ).val, by
    have hj' : j ∉ (complGamma hk γ).val := Finset.notMem_compl.mpr hj
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj', (complGamma hk γ).prop]; omega⟩

theorem val_insertComplGamma (hk : 0 < k) (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (j : Fin (r + k)) (hj : j ∈ γ) :
    (insertComplGamma hk γ j hj).val = insert j (complGamma hk γ).val := rfl

@[simp] theorem insertComplGamma_eq_complFragment_eraseGamma (hk : 0 < k)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ) :
    insertComplGamma hk γ j hj = complFragment (eraseGamma γ j hj) := by
  have hjv : j ∈ γ.val := hj
  apply Subtype.ext; ext x
  by_cases hx : x = j
  · subst hx; simp [val_insertComplGamma, hjv]
  · simp [val_insertComplGamma, hx]

end SubsetOps

private theorem orderEmbOfFin_disjUnion_univ {d m l : ℕ} (h : m + l = d)
    (s : Set.powersetCard (Fin d) m) (t : Set.powersetCard (Fin d) l)
    (hst : Disjoint s.val t.val) (x : Fin (m + l)) :
    (Set.powersetCard.disjUnion hst).val.orderEmbOfFin
        (Set.powersetCard.disjUnion hst).prop x = Fin.cast h x := by
  have huniv : (Set.powersetCard.disjUnion hst).val = Finset.univ :=
    Finset.eq_univ_of_card _
      (by rw [(Set.powersetCard.disjUnion hst).prop, Fintype.card_fin, h])
  have huniq : (Fin.castOrderIso h).toOrderEmbedding =
      (Set.powersetCard.disjUnion hst).val.orderEmbOfFin (Set.powersetCard.disjUnion hst).prop :=
    Finset.orderEmbOfFin_unique' (Set.powersetCard.disjUnion hst).prop
      fun _ ↦ by rw [huniv]; exact Finset.mem_univ _
  exact (congrFun (congrArg DFunLike.coe huniq) x).symm

/-- Shuffle permutation of `Fin d` (`m + l = d`) enumerating `s` on the first `m` positions and
`complCard h s` on the last `l` positions. -/
noncomputable def twoPartPerm {d m l : ℕ} (h : m + l = d)
    (s : Set.powersetCard (Fin d) m) : Equiv.Perm (Fin d) :=
  (finCongr h).permCongr (Set.powersetCard.permOfDisjoint (disjoint_complCard h s))

theorem twoPartPerm_def {d m l : ℕ} (h : m + l = d) (s : Set.powersetCard (Fin d) m) :
    twoPartPerm h s =
      (finCongr h).permCongr (Set.powersetCard.permOfDisjoint (disjoint_complCard h s)) := rfl

@[simp] theorem twoPartPerm_cast_castAdd {d m l : ℕ} (h : m + l = d)
    (s : Set.powersetCard (Fin d) m) (a : Fin m) :
    twoPartPerm h s (Fin.cast h (Fin.castAdd l a)) = s.val.orderEmbOfFin s.prop a := by
  have hu := Set.powersetCard.orderEmbOfFin_permOfDisjoint s (complCard h s)
    (disjoint_complCard h s) (Fin.castAdd l a)
  rw [orderEmbOfFin_disjUnion_univ h s (complCard h s) (disjoint_complCard h s),
    show finSumFinEquiv.symm (Fin.castAdd l a) = Sum.inl a from finSumFinEquiv.injective (by simp),
    Sum.elim_inl] at hu
  simpa [twoPartPerm_def, Equiv.permCongr_apply] using hu

@[simp] theorem twoPartPerm_cast_natAdd {d m l : ℕ} (h : m + l = d)
    (s : Set.powersetCard (Fin d) m) (b : Fin l) :
    twoPartPerm h s (Fin.cast h (Fin.natAdd m b)) =
      (complCard h s).val.orderEmbOfFin (complCard h s).prop b := by
  have hu := Set.powersetCard.orderEmbOfFin_permOfDisjoint s (complCard h s)
    (disjoint_complCard h s) (Fin.natAdd m b)
  rw [orderEmbOfFin_disjUnion_univ h s (complCard h s) (disjoint_complCard h s),
    show finSumFinEquiv.symm (Fin.natAdd m b) = Sum.inr b from finSumFinEquiv.injective (by simp),
    Sum.elim_inr] at hu
  simpa [twoPartPerm_def, Equiv.permCongr_apply] using hu

@[simp] theorem sign_twoPartPerm {d m l : ℕ} (h : m + l = d) (s : Set.powersetCard (Fin d) m) :
    Equiv.Perm.sign (twoPartPerm h s) = Set.powersetCard.sign s := by
  rw [twoPartPerm_def, Equiv.Perm.sign_permCongr]
  exact (Set.powersetCard.sign_eq_permOfDisjoint_sign
    (by rw [Fintype.card_fin]; exact h) s (complCard h s) (disjoint_complCard h s)).symm

theorem disjoint_disjUnion_powersetCard {α : Type*} {a b c : ℕ}
    {s₁ : Set.powersetCard α a} {s₂ : Set.powersetCard α b} {s₃ : Set.powersetCard α c}
    (hd₁₂ : Disjoint s₁.val s₂.val) (hd₁₃ : Disjoint s₁.val s₃.val)
    (hd₂₃ : Disjoint s₂.val s₃.val) :
    Disjoint (Set.powersetCard.disjUnion hd₁₂).val s₃.val := by
  classical
  change Disjoint (s₁.val.disjUnion s₂.val hd₁₂) s₃.val
  rw [Finset.disjUnion_eq_union]; exact Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩

/-- Three-block shuffle permutation of `Fin d` (`a + b + c = d`) enumerating pairwise disjoint
subsets `s₁`, `s₂`, `s₃` in increasing order within each block. -/
noncomputable def threePartPerm {d a b c : ℕ} (h : a + b + c = d)
    (s₁ : Set.powersetCard (Fin d) a) (s₂ : Set.powersetCard (Fin d) b)
    (s₃ : Set.powersetCard (Fin d) c)
    (hd₁₂ : Disjoint s₁.val s₂.val) (hd₁₃ : Disjoint s₁.val s₃.val)
    (hd₂₃ : Disjoint s₂.val s₃.val) : Equiv.Perm (Fin d) :=
  let hd₁₂₃ := disjoint_disjUnion_powersetCard hd₁₂ hd₁₃ hd₂₃
  let inner : Equiv.Perm (Fin (a + b + c)) :=
    finSumFinEquiv.permCongr
      (Equiv.Perm.sumCongr (Set.powersetCard.permOfDisjoint hd₁₂) (Equiv.refl (Fin c)))
  (finCongr h).permCongr (inner.trans (Set.powersetCard.permOfDisjoint hd₁₂₃))

private theorem threePartPerm_cast_castAdd {d a b c : ℕ} (h : a + b + c = d)
    (s₁ : Set.powersetCard (Fin d) a) (s₂ : Set.powersetCard (Fin d) b)
    (s₃ : Set.powersetCard (Fin d) c)
    (hd₁₂ : Disjoint s₁.val s₂.val) (hd₁₃ : Disjoint s₁.val s₃.val)
    (hd₂₃ : Disjoint s₂.val s₃.val) (u : Fin (a + b)) :
    threePartPerm h s₁ s₂ s₃ hd₁₂ hd₁₃ hd₂₃ (Fin.cast h (Fin.castAdd c u)) =
      Sum.elim (s₁.val.orderEmbOfFin s₁.prop) (s₂.val.orderEmbOfFin s₂.prop)
        (finSumFinEquiv.symm u) := by
  let hd₁₂₃ := disjoint_disjUnion_powersetCard hd₁₂ hd₁₃ hd₂₃
  have hsum : finSumFinEquiv.symm (Fin.castAdd c u) = Sum.inl u :=
    finSumFinEquiv.injective (by simp)
  have hu₁ := Set.powersetCard.orderEmbOfFin_permOfDisjoint (Set.powersetCard.disjUnion hd₁₂) s₃
    hd₁₂₃ (Fin.castAdd c (Set.powersetCard.permOfDisjoint hd₁₂ u))
  rw [orderEmbOfFin_disjUnion_univ h (Set.powersetCard.disjUnion hd₁₂) s₃ hd₁₂₃,
    show finSumFinEquiv.symm (Fin.castAdd c (Set.powersetCard.permOfDisjoint hd₁₂ u)) =
      Sum.inl (Set.powersetCard.permOfDisjoint hd₁₂ u) from finSumFinEquiv.injective (by simp),
    Sum.elim_inl, Set.powersetCard.orderEmbOfFin_permOfDisjoint s₁ s₂ hd₁₂ u] at hu₁
  simpa [threePartPerm, Equiv.permCongr_apply, hsum] using hu₁

@[simp] theorem threePartPerm_first {d a b c : ℕ} (h : a + b + c = d)
    (s₁ : Set.powersetCard (Fin d) a) (s₂ : Set.powersetCard (Fin d) b)
    (s₃ : Set.powersetCard (Fin d) c)
    (hd₁₂ : Disjoint s₁.val s₂.val) (hd₁₃ : Disjoint s₁.val s₃.val)
    (hd₂₃ : Disjoint s₂.val s₃.val) (i : Fin a) :
    threePartPerm h s₁ s₂ s₃ hd₁₂ hd₁₃ hd₂₃ (Fin.cast h (Fin.castAdd c (Fin.castAdd b i))) =
      s₁.val.orderEmbOfFin s₁.prop i := by
  rw [threePartPerm_cast_castAdd,
    show finSumFinEquiv.symm (Fin.castAdd b i) = Sum.inl i from finSumFinEquiv.injective (by simp),
    Sum.elim_inl]

@[simp] theorem threePartPerm_second {d a b c : ℕ} (h : a + b + c = d)
    (s₁ : Set.powersetCard (Fin d) a) (s₂ : Set.powersetCard (Fin d) b)
    (s₃ : Set.powersetCard (Fin d) c)
    (hd₁₂ : Disjoint s₁.val s₂.val) (hd₁₃ : Disjoint s₁.val s₃.val)
    (hd₂₃ : Disjoint s₂.val s₃.val) (j : Fin b) :
    threePartPerm h s₁ s₂ s₃ hd₁₂ hd₁₃ hd₂₃ (Fin.cast h (Fin.castAdd c (Fin.natAdd a j))) =
      s₂.val.orderEmbOfFin s₂.prop j := by
  rw [threePartPerm_cast_castAdd,
    show finSumFinEquiv.symm (Fin.natAdd a j) = Sum.inr j from finSumFinEquiv.injective (by simp),
    Sum.elim_inr]

@[simp] theorem threePartPerm_third {d a b c : ℕ} (h : a + b + c = d)
    (s₁ : Set.powersetCard (Fin d) a) (s₂ : Set.powersetCard (Fin d) b)
    (s₃ : Set.powersetCard (Fin d) c)
    (hd₁₂ : Disjoint s₁.val s₂.val) (hd₁₃ : Disjoint s₁.val s₃.val)
    (hd₂₃ : Disjoint s₂.val s₃.val) (l : Fin c) :
    threePartPerm h s₁ s₂ s₃ hd₁₂ hd₁₃ hd₂₃ (Fin.cast h (Fin.natAdd (a + b) l)) =
      s₃.val.orderEmbOfFin s₃.prop l := by
  let hd₁₂₃ := disjoint_disjUnion_powersetCard hd₁₂ hd₁₃ hd₂₃
  have hsum : finSumFinEquiv.symm (Fin.natAdd (a + b) l) = Sum.inr l :=
    finSumFinEquiv.injective (by simp)
  have hu := Set.powersetCard.orderEmbOfFin_permOfDisjoint (Set.powersetCard.disjUnion hd₁₂) s₃
    hd₁₂₃ (Fin.natAdd (a + b) l)
  rw [orderEmbOfFin_disjUnion_univ h (Set.powersetCard.disjUnion hd₁₂) s₃ hd₁₂₃,
    hsum, Sum.elim_inr] at hu
  simpa [threePartPerm, Equiv.permCongr_apply, hsum] using hu

theorem sign_threePartPerm {d a b c : ℕ} (h : a + b + c = d)
    (s₁ : Set.powersetCard (Fin d) a) (s₂ : Set.powersetCard (Fin d) b)
    (s₃ : Set.powersetCard (Fin d) c)
    (hd₁₂ : Disjoint s₁.val s₂.val) (hd₁₃ : Disjoint s₁.val s₃.val)
    (hd₂₃ : Disjoint s₂.val s₃.val) :
    Equiv.Perm.sign (threePartPerm h s₁ s₂ s₃ hd₁₂ hd₁₃ hd₂₃) =
      Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hd₁₂) *
        Set.powersetCard.sign (Set.powersetCard.disjUnion hd₁₂) := by
  let hd₁₂₃ := disjoint_disjUnion_powersetCard hd₁₂ hd₁₃ hd₂₃
  rw [threePartPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_trans, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one, mul_comm,
    ← Set.powersetCard.sign_eq_permOfDisjoint_sign (by rw [Fintype.card_fin]; exact h)
      (Set.powersetCard.disjUnion hd₁₂) s₃ hd₁₂₃]

private theorem orderEmbOfFin_pair {d : ℕ} {u v : Fin d} (huv : u < v)
    (hcard : ({u, v} : Finset (Fin d)).card = 2) :
    ({u, v} : Finset (Fin d)).orderEmbOfFin hcard 0 = u ∧
      ({u, v} : Finset (Fin d)).orderEmbOfFin hcard 1 = v := by
  have hlt := (({u, v} : Finset (Fin d)).orderEmbOfFin hcard).strictMono
    (show (0 : Fin 2) < 1 by decide)
  have hm0 := Finset.orderEmbOfFin_mem ({u, v} : Finset (Fin d)) hcard 0
  have hm1 := Finset.orderEmbOfFin_mem ({u, v} : Finset (Fin d)) hcard 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rw [h0, h1] at hlt ⊢
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans huv hlt) (lt_irrefl _)
  · exact absurd hlt (lt_irrefl _)

/-- Benchmark evaluation of the five-element three-block sign example `({0, 4}, {3}, {1, 2})` in
`Fin 5`, yielding `-1`. -/
theorem sign_threePartPerm_example_five :
    Equiv.Perm.sign
      (threePartPerm (d := 5) (a := 2) (b := 1) (c := 2) rfl
        (Set.powersetCard.ofCard (n := 2) (s := ({0, 4} : Finset (Fin 5))) (by decide))
        (Set.powersetCard.ofCard (n := 1) (s := ({3} : Finset (Fin 5))) (by decide))
        (Set.powersetCard.ofCard (n := 2) (s := ({1, 2} : Finset (Fin 5))) (by decide))
        (by decide) (by decide) (by decide)) = -1 := by
  let s₁ := Set.powersetCard.ofCard (n := 2) (s := ({0, 4} : Finset (Fin 5))) (by decide)
  let s₂ := Set.powersetCard.ofCard (n := 1) (s := ({3} : Finset (Fin 5))) (by decide)
  let s₃ := Set.powersetCard.ofCard (n := 2) (s := ({1, 2} : Finset (Fin 5))) (by decide)
  let π := threePartPerm (d := 5) (a := 2) (b := 1) (c := 2) rfl s₁ s₂ s₃
    (by decide) (by decide) (by decide)
  obtain ⟨hp0, hp1⟩ := orderEmbOfFin_pair (u := (0 : Fin 5)) (v := 4) (by decide) s₁.prop
  obtain ⟨hq0, hq1⟩ := orderEmbOfFin_pair (u := (1 : Fin 5)) (v := 2) (by decide) s₃.prop
  have hm2 : s₂.val.orderEmbOfFin s₂.prop 0 = 3 :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem s₂.val s₂.prop 0)
  have h0 : π 0 = 0 := by
    simpa [π, s₁, hp0] using threePartPerm_first (d := 5) (a := 2) (b := 1) (c := 2) rfl s₁ s₂ s₃
      (by decide) (by decide) (by decide) 0
  have h1 : π 1 = 4 := by
    simpa [π, s₁, hp1] using threePartPerm_first (d := 5) (a := 2) (b := 1) (c := 2) rfl s₁ s₂ s₃
      (by decide) (by decide) (by decide) 1
  have h2 : π 2 = 3 := by
    simpa [π, hm2] using threePartPerm_second (d := 5) (a := 2) (b := 1) (c := 2) rfl s₁ s₂ s₃
      (by decide) (by decide) (by decide) 0
  have h3 : π 3 = 1 := by
    simpa [π, s₃, hq0] using threePartPerm_third (d := 5) (a := 2) (b := 1) (c := 2) rfl s₁ s₂ s₃
      (by decide) (by decide) (by decide) 0
  have h4 : π 4 = 2 := by
    simpa [π, s₃, hq1] using threePartPerm_third (d := 5) (a := 2) (b := 1) (c := 2) rfl s₁ s₂ s₃
      (by decide) (by decide) (by decide) 1
  have heq : π = Equiv.swap 1 4 * Equiv.swap 2 3 * Equiv.swap 3 4 := Equiv.ext fun x ↦ by
    fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4] <;>
      decide
  change Equiv.Perm.sign π = -1; rw [heq]; decide

/-! ### 3. Matrix Decompositions and Genericity -/

section MatrixDecomp
variable {r k : ℕ}

/-- Top `r` coordinates $\mathbf{c}_i = p_r(M_i)$ of the `i`-th column of `M`. -/
def colFirst (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) : Fin r → ℝ :=
  projFirst (M.col i)

/-- Negated bottom `k` coordinates $\overline{\mathbf{c}}_i = -\widehat{p}_k(M_i)$ of $M_i$. -/
def colLastNeg (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) : Fin k → ℝ :=
  -projLast (M.col i)

theorem colFirst_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    colFirst M i = projFirst (M.col i) := rfl
theorem colLastNeg_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    colLastNeg M i = -projLast (M.col i) := rfl
@[simp, grind =] theorem colFirst_apply (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (i : Fin (r + k)) (row : Fin r) : colFirst M i row = M (Fin.castAdd k row) i := rfl
@[simp, grind =] theorem colLastNeg_apply (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (i : Fin (r + k)) (row : Fin k) : colLastNeg M i row = -M (Fin.natAdd r row) i := rfl
theorem projFirst_col (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    projFirst (M.col i) = colFirst M i := rfl
theorem projLast_col (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    projLast (M.col i) = -colLastNeg M i := by ext row; simp

/-- Top-padded column vector $\mathbf{b}_i \in \mathbb{R}^{r+k}$ with last `k` entries `0`. -/
def colTopPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) : Fin (r + k) → ℝ :=
  Fin.addCases (colFirst M i) 0

/-- Bottom-padded column vector $\overline{\mathbf{b}}_i \in \mathbb{R}^{r+k}$ with first `r`
entries `0` and last `k` entries $\overline{\mathbf{c}}_i$. -/
def colBotPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) : Fin (r + k) → ℝ :=
  Fin.addCases 0 (colLastNeg M i)

theorem colTopPad_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    colTopPad M i = Fin.addCases (colFirst M i) 0 := rfl
theorem colBotPad_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    colBotPad M i = Fin.addCases 0 (colLastNeg M i) := rfl
@[simp, grind =] theorem colTopPad_castAdd (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (i : Fin (r + k)) (row : Fin r) :
    colTopPad M i (Fin.castAdd k row) = M (Fin.castAdd k row) i := by simp [colTopPad_def]
@[simp, grind =] theorem colTopPad_natAdd (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (i : Fin (r + k)) (row : Fin k) : colTopPad M i (Fin.natAdd r row) = 0 := by
  simp [colTopPad_def]
@[simp, grind =] theorem colBotPad_castAdd (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (i : Fin (r + k)) (row : Fin r) : colBotPad M i (Fin.castAdd k row) = 0 := by
  simp [colBotPad_def]
@[simp, grind =] theorem colBotPad_natAdd (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (i : Fin (r + k)) (row : Fin k) :
    colBotPad M i (Fin.natAdd r row) = -M (Fin.natAdd r row) i := by simp [colBotPad_def]
@[simp] theorem projFirst_colTopPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    projFirst (colTopPad M i) = colFirst M i := projFirst_addCases (colFirst M i) 0
@[simp] theorem projLast_colTopPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    projLast (colTopPad M i) = 0 := projLast_addCases (colFirst M i) 0
@[simp] theorem projFirst_colBotPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    projFirst (colBotPad M i) = 0 := projFirst_addCases 0 (colLastNeg M i)
@[simp] theorem projLast_colBotPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (i : Fin (r + k)) :
    projLast (colBotPad M i) = colLastNeg M i := projLast_addCases 0 (colLastNeg M i)

/-- Column decomposition $M_i = \mathbf{b}_i - \overline{\mathbf{b}}_i$. -/
theorem col_eq_colTopPad_sub_colBotPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (i : Fin (r + k)) : M.col i = colTopPad M i - colBotPad M i := by
  refine ext_projFirst_projLast ?_ ?_ <;> simp [projFirst_col, projLast_col]

/-- Matrix decomposition of `M` into its top-padded and negated bottom-padded column blocks. -/
theorem matrix_eq_topPad_add_neg_botPad (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) :
    M = Matrix.of (fun row col ↦ colTopPad M col row) +
      Matrix.of (fun row col ↦ -colBotPad M col row) := by
  ext row col; simpa [sub_eq_add_neg] using congrFun (col_eq_colTopPad_sub_colBotPad M col) row

/-- The $\sigma$-fragment matrix $S_\sigma(M)$ whose `col`-th column is $\mathbf{b}_{\mathrm{col}}$
when $\mathrm{col} \in \sigma$ and $\overline{\mathbf{b}}_{\mathrm{col}}$ otherwise. -/
def fragmentMatrix (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) : Matrix (Fin (r + k)) (Fin (r + k)) ℝ :=
  Matrix.of fun row col ↦ if col ∈ σ.val then colTopPad M col row else colBotPad M col row

theorem fragmentMatrix_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    fragmentMatrix M σ =
      Matrix.of fun row col ↦ if col ∈ σ.val then colTopPad M col row else colBotPad M col row :=
  rfl

@[simp, grind =] theorem fragmentMatrix_apply (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (row col : Fin (r + k)) :
    fragmentMatrix M σ row col =
      if col ∈ σ.val then colTopPad M col row else colBotPad M col row := rfl

theorem col_fragmentMatrix (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (col : Fin (r + k)) :
    (fragmentMatrix M σ).col col = if col ∈ σ.val then colTopPad M col else colBotPad M col := by
  ext row; by_cases h : col ∈ σ.val <;> simp [h]

theorem col_fragmentMatrix_of_mem (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) {col : Fin (r + k)} (h : col ∈ σ) :
    (fragmentMatrix M σ).col col = colTopPad M col := by
  have hv : col ∈ σ.val := h; rw [col_fragmentMatrix, ite_eq_left hv]

theorem col_fragmentMatrix_of_notMem (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) {col : Fin (r + k)} (h : col ∉ σ) :
    (fragmentMatrix M σ).col col = colBotPad M col := by
  have hv : col ∉ σ.val := h; rw [col_fragmentMatrix, ite_eq_right hv]

/-- The `r × m` top submatrix $C_s(M)$ whose columns are $\mathbf{c}_{s(1)}, \dots,
\mathbf{c}_{s(m)}$ in increasing order of `s`. -/
noncomputable def topSubmatrix {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun row col ↦ colFirst M (s.val.orderEmbOfFin s.prop col) row

/-- The `k × m` negated bottom submatrix $\overline{C}_s(M)$ whose columns are
$\overline{\mathbf{c}}_{s(1)}, \dots, \overline{\mathbf{c}}_{s(m)}$ in increasing order of `s`. -/
noncomputable def botSubmatrix {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun row col ↦ colLastNeg M (s.val.orderEmbOfFin s.prop col) row

theorem topSubmatrix_def {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) :
    topSubmatrix M s = Matrix.of fun row col ↦ colFirst M (s.val.orderEmbOfFin s.prop col) row :=
  rfl
theorem botSubmatrix_def {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) :
    botSubmatrix M s = Matrix.of fun row col ↦ colLastNeg M (s.val.orderEmbOfFin s.prop col) row :=
  rfl
@[simp, grind =] theorem topSubmatrix_apply {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) (row : Fin r) (col : Fin m) :
    topSubmatrix M s row col = M (Fin.castAdd k row) (s.val.orderEmbOfFin s.prop col) := rfl
@[simp, grind =] theorem botSubmatrix_apply {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) (row : Fin k) (col : Fin m) :
    botSubmatrix M s row col = -M (Fin.natAdd r row) (s.val.orderEmbOfFin s.prop col) := rfl
@[simp] theorem col_topSubmatrix {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) (col : Fin m) :
    (topSubmatrix M s).col col = colFirst M (s.val.orderEmbOfFin s.prop col) := rfl
@[simp] theorem col_botSubmatrix {m : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (s : Set.powersetCard (Fin (r + k)) m) (col : Fin m) :
    (botSubmatrix M s).col col = colLastNeg M (s.val.orderEmbOfFin s.prop col) := rfl

end MatrixDecomp

theorem mulVec_eq_sum_col {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (x : Fin m → ℝ) :
    N *ᵥ x = ∑ j : Fin m, x j • N.col j := by ext row; simp [Matrix.mulVec, dotProduct, mul_comm]

private theorem mulVec_nonsing_inv {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem nonsing_inv_mulVec {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

/-- A vector `w : Fin d → ℝ` is column-generic for a `d × m` matrix `N` if `w` does not lie in the
span of any subset of strictly fewer than `d` columns of `N`. -/
def IsColGeneric {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (w : Fin d → ℝ) : Prop :=
  ∀ S : Finset (Fin m), S.card < d → w ∉ Submodule.span ℝ (N.col '' (S : Set (Fin m)))

theorem isColGeneric_def {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (w : Fin d → ℝ) :
    IsColGeneric N w ↔
      ∀ S : Finset (Fin m), S.card < d → w ∉ Submodule.span ℝ (N.col '' (S : Set (Fin m))) :=
  Iff.rfl

theorem isColGeneric_iff_inv_mulVec_ne_zero {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ)
    (hN : IsUnit N.det) (w : Fin d → ℝ) :
    IsColGeneric N w ↔ ∀ i : Fin d, (N⁻¹ *ᵥ w) i ≠ 0 := by
  constructor
  · intro hw i hi
    have hcard : (Finset.univ.erase i).card < d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_lt (Fin.pos i) Nat.one_pos
    apply hw (Finset.univ.erase i) hcard
    have hw_eq : w = ∑ j ∈ Finset.univ.erase i, (N⁻¹ *ᵥ w) j • N.col j := by
      calc w = N *ᵥ (N⁻¹ *ᵥ w) := (mulVec_nonsing_inv N w hN).symm
        _ = ∑ j : Fin d, (N⁻¹ *ᵥ w) j • N.col j := mulVec_eq_sum_col N (N⁻¹ *ᵥ w)
        _ = (N⁻¹ *ᵥ w) i • N.col i + ∑ j ∈ Finset.univ.erase i, (N⁻¹ *ᵥ w) j • N.col j :=
            (Finset.add_sum_erase Finset.univ (fun j ↦ (N⁻¹ *ᵥ w) j • N.col j)
              (Finset.mem_univ i)).symm
        _ = ∑ j ∈ Finset.univ.erase i, (N⁻¹ *ᵥ w) j • N.col j := by simp [hi]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · intro hne S hS hw_mem
    have hne_univ : S ≠ Finset.univ := fun h ↦ by
      rw [h, Finset.card_univ, Fintype.card_fin] at hS; exact lt_irrefl d hS
    obtain ⟨i, -, hiS⟩ : ∃ i ∈ (Finset.univ : Finset (Fin d)), i ∉ S :=
      Finset.not_subset.mp fun hsub ↦ hne_univ (Finset.eq_univ_of_forall fun x ↦ hsub (by simp))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hw_mem
    let x : Fin d → ℝ := fun j ↦ if j ∈ S then c j else 0
    have hNx : N *ᵥ x = w := by
      rw [mulVec_eq_sum_col, ← hc]
      refine ((Finset.sum_congr rfl fun j hj ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_)).symm
      · dsimp only [x]; rw [ite_eq_left hj]
      · dsimp only [x]; rw [ite_eq_right hj, zero_smul]
    have hx_eq : N⁻¹ *ᵥ w = x := by rw [← hNx, nonsing_inv_mulVec N x hN]
    exact hne i (by rw [hx_eq]; dsimp only [x]; exact ite_eq_right hiS)

theorem notMem_range_mulVecLin_of_isColGeneric {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hd : 0 < d) (hw : IsColGeneric N w) (hN : ¬ IsUnit N.det) :
    w ∉ LinearMap.range N.mulVecLin := by
  have hdet0 : N.det = 0 := by by_contra hne; exact hN (Ne.isUnit hne)
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, v i ≠ 0 := by by_contra! hall; exact hv_ne (funext hall)
  rintro ⟨x, hx⟩; change N *ᵥ x = w at hx
  let y : Fin d → ℝ := x - (x i₀ / v i₀) • v
  have hNy : N *ᵥ y = w := by simp [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hv0, hx]
  have hy₀ : y i₀ = 0 := by simp [y, div_mul_cancel₀ _ hi₀]
  have hcard : (Finset.univ.erase i₀).card < d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
  apply hw (Finset.univ.erase i₀) hcard
  have hw_eq : w = ∑ j ∈ Finset.univ.erase i₀, y j • N.col j := by
    calc w = ∑ j : Fin d, y j • N.col j := hNy.symm.trans (mulVec_eq_sum_col N y)
      _ = y i₀ • N.col i₀ + ∑ j ∈ Finset.univ.erase i₀, y j • N.col j :=
          (Finset.add_sum_erase Finset.univ (fun j ↦ y j • N.col j) (Finset.mem_univ i₀)).symm
      _ = ∑ j ∈ Finset.univ.erase i₀, y j • N.col j := by simp [hy₀]
  rw [hw_eq]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

theorem IsColGeneric.submatrix_cols {d m m' : ℕ} {N : Matrix (Fin d) (Fin m) ℝ}
    {w : Fin d → ℝ} (hw : IsColGeneric N w) (e : Fin m' ↪ Fin m) :
    IsColGeneric (N.submatrix id e) w := by
  intro S hS hw_mem
  refine hw (S.map e) (by simpa using hS) ?_
  have himg : (N.submatrix id e).col '' (S : Set (Fin m')) =
      N.col '' ((S.map e : Finset (Fin m)) : Set (Fin m)) := by
    ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨e j, ⟨j, hj, rfl⟩, h⟩, fun ⟨_, ⟨j, hj, rfl⟩, h⟩ ↦ ⟨j, hj, h⟩⟩
  rwa [himg] at hw_mem

/-- A vector `w : Fin (r + k) → ℝ` is a generic orientation direction for `M` if `w` is
column-generic for `M` and every fragment matrix $S_\sigma(M)$, `wFirst w` is column-generic for
$C_{[r+k]}(M)$, and `wLast w` is column-generic for $\overline{C}_{[r+k]}(M)$. -/
def IsGenericDirection {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) : Prop :=
  IsColGeneric M w ∧
    (∀ σ : Set.powersetCard (Fin (r + k)) r, IsColGeneric (fragmentMatrix M σ) w) ∧
    IsColGeneric (topSubmatrix M (univCard (r + k))) (wFirst w) ∧
    IsColGeneric (botSubmatrix M (univCard (r + k))) (wLast w)

theorem isGenericDirection_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) :
    IsGenericDirection M w ↔
      IsColGeneric M w ∧
        (∀ σ : Set.powersetCard (Fin (r + k)) r, IsColGeneric (fragmentMatrix M σ) w) ∧
        IsColGeneric (topSubmatrix M (univCard (r + k))) (wFirst w) ∧
        IsColGeneric (botSubmatrix M (univCard (r + k))) (wLast w) := Iff.rfl

theorem IsGenericDirection.matrix {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) : IsColGeneric M w := hw.1

theorem IsGenericDirection.fragmentMatrix {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    IsColGeneric (Papers.arxiv_2307_07900.fragmentMatrix M σ) w := hw.2.1 σ

theorem IsGenericDirection.topSubmatrix {r k m : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (s : Set.powersetCard (Fin (r + k)) m) :
    IsColGeneric (Papers.arxiv_2307_07900.topSubmatrix M s) (wFirst w) := by
  have heq : Papers.arxiv_2307_07900.topSubmatrix M s =
      (Papers.arxiv_2307_07900.topSubmatrix M (univCard (r + k))).submatrix id
        (s.val.orderEmbOfFin s.prop).toEmbedding := by
    ext row col; simp [orderEmbOfFin_univ_apply]
  rw [heq]; exact hw.2.2.1.submatrix_cols (s.val.orderEmbOfFin s.prop).toEmbedding

theorem IsGenericDirection.botSubmatrix {r k m : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (s : Set.powersetCard (Fin (r + k)) m) :
    IsColGeneric (Papers.arxiv_2307_07900.botSubmatrix M s) (wLast w) := by
  have heq : Papers.arxiv_2307_07900.botSubmatrix M s =
      (Papers.arxiv_2307_07900.botSubmatrix M (univCard (r + k))).submatrix id
        (s.val.orderEmbOfFin s.prop).toEmbedding := by
    ext row col; simp [orderEmbOfFin_univ_apply]
  rw [heq]; exact hw.2.2.2.submatrix_cols (s.val.orderEmbOfFin s.prop).toEmbedding

private theorem exists_notMem_biUnion_proper_submodules {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (I : Finset ι) (U : ι → Submodule ℝ V) (hU : ∀ i ∈ I, U i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ I, v ∉ U i := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
      obtain ⟨x, hx⟩ := ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
      obtain ⟨y, hy⟩ : ∃ y : V, y ∉ U a := by
        by_contra! hall; exact hU a (Finset.mem_insert_self a s) (Submodule.eq_top_iff'.mpr hall)
      let T : ι → Set ℝ := fun i ↦ {t : ℝ | x + t • y ∈ U i}
      have hsub : ∀ i ∈ insert a s, (T i).Subsingleton := by
        intro i hi t₁ ht₁ t₂ ht₂; by_contra hne
        have hdiff : (t₁ - t₂) • y ∈ U i := by
          have hsub_mem := (U i).sub_mem ht₁ ht₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at hsub_mem
        have hy_mem : y ∈ U i := by
          have hinv := (U i).smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hinv
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hy hy_mem
        · have hx_mem := (U i).sub_mem ht₁ ((U i).smul_mem t₁ hy_mem)
          rw [add_sub_cancel_right] at hx_mem; exact hx i his hx_mem
      have hfin : (⋃ i ∈ insert a s, T i).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet (insert a s)) fun i hi ↦ (hsub i hi).finite
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset hfin.toFinset
      exact ⟨x + t • y, fun i hi hmem ↦ ht (hfin.mem_toFinset.mpr (Set.mem_biUnion hi hmem))⟩

private theorem span_col_ne_top_of_card_lt {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ)
    (S : Finset (Fin m)) (hS : S.card < d) :
    Submodule.span ℝ (N.col '' (S : Set (Fin m))) ≠ ⊤ := by
  classical
  intro htop
  have hle : Module.finrank ℝ (Submodule.span ℝ (N.col '' (S : Set (Fin m)))) ≤ S.card := by
    rw [← Finset.coe_image]
    exact le_trans (finrank_span_le_card ((S.image N.col : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
      (by simpa using Finset.card_image_le)
  rw [htop, finrank_top, Module.finrank_fin_fun] at hle; omega

/-- Every real matrix `M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ` admits a generic orientation
direction `w : Fin (r + k) → ℝ`. -/
theorem exists_isGenericDirection {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) :
    ∃ w : Fin (r + k) → ℝ, IsGenericDirection M w := by
  classical
  let ι₁ := {S : Finset (Fin (r + k)) // S.card < r + k}
  let ι₂ := Set.powersetCard (Fin (r + k)) r × {S : Finset (Fin (r + k)) // S.card < r + k}
  let ι₃ := {S : Finset (Fin (r + k)) // S.card < r}
  let ι₄ := {S : Finset (Fin (r + k)) // S.card < k}
  let U : (ι₁ ⊕ ι₂ ⊕ ι₃ ⊕ ι₄) → Submodule ℝ (Fin (r + k) → ℝ)
    | .inl S => Submodule.span ℝ (M.col '' (S.val : Set (Fin (r + k))))
    | .inr (.inl (σ, S)) =>
        Submodule.span ℝ ((fragmentMatrix M σ).col '' (S.val : Set (Fin (r + k))))
    | .inr (.inr (.inl S)) =>
        (Submodule.span ℝ
          ((topSubmatrix M (univCard (r + k))).col '' (S.val : Set (Fin (r + k))))).comap projFirst
    | .inr (.inr (.inr S)) =>
        (Submodule.span ℝ
          ((botSubmatrix M (univCard (r + k))).col '' (S.val : Set (Fin (r + k))))).comap projLast
  have hU : ∀ idx ∈ (Finset.univ : Finset (ι₁ ⊕ ι₂ ⊕ ι₃ ⊕ ι₄)), U idx ≠ ⊤ := by
    rintro (S | ⟨σ, S⟩ | S | S) _
    · exact span_col_ne_top_of_card_lt M S.val S.prop
    · exact span_col_ne_top_of_card_lt (fragmentMatrix M σ) S.val S.prop
    · intro htop
      apply span_col_ne_top_of_card_lt (topSubmatrix M (univCard (r + k))) S.val S.prop
      rw [Submodule.eq_top_iff']; intro u
      obtain ⟨p, hp_eq⟩ := projFirst_surjective (r := r) (k := k) u
      have hp : p ∈ (⊤ : Submodule ℝ (Fin (r + k) → ℝ)) := Submodule.mem_top
      rw [← htop, Submodule.mem_comap, hp_eq] at hp; exact hp
    · intro htop
      apply span_col_ne_top_of_card_lt (botSubmatrix M (univCard (r + k))) S.val S.prop
      rw [Submodule.eq_top_iff']; intro v
      obtain ⟨p, hp_eq⟩ := projLast_surjective (r := r) (k := k) v
      have hp : p ∈ (⊤ : Submodule ℝ (Fin (r + k) → ℝ)) := Submodule.mem_top
      rw [← htop, Submodule.mem_comap, hp_eq] at hp; exact hp
  obtain ⟨w, hw⟩ := exists_notMem_biUnion_proper_submodules Finset.univ U hU
  exact ⟨w, fun S hS ↦ hw (.inl ⟨S, hS⟩) (Finset.mem_univ _),
    fun σ S hS ↦ hw (.inr (.inl (σ, ⟨S, hS⟩))) (Finset.mem_univ _),
    fun S hS ↦ hw (.inr (.inr (.inl ⟨S, hS⟩))) (Finset.mem_univ _),
    fun S hS ↦ hw (.inr (.inr (.inr ⟨S, hS⟩))) (Finset.mem_univ _)⟩

/-! ### 4. Zonotopes, Parallelepipeds, Basic Tilings, and Signed Tile Count -/

/-- The closed column zonotope $\{N\mathbf{x} : \mathbf{x} \in [0, 1]^m\}$ of a `d × m` matrix `N`,
defined via the canonical `Convex.zonotope` carrier on the columns of `N`. -/
def closedZonotope {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) : Set (Fin d → ℝ) :=
  Convex.zonotope Finset.univ N.col

theorem closedZonotope_def {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) :
    closedZonotope N = Convex.zonotope Finset.univ N.col := rfl

@[simp] theorem mem_closedZonotope_iff {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (p : Fin d → ℝ) :
    p ∈ closedZonotope N ↔ ∃ x : Fin m → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ N *ᵥ x = p := by
  rw [closedZonotope_def, Convex.mem_zonotope_iff]
  refine exists_congr fun x ↦ ?_
  simp only [Finset.mem_univ, true_implies]
  have hmul : ∑ i : Fin m, x i • N.col i = N *ᵥ x := by
    ext row
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hmul]

theorem closedZonotope_eq_image_Icc {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) :
    closedZonotope N = (N *ᵥ ·) '' Set.Icc 0 1 := by
  ext p
  simp only [mem_closedZonotope_iff, Set.mem_image, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply, forall_and]

theorem isCompact_closedZonotope {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) :
    IsCompact (closedZonotope N) :=
  (Convex.isPolytope_zonotope Finset.univ N.col).isCompact

theorem isBounded_closedZonotope {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) :
    Bornology.IsBounded (closedZonotope N) :=
  (Convex.isPolytope_zonotope Finset.univ N.col).isBounded

theorem convex_closedZonotope {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) :
    Convex ℝ (closedZonotope N) :=
  Convex.convex_zonotope Finset.univ N.col

/-- The half-open column zonotope $Z(N)$ with orientation `w`, consisting of all points `p` such
that $p + \varepsilon \mathbf{w} \in \mathrm{closedZonotope}(N)$ for all sufficiently small
$\varepsilon > 0$. -/
def halfOpenZonotope {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (w : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {p | ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → p + ε • w ∈ closedZonotope N}

theorem halfOpenZonotope_def {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (w : Fin d → ℝ) :
    halfOpenZonotope N w =
      {p | ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → p + ε • w ∈ closedZonotope N} := rfl
@[simp] theorem mem_halfOpenZonotope_iff {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ)
    (w p : Fin d → ℝ) :
    p ∈ halfOpenZonotope N w ↔
      ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → p + ε • w ∈ closedZonotope N := Iff.rfl

/-- The half-open fundamental parallelepiped $\Pi(N)$ of a square matrix `N` with orientation `w`.
-/
def halfOpenParallelepiped {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    Set (Fin d → ℝ) := halfOpenZonotope N w

theorem halfOpenParallelepiped_def {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    halfOpenParallelepiped N w = halfOpenZonotope N w := rfl

theorem halfOpenZonotope_subset_closedZonotope {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ)
    (w : Fin d → ℝ) : halfOpenZonotope N w ⊆ closedZonotope N := by
  rintro p ⟨ε₀, hε₀, hmem⟩
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ε₀ / ((n : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ p + (ε₀ / ((n : ℝ) + 2)) • w) Filter.atTop (nhds p) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      simpa using (tendsto_const_nhds (x := p i)).add (hdiv.mul (tendsto_const_nhds (x := w i)))
  refine (isCompact_closedZonotope N).isClosed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun n ↦ hmem _ (by positivity) ?_)
  exact div_lt_self hε₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem halfOpenParallelepiped_subset_closedZonotope {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) : halfOpenParallelepiped N w ⊆ closedZonotope N :=
  halfOpenZonotope_subset_closedZonotope N w

theorem convex_halfOpenZonotope {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (w : Fin d → ℝ) :
    Convex ℝ (halfOpenZonotope N w) := by
  rintro p ⟨ε₁, hε₁, hp⟩ q ⟨ε₂, hε₂, hq⟩ a b ha hb hab
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε_lt ↦ ?_⟩
  have hconv := convex_closedZonotope N
    (hp ε hε (lt_of_lt_of_le hε_lt (min_le_left _ _)))
    (hq ε hε (lt_of_lt_of_le hε_lt (min_le_right _ _))) ha hb hab
  have hlin : a • (p + ε • w) + b • (q + ε • w) = a • p + b • q + ε • w := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (p i + ε * w i) + b * (q i + ε * w i)
        = a * p i + b * q i + (a + b) * (ε * w i) := by ring
      _ = a * p i + b * q i + ε * w i := by rw [hab, one_mul]
  rwa [hlin] at hconv

theorem isBounded_halfOpenParallelepiped {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    Bornology.IsBounded (halfOpenParallelepiped N w) :=
  (isBounded_closedZonotope N).subset (halfOpenParallelepiped_subset_closedZonotope N w)

/-- Half-open unit coordinate box determined by `c : Fin d → ℝ`: coordinate `i` lies in `(0, 1]`
when `c i < 0` and in `[0, 1)` when `0 < c i`. -/
def halfOpenCoordBox {d : ℕ} (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i, (c i < 0 → 0 < x i ∧ x i ≤ 1) ∧ (0 < c i → 0 ≤ x i ∧ x i < 1)}

theorem halfOpenCoordBox_def {d : ℕ} (c : Fin d → ℝ) :
    halfOpenCoordBox c =
      {x | ∀ i, (c i < 0 → 0 < x i ∧ x i ≤ 1) ∧ (0 < c i → 0 ≤ x i ∧ x i < 1)} := rfl
@[simp] theorem mem_halfOpenCoordBox_iff {d : ℕ} (c x : Fin d → ℝ) :
    x ∈ halfOpenCoordBox c ↔
      ∀ i, (c i < 0 → 0 < x i ∧ x i ≤ 1) ∧ (0 < c i → 0 ≤ x i ∧ x i < 1) := Iff.rfl

private theorem exists_pos_forall_le_fin {d : ℕ} (δ : Fin d → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ ε₀ > 0, ∀ i : Fin d, ε₀ ≤ δ i := by
  suffices ∀ s : Finset (Fin d), ∃ ε₀ > 0, ∀ i ∈ s, ε₀ ≤ δ i by
    obtain ⟨ε₀, hε₀, hall⟩ := this Finset.univ
    exact ⟨ε₀, hε₀, fun i ↦ hall i (Finset.mem_univ i)⟩
  intro s; induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
      obtain ⟨ε₀, hε₀, hall⟩ := ih
      refine ⟨min ε₀ (δ a), lt_min hε₀ (hδ a), fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hall i his)

/-- Explicit coordinate description of $\Pi(N)$ when `N` is invertible and `w` is column-generic. -/
theorem halfOpenParallelepiped_eq_of_isUnit_det {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hw : IsColGeneric N w) (hN : IsUnit N.det) :
    halfOpenParallelepiped N w = (N *ᵥ ·) '' halfOpenCoordBox (N⁻¹ *ᵥ w) := by
  have hc : ∀ i : Fin d, (N⁻¹ *ᵥ w) i ≠ 0 :=
    (isColGeneric_iff_inv_mulVec_ne_zero N hN w).mp hw
  have hmem_closed : ∀ y : Fin d → ℝ, N *ᵥ y ∈ closedZonotope N ↔ ∀ i, 0 ≤ y i ∧ y i ≤ 1 := by
    intro y; rw [mem_closedZonotope_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    have heq : x = y := by rw [← nonsing_inv_mulVec N x hN, hxy, nonsing_inv_mulVec N y hN]
    rwa [← heq]
  ext p; constructor
  · intro hp
    let y : Fin d → ℝ := N⁻¹ *ᵥ p
    have hNy : N *ᵥ y = p := mulVec_nonsing_inv N p hN
    have hy_Icc : ∀ i, 0 ≤ y i ∧ y i ≤ 1 :=
      (hmem_closed y).mp (by rw [hNy]; exact halfOpenParallelepiped_subset_closedZonotope N w hp)
    obtain ⟨ε₀, hε₀, hshift⟩ := hp
    refine ⟨y, fun i ↦ ?_, hNy⟩
    have hmid : p + (ε₀ / 2) • w = N *ᵥ (y + (ε₀ / 2) • (N⁻¹ *ᵥ w)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hNy, mulVec_nonsing_inv N w hN]
    have hi_mid := ((hmem_closed _).mp (hmid ▸ hshift (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀))) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi_mid
    exact ⟨fun hneg ↦ ⟨by linarith [mul_neg_of_pos_of_neg (half_pos hε₀) hneg, hi_mid.1],
        (hy_Icc i).2⟩,
      fun hpos ↦ ⟨(hy_Icc i).1, by linarith [mul_pos (half_pos hε₀) hpos, hi_mid.2]⟩⟩
  · rintro ⟨y, hy, rfl⟩
    let δ : Fin d → ℝ := fun i ↦
      if (N⁻¹ *ᵥ w) i < 0 then y i / -((N⁻¹ *ᵥ w) i) else (1 - y i) / (N⁻¹ *ᵥ w) i
    have hδ : ∀ i : Fin d, 0 < δ i := fun i ↦ by
      dsimp only [δ]; rcases lt_or_gt_of_ne (hc i) with hneg | hpos
      · rw [ite_eq_left hneg]; exact div_pos ((hy i).1 hneg).1 (neg_pos.mpr hneg)
      · rw [ite_eq_right (not_lt_of_gt hpos)]
        exact div_pos (sub_pos.mpr ((hy i).2 hpos).2) hpos
    obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_forall_le_fin δ hδ
    refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
    have hshift : N *ᵥ y + ε • w = N *ᵥ (y + ε • (N⁻¹ *ᵥ w)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_nonsing_inv N w hN]
    rw [hshift, hmem_closed]; intro i
    have hε_δ : ε < δ i := lt_of_lt_of_le hε_lt (hle i)
    dsimp only [δ] at hε_δ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne (hc i) with hneg | hpos
    · have hyi := (hy i).1 hneg; rw [ite_eq_left hneg] at hε_δ
      have hmul : ε * -((N⁻¹ *ᵥ w) i) < y i := (lt_div_iff₀ (neg_pos.mpr hneg)).mp hε_δ
      exact ⟨by linarith, by linarith [mul_neg_of_pos_of_neg hε hneg, hyi.2]⟩
    · have hyi := (hy i).2 hpos; rw [ite_eq_right (not_lt_of_gt hpos)] at hε_δ
      have hmul : ε * (N⁻¹ *ᵥ w) i < 1 - y i := (lt_div_iff₀ hpos).mp hε_δ
      exact ⟨by linarith [mul_pos hε hpos, hyi.1], by linarith⟩

theorem mem_halfOpenParallelepiped_iff_of_isUnit_det {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hw : IsColGeneric N w) (hN : IsUnit N.det) (p : Fin d → ℝ) :
    p ∈ halfOpenParallelepiped N w ↔
      ∃ x ∈ halfOpenCoordBox (N⁻¹ *ᵥ w), ∑ i : Fin d, x i • N.col i = p := by
  rw [halfOpenParallelepiped_eq_of_isUnit_det hw hN, Set.mem_image]; simp_rw [mulVec_eq_sum_col]

/-- When `0 < d`, `w` is column-generic for `N`, and `N` is not invertible, $\Pi(N) = \emptyset$. -/
theorem halfOpenParallelepiped_eq_empty_of_not_isUnit_det {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hd : 0 < d) (hw : IsColGeneric N w) (hN : ¬ IsUnit N.det) :
    halfOpenParallelepiped N w = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro p hp
  obtain ⟨x₀, hx₀⟩ := (mem_closedZonotope_iff N p).mp
    (halfOpenParallelepiped_subset_closedZonotope N w hp)
  obtain ⟨ε₀, hε₀, hshift⟩ := hp
  obtain ⟨x₁, hx₁⟩ := (mem_closedZonotope_iff N _).mp
    (hshift (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀))
  have hsmul_mem : (ε₀ / 2) • w ∈ LinearMap.range N.mulVecLin := by
    simpa using (LinearMap.range N.mulVecLin).sub_mem ⟨x₁, hx₁.2⟩ ⟨x₀, hx₀.2⟩
  have hw_mem : w ∈ LinearMap.range N.mulVecLin := by
    have := (LinearMap.range N.mulVecLin).smul_mem (ε₀ / 2)⁻¹ hsmul_mem
    rwa [inv_smul_smul₀ (ne_of_gt (half_pos hε₀))] at this
  exact notMem_range_mulVecLin_of_isColGeneric hd hw hN hw_mem

/-- Every point $p \in \mathbb{R}^d$ lies in a unique integer-column translate
$\Pi(N) + N\mathbf{z}$ of a nondegenerate half-open parallelepiped $\Pi(N)$. -/
theorem existsUnique_mem_halfOpenParallelepiped_add {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hN : IsUnit N.det) (hw : IsColGeneric N w) (p : Fin d → ℝ) :
    ∃! z : Fin d → ℤ, p ∈ (· + N *ᵥ intVec z) '' halfOpenParallelepiped N w := by
  have hc : ∀ i : Fin d, (N⁻¹ *ᵥ w) i ≠ 0 :=
    (isColGeneric_iff_inv_mulVec_ne_zero N hN w).mp hw
  have hmem_iff : ∀ z : Fin d → ℤ,
      p ∈ (· + N *ᵥ intVec z) '' halfOpenParallelepiped N w ↔
        N⁻¹ *ᵥ p - intVec z ∈ halfOpenCoordBox (N⁻¹ *ᵥ w) := by
    intro z; rw [halfOpenParallelepiped_eq_of_isUnit_det hw hN]; constructor
    · rintro ⟨q, ⟨x, hx, rfl⟩, hqp⟩; dsimp only at hqp
      have hxy : x + intVec z = N⁻¹ *ᵥ p := by
        rw [← nonsing_inv_mulVec N (x + intVec z) hN, Matrix.mulVec_add, hqp]
      rwa [← eq_sub_of_add_eq hxy]
    · intro hz; refine ⟨N *ᵥ (N⁻¹ *ᵥ p - intVec z), ⟨N⁻¹ *ᵥ p - intVec z, hz, rfl⟩, ?_⟩
      dsimp only; rw [← Matrix.mulVec_add, sub_add_cancel, mulVec_nonsing_inv N p hN]
  let z₀ : Fin d → ℤ := fun i ↦
    if (N⁻¹ *ᵥ w) i < 0 then ⌈(N⁻¹ *ᵥ p) i⌉ - 1 else ⌊(N⁻¹ *ᵥ p) i⌋
  have hz₀_mem : N⁻¹ *ᵥ p - intVec z₀ ∈ halfOpenCoordBox (N⁻¹ *ᵥ w) := by
    intro i; simp only [Pi.sub_apply, intVec_apply]; refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
    · dsimp only [z₀]; rw [ite_eq_left hneg, Int.cast_sub, Int.cast_one]
      exact ⟨by linarith [Int.ceil_lt_add_one ((N⁻¹ *ᵥ p) i)],
        by linarith [Int.le_ceil ((N⁻¹ *ᵥ p) i)]⟩
    · dsimp only [z₀]; rw [ite_eq_right (not_lt_of_gt hpos)]
      exact ⟨by linarith [Int.floor_le ((N⁻¹ *ᵥ p) i)],
        by linarith [Int.lt_floor_add_one ((N⁻¹ *ᵥ p) i)]⟩
  refine ⟨z₀, (hmem_iff z₀).mpr hz₀_mem, fun z hz ↦ ?_⟩
  have hz' := (hmem_iff z).mp hz; ext i
  have hdiff : -1 < ((z i - z₀ i : ℤ) : ℝ) ∧ ((z i - z₀ i : ℤ) : ℝ) < 1 := by
    rcases lt_or_gt_of_ne (hc i) with hneg | hpos
    · have h1 := (hz' i).1 hneg; have h2 := (hz₀_mem i).1 hneg
      simp only [Pi.sub_apply, intVec_apply] at h1 h2; push_cast; exact ⟨by linarith, by linarith⟩
    · have h1 := (hz' i).2 hpos; have h2 := (hz₀_mem i).2 hpos
      simp only [Pi.sub_apply, intVec_apply] at h1 h2; push_cast; exact ⟨by linarith, by linarith⟩
  have hlt₁ : (-1 : ℤ) < z i - z₀ i := by exact_mod_cast hdiff.1
  have hlt₂ : z i - z₀ i < 1 := by exact_mod_cast hdiff.2
  omega

theorem iUnion_halfOpenParallelepiped_add_eq_univ {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hN : IsUnit N.det) (hw : IsColGeneric N w) :
    (⋃ z : Fin d → ℤ, (· + N *ᵥ intVec z) '' halfOpenParallelepiped N w) = Set.univ := by
  ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact (existsUnique_mem_halfOpenParallelepiped_add hN hw p).exists

theorem pairwise_disjoint_halfOpenParallelepiped_add {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hN : IsUnit N.det) (hw : IsColGeneric N w) :
    Pairwise (Disjoint on fun z : Fin d → ℤ ↦
      (· + N *ᵥ intVec z) '' halfOpenParallelepiped N w) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hne ((existsUnique_mem_halfOpenParallelepiped_add hN hw p).unique hp₁ hp₂)

/-- Integer-valued indicator function $\mathbbm{1}_S(p) \in \{0, 1\}$ of a subset `S : Set α`. -/
noncomputable def supportInd {α : Type*} (S : Set α) (p : α) : ℤ := S.indicator 1 p

theorem supportInd_def {α : Type*} (S : Set α) (p : α) : supportInd S p = S.indicator 1 p := rfl
@[simp] theorem supportInd_of_mem {α : Type*} {S : Set α} {p : α} (hp : p ∈ S) :
    supportInd S p = 1 := Set.indicator_of_mem hp 1
@[simp] theorem supportInd_of_notMem {α : Type*} {S : Set α} {p : α} (hp : p ∉ S) :
    supportInd S p = 0 := Set.indicator_of_notMem hp 1
theorem supportInd_nonneg {α : Type*} (S : Set α) (p : α) : 0 ≤ supportInd S p := by
  by_cases hp : p ∈ S <;> simp [hp]
theorem supportInd_le_one {α : Type*} (S : Set α) (p : α) : supportInd S p ≤ 1 := by
  by_cases hp : p ∈ S <;> simp [hp]

/-- An indexed family `S : ι → Set α` partitions `Set.univ` into pairwise disjoint sets if and only
if the infinite sum of integer support indicators equals `1` at every point. -/
theorem tiling_iff_tsum_supportInd_eq_one {ι α : Type*} (S : ι → Set α) :
    ((⋃ i, S i) = Set.univ ∧ Pairwise (Disjoint on S)) ↔
      ∀ p : α, (∑' i, supportInd (S i) p) = 1 := by
  constructor
  · rintro ⟨huniv, hdisj⟩ p
    obtain ⟨i₀, hi₀⟩ : ∃ i, p ∈ S i := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ p)
    rw [tsum_eq_single i₀]
    · exact supportInd_of_mem hi₀
    · exact fun j hj ↦ supportInd_of_notMem fun hpj ↦ Set.disjoint_left.mp (hdisj hj) hpj hi₀
  · intro hsum
    refine ⟨?_, fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_⟩
    · ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_contra! hnone; have := hsum p; simp [hnone] at this
    · classical
      have htsum := hsum p
      by_cases hsumm : Summable fun i ↦ supportInd (S i) p
      · have hfin : {i : ι | supportInd (S i) p ≠ 0}.Finite :=
          hsumm.tendsto_cofinite_zero (IsOpen.mem_nhds (isOpen_discrete ({0} : Set ℤ)) rfl)
        let F : Finset ι := hfin.toFinset
        have hF : ∀ i ∉ F, supportInd (S i) p = 0 := fun i hi ↦ by
          by_contra hne0; exact hi (hfin.mem_toFinset.mpr hne0)
        have hpair_sub : ({i₁, i₂} : Finset ι) ⊆ F := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hfin.mem_toFinset.mpr (by simp [hp₁])
          · exact (Finset.mem_singleton.mp hx') ▸ hfin.mem_toFinset.mpr (by simp [hp₂])
        have hle : (2 : ℤ) ≤ ∑ i ∈ F, supportInd (S i) p := by
          calc (2 : ℤ) = ∑ i ∈ ({i₁, i₂} : Finset ι), supportInd (S i) p := by
                rw [Finset.sum_pair hne, supportInd_of_mem hp₁, supportInd_of_mem hp₂]; norm_num
            _ ≤ ∑ i ∈ F, supportInd (S i) p :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun i _ _ ↦ supportInd_nonneg _ _
        rw [tsum_eq_sum hF] at htsum; omega
      · rw [tsum_eq_zero_of_not_summable hsumm] at htsum; exact zero_ne_one htsum

theorem tsum_supportInd_halfOpenParallelepiped_add_eq_one {d : ℕ}
    {N : Matrix (Fin d) (Fin d) ℝ} {w : Fin d → ℝ}
    (hN : IsUnit N.det) (hw : IsColGeneric N w) (p : Fin d → ℝ) :
    (∑' z : Fin d → ℤ,
      supportInd ((· + N *ᵥ intVec z) '' halfOpenParallelepiped N w) p) = 1 :=
  (tiling_iff_tsum_supportInd_eq_one _).mp
    ⟨iUnion_halfOpenParallelepiped_add_eq_univ hN hw,
      pairwise_disjoint_halfOpenParallelepiped_add hN hw⟩ p

/-- Local finiteness of lattice translates: for invertible `M` and bounded sets `B` and `K`, only
finitely many integer vectors `z` satisfy $((B + M\mathbf{z}) \cap K) \ne \emptyset$. -/
theorem finite_intVec_translates_inter_of_isBounded {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {B K : Set (Fin d → ℝ)} (hM : IsUnit M.det) (hB : Bornology.IsBounded B)
    (hK : Bornology.IsBounded K) :
    {z : Fin d → ℤ | (((· + M *ᵥ intVec z) '' B) ∩ K).Nonempty}.Finite := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hB hK
  obtain ⟨R₁, hR₁⟩ := hB; obtain ⟨R₂, hR₂⟩ := hK
  set R : ℝ := max (0 : ℝ) (|R₁| + |R₂|)
  set C : ℝ := ∑ row : Fin d, ∑ j : Fin d, |M⁻¹ row j|
  let N : ℤ := ⌈C * R⌉
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-N) N).subset fun z hz ↦ ?_
  obtain ⟨p, ⟨⟨b, hb, rfl⟩, hpK⟩⟩ := hz
  have hb_norm : ‖b‖ ≤ |R₁| := le_trans (mem_closedBall_zero_iff.mp (hR₁ hb)) (le_abs_self R₁)
  have hp_norm : ‖b + M *ᵥ intVec z‖ ≤ |R₂| :=
    le_trans (mem_closedBall_zero_iff.mp (hR₂ hpK)) (le_abs_self R₂)
  have hMz_norm : ‖M *ᵥ intVec z‖ ≤ R := by
    have h1 : ‖M *ᵥ intVec z‖ = ‖(b + M *ᵥ intVec z) - b‖ := by abel_nf
    have h2 : |R₂| + |R₁| ≤ R := by rw [add_comm]; exact le_max_right (0 : ℝ) (|R₁| + |R₂|)
    exact le_trans (h1 ▸ norm_sub_le _ _) (le_trans (add_le_add hp_norm hb_norm) h2)
  have hz_eq : intVec z = M⁻¹ *ᵥ (M *ᵥ intVec z) := (nonsing_inv_mulVec M (intVec z) hM).symm
  intro i _
  have hrow_le : ∑ j : Fin d, |M⁻¹ i j| ≤ C :=
    Finset.single_le_sum (f := fun row : Fin d ↦ ∑ j : Fin d, |M⁻¹ row j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hzi_abs : |(z i : ℝ)| ≤ C * R := by
    have hval : (z i : ℝ) = ∑ j : Fin d, M⁻¹ i j * (M *ᵥ intVec z) j := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hz_eq i
    rw [hval]
    calc |∑ j : Fin d, M⁻¹ i j * (M *ᵥ intVec z) j|
        ≤ ∑ j : Fin d, |M⁻¹ i j * (M *ᵥ intVec z) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |M⁻¹ i j| * |(M *ᵥ intVec z) j| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin d, |M⁻¹ i j| * R := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (le_trans (norm_le_pi_norm (M *ᵥ intVec z) j) hMz_norm) (abs_nonneg _)
      _ = (∑ j : Fin d, |M⁻¹ i j|) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ C * R := mul_le_mul_of_nonneg_right hrow_le (le_max_left (0 : ℝ) (|R₁| + |R₂|))
  have hbounds := abs_le.mp (le_trans hzi_abs (Int.le_ceil _))
  exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩

section Tiles
variable {r k : ℕ}

/-- The `(z, σ)`-tile $\mathcal{T}(\mathbf{z}, \sigma) = \Pi(S_\sigma(M)) + M\mathbf{z}$. -/
def tile (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r) : Set (Fin (r + k) → ℝ) :=
  (· + M *ᵥ intVec z) '' halfOpenParallelepiped (fragmentMatrix M σ) w

theorem tile_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r) :
    tile M w z σ = (· + M *ᵥ intVec z) '' halfOpenParallelepiped (fragmentMatrix M σ) w := rfl
@[simp] theorem tile_zero (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    tile M w 0 σ = halfOpenParallelepiped (fragmentMatrix M σ) w := by ext p; simp [tile_def]

theorem mem_tile_add_intVec_iff (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (z z₀ : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r)
    (p : Fin (r + k) → ℝ) :
    p + M *ᵥ intVec z₀ ∈ tile M w (z + z₀) σ ↔ p ∈ tile M w z σ := by
  simp only [tile_def, Set.mem_image, intVec_add, Matrix.mulVec_add, ← add_assoc]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ ⟨q, hq, add_right_cancel heq⟩,
    fun ⟨q, hq, heq⟩ ↦ ⟨q, hq, congrArg (· + M *ᵥ intVec z₀) heq⟩⟩

/-- Index type for positive tiles $\mathbf{T}^+(M)$ ($\det(S_\sigma(M)) > 0$). -/
abbrev PosTileIndex (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) : Type :=
  (Fin (r + k) → ℤ) × {σ : Set.powersetCard (Fin (r + k)) r // 0 < (fragmentMatrix M σ).det}

/-- Index type for negative tiles $\mathbf{T}^-(M)$ ($\det(S_\sigma(M)) < 0$). -/
abbrev NegTileIndex (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) : Type :=
  (Fin (r + k) → ℤ) × {σ : Set.powersetCard (Fin (r + k)) r // (fragmentMatrix M σ).det < 0}

/-- Index type for active tiles $\mathbf{T}(M)$ ($\det(S_\sigma(M)) \ne 0$). -/
abbrev ActiveTileIndex (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) : Type :=
  (Fin (r + k) → ℤ) × {σ : Set.powersetCard (Fin (r + k)) r // (fragmentMatrix M σ).det ≠ 0}

/-- Positive tile indexed by `idx : PosTileIndex M`. -/
def posTile (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (idx : PosTileIndex M) : Set (Fin (r + k) → ℝ) := tile M w idx.1 idx.2.val

/-- Negative tile indexed by `idx : NegTileIndex M`. -/
def negTile (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (idx : NegTileIndex M) : Set (Fin (r + k) → ℝ) := tile M w idx.1 idx.2.val

/-- Active (nondegenerate) tile indexed by `idx : ActiveTileIndex M`. -/
def activeTile (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (idx : ActiveTileIndex M) : Set (Fin (r + k) → ℝ) := tile M w idx.1 idx.2.val

theorem posTile_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (idx : PosTileIndex M) : posTile M w idx = tile M w idx.1 idx.2.val := rfl
theorem negTile_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (idx : NegTileIndex M) : negTile M w idx = tile M w idx.1 idx.2.val := rfl
theorem activeTile_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (idx : ActiveTileIndex M) : activeTile M w idx = tile M w idx.1 idx.2.val := rfl

/-- Canonical equivalence $\mathbf{T}^+(M) \uplus \mathbf{T}^-(M) \simeq \mathbf{T}(M)$. -/
noncomputable def posSumNegEquivActive (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) :
    PosTileIndex M ⊕ NegTileIndex M ≃ ActiveTileIndex M where
  toFun
    | .inl idx => (idx.1, ⟨idx.2.val, ne_of_gt idx.2.prop⟩)
    | .inr idx => (idx.1, ⟨idx.2.val, ne_of_lt idx.2.prop⟩)
  invFun idx := by
    classical
    exact if h : 0 < (fragmentMatrix M idx.2.val).det then .inl (idx.1, ⟨idx.2.val, h⟩)
    else .inr (idx.1, ⟨idx.2.val, lt_of_le_of_ne (not_lt.mp h) idx.2.prop⟩)
  left_inv x := by
    rcases x with ⟨z, σ, hσ⟩ | ⟨z, σ, hσ⟩
    · simp [hσ]
    · simp [not_lt.mpr (le_of_lt hσ)]
  right_inv idx := by
    rcases idx with ⟨z, σ, hσ⟩; by_cases h : 0 < (fragmentMatrix M σ).det <;> simp [h]

@[simp] theorem posSumNegEquivActive_inl (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (idx : PosTileIndex M) :
    posSumNegEquivActive M (.inl idx) = (idx.1, ⟨idx.2.val, ne_of_gt idx.2.prop⟩) := rfl
@[simp] theorem posSumNegEquivActive_inr (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (idx : NegTileIndex M) :
    posSumNegEquivActive M (.inr idx) = (idx.1, ⟨idx.2.val, ne_of_lt idx.2.prop⟩) := rfl

private theorem finite_tile_subtype_inter_of_isBounded {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {P : Set.powersetCard (Fin (r + k)) r → Prop} {K : Set (Fin (r + k) → ℝ)}
    (w : Fin (r + k) → ℝ) (hM : IsUnit M.det) (hK : Bornology.IsBounded K) :
    {idx : (Fin (r + k) → ℤ) × {σ // P σ} | (tile M w idx.1 idx.2.val ∩ K).Nonempty}.Finite := by
  have hfin : ∀ σ : {σ // P σ}, {z | (tile M w z σ.val ∩ K).Nonempty}.Finite := fun σ ↦
    finite_intVec_translates_inter_of_isBounded hM
      (isBounded_halfOpenParallelepiped (fragmentMatrix M σ.val) w) hK
  exact (Set.finite_iUnion fun σ ↦ (hfin σ).image (fun z ↦ (z, σ))).subset
    fun idx hidx ↦ Set.mem_iUnion.mpr ⟨idx.2, idx.1, hidx, rfl⟩

theorem finite_posTile_inter_of_isBounded {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {K : Set (Fin (r + k) → ℝ)} (w : Fin (r + k) → ℝ) (hM : IsUnit M.det)
    (hK : Bornology.IsBounded K) :
    {idx : PosTileIndex M | (posTile M w idx ∩ K).Nonempty}.Finite :=
  finite_tile_subtype_inter_of_isBounded w hM hK

theorem finite_negTile_inter_of_isBounded {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {K : Set (Fin (r + k) → ℝ)} (w : Fin (r + k) → ℝ) (hM : IsUnit M.det)
    (hK : Bornology.IsBounded K) :
    {idx : NegTileIndex M | (negTile M w idx ∩ K).Nonempty}.Finite :=
  finite_tile_subtype_inter_of_isBounded w hM hK

theorem finite_posTile_containing {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) (hM : IsUnit M.det) (p : Fin (r + k) → ℝ) :
    {idx : PosTileIndex M | p ∈ posTile M w idx}.Finite :=
  (finite_posTile_inter_of_isBounded w hM (Bornology.isBounded_singleton (x := p))).subset
    fun _ hp ↦ ⟨p, hp, rfl⟩

theorem finite_negTile_containing {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) (hM : IsUnit M.det) (p : Fin (r + k) → ℝ) :
    {idx : NegTileIndex M | p ∈ negTile M w idx}.Finite :=
  (finite_negTile_inter_of_isBounded w hM (Bornology.isBounded_singleton (x := p))).subset
    fun _ hp ↦ ⟨p, hp, rfl⟩

theorem summable_supportInd_posTile {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) (hM : IsUnit M.det) (p : Fin (r + k) → ℝ) :
    Summable fun idx : PosTileIndex M ↦ supportInd (posTile M w idx) p := by
  classical
  have hfin := finite_posTile_containing w hM p
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun _ hnot ↦
    supportInd_of_notMem fun hp ↦ hnot (hfin.mem_toFinset.mpr hp)

theorem summable_supportInd_negTile {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) (hM : IsUnit M.det) (p : Fin (r + k) → ℝ) :
    Summable fun idx : NegTileIndex M ↦ supportInd (negTile M w idx) p := by
  classical
  have hfin := finite_negTile_containing w hM p
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun _ hnot ↦
    supportInd_of_notMem fun hp ↦ hnot (hfin.mem_toFinset.mpr hp)

/-- Net signed tile count $f(\mathbf{p}) = \sum_{T \in \mathbf{T}^+(M)} \mathbbm{1}_T(\mathbf{p}) -
\sum_{T \in \mathbf{T}^-(M)} \mathbbm{1}_T(\mathbf{p})$. -/
noncomputable def signedTileCount (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (p : Fin (r + k) → ℝ) : ℤ :=
  (∑' idx : PosTileIndex M, supportInd (posTile M w idx) p) -
    (∑' idx : NegTileIndex M, supportInd (negTile M w idx) p)

theorem signedTileCount_def (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (p : Fin (r + k) → ℝ) :
    signedTileCount M w p =
      (∑' idx : PosTileIndex M, supportInd (posTile M w idx) p) -
        (∑' idx : NegTileIndex M, supportInd (negTile M w idx) p) := rfl

theorem signedTileCount_eq_finset_sum {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) (p : Fin (r + k) → ℝ)
    (Spos : Finset (PosTileIndex M)) (Sneg : Finset (NegTileIndex M))
    (hpos : ∀ idx ∉ Spos, p ∉ posTile M w idx) (hneg : ∀ idx ∉ Sneg, p ∉ negTile M w idx) :
    signedTileCount M w p =
      (∑ idx ∈ Spos, supportInd (posTile M w idx) p) -
        (∑ idx ∈ Sneg, supportInd (negTile M w idx) p) := by
  rw [signedTileCount_def,
    tsum_eq_sum fun idx h ↦ supportInd_of_notMem (hpos idx h),
    tsum_eq_sum fun idx h ↦ supportInd_of_notMem (hneg idx h)]

@[simp] theorem signedTileCount_add_mulVec_intVec (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (p : Fin (r + k) → ℝ) (z₀ : Fin (r + k) → ℤ) :
    signedTileCount M w (p + M *ᵥ intVec z₀) = signedTileCount M w p := by
  rw [signedTileCount_def, signedTileCount_def]
  let ePos : PosTileIndex M ≃ PosTileIndex M := (Equiv.addRight z₀).prodCongr (Equiv.refl _)
  let eNeg : NegTileIndex M ≃ NegTileIndex M := (Equiv.addRight z₀).prodCongr (Equiv.refl _)
  congr 1
  · rw [← ePos.tsum_eq]; refine tsum_congr fun idx ↦ ?_
    have hiff : p + M *ᵥ intVec z₀ ∈ posTile M w (ePos idx) ↔ p ∈ posTile M w idx :=
      mem_tile_add_intVec_iff M w idx.1 z₀ idx.2.val p
    by_cases hp : p ∈ posTile M w idx
    · rw [supportInd_of_mem (hiff.mpr hp), supportInd_of_mem hp]
    · rw [supportInd_of_notMem (mt hiff.mp hp), supportInd_of_notMem hp]
  · rw [← eNeg.tsum_eq]; refine tsum_congr fun idx ↦ ?_
    have hiff : p + M *ᵥ intVec z₀ ∈ negTile M w (eNeg idx) ↔ p ∈ negTile M w idx :=
      mem_tile_add_intVec_iff M w idx.1 z₀ idx.2.val p
    by_cases hp : p ∈ negTile M w idx
    · rw [supportInd_of_mem (hiff.mpr hp), supportInd_of_mem hp]
    · rw [supportInd_of_notMem (mt hiff.mp hp), supportInd_of_notMem hp]

end Tiles

end Papers.arxiv_2307_07900
