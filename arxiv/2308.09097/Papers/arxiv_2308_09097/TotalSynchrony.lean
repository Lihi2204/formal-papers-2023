module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PoincareGradient
public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2308_09097.AdditiveNetworks
public import Papers.arxiv_2308_09097.Defs
public import Papers.arxiv_2308_09097.LaplacianMaps

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Limit Sets and Total Synchrony Stability (Sections 5.0 and 5.1)

Formalization of Section 5.0 (Lemma 5.1) and Subsection 5.1 (Lemma 5.2 and Theorem 5.3) of
Tiago Amorim and Miriam Manoel, *Synchrony patterns in Laplacian networks* (`arXiv:2308.09097`,
`Laplacian_network.tex`, lines 566–625), proved under standard Lean
axioms.

## Main declarations

- **Section 5.0 — Limit Sets of Laplacian Maps**:
  `eq_zero_of_mem_omegaLimitSet_of_isLaplacianMap`,
  `eq_zero_of_mem_alphaLimitSet_of_isLaplacianMap`.
- **Section 5.1 — Total Synchrony Subspace and Lyapunov Stability**:
  `totalSyncSet`, `syncProj`, `syncHypercylinder`, `additiveSyncField`,
  `infDist_totalSyncSet_eq_norm_sub_syncProj`,
  `eq_additiveSyncField_of_isHomogeneous_of_exists_eq_zero`,
  `abs_sub_lt_of_mem_syncHypercylinder`, `syncHypercylinder_maximal`,
  `inner_additiveSyncField_eq`, `inner_additiveSyncField_syncProj`,
  `inner_additiveSyncField_sub_syncProj_neg`,
  `isForwardInvariant_syncHypercylinder`, `isForwardInvariantOn_syncHypercylinder`,
  `additiveSyncField_eq_zero_iff_mem_totalSyncSet`,
  `isSetAsympStableOn_totalSyncSet`, `exists_globalForwardODESol_and_tendsto_syncProj`.

## Source correspondence

- `Laplacian_network.tex`:
  - Section 5.0 (`\label{sec:examples}`, Lemma 5.1, lines 574–580):
    `eq_zero_of_mem_omegaLimitSet_of_isLaplacianMap`,
    `eq_zero_of_mem_alphaLimitSet_of_isLaplacianMap`.
  - Subsection 5.1 (`\label{subsec:total synchronies}`, lines 586–625):
    - Zero-drift reduction on homogeneous networks (line 590) and sign condition `(5.1)`
      (`\label{condition on phi}`, line 593): `additiveSyncField`,
      `eq_additiveSyncField_of_isHomogeneous_of_exists_eq_zero`.
    - Maximal open hypercylinder `Ω` around `Δ` (line 597): `syncHypercylinder`,
      `abs_sub_lt_of_mem_syncHypercylinder`, `syncHypercylinder_maximal`.
    - Lemma 5.2 (`\label{lemaOmega}`, lines 599–603) and inner-product identity `(5.2)`
      (`\label{eq06}`, lines 617–620): `inner_additiveSyncField_eq`,
      `isForwardInvariant_syncHypercylinder`, `additiveSyncField_eq_zero_iff_mem_totalSyncSet`.
    - Theorem 5.3 (`\label{maintheo2}`, lines 609–613): `isSetAsympStableOn_totalSyncSet`,
      `exists_globalForwardODESol_and_tendsto_syncProj`.

## Formalization Notes

None. (For Lemma 5.2(i), flow invariance holds on the maximal open Euclidean hypercylinder
`syncHypercylinder C ε` defined by `‖x - syncProj x‖ < ε / √2`, which satisfies
`|x_d - x_c| < ε` for all cells.)
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

open scoped InnerProductSpace
open Filter Topology Set

/-! ### 1. Limit Sets of Laplacian Maps (Section 5.0) -/

section LimitSets

/-- Every point `p` in the `ω`-limit set of a forward trajectory of a Laplacian map `f` is an
equilibrium point (`f p = 0`). -/
theorem eq_zero_of_mem_omegaLimitSet_of_isLaplacianMap
    {C : Type*} [Fintype C] [DecidableEq C] {f : (C → ℝ) → (C → ℝ)}
    {γ : ℝ → (C → ℝ)} {t₀ : ℝ} {p : C → ℝ}
    (hf : IsLaplacianMap f)
    (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (f (γ t)) (Ici t₀) t)
    (hp : p ∈ ODE.omegaLimitSet γ) : f p = 0 := by
  obtain ⟨V, hV_cd, hV_grad⟩ := exists_contDiff_two_potential_of_isLaplacianMap hf
  exact ODE.eq_zero_of_mem_omegaLimitSet_of_fderiv_single
    hf.continuous (hV_cd.differentiable (by norm_num)) hV_grad hγ hp

/-- Every point `p` in the `α`-limit set of a backward trajectory of a Laplacian map `f` is an
equilibrium point (`f p = 0`). -/
theorem eq_zero_of_mem_alphaLimitSet_of_isLaplacianMap
    {C : Type*} [Fintype C] [DecidableEq C] {f : (C → ℝ) → (C → ℝ)}
    {γ : ℝ → (C → ℝ)} {t₀ : ℝ} {p : C → ℝ}
    (hf : IsLaplacianMap f)
    (hγ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ (f (γ t)) (Iic t₀) t)
    (hp : p ∈ ODE.alphaLimitSet γ) : f p = 0 := by
  obtain ⟨V, hV_cd, hV_grad⟩ := exists_contDiff_two_potential_of_isLaplacianMap hf
  exact ODE.eq_zero_of_mem_alphaLimitSet_of_fderiv_single
    hf.continuous (hV_cd.differentiable (by norm_num)) hV_grad hγ hp

end LimitSets

/-! ### 2. Total Synchrony Subspace and Lyapunov Stability (Section 5.1) -/

section TotalSynchrony

private def sigmaInputEquivEdgeSync {C : Type*} (G : CoupledCellNetwork C) :
    (Σ c : C, G.InputSet c) ≃ G.Edge where
  toFun s := s.2.1
  invFun e := ⟨e.1.2, ⟨e, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
  right_inv _ := rfl

private def edgeRevEquivSync {C : Type*} {G : CoupledCellNetwork C} (hbi : G.IsBidirected) :
    G.Edge ≃ G.Edge where
  toFun e := ⟨(e.1.2, e.1.1), hbi.edge_symm e.2⟩
  invFun e := ⟨(e.1.2, e.1.1), hbi.edge_symm e.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- The total synchrony subspace `Δ = {x : EuclideanSpace ℝ C | ∀ c d, x c = x d}`. -/
def totalSyncSet (C : Type*) : Set (EuclideanSpace ℝ C) :=
  {x | ∀ c d : C, x c = x d}

theorem totalSyncSet_def (C : Type*) :
    totalSyncSet C = {x : EuclideanSpace ℝ C | ∀ c d : C, x c = x d} := rfl

@[simp, grind =]
theorem mem_totalSyncSet_iff {C : Type*} {x : EuclideanSpace ℝ C} :
    x ∈ totalSyncSet C ↔ ∀ c d : C, x c = x d := Iff.rfl

/-- Bridge between `totalSyncSet C` on `EuclideanSpace ℝ C` and
`CoupledCellNetwork.polydiagonal (⊤ : Setoid C) ℝ` on `C → ℝ`. -/
theorem mem_totalSyncSet_iff_mem_polydiagonal_top {C : Type*}
    (x : EuclideanSpace ℝ C) :
    x ∈ totalSyncSet C ↔
      EuclideanSpace.equiv C ℝ x ∈ CoupledCellNetwork.polydiagonal (⊤ : Setoid C) ℝ := by
  simp [Setoid.top_def]

/-- Orthogonal projection onto `totalSyncSet C`, mapping `x` to the constant vector with cell
average `(∑ c, x c) / Fintype.card C`. -/
noncomputable def syncProj {C : Type*} [Fintype C] (x : EuclideanSpace ℝ C) :
    EuclideanSpace ℝ C :=
  WithLp.toLp 2 fun _ ↦ (∑ c : C, x c) / Fintype.card C

theorem syncProj_def {C : Type*} [Fintype C] (x : EuclideanSpace ℝ C) :
    syncProj x = WithLp.toLp 2 fun _ ↦ (∑ c : C, x c) / Fintype.card C := rfl

@[simp, grind =]
theorem syncProj_apply {C : Type*} [Fintype C] (x : EuclideanSpace ℝ C) (c : C) :
    syncProj x c = (∑ a : C, x a) / Fintype.card C := rfl

theorem syncProj_mem_totalSyncSet {C : Type*} [Fintype C] (x : EuclideanSpace ℝ C) :
    syncProj x ∈ totalSyncSet C := fun _ _ ↦ rfl

theorem syncProj_eq_self_iff {C : Type*} [Fintype C] [Nonempty C]
    {x : EuclideanSpace ℝ C} : syncProj x = x ↔ x ∈ totalSyncSet C := by
  refine ⟨fun h ↦ h ▸ syncProj_mem_totalSyncSet x, fun hx ↦ ?_⟩
  ext c
  have hsum : (∑ a : C, x a) = Fintype.card C * x c := by
    have : (∑ a : C, x a) = ∑ _a : C, x c := Finset.sum_congr rfl fun a _ ↦ hx a c
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [syncProj_apply, hsum, mul_div_cancel_left₀ (x c) hcard]

private noncomputable def syncProjCLM (C : Type*) [Fintype C] :
    EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ C :=
  LinearMap.toContinuousLinearMap
    { toFun := syncProj
      map_add' := fun x y ↦ by ext c; simp [syncProj_apply, Finset.sum_add_distrib, add_div]
      map_smul' := fun r x ↦ by
        ext c; simp [syncProj_apply, ← Finset.mul_sum, mul_div_assoc] }

private lemma syncProjCLM_apply {C : Type*} [Fintype C] (x : EuclideanSpace ℝ C) :
    syncProjCLM C x = syncProj x := rfl

private lemma inner_sub_syncProj_eq_zero_of_mem_totalSyncSet {C : Type*} [Fintype C] [Nonempty C]
    (x : EuclideanSpace ℝ C) {y : EuclideanSpace ℝ C} (hy : y ∈ totalSyncSet C) :
    ⟪x - syncProj x, y⟫_ℝ = 0 := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hcard : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PiLp.inner_apply]
  have heq : (∑ i : C, y i * (x i - (∑ a : C, x a) / Fintype.card C)) =
      y c₀ * ∑ i : C, (x i - (∑ a : C, x a) / Fintype.card C) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hy i c₀]
  have hsum0 : (∑ i : C, (x i - (∑ a : C, x a) / Fintype.card C)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard, sub_self]
  change (∑ i : C, y i * (x i - (∑ a : C, x a) / Fintype.card C)) = 0
  rw [heq, hsum0, mul_zero]

private lemma norm_sub_syncProj_le_of_mem_totalSyncSet {C : Type*} [Fintype C] [Nonempty C]
    (x : EuclideanSpace ℝ C) {y : EuclideanSpace ℝ C} (hy : y ∈ totalSyncSet C) :
    ‖x - syncProj x‖ ≤ ‖x - y‖ := by
  have hdiff_mem : syncProj x - y ∈ totalSyncSet C := fun c d ↦ by
    change syncProj x c - y c = syncProj x d - y d
    rw [hy c d]; rfl
  have horth : ⟪x - syncProj x, syncProj x - y⟫_ℝ = 0 :=
    inner_sub_syncProj_eq_zero_of_mem_totalSyncSet x hdiff_mem
  have hsplit : x - y = (x - syncProj x) + (syncProj x - y) := by abel
  have hpyth : ‖x - y‖ ^ 2 = ‖x - syncProj x‖ ^ 2 + ‖syncProj x - y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]; ring
  have hsq : ‖x - syncProj x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hpyth]; linarith [sq_nonneg ‖syncProj x - y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- The metric distance from `x` to `totalSyncSet C` equals `‖x - syncProj x‖`. -/
theorem infDist_totalSyncSet_eq_norm_sub_syncProj {C : Type*} [Fintype C] [Nonempty C]
    (x : EuclideanSpace ℝ C) :
    Metric.infDist x (totalSyncSet C) = ‖x - syncProj x‖ := by
  apply le_antisymm
  · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (syncProj_mem_totalSyncSet x)
  · exact (Metric.le_infDist ⟨0, fun _ _ ↦ rfl⟩).mpr fun y hy ↦ by
      simpa [dist_eq_norm] using norm_sub_syncProj_le_of_mem_totalSyncSet x hy

/-- The open Euclidean hypercylinder `Ω = {x | ‖x - syncProj x‖ < ε / √2}` around
`totalSyncSet C`. -/
def syncHypercylinder (C : Type*) [Fintype C] (ε : ℝ) : Set (EuclideanSpace ℝ C) :=
  {x | ‖x - syncProj x‖ < ε / Real.sqrt 2}

theorem syncHypercylinder_def (C : Type*) [Fintype C] (ε : ℝ) :
    syncHypercylinder C ε = {x : EuclideanSpace ℝ C | ‖x - syncProj x‖ < ε / Real.sqrt 2} := rfl

@[simp, grind =]
theorem mem_syncHypercylinder_iff {C : Type*} [Fintype C] {ε : ℝ} {x : EuclideanSpace ℝ C} :
    x ∈ syncHypercylinder C ε ↔ ‖x - syncProj x‖ < ε / Real.sqrt 2 := Iff.rfl

theorem isOpen_syncHypercylinder (C : Type*) [Fintype C] (ε : ℝ) :
    IsOpen (syncHypercylinder C ε) :=
  isOpen_lt (continuous_id.sub (syncProjCLM C).continuous).norm continuous_const

/-- Every point `x` in `syncHypercylinder C ε` satisfies `|x d - x c| < ε` for all cells `c, d`.
-/
theorem abs_sub_lt_of_mem_syncHypercylinder {C : Type*} [Fintype C] {ε : ℝ}
    {x : EuclideanSpace ℝ C} (hx : x ∈ syncHypercylinder C ε) (c d : C) :
    |x d - x c| < ε := by
  classical
  rw [mem_syncHypercylinder_iff] at hx
  have hε_div_pos : 0 < ε / Real.sqrt 2 := (norm_nonneg _).trans_lt hx
  have hε_pos : 0 < ε := (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr two_pos)).mp hε_div_pos
  by_cases hcd : c = d
  · subst hcd; simpa using hε_pos
  · let u : EuclideanSpace ℝ C := x - syncProj x
    have hudc : x d - x c = u d - u c := by
      change x d - x c = (x d - syncProj x d) - (x c - syncProj x c)
      rw [syncProj_apply, syncProj_apply]; ring
    have hpair_le : u c ^ 2 + u d ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : ({c, d} : Finset C) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg ‖u i‖
      rw [Finset.sum_pair hcd] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hsq_lt : (x d - x c) ^ 2 < ε ^ 2 := by
      have hu_lt : ‖u‖ ^ 2 < (ε / Real.sqrt 2) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε_div_pos])
      have hdiv_sq : 2 * (ε / Real.sqrt 2) ^ 2 = ε ^ 2 := by
        rw [div_pow, Real.sq_sqrt two_pos.le]; ring
      calc (x d - x c) ^ 2
        _ = (u d - u c) ^ 2 := by rw [hudc]
        _ ≤ (u d - u c) ^ 2 + (u d + u c) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = 2 * (u c ^ 2 + u d ^ 2) := by ring
        _ ≤ 2 * ‖u‖ ^ 2 := by linarith
        _ < 2 * (ε / Real.sqrt 2) ^ 2 := by linarith
        _ = ε ^ 2 := hdiv_sq
    have habs := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos hε_pos] at habs

/-- Maximality of `syncHypercylinder C ε`: for any `r : ℝ`, `ε > 0`, and network `G` with at least
one edge, the open cylinder `{x | ‖x - syncProj x‖ < r}` is contained in
`{x | ∀ e : G.Edge, |x e.head - x e.tail| < ε}` if and only if `r ≤ ε / √2`. -/
theorem syncHypercylinder_maximal {C : Type*} [Fintype C] (G : CoupledCellNetwork C)
    [Nonempty G.Edge] {ε r : ℝ} (hε : 0 < ε) :
    ({x : EuclideanSpace ℝ C | ‖x - syncProj x‖ < r} ⊆
        {x : EuclideanSpace ℝ C | ∀ e : G.Edge, |x e.head - x e.tail| < ε}) ↔
      r ≤ ε / Real.sqrt 2 := by
  classical
  constructor
  · intro hsub
    by_contra hgt
    push Not at hgt
    obtain ⟨e₀⟩ := ‹Nonempty G.Edge›
    let c := e₀.tail
    let d := e₀.head
    have hcd : c ≠ d := e₀.tail_ne_head
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    let s : ℝ := (ε / Real.sqrt 2 + r) / 2
    have hs_gt : ε / Real.sqrt 2 < s := by dsimp [s]; linarith
    have hs_lt : s < r := by dsimp [s]; linarith
    have hs_pos : 0 < s := (div_pos hε hsqrt2_pos).trans hs_gt
    let x : EuclideanSpace ℝ C := WithLp.toLp 2 fun i ↦
      if i = d then s / Real.sqrt 2 else if i = c then -(s / Real.sqrt 2) else 0
    have hsum_x : (∑ i : C, x i) = 0 := by
      have hfilter : (∑ i : C, x i) = ∑ i ∈ ({d, c} : Finset C), x i := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hid : i ≠ d := fun h ↦ hi (by simp [h])
        have hic : i ≠ c := fun h ↦ hi (by simp [h])
        simp [x, hid, hic]
      rw [hfilter, Finset.sum_pair hcd.symm]
      simp [x, hcd]
    have hproj_x : syncProj x = 0 := by ext i; simp [syncProj_apply, hsum_x]
    have hnorm_sq : ‖x‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hfilter : (∑ i : C, ‖x i‖ ^ 2) = ∑ i ∈ ({d, c} : Finset C), ‖x i‖ ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hid : i ≠ d := fun h ↦ hi (by simp [h])
        have hic : i ≠ c := fun h ↦ hi (by simp [h])
        simp [x, hid, hic]
      rw [hfilter, Finset.sum_pair hcd.symm]
      simp only [x, ↓reduceIte, hcd, Real.norm_eq_abs, sq_abs]
      rw [neg_sq, div_pow, Real.sq_sqrt two_pos.le]; ring
    have hnorm_x : ‖x - syncProj x‖ = s := by
      rw [hproj_x, sub_zero]
      exact (sq_eq_sq₀ (norm_nonneg x) hs_pos.le).mp hnorm_sq
    have hx_mem : x ∈ {z : EuclideanSpace ℝ C | ‖z - syncProj z‖ < r} := by
      simp [hnorm_x, hs_lt]
    have hedge_lt : |x d - x c| < ε := hsub hx_mem e₀
    have hxdc : x d - x c = s * Real.sqrt 2 := by
      simp only [x, ↓reduceIte, hcd]
      have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
        rw [div_eq_iff hsqrt2_pos.ne', Real.mul_self_sqrt two_pos.le]
      calc s / Real.sqrt 2 - -(s / Real.sqrt 2)
        _ = s * (2 / Real.sqrt 2) := by ring
        _ = s * Real.sqrt 2 := by rw [h2]
    have hge : ε < |x d - x c| := by
      rw [hxdc, abs_of_pos (mul_pos hs_pos hsqrt2_pos)]
      exact (div_lt_iff₀ hsqrt2_pos).mp hs_gt
    linarith
  · intro hr_le x hx e
    exact abs_sub_lt_of_mem_syncHypercylinder (lt_of_lt_of_le hx hr_le) e.tail e.head

/-- Zero-drift (`k = 0`) additive network vector field on `EuclideanSpace ℝ C`:
`(additiveSyncField G φ x)_c = ∑_{e ∈ I(c)} φ_{[e]}(x_{tail(e)} - x_c)`. -/
noncomputable def additiveSyncField {C : Type*} [Fintype C]
    (G : CoupledCellNetwork C) (φ : Quotient G.edgeRel → ℝ → ℝ)
    (x : EuclideanSpace ℝ C) : EuclideanSpace ℝ C :=
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  WithLp.toLp 2 fun c ↦ ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c)

theorem additiveSyncField_def {C : Type*} [Fintype C]
    (G : CoupledCellNetwork C) (φ : Quotient G.edgeRel → ℝ → ℝ) (x : EuclideanSpace ℝ C) :
    let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
    additiveSyncField G φ x =
      WithLp.toLp 2 fun c ↦ ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) :=
  rfl

theorem additiveSyncField_apply {C : Type*} [Fintype C]
    (G : CoupledCellNetwork C) [instIn : ∀ c, Fintype (G.InputSet c)]
    (φ : Quotient G.edgeRel → ℝ → ℝ) (x : EuclideanSpace ℝ C) (c : C) :
    additiveSyncField G φ x c =
      ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) := by
  classical
  change @Finset.sum (G.InputSet c) ℝ _ (@Finset.univ (G.InputSet c) (Fintype.ofFinite _))
      (fun e : G.InputSet c ↦ φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c)) =
    @Finset.sum (G.InputSet c) ℝ _ (@Finset.univ (G.InputSet c) (instIn c))
      (fun e : G.InputSet c ↦ φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c))
  rw [Subsingleton.elim (Fintype.ofFinite (G.InputSet c)) (instIn c)]

private lemma sum_additiveSyncField_eq_zero {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected) {φ : Quotient G.edgeRel → ℝ → ℝ}
    (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u) (x : EuclideanSpace ℝ C) :
    ∑ c : C, additiveSyncField G φ x c = 0 := by
  let _ : Fintype G.Edge := Fintype.ofFinite _
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  have h1 : (∑ c : C, additiveSyncField G φ x c) =
      ∑ e : G.Edge, φ (Quotient.mk G.edgeRel e) (x e.tail - x e.head) := by
    have ha : (∑ c : C, additiveSyncField G φ x c) =
        ∑ c : C, ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) :=
      Finset.sum_congr rfl fun c _ ↦ additiveSyncField_apply G φ x c
    rw [ha]
    let fSig : (Σ c : C, G.InputSet c) → ℝ :=
      fun s ↦ φ (Quotient.mk G.edgeRel s.2.1) (x s.2.1.1.1 - x s.1)
    have hsig : (∑ c : C, ∑ e : G.InputSet c,
        φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c)) = ∑ s : Σ c : C, G.InputSet c, fSig s :=
      (Fintype.sum_sigma fSig).symm
    rw [hsig]
    refine Fintype.sum_equiv (sigmaInputEquivEdgeSync G) fSig
      (fun e ↦ φ (Quotient.mk G.edgeRel e) (x e.tail - x e.head)) fun ⟨c, ⟨e, he⟩⟩ ↦ ?_
    change φ (Quotient.mk G.edgeRel e) (x e.1.1 - x c) =
      φ (Quotient.mk G.edgeRel e) (x e.tail - x e.head)
    rw [← he]; rfl
  have h2 : (∑ e : G.Edge, φ (Quotient.mk G.edgeRel e) (x e.tail - x e.head)) =
      -∑ e : G.Edge, φ (Quotient.mk G.edgeRel e) (x e.tail - x e.head) := by
    have heqv := Fintype.sum_equiv (edgeRevEquivSync hbi)
      (fun e ↦ φ (Quotient.mk G.edgeRel e) (x e.tail - x e.head))
      (fun e ↦ -φ (Quotient.mk G.edgeRel e) (x e.tail - x e.head)) fun e ↦ ?_
    · rw [Finset.sum_neg_distrib] at heqv; exact heqv
    · have hq : Quotient.mk G.edgeRel (edgeRevEquivSync hbi e) = Quotient.mk G.edgeRel e :=
        Quotient.sound (hbi.edgeRel_swap (hbi.edge_symm e.2) e.2)
      have ht : (edgeRevEquivSync hbi e).tail = e.head := rfl
      have hh : (edgeRevEquivSync hbi e).head = e.tail := rfl
      dsimp only
      rw [hq, ht, hh]
      have ho := hodd (Quotient.mk G.edgeRel e) (x e.head - x e.tail)
      have hsub : x e.tail - x e.head = -(x e.head - x e.tail) := by ring
      rw [hsub, ho]
  linarith

/-- On a nonempty homogeneous bidirected network `G`, an additive coupling vector field with
input-class drift `k` admits at least one equilibrium if and only if `k = 0`, in which case it
coincides with `additiveSyncField G φ`. -/
theorem eq_additiveSyncField_of_isHomogeneous_of_exists_eq_zero
    {C : Type*} [Fintype C] [Nonempty C] {G : CoupledCellNetwork C}
    (hbi : G.IsBidirected) (hhom : G.IsHomogeneous)
    {k : Quotient G.inputEquivRel → ℝ} {φ : Quotient G.edgeRel → ℝ → ℝ}
    (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u) {f : (C → ℝ) → (C → ℝ)}
    (hf : ∀ (x : C → ℝ) (c : C),
      let _ : Fintype (G.InputSet c) := Fintype.ofFinite _
      f x c = k (Quotient.mk G.inputEquivRel c) +
        ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c))
    (heq_zero : ∃ xStar : C → ℝ, f xStar = 0) :
    (∀ q, k q = 0) ∧
      ∀ x : EuclideanSpace ℝ C,
        (EuclideanSpace.equiv C ℝ).symm (f (EuclideanSpace.equiv C ℝ x)) =
          additiveSyncField G φ x := by
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨xStar, hxStar⟩ := heq_zero
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hk_const : ∀ c : C,
      k (Quotient.mk G.inputEquivRel c) = k (Quotient.mk G.inputEquivRel c₀) :=
    fun c ↦ congrArg k (Quotient.sound (hhom c c₀))
  have hsum_f : ∑ c : C, f xStar c =
      Fintype.card C * k (Quotient.mk G.inputEquivRel c₀) := by
    have h0 := sum_additiveSyncField_eq_zero hbi hodd ((EuclideanSpace.equiv C ℝ).symm xStar)
    calc ∑ c : C, f xStar c
      _ = (∑ c : C, k (Quotient.mk G.inputEquivRel c)) +
            ∑ c : C, additiveSyncField G φ ((EuclideanSpace.equiv C ℝ).symm xStar) c := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          change f xStar c = k (Quotient.mk G.inputEquivRel c) +
            additiveSyncField G φ ((EuclideanSpace.equiv C ℝ).symm xStar) c
          rw [hf xStar c, additiveSyncField_apply]
          rfl
      _ = ∑ _c : C, k (Quotient.mk G.inputEquivRel c₀) := by
          rw [h0, add_zero]; exact Finset.sum_congr rfl fun c _ ↦ hk_const c
      _ = Fintype.card C * k (Quotient.mk G.inputEquivRel c₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_zero : ∑ c : C, f xStar c = 0 := by simp [hxStar]
  have hcard : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk0 : k (Quotient.mk G.inputEquivRel c₀) = 0 :=
    (mul_eq_zero.mp (hsum_f.symm.trans hsum_zero)).resolve_left hcard
  have hk_all : ∀ q, k q = 0 := Quotient.ind fun c ↦ (hk_const c).trans hk0
  refine ⟨hk_all, fun x ↦ ?_⟩
  ext c
  change f (EuclideanSpace.equiv C ℝ x) c = additiveSyncField G φ x c
  rw [hf (EuclideanSpace.equiv C ℝ x) c, hk_all, zero_add, additiveSyncField_apply]
  rfl

/-- Edge-sum identity for the Euclidean inner product `⟪additiveSyncField G φ x, x⟫_ℝ`. -/
theorem inner_additiveSyncField_eq {C : Type*} [Fintype C] {G : CoupledCellNetwork C}
    (hbi : G.IsBidirected) {φ : Quotient G.edgeRel → ℝ → ℝ}
    (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u) (x : EuclideanSpace ℝ C) :
    let _ : Fintype G.Edge := Fintype.ofFinite _
    ⟪additiveSyncField G φ x, x⟫_ℝ =
      -(1 / 2 : ℝ) * ∑ e : G.Edge,
        (x e.head - x e.tail) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail) := by
  let _ : Fintype G.Edge := Fintype.ofFinite _
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  have h1 : ⟪additiveSyncField G φ x, x⟫_ℝ =
      ∑ e : G.Edge, (-x e.head) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail) := by
    rw [PiLp.inner_apply]
    have hsum : (∑ c : C, x c * additiveSyncField G φ x c) =
        ∑ c : C, ∑ e : G.InputSet c, x c * φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) :=
      Finset.sum_congr rfl fun c _ ↦ by
        change x c * additiveSyncField G φ x c = _
        rw [additiveSyncField_apply, Finset.mul_sum]
    change (∑ c : C, x c * additiveSyncField G φ x c) = _
    rw [hsum]
    let fSig : (Σ c : C, G.InputSet c) → ℝ :=
      fun s ↦ x s.1 * φ (Quotient.mk G.edgeRel s.2.1) (x s.2.1.1.1 - x s.1)
    have hsig : (∑ c : C, ∑ e : G.InputSet c,
        x c * φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c)) =
        ∑ s : Σ c : C, G.InputSet c, fSig s :=
      (Fintype.sum_sigma fSig).symm
    rw [hsig]
    refine Fintype.sum_equiv (sigmaInputEquivEdgeSync G) fSig
      (fun e ↦ (-x e.head) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail))
      fun ⟨c, ⟨e, he⟩⟩ ↦ ?_
    have ho := hodd (Quotient.mk G.edgeRel e) (x e.head - x e.tail)
    have hhead : e.head = c := he
    have hsub : x e.1.1 - x c = -(x e.head - x e.tail) := by
      change x e.tail - x c = -(x e.head - x e.tail); rw [hhead]; ring
    change x c * φ (Quotient.mk G.edgeRel e) (x e.1.1 - x c) =
      (-x e.head) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail)
    rw [hsub, ho, hhead]; ring
  have h2 : ⟪additiveSyncField G φ x, x⟫_ℝ =
      ∑ e : G.Edge, x e.tail * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail) := by
    rw [h1]
    refine Fintype.sum_equiv (edgeRevEquivSync hbi)
      (fun e ↦ (-x e.head) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail))
      (fun e ↦ x e.tail * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail)) fun e ↦ ?_
    have hq : Quotient.mk G.edgeRel (edgeRevEquivSync hbi e) = Quotient.mk G.edgeRel e :=
      Quotient.sound (hbi.edgeRel_swap (hbi.edge_symm e.2) e.2)
    have ht : (edgeRevEquivSync hbi e).tail = e.head := rfl
    have hh : (edgeRevEquivSync hbi e).head = e.tail := rfl
    dsimp only
    rw [hq, ht, hh]
    have ho := hodd (Quotient.mk G.edgeRel e) (x e.head - x e.tail)
    have hsub : x e.tail - x e.head = -(x e.head - x e.tail) := by ring
    rw [hsub, ho]; ring
  have hsum2 :
      (∑ e : G.Edge, (-x e.head) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail)) +
        (∑ e : G.Edge, x e.tail * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail)) =
      -∑ e : G.Edge, (x e.head - x e.tail) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  linarith

/-- `additiveSyncField G φ x` is orthogonal to `syncProj y` (and to all of `totalSyncSet C`). -/
theorem inner_additiveSyncField_syncProj {C : Type*} [Fintype C] {G : CoupledCellNetwork C}
    (hbi : G.IsBidirected) {φ : Quotient G.edgeRel → ℝ → ℝ}
    (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u) (x y : EuclideanSpace ℝ C) :
    ⟪additiveSyncField G φ x, syncProj y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  change (∑ c : C, syncProj y c * additiveSyncField G φ x c) = 0
  simp_rw [syncProj_apply, ← Finset.mul_sum, sum_additiveSyncField_eq_zero hbi hodd x, mul_zero]

private lemma syncProj_additiveSyncField_eq_zero {C : Type*} [Fintype C] {G : CoupledCellNetwork C}
    (hbi : G.IsBidirected) {φ : Quotient G.edgeRel → ℝ → ℝ}
    (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u) (x : EuclideanSpace ℝ C) :
    syncProj (additiveSyncField G φ x) = 0 := by
  ext c
  change (∑ a : C, additiveSyncField G φ x a) / (Fintype.card C : ℝ) = 0
  rw [sum_additiveSyncField_eq_zero hbi hodd x, zero_div]

private lemma exists_adj_ne_of_walk {C : Type*} {S : SimpleGraph C} {x : EuclideanSpace ℝ C}
    {c d : C} (p : S.Walk c d) (hne : x c ≠ x d) :
    ∃ u v : C, S.Adj u v ∧ x u ≠ x v := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | @cons a b w hab p ih =>
    by_cases hab_eq : x a = x b
    · exact ih (hab_eq ▸ hne)
    · exact ⟨a, b, hab, hab_eq⟩

/-- Strict transverse dissipation on `syncHypercylinder C ε \ totalSyncSet C`: when `G` is
connected and `α * φ ξ α > 0` for `α ∈ (-ε, ε) \ {0}`,
`⟪additiveSyncField G φ x, x - syncProj x⟫_ℝ < 0`. -/
theorem inner_additiveSyncField_sub_syncProj_neg {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    (hconn : (G.toSimpleGraph hbi).Connected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α)
    {x : EuclideanSpace ℝ C} (hx : x ∈ syncHypercylinder C ε) (hnot : x ∉ totalSyncSet C) :
    ⟪additiveSyncField G φ x, x - syncProj x⟫_ℝ < 0 := by
  let _ : Fintype G.Edge := Fintype.ofFinite _
  rw [inner_sub_right, inner_additiveSyncField_syncProj hbi hodd x x, sub_zero,
    inner_additiveSyncField_eq hbi hodd x]
  rw [mem_totalSyncSet_iff] at hnot
  push Not at hnot
  obtain ⟨c, d, hne⟩ := hnot
  obtain ⟨p⟩ := hconn.preconnected c d
  obtain ⟨u, v, huv, hxuv⟩ := exists_adj_ne_of_walk p hne
  let e₀ : G.Edge := ⟨(u, v), huv⟩
  have hnonneg : ∀ e ∈ (Finset.univ : Finset G.Edge),
      0 ≤ (x e.head - x e.tail) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail) := by
    intro e _
    by_cases h0 : x e.head - x e.tail = 0
    · simp [h0]
    · have habs := abs_sub_lt_of_mem_syncHypercylinder hx e.tail e.head
      exact (hpos _ _ (abs_lt.mp habs) h0).le
  have hpos_e₀ :
      0 < (x e₀.head - x e₀.tail) * φ (Quotient.mk G.edgeRel e₀) (x e₀.head - x e₀.tail) := by
    have habs := abs_sub_lt_of_mem_syncHypercylinder hx e₀.tail e₀.head
    have hne0 : x e₀.head - x e₀.tail ≠ 0 := sub_ne_zero.mpr hxuv.symm
    exact hpos _ _ (abs_lt.mp habs) hne0
  have hsum_pos :
      0 < ∑ e : G.Edge,
        (x e.head - x e.tail) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail) :=
    Finset.sum_pos' hnonneg ⟨e₀, Finset.mem_univ e₀, hpos_e₀⟩
  linarith

private lemma inner_additiveSyncField_sub_syncProj_nonpos {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α)
    {x : EuclideanSpace ℝ C} (hx : x ∈ syncHypercylinder C ε) :
    ⟪additiveSyncField G φ x, x - syncProj x⟫_ℝ ≤ 0 := by
  let _ : Fintype G.Edge := Fintype.ofFinite _
  rw [inner_sub_right, inner_additiveSyncField_syncProj hbi hodd x x, sub_zero,
    inner_additiveSyncField_eq hbi hodd x]
  have hsum_nonneg :
      0 ≤ ∑ e : G.Edge,
        (x e.head - x e.tail) * φ (Quotient.mk G.edgeRel e) (x e.head - x e.tail) := by
    refine Finset.sum_nonneg fun e _ ↦ ?_
    by_cases h0 : x e.head - x e.tail = 0
    · simp [h0]
    · exact (hpos _ _ (abs_lt.mp (abs_sub_lt_of_mem_syncHypercylinder hx e.tail e.head)) h0).le
  linarith

/-- Equilibrium characterization on `syncHypercylinder C ε`: for `x ∈ syncHypercylinder C ε`,
`additiveSyncField G φ x = 0` if and only if `x ∈ totalSyncSet C`. -/
theorem additiveSyncField_eq_zero_iff_mem_totalSyncSet {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    (hconn : (G.toSimpleGraph hbi).Connected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α)
    {x : EuclideanSpace ℝ C} (hx : x ∈ syncHypercylinder C ε) :
    additiveSyncField G φ x = 0 ↔ x ∈ totalSyncSet C := by
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  constructor
  · intro hzero
    by_contra hnot
    have hlt := inner_additiveSyncField_sub_syncProj_neg hbi hconn hodd hpos hx hnot
    rw [hzero, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  · intro hmem
    ext c
    change additiveSyncField G φ x c = 0
    rw [additiveSyncField_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [hmem e.1.1.1 c, sub_self]
    have h0 : φ (Quotient.mk G.edgeRel e.1) 0 = 0 := by
      have ho := hodd (Quotient.mk G.edgeRel e.1) 0
      rw [neg_zero] at ho; linarith
    exact h0

private lemma hasDerivWithinAt_norm_sq_sub_syncProj {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {γ : ℝ → EuclideanSpace ℝ C} {s : ℝ} {S : Set ℝ}
    (hγ : HasDerivWithinAt γ (additiveSyncField G φ (γ s)) S s) :
    HasDerivWithinAt (fun t ↦ ‖γ t - syncProj (γ t)‖ ^ 2)
      (2 * ⟪additiveSyncField G φ (γ s), γ s - syncProj (γ s)⟫_ℝ) S s := by
  let L : EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ C :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ C) - syncProjCLM C
  have hL_apply : ∀ z, L z = z - syncProj z := fun _ ↦ rfl
  have hLv : L (additiveSyncField G φ (γ s)) = additiveSyncField G φ (γ s) := by
    simp [L, syncProjCLM_apply, syncProj_additiveSyncField_eq_zero hbi hodd]
  have hu : HasDerivWithinAt (fun t ↦ L (γ t)) (additiveSyncField G φ (γ s)) S s := by
    simpa [Function.comp_def, hLv] using L.hasFDerivAt.comp_hasDerivWithinAt s hγ
  have hnsq := (TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ C)
    (L (γ s))).comp_hasDerivWithinAt s hu
  have heq : (fun y : EuclideanSpace ℝ C ↦ ‖y - 0‖ ^ 2) ∘ (fun t ↦ L (γ t)) =
      fun t ↦ ‖γ t - syncProj (γ t)‖ ^ 2 := by
    ext t; simp [hL_apply]
  rw [heq] at hnsq
  refine hnsq.congr_deriv ?_
  simp only [sub_zero, hL_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    real_inner_comm]

private lemma syncProj_eq_and_norm_le_of_isLocalForwardODESol {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α)
    {x₀ : EuclideanSpace ℝ C} {T : ℝ} {γ : ℝ → EuclideanSpace ℝ C}
    (hx : ODE.IsLocalForwardODESol (additiveSyncField G φ) (syncHypercylinder C ε) x₀ T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    syncProj (γ t) = syncProj x₀ ∧ ‖γ t - syncProj x₀‖ ≤ ‖x₀ - syncProj x₀‖ := by
  let P : ℝ → ℝ := fun s ↦ ‖syncProj (γ s) - syncProj x₀‖ ^ 2
  have hP_cont : ContinuousOn P (Icc 0 T) :=
    ((((syncProjCLM C).continuous.comp_continuousOn hx.continuousOn).sub
      continuousOn_const).norm).pow 2
  have hP_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt P 0 (Ici s) s := fun s hs ↦ by
    have hp : HasDerivWithinAt (fun r ↦ syncProj (γ r)) 0 (Ici s) s := by
      simpa [Function.comp_def, syncProjCLM_apply, syncProj_additiveSyncField_eq_zero hbi hodd]
        using (syncProjCLM C).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)
    have hnsq := (TauCeti.hasFDerivAt_norm_sq_sub (syncProj x₀)
      (syncProj (γ s))).comp_hasDerivWithinAt s hp
    simpa [P, Function.comp_def] using hnsq
  have hP_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hP_cont hP_deriv
    (fun _ _ ↦ by simp) ht
  simp only [P, hx.apply_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul] at hP_le
  have hproj_eq : syncProj (γ t) = syncProj x₀ :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hP_le (sq_nonneg ‖syncProj (γ t) - syncProj x₀‖))))
  let V : ℝ → ℝ := fun s ↦ ‖γ s - syncProj (γ s)‖ ^ 2
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    ((hx.continuousOn.sub
      ((syncProjCLM C).continuous.comp_continuousOn hx.continuousOn)).norm).pow 2
  have hV_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt V (2 * ⟪additiveSyncField G φ (γ s), γ s - syncProj (γ s)⟫_ℝ) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_norm_sq_sub_syncProj hbi hodd (hx.hasDerivWithinAt_Ici hs)
  have hV_nonpos : ∀ s ∈ Ico 0 T,
      2 * ⟪additiveSyncField G φ (γ s), γ s - syncProj (γ s)⟫_ℝ ≤ -0 * V s := fun s hs ↦ by
    have hle := inner_additiveSyncField_sub_syncProj_nonpos hbi hodd hpos
      (hx.mem_domain (Ico_subset_Icc_self hs))
    linarith
  have hV_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    hV_cont hV_deriv hV_nonpos ht
  simp only [V, hx.apply_zero, hproj_eq, zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_le
  exact ⟨hproj_eq, le_of_sq_le_sq hV_le (norm_nonneg _)⟩

/-- Forward flow invariance of `syncHypercylinder C ε` under `additiveSyncField G φ`. -/
theorem isForwardInvariant_syncHypercylinder {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α) :
    ODE.IsForwardInvariant (additiveSyncField G φ) (syncHypercylinder C ε) := by
  rw [ODE.isForwardInvariant_iff]
  intro x₀ hx₀ γ hγ t ht
  rw [mem_syncHypercylinder_iff] at hx₀ ⊢
  let r : ℝ := ε / Real.sqrt 2
  let r' : ℝ := (‖x₀ - syncProj x₀‖ + r) / 2
  have hr_pos : 0 < r := (norm_nonneg _).trans_lt hx₀
  have hr'_gt : ‖x₀ - syncProj x₀‖ < r' := by dsimp [r']; linarith
  have hr'_lt : r' < r := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := (norm_nonneg _).trans_lt hr'_gt
  let V : ℝ → ℝ := fun s ↦ ‖γ s - syncProj (γ s)‖ ^ 2
  have hV_cont : ContinuousOn V (Ici 0) :=
    ((hγ.continuousOn.sub
      ((syncProjCLM C).continuous.comp_continuousOn hγ.continuousOn)).norm).pow 2
  have hV_deriv : ∀ s ∈ Ici 0,
      HasDerivWithinAt V (2 * ⟪additiveSyncField G φ (γ s), γ s - syncProj (γ s)⟫_ℝ) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_norm_sq_sub_syncProj hbi hodd (hγ.hasDerivWithinAt_Ici hs)
  have hV0_lt : V 0 < r' ^ 2 := by
    simp only [V, hγ.apply_zero]
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr'_pos])
  have hdec : ∀ s ∈ Ici 0, V s ≤ r' ^ 2 →
      2 * ⟪additiveSyncField G φ (γ s), γ s - syncProj (γ s)⟫_ℝ ≤ 0 := fun s _ hVs ↦ by
    have hnorm_le : ‖γ s - syncProj (γ s)‖ ≤ r' := le_of_sq_le_sq hVs hr'_pos.le
    have hmem : γ s ∈ syncHypercylinder C ε :=
      mem_syncHypercylinder_iff.mpr (lt_of_le_of_lt hnorm_le hr'_lt)
    linarith [inner_additiveSyncField_sub_syncProj_nonpos hbi hodd hpos hmem]
  obtain ⟨hlt, _⟩ := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
    hV_cont hV_deriv hV0_lt hdec
  have hVt : ‖γ t - syncProj (γ t)‖ ^ 2 < r' ^ 2 := hlt t ht
  have habs := sq_lt_sq.mp hVt
  rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr'_pos] at habs
  exact habs.trans hr'_lt

/-- Relative forward flow invariance of `syncHypercylinder C ε` on itself under
`additiveSyncField G φ`. -/
theorem isForwardInvariantOn_syncHypercylinder {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α) :
    ODE.IsForwardInvariantOn (additiveSyncField G φ)
      (syncHypercylinder C ε) (syncHypercylinder C ε) :=
  (isForwardInvariant_syncHypercylinder hbi hodd hpos).mono_domain (subset_univ _)

private lemma contDiff_additiveSyncField {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} {φ : Quotient G.edgeRel → ℝ → ℝ}
    (hφ : ∀ ξ, ContDiff ℝ 1 (φ ξ)) :
    ContDiff ℝ 1 (additiveSyncField G φ) := by
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  let eL : EuclideanSpace ℝ C ≃L[ℝ] (C → ℝ) := EuclideanSpace.equiv C ℝ
  have hcoord : ContDiff ℝ 1 (fun z : C → ℝ ↦ fun c : C ↦
      ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (z e.1.1.1 - z c)) := by
    rw [contDiff_pi]; intro c
    refine ContDiff.sum fun e _ ↦ (hφ _).comp ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.1.1.1).contDiff.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) c).contDiff
  have heq : additiveSyncField G φ = fun x ↦ eL.symm
      (fun c : C ↦ ∑ e : G.InputSet c,
        φ (Quotient.mk G.edgeRel e.1) (eL x e.1.1.1 - eL x c)) := rfl
  rw [heq]
  exact eL.symm.contDiff.comp (hcoord.comp eL.contDiff)

/-- Global forward existence, uniqueness, and exact convergence to the initial cell-average
projection `syncProj x₀` for every trajectory starting in `syncHypercylinder C ε`. -/
theorem exists_globalForwardODESol_and_tendsto_syncProj {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    (hconn : (G.toSimpleGraph hbi).Connected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hφ : ∀ ξ, ContDiff ℝ 1 (φ ξ))
    (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α)
    {x₀ : EuclideanSpace ℝ C} (hx₀ : x₀ ∈ syncHypercylinder C ε) :
    (∃ γ : ℝ → EuclideanSpace ℝ C,
      ODE.IsGlobalForwardODESol (additiveSyncField G φ) (syncHypercylinder C ε) x₀ γ ∧
      ∀ η : ℝ → EuclideanSpace ℝ C,
        ODE.IsGlobalForwardODESol (additiveSyncField G φ) (syncHypercylinder C ε) x₀ η →
          EqOn η γ (Ici 0)) ∧
    ∀ γ : ℝ → EuclideanSpace ℝ C,
      ODE.IsGlobalForwardODESol (additiveSyncField G φ) (syncHypercylinder C ε) x₀ γ →
        Tendsto γ atTop (𝓝 (syncProj x₀)) := by
  classical
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  have : Nonempty C := hconn.nonempty
  let K : Set (EuclideanSpace ℝ C) := Metric.closedBall (syncProj x₀) ‖x₀ - syncProj x₀‖
  have hK_compact : IsCompact K := isCompact_closedBall (syncProj x₀) ‖x₀ - syncProj x₀‖
  have hx₀_K : x₀ ∈ K := by simp [K, dist_eq_norm]
  have hK_sub : K ⊆ syncHypercylinder C ε := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hle := norm_sub_syncProj_le_of_mem_totalSyncSet z (syncProj_mem_totalSyncSet x₀)
    exact mem_syncHypercylinder_iff.mpr ((hle.trans hz).trans_lt (mem_syncHypercylinder_iff.mp hx₀))
  have htrap : ∀ T ≥ 0, ∀ γ : ℝ → EuclideanSpace ℝ C,
      ODE.IsLocalForwardODESol (additiveSyncField G φ) (syncHypercylinder C ε) x₀ T γ →
        ∀ t ∈ Icc 0 T, γ t ∈ K := fun T _ γ hγ t ht ↦ by
    obtain ⟨_, hle⟩ := syncProj_eq_and_norm_le_of_isLocalForwardODESol hbi hodd hpos hγ ht
    simpa [K, dist_eq_norm] using hle
  have hv_lip : LocallyLipschitzOn (syncHypercylinder C ε) (additiveSyncField G φ) :=
    (contDiff_additiveSyncField hφ).locallyLipschitz.locallyLipschitzOn
  obtain ⟨γ₀, hγ₀, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    (isOpen_syncHypercylinder C ε) hv_lip hK_compact hK_sub hx₀_K htrap
  refine ⟨⟨γ₀, hγ₀, huniq⟩, fun γ hγ ↦ ?_⟩
  have hstay : ∀ t ≥ 0, syncProj (γ t) = syncProj x₀ ∧ γ t ∈ K := fun t ht ↦ by
    obtain ⟨hp, hn⟩ := syncProj_eq_and_norm_le_of_isLocalForwardODESol hbi hodd hpos
      (hγ.restrict_Icc ht) ⟨ht, le_rfl⟩
    exact ⟨hp, by simpa [K, dist_eq_norm] using hn⟩
  have himg_sub : γ '' Ici 0 ⊆ K := by rintro _ ⟨t, ht, rfl⟩; exact (hstay t ht).2
  have hbdd : Bornology.IsBounded (γ '' Ici 0) := Metric.isBounded_closedBall.subset himg_sub
  have homega_sub : ODE.omegaLimitSet γ ⊆ {syncProj x₀} := by
    intro p hp
    obtain ⟨u, hu0, hu_top, hγu⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hp
    have hp_K : p ∈ K := Metric.isClosed_closedBall.mem_of_tendsto hγu
      (Filter.Eventually.of_forall fun n ↦ (hstay (u n) (hu0 n)).2)
    have hproj_p : syncProj p = syncProj x₀ := by
      have h1 : Tendsto (syncProj ∘ γ ∘ u) atTop (𝓝 (syncProj p)) :=
        (syncProjCLM C).continuous.tendsto p |>.comp hγu
      have h2 : (syncProj ∘ γ ∘ u) = fun _ ↦ syncProj x₀ :=
        funext fun n ↦ (hstay (u n) (hu0 n)).1
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    let eL : EuclideanSpace ℝ C ≃L[ℝ] (C → ℝ) := EuclideanSpace.equiv C ℝ
    let fCoord : (C → ℝ) → (C → ℝ) := fun z c ↦
      ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (z e.1.1.1 - z c)
    have hf_adm : G.IsAdmissible fCoord :=
      isAdmissible_of_inputEquiv_edgeRel_sum G (fun _ ↦ 0) φ
        (fun z c ↦ by simp [fCoord])
    have hf_lap : IsLaplacianMap fCoord := by
      refine ((isLaplacianMap_and_hasAdditiveStructure_iff hbi hf_adm).mpr
        ⟨fun _ ↦ 0, φ, hφ, hodd, fun z c ↦ by dsimp [fCoord]; rw [zero_add]⟩).1
    have hγ_coord : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (eL ∘ γ) (fCoord ((eL ∘ γ) t)) (Ici 0) t := fun t ht ↦ by
      have hd := eL.hasFDerivAt.comp_hasDerivWithinAt t (hγ.hasDerivWithinAt ht)
      refine hd.congr_deriv ?_
      ext c
      change additiveSyncField G φ (γ t) c = fCoord (eL (γ t)) c
      rw [additiveSyncField_apply]
      rfl
    have hp_omega_coord : eL p ∈ ODE.omegaLimitSet (eL ∘ γ) := by
      rw [ODE.mem_omegaLimitSet_iff_exists_seq_ge 0]
      exact ⟨u, hu0, hu_top, eL.continuous.tendsto p |>.comp hγu⟩
    have hf_zero : fCoord (eL p) = 0 :=
      eq_zero_of_mem_omegaLimitSet_of_isLaplacianMap hf_lap hγ_coord hp_omega_coord
    have hv_zero : additiveSyncField G φ p = 0 := by
      ext c
      change additiveSyncField G φ p c = 0
      rw [additiveSyncField_apply]
      exact congrFun hf_zero c
    have hp_sync : p ∈ totalSyncSet C :=
      (additiveSyncField_eq_zero_iff_mem_totalSyncSet hbi hconn hodd hpos (hK_sub hp_K)).mp hv_zero
    have hp_eq : p = syncProj x₀ := (syncProj_eq_self_iff.mpr hp_sync).symm.trans hproj_p
    exact Set.mem_singleton_iff.mpr hp_eq
  obtain ⟨q, hq⟩ := ODE.nonempty_omegaLimitSet_of_isBounded hbdd
  have homega_eq : ODE.omegaLimitSet γ = {syncProj x₀} :=
    Set.Subset.antisymm homega_sub (Set.singleton_subset_iff.mpr ((homega_sub hq) ▸ hq))
  have hdist0 := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd
  rw [homega_eq] at hdist0
  simpa [Metric.infDist_singleton, tendsto_iff_dist_tendsto_zero] using hdist0

/-- Asymptotic stability in the sense of Lyapunov of the total synchrony subspace `totalSyncSet C`
on `syncHypercylinder C ε` for `additiveSyncField G φ`. -/
theorem isSetAsympStableOn_totalSyncSet {C : Type*} [Fintype C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    (hconn : (G.toSimpleGraph hbi).Connected)
    {φ : Quotient G.edgeRel → ℝ → ℝ} (hφ : ∀ ξ, ContDiff ℝ 1 (φ ξ))
    (hodd : ∀ ξ u, φ ξ (-u) = -φ ξ u)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ ξ α, α ∈ Ioo (-ε) ε → α ≠ 0 → 0 < α * φ ξ α) :
    ODE.IsSetAsympStableOn (additiveSyncField G φ) (syncHypercylinder C ε) (totalSyncSet C) := by
  have : Nonempty C := hconn.nonempty
  rw [ODE.isSetAsympStableOn_iff]
  have hlyap : ODE.IsSetLyapunovStableOn (additiveSyncField G φ)
      (syncHypercylinder C ε) (totalSyncSet C) := by
    rw [ODE.isSetLyapunovStableOn_iff]
    intro η hη
    refine ⟨η, hη, fun x₀ _ hdist γ hγ t ht ↦ ?_⟩
    obtain ⟨hproj, hle⟩ := syncProj_eq_and_norm_le_of_isLocalForwardODESol hbi hodd hpos
      (hγ.restrict_Icc ht) ⟨ht, le_rfl⟩
    rw [infDist_totalSyncSet_eq_norm_sub_syncProj] at hdist ⊢
    rw [hproj]
    exact lt_of_le_of_lt hle hdist
  refine ⟨hlyap, ε / Real.sqrt 2, div_pos hε (Real.sqrt_pos.mpr two_pos),
    fun x₀ hx₀ _ γ hγ ↦ ?_⟩
  have htend :=
    (exists_globalForwardODESol_and_tendsto_syncProj hbi hconn hφ hodd hpos hx₀).2 γ hγ
  have hdist_tend : Tendsto (fun t ↦ dist (γ t) (syncProj x₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp htend
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun t ↦ Metric.infDist_le_dist_of_mem (syncProj_mem_totalSyncSet x₀)) hdist_tend

end TotalSynchrony

end Papers.arxiv_2308_09097
