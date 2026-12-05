module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Masullo, Fabio Zanolin, Josep
   Bonet Avalos, "Folding Domain Functions (FDF): a Random Variable Transformation technique for
   the non-invertible case, with applications to RDEs", arXiv:2308.03455,
   https://arxiv.org/abs/2308.03455, DOI: https://doi.org/10.1016/j.cnsns.2024.107948. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Folding Domain Functions: Core Definitions

Core definitions and definitional API for Folding Domain Functions (FDF) on compact real
intervals `[a, b]` from Masullo, Zanolin, and Bonet Avalos (`arXiv:2308.03455`, Section 2).

## Main declarations

- `Papers.arxiv_2308_03455.IsFoldingDomainFunction`: predicate characterizing a continuously
  differentiable strictly piecewise monotone function `g : ℝ → ℝ` on `[a, b]` with respect to a
  strict interval subdivision `nodes : Fin (k + 1) → ℝ`.
- `Papers.arxiv_2308_03455.fdfCell`: partition intervals `A_j = [α_{j-1}, α_j)` (for `j < k`)
  and `A_k = [α_{k-1}, α_k]` of `[a, b]`.
- `Papers.arxiv_2308_03455.fdfDelta`, `Papers.arxiv_2308_03455.fdfTotalVar`,
  `Papers.arxiv_2308_03455.fdfCumVar`: branch increments `λ_j = g(α_j) - g(α_{j-1})`, total
  variation `S_Λ = ∑ |λ_j|`, and cumulative variation nodes `m_j`.
- `Papers.arxiv_2308_03455.unfoldFDF`, `Papers.arxiv_2308_03455.invFDF`: the unfolded
  monotone map `ĝ : [a, b] → [0, S_Λ]` and its inverse `η = ĝ⁻¹ : [0, S_Λ] → [a, b]`.
- `Papers.arxiv_2308_03455.critValFinset`, `Papers.arxiv_2308_03455.critValMin`,
  `Papers.arxiv_2308_03455.critValMax`, `Papers.arxiv_2308_03455.critValCount`,
  `Papers.arxiv_2308_03455.critValSeq`: the ordered set `B = {b_0 < b_1 < … < b_ℓ}` of node
  values `{g(α_i)}`.
- `Papers.arxiv_2308_03455.fdfIndexSet`, `Papers.arxiv_2308_03455.fdfLayerCoord`,
  `Papers.arxiv_2308_03455.fdfBranchInv`, `Papers.arxiv_2308_03455.fdfOutputDensity`: active
  layer index set `I(y)`, unfolded layer coordinates `u_j(y)`, branch inverses `x_j(y) = η(u_j(y))`,
  and the FDF pushforward density formula `μ_Y(y)`.

## Source correspondence

- `Article_MZBA.tex`, Section 2.1:
  - Partition `A_j` (lines 499–506): `fdfCell`.
  - Vector `Λ = (λ_1, …, λ_k)` (lines 508–510): `fdfDelta`.
  - Constant `S_Λ` and partial sums `m_j` (lines 565–580): `fdfTotalVar`, `fdfCumVar`.
  - Unfolded map `ĝ` ((2.1), lines 569–576): `unfoldFDF`.
  - Inverse map `η = ĝ⁻¹` (lines 687–691): `invFDF`.
  - Ordered critical value set `B = {b_0 < … < b_ℓ}` (lines 779–786): `critValFinset`,
    `critValMin`, `critValMax`, `critValCount`, `critValSeq`.
  - Index set `I(y)` (line 799): `fdfIndexSet`.
  - Layer coordinates `u_j(y)` ((2.3), line 883) and local inverses `x_j(y) = η(u_j(y))`
    (line 888): `fdfLayerCoord`, `fdfBranchInv`.
- `Article_MZBA.tex`, Section 2.2:
  - FDF density formula ((2.4)): `fdfOutputDensity`.
-/

@[expose] public section

namespace Papers.arxiv_2308_03455

open Set Finset
open scoped ContDiff

/-! ### Folding domain function predicate and domain partition -/

/-- A function `g : ℝ → ℝ` is a *folding domain function* on `[a, b]` with respect to
`nodes : Fin (k + 1) → ℝ` if `1 ≤ k`, `nodes` is a strict interval subdivision of `[a, b]`,
`g` is `C¹` on `[a, b]`, `deriv g` is nonzero on each open subinterval `(nodes j, nodes (j + 1))`,
and each interior node `nodes j` (`0 < j < k`) is a local extremum of `g`. -/
def IsFoldingDomainFunction (g : ℝ → ℝ) {k : ℕ} (a b : ℝ) (nodes : Fin (k + 1) → ℝ) : Prop :=
  1 ≤ k ∧
    Order.IsStrictIntervalSubdivision nodes a b ∧
    ContDiffOn ℝ 1 g (Icc a b) ∧
    (∀ j : Fin k, ∀ x ∈ Ioo (nodes j.castSucc) (nodes j.succ), deriv g x ≠ 0) ∧
    (∀ j : ℕ, (hj0 : 0 < j) → (hjk : j < k) → IsLocalExtr g (nodes ⟨j, by omega⟩))

/-- Definitional expansion of `IsFoldingDomainFunction`. -/
theorem isFoldingDomainFunction_def (g : ℝ → ℝ) {k : ℕ} (a b : ℝ) (nodes : Fin (k + 1) → ℝ) :
    IsFoldingDomainFunction g a b nodes =
      (1 ≤ k ∧
        Order.IsStrictIntervalSubdivision nodes a b ∧
        ContDiffOn ℝ 1 g (Icc a b) ∧
        (∀ j : Fin k, ∀ x ∈ Ioo (nodes j.castSucc) (nodes j.succ), deriv g x ≠ 0) ∧
        (∀ j : ℕ, (hj0 : 0 < j) → (hjk : j < k) → IsLocalExtr g (nodes ⟨j, by omega⟩))) := by
  rfl

/-- Logical characterization of `IsFoldingDomainFunction`. -/
@[simp, grind =]
theorem isFoldingDomainFunction_iff {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ} :
    IsFoldingDomainFunction g a b nodes ↔
      1 ≤ k ∧
        Order.IsStrictIntervalSubdivision nodes a b ∧
        ContDiffOn ℝ 1 g (Icc a b) ∧
        (∀ j : Fin k, ∀ x ∈ Ioo (nodes j.castSucc) (nodes j.succ), deriv g x ≠ 0) ∧
        (∀ j : ℕ, (hj0 : 0 < j) → (hjk : j < k) → IsLocalExtr g (nodes ⟨j, by omega⟩)) := by
  rfl

/-- Number of subintervals in a folding domain subdivision is at least `1`. -/
theorem IsFoldingDomainFunction.one_le {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}
    (hg : IsFoldingDomainFunction g a b nodes) : 1 ≤ k := by
  exact hg.1

/-- Underlying strict interval subdivision of `[a, b]` for a folding domain function. -/
theorem IsFoldingDomainFunction.isStrictIntervalSubdivision {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) :
    Order.IsStrictIntervalSubdivision nodes a b := by
  exact hg.2.1

/-- Continuous differentiability of a folding domain function on `[a, b]`. -/
theorem IsFoldingDomainFunction.contDiffOn {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) :
    ContDiffOn ℝ 1 g (Icc a b) := by
  exact hg.2.2.1

/-- Non-vanishing of `deriv g` on each open subinterval `(nodes j, nodes (j + 1))`. -/
theorem IsFoldingDomainFunction.deriv_ne_zero {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) (j : Fin k) {x : ℝ}
    (hx : x ∈ Ioo (nodes j.castSucc) (nodes j.succ)) : deriv g x ≠ 0 := by
  exact hg.2.2.2.1 j x hx

/-- Every interior subdivision node is a local extremum of `g`. -/
theorem IsFoldingDomainFunction.isLocalExtr {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) {j : ℕ}
    (hj0 : 0 < j) (hjk : j < k) : IsLocalExtr g (nodes ⟨j, by omega⟩) := by
  exact hg.2.2.2.2 j hj0 hjk

/-- Partition intervals `A_j` of `[a, b]`: half-open `[α_j, α_{j+1})` for `j + 1 < k` and closed
`[α_{k-1}, α_k]` for the final cell `j + 1 = k`. -/
def fdfCell {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) : Set ℝ :=
  if j.val + 1 < k then Ico (nodes j.castSucc) (nodes j.succ)
  else Icc (nodes j.castSucc) (nodes j.succ)

/-- Definitional expansion of `fdfCell`. -/
theorem fdfCell_def {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) :
    fdfCell nodes j =
      if j.val + 1 < k then Ico (nodes j.castSucc) (nodes j.succ)
      else Icc (nodes j.castSucc) (nodes j.succ) := by
  rfl

/-- For non-final indices `j.val + 1 < k`, `fdfCell nodes j` is the half-open interval
`[nodes j.castSucc, nodes j.succ)`. -/
@[simp]
theorem fdfCell_of_lt {k : ℕ} (nodes : Fin (k + 1) → ℝ) {j : Fin k} (hj : j.val + 1 < k) :
    fdfCell nodes j = Ico (nodes j.castSucc) (nodes j.succ) := by
  simp [fdfCell, hj]

/-- For the final index `j.val + 1 = k`, `fdfCell nodes j` is the closed interval
`[nodes j.castSucc, nodes j.succ]`. -/
@[simp]
theorem fdfCell_of_last {k : ℕ} (nodes : Fin (k + 1) → ℝ) {j : Fin k} (hj : ¬ j.val + 1 < k) :
    fdfCell nodes j = Icc (nodes j.castSucc) (nodes j.succ) := by
  simp [fdfCell, hj]

/-! ### Increments, total variation, unfolding map, and inverse -/

/-- Signed variation `λ_j = g(α_{j+1}) - g(α_j)` across the `j`-th subinterval. -/
def fdfDelta (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) : ℝ :=
  g (nodes j.succ) - g (nodes j.castSucc)

/-- Definitional expansion of `fdfDelta`. -/
theorem fdfDelta_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) :
    fdfDelta g nodes j = g (nodes j.succ) - g (nodes j.castSucc) := by
  rfl

/-- Pointwise evaluation of `fdfDelta`. -/
@[simp]
theorem fdfDelta_apply (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) :
    fdfDelta g nodes j = g (nodes j.succ) - g (nodes j.castSucc) := by
  rfl

/-- Total variation `S_Λ = ∑_{j=0}^{k-1} |λ_j|` of `g` along the subdivision. -/
def fdfTotalVar (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j : Fin k, |fdfDelta g nodes j|

/-- Definitional expansion of `fdfTotalVar`. -/
theorem fdfTotalVar_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    fdfTotalVar g nodes = ∑ j : Fin k, |fdfDelta g nodes j| := by
  rfl

/-- Cumulative variation `m_j = ∑_{r < j} |λ_r|` up to node `j : Fin (k + 1)`. -/
def fdfCumVar (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val < j.val), |fdfDelta g nodes r|

/-- Definitional expansion of `fdfCumVar`. -/
theorem fdfCumVar_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    fdfCumVar g nodes j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val < j.val), |fdfDelta g nodes r| := by
  rfl

/-- At `j = 0`, the cumulative variation `m_0` is `0`. -/
@[simp]
theorem fdfCumVar_zero (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    fdfCumVar g nodes 0 = 0 := by
  simp [fdfCumVar]

/-- At `j = Fin.last k`, the cumulative variation `m_k` equals `fdfTotalVar g nodes`. -/
@[simp]
theorem fdfCumVar_last (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    fdfCumVar g nodes (Fin.last k) = fdfTotalVar g nodes := by
  simp only [fdfCumVar, Fin.val_last, fdfTotalVar]
  congr 1
  ext r
  simp

/-- The unfolded monotone function `ĝ(x) = m_{j-1} + |g(x) - g(α_{j-1})|` on each cell `A_j`. -/
noncomputable def unfoldFDF (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (x : ℝ) : ℝ := by
  classical
  exact ∑ j : Fin k,
    if x ∈ fdfCell nodes j then fdfCumVar g nodes j.castSucc + |g x - g (nodes j.castSucc)|
    else 0

/-- Definitional expansion of `unfoldFDF`. -/
theorem unfoldFDF_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (x : ℝ) :
    unfoldFDF g nodes x = by
      classical
      exact ∑ j : Fin k,
        if x ∈ fdfCell nodes j then fdfCumVar g nodes j.castSucc + |g x - g (nodes j.castSucc)|
        else 0 := by
  rfl

/-- The cumulative inverse map `η = ĝ⁻¹ : [0, S_Λ] → [a, b]` on the unfolded domain. -/
noncomputable def invFDF (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (u : ℝ) : ℝ :=
  Function.invFunOn (unfoldFDF g nodes) (Icc (nodes 0) (nodes (Fin.last k))) u

/-- Definitional expansion of `invFDF`. -/
theorem invFDF_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (u : ℝ) :
    invFDF g nodes u =
      Function.invFunOn (unfoldFDF g nodes) (Icc (nodes 0) (nodes (Fin.last k))) u := by
  rfl

/-! ### Critical values, active layer indices, and pushforward density -/

/-- The finite set `B = {g(α_i) : i = 0, …, k}` of values of `g` at the subdivision nodes. -/
noncomputable def critValFinset (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun j : Fin (k + 1) ↦ g (nodes j))

/-- Definitional expansion of `critValFinset`. -/
theorem critValFinset_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    critValFinset g nodes = by
      classical
      exact Finset.univ.image (fun j : Fin (k + 1) ↦ g (nodes j)) := by
  rfl

/-- Membership characterization for `critValFinset`. -/
@[simp]
theorem mem_critValFinset_iff {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {y : ℝ} :
    y ∈ critValFinset g nodes ↔ ∃ j : Fin (k + 1), g (nodes j) = y := by
  classical
  simp [critValFinset]

/-- The set `B` of node values is always nonempty. -/
theorem critValFinset_nonempty (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    (critValFinset g nodes).Nonempty := by
  exact ⟨g (nodes 0), mem_critValFinset_iff.mpr ⟨0, rfl⟩⟩

/-- Minimum critical value `b_0 = min B`. -/
noncomputable def critValMin (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) : ℝ :=
  (critValFinset g nodes).min' (critValFinset_nonempty g nodes)

/-- Definitional expansion of `critValMin`. -/
theorem critValMin_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    critValMin g nodes = (critValFinset g nodes).min' (critValFinset_nonempty g nodes) := by
  rfl

/-- Maximum critical value `b_ℓ = max B`. -/
noncomputable def critValMax (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) : ℝ :=
  (critValFinset g nodes).max' (critValFinset_nonempty g nodes)

/-- Definitional expansion of `critValMax`. -/
theorem critValMax_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    critValMax g nodes = (critValFinset g nodes).max' (critValFinset_nonempty g nodes) := by
  rfl

/-- Number `ℓ = #B - 1` of critical-value subintervals `[b_{i-1}, b_i]`. -/
noncomputable def critValCount (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) : ℕ :=
  (critValFinset g nodes).card - 1

/-- Definitional expansion of `critValCount`. -/
theorem critValCount_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    critValCount g nodes = (critValFinset g nodes).card - 1 := by
  rfl

/-- Cardinality of `critValFinset` equals `critValCount g nodes + 1`. -/
theorem card_critValFinset (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    (critValFinset g nodes).card = critValCount g nodes + 1 := by
  have hpos : 0 < (critValFinset g nodes).card :=
    Finset.card_pos.mpr (critValFinset_nonempty g nodes)
  rw [critValCount_def]
  omega

/-- Strictly increasing enumeration `b_0 < b_1 < … < b_ℓ` of `critValFinset g nodes`. -/
noncomputable def critValSeq (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    Fin (critValCount g nodes + 1) → ℝ :=
  fun i ↦ (critValFinset g nodes).orderEmbOfFin (card_critValFinset g nodes) i

/-- Definitional expansion of `critValSeq`. -/
theorem critValSeq_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    critValSeq g nodes =
      fun i ↦ (critValFinset g nodes).orderEmbOfFin (card_critValFinset g nodes) i := by
  rfl

/-- Active layer index set `I(y) = {j : Fin k | ∃ x ∈ A_j, g(x) = y}` for a target value `y`. -/
noncomputable def fdfIndexSet (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun j : Fin k ↦ ∃ x ∈ fdfCell nodes j, g x = y)

/-- Definitional expansion of `fdfIndexSet`. -/
theorem fdfIndexSet_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    fdfIndexSet g nodes y = by
      classical
      exact Finset.univ.filter (fun j : Fin k ↦ ∃ x ∈ fdfCell nodes j, g x = y) := by
  rfl

/-- Membership characterization for `fdfIndexSet`. -/
@[simp]
theorem mem_fdfIndexSet_iff_exists {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {y : ℝ}
    {j : Fin k} :
    j ∈ fdfIndexSet g nodes y ↔ ∃ x ∈ fdfCell nodes j, g x = y := by
  classical
  simp [fdfIndexSet]

/-- Unfolded layer coordinate `u_j(y) = m_{j-1} + (y - g(α_{j-1})) * sign(λ_j)` on branch `j`. -/
noncomputable def fdfLayerCoord (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k)
    (y : ℝ) : ℝ :=
  fdfCumVar g nodes j.castSucc + (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j)

/-- Definitional expansion of `fdfLayerCoord`. -/
theorem fdfLayerCoord_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) (y : ℝ) :
    fdfLayerCoord g nodes j y =
      fdfCumVar g nodes j.castSucc +
        (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) := by
  rfl

/-- Pointwise evaluation of `fdfLayerCoord`. -/
@[simp]
theorem fdfLayerCoord_apply (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) (y : ℝ) :
    fdfLayerCoord g nodes j y =
      fdfCumVar g nodes j.castSucc +
        (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) := by
  rfl

/-- Local branch inverse `x_j(y) = η(u_j(y))` recovering the unique preimage of `y` in `A_j`. -/
noncomputable def fdfBranchInv (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k)
    (y : ℝ) : ℝ :=
  invFDF g nodes (fdfLayerCoord g nodes j y)

/-- Definitional expansion of `fdfBranchInv`. -/
theorem fdfBranchInv_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) (y : ℝ) :
    fdfBranchInv g nodes j y = invFDF g nodes (fdfLayerCoord g nodes j y) := by
  rfl

/-- Pointwise evaluation of `fdfBranchInv`. -/
@[simp]
theorem fdfBranchInv_apply (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) (y : ℝ) :
    fdfBranchInv g nodes j y = invFDF g nodes (fdfLayerCoord g nodes j y) := by
  rfl

/-- FDF pushforward probability density `μ_Y(y) = ∑_{j ∈ I(y)} μ_X(η(u_j(y))) * η'(u_j(y))` on
`[g_min, g_max] \ B`, extended by `0` outside. -/
noncomputable def fdfOutputDensity (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (μX : ℝ → ℝ)
    (y : ℝ) : ℝ := by
  classical
  exact if y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)
    then ∑ j ∈ fdfIndexSet g nodes y,
      μX (fdfBranchInv g nodes j y) * deriv (invFDF g nodes) (fdfLayerCoord g nodes j y)
    else 0

/-- Definitional expansion of `fdfOutputDensity`. -/
theorem fdfOutputDensity_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (μX : ℝ → ℝ)
    (y : ℝ) :
    fdfOutputDensity g nodes μX y = by
      classical
      exact if y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)
        then ∑ j ∈ fdfIndexSet g nodes y,
          μX (fdfBranchInv g nodes j y) * deriv (invFDF g nodes) (fdfLayerCoord g nodes j y)
        else 0 := by
  rfl

/-- Evaluation of `fdfOutputDensity` at a regular image point `y ∈ [g_min, g_max] \ B`. -/
@[simp]
theorem fdfOutputDensity_of_mem {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {μX : ℝ → ℝ}
    {y : ℝ}
    (hy : y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)) :
    fdfOutputDensity g nodes μX y =
      ∑ j ∈ fdfIndexSet g nodes y,
        μX (fdfBranchInv g nodes j y) * deriv (invFDF g nodes) (fdfLayerCoord g nodes j y) := by
  classical
  simp [fdfOutputDensity, hy]

/-- Evaluation of `fdfOutputDensity` outside `[g_min, g_max] \ B`. -/
@[simp]
theorem fdfOutputDensity_of_notMem {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {μX : ℝ → ℝ}
    {y : ℝ}
    (hy : y ∉ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)) :
    fdfOutputDensity g nodes μX y = 0 := by
  classical
  simp [fdfOutputDensity, hy]

end Papers.arxiv_2308_03455
