module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v1), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2302_04083.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Gossip Matrices, Homogeneity, Smoothness, Variance, and Topology Metrics

Gossip-matrix predicates, spectral gap, client gradient homogeneity, Lipschitz smoothness, bounded
local/global variance assumptions, stochastic sampling assumptions, and network topology metrics
for `arXiv:2302.04083v1` (*Improving the Model Consistency of Decentralized Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.IsGossipMatrix`, `Papers.arxiv_2302_04083.spectralParam`,
  `Papers.arxiv_2302_04083.spectralGap`: symmetric gossip matrix predicates and spectral gap on
  an undirected client graph.
* `Papers.arxiv_2302_04083.clientHomogeneity`, `Papers.arxiv_2302_04083.homogeneityParam`,
  `Papers.arxiv_2302_04083.HasBoundedHomogeneity`,
  `Papers.arxiv_2302_04083.HasHomogeneityBound`: client gradient heterogeneity parameters and
  boundedness guards.
* `Papers.arxiv_2302_04083.IsLipschitzSmooth`,
  `Papers.arxiv_2302_04083.IsSampleLipschitzSmooth`,
  `Papers.arxiv_2302_04083.HasBoundedGlobalVariance`,
  `Papers.arxiv_2302_04083.globalVarianceParam`,
  `Papers.arxiv_2302_04083.hasBoundedGlobalVariance_globalVarianceParam`,
  `Papers.arxiv_2302_04083.globalVarianceParam_sq_le_homogeneityParam_sq`,
  `Papers.arxiv_2302_04083.globalVarianceParam_le_homogeneityParam`,
  `Papers.arxiv_2302_04083.HasBoundedVariance`,
  `Papers.arxiv_2302_04083.HasPrintedTwoPointVariance`,
  `Papers.arxiv_2302_04083.IsIIDSampleSchedule`: Lipschitz smoothness, tightest global variance
  parameter and its comparison with `homogeneityParam`, single-point and printed two-point
  variance conditions, and independent stochastic mini-batch sampling.
* `Papers.arxiv_2302_04083.phiMetric`, `Papers.arxiv_2302_04083.paperDenom`,
  `Papers.arxiv_2302_04083.paperAlpha`, `Papers.arxiv_2302_04083.paperBeta`: multi-gossip
  topology factor and explicit rate expressions from the source paper.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v1`):

* Unlabelled gossip-matrix definition (`main.tex:341-348`): `IsGossipMatrix`, `spectralParam`,
  `spectralGap`.
* Definition `\label{noniid_para}` (`main.tex:350-356`): `clientHomogeneity`, `homogeneityParam`,
  `HasBoundedHomogeneity`, `HasHomogeneityBound`.
* Assumption `\label{Lipschitzian_gradient}` (`main.tex:358-363`): `IsLipschitzSmooth`,
  `IsSampleLipschitzSmooth`, `IsLipschitzSmooth.hasLipschitzGrad`,
  `IsLipschitzSmooth.avgFun_hasLipschitzGrad`.
* Assumption `\label{Bounded_variance}` (`main.tex:366-373`): `HasBoundedGlobalVariance`,
  `HasBoundedVariance`, `HasPrintedTwoPointVariance`, `IsIIDSampleSchedule`,
  `hasBoundedGlobalVariance_of_homogeneityParam`, `globalVarianceParam`,
  `hasBoundedGlobalVariance_globalVarianceParam`, `globalVarianceParam_sq_le_homogeneityParam_sq`,
  `globalVarianceParam_le_homogeneityParam`.
* Equations in Theorem `\label{th:conve_DFedSAM}` (`main.tex:384-406`) and Remark at
  `main.tex:493-495`: `phiMetric`, `phiMetric_one`, `phiMetric_one_le`, `paperDenom`,
  `paperAlpha`, `paperBeta`.

## Formalization notes

In `arXiv:2302.04083v1`, Assumption `\label{Bounded_variance}` (`main.tex:370`) prints two free
points `y` and `x` in `E_{ξ_i} ‖∇ F_i(y; ξ_i) - ∇ f_i(x)‖^2 ≤ σ_l^2`, which excludes non-affine
smooth objectives; `HasBoundedVariance` formalizes the standard single-point condition `y = x`
while `HasPrintedTwoPointVariance` records the literal printed formula for disproof in
`Counterexamples.lean`. In addition, `main.tex:822, 1047, 1179` invoke samplewise Lipschitz
continuity of `x ↦ ∇ F_i(x; ξ)`, formalized explicitly by `IsSampleLipschitzSmooth`. See
`Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace

/-! ### 1. Gossip matrix, spectral gap, and homogeneity parameter -/

section GossipAndHomogeneity

/-- Symmetric gossip / mixing matrix on an undirected client graph `G : SimpleGraph (Fin m)` with
entries in `[0, 1]`, graph-compatible strict positivity, one-dimensional consensus nullspace
`ker(I - W) = span{1}`, and spectral sandwich `I - W ⪰ 0` and `W + I ≻ 0`. -/
def IsGossipMatrix {m : ℕ} (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j : Fin m, 0 ≤ W i j ∧ W i j ≤ 1) ∧
  (∀ i j : Fin m, (i ≠ j ∧ ¬ G.Adj i j → W i j = 0) ∧ ((i = j ∨ G.Adj i j) → 0 < W i j)) ∧
  W.IsSymm ∧
  (∀ v : Fin m → ℝ, (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c) ∧
  (1 - W).PosSemidef ∧
  (W + 1).PosDef

/-- Defining equation for `IsGossipMatrix`. -/
theorem isGossipMatrix_def {m : ℕ} (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) :
    IsGossipMatrix G W =
      ((∀ i j : Fin m, 0 ≤ W i j ∧ W i j ≤ 1) ∧
      (∀ i j : Fin m, (i ≠ j ∧ ¬ G.Adj i j → W i j = 0) ∧ ((i = j ∨ G.Adj i j) → 0 < W i j)) ∧
      W.IsSymm ∧
      (∀ v : Fin m → ℝ, (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c) ∧
      (1 - W).PosSemidef ∧
      (W + 1).PosDef) := by rfl

@[simp, grind =]
theorem isGossipMatrix_iff {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} :
    IsGossipMatrix G W ↔
      (∀ i j : Fin m, 0 ≤ W i j ∧ W i j ≤ 1) ∧
      (∀ i j : Fin m, (i ≠ j ∧ ¬ G.Adj i j → W i j = 0) ∧ ((i = j ∨ G.Adj i j) → 0 < W i j)) ∧
      W.IsSymm ∧
      (∀ v : Fin m → ℝ, (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c) ∧
      (1 - W).PosSemidef ∧
      (W + 1).PosDef := by rfl

namespace IsGossipMatrix

variable {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}

/-- Entries of a gossip matrix are nonnegative. -/
theorem entry_nonneg (hW : IsGossipMatrix G W) (i j : Fin m) : 0 ≤ W i j := (hW.1 i j).1

/-- Entries of a gossip matrix are at most `1`. -/
theorem entry_le_one (hW : IsGossipMatrix G W) (i j : Fin m) : W i j ≤ 1 := (hW.1 i j).2

/-- Off-diagonal entries outside `G` vanish. -/
theorem entry_eq_zero_of_not_adj (hW : IsGossipMatrix G W) {i j : Fin m}
    (hne : i ≠ j) (hadj : ¬ G.Adj i j) : W i j = 0 := (hW.2.1 i j).1 ⟨hne, hadj⟩

/-- Diagonal entries of a gossip matrix are strictly positive. -/
theorem diag_pos (hW : IsGossipMatrix G W) (i : Fin m) : 0 < W i i := (hW.2.1 i i).2 (Or.inl rfl)

/-- Adjacent off-diagonal entries of a gossip matrix are strictly positive. -/
theorem entry_pos_of_adj (hW : IsGossipMatrix G W) {i j : Fin m} (hadj : G.Adj i j) :
    0 < W i j := (hW.2.1 i j).2 (Or.inr hadj)

/-- A gossip matrix is symmetric. -/
theorem isSymm (hW : IsGossipMatrix G W) : W.IsSymm := hW.2.2.1

/-- A real symmetric gossip matrix is Hermitian. -/
theorem isHermitian (hW : IsGossipMatrix G W) : W.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hW.isSymm i) j

/-- Nullspace characterization `(1 - W) *ᵥ v = 0 ↔ ∃ c, v = fun _ ↦ c`. -/
theorem sub_one_mulVec_eq_zero_iff (hW : IsGossipMatrix G W) (v : Fin m → ℝ) :
    (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := hW.2.2.2.1 v

/-- `1 - W` is positive semidefinite. -/
theorem one_sub_posSemidef (hW : IsGossipMatrix G W) : (1 - W).PosSemidef := hW.2.2.2.2.1

/-- `W + 1` is positive definite. -/
theorem add_one_posDef (hW : IsGossipMatrix G W) : (W + 1).PosDef := hW.2.2.2.2.2

/-- Every gossip matrix fixes the all-ones vector `W *ᵥ 1 = 1`. -/
theorem mulVec_one (hW : IsGossipMatrix G W) : W *ᵥ (1 : Fin m → ℝ) = 1 := by
  have h0 : (1 - W) *ᵥ (1 : Fin m → ℝ) = 0 :=
    (hW.sub_one_mulVec_eq_zero_iff 1).mpr ⟨1, rfl⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  exact h0.symm

/-- Every gossip matrix is doubly stochastic. -/
theorem mem_doublyStochastic (hW : IsGossipMatrix G W) :
    W ∈ doublyStochastic ℝ (Fin m) := by
  rw [_root_.mem_doublyStochastic]
  refine ⟨hW.entry_nonneg, hW.mulVec_one, ?_⟩
  ext j
  have hj := congr_fun hW.mulVec_one j
  simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, hW.isSymm.apply] using hj

end IsGossipMatrix

/-- Second-largest-modulus eigenvalue parameter `λ = max(|λ₂(W)|, |λ_m(W)|)` for `2 ≤ m`
(and `0` for `m ≤ 1`). -/
def spectralParam {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) : ℝ :=
  if h : 2 ≤ m then
    max |(hW.isHermitian.eigenvalues₀ ⟨1, by simp; omega⟩)|
        |(hW.isHermitian.eigenvalues₀ ⟨m - 1, by simp; omega⟩)|
  else 0

/-- Defining equation for `spectralParam`. -/
theorem spectralParam_def {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) :
    spectralParam hW =
      if h : 2 ≤ m then
        max |(hW.isHermitian.eigenvalues₀ ⟨1, by simp; omega⟩)|
            |(hW.isHermitian.eigenvalues₀ ⟨m - 1, by simp; omega⟩)|
      else 0 := by rfl

/-- Spectral gap `1 - λ` of a gossip matrix `W`. -/
def spectralGap {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) : ℝ :=
  1 - spectralParam hW

/-- Defining equation for `spectralGap`. -/
theorem spectralGap_def {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) :
    spectralGap hW = 1 - spectralParam hW := by rfl

@[simp, grind =]
theorem spectralGap_apply {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) :
    spectralGap hW = 1 - spectralParam hW := by rfl

/-- Boundedness guard ensuring each client gradient-mismatch supremum `β_i` is finite. -/
def HasBoundedHomogeneity {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i : Fin m, BddAbove (range fun x ↦ ‖gradient (f i) x - gradient (avgFun f) x‖)

/-- Defining equation for `HasBoundedHomogeneity`. -/
theorem hasBoundedHomogeneity_def {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedHomogeneity f =
      ∀ i : Fin m, BddAbove (range fun x ↦ ‖gradient (f i) x - gradient (avgFun f) x‖) := by rfl

@[simp, grind =]
theorem hasBoundedHomogeneity_iff {m d : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasBoundedHomogeneity f ↔
      ∀ i : Fin m, BddAbove (range fun x ↦ ‖gradient (f i) x - gradient (avgFun f) x‖) := by rfl

/-- Explicit uniform upper-bound form `∀ i x, ‖∇ f_i(x) - ∇ f(x)‖ ≤ β` of gradient homogeneity. -/
def HasHomogeneityBound {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    ‖gradient (f i) x - gradient (avgFun f) x‖ ≤ β

/-- Defining equation for `HasHomogeneityBound`. -/
theorem hasHomogeneityBound_def {m d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    HasHomogeneityBound f β =
      (0 ≤ β ∧ ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
        ‖gradient (f i) x - gradient (avgFun f) x‖ ≤ β) := by rfl

@[simp, grind =]
theorem hasHomogeneityBound_iff {m d : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} :
    HasHomogeneityBound f β ↔
      0 ≤ β ∧ ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
        ‖gradient (f i) x - gradient (avgFun f) x‖ ≤ β := by rfl

/-- Client-level homogeneity parameter `β_i = sup_x ‖∇ f_i(x) - ∇ f(x)‖`. -/
def clientHomogeneity {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m) : ℝ :=
  sSup (range fun x ↦ ‖gradient (f i) x - gradient (avgFun f) x‖)

/-- Defining equation for `clientHomogeneity`. -/
theorem clientHomogeneity_def {m d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m) :
    clientHomogeneity f i =
      sSup (range fun x ↦ ‖gradient (f i) x - gradient (avgFun f) x‖) := by rfl

/-- Global homogeneity parameter `β = max_{1 ≤ i ≤ m} β_i` (equal to `0` when `m = 0`). -/
def homogeneityParam {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨆ i : Fin m, clientHomogeneity f i

/-- Defining equation for `homogeneityParam`. -/
theorem homogeneityParam_def {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    homogeneityParam f = ⨆ i : Fin m, clientHomogeneity f i := by rfl

/-- Under `HasBoundedHomogeneity f`, `homogeneityParam f` satisfies `HasHomogeneityBound`. -/
theorem hasHomogeneityBound_homogeneityParam {m d : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : HasBoundedHomogeneity f) :
    HasHomogeneityBound f (homogeneityParam f) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨?_, fun i ↦ Fin.elim0 i⟩
    simp [homogeneityParam, iSup]
  · refine ⟨?_, fun i x ↦ ?_⟩
    · have h0 : 0 ≤ clientHomogeneity f ⟨0, hm⟩ := by
        have hmem : ‖gradient (f ⟨0, hm⟩) 0 - gradient (avgFun f) 0‖ ∈
            range (fun y ↦ ‖gradient (f ⟨0, hm⟩) y - gradient (avgFun f) y‖) := ⟨0, rfl⟩
        exact (norm_nonneg _).trans (le_csSup (hbdd ⟨0, hm⟩) hmem)
      exact h0.trans (le_ciSup (Finite.bddAbove_range (clientHomogeneity f)) ⟨0, hm⟩)
    · have hci : ‖gradient (f i) x - gradient (avgFun f) x‖ ≤ clientHomogeneity f i :=
        le_csSup (hbdd i) ⟨x, rfl⟩
      exact hci.trans (le_ciSup (Finite.bddAbove_range (clientHomogeneity f)) i)

end GossipAndHomogeneity

/-! ### 2. Smoothness, bounded variance, and stochastic sampling assumptions -/

section SmoothnessAssumptions

variable {m d : ℕ} {Ξ : Type*}

/-- `L`-Lipschitz gradient smoothness of a family of client objectives `f_i`. -/
def IsLipschitzSmooth (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
    ∀ (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)),
      ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖

/-- Defining equation for `IsLipschitzSmooth`. -/
theorem isLipschitzSmooth_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    IsLipschitzSmooth f L =
      (0 ≤ L ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
        ∀ (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)),
          ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖) := by rfl

@[simp, grind =]
theorem isLipschitzSmooth_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} :
    IsLipschitzSmooth f L ↔
      0 ≤ L ∧ (∀ i : Fin m, Differentiable ℝ (f i)) ∧
        ∀ (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)),
          ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖ := by rfl

/-- Samplewise `L`-Lipschitz gradient smoothness of `x ↦ F_i(x; z)` for every sample `z`. -/
def IsSampleLipschitzSmooth (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∀ (i : Fin m) (z : Ξ), Differentiable ℝ (fun x ↦ F i x z)) ∧
    ∀ (i : Fin m) (z : Ξ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖sampleGrad F i x z - sampleGrad F i y z‖ ≤ L * ‖x - y‖

/-- Defining equation for `IsSampleLipschitzSmooth`. -/
theorem isSampleLipschitzSmooth_def
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (L : ℝ) :
    IsSampleLipschitzSmooth F L =
      (0 ≤ L ∧ (∀ (i : Fin m) (z : Ξ), Differentiable ℝ (fun x ↦ F i x z)) ∧
        ∀ (i : Fin m) (z : Ξ) (x y : EuclideanSpace ℝ (Fin d)),
          ‖sampleGrad F i x z - sampleGrad F i y z‖ ≤ L * ‖x - y‖) := by rfl

@[simp, grind =]
theorem isSampleLipschitzSmooth_iff
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L : ℝ} :
    IsSampleLipschitzSmooth F L ↔
      0 ≤ L ∧ (∀ (i : Fin m) (z : Ξ), Differentiable ℝ (fun x ↦ F i x z)) ∧
        ∀ (i : Fin m) (z : Ξ) (x y : EuclideanSpace ℝ (Fin d)),
          ‖sampleGrad F i x z - sampleGrad F i y z‖ ≤ L * ‖x - y‖ := by rfl

namespace IsLipschitzSmooth

/-- Bridge from `IsLipschitzSmooth` to `TauCeti.HasLipschitzGrad` on client `i`. -/
theorem hasLipschitzGrad {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsLipschitzSmooth f L) (i : Fin m) :
    TauCeti.HasLipschitzGrad L (f i) (gradient (f i)) := by
  refine ⟨hf.1, fun x ↦ ?_, hf.2.2 i⟩
  exact ((hf.2.1 i x).hasGradientAt).hasFDerivAt

/-- Fréchet derivative of `avgFun f` at `x` in terms of the averaged client gradients. -/
theorem hasFDerivAt_avgFun {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsLipschitzSmooth f L) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (avgFun f)
      (innerSL ℝ ((m : ℝ)⁻¹ • ∑ i : Fin m, gradient (f i) x)) x := by
  have hsum : HasFDerivAt (∑ i ∈ (Finset.univ : Finset (Fin m)), f i)
      (∑ i ∈ (Finset.univ : Finset (Fin m)), innerSL ℝ (gradient (f i) x)) x :=
    HasFDerivAt.sum fun i _ ↦ ((hf.2.1 i x).hasGradientAt).hasFDerivAt
  have hsmul := hsum.const_smul (m : ℝ)⁻¹
  have hfn : ((m : ℝ)⁻¹ • ∑ i ∈ (Finset.univ : Finset (Fin m)), f i) = avgFun f := by
    ext y; simp
  rw [hfn] at hsmul
  simpa [map_smul, map_sum] using hsmul

/-- Gradient of the client average `avgFun f` equals `(m : ℝ)⁻¹ • ∑ i, gradient (f i) x`. -/
theorem gradient_avgFun {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsLipschitzSmooth f L) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (avgFun f) x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradient (f i) x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hf.hasFDerivAt_avgFun x)).gradient

/-- Differentiability of `avgFun f` under `IsLipschitzSmooth`. -/
theorem differentiable_avgFun {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsLipschitzSmooth f L) : Differentiable ℝ (avgFun f) :=
  fun x ↦ (hf.hasFDerivAt_avgFun x).differentiableAt

/-- `avgFun f` inherits `TauCeti.HasLipschitzGrad L` from `IsLipschitzSmooth f L`. -/
theorem avgFun_hasLipschitzGrad {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsLipschitzSmooth f L) :
    TauCeti.HasLipschitzGrad L (avgFun f) (gradient (avgFun f)) := by
  refine ⟨hf.1, fun x ↦ ((hf.differentiable_avgFun x).hasGradientAt).hasFDerivAt, fun x y ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hf.gradient_avgFun x, hf.gradient_avgFun y]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, sub_self, norm_zero]
    exact mul_nonneg hf.1 (norm_nonneg _)
  · rw [hf.gradient_avgFun x, hf.gradient_avgFun y, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg m)]
    calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (gradient (f i) x - gradient (f i) y)‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (f i) y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf.2.2 i x y)
            (inv_nonneg.mpr (Nat.cast_nonneg m))
      _ = L * ‖x - y‖ := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          simp [Finset.sum_const, hm0]

end IsLipschitzSmooth

/-- Bounded global gradient variance `(1 / m) ∑_{i=1}^m ‖∇ f_i(x) - ∇ f(x)‖^2 ≤ σ_g^2`. -/
def HasBoundedGlobalVariance (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (σ_g : ℝ) : Prop :=
  0 ≤ σ_g ∧ ∀ x : EuclideanSpace ℝ (Fin d),
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 ≤ σ_g ^ 2

/-- Defining equation for `HasBoundedGlobalVariance`. -/
theorem hasBoundedGlobalVariance_def
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (σ_g : ℝ) :
    HasBoundedGlobalVariance f σ_g =
      (0 ≤ σ_g ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 ≤ σ_g ^ 2) := by
  rfl

@[simp, grind =]
theorem hasBoundedGlobalVariance_iff
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {σ_g : ℝ} :
    HasBoundedGlobalVariance f σ_g ↔
      0 ≤ σ_g ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 ≤ σ_g ^ 2 := by
  rfl

/-- Any uniform homogeneity bound `β` furnishes a valid global variance bound `σ_g = β`. -/
theorem hasBoundedGlobalVariance_of_hasHomogeneityBound
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hβ : HasHomogeneityBound f β) :
    HasBoundedGlobalVariance f β := by
  refine ⟨hβ.1, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sq_nonneg]
  · calc (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, β ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg m))
          exact pow_le_pow_left₀ (norm_nonneg _) (hβ.2 i x) 2
      _ = β ^ 2 := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          simp [Finset.sum_const, hm0]

/-- The homogeneity parameter `β = homogeneityParam f` bounds the global gradient variance
`(1 / m) ∑_{i=1}^m ‖∇ f_i(x) - ∇ f(x)‖^2 ≤ β^2`. -/
theorem hasBoundedGlobalVariance_of_homogeneityParam
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : HasBoundedHomogeneity f) :
    HasBoundedGlobalVariance f (homogeneityParam f) :=
  hasBoundedGlobalVariance_of_hasHomogeneityBound (hasHomogeneityBound_homogeneityParam hbdd)

/-- Tightest global gradient variance constant
`σ_g = √(sup_x (1 / m) ∑_{i=1}^m ‖∇ f_i(x) - ∇ f(x)‖^2)`. -/
def globalVarianceParam (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (sSup (range fun x ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2))

/-- Defining equation for `globalVarianceParam`. -/
theorem globalVarianceParam_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalVarianceParam f =
      Real.sqrt (sSup (range fun x ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2)) := by
  rfl

/-- Nonnegativity of `globalVarianceParam f`. -/
theorem globalVarianceParam_nonneg (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ globalVarianceParam f :=
  Real.sqrt_nonneg _

private theorem bddAbove_globalVarianceRange
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : HasBoundedHomogeneity f) :
    BddAbove (range fun x ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2) := by
  refine ⟨homogeneityParam f ^ 2, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (hasBoundedGlobalVariance_of_homogeneityParam hbdd).2 x

private theorem zero_le_sSup_globalVarianceRange
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : HasBoundedHomogeneity f) :
    0 ≤ sSup (range fun x ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2) := by
  have h0 : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) 0 - gradient (avgFun f) 0‖ ^ 2 := by
    positivity
  exact h0.trans (le_csSup (bddAbove_globalVarianceRange hbdd) ⟨0, rfl⟩)

/-- Under `HasBoundedHomogeneity f`, `globalVarianceParam f` satisfies
`HasBoundedGlobalVariance`. -/
theorem hasBoundedGlobalVariance_globalVarianceParam
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : HasBoundedHomogeneity f) :
    HasBoundedGlobalVariance f (globalVarianceParam f) := by
  refine ⟨globalVarianceParam_nonneg f, fun x ↦ ?_⟩
  rw [globalVarianceParam_def, Real.sq_sqrt (zero_le_sSup_globalVarianceRange hbdd)]
  exact le_csSup (bddAbove_globalVarianceRange hbdd) ⟨x, rfl⟩

/-- Under `HasBoundedHomogeneity f`, the squared tightest global variance constant satisfies
`σ_g^2 ≤ β^2`. -/
theorem globalVarianceParam_sq_le_homogeneityParam_sq
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : HasBoundedHomogeneity f) :
    globalVarianceParam f ^ 2 ≤ homogeneityParam f ^ 2 := by
  rw [globalVarianceParam_def, Real.sq_sqrt (zero_le_sSup_globalVarianceRange hbdd)]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  exact (hasBoundedGlobalVariance_of_homogeneityParam hbdd).2 x

/-- Under `HasBoundedHomogeneity f`, the tightest global variance constant satisfies `σ_g ≤ β`. -/
theorem globalVarianceParam_le_homogeneityParam
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : HasBoundedHomogeneity f) :
    globalVarianceParam f ≤ homogeneityParam f :=
  (abs_le_of_sq_le_sq' (globalVarianceParam_sq_le_homogeneityParam_sq hbdd)
    (hasBoundedGlobalVariance_of_homogeneityParam hbdd).1).2

end SmoothnessAssumptions

section VarianceAndSampling

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

/-- Repaired single-point bounded local and global variance assumption for stochastic finite-sum
optimization, bundling sample measurability/integrability, unbiased sample gradients, single-point
local variance `E_{ξ ~ D_i} ‖∇ F_i(x; ξ) - ∇ f_i(x)‖^2 ≤ σ_l^2`, and global variance `σ_g^2`. -/
def HasBoundedVariance (𝒟 : Fin m → Measure Ξ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (σ_l σ_g : ℝ) : Prop :=
  0 ≤ σ_l ∧ 0 ≤ σ_g ∧
  (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), Measurable (fun z ↦ F i x z)) ∧
  (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), Integrable (fun z ↦ F i x z) (𝒟 i)) ∧
  (∀ i : Fin m, Differentiable ℝ (localObj 𝒟 F i)) ∧
  (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    Integrable (sampleGrad F i x) (𝒟 i) ∧
      ∫ z, sampleGrad F i x z ∂(𝒟 i) = gradient (localObj 𝒟 F i) x) ∧
  (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    Integrable (fun z ↦ ‖sampleGrad F i x z - gradient (localObj 𝒟 F i) x‖ ^ 2) (𝒟 i) ∧
      ∫ z, ‖sampleGrad F i x z - gradient (localObj 𝒟 F i) x‖ ^ 2 ∂(𝒟 i) ≤ σ_l ^ 2) ∧
  HasBoundedGlobalVariance (localObj 𝒟 F) σ_g

/-- Defining equation for `HasBoundedVariance`. -/
theorem hasBoundedVariance_def (𝒟 : Fin m → Measure Ξ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (σ_l σ_g : ℝ) :
    HasBoundedVariance 𝒟 F σ_l σ_g =
      (0 ≤ σ_l ∧ 0 ≤ σ_g ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), Measurable (fun z ↦ F i x z)) ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), Integrable (fun z ↦ F i x z) (𝒟 i)) ∧
      (∀ i : Fin m, Differentiable ℝ (localObj 𝒟 F i)) ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
        Integrable (sampleGrad F i x) (𝒟 i) ∧
          ∫ z, sampleGrad F i x z ∂(𝒟 i) = gradient (localObj 𝒟 F i) x) ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
        Integrable (fun z ↦ ‖sampleGrad F i x z - gradient (localObj 𝒟 F i) x‖ ^ 2) (𝒟 i) ∧
          ∫ z, ‖sampleGrad F i x z - gradient (localObj 𝒟 F i) x‖ ^ 2 ∂(𝒟 i) ≤ σ_l ^ 2) ∧
      HasBoundedGlobalVariance (localObj 𝒟 F) σ_g) := by rfl

@[simp, grind =]
theorem hasBoundedVariance_iff {𝒟 : Fin m → Measure Ξ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {σ_l σ_g : ℝ} :
    HasBoundedVariance 𝒟 F σ_l σ_g ↔
      0 ≤ σ_l ∧ 0 ≤ σ_g ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), Measurable (fun z ↦ F i x z)) ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), Integrable (fun z ↦ F i x z) (𝒟 i)) ∧
      (∀ i : Fin m, Differentiable ℝ (localObj 𝒟 F i)) ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
        Integrable (sampleGrad F i x) (𝒟 i) ∧
          ∫ z, sampleGrad F i x z ∂(𝒟 i) = gradient (localObj 𝒟 F i) x) ∧
      (∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
        Integrable (fun z ↦ ‖sampleGrad F i x z - gradient (localObj 𝒟 F i) x‖ ^ 2) (𝒟 i) ∧
          ∫ z, ‖sampleGrad F i x z - gradient (localObj 𝒟 F i) x‖ ^ 2 ∂(𝒟 i) ≤ σ_l ^ 2) ∧
      HasBoundedGlobalVariance (localObj 𝒟 F) σ_g := by rfl

/-- Samplewise `L`-smoothness together with unbiased sample gradients implies `L`-smoothness of
the expected local objectives `localObj 𝒟 F`. -/
theorem isLipschitzSmooth_localObj_of_sample
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g) :
    IsLipschitzSmooth (localObj 𝒟 F) L := by
  refine ⟨hs.1, hv.2.2.2.2.1, fun i x y ↦ ?_⟩
  have hgx := hv.2.2.2.2.2.1 i x
  have hgy := hv.2.2.2.2.2.1 i y
  rw [← hgx.2, ← hgy.2, ← integral_sub hgx.1 hgy.1]
  calc ‖∫ z, (sampleGrad F i x z - sampleGrad F i y z) ∂(𝒟 i)‖
      ≤ ∫ z, ‖sampleGrad F i x z - sampleGrad F i y z‖ ∂(𝒟 i) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z, (L * ‖x - y‖) ∂(𝒟 i) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun z ↦ hs.2.2 i z x y)
    _ = L * ‖x - y‖ := by simp

/-- Literal printed two-point formula `∀ i x y, E_{ξ ~ D_i} ‖∇ F_i(y; ξ) - ∇ f_i(x)‖^2 ≤ σ_l^2`
from `main.tex:370`, recorded for counterexample verification. -/
def HasPrintedTwoPointVariance (𝒟 : Fin m → Measure Ξ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (σ_l : ℝ) : Prop :=
  0 ≤ σ_l ∧ ∀ (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)),
    Integrable (fun z ↦ ‖sampleGrad F i y z - gradient (localObj 𝒟 F i) x‖ ^ 2) (𝒟 i) ∧
      ∫ z, ‖sampleGrad F i y z - gradient (localObj 𝒟 F i) x‖ ^ 2 ∂(𝒟 i) ≤ σ_l ^ 2

/-- Defining equation for `HasPrintedTwoPointVariance`. -/
theorem hasPrintedTwoPointVariance_def (𝒟 : Fin m → Measure Ξ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (σ_l : ℝ) :
    HasPrintedTwoPointVariance 𝒟 F σ_l =
      (0 ≤ σ_l ∧ ∀ (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)),
        Integrable (fun z ↦ ‖sampleGrad F i y z - gradient (localObj 𝒟 F i) x‖ ^ 2) (𝒟 i) ∧
          ∫ z, ‖sampleGrad F i y z - gradient (localObj 𝒟 F i) x‖ ^ 2 ∂(𝒟 i) ≤ σ_l ^ 2) := by
  rfl

/-- Mutual independence and client marginal-law specification for the mini-batch sample schedule
`ξ : ℕ → ℕ → Fin m → Ω → Ξ`. -/
def IsIIDSampleSchedule (ℙ : Measure Ω) (𝒟 : Fin m → Measure Ξ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) : Prop :=
  (∀ (t k : ℕ) (i : Fin m), Measurable (ξ t k i)) ∧
  (∀ (t k : ℕ) (i : Fin m), Measure.map (ξ t k i) ℙ = 𝒟 i) ∧
  iIndepFun (fun p : ℕ × ℕ × Fin m ↦ ξ p.1 p.2.1 p.2.2) ℙ

/-- Defining equation for `IsIIDSampleSchedule`. -/
theorem isIIDSampleSchedule_def (ℙ : Measure Ω) (𝒟 : Fin m → Measure Ξ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) :
    IsIIDSampleSchedule ℙ 𝒟 ξ =
      ((∀ (t k : ℕ) (i : Fin m), Measurable (ξ t k i)) ∧
      (∀ (t k : ℕ) (i : Fin m), Measure.map (ξ t k i) ℙ = 𝒟 i) ∧
      iIndepFun (fun p : ℕ × ℕ × Fin m ↦ ξ p.1 p.2.1 p.2.2) ℙ) := by rfl

@[simp, grind =]
theorem isIIDSampleSchedule_iff {ℙ : Measure Ω} {𝒟 : Fin m → Measure Ξ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} :
    IsIIDSampleSchedule ℙ 𝒟 ξ ↔
      (∀ (t k : ℕ) (i : Fin m), Measurable (ξ t k i)) ∧
      (∀ (t k : ℕ) (i : Fin m), Measure.map (ξ t k i) ℙ = 𝒟 i) ∧
      iIndepFun (fun p : ℕ × ℕ × Fin m ↦ ξ p.1 p.2.1 p.2.2) ℙ := by rfl

end VarianceAndSampling

/-! ### 3. Multi-gossip topology factor `Φ(λ, m, Q)` and source rate expressions -/

section Metrics

/-- Multi-gossip topology metric
`Φ(λ, m, Q) = (λ^Q + 1) / ((1 - λ)^2 * m^(2 * (Q - 1))) + (λ^Q + 1) / (1 - λ^Q)^2`. -/
def phiMetric (lam : ℝ) (m Q : ℕ) : ℝ :=
  (lam ^ Q + 1) / ((1 - lam) ^ 2 * (m : ℝ) ^ (2 * (Q - 1))) +
    (lam ^ Q + 1) / (1 - lam ^ Q) ^ 2

/-- Defining equation for `phiMetric`. -/
theorem phiMetric_def (lam : ℝ) (m Q : ℕ) :
    phiMetric lam m Q =
      (lam ^ Q + 1) / ((1 - lam) ^ 2 * (m : ℝ) ^ (2 * (Q - 1))) +
        (lam ^ Q + 1) / (1 - lam ^ Q) ^ 2 := by rfl

/-- Pointwise formula for `phiMetric`. -/
theorem phiMetric_apply (lam : ℝ) (m Q : ℕ) :
    phiMetric lam m Q =
      (lam ^ Q + 1) / ((1 - lam) ^ 2 * (m : ℝ) ^ (2 * (Q - 1))) +
        (lam ^ Q + 1) / (1 - lam ^ Q) ^ 2 := by rfl

/-- At `Q = 1`, the multi-gossip topology metric simplifies to `2 * (λ + 1) / (1 - λ)^2`. -/
@[simp]
theorem phiMetric_one (lam : ℝ) (m : ℕ) :
    phiMetric lam m 1 = 2 * (lam + 1) / (1 - lam) ^ 2 := by
  simp [phiMetric]
  ring

/-- For `λ < 1`, `Φ(λ, m, 1) = 2 * (λ + 1) / (1 - λ)^2 ≤ 4 / (1 - λ)^2`. -/
theorem phiMetric_one_le {lam : ℝ} (h1 : lam < 1) (m : ℕ) :
    phiMetric lam m 1 ≤ 4 / (1 - lam) ^ 2 := by
  rw [phiMetric_one]
  have hpos : 0 < (1 - lam) ^ 2 := sq_pos_of_pos (sub_pos.mpr h1)
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- Nonnegativity of `Φ(λ, m, Q)` for `0 ≤ λ`. -/
theorem phiMetric_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (m Q : ℕ) :
    0 ≤ phiMetric lam m Q := by
  rw [phiMetric_def]
  positivity

/-- The sharp consensus factor `λ^(2Q) / (1 - λ^Q)^2` is bounded above by `Φ(λ, m, Q)` whenever
`λ ∈ [0, 1)` and `1 ≤ Q`. -/
theorem pow_two_mul_div_le_phiMetric {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (m : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2 ≤ phiMetric lam m Q := by
  rw [phiMetric_def]
  have hfirst : 0 ≤ (lam ^ Q + 1) / ((1 - lam) ^ 2 * (m : ℝ) ^ (2 * (Q - 1))) := by positivity
  have hpow1 : lam ^ (2 * Q) ≤ 1 := pow_le_one₀ h0 h1.le
  have hpowQ : 0 ≤ lam ^ Q := pow_nonneg h0 Q
  have hden : 0 < (1 - lam ^ Q) ^ 2 := sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ h0 h1 (by omega)))
  have hsec : lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2 ≤ (lam ^ Q + 1) / (1 - lam ^ Q) ^ 2 :=
    (div_le_div_iff_of_pos_right hden).mpr (by linarith)
  linarith

/-- Denominator `η K - 32 η^3 K^2 L^2 - 6 η^2 K L` appearing in the source paper's convergence
bound. -/
def paperDenom (K : ℕ) (L η : ℝ) : ℝ :=
  η * (K : ℝ) - 32 * η ^ 3 * (K : ℝ) ^ 2 * L ^ 2 - 6 * η ^ 2 * (K : ℝ) * L

/-- Defining equation for `paperDenom`. -/
theorem paperDenom_def (K : ℕ) (L η : ℝ) :
    paperDenom K L η =
      η * (K : ℝ) - 32 * η ^ 3 * (K : ℝ) ^ 2 * L ^ 2 - 6 * η ^ 2 * (K : ℝ) * L := by rfl

/-- Constant `α(K, ρ, η)` printed in `main.tex:400-401`. -/
def paperAlpha (K : ℕ) (L σ_l σ_g ρ η : ℝ) : ℝ :=
  (η * (K : ℝ) * L / (2 * paperDenom K L η)) *
    (2 * (K : ℝ) * L *
      (4 * (K : ℝ) ^ 3 * L ^ 2 * η ^ 2 * ρ ^ 4 / (2 * (K : ℝ) - 1) +
        8 * (K : ℝ) * η ^ 2 * (L ^ 2 * ρ ^ 2 + σ_g ^ 2 + σ_l ^ 2) +
        ρ ^ 2 / (2 * (K : ℝ) - 1)) +
      η * (L ^ 2 * ρ ^ 2 + σ_l ^ 2))

/-- Defining equation for `paperAlpha`. -/
theorem paperAlpha_def (K : ℕ) (L σ_l σ_g ρ η : ℝ) :
    paperAlpha K L σ_l σ_g ρ η =
      (η * (K : ℝ) * L / (2 * paperDenom K L η)) *
        (2 * (K : ℝ) * L *
          (4 * (K : ℝ) ^ 3 * L ^ 2 * η ^ 2 * ρ ^ 4 / (2 * (K : ℝ) - 1) +
            8 * (K : ℝ) * η ^ 2 * (L ^ 2 * ρ ^ 2 + σ_g ^ 2 + σ_l ^ 2) +
            ρ ^ 2 / (2 * (K : ℝ) - 1)) +
          η * (L ^ 2 * ρ ^ 2 + σ_l ^ 2)) := by rfl

/-- Constant `β(K, ρ, η)` printed in `main.tex:403-404`. -/
def paperBeta (K : ℕ) (L σ_l σ_g ρ η : ℝ) : ℝ :=
  (η ^ 4 * (K : ℝ) * L ^ 3 * (16 * η * (K : ℝ) * L + 3) / paperDenom K L η) *
    (2 * (K : ℝ) *
      (4 * (K : ℝ) ^ 3 * L ^ 2 * ρ ^ 4 / (2 * (K : ℝ) - 1) +
        8 * (K : ℝ) * (L ^ 2 * ρ ^ 2 + σ_g ^ 2 + σ_l ^ 2)) +
      2 * (K : ℝ) * ρ ^ 2 / (η ^ 2 * (2 * (K : ℝ) - 1)))

/-- Defining equation for `paperBeta`. -/
theorem paperBeta_def (K : ℕ) (L σ_l σ_g ρ η : ℝ) :
    paperBeta K L σ_l σ_g ρ η =
      (η ^ 4 * (K : ℝ) * L ^ 3 * (16 * η * (K : ℝ) * L + 3) / paperDenom K L η) *
        (2 * (K : ℝ) *
          (4 * (K : ℝ) ^ 3 * L ^ 2 * ρ ^ 4 / (2 * (K : ℝ) - 1) +
            8 * (K : ℝ) * (L ^ 2 * ρ ^ 2 + σ_g ^ 2 + σ_l ^ 2)) +
          2 * (K : ℝ) * ρ ^ 2 / (η ^ 2 * (2 * (K : ℝ) - 1))) := by rfl

end Metrics

end Papers.arxiv_2302_04083
