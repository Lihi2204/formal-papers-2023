module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
public import TauCeti.Probability.Distributions.Geometric.Basic

import PaperLib.Probability.MarkovChain.RelaxationTime
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Reconnected Cycle and Arcs Markov Chain Models and Condensed Eigenvalue Problem

This module formalizes the random Markov transition matrix models, the allowable expander class
$\mathcal{A}_{c,\alpha}$, the condensed $k$-dimensional eigenvalue problem, irreducibility of the
induced transition matrices, and the spectral region and model parameters from `arXiv:2307.09949`
in Lean under standard Lean axioms.

## Main declarations

* **Spectral gap**: `spectralGap`, `spectralGap_reindex`,
  `exists_mem_spectrum_ne_one_of_isIrreducible`, `spectralGap_eq_sInf_of_isIrreducible`,
  `le_spectralGap_of_isIrreducible`, `one_sub_norm_ge_spectralGap_of_mem_spectrum`.
* **Allowable expander class**: `deltaGap`, `classA`, `deltaGap_pos`,
  `deltaGap_le_one_of_mem_classA`, `uniformMatrix`, `spectralGap_uniformMatrix`,
  `nonempty_classA_iff`, `sum_sq_mulVec_perp_le_of_mem_classA`,
  `norm_sq_mulVec_perp_le_of_mem_classA`.
* **Reconnected cycle model $H_n(A)$**: `CycleCutConfig`, `card_cycleCutConfig`, `cyclicDist`,
  `cyclicShift`, `cutTail`, `cutHead`, `reconnectedCycleMatrix`,
  `reconnectedCycleMatrix_mem_doublyStochastic`, `cycleCutLaw`, `isProbabilityMeasure_cycleCutLaw`,
  `cycleCutLaw_real_singleton`, `cycleCutLaw_eq_bind_uniform`.
* **Reconnected arcs model $G_L(A)$**: `shiftedGeometricMeasure`,
  `shiftedGeometricMeasure_real_singleton`, `shiftedGeometricMeasure_real_Ici`, `arcLengthLaw`,
  `iIndepFun_coord_arcLengthLaw`, `hasLaw_coord_arcLengthLaw`, `arcLengthLaw_real_singleton`,
  `ae_one_le_arcLengthLaw`, `ArcNode`, `reconnectedArcsMatrix`,
  `reconnectedArcsMatrix_mem_doublyStochastic`.
* **Condensed $k$-dimensional eigenvalue problem and irreducibility**: `cyclicShiftMatrix`,
  `arcDiagMatrix`, `mem_spectrum_reconnectedArcsMatrix_iff`,
  `isIrreducible_cyclicShift_mul_of_mem_classA`,
  `isIrreducible_reconnectedArcsMatrix_of_mem_classA`.
* **Spectral regions, bounded-arc event, and analysis parameters**: `forbiddenRegion`,
  `smallAngleRegion`, `largeAngleRegion`, `smallAngleRegion_union_largeAngleRegion`,
  `boundedArcEvent`, `epsParam`, `deltaParam`, `vecParallel`, `vecPerp`, `arcPoly`, `cosPos`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Definition 1: `spectralGap`,
  `spectralGap_eq_sInf_of_isIrreducible`, `le_spectralGap_of_isIrreducible`,
  `one_sub_norm_ge_spectralGap_of_mem_spectrum`.
* Definition 2: `CycleCutConfig`, `cutTail`, `cutHead`,
  `reconnectedCycleMatrix`, `reconnectedCycleMatrix_mem_doublyStochastic`, `cycleCutLaw`,
  `cycleCutLaw_eq_bind_uniform`.
* Definition 3: `shiftedGeometricMeasure`, `arcLengthLaw`, `ArcNode`,
  `reconnectedArcsMatrix`, `reconnectedArcsMatrix_mem_doublyStochastic`.
* Definition 4: `deltaGap`, `classA`,
  `sum_sq_mulVec_perp_le_of_mem_classA`, `norm_sq_mulVec_perp_le_of_mem_classA`.
* Proposition 7: `cyclicShiftMatrix`, `arcDiagMatrix`,
  `mem_spectrum_reconnectedArcsMatrix_iff`, `isIrreducible_cyclicShift_mul_of_mem_classA`,
  `isIrreducible_reconnectedArcsMatrix_of_mem_classA`.
* Spectral regions and parameters (`\label{eq:def_BL}`, Sections 3–5): `forbiddenRegion`,
  `smallAngleRegion`,
  `largeAngleRegion`, `boundedArcEvent`, `epsParam`, `deltaParam`, `vecParallel`, `vecPerp`,
  `arcPoly`, `cosPos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_09949

/-! ### 1. Absolute Spectral Gap and Irreducible Doubly Stochastic Matrices -/

/-- The absolute spectral gap $\lambda(A) = 1 - \lambda_*(A)$ of a finite square real matrix $A$. -/
noncomputable def spectralGap {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : ℝ :=
  A.absSpectralGap
lemma spectralGap_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    spectralGap A = A.absSpectralGap := rfl
lemma spectralGap_eq_one_sub_secondEigenvalueAbs {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : spectralGap A = 1 - A.secondEigenvalueAbs := rfl

/-- Every doubly stochastic matrix is row-stochastic. -/
lemma isStochasticMatrix_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A ∈ doublyStochastic ℝ V) : IsStochasticMatrix A :=
  ⟨fun _ _ ↦ nonneg_of_mem_doublyStochastic hA, sum_row_of_mem_doublyStochastic hA⟩

/-- The spectral gap of a row-stochastic matrix is nonnegative. -/
theorem spectralGap_nonneg_of_isStochasticMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) : 0 ≤ spectralGap A :=
  A.absSpectralGap_nonneg hA

/-- The spectral gap of a doubly stochastic matrix is nonnegative. -/
theorem spectralGap_nonneg {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A ∈ doublyStochastic ℝ V) : 0 ≤ spectralGap A :=
  spectralGap_nonneg_of_isStochasticMatrix (isStochasticMatrix_of_mem_doublyStochastic hA)

/-- The spectral gap of any square real matrix is at most $1$. -/
theorem spectralGap_le_one {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    spectralGap A ≤ 1 := A.absSpectralGap_le_one

private lemma charpoly_map_reindex_complex {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (e : V ≃ W) (A : Matrix V V ℝ) :
    ((A.reindex e e).map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly := by
  have hmap : (A.reindex e e).map Complex.ofReal = (A.map Complex.ofReal).reindex e e := by
    ext i j; rfl
  rw [hmap, Matrix.charpoly_reindex]

/-- Complex spectrum invariance under simultaneous reindexing `Matrix.reindex e e`. -/
theorem spectrum_reindex_complex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (A : Matrix V V ℝ) :
    spectrum ℂ ((A.reindex e e).map Complex.ofReal) = spectrum ℂ (A.map Complex.ofReal) := by
  ext μ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_map_reindex_complex]

/-- Invariance of `secondEigenvalueAbs` under simultaneous reindexing `Matrix.reindex e e`. -/
theorem secondEigenvalueAbs_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (A : Matrix V V ℝ) :
    (A.reindex e e).secondEigenvalueAbs = A.secondEigenvalueAbs := by
  simp only [Matrix.secondEigenvalueAbs_def, charpoly_map_reindex_complex]

/-- Invariance of `spectralGap` under simultaneous reindexing `Matrix.reindex e e`. -/
theorem spectralGap_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (A : Matrix V V ℝ) :
    spectralGap (A.reindex e e) = spectralGap A := by
  rw [spectralGap_eq_one_sub_secondEigenvalueAbs, spectralGap_eq_one_sub_secondEigenvalueAbs,
    secondEigenvalueAbs_reindex]

/-- Irreducibility is preserved under simultaneous reindexing `Matrix.reindex e e`. -/
theorem IsIrreducible.reindex {V W : Type*} (e : V ≃ W) {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) : (A.reindex e e).IsIrreducible := by
  refine ⟨fun i j ↦ hA.nonneg (e.symm i) (e.symm j), ?_⟩
  let : Quiver V := A.toQuiver; let : Quiver W := (A.reindex e e).toQuiver
  have hlift : ∀ {x y : V} (p : Quiver.Path x y),
      ∃ q : Quiver.Path (e x) (e y), q.length = p.length := by
    intro x y p; induction p with
    | nil => exact ⟨Quiver.Path.nil, rfl⟩
    | @cons b c _ h ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q.cons (PLift.up (by simpa using h.down : 0 < (A.reindex e e) (e b) (e c))),
        by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq]⟩
  intro i j
  obtain ⟨p, hp⟩ := hA.connected (e.symm i) (e.symm j)
  obtain ⟨q, hq⟩ := hlift p
  have hcast : ∀ {a₁ b₁ a₂ b₂ : W} (ha : a₁ = a₂) (hb : b₁ = b₂) (r : Quiver.Path a₁ b₁),
      ∃ r' : Quiver.Path a₂ b₂, r'.length = r.length := by
    rintro _ _ _ _ rfl rfl r; exact ⟨r, rfl⟩
  obtain ⟨q', hq'⟩ := hcast (e.apply_symm_apply i) (e.apply_symm_apply j) q
  exact ⟨q', by omega⟩

/-- Simultaneous reindexing preserves matrix irreducibility in both directions. -/
theorem isIrreducible_reindex_iff {V W : Type*} (e : V ≃ W) (A : Matrix V V ℝ) :
    (A.reindex e e).IsIrreducible ↔ A.IsIrreducible :=
  ⟨fun h ↦ by
    have h' := IsIrreducible.reindex e.symm h
    rwa [show (A.reindex e e).reindex e.symm e.symm = A by ext i j; simp] at h',
    IsIrreducible.reindex e⟩

private lemma rootMultiplicity_one_charpoly_complex_of_isIrreducible {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : A ∈ doublyStochastic ℝ V)
    (hIrr : A.IsIrreducible) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) = 1 := by
  have h1 : A *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    rw [one_smul]; exact mulVec_one_of_mem_doublyStochastic hA
  have hrm : (A.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
      A.charpoly.rootMultiplicity (1 : ℝ) := by
    rw [show (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map A Complex.ofRealHom, ← map_one Complex.ofRealHom]
    exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1).symm
  rw [hrm]; exact hIrr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) h1

/-- Every irreducible doubly stochastic matrix on at least $2$ vertices has a complex eigenvalue
distinct from $1$. -/
theorem exists_mem_spectrum_ne_one_of_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A ∈ doublyStochastic ℝ V) (hIrr : A.IsIrreducible)
    (hcard : 2 ≤ Fintype.card V) : ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set p : Polynomial ℂ := (A.map Complex.ofReal).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hrcard : p.roots.card = Fintype.card V :=
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim _)
  have hrm : p.roots.count 1 = 1 := by
    rw [Polynomial.count_roots]
    exact rootMultiplicity_one_charpoly_complex_of_isIrreducible hA hIrr
  by_contra! hall
  have hrep : p.roots = Multiset.replicate p.roots.card (1 : ℂ) :=
    Multiset.eq_replicate.mpr ⟨rfl, fun μ hμ ↦
      hall μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ((Polynomial.mem_roots hp_ne).mp hμ))⟩
  have hcnt : p.roots.count 1 = p.roots.card := by
    conv_lhs => rw [hrep, Multiset.count_replicate_self]
  omega

/-- Every complex eigenvalue $\mu \ne 1$ of $A$ satisfies $\lambda(A) \le 1 - \|\mu\|$. -/
theorem one_sub_norm_ge_spectralGap_of_mem_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ 1) :
    spectralGap A ≤ 1 - ‖μ‖ := by
  rw [spectralGap_eq_one_sub_secondEigenvalueAbs]
  linarith [Matrix.norm_le_secondEigenvalueAbs_of_mem_spectrum hμ hne]

/-- Equivalent norm bound $\|\mu\| \le 1 - \lambda(A)$ for any complex eigenvalue $\mu \ne 1$. -/
theorem norm_le_one_sub_spectralGap_of_mem_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ ≤ 1 - spectralGap A := by
  linarith [one_sub_norm_ge_spectralGap_of_mem_spectrum hμ hne]

/-- If $g \le 1$ and $g \le 1 - \|\mu\|$ for every complex eigenvalue $\mu \ne 1$ of an irreducible
doubly stochastic matrix $A$, then $g \le \lambda(A)$. -/
theorem le_spectralGap_of_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {g : ℝ} (hA : A ∈ doublyStochastic ℝ V) (hIrr : A.IsIrreducible)
    (hg : g ≤ 1) (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ 1 → g ≤ 1 - ‖μ‖) :
    g ≤ spectralGap A := by
  rw [spectralGap_eq_one_sub_secondEigenvalueAbs]
  suffices h : A.secondEigenvalueAbs ≤ 1 - g by linarith
  rw [Matrix.secondEigenvalueAbs_le_iff (sub_nonneg.mpr hg)]
  rintro μ (⟨hne, hr⟩ | ⟨rfl, hm⟩)
  · linarith [hspec μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr) hne]
  · by_cases hE : IsEmpty V
    · have hp : (A.map Complex.ofReal).charpoly = 1 := by simp [Matrix.charpoly, Matrix.det_isEmpty]
      rw [hp, Polynomial.rootMultiplicity_eq_zero (by simp)] at hm; omega
    · have : Nonempty V := not_isEmpty_iff.mp hE
      have hrm := rootMultiplicity_one_charpoly_complex_of_isIrreducible hA hIrr; omega

/-- Variant of `le_spectralGap_of_isIrreducible` on at least $2$ vertices without $g \le 1$. -/
theorem le_spectralGap_of_card_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {g : ℝ} (hA : A ∈ doublyStochastic ℝ V) (hIrr : A.IsIrreducible)
    (hcard : 2 ≤ Fintype.card V)
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ 1 → g ≤ 1 - ‖μ‖) :
    g ≤ spectralGap A := by
  obtain ⟨μ₀, hμ₀, hne₀⟩ := exists_mem_spectrum_ne_one_of_isIrreducible hA hIrr hcard
  exact le_spectralGap_of_isIrreducible hA hIrr
    ((hspec μ₀ hμ₀ hne₀).trans (by linarith [norm_nonneg μ₀])) hspec

/-- For an irreducible doubly stochastic matrix $A$ on at least $2$ vertices, the spectral gap
equals $\inf\{1 - \|\mu\| : \mu \in \mathrm{Spec}_{\mathbb{C}}(A),\ \mu \ne 1\}$. -/
theorem spectralGap_eq_sInf_of_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A ∈ doublyStochastic ℝ V) (hIrr : A.IsIrreducible)
    (hcard : 2 ≤ Fintype.card V) :
    spectralGap A =
      sInf ((fun μ : ℂ ↦ 1 - ‖μ‖) '' {μ ∈ spectrum ℂ (A.map Complex.ofReal) | μ ≠ 1}) := by
  set I : Set ℝ := (fun μ : ℂ ↦ 1 - ‖μ‖) '' {μ ∈ spectrum ℂ (A.map Complex.ofReal) | μ ≠ 1}
  obtain ⟨μ₀, hμ₀, hne₀⟩ := exists_mem_spectrum_ne_one_of_isIrreducible hA hIrr hcard
  have hI_lb : ∀ r ∈ I, spectralGap A ≤ r := by
    rintro _ ⟨μ, ⟨hμ, hne⟩, rfl⟩; exact one_sub_norm_ge_spectralGap_of_mem_spectrum hμ hne
  refine le_antisymm (le_csInf ⟨1 - ‖μ₀‖, ⟨μ₀, ⟨hμ₀, hne₀⟩, rfl⟩⟩ hI_lb) ?_
  exact le_spectralGap_of_card_ge_two hA hIrr hcard fun μ hμ hne ↦
    csInf_le ⟨spectralGap A, hI_lb⟩ ⟨μ, ⟨hμ, hne⟩, rfl⟩

/-! ### 2. Allowable Expander Class and Contraction on Mean-Zero Vectors -/

/-- Spectral gap lower-bound threshold $\Delta_k = c (\log k)^{-\alpha}$. -/
noncomputable def deltaGap (c α : ℝ) (k : ℕ) : ℝ := c * (Real.log (k : ℝ)) ^ (-α)
lemma deltaGap_def (c α : ℝ) (k : ℕ) : deltaGap c α k = c * (Real.log (k : ℝ)) ^ (-α) := rfl

/-- Positivity of $\Delta_k = c (\log k)^{-\alpha}$ when $c > 0$ and $k \ge 2$. -/
theorem deltaGap_pos {c α : ℝ} {k : ℕ} (hc : 0 < c) (hk : 2 ≤ k) : 0 < deltaGap c α k := by
  rw [deltaGap_def]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  exact mul_pos hc (Real.rpow_pos_of_pos (Real.log_pos hk1) (-α))

/-- The allowable expander class $\mathcal{A}_{c,\alpha}$ of $k \times k$ symmetric doubly
stochastic matrices $A$ with spectral gap at least $\Delta_k = c (\log k)^{-\alpha}$. -/
def classA (c α : ℝ) (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {A | A ∈ doublyStochastic ℝ (Fin k) ∧ A.IsSymm ∧ deltaGap c α k ≤ spectralGap A}
lemma classA_def (c α : ℝ) (k : ℕ) :
    classA c α k =
      {A | A ∈ doublyStochastic ℝ (Fin k) ∧ A.IsSymm ∧ deltaGap c α k ≤ spectralGap A} := rfl
@[simp, grind =] lemma mem_classA_iff {c α : ℝ} {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} :
    A ∈ classA c α k ↔
      A ∈ doublyStochastic ℝ (Fin k) ∧ A.IsSymm ∧ deltaGap c α k ≤ spectralGap A := Iff.rfl

/-- Every inhabitant of `classA c α k` forces $\Delta_k \le 1$. -/
theorem deltaGap_le_one_of_mem_classA {c α : ℝ} {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ classA c α k) : deltaGap c α k ≤ 1 := hA.2.2.trans (spectralGap_le_one A)

/-- All-$(1/k)$ uniform transition matrix on $\mathrm{Fin}\,k$. -/
noncomputable def uniformMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ _ ↦ 1 / (k : ℝ)

lemma uniformMatrix_mem_doublyStochastic {k : ℕ} (hk : 1 ≤ k) :
    uniformMatrix k ∈ doublyStochastic ℝ (Fin k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun _ _ ↦ by dsimp [uniformMatrix]; positivity,
    fun _ ↦ by simp [uniformMatrix, mul_inv_cancel₀ hk0],
    fun _ ↦ by simp [uniformMatrix, mul_inv_cancel₀ hk0]⟩

/-- For $k \ge 1$, the uniform all-$(1/k)$ matrix has unit spectral gap. -/
@[simp, grind =] theorem spectralGap_uniformMatrix {k : ℕ} (hk : 1 ≤ k) :
    spectralGap (uniformMatrix k) = 1 := by
  refine le_antisymm (spectralGap_le_one _) ?_
  have hIrr : (uniformMatrix k).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos (fun _ _ ↦ by dsimp [uniformMatrix]; positivity)]
    exact fun i j ↦ ⟨1, zero_lt_one, by rw [pow_one]; dsimp [uniformMatrix]; positivity⟩
  refine le_spectralGap_of_isIrreducible (uniformMatrix_mem_doublyStochastic hk) hIrr le_rfl
    fun μ hμ hne ↦ ?_
  obtain ⟨z, hz_ne, hz_eq⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set s : ℂ := ∑ j : Fin k, z j
  have hrow (i : Fin k) : (1 / (k : ℂ)) * s = μ * z i := by
    have hi := congrFun hz_eq i
    simpa [Matrix.mulVec, dotProduct, uniformMatrix, ← mul_sum, s] using hi
  have hsum : s = μ * s := by
    calc s = (k : ℂ) * ((1 / (k : ℂ)) * s) := by field_simp [hkC]
      _ = ∑ i : Fin k, ((1 / (k : ℂ)) * s) := by simp
      _ = ∑ i : Fin k, (μ * z i) := sum_congr rfl fun i _ ↦ hrow i
      _ = μ * s := by rw [← mul_sum]
  have hs0 : s = 0 := by
    have hmul : (μ - 1) * s = 0 := by linear_combination -hsum
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hμ0 : μ = 0 := by
    by_contra hμ_ne
    refine hz_ne (funext fun i ↦ ?_)
    have hi := hrow i; rw [hs0, mul_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hμ_ne
  simp [hμ0]

/-- When $k \ge 1$ and $\Delta_k \le 1$, `uniformMatrix k` inhabits `classA c α k`. -/
theorem uniformMatrix_mem_classA {c α : ℝ} {k : ℕ} (hk : 1 ≤ k) (hΔ : deltaGap c α k ≤ 1) :
    uniformMatrix k ∈ classA c α k :=
  ⟨uniformMatrix_mem_doublyStochastic hk, Matrix.IsSymm.ext fun _ _ ↦ rfl,
    by rwa [spectralGap_uniformMatrix hk]⟩

/-- For $k \ge 1$, `classA c α k` is nonempty if and only if $\Delta_k \le 1$. -/
@[simp, grind =] theorem nonempty_classA_iff {c α : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (classA c α k).Nonempty ↔ deltaGap c α k ≤ 1 :=
  ⟨fun ⟨_, hA⟩ ↦ deltaGap_le_one_of_mem_classA hA, fun hΔ ↦ ⟨uniformMatrix k,
    uniformMatrix_mem_classA hk hΔ⟩⟩

/-- Real $\ell^2$ contraction of a symmetric doubly stochastic matrix $A$ on mean-zero vectors. -/
theorem sum_sq_mulVec_perp_le_secondEigenvalueAbs {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hAds : A ∈ doublyStochastic ℝ (Fin k)) (hAsymm : A.IsSymm) {w : Fin k → ℝ}
    (hw : ∑ i : Fin k, w i = 0) :
    ∑ i : Fin k, ((A *ᵥ w) i) ^ 2 ≤ A.secondEigenvalueAbs ^ 2 * ∑ i : Fin k, (w i) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · set π : Fin k → ℝ := fun _ ↦ 1 / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hP : IsStochasticMatrix A := isStochasticMatrix_of_mem_doublyStochastic hAds
    have hrev : IsReversibleMeasure A π := fun x y ↦ by dsimp only [π]; rw [hAsymm.apply x y]
    have hπ_pos : ∀ x : Fin k, 0 < π x := fun _ ↦ div_pos zero_lt_one hk_pos
    have hπ_prob : IsProbDist π := ⟨fun x ↦ (hπ_pos x).le, by
      simp [π, div_eq_mul_inv, mul_inv_cancel₀ hk_pos.ne']⟩
    have hw0 : l2Inner π w (fun _ ↦ 1) = 0 := by simp [l2Inner_def, π, ← Finset.mul_sum, hw]
    have hle := Matrix.l2Inner_pow_mulVec_le hP hrev hπ_prob hπ_pos 1 hw0
    have hl2 (f : Fin k → ℝ) : l2Inner π f f = (1 / (k : ℝ)) * ∑ i : Fin k, (f i) ^ 2 := by
      simp only [l2Inner_def, π, ← sq, Finset.mul_sum]
    rw [pow_one, Nat.mul_one, hl2 (A *ᵥ w), hl2 w] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hk_pos.le
    calc ∑ i : Fin k, ((A *ᵥ w) i) ^ 2
        = (k : ℝ) * ((1 / (k : ℝ)) * ∑ i : Fin k, ((A *ᵥ w) i) ^ 2) := by
          field_simp [hk_pos.ne']
      _ ≤ (k : ℝ) * (A.secondEigenvalueAbs ^ 2 * ((1 / (k : ℝ)) * ∑ i : Fin k, (w i) ^ 2)) := hmul
      _ = A.secondEigenvalueAbs ^ 2 * ∑ i : Fin k, (w i) ^ 2 := by field_simp [hk_pos.ne']

/-- Real $\ell^2$ contraction on $\mathbf{1}^\perp$ for $A \in \mathcal{A}_{c,\alpha}$. -/
theorem sum_sq_mulVec_perp_le_of_mem_classA {c α : ℝ} {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ classA c α k) {w : Fin k → ℝ}
    (hw : ∑ i : Fin k, w i = 0) :
    ∑ i : Fin k, ((A *ᵥ w) i) ^ 2 ≤ (1 - deltaGap c α k) ^ 2 * ∑ i : Fin k, (w i) ^ 2 := by
  have h1 := sum_sq_mulVec_perp_le_secondEigenvalueAbs hA.1 hA.2.1 hw
  have h2 : A.secondEigenvalueAbs ≤ 1 - deltaGap c α k := by
    have hgap := hA.2.2; rw [spectralGap_eq_one_sub_secondEigenvalueAbs] at hgap; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Matrix.secondEigenvalueAbs_nonneg A) h2 2)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Complex $\ell^2$ contraction on $\mathbf{1}^\perp$ for $A \in \mathcal{A}_{c,\alpha}$. -/
theorem norm_sq_mulVec_perp_le_of_mem_classA {c α : ℝ} {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ classA c α k) {z : Fin k → ℂ}
    (hz : ∑ i : Fin k, z i = 0) :
    ∑ i : Fin k, ‖((A.map Complex.ofReal) *ᵥ z) i‖ ^ 2 ≤
      (1 - deltaGap c α k) ^ 2 * ∑ i : Fin k, ‖z i‖ ^ 2 := by
  set zr : Fin k → ℝ := fun i ↦ (z i).re; set zi : Fin k → ℝ := fun i ↦ (z i).im
  have hzr : ∑ i : Fin k, zr i = 0 := by simpa [zr, ← Complex.re_sum] using congrArg Complex.re hz
  have hzi : ∑ i : Fin k, zi i = 0 := by simpa [zi, ← Complex.im_sum] using congrArg Complex.im hz
  have hre_apply (i : Fin k) : (((A.map Complex.ofReal) *ᵥ z) i).re = (A *ᵥ zr) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zr]
  have him_apply (i : Fin k) : (((A.map Complex.ofReal) *ᵥ z) i).im = (A *ᵥ zi) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zi]
  have hnorm_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hLHS : ∑ i : Fin k, ‖((A.map Complex.ofReal) *ᵥ z) i‖ ^ 2 =
      ∑ i : Fin k, ((A *ᵥ zr) i) ^ 2 + ∑ i : Fin k, ((A *ᵥ zi) i) ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hnorm_sq, hre_apply i, him_apply i]
  have hRHS : ∑ i : Fin k, ‖z i‖ ^ 2 = ∑ i : Fin k, (zr i) ^ 2 + ∑ i : Fin k, (zi i) ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ hnorm_sq (z i)
  rw [hLHS, hRHS, mul_add]
  exact add_le_add (sum_sq_mulVec_perp_le_of_mem_classA hA hzr)
    (sum_sq_mulVec_perp_le_of_mem_classA hA hzi)

/-! ### 3. Reconnected Cycle Model $H_n(A)$ -/

/-- A cut configuration on the directed cycle $\mathrm{Fin}\,n$ consisting of a set $S$ of $k$ cut
edge tails and a distinguished starting tail $e_1 \in S$. -/
abbrev CycleCutConfig (n k : ℕ) : Type :=
  {p : Finset (Fin n) × Fin n // p.1.card = k ∧ p.2 ∈ p.1}

/-- Canonical equivalence between `CycleCutConfig n k` and dependent pairs `(S, e₁)`. -/
def cycleCutConfigEquivSigma (n k : ℕ) :
    CycleCutConfig n k ≃ Σ S : {S : Finset (Fin n) // S.card = k}, {x : Fin n // x ∈ S.val} where
  toFun cfg := ⟨⟨cfg.val.1, cfg.prop.1⟩, ⟨cfg.val.2, cfg.prop.2⟩⟩
  invFun s := ⟨(s.1.val, s.2.val), ⟨s.1.prop, s.2.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of cut configurations on an $n$-cycle with $k$ cuts is $\binom{n}{k} \cdot k$. -/
theorem card_cycleCutConfig (n k : ℕ) :
    Fintype.card (CycleCutConfig n k) = n.choose k * k := by
  rw [Fintype.card_congr (cycleCutConfigEquivSigma n k), Fintype.card_sigma]
  have hinner (S : {S : Finset (Fin n) // S.card = k}) :
      Fintype.card {x : Fin n // x ∈ S.val} = k := (Fintype.card_coe S.val).trans S.prop
  simp_rw [hinner, sum_const, card_univ, smul_eq_mul, Fintype.card_finset_len, Fintype.card_fin]

/-- `CycleCutConfig n k` is nonempty whenever $1 \le k \le n$. -/
theorem nonempty_cycleCutConfig {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nonempty (CycleCutConfig n k) := by
  rw [← Fintype.card_pos_iff, card_cycleCutConfig]; exact Nat.mul_pos (Nat.choose_pos hkn) hk

lemma cycleCutConfig_pos_of_mem {n k : ℕ} (cfg : CycleCutConfig n k) : 1 ≤ k ∧ k ≤ n := by
  refine ⟨cfg.prop.1 ▸ Finset.card_pos.mpr ⟨cfg.val.2, cfg.prop.2⟩, ?_⟩
  have hle := cfg.val.1.card_le_univ; rwa [cfg.prop.1, Fintype.card_fin] at hle

/-- Cyclic distance forward around $\mathrm{Fin}\,n$ from `base` to `u`, in $\{0, \dots, n-1\}$. -/
def cyclicDist {n : ℕ} (base u : Fin n) : ℕ := (n + u.val - base.val) % n
lemma cyclicDist_def {n : ℕ} (base u : Fin n) : cyclicDist base u = (n + u.val - base.val) % n :=
  rfl
lemma cyclicDist_lt {n : ℕ} (base u : Fin n) : cyclicDist base u < n := Nat.mod_lt _ base.pos
@[simp, grind =] lemma cyclicDist_self {n : ℕ} (base : Fin n) : cyclicDist base base = 0 := by
  rw [cyclicDist_def, Nat.add_sub_cancel, Nat.mod_self]

/-- Forward cyclic shift on $\mathrm{Fin}\,n$ advancing `base` by $d$ steps modulo $n$. -/
def cyclicShift {n : ℕ} (base : Fin n) (d : ℕ) : Fin n :=
  ⟨(base.val + d) % n, by exact Nat.mod_lt _ base.pos⟩
lemma cyclicShift_def {n : ℕ} (base : Fin n) (d : ℕ) :
    cyclicShift base d = ⟨(base.val + d) % n, Nat.mod_lt _ base.pos⟩ := rfl
@[simp, grind =] lemma cyclicShift_zero {n : ℕ} (base : Fin n) : cyclicShift base 0 = base := by
  ext; simp [cyclicShift_def, Nat.mod_eq_of_lt base.isLt]

@[simp, grind =] lemma cyclicShift_cyclicDist {n : ℕ} (base u : Fin n) :
    cyclicShift base (cyclicDist base u) = u := by
  ext; simp only [cyclicShift_def, cyclicDist_def, Nat.add_mod_mod]
  rw [show base.val + (n + u.val - base.val) = n + u.val by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt u.isLt]

@[simp, grind =] lemma cyclicDist_cyclicShift {n : ℕ} (base : Fin n) {d : ℕ} (hd : d < n) :
    cyclicDist base (cyclicShift base d) = d := by
  simp only [cyclicDist_def, cyclicShift_def]
  by_cases hlt : base.val + d < n
  · rw [Nat.mod_eq_of_lt hlt, show n + (base.val + d) - base.val = n + d by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hd]
  · have hlt2 : base.val + d - n < n := by omega
    have hmod : (base.val + d) % n = base.val + d - n := by
      conv_lhs => rw [show base.val + d = (base.val + d - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod, show n + (base.val + d - n) - base.val = d by omega, Nat.mod_eq_of_lt hd]

theorem cyclicDist_injective {n : ℕ} (base : Fin n) : Function.Injective (cyclicDist base) := by
  intro u v huv; rw [← cyclicShift_cyclicDist base u, ← cyclicShift_cyclicDist base v, huv]

/-- The $i$-th cut tail $e_{i+1}$ in strictly increasing cyclic order from `cfg.val.2`. -/
def cutTail {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) : Fin n :=
  cyclicShift cfg.val.2
    ((cfg.val.1.image (cyclicDist cfg.val.2)).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ (cyclicDist_injective cfg.val.2), cfg.prop.1]) i)
lemma cutTail_def {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) :
    cutTail cfg i = cyclicShift cfg.val.2
      ((cfg.val.1.image (cyclicDist cfg.val.2)).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ (cyclicDist_injective cfg.val.2), cfg.prop.1])
        i) := rfl

/-- `cyclicDist cfg.val.2 (cutTail cfg i)` is the $i$-th sorted cyclic distance of `cfg.val.1`. -/
lemma cyclicDist_cutTail_eq_orderEmbOfFin {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) :
    cyclicDist cfg.val.2 (cutTail cfg i) =
      (cfg.val.1.image (cyclicDist cfg.val.2)).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ (cyclicDist_injective cfg.val.2), cfg.prop.1])
        i := by
  rw [cutTail_def]
  set D := cfg.val.1.image (cyclicDist cfg.val.2)
  have hcard : D.card = k := by
    rw [Finset.card_image_of_injective _ (cyclicDist_injective cfg.val.2), cfg.prop.1]
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem D hcard i)
  exact cyclicDist_cyclicShift cfg.val.2 (hu ▸ cyclicDist_lt cfg.val.2 u)

/-- Cyclic distances of `cutTail cfg` from `cfg.val.2` are strictly increasing in `i : Fin k`. -/
theorem cutTail_cyclicDist_strictMono {n k : ℕ} (cfg : CycleCutConfig n k) :
    StrictMono (fun i : Fin k ↦ cyclicDist cfg.val.2 (cutTail cfg i)) := by
  intro i j hij; dsimp only
  rw [cyclicDist_cutTail_eq_orderEmbOfFin, cyclicDist_cutTail_eq_orderEmbOfFin]
  exact (OrderEmbedding.strictMono _) hij

/-- `cutTail cfg` is injective. -/
theorem cutTail_injective {n k : ℕ} (cfg : CycleCutConfig n k) :
    Function.Injective (cutTail cfg) :=
  fun _ _ hij ↦ (cutTail_cyclicDist_strictMono cfg).injective (congrArg (cyclicDist cfg.val.2) hij)

/-- Every `cutTail cfg i` belongs to the cut-tail set `cfg.val.1`. -/
@[simp, grind ←] theorem cutTail_mem {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) :
    cutTail cfg i ∈ cfg.val.1 := by
  rw [cutTail_def]
  set D := cfg.val.1.image (cyclicDist cfg.val.2)
  have hcard : D.card = k := by
    rw [Finset.card_image_of_injective _ (cyclicDist_injective cfg.val.2), cfg.prop.1]
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem D hcard i)
  rwa [← heq, cyclicShift_cyclicDist]

/-- The image of `Finset.univ` under `cutTail cfg` is `cfg.val.1`. -/
@[simp, grind =] theorem image_cutTail {n k : ℕ} (cfg : CycleCutConfig n k) :
    Finset.univ.image (cutTail cfg) = cfg.val.1 := by
  refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact cutTail_mem cfg i
  · rw [Finset.card_image_of_injective _ (cutTail_injective cfg), Finset.card_univ,
      Fintype.card_fin, cfg.prop.1]

/-- The set range of `cutTail cfg` is `(cfg.val.1 : Set (Fin n))`. -/
@[simp, grind =] theorem range_cutTail {n k : ℕ} (cfg : CycleCutConfig n k) :
    Set.range (cutTail cfg) = (cfg.val.1 : Set (Fin n)) := by
  ext u; simp only [Set.mem_range, SetLike.mem_coe, ← image_cutTail cfg, Finset.mem_image,
    Finset.mem_univ, true_and]

/-- The initial cut tail `cutTail cfg ⟨0, hk⟩` is the distinguished vertex `cfg.val.2`. -/
@[simp, grind =] theorem cutTail_zero {n k : ℕ} (cfg : CycleCutConfig n k) (hk : 0 < k) :
    cutTail cfg ⟨0, hk⟩ = cfg.val.2 := by
  apply cyclicDist_injective cfg.val.2
  rw [cyclicDist_self, cyclicDist_cutTail_eq_orderEmbOfFin]
  set D := cfg.val.1.image (cyclicDist cfg.val.2)
  have hcard : D.card = k := by
    rw [Finset.card_image_of_injective _ (cyclicDist_injective cfg.val.2), cfg.prop.1]
  rw [Finset.orderEmbOfFin_zero hcard hk]
  exact le_antisymm (Finset.min'_le D 0
    (Finset.mem_image.mpr ⟨cfg.val.2, cfg.prop.2, cyclicDist_self _⟩)) (Nat.zero_le _)

/-- The $i$-th cut head $b_{i+1}$ (with $b_1 = e_k + 1$ at $i = 0$ and $b_{i+1} = e_i + 1$ for
$i \ge 1$ in $0$-indexed `Fin k`). -/
def cutHead {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) : Fin n :=
  finRotate n (cutTail cfg ((finRotate k).symm i))
lemma cutHead_def {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) :
    cutHead cfg i = finRotate n (cutTail cfg ((finRotate k).symm i)) := rfl
/-- Cyclic shift identity $b_{i+1} = e_i + 1$ along the directed cycle. -/
lemma cutHead_rotate {n k : ℕ} (cfg : CycleCutConfig n k) (i : Fin k) :
    cutHead cfg (finRotate k i) = finRotate n (cutTail cfg i) := by
  rw [cutHead_def, Equiv.symm_apply_apply]
theorem cutHead_injective {n k : ℕ} (cfg : CycleCutConfig n k) :
    Function.Injective (cutHead cfg) :=
  (finRotate n).injective.comp ((cutTail_injective cfg).comp (finRotate k).symm.injective)

/-- Transition matrix $H_n(A)$ of the reconnected cycle model (entry $(w, u)$ is $u \to w$). -/
def reconnectedCycleMatrix {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (cfg : CycleCutConfig n k) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun w u ↦
    if u ∈ cfg.val.1 then
      ∑ i : Fin k, ∑ j : Fin k,
        if w = finRotate n (cutTail cfg i) ∧ u = cutTail cfg j then A i j else 0
    else if w = finRotate n u then 1 else 0
lemma reconnectedCycleMatrix_def {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (cfg : CycleCutConfig n k) : reconnectedCycleMatrix A cfg = Matrix.of fun w u ↦
      if u ∈ cfg.val.1 then
        ∑ i : Fin k, ∑ j : Fin k,
          if w = finRotate n (cutTail cfg i) ∧ u = cutTail cfg j then A i j else 0
      else if w = finRotate n u then 1 else 0 := rfl
@[simp, grind =] lemma reconnectedCycleMatrix_apply {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (cfg : CycleCutConfig n k) (w u : Fin n) :
    reconnectedCycleMatrix A cfg w u =
      if u ∈ cfg.val.1 then
        ∑ i : Fin k, ∑ j : Fin k,
          if w = finRotate n (cutTail cfg i) ∧ u = cutTail cfg j then A i j else 0
      else if w = finRotate n u then 1 else 0 := rfl

lemma reconnectedCycleMatrix_apply_of_notMem {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (cfg : CycleCutConfig n k) {w u : Fin n} (hu : u ∉ cfg.val.1) :
    reconnectedCycleMatrix A cfg w u = if w = finRotate n u then 1 else 0 := by
  simp only [reconnectedCycleMatrix_apply, hu, ↓reduceIte]

lemma reconnectedCycleMatrix_apply_cutTail {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (cfg : CycleCutConfig n k) (w : Fin n) (j : Fin k) :
    reconnectedCycleMatrix A cfg w (cutTail cfg j) =
      ∑ i : Fin k, if w = finRotate n (cutTail cfg i) then A i j else 0 := by
  have hmem : cutTail cfg j ∈ cfg.val.1 := cutTail_mem cfg j
  simp only [reconnectedCycleMatrix_apply, hmem, ↓reduceIte]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [and_true]
  · intro j' _ hj'
    have hne : cutTail cfg j ≠ cutTail cfg j' := fun h ↦ hj' (cutTail_injective cfg h).symm
    simp only [hne, and_false, ↓reduceIte]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Interconnection transition weight from `cutTail cfg j` to `finRotate n (cutTail cfg i)`. -/
lemma reconnectedCycleMatrix_rotate_cutTail_cutTail {n k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (cfg : CycleCutConfig n k) (i j : Fin k) :
    reconnectedCycleMatrix A cfg (finRotate n (cutTail cfg i)) (cutTail cfg j) = A i j := by
  rw [reconnectedCycleMatrix_apply_cutTail, Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro i' _ hi'
    have hne : finRotate n (cutTail cfg i) ≠ finRotate n (cutTail cfg i') :=
      fun h ↦ hi' (cutTail_injective cfg ((finRotate n).injective h)).symm
    simp only [hne, ↓reduceIte]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- When $A$ is doubly stochastic, every realization of `reconnectedCycleMatrix` is doubly
stochastic. -/
theorem reconnectedCycleMatrix_mem_doublyStochastic {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin k)) (cfg : CycleCutConfig n k) :
    reconnectedCycleMatrix A cfg ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun w u ↦ ?_, fun w ↦ ?_, fun u ↦ ?_⟩
  · rw [reconnectedCycleMatrix_apply]
    split_ifs
    · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
        split_ifs
        · exact nonneg_of_mem_doublyStochastic hA
        · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  · rw [← Finset.sum_add_sum_compl cfg.val.1]
    have h1 : ∑ u ∈ cfg.val.1, reconnectedCycleMatrix A cfg w u =
        ∑ j : Fin k, reconnectedCycleMatrix A cfg w (cutTail cfg j) := by
      conv_lhs => rw [← image_cutTail cfg]
      exact Finset.sum_image fun _ _ _ _ h ↦ cutTail_injective cfg h
    have h2 : ∑ u ∈ cfg.val.1ᶜ, reconnectedCycleMatrix A cfg w u =
        if (finRotate n).symm w ∈ cfg.val.1 then 0 else 1 := by
      have hsub : ∑ u ∈ cfg.val.1ᶜ, reconnectedCycleMatrix A cfg w u =
          ∑ u ∈ cfg.val.1ᶜ, (if u = (finRotate n).symm w then (1 : ℝ) else 0) :=
        sum_congr rfl fun u hu ↦ by
          rw [reconnectedCycleMatrix_apply_of_notMem A cfg (Finset.mem_compl.mp hu)]
          by_cases hw : w = finRotate n u
          · subst hw; simp only [Equiv.symm_apply_apply, ↓reduceIte]
          · have huw : u ≠ (finRotate n).symm w := fun h ↦ hw (by rw [h, Equiv.apply_symm_apply])
            simp only [hw, huw, ↓reduceIte]
      rw [hsub, Finset.sum_ite_eq']
      by_cases hm : (finRotate n).symm w ∈ cfg.val.1
      · have hmc : (finRotate n).symm w ∉ cfg.val.1ᶜ := fun hc ↦ (Finset.mem_compl.mp hc) hm
        simp only [hm, hmc, ↓reduceIte]
      · have hmc : (finRotate n).symm w ∈ cfg.val.1ᶜ := Finset.mem_compl.mpr hm
        simp only [hm, hmc, ↓reduceIte]
    rw [h1, h2]
    by_cases hw : (finRotate n).symm w ∈ cfg.val.1
    · obtain ⟨i, hi⟩ : (finRotate n).symm w ∈ Set.range (cutTail cfg) := by
        rwa [range_cutTail cfg]
      have hwi : w = finRotate n (cutTail cfg i) := by
        have h := congrArg (finRotate n) hi.symm; rwa [Equiv.apply_symm_apply] at h
      simp only [hw, ↓reduceIte, add_zero]
      simp_rw [hwi, reconnectedCycleMatrix_rotate_cutTail_cutTail]
      exact sum_row_of_mem_doublyStochastic hA i
    · simp only [hw, ↓reduceIte]
      have hall (i : Fin k) : w ≠ finRotate n (cutTail cfg i) := fun hwi ↦
        hw (by rw [hwi, Equiv.symm_apply_apply]; exact cutTail_mem cfg i)
      have hzero : ∑ j : Fin k, reconnectedCycleMatrix A cfg w (cutTail cfg j) = 0 :=
        sum_eq_zero fun j _ ↦ by
          rw [reconnectedCycleMatrix_apply_cutTail]
          exact sum_eq_zero fun i _ ↦ by have hne := hall i; simp only [hne, ↓reduceIte]
      rw [hzero, zero_add]
  · by_cases hu : u ∈ cfg.val.1
    · obtain ⟨j, rfl⟩ : u ∈ Set.range (cutTail cfg) := by rwa [range_cutTail cfg]
      simp_rw [reconnectedCycleMatrix_apply_cutTail]; rw [Finset.sum_comm]
      calc ∑ i : Fin k, ∑ w : Fin n, (if w = finRotate n (cutTail cfg i) then A i j else 0)
          = ∑ i : Fin k, A i j := sum_congr rfl fun i _ ↦ by simp
        _ = 1 := sum_col_of_mem_doublyStochastic hA j
    · simp_rw [reconnectedCycleMatrix_apply_of_notMem A cfg hu]; simp

/-- Uniform probability law on `CycleCutConfig n k` (zero measure when empty). -/
noncomputable def cycleCutLaw (n k : ℕ) : Measure (CycleCutConfig n k) :=
  Measure.uniformOfFinset (Finset.univ : Finset (CycleCutConfig n k))
lemma cycleCutLaw_def (n k : ℕ) :
    cycleCutLaw n k = Measure.uniformOfFinset (Finset.univ : Finset (CycleCutConfig n k)) := rfl

/-- `cycleCutLaw n k` agrees with `ProbabilityTheory.uniformOn Set.univ`. -/
theorem cycleCutLaw_eq_uniformOn (n k : ℕ) :
    cycleCutLaw n k = uniformOn (Set.univ : Set (CycleCutConfig n k)) := by
  by_cases hE : IsEmpty (CycleCutConfig n k)
  · ext s _; rw [Set.eq_empty_of_isEmpty s]; simp
  · refine Measure.ext_of_singleton fun cfg ↦ ?_
    rw [cycleCutLaw_def, Measure.uniformOfFinset_apply_singleton, uniformOn_univ,
      Measure.count_singleton, one_div, Finset.card_univ]; simp

/-- `cycleCutLaw n k` is a probability measure whenever $1 \le k \le n$. -/
theorem isProbabilityMeasure_cycleCutLaw {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsProbabilityMeasure (cycleCutLaw n k) := by
  have : Nonempty (CycleCutConfig n k) := nonempty_cycleCutConfig hk hkn
  rw [cycleCutLaw_eq_uniformOn]; infer_instance

/-- Exact singleton mass of `cycleCutLaw n k`. -/
@[simp, grind =] theorem cycleCutLaw_singleton {n k : ℕ} (cfg : CycleCutConfig n k) :
    cycleCutLaw n k {cfg} = ((n.choose k * k : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [cycleCutLaw_def, Measure.uniformOfFinset_apply_singleton, Finset.card_univ,
    card_cycleCutConfig]; simp

/-- Real-valued singleton mass `(cycleCutLaw n k).real {cfg} = 1 / (n.choose k * k)`. -/
@[simp, grind =] theorem cycleCutLaw_real_singleton {n k : ℕ} (cfg : CycleCutConfig n k) :
    (cycleCutLaw n k).real {cfg} = 1 / ((n.choose k * k : ℕ) : ℝ) := by
  rw [Measure.real, cycleCutLaw_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Two-step uniform sampling equivalence: choosing a $k$-subset $S \subseteq \mathrm{Fin}\,n$
uniformly at random and then choosing $e_1 \in S$ uniformly at random yields `cycleCutLaw n k`. -/
theorem cycleCutLaw_eq_bind_uniform (n k : ℕ) :
    (Measure.uniformOfFinset (Finset.univ : Finset {S : Finset (Fin n) // S.card = k})).bind
      (fun S ↦ (Measure.uniformOfFinset (Finset.univ : Finset {x : Fin n // x ∈ S.val})).map
        (fun x ↦ (⟨(S.val, x.val), ⟨S.prop, x.prop⟩⟩ : CycleCutConfig n k))) =
      cycleCutLaw n k := by
  let μL :=
    (Measure.uniformOfFinset (Finset.univ : Finset {S : Finset (Fin n) // S.card = k})).bind
      (fun S ↦ (Measure.uniformOfFinset (Finset.univ : Finset {x : Fin n // x ∈ S.val})).map
        (fun x ↦ (⟨(S.val, x.val), ⟨S.prop, x.prop⟩⟩ : CycleCutConfig n k)))
  change μL = cycleCutLaw n k
  by_cases hE : IsEmpty (CycleCutConfig n k)
  · ext s _; rw [Set.eq_empty_of_isEmpty s]; simp
  · refine Measure.ext_of_singleton fun cfg ↦ ?_
    have hmi : ∀ S : {S : Finset (Fin n) // S.card = k},
        Measurable (fun x : {x : Fin n // x ∈ S.val} ↦
          (⟨(S.val, x.val), ⟨S.prop, x.prop⟩⟩ : CycleCutConfig n k)) :=
      fun _ ↦ measurable_of_finite _
    have hmo : AEMeasurable
        (fun S : {S : Finset (Fin n) // S.card = k} ↦
          (Measure.uniformOfFinset (Finset.univ : Finset {x : Fin n // x ∈ S.val})).map
            (fun x ↦ (⟨(S.val, x.val), ⟨S.prop, x.prop⟩⟩ : CycleCutConfig n k)))
        (Measure.uniformOfFinset (Finset.univ : Finset {S : Finset (Fin n) // S.card = k})) :=
      (measurable_of_finite _).aemeasurable
    dsimp only [μL]
    rw [Measure.bind_apply (measurableSet_singleton cfg) hmo, lintegral_fintype,
      cycleCutLaw_singleton]
    set S₀ : {S : Finset (Fin n) // S.card = k} := ⟨cfg.val.1, cfg.prop.1⟩
    rw [Finset.sum_eq_single S₀]
    · rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ S₀),
        Measure.map_apply (hmi S₀) (measurableSet_singleton cfg)]
      set x₀ : {x : Fin n // x ∈ S₀.val} := ⟨cfg.val.2, cfg.prop.2⟩
      have hpre : (fun x : {x : Fin n // x ∈ S₀.val} ↦
          (⟨(S₀.val, x.val), ⟨S₀.prop, x.prop⟩⟩ : CycleCutConfig n k)) ⁻¹' {cfg} = {x₀} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff,
          S₀, x₀, true_and]
      rw [hpre, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x₀),
        Finset.card_univ, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
        Fintype.card_coe, S₀.prop, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm]
    · intro S _ hS
      rw [Measure.map_apply (hmi S) (measurableSet_singleton cfg)]
      have hemp : (fun x : {x : Fin n // x ∈ S.val} ↦
          (⟨(S.val, x.val), ⟨S.prop, x.prop⟩⟩ : CycleCutConfig n k)) ⁻¹' {cfg} = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        exact fun heq ↦ hS (Subtype.ext (congrArg (fun c : CycleCutConfig n k ↦ c.val.1) heq))
      simp [hemp]
    · intro hnot; exact (hnot (Finset.mem_univ S₀)).elim

/-! ### 4. Reconnected Arcs Model $G_L(A)$ -/

/-- Shifted geometric distribution $\mathrm{Geo}(1/L)$ supported on $\{1, 2, \dots\}$ for $L \ge 1$
(totalized by `Measure.dirac 1` for $L < 1$). -/
noncomputable def shiftedGeometricMeasure (L : ℝ) : Measure ℕ :=
  if hL : 1 ≤ L then
    (ProbabilityTheory.geometricMeasure
      ⟨1 / L, by exact ⟨by positivity, div_le_one_of_le₀ hL (by positivity)⟩⟩).map (· + 1)
  else Measure.dirac 1
lemma shiftedGeometricMeasure_def (L : ℝ) : shiftedGeometricMeasure L =
    if hL : 1 ≤ L then
      (ProbabilityTheory.geometricMeasure
        ⟨1 / L, ⟨by positivity, div_le_one_of_le₀ hL (by positivity)⟩⟩).map (· + 1)
    else Measure.dirac 1 := rfl

lemma shiftedGeometricMeasure_of_one_le {L : ℝ} (hL : 1 ≤ L) :
    shiftedGeometricMeasure L =
      (ProbabilityTheory.geometricMeasure
        ⟨1 / L, ⟨by positivity, div_le_one_of_le₀ hL (by positivity)⟩⟩).map (· + 1) := by
  rw [shiftedGeometricMeasure_def, dite_eq_left hL]

instance isProbabilityMeasure_shiftedGeometricMeasure (L : ℝ) :
    IsProbabilityMeasure (shiftedGeometricMeasure L) := by
  rw [shiftedGeometricMeasure_def]; split_ifs <;> infer_instance

private lemma geomParam_ne_zero {L : ℝ} (hL : 1 ≤ L) :
    (⟨1 / L, ⟨by positivity, div_le_one_of_le₀ hL (by positivity)⟩⟩ : unitInterval) ≠ 0 := by
  intro h; have hval : (1 / L : ℝ) = 0 := congrArg Subtype.val h
  linarith [show (0 : ℝ) < 1 / L by positivity]

/-- `shiftedGeometricMeasure L` assigns mass $0$ to $\{0\}$. -/
@[simp, grind =] theorem shiftedGeometricMeasure_zero_singleton {L : ℝ} (hL : 1 ≤ L) :
    shiftedGeometricMeasure L {0} = 0 := by
  rw [shiftedGeometricMeasure_of_one_le hL,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {0} = ∅ := by ext n; simp
  simp [hpre]

/-- Singleton probability mass formula for `shiftedGeometricMeasure L` ($L \ge 1$). -/
theorem shiftedGeometricMeasure_real_singleton {L : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    (shiftedGeometricMeasure L).real {m} =
      if 1 ≤ m then (1 / L) * (1 - 1 / L) ^ (m - 1) else 0 := by
  rw [shiftedGeometricMeasure_of_one_le hL,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton m)]
  rcases m with _ | m
  · have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {0} = ∅ := by ext k; simp
    simp [hpre]
  · have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {m + 1} = {m} := by ext k; simp
    rw [hpre, ProbabilityTheory.geometricMeasure_real_singleton (geomParam_ne_zero hL) m]
    simp [mul_comm]

/-- Upper-tail probability `P(L_1 ≥ m) = (1 - 1/L)^{m - 1}` for $L \ge 1$ and $m \ge 1$. -/
theorem shiftedGeometricMeasure_real_Ici {L : ℝ} (hL : 1 ≤ L) (m : ℕ) (hm : 1 ≤ m) :
    (shiftedGeometricMeasure L).real {r : ℕ | m ≤ r} = (1 - 1 / L) ^ (m - 1) := by
  rw [shiftedGeometricMeasure_of_one_le hL,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {r : ℕ | m ≤ r} = {r : ℕ | m - 1 ≤ r} := by
    ext r; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega
  rw [hpre, TauCeti.Probability.geometricMeasure_real_Ici (geomParam_ne_zero hL) (m - 1)]

/-- Product law of $k$ independent $\mathrm{Geo}(1/L)$ arc lengths on `Fin k → ℕ`. -/
noncomputable def arcLengthLaw (k : ℕ) (L : ℝ) : Measure (Fin k → ℕ) :=
  Measure.pi fun _ : Fin k ↦ shiftedGeometricMeasure L
lemma arcLengthLaw_def (k : ℕ) (L : ℝ) :
    arcLengthLaw k L = Measure.pi fun _ : Fin k ↦ shiftedGeometricMeasure L := rfl
instance isProbabilityMeasure_arcLengthLaw (k : ℕ) (L : ℝ) :
    IsProbabilityMeasure (arcLengthLaw k L) := by rw [arcLengthLaw_def]; infer_instance

/-- Coordinate projections `ω ↦ ω i` are mutually independent under `arcLengthLaw k L`. -/
theorem iIndepFun_coord_arcLengthLaw (k : ℕ) (L : ℝ) :
    iIndepFun (fun (i : Fin k) (ω : Fin k → ℕ) ↦ ω i) (arcLengthLaw k L) :=
  iIndepFun_pi (X := fun _ : Fin k ↦ (id : ℕ → ℕ)) (fun _ ↦ aemeasurable_id)

/-- Coordinate `ω ↦ ω i` has distribution `shiftedGeometricMeasure L` under `arcLengthLaw k L`. -/
theorem hasLaw_coord_arcLengthLaw (k : ℕ) (L : ℝ) (i : Fin k) :
    HasLaw (fun ω : Fin k → ℕ ↦ ω i) (shiftedGeometricMeasure L) (arcLengthLaw k L) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ shiftedGeometricMeasure L) i).map_eq

/-- Singleton probability mass formula for `arcLengthLaw k L` on positive arc-length tuples. -/
theorem arcLengthLaw_real_singleton {k : ℕ} {L : ℝ} (hL : 1 ≤ L) {ω : Fin k → ℕ}
    (hω : ∀ i : Fin k, 1 ≤ ω i) :
    (arcLengthLaw k L).real {ω} = ∏ i : Fin k, (1 / L) * (1 - 1 / L) ^ (ω i - 1) := by
  have hset : ({ω} : Set (Fin k → ℕ)) = Set.univ.pi fun i : Fin k ↦ {ω i} := by
    ext x; simp [funext_iff]
  rw [hset, Measure.real, arcLengthLaw_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.real, shiftedGeometricMeasure_real_singleton hL (ω i)]
  have hi := hω i; simp only [hi, ↓reduceIte]

/-- Almost every arc-length tuple under `arcLengthLaw k L` ($L \ge 1$) has $1 \le \omega_i$. -/
theorem ae_one_le_arcLengthLaw (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∀ᵐ ω ∂arcLengthLaw k L, ∀ i : Fin k, 1 ≤ ω i := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  have hset : {ω : Fin k → ℕ | ¬ 1 ≤ ω i} = (fun ω : Fin k → ℕ ↦ ω i) ⁻¹' {0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]; omega
  rw [hset, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0),
    (hasLaw_coord_arcLengthLaw k L i).map_eq]
  exact shiftedGeometricMeasure_zero_singleton hL

/-- Node type $\Sigma_{i \in \mathrm{Fin}\,k}\,\mathrm{Fin}(L_i)$ of the reconnected arcs model. -/
abbrev ArcNode (k : ℕ) (L_vec : Fin k → ℕ) : Type := Σ i : Fin k, Fin (L_vec i)
/-- Total number of nodes $\sum_{i=1}^k L_i$ in `ArcNode k L_vec`. -/
lemma card_arcNode (k : ℕ) (L_vec : Fin k → ℕ) :
    Fintype.card (ArcNode k L_vec) = ∑ i : Fin k, L_vec i := by simp [ArcNode]

/-- Transition matrix $G_L(A)$ of the reconnected arcs model (entry $(w, u)$ is $u \to w$). -/
def reconnectedArcsMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (L_vec : Fin k → ℕ) : Matrix (ArcNode k L_vec) (ArcNode k L_vec) ℝ :=
  Matrix.of fun w u ↦
    if 0 < w.2.val then if w.1 = u.1 ∧ u.2.val + 1 = w.2.val then 1 else 0
    else if u.2.val + 1 = L_vec u.1 then A ((finRotate k).symm w.1) u.1 else 0
lemma reconnectedArcsMatrix_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (L_vec : Fin k → ℕ) :
    reconnectedArcsMatrix A L_vec = Matrix.of fun w u ↦
      if 0 < w.2.val then if w.1 = u.1 ∧ u.2.val + 1 = w.2.val then 1 else 0
      else if u.2.val + 1 = L_vec u.1 then A ((finRotate k).symm w.1) u.1 else 0 := rfl
@[simp, grind =] lemma reconnectedArcsMatrix_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (L_vec : Fin k → ℕ) (w u : ArcNode k L_vec) :
    reconnectedArcsMatrix A L_vec w u =
      if 0 < w.2.val then if w.1 = u.1 ∧ u.2.val + 1 = w.2.val then 1 else 0
      else if u.2.val + 1 = L_vec u.1 then A ((finRotate k).symm w.1) u.1 else 0 := rfl

lemma reconnectedArcsMatrix_apply_of_pos {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (L_vec : Fin k → ℕ) (w : ArcNode k L_vec) (hw : 0 < w.2.val) (u : ArcNode k L_vec) :
    reconnectedArcsMatrix A L_vec w u =
      if w.1 = u.1 ∧ u.2.val + 1 = w.2.val then 1 else 0 := by
  rw [reconnectedArcsMatrix_apply]; simp only [hw, ↓reduceIte]

lemma reconnectedArcsMatrix_apply_of_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (L_vec : Fin k → ℕ) (w : ArcNode k L_vec) (hw : w.2.val = 0) (u : ArcNode k L_vec) :
    reconnectedArcsMatrix A L_vec w u =
      if u.2.val + 1 = L_vec u.1 then A ((finRotate k).symm w.1) u.1 else 0 := by
  rw [reconnectedArcsMatrix_apply, hw]; simp only [lt_irrefl, ↓reduceIte]

/-- When $L_i \ge 1$ for all $i$ and $A$ is doubly stochastic, `reconnectedArcsMatrix A L_vec` is
doubly stochastic. -/
theorem reconnectedArcsMatrix_mem_doublyStochastic {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    {L_vec : Fin k → ℕ} (hL : ∀ i : Fin k, 1 ≤ L_vec i)
    (hA : A ∈ doublyStochastic ℝ (Fin k)) :
    reconnectedArcsMatrix A L_vec ∈ doublyStochastic ℝ (ArcNode k L_vec) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun w u ↦ ?_, fun ⟨i, ⟨ℓ, hℓ⟩⟩ ↦ ?_, fun ⟨j, ⟨m, hm⟩⟩ ↦ ?_⟩
  · rw [reconnectedArcsMatrix_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact nonneg_of_mem_doublyStochastic hA
    · exact le_rfl
  · rw [Fintype.sum_sigma]
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · have hinner (j : Fin k) :
          (∑ u : Fin (L_vec j), reconnectedArcsMatrix A L_vec ⟨i, ⟨0, hℓ⟩⟩ ⟨j, u⟩) =
            A ((finRotate k).symm i) j := by
        set u₀ : Fin (L_vec j) := ⟨L_vec j - 1, by have := hL j; omega⟩
        rw [Finset.sum_eq_single u₀]
        · have hu₀ : u₀.val + 1 = L_vec j := by dsimp only [u₀]; have := hL j; omega
          rw [reconnectedArcsMatrix_apply]; simp only [lt_irrefl, ↓reduceIte, hu₀]
        · intro u _ hu
          have hne : u.val + 1 ≠ L_vec j := fun h ↦ hu (Fin.ext (by dsimp [u₀]; omega))
          rw [reconnectedArcsMatrix_apply]; simp only [lt_irrefl, ↓reduceIte, hne]
        · intro hu; exact (hu (Finset.mem_univ u₀)).elim
      simp_rw [hinner]; exact sum_row_of_mem_doublyStochastic hA ((finRotate k).symm i)
    · rw [Finset.sum_eq_single i]
      · set u₀ : Fin (L_vec i) := ⟨ℓ - 1, by omega⟩
        rw [Finset.sum_eq_single u₀]
        · have hu₀ : u₀.val + 1 = ℓ := by dsimp only [u₀]; omega
          rw [reconnectedArcsMatrix_apply]; simp only [hℓ_pos, ↓reduceIte, true_and, hu₀]
        · intro u _ hu
          have hne : u.val + 1 ≠ ℓ := fun h ↦ hu (Fin.ext (by dsimp [u₀]; omega))
          rw [reconnectedArcsMatrix_apply]; simp only [hℓ_pos, ↓reduceIte, true_and, hne]
        · intro hu; exact (hu (Finset.mem_univ u₀)).elim
      · intro j _ hji; refine sum_eq_zero fun u _ ↦ ?_
        rw [reconnectedArcsMatrix_apply]; simp only [hℓ_pos, ↓reduceIte, hji.symm, false_and]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [Fintype.sum_sigma]
    by_cases hlast : m + 1 = L_vec j
    · have hinner (i : Fin k) :
          (∑ w : Fin (L_vec i), reconnectedArcsMatrix A L_vec ⟨i, w⟩ ⟨j, ⟨m, hm⟩⟩) =
            A ((finRotate k).symm i) j := by
        set w₀ : Fin (L_vec i) := ⟨0, hL i⟩
        rw [Finset.sum_eq_single w₀]
        · rw [reconnectedArcsMatrix_apply]; simp only [w₀, lt_irrefl, ↓reduceIte, hlast]
        · intro w _ hw0
          have hw_pos : 0 < w.val := Nat.pos_of_ne_zero fun h ↦ hw0 (Fin.ext h)
          rw [reconnectedArcsMatrix_apply]; simp only [hw_pos, ↓reduceIte]
          split_ifs with h
          · rcases h with ⟨rfl, hmw⟩
            exact absurd (hmw.symm.trans hlast) (ne_of_lt w.isLt)
          · rfl
        · intro hw0; exact (hw0 (Finset.mem_univ w₀)).elim
      simp_rw [hinner]; rw [(finRotate k).symm.sum_comp (fun i' ↦ A i' j)]
      exact sum_col_of_mem_doublyStochastic hA j
    · have hm_lt : m + 1 < L_vec j := by omega
      rw [Finset.sum_eq_single j]
      · set w₀ : Fin (L_vec j) := ⟨m + 1, hm_lt⟩
        rw [Finset.sum_eq_single w₀]
        · rw [reconnectedArcsMatrix_apply]; simp only [w₀, Nat.succ_pos', ↓reduceIte, and_self]
        · intro w _ hw0; rw [reconnectedArcsMatrix_apply]
          rcases Nat.eq_zero_or_pos w.val with hwz | hwp
          · simp only [hwz, lt_irrefl, ↓reduceIte, hlast]
          · have hne : m + 1 ≠ w.val := fun h ↦ hw0 (Fin.ext h.symm)
            simp only [hwp, ↓reduceIte, true_and, hne]
        · intro hw0; exact (hw0 (Finset.mem_univ w₀)).elim
      · intro i _ hij; refine sum_eq_zero fun w _ ↦ ?_
        rw [reconnectedArcsMatrix_apply]
        rcases Nat.eq_zero_or_pos w.val with hwz | hwp
        · simp only [hwz, lt_irrefl, ↓reduceIte, hlast]
        · simp only [hwp, ↓reduceIte, hij, false_and]
      · intro hj; exact (hj (Finset.mem_univ j)).elim

/-! ### 5. Condensed $k$-Dimensional Eigenvalue Problem and Irreducibility -/

/-- Circular shift permutation matrix $C \in \mathbb{R}^{k \times k}$ with
$(C v)_i = v_{i - 1 \pmod k}$. -/
def cyclicShiftMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := ((finRotate k)⁻¹).permMatrix ℝ
lemma cyclicShiftMatrix_def (k : ℕ) : cyclicShiftMatrix k = ((finRotate k)⁻¹).permMatrix ℝ := rfl

@[simp, grind =] lemma cyclicShiftMatrix_apply (k : ℕ) (i j : Fin k) :
    cyclicShiftMatrix k i j = if j = (finRotate k).symm i then 1 else 0 := by
  rw [cyclicShiftMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.Perm.inv_def]
  simp only [Option.mem_some_iff, @eq_comm _ ((finRotate k).symm i) j]

@[simp, grind =] lemma cyclicShiftMatrix_mulVec (k : ℕ) (v : Fin k → ℝ) (i : Fin k) :
    (cyclicShiftMatrix k *ᵥ v) i = v ((finRotate k).symm i) := by
  rw [cyclicShiftMatrix_def, Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.Perm.inv_def]

@[simp, grind =] lemma cyclicShiftMatrix_complex_mulVec (k : ℕ) (z : Fin k → ℂ) (i : Fin k) :
    (((cyclicShiftMatrix k).map Complex.ofReal) *ᵥ z) i = z ((finRotate k).symm i) := by
  have hmap : (cyclicShiftMatrix k).map Complex.ofReal = ((finRotate k)⁻¹).permMatrix ℂ := by
    ext a b
    rw [Matrix.map_apply, cyclicShiftMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
    simp only [Option.mem_some_iff, @eq_comm _ ((finRotate k).symm a) b]
    split_ifs <;> simp
  rw [hmap, Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.Perm.inv_def]

theorem cyclicShiftMatrix_mem_doublyStochastic (k : ℕ) :
    cyclicShiftMatrix k ∈ doublyStochastic ℝ (Fin k) := permMatrix_mem_doublyStochastic

@[simp, grind =] lemma cyclicShiftMatrix_mul_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) : (cyclicShiftMatrix k * A) i j = A ((finRotate k).symm i) j := by
  simp [Matrix.mul_apply, cyclicShiftMatrix_apply]

/-- Multiplication by `cyclicShiftMatrix k` preserves real Euclidean $\ell^2$ norm squared. -/
theorem sum_sq_cyclicShiftMatrix_mulVec (k : ℕ) (v : Fin k → ℝ) :
    ∑ i : Fin k, ((cyclicShiftMatrix k *ᵥ v) i) ^ 2 = ∑ i : Fin k, (v i) ^ 2 := by
  simp only [cyclicShiftMatrix_mulVec]; exact (finRotate k).symm.sum_comp (fun i ↦ (v i) ^ 2)

/-- Multiplication by `cyclicShiftMatrix k` preserves complex Euclidean $\ell^2$ norm squared. -/
theorem sum_norm_sq_cyclicShiftMatrix_mulVec (k : ℕ) (z : Fin k → ℂ) :
    ∑ i : Fin k, ‖(((cyclicShiftMatrix k).map Complex.ofReal) *ᵥ z) i‖ ^ 2 =
      ∑ i : Fin k, ‖z i‖ ^ 2 := by
  simp only [cyclicShiftMatrix_complex_mulVec]
  exact (finRotate k).symm.sum_comp (fun i ↦ ‖z i‖ ^ 2)

/-- Diagonal matrix $D(\mu) = \mathrm{diag}(\mu^{L_1}, \dots, \mu^{L_k})$. -/
def arcDiagMatrix {k : ℕ} (L_vec : Fin k → ℕ) (μ : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i ↦ μ ^ (L_vec i)
lemma arcDiagMatrix_def {k : ℕ} (L_vec : Fin k → ℕ) (μ : ℂ) :
    arcDiagMatrix L_vec μ = Matrix.diagonal fun i ↦ μ ^ (L_vec i) := rfl
@[simp, grind =] lemma arcDiagMatrix_apply {k : ℕ} (L_vec : Fin k → ℕ) (μ : ℂ) (i j : Fin k) :
    arcDiagMatrix L_vec μ i j = if i = j then μ ^ (L_vec i) else 0 := by
  rw [arcDiagMatrix_def, Matrix.diagonal_apply]
@[simp, grind =] lemma arcDiagMatrix_mulVec {k : ℕ} (L_vec : Fin k → ℕ) (μ : ℂ)
    (x : Fin k → ℂ) (i : Fin k) : (arcDiagMatrix L_vec μ *ᵥ x) i = μ ^ (L_vec i) * x i := by
  rw [arcDiagMatrix_def, Matrix.mulVec_diagonal]

private lemma reconnectedArcsMatrix_complex_mulVec_pos {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (L_vec : Fin k → ℕ) (y : ArcNode k L_vec → ℂ) (i : Fin k) {ℓ : ℕ} (hℓ : ℓ < L_vec i)
    (hpos : 0 < ℓ) :
    (((reconnectedArcsMatrix A L_vec).map Complex.ofReal) *ᵥ y) ⟨i, ⟨ℓ, hℓ⟩⟩ =
      y ⟨i, ⟨ℓ - 1, by omega⟩⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · set u₀ : Fin (L_vec i) := ⟨ℓ - 1, by omega⟩
    rw [Finset.sum_eq_single u₀]
    · have hu₀ : u₀.val + 1 = ℓ := by dsimp only [u₀]; omega
      rw [Matrix.map_apply, reconnectedArcsMatrix_apply]
      simp only [hpos, ↓reduceIte, true_and, hu₀, Complex.ofReal_one, one_mul, u₀]
    · intro u _ hu
      have hne : u.val + 1 ≠ ℓ := fun h ↦ hu (Fin.ext (by dsimp [u₀]; omega))
      rw [Matrix.map_apply, reconnectedArcsMatrix_apply]
      simp only [hpos, ↓reduceIte, true_and, hne, Complex.ofReal_zero, zero_mul]
    · intro hu; exact (hu (Finset.mem_univ u₀)).elim
  · intro j _ hji; refine sum_eq_zero fun u _ ↦ ?_
    rw [Matrix.map_apply, reconnectedArcsMatrix_apply]
    simp only [hpos, ↓reduceIte, hji.symm, false_and, Complex.ofReal_zero, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma reconnectedArcsMatrix_complex_mulVec_zero {k : ℕ} {L_vec : Fin k → ℕ}
    (hL : ∀ j : Fin k, 1 ≤ L_vec j) (A : Matrix (Fin k) (Fin k) ℝ)
    (y : ArcNode k L_vec → ℂ) (i : Fin k) :
    (((reconnectedArcsMatrix A L_vec).map Complex.ofReal) *ᵥ y) ⟨i, ⟨0, hL i⟩⟩ =
      ∑ j : Fin k, (A ((finRotate k).symm i) j : ℂ) *
        y ⟨j, ⟨L_vec j - 1, by have := hL j; omega⟩⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ ↦ ?_
  set u₀ : Fin (L_vec j) := ⟨L_vec j - 1, by have := hL j; omega⟩
  rw [Finset.sum_eq_single u₀]
  · have hu₀ : u₀.val + 1 = L_vec j := by dsimp only [u₀]; have := hL j; omega
    rw [Matrix.map_apply, reconnectedArcsMatrix_apply]
    simp only [lt_irrefl, ↓reduceIte, hu₀, u₀]
  · intro u _ hu
    have hne : u.val + 1 ≠ L_vec j := fun h ↦ hu (Fin.ext (by dsimp [u₀]; omega))
    rw [Matrix.map_apply, reconnectedArcsMatrix_apply]
    simp only [lt_irrefl, ↓reduceIte, hne, Complex.ofReal_zero, zero_mul]
  · intro hu; exact (hu (Finset.mem_univ u₀)).elim

/-- Condensed $k$-dimensional eigenvalue characterization: $\mu \in \mathbb{C}$ is an eigenvalue of
`reconnectedArcsMatrix A L_vec` if and only if $C A x = D(\mu) x$ admits a nonzero solution
$x \in \mathbb{C}^k$. -/
theorem mem_spectrum_reconnectedArcsMatrix_iff {k : ℕ} {L_vec : Fin k → ℕ}
    (hL : ∀ i : Fin k, 1 ≤ L_vec i) (A : Matrix (Fin k) (Fin k) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((reconnectedArcsMatrix A L_vec).map Complex.ofReal) ↔
      ∃ x : Fin k → ℂ, x ≠ 0 ∧
        ((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x = arcDiagMatrix L_vec μ *ᵥ x := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨y, hy_ne, hy_eq⟩
    set x : Fin k → ℂ := fun i ↦ y ⟨i, ⟨L_vec i - 1, by have := hL i; omega⟩⟩
    have hy_arc : ∀ (i : Fin k) (d : ℕ) (hd : d ≤ L_vec i - 1),
        y ⟨i, ⟨L_vec i - 1 - d, by have := hL i; omega⟩⟩ = x i * μ ^ d := by
      intro i d; induction d with
      | zero => intro _; simp [x]
      | succ d ih =>
        intro hd
        have hpos : 0 < L_vec i - 1 - d := by omega
        have hlt : L_vec i - 1 - d < L_vec i := by have := hL i; omega
        have hstep := congrFun hy_eq ⟨i, ⟨L_vec i - 1 - d, hlt⟩⟩
        rw [reconnectedArcsMatrix_complex_mulVec_pos A L_vec y i hlt hpos, Pi.smul_apply,
          smul_eq_mul, ih (by omega)] at hstep
        have hidx : (⟨i, ⟨L_vec i - 1 - d - 1, by omega⟩⟩ : ArcNode k L_vec) =
            ⟨i, ⟨L_vec i - 1 - (d + 1), by have := hL i; omega⟩⟩ :=
          congrArg (Sigma.mk i) (Fin.ext (by dsimp; omega))
        rw [← hidx, hstep, pow_succ]; ring
    have hy_formula (i : Fin k) (u : Fin (L_vec i)) :
        y ⟨i, u⟩ = x i * μ ^ (L_vec i - 1 - u.val) := by
      rcases u with ⟨ℓ, hℓ⟩
      have h := hy_arc i (L_vec i - 1 - ℓ) (Nat.sub_le _ _)
      have hidx : (⟨i, ⟨L_vec i - 1 - (L_vec i - 1 - ℓ), by have := hL i; omega⟩⟩ :
          ArcNode k L_vec) = ⟨i, ⟨ℓ, hℓ⟩⟩ := congrArg (Sigma.mk i) (Fin.ext (by dsimp; omega))
      rwa [hidx] at h
    refine ⟨x, fun hx0 ↦ hy_ne (by ext ⟨i, u⟩; simp [hy_formula i u, hx0]), ?_⟩
    ext i
    have h0 := congrFun hy_eq ⟨i, ⟨0, hL i⟩⟩
    rw [reconnectedArcsMatrix_complex_mulVec_zero hL A y i, Pi.smul_apply, smul_eq_mul,
      hy_formula i ⟨0, hL i⟩, Nat.sub_zero] at h0
    have hCA : (((cyclicShiftMatrix k * A).map Complex.ofReal) *ᵥ x) i =
        ∑ j : Fin k, (A ((finRotate k).symm i) j : ℂ) * x j := by
      simp [Matrix.mulVec, dotProduct, cyclicShiftMatrix_mul_apply]
    rw [hCA, arcDiagMatrix_mulVec, h0]
    calc μ * (x i * μ ^ (L_vec i - 1)) = (μ ^ (L_vec i - 1) * μ) * x i := by ring
      _ = μ ^ (L_vec i) * x i := by
        rw [← pow_succ, show L_vec i - 1 + 1 = L_vec i by have := hL i; omega]
  · rintro ⟨x, hx_ne, hx_eq⟩
    set y : ArcNode k L_vec → ℂ := fun w ↦ x w.1 * μ ^ (L_vec w.1 - 1 - w.2.val)
    refine ⟨y, fun hy0 ↦ hx_ne (by
      ext i; simpa [y] using congrFun hy0 ⟨i, ⟨L_vec i - 1, by have := hL i; omega⟩⟩), ?_⟩
    ext ⟨i, ⟨ℓ, hℓ⟩⟩
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · have hzero : (⟨i, ⟨0, hℓ⟩⟩ : ArcNode k L_vec) = ⟨i, ⟨0, hL i⟩⟩ := rfl
      rw [hzero, reconnectedArcsMatrix_complex_mulVec_zero hL A y i, Pi.smul_apply, smul_eq_mul]
      have hy_end (j : Fin k) :
          y ⟨j, ⟨L_vec j - 1, by have := hL j; omega⟩⟩ = x j := by simp [y]
      simp_rw [hy_end]
      have hCA := congrFun hx_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, cyclicShiftMatrix_mul_apply,
        arcDiagMatrix_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte] at hCA
      rw [hCA]; dsimp only [y]; rw [Nat.sub_zero]
      calc μ ^ L_vec i * x i = μ ^ (L_vec i - 1 + 1) * x i := by
            rw [show L_vec i - 1 + 1 = L_vec i by have := hL i; omega]
        _ = μ * (x i * μ ^ (L_vec i - 1)) := by rw [pow_succ]; ring
    · rw [reconnectedArcsMatrix_complex_mulVec_pos A L_vec y i hℓ hpos, Pi.smul_apply, smul_eq_mul]
      dsimp only [y]; rw [show L_vec i - 1 - (ℓ - 1) = (L_vec i - 1 - ℓ) + 1 by omega, pow_succ]
      ring

/-- For $c > 0$, $k \ge 2$, and $A \in \mathcal{A}_{c,\alpha}$, the product
`cyclicShiftMatrix k * A` is irreducible. -/
theorem isIrreducible_cyclicShift_mul_of_mem_classA {c α : ℝ} {k : ℕ} (hc : 0 < c) (hk : 2 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ classA c α k) :
    (cyclicShiftMatrix k * A).IsIrreducible := by
  classical
  set M : Matrix (Fin k) (Fin k) ℝ := cyclicShiftMatrix k * A
  have hM : M ∈ doublyStochastic ℝ (Fin k) :=
    Submonoid.mul_mem _ (cyclicShiftMatrix_mem_doublyStochastic k) hA.1
  have hM_nn : ∀ i j : Fin k, 0 ≤ M i j := fun _ _ ↦ nonneg_of_mem_doublyStochastic hM
  rw [Matrix.isIrreducible_iff_exists_pow_pos hM_nn]
  by_contra! hnot; obtain ⟨i₀, j₀, hij0⟩ := hnot
  set S : Finset (Fin k) := Finset.univ.filter fun j ↦ ∃ t > 0, 0 < (M ^ t) i₀ j
  have hS_ne : S.Nonempty := by
    have hrow : ∑ j : Fin k, M i₀ j = 1 := sum_row_of_mem_doublyStochastic hM i₀
    obtain ⟨j₁, _, hj₁⟩ : ∃ j₁ ∈ (Finset.univ : Finset (Fin k)), 0 < M i₀ j₁ := by
      by_contra! hall
      have h0 : ∑ j : Fin k, M i₀ j ≤ 0 := sum_nonpos fun j _ ↦ hall j (mem_univ j)
      linarith
    exact ⟨j₁, Finset.mem_filter.mpr ⟨mem_univ j₁, 1, zero_lt_one, by simpa using hj₁⟩⟩
  have hj₀_not : j₀ ∉ S := by
    simp only [S, Finset.mem_filter, mem_univ, true_and, not_exists, not_and, not_lt]; exact hij0
  have hclosed : ∀ i ∈ S, ∀ j ∉ S, M i j = 0 := fun i hi j hj ↦ le_antisymm (by
    by_contra! hpos; obtain ⟨t, ht, hti⟩ := (Finset.mem_filter.mp hi).2
    exact hj (Finset.mem_filter.mpr ⟨mem_univ j, t + 1, by omega, by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn t i₀ l)
        (hM_nn l j)) ⟨i, mem_univ i, mul_pos hti hpos⟩⟩)) (hM_nn i j)
  set v : Fin k → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hv_nn : ∀ j : Fin k, 0 ≤ v j := fun j ↦ by dsimp only [v]; split_ifs <;> norm_num
  have hMv_on_S : ∀ i ∈ S, (M *ᵥ v) i = 1 := fun i hi ↦ by
    have h1 := sum_row_of_mem_doublyStochastic hM i
    rw [← Finset.sum_add_sum_compl S,
      sum_eq_zero fun j hj ↦ hclosed i hi j (Finset.mem_compl.mp hj), add_zero] at h1
    have ha : ∑ j ∈ S, M i j * v j = ∑ j ∈ S, M i j :=
      sum_congr rfl fun j hj ↦ by simp [v, hj]
    have hb : ∑ j ∈ Sᶜ, M i j * v j = 0 :=
      sum_eq_zero fun j hj ↦ by simp [v, Finset.mem_compl.mp hj]
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl S, ha, hb, add_zero, h1]
  have hMv_compl : ∀ i ∈ Sᶜ, (M *ᵥ v) i = 0 := by
    have hsum_all : ∑ i : Fin k, (M *ᵥ v) i = (S.card : ℝ) := by
      rw [sum_mulVec_of_mem_doublyStochastic hM]; simp [v]
    rw [← Finset.sum_add_sum_compl S] at hsum_all
    have hsum_S : ∑ i ∈ S, (M *ᵥ v) i = (S.card : ℝ) := by
      rw [sum_congr rfl fun i hi ↦ hMv_on_S i hi, sum_const, nsmul_eq_mul, mul_one]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact sum_nonneg fun j _ ↦ mul_nonneg (hM_nn x j) (hv_nn j)).mp (by linarith)
  have hMv : M *ᵥ v = v := by
    ext i; by_cases hi : i ∈ S <;>
      [simp [v, hi, hMv_on_S i hi]; simp [v, hi, hMv_compl i (Finset.mem_compl.mpr hi)]]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let μ_S : ℝ := (S.card : ℝ) / (k : ℝ)
  set w : Fin k → ℝ := fun i ↦ v i - μ_S
  have hw_sum : ∑ i : Fin k, w i = 0 := by
    simp only [w, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ i : Fin k, v i = (S.card : ℝ) by simp [v]]
    dsimp only [μ_S]; rw [mul_div_cancel₀ _ hk_pos.ne', sub_self]
  have hMw : M *ᵥ w = w := by
    ext i
    have hconst : (M *ᵥ (fun _ : Fin k ↦ μ_S)) i = μ_S := by
      rw [Matrix.mulVec, dotProduct, ← sum_mul, sum_row_of_mem_doublyStochastic hM i, one_mul]
    change (M *ᵥ (v - fun _ : Fin k ↦ μ_S)) i = v i - μ_S
    rw [Matrix.mulVec_sub, Pi.sub_apply, hMv, hconst]
  obtain ⟨j₁, hj₁⟩ := hS_ne
  have hw_pos : 0 < ∑ i : Fin k, (w i) ^ 2 := by
    have hdiff : w j₁ - w j₀ = 1 := by simp [w, v, hj₁, hj₀_not]
    rcases (show w j₁ ≠ 0 ∨ w j₀ ≠ 0 by by_contra! h; linarith [h.1, h.2]) with h1 | h0
    · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i)) ⟨j₁, mem_univ j₁, sq_pos_of_ne_zero h1⟩
    · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i)) ⟨j₀, mem_univ j₀, sq_pos_of_ne_zero h0⟩
  have hnorm_eq : ∑ i : Fin k, (w i) ^ 2 = ∑ i : Fin k, ((A *ᵥ w) i) ^ 2 := by
    calc ∑ i : Fin k, (w i) ^ 2 = ∑ i : Fin k, ((M *ᵥ w) i) ^ 2 := by rw [hMw]
      _ = ∑ i : Fin k, ((cyclicShiftMatrix k *ᵥ (A *ᵥ w)) i) ^ 2 := by
        simp only [M, ← Matrix.mulVec_mulVec]
      _ = ∑ i : Fin k, ((A *ᵥ w) i) ^ 2 := sum_sq_cyclicShiftMatrix_mulVec k (A *ᵥ w)
  have hcontr := sum_sq_mulVec_perp_le_of_mem_classA hA hw_sum
  have hΔ_pos : 0 < deltaGap c α k := deltaGap_pos hc hk
  have hΔ_le : deltaGap c α k ≤ 1 := deltaGap_le_one_of_mem_classA hA
  have hlt1 : (1 - deltaGap c α k) ^ 2 < 1 := by nlinarith
  have hstrict := mul_lt_mul_of_pos_right hlt1 hw_pos
  linarith

private lemma exists_arcDownPath {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {L_vec : Fin k → ℕ}
    (i : Fin k) (a d : ℕ) (hda : a + d < L_vec i) :
    Nonempty (@Quiver.Path (ArcNode k L_vec) (reconnectedArcsMatrix A L_vec).toQuiver
      ⟨i, ⟨a + d, hda⟩⟩ ⟨i, ⟨a, by omega⟩⟩) := by
  let : Quiver (ArcNode k L_vec) := (reconnectedArcsMatrix A L_vec).toQuiver
  induction d with
  | zero => exact ⟨Quiver.Path.nil⟩
  | succ d ih =>
    obtain ⟨q⟩ := ih (by omega)
    have hstep : 0 < reconnectedArcsMatrix A L_vec ⟨i, ⟨a + (d + 1), hda⟩⟩
        ⟨i, ⟨a + d, by omega⟩⟩ := by
      rw [reconnectedArcsMatrix_apply]
      have hpos : 0 < a + (d + 1) := by omega
      have hcond : i = i ∧ (a + d) + 1 = a + (d + 1) := ⟨rfl, by omega⟩
      simp only [hpos, ↓reduceIte, hcond]; exact zero_lt_one
    exact ⟨Quiver.Path.comp (Quiver.Hom.toPath (PLift.up hstep)) q⟩

private lemma exists_liftShiftPath {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {L_vec : Fin k → ℕ}
    (hL : ∀ i : Fin k, 1 ≤ L_vec i) {a b : Fin k}
    (p : @Quiver.Path (Fin k) (cyclicShiftMatrix k * A).toQuiver a b) :
    Nonempty (@Quiver.Path (ArcNode k L_vec) (reconnectedArcsMatrix A L_vec).toQuiver
      ⟨a, ⟨0, hL a⟩⟩ ⟨b, ⟨0, hL b⟩⟩) := by
  let : Quiver (Fin k) := (cyclicShiftMatrix k * A).toQuiver
  let : Quiver (ArcNode k L_vec) := (reconnectedArcsMatrix A L_vec).toQuiver
  induction p with
  | nil => exact ⟨Quiver.Path.nil⟩
  | @cons c d _ e ih =>
    obtain ⟨q⟩ := ih
    have hedge : 0 < reconnectedArcsMatrix A L_vec ⟨c, ⟨0, hL c⟩⟩
        ⟨d, ⟨L_vec d - 1, by have := hL d; omega⟩⟩ := by
      have hed : 0 < (cyclicShiftMatrix k * A) c d := e.down
      rw [cyclicShiftMatrix_mul_apply] at hed
      have hm : (L_vec d - 1) + 1 = L_vec d := by have := hL d; omega
      simpa [reconnectedArcsMatrix_apply, hm] using hed
    obtain ⟨hdown⟩ : Nonempty (@Quiver.Path (ArcNode k L_vec)
        (reconnectedArcsMatrix A L_vec).toQuiver
        ⟨d, ⟨L_vec d - 1, by have := hL d; omega⟩⟩ ⟨d, ⟨0, hL d⟩⟩) := by
      simpa [Nat.zero_add] using
        exists_arcDownPath (A := A) d 0 (L_vec d - 1) (by have := hL d; omega)
    exact ⟨Quiver.Path.comp q (Quiver.Path.comp (Quiver.Hom.toPath (PLift.up hedge)) hdown)⟩

/-- For $c > 0$, $k \ge 2$, $A \in \mathcal{A}_{c,\alpha}$, and $L_i \ge 1$ for all $i$,
`reconnectedArcsMatrix A L_vec` is irreducible. -/
theorem isIrreducible_reconnectedArcsMatrix_of_mem_classA {c α : ℝ} {k : ℕ} (hc : 0 < c)
    (hk : 2 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ classA c α k) {L_vec : Fin k → ℕ}
    (hL : ∀ i : Fin k, 1 ≤ L_vec i) : (reconnectedArcsMatrix A L_vec).IsIrreducible := by
  have hG_ds := reconnectedArcsMatrix_mem_doublyStochastic hL hA.1
  have hM_irr := isIrreducible_cyclicShift_mul_of_mem_classA hc hk hA
  refine ⟨fun w u ↦ nonneg_of_mem_doublyStochastic hG_ds, ?_⟩
  let : Quiver (Fin k) := (cyclicShiftMatrix k * A).toQuiver
  let : Quiver (ArcNode k L_vec) := (reconnectedArcsMatrix A L_vec).toQuiver
  rintro ⟨i, ⟨ℓ, hℓ⟩⟩ ⟨j, ⟨m, hm⟩⟩
  obtain ⟨p, hp_pos⟩ := hM_irr.connected i j
  cases p with
  | nil => simp at hp_pos
  | @cons c _ q e =>
    obtain ⟨hp1⟩ : Nonempty (@Quiver.Path (ArcNode k L_vec)
        (reconnectedArcsMatrix A L_vec).toQuiver ⟨i, ⟨ℓ, hℓ⟩⟩ ⟨i, ⟨0, hL i⟩⟩) := by
      simpa [Nat.zero_add] using exists_arcDownPath (A := A) i 0 ℓ (by omega)
    obtain ⟨hp2⟩ := exists_liftShiftPath (A := A) hL q
    have hedge : 0 < reconnectedArcsMatrix A L_vec ⟨c, ⟨0, hL c⟩⟩
        ⟨j, ⟨L_vec j - 1, by have := hL j; omega⟩⟩ := by
      have hej : 0 < (cyclicShiftMatrix k * A) c j := e.down
      rw [cyclicShiftMatrix_mul_apply] at hej
      have hm' : (L_vec j - 1) + 1 = L_vec j := by have := hL j; omega
      simpa [reconnectedArcsMatrix_apply, hm'] using hej
    obtain ⟨hp4⟩ : Nonempty (@Quiver.Path (ArcNode k L_vec)
        (reconnectedArcsMatrix A L_vec).toQuiver
        ⟨j, ⟨L_vec j - 1, by have := hL j; omega⟩⟩ ⟨j, ⟨m, hm⟩⟩) := by
      have hsum : m + (L_vec j - 1 - m) = L_vec j - 1 := by omega
      simpa [hsum] using exists_arcDownPath (A := A) j m (L_vec j - 1 - m) (by omega)
    let P := Quiver.Path.comp hp1
      (Quiver.Path.comp hp2 (Quiver.Path.comp (Quiver.Hom.toPath (PLift.up hedge)) hp4))
    refine ⟨P, ?_⟩
    have hlen : P.length = hp1.length + (hp2.length + (1 + hp4.length)) := by
      simp only [P, Quiver.Path.length_comp, Quiver.Path.length_toPath]
    omega

/-! ### 6. Spectral Regions, Bounded-Arc Event, and Shared Parameters -/

/-- Forbidden near-unit spectral annulus $R_\gamma$. -/
def forbiddenRegion (L : ℝ) (k : ℕ) (γ : ℝ) : Set ℂ :=
  {μ : ℂ | μ ≠ 1 ∧ ‖μ‖ ≤ 1 ∧ 1 - 1 / (L * Real.log (k : ℝ) ^ γ) ≤ ‖μ‖}
lemma forbiddenRegion_def (L : ℝ) (k : ℕ) (γ : ℝ) :
    forbiddenRegion L k γ =
      {μ : ℂ | μ ≠ 1 ∧ ‖μ‖ ≤ 1 ∧ 1 - 1 / (L * Real.log (k : ℝ) ^ γ) ≤ ‖μ‖} := rfl
@[simp, grind =] lemma mem_forbiddenRegion_iff {L : ℝ} {k : ℕ} {γ : ℝ} {μ : ℂ} :
    μ ∈ forbiddenRegion L k γ ↔
      μ ≠ 1 ∧ ‖μ‖ ≤ 1 ∧ 1 - 1 / (L * Real.log (k : ℝ) ^ γ) ≤ ‖μ‖ := Iff.rfl

/-- Small-angle subset $B_\gamma$ of `forbiddenRegion L k γ`. -/
def smallAngleRegion (M_φ L : ℝ) (k : ℕ) (γ : ℝ) : Set ℂ :=
  {μ ∈ forbiddenRegion L k γ | |Complex.arg μ| ≤ Real.pi / (M_φ * L * Real.log (k : ℝ))}
lemma smallAngleRegion_def (M_φ L : ℝ) (k : ℕ) (γ : ℝ) :
    smallAngleRegion M_φ L k γ =
      {μ ∈ forbiddenRegion L k γ | |Complex.arg μ| ≤ Real.pi / (M_φ * L * Real.log (k : ℝ))} := rfl
@[simp, grind =] lemma mem_smallAngleRegion_iff {M_φ L : ℝ} {k : ℕ} {γ : ℝ} {μ : ℂ} :
    μ ∈ smallAngleRegion M_φ L k γ ↔
      μ ∈ forbiddenRegion L k γ ∧ |Complex.arg μ| ≤ Real.pi / (M_φ * L * Real.log (k : ℝ)) :=
  Iff.rfl
lemma smallAngleRegion_subset_forbiddenRegion (M_φ L : ℝ) (k : ℕ) (γ : ℝ) :
    smallAngleRegion M_φ L k γ ⊆ forbiddenRegion L k γ := fun _ h ↦ h.1

/-- Large-angle subset $U_\gamma$ of `forbiddenRegion L k γ`. -/
def largeAngleRegion (M_φ L : ℝ) (k : ℕ) (γ : ℝ) : Set ℂ :=
  {μ ∈ forbiddenRegion L k γ | Real.pi / (M_φ * L * Real.log (k : ℝ)) < |Complex.arg μ|}
lemma largeAngleRegion_def (M_φ L : ℝ) (k : ℕ) (γ : ℝ) :
    largeAngleRegion M_φ L k γ =
      {μ ∈ forbiddenRegion L k γ | Real.pi / (M_φ * L * Real.log (k : ℝ)) < |Complex.arg μ|} := rfl
@[simp, grind =] lemma mem_largeAngleRegion_iff {M_φ L : ℝ} {k : ℕ} {γ : ℝ} {μ : ℂ} :
    μ ∈ largeAngleRegion M_φ L k γ ↔
      μ ∈ forbiddenRegion L k γ ∧ Real.pi / (M_φ * L * Real.log (k : ℝ)) < |Complex.arg μ| :=
  Iff.rfl
lemma largeAngleRegion_subset_forbiddenRegion (M_φ L : ℝ) (k : ℕ) (γ : ℝ) :
    largeAngleRegion M_φ L k γ ⊆ forbiddenRegion L k γ := fun _ h ↦ h.1

/-- Decomposition $B_\gamma \cup U_\gamma = R_\gamma$ of the forbidden spectral region. -/
@[simp, grind =] theorem smallAngleRegion_union_largeAngleRegion (M_φ L : ℝ) (k : ℕ) (γ : ℝ) :
    smallAngleRegion M_φ L k γ ∪ largeAngleRegion M_φ L k γ = forbiddenRegion L k γ := by
  ext μ; simp only [Set.mem_union, mem_smallAngleRegion_iff, mem_largeAngleRegion_iff,
    ← and_or_left, le_or_gt, and_true]

/-- Event $S(M) = \{\omega \in \mathbb{N}^k : \forall i,\ \omega_i \le M L \log k\}$. -/
def boundedArcEvent (k : ℕ) (M L : ℝ) : Set (Fin k → ℕ) :=
  {ω | ∀ i : Fin k, (ω i : ℝ) ≤ M * L * Real.log (k : ℝ)}
lemma boundedArcEvent_def (k : ℕ) (M L : ℝ) :
    boundedArcEvent k M L = {ω | ∀ i : Fin k, (ω i : ℝ) ≤ M * L * Real.log (k : ℝ)} := rfl
@[simp, grind =] lemma mem_boundedArcEvent_iff {k : ℕ} {M L : ℝ} {ω : Fin k → ℕ} :
    ω ∈ boundedArcEvent k M L ↔ ∀ i : Fin k, (ω i : ℝ) ≤ M * L * Real.log (k : ℝ) := Iff.rfl
lemma measurableSet_boundedArcEvent (k : ℕ) (M L : ℝ) :
    MeasurableSet (boundedArcEvent k M L) := MeasurableSet.of_discrete

/-- Approximation parameter $\epsilon_k = 4 M (\log k)^{-(\gamma - 1)}$. -/
noncomputable def epsParam (M γ : ℝ) (k : ℕ) : ℝ := 4 * M * Real.log (k : ℝ) ^ (-(γ - 1))
lemma epsParam_def (M γ : ℝ) (k : ℕ) :
    epsParam M γ k = 4 * M * Real.log (k : ℝ) ^ (-(γ - 1)) := rfl

/-- Eigenvector perpendicular-ratio bound parameter
$\delta_k = \epsilon_k / (2 \Delta_k - \Delta_k^2 - \epsilon_k)$. -/
noncomputable def deltaParam (c α M γ : ℝ) (k : ℕ) : ℝ :=
  epsParam M γ k / (2 * deltaGap c α k - deltaGap c α k ^ 2 - epsParam M γ k)
lemma deltaParam_def (c α M γ : ℝ) (k : ℕ) :
    deltaParam c α M γ k =
      epsParam M γ k / (2 * deltaGap c α k - deltaGap c α k ^ 2 - epsParam M γ k) := rfl

/-- Constant-direction component $x^\parallel = (\frac{1}{k}\sum_j x_j)\mathbf{1}$. -/
noncomputable def vecParallel {k : ℕ} (x : Fin k → ℂ) : Fin k → ℂ :=
  fun _ ↦ (∑ j : Fin k, x j) / (k : ℂ)
lemma vecParallel_def {k : ℕ} (x : Fin k → ℂ) :
    vecParallel x = fun _ ↦ (∑ j : Fin k, x j) / (k : ℂ) := rfl
@[simp, grind =] lemma vecParallel_apply {k : ℕ} (x : Fin k → ℂ) (i : Fin k) :
    vecParallel x i = (∑ j : Fin k, x j) / (k : ℂ) := rfl

/-- Mean-zero component $x^\perp = x - x^\parallel$ of $x \in \mathbb{C}^k$. -/
noncomputable def vecPerp {k : ℕ} (x : Fin k → ℂ) : Fin k → ℂ := x - vecParallel x
lemma vecPerp_def {k : ℕ} (x : Fin k → ℂ) : vecPerp x = x - vecParallel x := rfl
@[simp, grind =] lemma vecPerp_apply {k : ℕ} (x : Fin k → ℂ) (i : Fin k) :
    vecPerp x i = x i - (∑ j : Fin k, x j) / (k : ℂ) := rfl
@[simp, grind =] lemma vecParallel_add_vecPerp {k : ℕ} (x : Fin k → ℂ) :
    vecParallel x + vecPerp x = x := add_sub_cancel _ _

/-- Coordinate sum of `vecParallel x` equals the coordinate sum of `x` when $k \ge 1$. -/
lemma sum_vecParallel {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ) :
    ∑ i : Fin k, vecParallel x i = ∑ i : Fin k, x i := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [vecParallel_apply, mul_div_cancel₀ _ hk0]

/-- `vecPerp x` has zero coordinate sum whenever $k \ge 1$. -/
lemma sum_vecPerp {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ) :
    ∑ i : Fin k, vecPerp x i = 0 := by
  rw [vecPerp_def, Pi.sub_def, sum_sub_distrib, sum_vecParallel hk x, sub_self]

/-- Any doubly stochastic real matrix fixes `vecParallel x` over $\mathbb{C}$. -/
@[simp, grind =] lemma mulVec_vecParallel {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin k)) (x : Fin k → ℂ) :
    (A.map Complex.ofReal) *ᵥ vecParallel x = vecParallel x := by
  ext i
  have hrow : ∑ j : Fin k, (A i j : ℂ) = 1 := by
    exact_mod_cast sum_row_of_mem_doublyStochastic hA i
  simp [Matrix.mulVec, dotProduct, vecParallel_apply, ← sum_mul, hrow]

/-- Column-sum preservation for complex vectors multiplied by a real doubly stochastic matrix. -/
lemma sum_mulVec_complex_of_mem_doublyStochastic {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin k)) (z : Fin k → ℂ) :
    ∑ i : Fin k, ((A.map Complex.ofReal) *ᵥ z) i = ∑ i : Fin k, z i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]; rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hcol : ∑ i : Fin k, (A i j : ℂ) = 1 := by
    exact_mod_cast sum_col_of_mem_doublyStochastic hA j
  rw [← sum_mul, hcol, one_mul]

/-- Pythagorean identity for adding a constant complex vector to a mean-zero complex vector. -/
theorem sum_norm_sq_const_add_of_sum_eq_zero {k : ℕ} (a : ℂ) {v : Fin k → ℂ}
    (hv : ∑ i : Fin k, v i = 0) :
    ∑ i : Fin k, ‖a + v i‖ ^ 2 = ∑ _i : Fin k, ‖a‖ ^ 2 + ∑ i : Fin k, ‖v i‖ ^ 2 := by
  have hterm (w₁ w₂ : ℂ) :
      ‖w₁ + w₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + 2 * (w₁.re * w₂.re + w₁.im * w₂.im) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  simp_rw [hterm a]; rw [sum_add_distrib, sum_add_distrib]
  have hre : ∑ i : Fin k, (v i).re = 0 := by simpa [← Complex.re_sum] using congrArg Complex.re hv
  have him : ∑ i : Fin k, (v i).im = 0 := by simpa [← Complex.im_sum] using congrArg Complex.im hv
  have hcross : ∑ i : Fin k, 2 * (a.re * (v i).re + a.im * (v i).im) = 0 := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hre, him]; ring
  rw [hcross, add_zero]

/-- Orthogonal $\ell^2$ decomposition $\|x\|_2^2 = \|x^\parallel\|_2^2 + \|x^\perp\|_2^2$. -/
theorem sum_norm_sq_eq_vecParallel_add_vecPerp {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ) :
    ∑ i : Fin k, ‖x i‖ ^ 2 =
      ∑ i : Fin k, ‖vecParallel x i‖ ^ 2 + ∑ i : Fin k, ‖vecPerp x i‖ ^ 2 := by
  conv_lhs => rw [← vecParallel_add_vecPerp x]
  simpa [Pi.add_apply, vecParallel_apply] using
    sum_norm_sq_const_add_of_sum_eq_zero ((∑ j : Fin k, x j) / (k : ℂ)) (sum_vecPerp hk x)

/-- Normalized trace polynomial $P(\mu) = \frac{1}{k}\sum_{i=1}^k \mu^{L_i}$. -/
noncomputable def arcPoly {k : ℕ} (L_vec : Fin k → ℕ) (μ : ℂ) : ℂ :=
  (1 / (k : ℂ)) * ∑ i : Fin k, μ ^ (L_vec i)
lemma arcPoly_def {k : ℕ} (L_vec : Fin k → ℕ) (μ : ℂ) :
    arcPoly L_vec μ = (1 / (k : ℂ)) * ∑ i : Fin k, μ ^ (L_vec i) := rfl
@[simp, grind =] lemma arcPoly_one {k : ℕ} (hk : 1 ≤ k) (L_vec : Fin k → ℕ) :
    arcPoly L_vec 1 = 1 := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [arcPoly_def, inv_mul_cancel₀ hk0]

/-- Positive part of cosine $\cos^+(y) = \max(\cos y, 0)$. -/
noncomputable def cosPos (y : ℝ) : ℝ := max (Real.cos y) 0
lemma cosPos_def (y : ℝ) : cosPos y = max (Real.cos y) 0 := rfl
@[simp, grind =] lemma cosPos_zero : cosPos 0 = 1 := by simp [cosPos_def]
lemma cosPos_nonneg (y : ℝ) : 0 ≤ cosPos y := le_max_right _ _
lemma cosPos_le_one (y : ℝ) : cosPos y ≤ 1 := max_le (Real.cos_le_one y) zero_le_one
lemma cos_le_cosPos (y : ℝ) : Real.cos y ≤ cosPos y := le_max_left _ _

end Papers.arxiv_2307_09949
