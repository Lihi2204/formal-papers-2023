module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import PaperLib.Combinatorics.TopologicalIndex.Degree

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Core Definitions and Basic API for $A_\alpha$-Energy

Defines the mean $A_\alpha$-eigenvalue $\bar{p} = \frac{2\alpha m}{n}$, deviations $\eta_i$,
sorted absolute deviations $s_i$, $A_\alpha$-energy $E(A_\alpha(G))$, energy variance $y$,
auxiliary discriminant constant $c$, and eigenspace/multiplicity wrappers for `arXiv:2304.00554`.

## Main declarations

* `convexAdjMean`, `convexAdjDeviation`, `sortedConvexAdjAbsDev`, `convexAdjEnergy`,
  `convexAdjEnergyVar`, `cor1Const`: core $A_\alpha$-energy invariants and constants.
* `convexAdjEigenspace`, `convexAdjMultiplicity`: real eigenspace and multiplicity for
  `G.convexAdjMatrix α`.
* `finrank_convexAdjEigenspace_eq_convexAdjMultiplicity`,
  `mem_convexAdjSpectrum_iff_exists_eigenvector`: multiplicity and eigenvector API.
* `iso_sortedConvexAdjEigenvalue_eq`, `iso_convexAdjMean_eq`, `iso_convexAdjEnergy_eq`,
  `iso_convexAdjEnergyVar_eq`: graph isomorphism invariance.

## Source correspondence (`main.tex`, `arXiv:2304.00554`)

* Introduction & Section 4 (`L62, L239-240`): `convexAdjEnergy`, `sortedConvexAdjAbsDev`.
* `\label{lemma 2}` (`L76-81`): `convexAdjMean`, `convexAdjDeviation`, `convexAdjEnergyVar`.
* `\label{corollary 1}`, `\label{corollary2}` (`L338-367`): `cor1Const`.
-/

public section

open scoped Matrix Polynomial Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Core Definitions and Basic API -/

section DefsNoDecEq

variable {V : Type*} [Fintype V]

/-- The mean $A_\alpha$-eigenvalue $\bar{p} = \frac{2\alpha m}{n}$ of a finite simple graph `G`.
-/
noncomputable def convexAdjMean (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  2 * α * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)

/-- Definitional expansion of `convexAdjMean`. -/
theorem convexAdjMean_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjMean G α = 2 * α * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- `convexAdjMean G α` equals `α * G.averageDegree`. -/
theorem convexAdjMean_eq_alpha_mul_averageDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    convexAdjMean G α = α * G.averageDegree := by
  rw [convexAdjMean_def, averageDegree_def]; ring

/-- On the edgeless graph `⊥`, `convexAdjMean` is `0`. -/
@[simp]
theorem convexAdjMean_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (α : ℝ) :
    convexAdjMean (⊥ : SimpleGraph V) α = 0 := by
  simp [convexAdjMean_def]

/-- For an `r`-regular graph on a nonempty vertex set, `convexAdjMean G α = α * r`. -/
theorem isRegularOfDegree_convexAdjMean_eq [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    convexAdjMean G α = α * (r : ℝ) := by
  rw [convexAdjMean_eq_alpha_mul_averageDegree, hreg.averageDegree_eq]

/-- Sum of squared deviations $y = \alpha^2 M_1 + (1 - \alpha)^2 2m - \frac{4\alpha^2 m^2}{n}$. -/
noncomputable def convexAdjEnergyVar (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) -
    4 * α ^ 2 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ)

/-- Definitional expansion of `convexAdjEnergyVar`. -/
theorem convexAdjEnergyVar_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergyVar G α =
      α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) -
        4 * α ^ 2 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  rfl

/-- Constant $c = m(\alpha^2 n^3 + n^2(2 - 4\alpha - \alpha^2) + n(4\alpha - 2 - 2\alpha^2 m)
+ 4\alpha^2 m)$ used in the energy lower bounds. -/
noncomputable def cor1Const (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  (#G.edgeFinset : ℝ) *
    (α ^ 2 * (Fintype.card V : ℝ) ^ 3 +
      (Fintype.card V : ℝ) ^ 2 * (2 - 4 * α - α ^ 2) +
      (Fintype.card V : ℝ) * (4 * α - 2 - 2 * α ^ 2 * (#G.edgeFinset : ℝ)) +
      4 * α ^ 2 * (#G.edgeFinset : ℝ))

/-- Definitional expansion of `cor1Const`. -/
theorem cor1Const_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    cor1Const G α = (#G.edgeFinset : ℝ) *
      (α ^ 2 * (Fintype.card V : ℝ) ^ 3 +
        (Fintype.card V : ℝ) ^ 2 * (2 - 4 * α - α ^ 2) +
        (Fintype.card V : ℝ) * (4 * α - 2 - 2 * α ^ 2 * (#G.edgeFinset : ℝ)) +
        4 * α ^ 2 * (#G.edgeFinset : ℝ)) := by
  rfl

end DefsNoDecEq

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Auxiliary $A_\alpha$-eigenvalue deviation $\eta_i = p_i - \frac{2\alpha m}{n}$. -/
noncomputable def convexAdjDeviation (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : Fin (Fintype.card V)) : ℝ :=
  G.sortedConvexAdjEigenvalue α i - convexAdjMean G α

/-- Definitional expansion of `convexAdjDeviation`. -/
theorem convexAdjDeviation_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : Fin (Fintype.card V)) :
    convexAdjDeviation G α i = G.sortedConvexAdjEigenvalue α i - convexAdjMean G α := by
  rfl

/-- `convexAdjDeviation G α` is antitone. -/
theorem convexAdjDeviation_antitone (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Antitone (convexAdjDeviation G α) := fun _ _ hij ↦ by
  rw [convexAdjDeviation_def, convexAdjDeviation_def]
  exact sub_le_sub_right (G.sortedConvexAdjEigenvalue_antitone α hij) _

/-- Sorted absolute deviations $s_0 \ge s_1 \ge \dots \ge s_{n-1} \ge 0$ of $|p_i - \bar{p}|$. -/
noncomputable def sortedConvexAdjAbsDev (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : Fin (Fintype.card V)) : ℝ :=
  |convexAdjDeviation G α (Tuple.sortDesc (fun j ↦ |convexAdjDeviation G α j|) i)|

/-- Definitional expansion of `sortedConvexAdjAbsDev`. -/
theorem sortedConvexAdjAbsDev_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : Fin (Fintype.card V)) :
    sortedConvexAdjAbsDev G α i =
      |convexAdjDeviation G α (Tuple.sortDesc (fun j ↦ |convexAdjDeviation G α j|) i)| := by
  rfl

/-- Every sorted absolute deviation `sortedConvexAdjAbsDev G α i` is nonnegative. -/
theorem sortedConvexAdjAbsDev_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : Fin (Fintype.card V)) :
    0 ≤ sortedConvexAdjAbsDev G α i := by
  rw [sortedConvexAdjAbsDev_def]; exact abs_nonneg _

/-- `sortedConvexAdjAbsDev G α` is antitone (nonincreasing). -/
theorem sortedConvexAdjAbsDev_antitone (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Antitone (sortedConvexAdjAbsDev G α) := fun i j hij ↦ by
  rw [sortedConvexAdjAbsDev_def, sortedConvexAdjAbsDev_def]
  exact Tuple.antitone_sortDesc (fun k ↦ |convexAdjDeviation G α k|) hij

/-- The $A_\alpha$-energy $E(A_\alpha(G)) = \sum_{i=1}^n |p_i - \frac{2\alpha m}{n}|$. -/
noncomputable def convexAdjEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card V), |convexAdjDeviation G α i|

/-- Definitional expansion of `convexAdjEnergy`. -/
theorem convexAdjEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α = ∑ i : Fin (Fintype.card V), |convexAdjDeviation G α i| := by
  rfl

/-- `convexAdjEnergy G α` is nonnegative. -/
theorem convexAdjEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    0 ≤ convexAdjEnergy G α := by
  rw [convexAdjEnergy_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `convexAdjEnergy G α` equals `∑ i, sortedConvexAdjAbsDev G α i`. -/
theorem convexAdjEnergy_eq_sum_sorted (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α = ∑ i : Fin (Fintype.card V), sortedConvexAdjAbsDev G α i := by
  rw [convexAdjEnergy_def]
  simp_rw [sortedConvexAdjAbsDev_def]
  exact (Equiv.sum_comp (Tuple.sortDesc (fun j ↦ |convexAdjDeviation G α j|))
    (fun j ↦ |convexAdjDeviation G α j|)).symm

/-- On the edgeless graph `⊥`, `convexAdjEnergy` is `0`. -/
@[simp]
theorem convexAdjEnergy_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (α : ℝ) :
    convexAdjEnergy (⊥ : SimpleGraph V) α = 0 := by
  rw [convexAdjEnergy_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hzero : (⊥ : SimpleGraph V).sortedConvexAdjEigenvalue α i = 0 := by
    have hspec : (⊥ : SimpleGraph V).convexAdjSpectrum α =
        Multiset.replicate (Fintype.card V) 0 := by
      rw [convexAdjSpectrum_def, convexAdjCharpoly_def, convexAdjMatrix_bot, Matrix.charpoly_zero,
        Polynomial.roots_X_pow, Multiset.nsmul_singleton]
    have hmem : (⊥ : SimpleGraph V).sortedConvexAdjEigenvalue α i ∈
        (⊥ : SimpleGraph V).convexAdjSpectrum α := by
      rw [convexAdjSpectrum_def, convexAdjCharpoly_def,
        ((⊥ : SimpleGraph V).isHermitian_convexAdjMatrix α).roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [hspec] at hmem
    exact Multiset.eq_of_mem_replicate hmem
  simp [convexAdjDeviation_def, hzero]

/-- Real eigenspace of `G.convexAdjMatrix α` for eigenvalue `μ`. -/
noncomputable def convexAdjEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) :
    Submodule ℝ (V → ℝ) :=
  LinearMap.ker ((G.convexAdjMatrix α).toLin' - μ • LinearMap.id)

/-- Definitional expansion of `convexAdjEigenspace`. -/
theorem convexAdjEigenspace_def (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) :
    convexAdjEigenspace G α μ =
      LinearMap.ker ((G.convexAdjMatrix α).toLin' - μ • LinearMap.id) := by
  rfl

/-- Membership characterization for `convexAdjEigenspace`. -/
@[simp]
theorem mem_convexAdjEigenspace_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ)
    (v : V → ℝ) :
    v ∈ convexAdjEigenspace G α μ ↔ G.convexAdjMatrix α *ᵥ v = μ • v := by
  simp [convexAdjEigenspace_def, LinearMap.mem_ker, sub_eq_zero]

/-- Algebraic multiplicity of `μ : ℝ` in `G.convexAdjSpectrum α`. -/
noncomputable def convexAdjMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) : ℕ :=
  (G.convexAdjSpectrum α).count μ

/-- Definitional expansion of `convexAdjMultiplicity`. -/
theorem convexAdjMultiplicity_def (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) :
    convexAdjMultiplicity G α μ = (G.convexAdjSpectrum α).count μ := by
  rfl

end Defs

/-! ### 2. Additional API for Sorted Deviations, Spectra, and Isomorphisms -/

section DeviationAndSpecAPI

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Sum of squared sorted deviations equals sum of squared deviations. -/
theorem sum_sq_sortedConvexAdjAbsDev (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    ∑ i : Fin (Fintype.card V), sortedConvexAdjAbsDev G α i ^ 2 =
      ∑ i : Fin (Fintype.card V), convexAdjDeviation G α i ^ 2 := by
  simp only [sortedConvexAdjAbsDev_def, sq_abs]
  exact Equiv.sum_comp (Tuple.sortDesc (fun j ↦ |convexAdjDeviation G α j|))
    (fun j ↦ convexAdjDeviation G α j ^ 2)

/-- Every `sortedConvexAdjAbsDev G α i` equals `|convexAdjDeviation G α j|` for some `j`. -/
theorem exists_sortedConvexAdjAbsDev_eq (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : Fin (Fintype.card V)) :
    ∃ j : Fin (Fintype.card V), sortedConvexAdjAbsDev G α i = |convexAdjDeviation G α j| :=
  ⟨Tuple.sortDesc (fun k ↦ |convexAdjDeviation G α k|) i, sortedConvexAdjAbsDev_def G α i⟩

/-- Every `|convexAdjDeviation G α j|` equals `sortedConvexAdjAbsDev G α i` for some `i`. -/
theorem exists_index_sortedConvexAdjAbsDev_eq (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (j : Fin (Fintype.card V)) :
    ∃ i : Fin (Fintype.card V), sortedConvexAdjAbsDev G α i = |convexAdjDeviation G α j| := by
  let σ := Tuple.sortDesc (fun k ↦ |convexAdjDeviation G α k|)
  exact ⟨σ.symm j, by simp [sortedConvexAdjAbsDev_def, σ]⟩

/-- Every `|convexAdjDeviation G α j|` is at most `sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩`.
-/
theorem abs_convexAdjDeviation_le_sortedConvexAdjAbsDev_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (j : Fin (Fintype.card V)) :
    |convexAdjDeviation G α j| ≤ sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨i, hi⟩ := exists_index_sortedConvexAdjAbsDev_eq G α j
  rw [← hi]
  exact sortedConvexAdjAbsDev_antitone G α (Fin.zero_le i)

/-- The smallest sorted absolute deviation bounds every `|convexAdjDeviation G α j|` below. -/
theorem sortedConvexAdjAbsDev_last_le_abs_convexAdjDeviation [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (j : Fin (Fintype.card V)) :
    sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      |convexAdjDeviation G α j| := by
  obtain ⟨i, hi⟩ := exists_index_sortedConvexAdjAbsDev_eq G α j
  rw [← hi]
  refine sortedConvexAdjAbsDev_antitone G α ?_
  change i.1 ≤ Fintype.card V - 1
  have := i.isLt
  omega

/-- The unordered multiset of `G.sortedConvexAdjEigenvalue α` equals `G.convexAdjSpectrum α`. -/
theorem convexAdjSpectrum_eq_map_univ_sorted (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.convexAdjSpectrum α = Multiset.map (G.sortedConvexAdjEigenvalue α) Finset.univ.val := by
  simpa [convexAdjSpectrum_def, convexAdjCharpoly_def, sortedConvexAdjEigenvalue_def] using
    (G.isHermitian_convexAdjMatrix α).roots_charpoly_eq_eigenvalues₀

/-- `sortedConvexAdjEigenvalue` from an antitone tuple matching `G.convexAdjSpectrum α`. -/
theorem sortedConvexAdjEigenvalue_eq_of_antitone (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    {f : Fin (Fintype.card V) → ℝ} (hf : Antitone f)
    (hspec : G.convexAdjSpectrum α = Multiset.map f Finset.univ.val) :
    G.sortedConvexAdjEigenvalue α = f := by
  have hsort := (G.isHermitian_convexAdjMatrix α).sort_roots_charpoly_eq_eigenvalues₀
  rw [← convexAdjCharpoly_def, ← convexAdjSpectrum_def, hspec, Fin.univ_val_map, Multiset.map_coe,
    List.map_ofFn, show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn)] at hsort
  rw [sortedConvexAdjEigenvalue_def]
  exact List.ofFn_injective hsort.symm

/-- `G.convexAdjMultiplicity α μ` equals the number of sorted eigenvalues equal to `μ`. -/
theorem convexAdjMultiplicity_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) :
    convexAdjMultiplicity G α μ =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.sortedConvexAdjEigenvalue α i = μ).card := by
  rw [convexAdjMultiplicity_def, convexAdjSpectrum_eq_map_univ_sorted, Multiset.count_map]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr
      (p := fun i ↦ μ = G.sortedConvexAdjEigenvalue α i)
      (q := fun i ↦ G.sortedConvexAdjEigenvalue α i = μ) fun _ _ ↦ eq_comm)

private noncomputable def convexAdjEigenspaceEquiv (G : SimpleGraph V) [DecidableRel G.Adj]
    (α μ : ℝ) :
    convexAdjEigenspace G α μ ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin (G.convexAdjMatrix α)) μ where
  toFun u := ⟨WithLp.toLp 2 u.1, by
    rw [Module.End.mem_eigenspace_iff]
    have hu := (mem_convexAdjEigenspace_iff G α μ u.1).mp u.2
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hu)⟩
  invFun w := ⟨w.1.ofLp, by
    rw [mem_convexAdjEigenspace_iff]
    have hw := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Geometric and algebraic multiplicities agree for `G.convexAdjMatrix α`. -/
theorem finrank_convexAdjEigenspace_eq_convexAdjMultiplicity (G : SimpleGraph V)
    [DecidableRel G.Adj] (α μ : ℝ) :
    Module.finrank ℝ (convexAdjEigenspace G α μ) = convexAdjMultiplicity G α μ := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_convexAdjMatrix α)
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) μ
  rw [(convexAdjEigenspaceEquiv G α μ).finrank_eq, ← hcard, convexAdjMultiplicity_eq_card_filter]
  simp only [sortedConvexAdjEigenvalue_def, Matrix.IsHermitian.eigenvalues₀]
  rfl

/-- `μ ∈ G.convexAdjSpectrum α` iff `G.convexAdjMatrix α` has a nonzero `μ`-eigenvector. -/
theorem mem_convexAdjSpectrum_iff_exists_eigenvector (G : SimpleGraph V) [DecidableRel G.Adj]
    (α μ : ℝ) :
    μ ∈ G.convexAdjSpectrum α ↔
      ∃ v : V → ℝ, v ≠ 0 ∧ G.convexAdjMatrix α *ᵥ v = μ • v := by
  rw [← Multiset.count_pos, ← convexAdjMultiplicity_def,
    ← finrank_convexAdjEigenspace_eq_convexAdjMultiplicity, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  simp only [mem_convexAdjEigenspace_iff]
  exact ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, hv⟩, fun ⟨v, hne, hv⟩ ↦ ⟨v, hv, hne⟩⟩

/-- Isomorphic graphs have equal sorted `A_\alpha`-eigenvalues up to `finCongr`. -/
theorem iso_sortedConvexAdjEigenvalue_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    G.sortedConvexAdjEigenvalue α =
      H.sortedConvexAdjEigenvalue α ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist :
      List.ofFn (G.sortedConvexAdjEigenvalue α) = List.ofFn (H.sortedConvexAdjEigenvalue α) := by
    rw [sortedConvexAdjEigenvalue_def, sortedConvexAdjEigenvalue_def,
      ← (G.isHermitian_convexAdjMatrix α).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_convexAdjMatrix α).sort_roots_charpoly_eq_eigenvalues₀,
      ← convexAdjCharpoly_def, ← convexAdjCharpoly_def, e.convexAdjCharpoly_eq α]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (H.sortedConvexAdjEigenvalue α) (Fin.ext rfl))

end DeviationAndSpecAPI

section IsoNoDecEq

variable {V W : Type*} [Fintype V] [Fintype W]

private lemma iso_card_edgeFinset_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    #G.edgeFinset = #H.edgeFinset := by
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr (by
      induction a using Sym2.ind with
      | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha)))
    (fun a _ b _ h ↦ Sym2.map.injective e.injective h)
    (fun b hb ↦ by
      induction b using Sym2.ind with
      | _ x y =>
        refine ⟨s(e.symm x, e.symm y), G.mem_edgeFinset.mpr ?_, by simp⟩
        simpa using e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb))

/-- Isomorphic graphs have equal `convexAdjMean`. -/
theorem iso_convexAdjMean_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    convexAdjMean G α = convexAdjMean H α := by
  rw [convexAdjMean_def, convexAdjMean_def, Fintype.card_congr e.toEquiv,
    iso_card_edgeFinset_eq e]

/-- Isomorphic graphs have equal `convexAdjEnergyVar`. -/
theorem iso_convexAdjEnergyVar_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    convexAdjEnergyVar G α = convexAdjEnergyVar H α := by
  rw [convexAdjEnergyVar_def, convexAdjEnergyVar_def, e.firstZagrebIndex_eq,
    Fintype.card_congr e.toEquiv, iso_card_edgeFinset_eq e]

end IsoNoDecEq

section IsoWithDecEq

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Isomorphic graphs have equal `convexAdjEnergy`. -/
theorem iso_convexAdjEnergy_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    convexAdjEnergy G α = convexAdjEnergy H α := by
  rw [convexAdjEnergy_def, convexAdjEnergy_def]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine Fintype.sum_equiv (finCongr hcard) _ _ fun i ↦ ?_
  simp only [convexAdjDeviation_def, iso_sortedConvexAdjEigenvalue_eq e α, Function.comp_apply,
    iso_convexAdjMean_eq e α]

end IsoWithDecEq

end Papers.arxiv_2304_00554
