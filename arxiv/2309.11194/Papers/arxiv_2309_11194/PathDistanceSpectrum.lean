module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "The level
   matrix of a tree and its spectrum", arXiv:2309.11194, https://arxiv.org/abs/2309.11194.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.PendantPaths
public import PaperLib.Combinatorics.DistanceSpectrum.QuadraticEmbedding
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Multiset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Path Distance Spectrum, Ruzieh–Powers Extremal Theorems, and Lupas's Root Inequalities

This module develops under standard Lean axioms the distance-spectral and real-root analytic
results required for `arXiv:2309.11194` ("The level matrix of a tree and its spectrum" by
Audace A. V. Dossou-Olory):

1. **Distance spectral radius and Perron–Frobenius API**: `distSpectralRadius`, `distPerronVec`,
   irreducibility of `G.distanceMatrix ℝ` for nontrivial connected graphs, isomorphism invariance,
   and Rayleigh quotient bounds.
2. **Graham–Pollak / Bapat negative definiteness on the zero-sum hyperplane**: exact cut-sum
   identity for the quadratic form of `(pathGraph m).distanceMatrix ℝ` on zero-sum vectors, strict
   negativity on nonzero zero-sum vectors, Courant–Fischer proof that `D(P_m)` has `m - 1` strictly
   negative eigenvalues and one positive Perron eigenvalue (for `m ≥ 2`), and nonvanishing of
   `det D(P_m)`.
3. **Ruzieh–Powers hyperbolic formula for `ρ_D(P_n)`**: existence and uniqueness of `t > 0`
   satisfying `tanh(t / 2) * tanh(n * t / 2) = 1 / n` for `n ≥ 2` (with nonexistence at `n = 1`),
   and algebraic proof that `distSpectralRadius (pathGraph n) = 1 / (cosh t - 1)`.
4. **Ruzieh–Powers tree distance spectral radius maximization**: strict pendant-path grafting
   inequality for `distSpectralRadius` on nontrivial connected base graphs and unique maximization
   of `distSpectralRadius` among `n`-vertex trees by `pathGraph n`.
5. **Lupas's root bounds**: tuple and monic real-rooted polynomial inequalities bounding the
   largest, smallest, and intermediate sorted roots in terms of their mean and variance-scaled
   dispersion.

## Main declarations

- `Papers.arxiv_2309_11194.distSpectralRadius`, `Papers.arxiv_2309_11194.distPerronVec`,
  `Papers.arxiv_2309_11194.isIrreducible_distanceMatrix`,
  `Papers.arxiv_2309_11194.dotProduct_distanceMatrix_mulVec_le`.
- `Papers.arxiv_2309_11194.dotProduct_distanceMatrix_pathGraph_eq_neg_two_mul_sum_sq`,
  `Papers.arxiv_2309_11194.dotProduct_distanceMatrix_pathGraph_neg_of_sum_eq_zero`,
  `Papers.arxiv_2309_11194.distanceMatrix_pathGraph_eigenvalues₀_neg`,
  `Papers.arxiv_2309_11194.distanceMatrix_pathGraph_eigenvalues₀_zero_pos`,
  `Papers.arxiv_2309_11194.card_neg_eigenvalues₀_distanceMatrix_pathGraph`,
  `Papers.arxiv_2309_11194.det_distanceMatrix_pathGraph_ne_zero`.
- `Papers.arxiv_2309_11194.existsUnique_pos_tanh_mul_tanh_eq_inv_nat`,
  `Papers.arxiv_2309_11194.not_exists_pos_tanh_mul_tanh_eq_one`,
  `Papers.arxiv_2309_11194.distSpectralRadius_pathGraph_eq_inv_cosh_sub_one`.
- `Papers.arxiv_2309_11194.distSpectralRadius_attachPendantPaths_lt`,
  `Papers.arxiv_2309_11194.distSpectralRadius_lt_of_iso_attachPendantPaths_zero`,
  `Papers.arxiv_2309_11194.distSpectralRadius_le_pathGraph_of_isTree`,
  `Papers.arxiv_2309_11194.distSpectralRadius_lt_pathGraph_of_isTree_of_not_iso`,
  `Papers.arxiv_2309_11194.distSpectralRadius_eq_pathGraph_iff_nonempty_iso`.
- `Papers.arxiv_2309_11194.lupas_root_bounds`,
  `Papers.arxiv_2309_11194.lupas_root_bounds_Icc`,
  `Papers.arxiv_2309_11194.lupas_monic_splits_root_bounds`.

## Source correspondence

Corresponds to `arXiv:2309.11194v1` (`main.tex`):
- Subsection 2.1, Theorem 6 (`\label{Thm:Pathmaxim}`, lines 387–407): Ruzieh–Powers tree distance
  spectral radius maximization and hyperbolic formula for `ρ_D(P_n)`.
- Subsection 2.1, Lemma 4 (`\label{Lem:Lupas}`, lines 508–519): Lupas's real-root bounds.
- Subsection 2.2, Theorems 10 & 11 (`\label{Thm:Mult0}`, lines 555–595):
  negative eigenvalue multiplicity `m - 1` and nonsingularity of the path distance matrix `D(P_m)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_11194

/-! ### 1. Distance Spectral Radius and Perron–Frobenius API -/

section DistSpectralRadius

variable {V W : Type*}

/-- The distance spectral radius `ρ_D(G)` of a finite simple graph `G`, defined as the real
spectral radius of its all-pairs distance matrix `G.distanceMatrix ℝ`. -/
noncomputable def distSpectralRadius [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

theorem distSpectralRadius_def [Fintype V] (G : SimpleGraph V) :
    distSpectralRadius G = (G.distanceMatrix ℝ).realSpectralRadius := rfl

/-- Nonnegativity of `distSpectralRadius G`. -/
theorem distSpectralRadius_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ distSpectralRadius G :=
  (G.distanceMatrix ℝ).realSpectralRadius_nonneg

@[simp]
theorem distSpectralRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    distSpectralRadius G = 0 :=
  (G.distanceMatrix ℝ).realSpectralRadius_isEmpty

/-- On a subsingleton vertex type, the distance spectral radius is `0`. -/
theorem distSpectralRadius_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    distSpectralRadius G = 0 := by
  have hzero : G.distanceMatrix ℝ = 0 := by
    ext u v; rw [Subsingleton.elim u v, SimpleGraph.distanceMatrix_self, Matrix.zero_apply]
  rw [distSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- `distSpectralRadius G` coincides with `Matrix.perronRoot (G.distanceMatrix ℝ)`. -/
theorem distSpectralRadius_eq_perronRoot [Fintype V] (G : SimpleGraph V) :
    distSpectralRadius G = Matrix.perronRoot (G.distanceMatrix ℝ) := by
  rw [distSpectralRadius_def, Matrix.realSpectralRadius_def, Matrix.perronRoot_def]; rfl

/-- On a nonempty finite vertex type, `distSpectralRadius G` equals the largest eigenvalue of
`G.distanceMatrix ℝ`. -/
theorem distSpectralRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    distSpectralRadius G = (G.isSymm_distanceMatrix ℝ).maxEigenvalue :=
  (G.isSymm_distanceMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg G.distanceMatrix_nonneg

/-- Rayleigh quotient upper bound for the distance matrix:
`x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) ≤ distSpectralRadius G * (x ⬝ᵥ x)`. -/
theorem dotProduct_distanceMatrix_mulVec_le [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) ≤ distSpectralRadius G * (x ⬝ᵥ x) := by
  rw [distSpectralRadius_eq_perronRoot]
  exact (G.isHermitian_distanceMatrix ℝ).dotProduct_mulVec_le_perronRoot_mul_dotProduct x

private lemma iso_distSpectralRadius_le [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    distSpectralRadius G ≤ distSpectralRadius H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distSpectralRadius_isEmpty, distSpectralRadius_isEmpty]
  · obtain ⟨v, hv1, heig⟩ :=
      (G.isSymm_distanceMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    rw [← distSpectralRadius_eq_maxEigenvalue G] at heig
    let w : W → ℝ := fun b ↦ v (e.symm b)
    have hw1 : w ⬝ᵥ w = 1 := by
      simpa only [dotProduct, w] using
        (Fintype.sum_equiv e.toEquiv.symm (fun b ↦ v (e.symm b) * v (e.symm b))
          (fun a ↦ v a * v a) fun _ ↦ rfl).trans hv1
    have hDw_vec : ∀ b : W,
        (H.distanceMatrix ℝ *ᵥ w) b = (G.distanceMatrix ℝ *ᵥ v) (e.symm b) := fun b ↦ by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, w]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun c ↦ ?_
      change (H.dist b c : ℝ) * v (e.symm c) = (G.dist (e.symm b) (e.symm c) : ℝ) * v (e.symm c)
      rw [e.symm.dist_eq b c]
    have hDw : w ⬝ᵥ (H.distanceMatrix ℝ *ᵥ w) = v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, hDw_vec, w]
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    have hG_ray : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = distSpectralRadius G := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hH_ray := dotProduct_distanceMatrix_mulVec_le H w
    rw [hDw, hG_ray, hw1, mul_one] at hH_ray
    exact hH_ray

/-- Graph isomorphisms preserve the distance spectral radius. -/
theorem Iso.distSpectralRadius_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : distSpectralRadius G = distSpectralRadius H :=
  le_antisymm (iso_distSpectralRadius_le e) (iso_distSpectralRadius_le e.symm)

/-- For any connected simple graph on a nontrivial vertex type, `G.distanceMatrix ℝ` is
irreducible. -/
theorem isIrreducible_distanceMatrix [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.distanceMatrix ℝ).IsIrreducible := by
  refine ⟨G.distanceMatrix_nonneg, fun i j ↦ ?_⟩
  let _ : Quiver V := (G.distanceMatrix ℝ).toQuiver
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    have hik : (0 : ℝ) < G.distanceMatrix ℝ i k := Nat.cast_pos.mpr (hG.pos_dist_of_ne hki.symm)
    have hki_pos : (0 : ℝ) < G.distanceMatrix ℝ k i := Nat.cast_pos.mpr (hG.pos_dist_of_ne hki)
    refine ⟨(Quiver.Hom.toPath (PLift.up hik)).comp (Quiver.Hom.toPath (PLift.up hki_pos)), ?_⟩
    rw [@Quiver.Path.length_comp V (G.distanceMatrix ℝ).toQuiver,
      @Quiver.Path.length_toPath V (G.distanceMatrix ℝ).toQuiver,
      @Quiver.Path.length_toPath V (G.distanceMatrix ℝ).toQuiver]; omega
  · have hij_pos : (0 : ℝ) < G.distanceMatrix ℝ i j := Nat.cast_pos.mpr (hG.pos_dist_of_ne hij)
    refine ⟨Quiver.Hom.toPath (PLift.up hij_pos), ?_⟩
    rw [@Quiver.Path.length_toPath V (G.distanceMatrix ℝ).toQuiver]; exact Nat.zero_lt_one

/-- The canonical L2-unit Perron eigenvector of `G.distanceMatrix ℝ` (strictly positive when `G` is
connected on a nontrivial finite vertex type). -/
noncomputable def distPerronVec [Fintype V] (G : SimpleGraph V) : V → ℝ :=
  Matrix.perronVec (G.distanceMatrix ℝ)

theorem distPerronVec_def [Fintype V] (G : SimpleGraph V) :
    distPerronVec G = Matrix.perronVec (G.distanceMatrix ℝ) := rfl

/-- Every coordinate of `distPerronVec G` is strictly positive when `G` is connected on a
nontrivial finite vertex type. -/
theorem distPerronVec_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : 0 < distPerronVec G v :=
  Matrix.perronVec_pos (isIrreducible_distanceMatrix hG) v

/-- `distPerronVec G` has unit L2 norm when `G` is connected on a nontrivial finite vertex type. -/
@[simp]
theorem distPerronVec_dotProduct_self [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : distPerronVec G ⬝ᵥ distPerronVec G = 1 :=
  Matrix.perronVec_dotProduct_self (isIrreducible_distanceMatrix hG)

/-- `distPerronVec G` is a right Perron eigenvector of `G.distanceMatrix ℝ` with eigenvalue
`distSpectralRadius G` when `G` is connected on a nontrivial finite vertex type. -/
theorem distanceMatrix_mulVec_distPerronVec [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.distanceMatrix ℝ *ᵥ distPerronVec G = distSpectralRadius G • distPerronVec G := by
  rw [distSpectralRadius_eq_perronRoot]
  exact Matrix.mulVec_perronVec (isIrreducible_distanceMatrix hG)

end DistSpectralRadius

/-! ### 2. Graham–Pollak / Bapat Negative Definiteness of `D(P_m)` on Zero-Sum Hyperplane -/

section PathNegativeDefiniteness

private lemma sum_edge_indicator_of_le {m : ℕ} {i j : Fin m} (hij : i.val ≤ j.val) :
    (∑ e : Fin (m - 1), if i.val ≤ e.val ∧ e.val < j.val then (1 : ℝ) else 0) =
      ((j.val - i.val : ℕ) : ℝ) := by
  rw [Finset.sum_boole]; congr 1
  refine (Finset.card_bij
    (s := Finset.univ.filter fun e : Fin (m - 1) ↦ i.val ≤ e.val ∧ e.val < j.val)
    (t := (Finset.univ : Finset (Fin (j.val - i.val))))
    (fun e he ↦ ⟨e.val - i.val, by have h := (Finset.mem_filter.mp he).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun e₁ he₁ e₂ he₂ h ↦ by
      have h1 := (Finset.mem_filter.mp he₁).2; have h2 := (Finset.mem_filter.mp he₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; ext; omega)
    (fun k _ ↦ ⟨⟨i.val + k.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      by ext; dsimp only; omega⟩)).trans (by simp)

private lemma dist_pathGraph_eq_sum_cuts {m : ℕ} (i j : Fin m) :
    ((SimpleGraph.pathGraph m).dist i j : ℝ) =
      ∑ e : Fin (m - 1),
        ((if i.val ≤ e.val ∧ e.val < j.val then (1 : ℝ) else 0) +
         (if j.val ≤ e.val ∧ e.val < i.val then (1 : ℝ) else 0)) := by
  rw [Finset.sum_add_distrib, SimpleGraph.dist_pathGraph]
  rcases le_total i.val j.val with hij | hji
  · have hzero : (∑ e : Fin (m - 1), if j.val ≤ e.val ∧ e.val < i.val then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by rw [ite_eq_right_iff]; intro h; omega
    rw [sum_edge_indicator_of_le hij, hzero, add_zero,
      show ((i.val : ℤ) - j.val).natAbs = j.val - i.val by omega]
  · have hzero : (∑ e : Fin (m - 1), if i.val ≤ e.val ∧ e.val < j.val then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by rw [ite_eq_right_iff]; intro h; omega
    rw [hzero, sum_edge_indicator_of_le hji, zero_add,
      show ((i.val : ℤ) - j.val).natAbs = i.val - j.val by omega]

/-- Cut-sum identity for the quadratic form of `(pathGraph m).distanceMatrix ℝ` on the zero-sum
hyperplane: for any `x : Fin m → ℝ` with `∑ i, x i = 0`,
`x ⬝ᵥ (D(P_m) *ᵥ x) = -2 * ∑ e : Fin (m - 1), (∑_{i ≤ e} x i) ^ 2`. -/
theorem dotProduct_distanceMatrix_pathGraph_eq_neg_two_mul_sum_sq {m : ℕ} {x : Fin m → ℝ}
    (hx : ∑ i : Fin m, x i = 0) :
    x ⬝ᵥ ((SimpleGraph.pathGraph m).distanceMatrix ℝ *ᵥ x) =
      -2 * ∑ e : Fin (m - 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ e.val), x i) ^ 2 := by
  have hexpand : x ⬝ᵥ ((SimpleGraph.pathGraph m).distanceMatrix ℝ *ᵥ x) =
      ∑ i : Fin m, ∑ j : Fin m, ((SimpleGraph.pathGraph m).dist i j : ℝ) * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.distanceMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand]; simp_rw [dist_pathGraph_eq_sum_cuts, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let A : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ e.val), x i
  let B : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.val ≤ e.val), x i
  have hBeq : B = -A := by
    have hAB : A + B = 0 := by dsimp only [A, B]; rw [Finset.sum_filter_add_sum_filter_not, hx]
    linarith
  have hA_ite : (∑ i : Fin m, if i.val ≤ e.val then x i else 0) = A := by rw [← Finset.sum_filter]
  have hB_ite : (∑ j : Fin m, if e.val < j.val then x j else 0) = B := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hterm : ∀ j i : Fin m,
      ((if i.val ≤ e.val ∧ e.val < j.val then (1 : ℝ) else 0) +
       (if j.val ≤ e.val ∧ e.val < i.val then (1 : ℝ) else 0)) * (x i * x j) =
        (if i.val ≤ e.val then x i else 0) * (if e.val < j.val then x j else 0) +
        (if j.val ≤ e.val then x j else 0) * (if e.val < i.val then x i else 0) := fun j i ↦ by
    by_cases hi : i.val ≤ e.val <;> by_cases hj : e.val < j.val <;>
      by_cases hj' : j.val ≤ e.val <;> by_cases hi' : e.val < i.val <;>
      simp only [hi, hj, hj', hi', and_self, and_false, false_and, ↓reduceIte] <;>
      first | omega | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin m, ∑ i : Fin m,
      (if i.val ≤ e.val then x i else 0) * (if e.val < j.val then x j else 0)) = A * B := by
    simp_rw [← Finset.sum_mul, hA_ite]; rw [← Finset.mul_sum, hB_ite]
  have hs2 : (∑ j : Fin m, ∑ i : Fin m,
      (if j.val ≤ e.val then x j else 0) * (if e.val < i.val then x i else 0)) = B * A := by
    simp_rw [← Finset.mul_sum, hB_ite]; rw [← Finset.sum_mul, hA_ite]; ring
  rw [hs1, hs2]
  change A * B + B * A = -2 * A ^ 2
  rw [hBeq]; ring

/-- Strict negative definiteness of `(pathGraph m).distanceMatrix ℝ` on the zero-sum hyperplane:
every nonzero zero-sum vector `x : Fin m → ℝ` satisfies `x ⬝ᵥ (D(P_m) *ᵥ x) < 0`. -/
theorem dotProduct_distanceMatrix_pathGraph_neg_of_sum_eq_zero {m : ℕ} {x : Fin m → ℝ}
    (hx : ∑ i : Fin m, x i = 0) (hne : x ≠ 0) :
    x ⬝ᵥ ((SimpleGraph.pathGraph m).distanceMatrix ℝ *ᵥ x) < 0 := by
  rw [dotProduct_distanceMatrix_pathGraph_eq_neg_two_mul_sum_sq hx]
  have hsum_nonneg :
      0 ≤ ∑ e : Fin (m - 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ e.val), x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · exfalso
    have hall : ∀ e : Fin (m - 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ e.val), x i = 0 := fun e ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hzero.symm e (Finset.mem_univ e))
    have hpref : ∀ r : ℕ, r ≤ m →
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < r), x i = 0 := fun r hr ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · simp
      · rcases eq_or_lt_of_le hr with rfl | hrm
        · convert hx; ext i; simp
        · convert hall ⟨r - 1, by omega⟩ using 2
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    refine hne (funext fun k ↦ ?_)
    have h1 := hpref (k.val + 1) k.isLt
    have h2 := hpref k.val k.isLt.le
    have hins : Finset.univ.filter (fun i : Fin m ↦ i.val < k.val + 1) =
        insert k (Finset.univ.filter fun i : Fin m ↦ i.val < k.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hins, Finset.sum_insert (by simp)] at h1
    rw [Pi.zero_apply]; linarith
  · linarith

/-- Every sorted eigenvalue of `(pathGraph m).distanceMatrix ℝ` of index `k ≥ 1` is strictly
negative. -/
theorem distanceMatrix_pathGraph_eigenvalues₀_neg {m : ℕ}
    (k : Fin (Fintype.card (Fin m))) (hk : 1 ≤ k.val) :
    ((SimpleGraph.pathGraph m).isHermitian_distanceMatrix ℝ).eigenvalues₀ k < 0 := by
  have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hm2 : 2 ≤ m := by have := k.isLt; omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let D := (SimpleGraph.pathGraph m).distanceMatrix ℝ
  let hH := (SimpleGraph.pathGraph m).isHermitian_distanceMatrix ℝ
  let T := Matrix.toEuclideanLin D
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  obtain ⟨U, hU_dim, hU_le⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
  let W := SimpleGraph.qecZeroSumSubspace (Fin m)
  have hW_dim : Module.finrank ℝ W = Fintype.card (Fin m) - 1 :=
    SimpleGraph.finrank_qecZeroSumSubspace
  have hinf : U ⊓ W ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by omega)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzU, hzW⟩ := Submodule.mem_inf.mp hz
  let u : EuclideanSpace ℝ (Fin m) := ‖z‖⁻¹ • z
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := WithLp.ofLp_injective 2 h0
    rw [hu0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hu_sum : ∑ i : Fin m, u.ofLp i = 0 :=
    SimpleGraph.mem_qecZeroSumSubspace_iff.mp (W.smul_mem _ hzW)
  have hle : hH.eigenvalues₀ k ≤ RCLike.re ⟪T u, u⟫ := hU_le u (U.smul_mem _ hzU) hu_norm
  have hinner : RCLike.re ⟪T u, u⟫ = u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) := by
    simp only [RCLike.re_to_real, T, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial]
  rw [hinner] at hle
  exact hle.trans_lt (dotProduct_distanceMatrix_pathGraph_neg_of_sum_eq_zero hu_sum hu_ne)

/-- For `m ≥ 2`, the largest eigenvalue `eigenvalues₀ 0` of `(pathGraph m).distanceMatrix ℝ` is
strictly positive. -/
theorem distanceMatrix_pathGraph_eigenvalues₀_zero_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < ((SimpleGraph.pathGraph m).isHermitian_distanceMatrix ℝ).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hconn : (SimpleGraph.pathGraph m).Connected :=
    (SimpleGraph.isTree_pathGraph.mpr (by omega)).connected
  have h0 :=
    ((SimpleGraph.pathGraph m).isHermitian_distanceMatrix ℝ).eigenvalues₀_zero_eq_perronRoot
      (SimpleGraph.pathGraph m).distanceMatrix_nonneg
  have heq : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin m))) =
      ⟨0, by rw [Fintype.card_fin]; omega⟩ := rfl
  rw [← heq, h0]
  exact Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_distanceMatrix hconn)

/-- For `m ≥ 1`, `(pathGraph m).distanceMatrix ℝ` has exactly `m - 1` strictly negative
eigenvalues (counted with multiplicity). -/
theorem card_neg_eigenvalues₀_distanceMatrix_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun k : Fin (Fintype.card (Fin m)) ↦
      ((SimpleGraph.pathGraph m).isHermitian_distanceMatrix ℝ).eigenvalues₀ k < 0).card =
      m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let hH := (SimpleGraph.pathGraph m).isHermitian_distanceMatrix ℝ
  let z0 : Fin (Fintype.card (Fin m)) := ⟨0, Fintype.card_pos⟩
  have hz0_nonneg : 0 ≤ hH.eigenvalues₀ z0 := by
    rw [hH.eigenvalues₀_zero_eq_perronRoot (SimpleGraph.pathGraph m).distanceMatrix_nonneg]
    exact Matrix.perronRoot_nonneg _
  have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card (Fin m)) ↦ hH.eigenvalues₀ k < 0) =
      Finset.univ.erase z0 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨fun hlt h0 ↦ by rw [h0] at hlt; linarith,
      fun hne ↦ distanceMatrix_pathGraph_eigenvalues₀_neg k ?_⟩
    have hval : k.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    omega
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

/-- For `m ≥ 2`, the distance matrix `(pathGraph m).distanceMatrix ℝ` is nonsingular (`det ≠ 0`). -/
theorem det_distanceMatrix_pathGraph_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    ((SimpleGraph.pathGraph m).distanceMatrix ℝ).det ≠ 0 := by
  let hH := (SimpleGraph.pathGraph m).isHermitian_distanceMatrix ℝ
  rw [hH.det_eq_prod_eigenvalues]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  change hH.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) ≠ 0
  set k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm i
  rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hk_pos
  · have hkeq : k = ⟨0, by rw [Fintype.card_fin]; omega⟩ := Fin.ext hk0.symm
    rw [hkeq]; exact (distanceMatrix_pathGraph_eigenvalues₀_zero_pos hm).ne'
  · exact (distanceMatrix_pathGraph_eigenvalues₀_neg k hk_pos).ne

end PathNegativeDefiniteness

/-! ### 3. Ruzieh–Powers Hyperbolic Formula for `distSpectralRadius (pathGraph n)` -/

section RuziehPowersPathFormula

private lemma tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp x ^ 2 + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  field_simp [hexp.ne', (show Real.exp x + (Real.exp x)⁻¹ ≠ 0 by positivity),
    (show Real.exp x ^ 2 + 1 ≠ 0 by positivity)]
  ring

private lemma strictMono_tanh : StrictMono Real.tanh := fun x y hxy ↦ by
  rw [tanh_eq_one_sub_two_div x, tanh_eq_one_sub_two_div y]
  have hx_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_lt : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have hdiv : 2 / (Real.exp y ^ 2 + 1) < 2 / (Real.exp x ^ 2 + 1) :=
    div_lt_div_of_pos_left zero_lt_two (by positivity) (by nlinarith)
  linarith

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa only [Real.tanh_zero] using strictMono_tanh hx

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma continuous_tanh : Continuous Real.tanh := by
  rw [funext Real.tanh_eq]
  refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
  positivity [Real.exp_pos x, Real.exp_pos (-x)]

/-- Sharpness of `2 ≤ n` in the Ruzieh–Powers hyperbolic equation: for `n = 1`, there is no
`t > 0` satisfying `tanh(t / 2) * tanh(1 * t / 2) = 1 / 1`. -/
theorem not_exists_pos_tanh_mul_tanh_eq_one :
    ¬ ∃ t : ℝ, 0 < t ∧ Real.tanh (t / 2) * Real.tanh ((1 : ℝ) * t / 2) = 1 / (1 : ℝ) := by
  rintro ⟨t, _, heq⟩
  have hsq : Real.tanh (t / 2) ^ 2 = 1 := by
    simpa only [sq] using (show Real.tanh (t / 2) * Real.tanh (t / 2) = 1 by simpa using heq)
  linarith [Real.tanh_sq_lt_one (t / 2)]

/-- Existence and uniqueness of the Ruzieh–Powers parameter `t > 0` satisfying
`tanh(t / 2) * tanh(n * t / 2) = 1 / n` for every integer `n ≥ 2`. -/
theorem existsUnique_pos_tanh_mul_tanh_eq_inv_nat {n : ℕ} (hn : 2 ≤ n) :
    ∃! t : ℝ, 0 < t ∧ Real.tanh (t / 2) * Real.tanh ((n : ℝ) * t / 2) = 1 / (n : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ Real.tanh (t / 2) * Real.tanh ((n : ℝ) * t / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hstrict : ∀ {a b : ℝ}, 0 < a → a < b → g a < g b := fun {a b} ha hab ↦
    mul_lt_mul'' (strictMono_tanh (by linarith)) (strictMono_tanh (by nlinarith))
      (tanh_pos_of_pos (by linarith)).le (tanh_pos_of_pos (by positivity)).le
  have htanh_ge : ∀ x : ℝ, 2 ≤ x → (4 / 5 : ℝ) ≤ Real.tanh x := fun x hx ↦ by
    have hexp_ge : 3 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hdiv_le : 2 / (Real.exp x ^ 2 + 1) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [tanh_eq_one_sub_two_div]; linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg4 : 1 / (n : ℝ) ≤ g 4 := by
    have ht1 := htanh_ge ((4 : ℝ) / 2) (by norm_num)
    have ht2 := htanh_ge ((n : ℝ) * 4 / 2) (by linarith)
    have hinv_le : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hn_ge2
    dsimp only [g]; nlinarith
  have hg_cont : Continuous g :=
    (continuous_tanh.comp (by fun_prop)).mul (continuous_tanh.comp (by fun_prop))
  obtain ⟨t, ht_Icc, hgt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4)
    hg_cont.continuousOn (by rw [hg0]; exact ⟨by positivity, hg4⟩)
  have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 fun h0 ↦ by
    rw [← h0, hg0] at hgt; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  refine ⟨t, ⟨ht_pos, hgt⟩, fun s ⟨hs_pos, hgs⟩ ↦ ?_⟩
  rcases lt_trichotomy s t with hlt | rfl | hgt_st
  · linarith [hstrict hs_pos hlt]
  · rfl
  · linarith [hstrict ht_pos hgt_st]

private lemma dist_pathGraph_cast_real {n : ℕ} (a b : Fin n) :
    ((SimpleGraph.pathGraph n).dist a b : ℝ) = |(a.val : ℝ) - (b.val : ℝ)| := by
  rw [SimpleGraph.dist_pathGraph]
  rcases le_total a.val b.val with h | h
  · have hcast : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast h
    rw [show ((a.val : ℤ) - b.val).natAbs = b.val - a.val by omega, Nat.cast_sub h,
      abs_of_nonpos (by linarith)]; ring
  · have hcast : (b.val : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast h
    rw [show ((a.val : ℤ) - b.val).natAbs = a.val - b.val by omega, Nat.cast_sub h,
      abs_of_nonneg (by linarith)]

private lemma abs_second_diff_nat {k j : ℕ} (hk : 1 ≤ k) :
    |((k + 1 : ℕ) : ℝ) - (j : ℝ)| - 2 * |(k : ℝ) - (j : ℝ)| +
      |((k - 1 : ℕ) : ℝ) - (j : ℝ)| = if j = k then 2 else 0 := by
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk, Nat.cast_one]
  by_cases hjk : j = k
  · subst hjk; norm_num
  · simp only [hjk, ↓reduceIte]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · have hk_le : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring

/-- **Ruzieh–Powers hyperbolic formula** for the distance spectral radius of the path graph `P_n`
(`2 ≤ n`): if `t > 0` satisfies `tanh(t / 2) * tanh(n * t / 2) = 1 / n`, then
`distSpectralRadius (pathGraph n) = 1 / (cosh t - 1)`. -/
theorem distSpectralRadius_pathGraph_eq_inv_cosh_sub_one {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : 0 < t) (heq : Real.tanh (t / 2) * Real.tanh ((n : ℝ) * t / 2) = 1 / (n : ℝ)) :
    distSpectralRadius (SimpleGraph.pathGraph n) = 1 / (Real.cosh t - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let u : ℝ := t / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hcosh_sub_one : Real.cosh t - 1 = 2 * Real.sinh u ^ 2 := by
    rw [show t = 2 * u by dsimp only [u]; ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have hsinh_u_pos : 0 < Real.sinh u := sinh_pos_of_pos hu_pos
  have hden_pos : 0 < Real.cosh t - 1 := by rw [hcosh_sub_one]; positivity
  let lam : ℝ := 1 / (Real.cosh t - 1)
  have hlam_mul : (Real.cosh t - 1) * lam = 1 := mul_one_div_cancel hden_pos.ne'
  let c : Fin n → ℝ := fun k ↦ t * ((k.val : ℝ) - ((n : ℝ) - 1) / 2)
  let x : Fin n → ℝ := fun k ↦ Real.cosh (c k)
  let D := (SimpleGraph.pathGraph n).distanceMatrix ℝ
  let y : Fin n → ℝ := D *ᵥ x
  let z : Fin n → ℝ := fun k ↦ y k - lam * x k
  have hy_apply : ∀ k : Fin n, y k = ∑ j : Fin n, |(k.val : ℝ) - (j.val : ℝ)| * x j := fun k ↦ by
    simp only [y, D, Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply,
      dist_pathGraph_cast_real]
  have hy_diff2 : ∀ (k : ℕ) (hk0 : k - 1 < n) (hk : k < n) (hk1 : k + 1 < n), 1 ≤ k →
      y ⟨k + 1, hk1⟩ - 2 * y ⟨k, hk⟩ + y ⟨k - 1, hk0⟩ = 2 * x ⟨k, hk⟩ := by
    intro k hk0 hk hk1 hk_ge1
    have hcomb : y ⟨k + 1, hk1⟩ - 2 * y ⟨k, hk⟩ + y ⟨k - 1, hk0⟩ =
        ∑ j : Fin n, (|((k + 1 : ℕ) : ℝ) - (j.val : ℝ)| - 2 * |(k : ℝ) - (j.val : ℝ)| +
          |((k - 1 : ℕ) : ℝ) - (j.val : ℝ)|) * x j := by
      simp only [hy_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb]; simp_rw [abs_second_diff_nat hk_ge1]
    have hite : (∑ j : Fin n, (if j.val = k then (2 : ℝ) else 0) * x j) =
        ∑ j : Fin n, if j = ⟨k, hk⟩ then 2 * x ⟨k, hk⟩ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp
        · have hjv : j.val ≠ k := fun h ↦ hj (Fin.ext h)
          simp [hj, hjv]
    rw [hite, Finset.sum_eq_single (⟨k, hk⟩ : Fin n) (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [↓reduceIte]
  have hx_diff2 : ∀ (k : ℕ) (hk0 : k - 1 < n) (hk : k < n) (hk1 : k + 1 < n), 1 ≤ k →
      x ⟨k + 1, hk1⟩ - 2 * x ⟨k, hk⟩ + x ⟨k - 1, hk0⟩ = 2 * (Real.cosh t - 1) * x ⟨k, hk⟩ := by
    intro k hk0 hk hk1 hk_ge1
    have hc1 : c ⟨k + 1, hk1⟩ = c ⟨k, hk⟩ + t := by dsimp only [c]; push_cast; ring
    have hc0 : c ⟨k - 1, hk0⟩ = c ⟨k, hk⟩ - t := by
      dsimp only [c]; rw [Nat.cast_sub hk_ge1, Nat.cast_one]; ring
    dsimp only [x]; rw [hc1, hc0, Real.cosh_add, Real.cosh_sub]; ring
  have hz_rec : ∀ (k : ℕ) (hk0 : k - 1 < n) (hk : k < n) (hk1 : k + 1 < n), 1 ≤ k →
      z ⟨k + 1, hk1⟩ = 2 * z ⟨k, hk⟩ - z ⟨k - 1, hk0⟩ := by
    intro k hk0 hk hk1 hk_ge1
    have hyk := hy_diff2 k hk0 hk hk1 hk_ge1
    have hxk := hx_diff2 k hk0 hk hk1 hk_ge1
    dsimp only [z]
    have hlam_x : lam * (x ⟨k + 1, hk1⟩ - 2 * x ⟨k, hk⟩ + x ⟨k - 1, hk0⟩) = 2 * x ⟨k, hk⟩ := by
      rw [hxk]; linear_combination 2 * x ⟨k, hk⟩ * hlam_mul
    linarith
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hz_lin : ∀ (m : ℕ) (hm : m < n), z ⟨m, hm⟩ = z i0 + (m : ℝ) * (z i1 - z i0) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; match m with
      | 0 => simp [i0]
      | 1 => simp [i0, i1]
      | k + 2 =>
        have hstep := hz_rec (k + 1) (by omega) (by omega) hm (by omega)
        change z ⟨k + 2, hm⟩ = 2 * z ⟨k + 1, _⟩ - z ⟨k, _⟩ at hstep
        rw [hstep, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)]; push_cast; ring
  have hx_rev : ∀ k : Fin n, x (Fin.rev k) = x k := fun k ↦ by
    have hcrev : c (Fin.rev k) = -c k := by
      dsimp only [c]; rw [Fin.val_rev, Nat.cast_sub (by omega : k.val + 1 ≤ n), Nat.cast_add,
        Nat.cast_one]; ring
    dsimp only [x]; rw [hcrev, Real.cosh_neg]
  have hy_rev : ∀ k : Fin n, y (Fin.rev k) = y k := fun k ↦ by
    simp only [y, D, Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply]
    have hd := (TauCeti.pathGraphRevIso n).dist_eq k (Fin.rev j)
    simp only [TauCeti.pathGraphRevIso_apply, Fin.rev_rev] at hd
    rw [hd, hx_rev j]
  have hz_last : z ilast = z i0 := by
    have hrev0 : Fin.rev i0 = ilast := by ext; simp [i0, ilast]
    rw [← hrev0]; dsimp only [z]; rw [hy_rev, hx_rev]
  have hz1_eq_z0 : z i1 = z i0 := by
    have hlin_last := hz_lin (n - 1) (by omega)
    change z ilast = z i0 + ((n - 1 : ℕ) : ℝ) * (z i1 - z i0) at hlin_last
    rw [hz_last] at hlin_last
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    linarith [mul_eq_zero.mp (by linarith : ((n - 1 : ℕ) : ℝ) * (z i1 - z i0) = 0)
      |>.resolve_left hn1_ne]
  have hz_const : ∀ k : Fin n, z k = z i0 := fun k ↦ by
    simpa [hz1_eq_z0] using hz_lin k.val k.isLt
  let S : ℝ := ∑ j : Fin n, x j
  have hy1_sub_y0 : y i1 - y i0 = 2 * x i0 - S := by
    have hdiff : y i1 - y i0 =
        ∑ j : Fin n, (|(1 : ℝ) - (j.val : ℝ)| - |(0 : ℝ) - (j.val : ℝ)|) * x j := by
      simp only [hy_apply, i0, i1, Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ j : Fin n,
        (|(1 : ℝ) - (j.val : ℝ)| - |(0 : ℝ) - (j.val : ℝ)|) * x j =
          (if j = i0 then 2 * x i0 else 0) - x j := fun j ↦ by
      by_cases hj0 : j = i0
      · subst hj0; simp [i0]; ring
      · have hj_ge1 : 1 ≤ j.val := by
          have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega
        have hj_real : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj_ge1
        simp only [hj0, ↓reduceIte]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    rw [hdiff]; simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [↓reduceIte]; rfl
  have hS_eq : S = 2 * x i0 - lam * (x i1 - x i0) := by
    have hz10 : (y i1 - lam * x i1) - (y i0 - lam * x i0) = 0 := by
      change z i1 - z i0 = 0; rw [hz1_eq_z0, sub_self]
    linarith
  have hy0_add_ylast : y i0 + y ilast = ((n : ℝ) - 1) * S := by
    have hsum : y i0 + y ilast =
        ∑ j : Fin n, (|(0 : ℝ) - (j.val : ℝ)| + |((n - 1 : ℕ) : ℝ) - (j.val : ℝ)|) * x j := by
      simp only [hy_apply, i0, ilast, Nat.cast_zero, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_real : (j.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.val ≤ n - 1)
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have hx_last : x ilast = x i0 := by
    have hrev0 : Fin.rev i0 = ilast := by ext; simp [i0, ilast]
    rw [← hrev0, hx_rev]
  have hz0_twice : 2 * z i0 = ((n : ℝ) - 1) * S - 2 * lam * x i0 := by
    have hadd : z i0 + z ilast = (y i0 + y ilast) - lam * (x i0 + x ilast) := by
      dsimp only [z]; ring
    rw [hz_last, hy0_add_ylast, hx_last] at hadd; linarith
  have hscaled : (Real.cosh t - 1) * (2 * z i0) =
      (4 * ((n : ℝ) - 1) * Real.sinh u ^ 2 + (n : ℝ) - 3) * x i0 - ((n : ℝ) - 1) * x i1 := by
    rw [hz0_twice, hS_eq]
    linear_combination
      (-((n : ℝ) - 1) * (x i1 - x i0) - 2 * x i0) * hlam_mul +
      2 * ((n : ℝ) - 1) * x i0 * hcosh_sub_one
  have hx0_eval : x i0 = Real.cosh ((n : ℝ) * u) * Real.cosh u -
      Real.sinh ((n : ℝ) * u) * Real.sinh u := by
    have hc0 : c i0 = -((n : ℝ) * u - u) := by dsimp only [c, i0, u]; simp; ring
    dsimp only [x]; rw [hc0, Real.cosh_neg, Real.cosh_sub]
  have hx1_eval : x i1 = Real.cosh ((n : ℝ) * u) * Real.cosh u * (4 * Real.sinh u ^ 2 + 1) -
      Real.sinh ((n : ℝ) * u) * Real.sinh u * (4 * Real.sinh u ^ 2 + 3) := by
    have hc1 : c i1 = -((n : ℝ) * u - 3 * u) := by dsimp only [c, i1, u]; simp; ring
    dsimp only [x]
    rw [hc1, Real.cosh_neg, Real.cosh_sub, Real.cosh_three_mul, Real.sinh_three_mul]
    linear_combination 4 * Real.cosh ((n : ℝ) * u) * Real.cosh u * Real.cosh_sq u
  have htanh_rel : (n : ℝ) * Real.sinh ((n : ℝ) * u) * Real.sinh u -
      Real.cosh ((n : ℝ) * u) * Real.cosh u = 0 := by
    have heq' : Real.tanh u * Real.tanh ((n : ℝ) * u) = 1 / (n : ℝ) := by
      simpa only [u, mul_div_assoc] using heq
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at heq'
    field_simp [(Real.cosh_pos u).ne', (Real.cosh_pos _).ne',
      (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)] at heq'
    linarith
  have hscaled_zero : (Real.cosh t - 1) * (2 * z i0) = 0 := by
    rw [hscaled, hx0_eval, hx1_eval]; linear_combination 2 * htanh_rel
  have hz0_zero : z i0 = 0 := by
    have h2z0 : 2 * z i0 = 0 := (mul_eq_zero.mp hscaled_zero).resolve_left hden_pos.ne'
    linarith
  have hDx : D *ᵥ x = lam • x := by
    ext k; have hzk : y k - lam * x k = 0 := (hz_const k).trans hz0_zero
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  rw [distSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (SimpleGraph.pathGraph n).distanceMatrix_nonneg (fun k ↦ Real.cosh_pos _) hDx

end RuziehPowersPathFormula

/-! ### 4. Ruzieh–Powers Tree Distance Spectral Radius Maximization -/

section RuziehPowersTreeMaximization

variable {V : Type*}

private def splitSpineEquiv [DecidableEq V] (u : V) (p q : ℕ) :
    (V ⊕ Fin p ⊕ Fin q) ≃ ({v : V // v ≠ u} ⊕ Fin (p + q + 1)) where
  toFun
  | .inl v => if h : v = u then .inr ⟨p, by omega⟩ else .inl ⟨v, h⟩
  | .inr (.inl i) => .inr ⟨p - 1 - i.val, by omega⟩
  | .inr (.inr j) => .inr ⟨p + 1 + j.val, by omega⟩
  invFun
  | .inl ⟨v, _⟩ => .inl v
  | .inr k =>
      if _ : k.val < p then .inr (.inl ⟨p - 1 - k.val, by omega⟩)
      else if _ : k.val = p then .inl u
      else .inr (.inr ⟨k.val - p - 1, by omega⟩)
  left_inv := by
    rintro (v | ⟨i, hi⟩ | ⟨j, hj⟩) <;> dsimp only <;> split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  right_inv := by
    rintro (⟨v, hv⟩ | ⟨k, hk⟩)
    · simp [hv]
    · dsimp only; split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private lemma dist_splitSpineEquiv_symm_inl_inl [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (a b : {v : V // v ≠ u}) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inl a)) ((splitSpineEquiv u p q).symm (.inl b)) =
      G.dist a.val b.val := by
  simp [splitSpineEquiv, hG.dist_attachPendantPaths_inl_inl]

private lemma dist_splitSpineEquiv_symm_inl_inr [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (a : {v : V // v ≠ u}) (k : Fin (p + q + 1)) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inl a)) ((splitSpineEquiv u p q).symm (.inr k)) =
      G.dist a.val u + ((k.val : ℤ) - p).natAbs := by
  dsimp only [splitSpineEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> simp only [hG.dist_attachPendantPaths_inl_inl,
    hG.dist_attachPendantPaths_inl_inr_inl, hG.dist_attachPendantPaths_inl_inr_inr] <;> omega

private lemma dist_splitSpineEquiv_symm_inr_inl [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (k : Fin (p + q + 1)) (a : {v : V // v ≠ u}) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inr k)) ((splitSpineEquiv u p q).symm (.inl a)) =
      G.dist a.val u + ((k.val : ℤ) - p).natAbs := by
  rw [SimpleGraph.dist_comm, dist_splitSpineEquiv_symm_inl_inr hG]

private lemma dist_splitSpineEquiv_symm_inr_inr [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (p q : ℕ) (k₁ k₂ : Fin (p + q + 1)) :
    (G.attachPendantPaths u p q).dist
      ((splitSpineEquiv u p q).symm (.inr k₁)) ((splitSpineEquiv u p q).symm (.inr k₂)) =
      ((k₁.val : ℤ) - k₂.val).natAbs := by
  dsimp only [splitSpineEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> simp only [hG.dist_attachPendantPaths_inl_inl,
    hG.dist_attachPendantPaths_inl_inr_inl, hG.dist_attachPendantPaths_inr_inl_inl,
    hG.dist_attachPendantPaths_inl_inr_inr, hG.dist_attachPendantPaths_inr_inr_inl,
    hG.dist_attachPendantPaths_inr_inl_inr_inl, hG.dist_attachPendantPaths_inr_inr_inr_inr,
    hG.dist_attachPendantPaths_inr_inl_inr_inr, hG.dist_attachPendantPaths_inr_inr_inr_inl,
    G.dist_self] <;> omega

private def spineTransportEquiv [DecidableEq V] (u : V) (p q : ℕ)
    (σ : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1)) :
    (V ⊕ Fin p ⊕ Fin q) ≃ (V ⊕ Fin (p - 1) ⊕ Fin (q + 1)) :=
  (splitSpineEquiv u p q).trans ((Equiv.sumCongr (Equiv.refl _) σ).trans
    (splitSpineEquiv u (p - 1) (q + 1)).symm)

private lemma distSpectralRadius_lt_of_equiv_sum_pos
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [Nontrivial W₁]
    {H : SimpleGraph W₁} {H' : SimpleGraph W₂} (hH : H.Connected) (e : W₁ ≃ W₂)
    (hpos : 0 < ∑ a : W₁, ∑ b : W₁,
      ((H'.dist (e a) (e b) : ℝ) - (H.dist a b : ℝ)) * (distPerronVec H a * distPerronVec H b)) :
    distSpectralRadius H < distSpectralRadius H' := by
  let x := distPerronVec H
  let x' : W₂ → ℝ := fun w ↦ x (e.symm w)
  have hx1 : x ⬝ᵥ x = 1 := distPerronVec_dotProduct_self hH
  have hx'1 : x' ⬝ᵥ x' = 1 := by
    simpa only [dotProduct, x'] using (Fintype.sum_equiv e.symm
      (fun w ↦ x (e.symm w) * x (e.symm w)) (fun a ↦ x a * x a) fun _ ↦ rfl).trans hx1
  have hH_ray : x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) = distSpectralRadius H := by
    rw [distanceMatrix_mulVec_distPerronVec hH, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hH'_ray : x' ⬝ᵥ (H'.distanceMatrix ℝ *ᵥ x') ≤ distSpectralRadius H' := by
    simpa only [hx'1, mul_one] using dotProduct_distanceMatrix_mulVec_le H' x'
  have h1 : x' ⬝ᵥ (H'.distanceMatrix ℝ *ᵥ x') =
      ∑ a : W₁, ∑ b : W₁, (H'.dist (e a) (e b) : ℝ) * (x a * x b) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.distanceMatrix_apply, Finset.mul_sum, x']
    refine Fintype.sum_equiv e.symm _ _ fun w₁ ↦ Fintype.sum_equiv e.symm _ _ fun w₂ ↦ ?_
    simp only [Equiv.apply_symm_apply]; ring
  have h2 : x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) =
      ∑ a : W₁, ∑ b : W₁, (H.dist a b : ℝ) * (x a * x b) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.distanceMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hdiff : x' ⬝ᵥ (H'.distanceMatrix ℝ *ᵥ x') - x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) =
      ∑ a : W₁, ∑ b : W₁, ((H'.dist (e a) (e b) : ℝ) - (H.dist a b : ℝ)) * (x a * x b) := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  linarith

private lemma dist_quad_diff_of_spine_isometry [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) {p q : ℕ}
    (σ : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1))
    (hσ : ∀ k₁ k₂ : Fin (p + q + 1),
      (((σ k₁).val : ℤ) - (σ k₂).val).natAbs = ((k₁.val : ℤ) - k₂.val).natAbs)
    (x : V ⊕ Fin p ⊕ Fin q → ℝ) :
    (∑ a, ∑ b,
        (((G.attachPendantPaths u (p - 1) (q + 1)).dist
            (spineTransportEquiv u p q σ a) (spineTransportEquiv u p q σ b) : ℝ) -
          ((G.attachPendantPaths u p q).dist a b : ℝ)) * (x a * x b)) =
      2 * ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
        (((((σ k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) - (((k.val : ℤ) - p).natAbs : ℝ)) *
          (x ((splitSpineEquiv u p q).symm (.inl a)) *
            x ((splitSpineEquiv u p q).symm (.inr k))) := by
  let s := splitSpineEquiv u p q
  let s' := splitSpineEquiv u (p - 1) (q + 1)
  have hreidx :
      (∑ a, ∑ b, (((G.attachPendantPaths u (p - 1) (q + 1)).dist
          (spineTransportEquiv u p q σ a) (spineTransportEquiv u p q σ b) : ℝ) -
          ((G.attachPendantPaths u p q).dist a b : ℝ)) * (x a * x b)) =
        ∑ z₁, ∑ z₂, (((G.attachPendantPaths u (p - 1) (q + 1)).dist
            (s'.symm (Equiv.sumCongr (Equiv.refl _) σ z₁))
            (s'.symm (Equiv.sumCongr (Equiv.refl _) σ z₂)) : ℝ) -
          ((G.attachPendantPaths u p q).dist (s.symm z₁) (s.symm z₂) : ℝ)) *
            (x (s.symm z₁) * x (s.symm z₂)) :=
    Fintype.sum_equiv s _ _ fun a ↦ Fintype.sum_equiv s _ _ fun b ↦ by
      simp only [spineTransportEquiv, Equiv.trans_apply, s, s', Equiv.symm_apply_apply]
  rw [hreidx]
  simp only [Fintype.sum_sum_type, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.refl_apply, Finset.sum_add_distrib, s, s', dist_splitSpineEquiv_symm_inl_inl hG,
    dist_splitSpineEquiv_symm_inr_inr hG, dist_splitSpineEquiv_symm_inl_inr hG,
    dist_splitSpineEquiv_symm_inr_inl hG, hσ, sub_self, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma filter_le_eq_insert_not_ge {p q : ℕ} :
    Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p) =
      insert ⟨p, by omega⟩ (Finset.univ.filter fun k : Fin (p + q + 1) ↦ ¬ p ≤ k.val) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

private lemma filter_ge_eq_insert_not_le {p q : ℕ} :
    Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val) =
      insert ⟨p, by omega⟩ (Finset.univ.filter fun k : Fin (p + q + 1) ↦ ¬ k.val ≤ p) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

private lemma directShift_inner_eq {p q : ℕ} (hp : 1 ≤ p) (f : Fin (p + q + 1) → ℝ) :
    (∑ k : Fin (p + q + 1),
      ((((k.val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) - (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f k) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f k) +
      f ⟨p, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ p ≤ k.val)]
  have hge : (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val),
      ((((k.val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) - (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkp : p ≤ k.val := (Finset.mem_filter.mp hk).2
      rw [show ((k.val : ℤ) - (p - 1 : ℕ)).natAbs = k.val - p + 1 by omega,
        show ((k.val : ℤ) - p).natAbs = k.val - p by omega]; push_cast; ring
  have hlt : (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ p ≤ k.val),
      ((((k.val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) - (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
      -(∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ p ≤ k.val), f k) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : k.val < p := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
    rw [show ((k.val : ℤ) - (p - 1 : ℕ)).natAbs = (p - 1) - k.val by omega,
      show ((k.val : ℤ) - p).natAbs = ((p - 1) - k.val) + 1 by omega]; push_cast; ring
  rw [hge, hlt, filter_le_eq_insert_not_ge, Finset.sum_insert (by simp)]; ring

private lemma reversedShift_inner_le {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (f : Fin (p + q + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ((q - p + 1 : ℕ) : ℝ) *
      ((∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f k) -
       (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f k) +
       f ⟨p, by omega⟩) ≤
      ∑ k : Fin (p + q + 1),
        (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f k := by
  let d : ℝ := ((q - p + 1 : ℕ) : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k.val ≤ p)]
  have hle : (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p),
      (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
        (((k.val : ℤ) - p).natAbs : ℝ)) * f k) =
      d * ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : k.val ≤ p := (Finset.mem_filter.mp hk).2
    rw [show (((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs = (p - k.val) + (q - p + 1) by omega,
      show ((k.val : ℤ) - p).natAbs = p - k.val by omega]; dsimp only [d]; push_cast; ring
  have hgt : -(d * ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ k.val ≤ p), f k) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬ k.val ≤ p),
        (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f k := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkp : p < k.val := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
    have hnat : (k.val - p : ℕ) ≤
        (((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs + (q - p + 1) := by omega
    have hreal : ((k.val - p : ℕ) : ℝ) ≤
        (((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℕ) : ℝ) +
          ((q - p + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hcoef : -d ≤ ((((p + q - k.val : ℕ) : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
        (((k.val : ℤ) - p).natAbs : ℝ) := by
      rw [show ((k.val : ℤ) - p).natAbs = k.val - p by omega]; dsimp only [d]; linarith
    linarith [mul_le_mul_of_nonneg_right hcoef (hf k)]
  rw [hle, filter_ge_eq_insert_not_le, Finset.sum_insert (by simp)]; linarith

/-- **Ruzieh–Powers pendant-path grafting inequality** for the distance spectral radius: for any
connected finite simple graph `G` on a nontrivial vertex type `V`, any attachment vertex `u : V`,
and integers `1 ≤ p ≤ q`,
`distSpectralRadius (G.attachPendantPaths u p q) <
 distSpectralRadius (G.attachPendantPaths u (p - 1) (q + 1))`. -/
theorem distSpectralRadius_attachPendantPaths_lt
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (u : V)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    distSpectralRadius (G.attachPendantPaths u p q) <
      distSpectralRadius (G.attachPendantPaths u (p - 1) (q + 1)) := by
  classical
  have : Nontrivial (V ⊕ Fin p ⊕ Fin q) := Sum.inl_injective.nontrivial
  have hH : (G.attachPendantPaths u p q).Connected := hG.attachPendantPaths u p q
  let x := distPerronVec (G.attachPendantPaths u p q)
  let f : {v : V // v ≠ u} → Fin (p + q + 1) → ℝ := fun a k ↦
    x ((splitSpineEquiv u p q).symm (.inl a)) * x ((splitSpineEquiv u p q).symm (.inr k))
  have hf_pos : ∀ a k, 0 < f a k := fun _ _ ↦
    mul_pos (distPerronVec_pos hH _) (distPerronVec_pos hH _)
  let k₀ : Fin (p + q + 1) := ⟨p, by omega⟩
  let S_P : ℝ := ∑ a : {v : V // v ≠ u},
    ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f a k
  let S_Q : ℝ := ∑ a : {v : V // v ≠ u},
    ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f a k
  let S_u : ℝ := ∑ a : {v : V // v ≠ u}, f a k₀
  have hSu_pos : 0 < S_u := by
    obtain ⟨v₀, hv₀⟩ := exists_ne u
    exact lt_of_lt_of_le (hf_pos ⟨v₀, hv₀⟩ k₀) <|
      Finset.single_le_sum (f := fun a : {v : V // v ≠ u} ↦ f a k₀)
        (fun a _ ↦ (hf_pos a k₀).le) (Finset.mem_univ (⟨v₀, hv₀⟩ : {v : V // v ≠ u}))
  let finCast : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1) := finCongr (by omega)
  rcases le_total S_P S_Q with hPQ | hQP
  · refine distSpectralRadius_lt_of_equiv_sum_pos hH (spineTransportEquiv u p q finCast) ?_
    rw [dist_quad_diff_of_spine_isometry hG u finCast (fun _ _ ↦ rfl) x]
    have hsub : ∀ a : {v : V // v ≠ u},
        (∑ k : Fin (p + q + 1), (((((finCast k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f a k) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ p ≤ k.val), f a k) -
          (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ k.val ≤ p), f a k) +
          f a k₀ := fun a ↦ by simpa [finCast] using directShift_inner_eq hp (f a)
    have htotal : (∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
        (((((finCast k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
          (((k.val : ℤ) - p).natAbs : ℝ)) * f a k) = S_Q - S_P + S_u := by
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rfl
    change 0 < 2 * ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
      (((((finCast k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
        (((k.val : ℤ) - p).natAbs : ℝ)) * f a k
    rw [htotal]; linarith
  · let σ₂ : Fin (p + q + 1) ≃ Fin ((p - 1) + (q + 1) + 1) := Fin.revPerm.trans finCast
    have hσ₂_val : ∀ k : Fin (p + q + 1), (σ₂ k).val = p + q - k.val := fun k ↦ by
      simp only [σ₂, finCast, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply,
        Fin.val_rev]; omega
    have hσ₂ : ∀ k₁ k₂ : Fin (p + q + 1),
        (((σ₂ k₁).val : ℤ) - (σ₂ k₂).val).natAbs = ((k₁.val : ℤ) - k₂.val).natAbs := fun k₁ k₂ ↦ by
      rw [hσ₂_val, hσ₂_val]; omega
    refine distSpectralRadius_lt_of_equiv_sum_pos hH (spineTransportEquiv u p q σ₂) ?_
    rw [dist_quad_diff_of_spine_isometry hG u σ₂ hσ₂ x]
    have htotal : ((q - p + 1 : ℕ) : ℝ) * (S_P - S_Q + S_u) ≤
        ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
          (((((σ₂ k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) -
            (((k.val : ℤ) - p).natAbs : ℝ)) * f a k := by
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
        reversedShift_inner_le hp hpq (f a) fun k ↦ (hf_pos a k).le
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_le
      simpa only [hσ₂_val] using hsum_le
    change 0 < 2 * ∑ a : {v : V // v ≠ u}, ∑ k : Fin (p + q + 1),
      (((((σ₂ k).val : ℤ) - (p - 1 : ℕ)).natAbs : ℝ) - (((k.val : ℤ) - p).natAbs : ℝ)) * f a k
    have hd_pos : (0 : ℝ) < ((q - p + 1 : ℕ) : ℝ) := by positivity
    linarith [mul_pos hd_pos (by linarith : 0 < S_P - S_Q + S_u)]

private lemma distSpectralRadius_attachPendantPaths_lt_of_sum_eq
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (u : V)
    {p₁ q₁ p₂ q₂ : ℕ} (hpq₁ : p₁ ≤ q₁) (hsum : p₁ + q₁ = p₂ + q₂) (hp : p₂ < p₁) :
    distSpectralRadius (G.attachPendantPaths u p₁ q₁) <
      distSpectralRadius (G.attachPendantPaths u p₂ q₂) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, p₁ = p₂ + d + 1 := ⟨p₁ - p₂ - 1, by omega⟩
  induction d generalizing p₁ q₁ with
  | zero =>
      rw [show p₂ = p₁ - 1 by omega, show q₂ = q₁ + 1 by omega]
      exact distSpectralRadius_attachPendantPaths_lt hG u (by omega) hpq₁
  | succ d ih =>
      exact (distSpectralRadius_attachPendantPaths_lt hG u (p := p₁) (q := q₁) (by omega)
        hpq₁).trans (ih (p₁ := p₁ - 1) (q₁ := q₁ + 1) (by omega) (by omega) (by omega) (by omega))

/-- Collapsing two nontrivial pendant paths of lengths `p, q ≥ 1` at `u` into a single pendant path
of length `p + q` strictly increases `distSpectralRadius` up to isomorphism. -/
theorem distSpectralRadius_lt_of_iso_attachPendantPaths_zero
    {W₁ W₂ : Type*} [Nontrivial V] [Fintype W₁] [Fintype W₂] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : H₁ ≃g G.attachPendantPaths u p q) (e₂ : H₂ ≃g G.attachPendantPaths u 0 (p + q)) :
    distSpectralRadius H₁ < distSpectralRadius H₂ := by
  have : Finite V := Finite.of_injective (fun v : V ↦ e₁.symm (.inl v))
    (e₁.symm.injective.comp Sum.inl_injective)
  let _ : Fintype V := Fintype.ofFinite V
  rw [Iso.distSpectralRadius_eq e₁, Iso.distSpectralRadius_eq e₂]
  rcases le_total p q with hpq | hqp
  · exact distSpectralRadius_attachPendantPaths_lt_of_sum_eq hG u hpq (by omega) (by omega)
  · rw [Iso.distSpectralRadius_eq (G.attachPendantPathsSwapIso u p q)]
    exact distSpectralRadius_attachPendantPaths_lt_of_sum_eq hG u hqp (by omega) (by omega)

private lemma exists_path_avoiding_root_of_mem_component {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (w : W) (u : ↥(T.neighborSet w)) {z : ↥({w}ᶜ : Set W)}
    (hz : z ∈ (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).supp) :
    ∃ q : T.Walk u.1 z.1, q.IsPath ∧
      ∀ x ∈ q.support, ∃ hx : x ≠ w,
        (⟨x, Set.mem_compl_singleton_iff.mpr hx⟩ : ↥({w}ᶜ : Set W)) ∈
          (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).supp := by
  classical
  let H := T.induce ({w}ᶜ : Set W)
  let C := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u
  let u' : ↥({w}ᶜ : Set W) := ⟨u.1, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj u.2).symm⟩
  have hu' : u' ∈ C.supp :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u).symm
  let pH : H.Path u' z := (SimpleGraph.ConnectedComponent.exact (hu'.trans hz.symm)).some.toPath
  let emb := SimpleGraph.Embedding.induce (G := T) ({w}ᶜ : Set W)
  let pT : T.Path u.1 z.1 := pH.map emb.toHom emb.injective
  refine ⟨pT.1, pT.2, fun x hx ↦ ?_⟩
  change x ∈ (pH.1.map emb.toHom).support at hx
  rw [SimpleGraph.Walk.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hy_mem : y ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.sound (pH.1.takeUntil y hy).reachable.symm).trans hu'
  exact ⟨Set.mem_compl_singleton_iff.mp y.2, hy_mem⟩

private lemma dist_lt_of_other_component {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r w : W) (u : ↥(T.neighborSet w))
    (hru : ∀ hrw : r ≠ w,
      (⟨r, Set.mem_compl_singleton_iff.mpr hrw⟩ : ↥({w}ᶜ : Set W)) ∉
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).supp)
    (z : ↥((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u).supp)) :
    T.dist r w < T.dist r z.1.1 := by
  obtain ⟨q, hq_path, hq_supp⟩ := exists_path_avoiding_root_of_mem_component hT w u z.2
  have hu_adj : T.Adj w u.1 := u.2
  have hw_not_q : w ∉ q.support := fun hw ↦ (hq_supp w hw).1 rfl
  have hqw_path : (SimpleGraph.Walk.cons hu_adj q).IsPath :=
    SimpleGraph.Walk.IsPath.cons hq_path hw_not_q
  by_cases hrw : r = w
  · subst hrw
    rw [T.dist_self, hT.dist_eq_length_of_isPath hqw_path, SimpleGraph.Walk.length_cons]; omega
  · let r' : ↥({w}ᶜ : Set W) := ⟨r, Set.mem_compl_singleton_iff.mpr hrw⟩
    obtain ⟨ur, hur⟩ := (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w).surjective
      ((T.induce ({w}ᶜ : Set W)).connectedComponentMk r')
    have hur_adj : T.Adj w ur.1 := ur.2
    have hr_mem : r' ∈ (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w ur).supp :=
      hur.symm
    obtain ⟨pr, hpr_path, hpr_supp⟩ := exists_path_avoiding_root_of_mem_component hT w ur hr_mem
    have hp_rw_path : (SimpleGraph.Walk.cons hur_adj pr).reverse.IsPath :=
      (SimpleGraph.Walk.IsPath.cons hpr_path fun hw ↦ (hpr_supp w hw).1 rfl).reverse
    have hCr_ne : TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w ur ≠
        TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u := fun heq ↦
      hru hrw (heq ▸ hr_mem)
    have happ_path :
        ((SimpleGraph.Walk.cons hur_adj pr).reverse.append (.cons hu_adj q)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr ⟨hp_rw_path.support_nodup, hqw_path.support_nodup.tail, ?_⟩
      intro x hx₁ y hy₂ hxy; subst hxy
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hy₂
      obtain ⟨hxw, hx_Cu⟩ := hq_supp x hy₂
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hx₁
      rcases hx₁ with rfl | hx_pr
      · exact hxw rfl
      · exact hCr_ne ((hpr_supp x hx_pr).2.symm.trans hx_Cu)
    rw [hT.dist_eq_length_of_isPath hp_rw_path, hT.dist_eq_length_of_isPath happ_path,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; omega

private lemma exists_two_non_parent_neighbors_and_third {W : Type*}
    {T : SimpleGraph W} (hT : T.IsTree) (r w : W) (hw : T.IsBranchVertex w) :
    ∃ u₁ u₂ u₃ : ↥(T.neighborSet w), u₁ ≠ u₂ ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧
      (∀ hrw : r ≠ w, (⟨r, Set.mem_compl_singleton_iff.mpr hrw⟩ : ↥({w}ᶜ : Set W)) ∉
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₁).supp) ∧
      (∀ hrw : r ≠ w, (⟨r, Set.mem_compl_singleton_iff.mpr hrw⟩ : ↥({w}ᶜ : Set W)) ∉
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₂).supp) := by
  obtain ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, h12, h13, h23⟩ := hw
  let a₁ : ↥(T.neighborSet w) := ⟨v₁, hv₁⟩
  let a₂ : ↥(T.neighborSet w) := ⟨v₂, hv₂⟩
  let a₃ : ↥(T.neighborSet w) := ⟨v₃, hv₃⟩
  have ha12 : a₁ ≠ a₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have ha13 : a₁ ≠ a₃ := fun h ↦ h13 (congrArg Subtype.val h)
  have ha23 : a₂ ≠ a₃ := fun h ↦ h23 (congrArg Subtype.val h)
  by_cases hrw : r = w
  · exact ⟨a₁, a₂, a₃, ha12, ha13.symm, ha23.symm, fun h ↦ absurd hrw h, fun h ↦ absurd hrw h⟩
  · let r' : ↥({w}ᶜ : Set W) := ⟨r, Set.mem_compl_singleton_iff.mpr hrw⟩
    let eComp := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w
    let u₀ : ↥(T.neighborSet w) := eComp.symm ((T.induce ({w}ᶜ : Set W)).connectedComponentMk r')
    have hnot : ∀ u : ↥(T.neighborSet w), u ≠ u₀ → ∀ hrw' : r ≠ w,
        (⟨r, Set.mem_compl_singleton_iff.mpr hrw'⟩ : ↥({w}ᶜ : Set W)) ∉ (eComp u).supp :=
      fun u hu _ hmem ↦ hu (eComp.symm_apply_apply u ▸ congrArg eComp.symm
        (hmem : (T.induce ({w}ᶜ : Set W)).connectedComponentMk r' = eComp u).symm)
    by_cases h10 : a₁ = u₀
    · exact ⟨a₂, a₃, u₀, ha23, h10 ▸ ha12, h10 ▸ ha13,
        hnot a₂ (h10 ▸ ha12.symm), hnot a₃ (h10 ▸ ha13.symm)⟩
    · by_cases h20 : a₂ = u₀
      · exact ⟨a₁, a₃, u₀, ha13, h20 ▸ ha12.symm, h20 ▸ ha23,
          hnot a₁ h10, hnot a₃ (h20 ▸ ha23.symm)⟩
      · exact ⟨a₁, a₂, u₀, ha12, Ne.symm h10, Ne.symm h20, hnot a₁ h10, hnot a₂ h20⟩

private lemma iso_pathGraph_or_exists_tree_lt_fin {n : ℕ} (hn : 1 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) ∨
      ∃ T' : SimpleGraph (Fin n), T'.IsTree ∧ distSpectralRadius T < distSpectralRadius T' := by
  classical
  by_cases hbranch : ∃ v : Fin n, T.IsBranchVertex v
  · right
    let r : Fin n := ⟨0, hn⟩
    let Bset : Finset (Fin n) := Finset.univ.filter fun v ↦ T.IsBranchVertex v
    obtain ⟨v₀, hv₀⟩ := hbranch
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image Bset (T.dist r)
      ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
    obtain ⟨u₁, u₂, u₃, hu12, hu31, hu32, hru₁, hru₂⟩ :=
      exists_two_non_parent_neighbors_and_third hT r w (Finset.mem_filter.mp hw_mem).2
    have hnb₁ : ∀ z : ↥((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₁).supp),
        ¬ T.IsBranchVertex z.1.1 := fun z hbz ↦
      (not_lt_of_ge (hw_max z.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz⟩)))
        (dist_lt_of_other_component hT r w u₁ hru₁ z)
    have hnb₂ : ∀ z : ↥((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₂).supp),
        ¬ T.IsBranchVertex z.1.1 := fun z hbz ↦
      (not_lt_of_ge (hw_max z.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz⟩)))
        (dist_lt_of_other_component hT r w u₂ hru₂ z)
    have hex := SimpleGraph.exists_iso_attachPendantPaths_of_two_path_components
      hT w hu12 hnb₁ hnb₂
    dsimp only at hex
    rcases hex with ⟨hp, hq, hTB, e₁, _⟩
    set C₁ := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₁
    set C₂ := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₂
    set p := Nat.card ↥(SimpleGraph.ConnectedComponent.supp C₁)
    set q := Nat.card ↥(SimpleGraph.ConnectedComponent.supp C₂)
    set B : Set (Fin n) := {v : Fin n | ∀ hv : v ≠ w,
      (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set (Fin n))) ∉ C₁.supp ∧
      (⟨v, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set (Fin n))) ∉ C₂.supp}
    have hu₃_B : u₃.1 ∈ B := fun hv ↦ by
      have hu₃_mem : (⟨u₃.1, Set.mem_compl_singleton_iff.mpr hv⟩ : ↥({w}ᶜ : Set (Fin n))) ∈
          (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w u₃).supp :=
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT w u₃).symm
      exact ⟨fun h1 ↦ (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w).injective.ne
          hu31 (hu₃_mem.symm.trans h1),
        fun h2 ↦ (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT w).injective.ne
          hu32 (hu₃_mem.symm.trans h2)⟩
    have : Nontrivial ↥B := ⟨⟨⟨u₃.1, hu₃_B⟩, ⟨w, fun h ↦ absurd rfl h⟩,
      fun h ↦ (T.ne_of_adj u₃.2).symm (congrArg Subtype.val h)⟩⟩
    have hcard₁ : Fintype.card (↥B ⊕ Fin p ⊕ Fin q) = n := by
      have hc := (Fintype.card_congr e₁.toEquiv).symm
      rwa [Fintype.card_fin] at hc
    have hcard₂ : Fintype.card (↥B ⊕ Fin 0 ⊕ Fin (p + q)) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard₁ ⊢; omega
    let σ : Fin n ≃ (↥B ⊕ Fin 0 ⊕ Fin (p + q)) := (Fintype.equivFinOfCardEq hcard₂).symm
    let G₂ := (T.induce B).attachPendantPaths ⟨w, fun h ↦ absurd rfl h⟩ 0 (p + q)
    let T' : SimpleGraph (Fin n) := G₂.comap σ
    let e₂ : T' ≃g G₂ := { toEquiv := σ, map_rel_iff' := Iff.rfl }
    exact ⟨T', e₂.isTree_iff.mpr (hTB.attachPendantPaths _ 0 (p + q)),
      distSpectralRadius_lt_of_iso_attachPendantPaths_zero hTB.connected _ hp hq e₁ e₂⟩
  · left
    push Not at hbranch
    have hdeg : ∀ v : Fin n, T.degree v ≤ 2 := fun v ↦ by
      have hnb := hbranch v; rw [SimpleGraph.isBranchVertex_iff_three_le_degree] at hnb; omega
    obtain ⟨φ⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
    let ψ : SimpleGraph.pathGraph (Fintype.card (Fin n)) ≃g SimpleGraph.pathGraph n :=
      { toEquiv := finCongr (Fintype.card_fin n)
        map_rel_iff' := by intro a b; simp [SimpleGraph.pathGraph_adj] }
    exact ⟨φ.trans ψ⟩

private lemma distSpectralRadius_le_and_lt_fin {n : ℕ} (hn : 1 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    distSpectralRadius T ≤ distSpectralRadius (SimpleGraph.pathGraph n) ∧
      (IsEmpty (T ≃g SimpleGraph.pathGraph n) →
        distSpectralRadius T < distSpectralRadius (SimpleGraph.pathGraph n)) := by
  classical
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun H : SimpleGraph (Fin n) ↦ H.Adj) fun _ _ ↦ SimpleGraph.ext
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun H ↦ H.IsTree
  have hpath_mem : SimpleGraph.pathGraph n ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.isTree_pathGraph.mpr (by omega)⟩
  obtain ⟨T_max, hT_max_mem, hT_max⟩ :=
    Finset.exists_max_image S distSpectralRadius ⟨_, hpath_mem⟩
  have hT_max_eq : distSpectralRadius T_max = distSpectralRadius (SimpleGraph.pathGraph n) := by
    rcases iso_pathGraph_or_exists_tree_lt_fin hn (Finset.mem_filter.mp hT_max_mem).2
      with ⟨⟨e⟩⟩ | ⟨T', hT', hlt⟩
    · exact Iso.distSpectralRadius_eq e
    · exact absurd hlt (not_lt_of_ge (hT_max T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)))
  have hle_all : ∀ H : SimpleGraph (Fin n), H.IsTree →
      distSpectralRadius H ≤ distSpectralRadius (SimpleGraph.pathGraph n) := fun H hH ↦
    hT_max_eq ▸ hT_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)
  refine ⟨hle_all T hT, fun hemp ↦ ?_⟩
  rcases iso_pathGraph_or_exists_tree_lt_fin hn hT with ⟨⟨e⟩⟩ | ⟨T', hT', hlt⟩
  · exact (hemp.false e).elim
  · exact hlt.trans_le (hle_all T' hT')

/-- **Ruzieh–Powers tree distance spectral radius upper bound**: among all trees on `n` vertices,
the path graph `pathGraph n` maximizes the distance spectral radius. -/
theorem distSpectralRadius_le_pathGraph_of_isTree [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    distSpectralRadius G ≤ distSpectralRadius (SimpleGraph.pathGraph (Fintype.card V)) := by
  have : Nonempty V := hG.connected.nonempty
  let e := Fintype.equivFin V
  let iso : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by intro a b; simp }
  rw [Iso.distSpectralRadius_eq iso]
  exact (distSpectralRadius_le_and_lt_fin Fintype.card_pos (iso.isTree_iff.mp hG)).1

/-- **Ruzieh–Powers strict tree distance spectral radius maximization**: every finite tree `G` not
isomorphic to `pathGraph (Fintype.card V)` has strictly smaller distance spectral radius than
`pathGraph (Fintype.card V)`. -/
theorem distSpectralRadius_lt_pathGraph_of_isTree_of_not_iso [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (hnot : IsEmpty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    distSpectralRadius G < distSpectralRadius (SimpleGraph.pathGraph (Fintype.card V)) := by
  have : Nonempty V := hG.connected.nonempty
  let e := Fintype.equivFin V
  let iso : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by intro a b; simp }
  rw [Iso.distSpectralRadius_eq iso]
  exact (distSpectralRadius_le_and_lt_fin Fintype.card_pos (iso.isTree_iff.mp hG)).2
    ⟨fun φ ↦ hnot.false (iso.trans φ)⟩

/-- Equality in the Ruzieh–Powers tree distance spectral radius bound holds if and only if `G` is
isomorphic to `pathGraph (Fintype.card V)`. -/
theorem distSpectralRadius_eq_pathGraph_iff_nonempty_iso [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    distSpectralRadius G = distSpectralRadius (SimpleGraph.pathGraph (Fintype.card V)) ↔
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ Iso.distSpectralRadius_eq e⟩
  by_contra hemp; rw [not_nonempty_iff] at hemp
  exact (distSpectralRadius_lt_pathGraph_of_isTree_of_not_iso hG hemp).ne heq

end RuziehPowersTreeMaximization

/-! ### 5. Lupas's Root Bounds -/

section LupasRootBounds

private lemma lupas_upper_aux {n : ℕ} {u : Fin n → ℝ} (hu : Antitone u)
    (hsum : ∑ i : Fin n, u i = 0) {k : Fin n} (hk : k.val + 1 < n) :
    u k ≤ 1 / (n : ℝ) * Real.sqrt ((((n : ℝ) - ((k.val : ℝ) + 1)) *
      ((n : ℝ) * ∑ i : Fin n, u i ^ 2)) / ((k.val : ℝ) + 1)) := by
  let Z : ℝ := (n : ℝ) * ∑ i : Fin n, u i ^ 2
  let j : ℝ := (k.val : ℝ) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : 0 < j := by dsimp only [j]; positivity
  have hnj_pos : 0 < (n : ℝ) - j := by
    have hk_real : (k.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hk
    dsimp only [j]; linarith
  have hZ_nn : 0 ≤ Z := mul_nonneg hn_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases le_or_gt (u k) 0 with huk0 | huk_pos
  · exact huk0.trans (by positivity)
  · let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ k
    let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ i ≤ k
    have hA_card : (A.card : ℝ) = j := by
      rw [show A = Finset.Iic k by ext i; simp [A], Fin.card_Iic]; dsimp only [j]; push_cast; rfl
    have hAB_card : A.card + B.card = n := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ i ≤ k)
      simpa only [A, B, Finset.card_univ, Fintype.card_fin] using hc
    have hB_card : (B.card : ℝ) = (n : ℝ) - j := by
      have hcast : (A.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hAB_card
      linarith
    let S₁ : ℝ := ∑ i ∈ A, u i
    let S₂ : ℝ := ∑ i ∈ B, u i
    have hS2_eq : S₂ = -S₁ := by
      have hS12 : S₁ + S₂ = 0 := by
        dsimp only [S₁, S₂, A, B]; rw [Finset.sum_filter_add_sum_filter_not, hsum]
      linarith
    have hS1_ge : j * u k ≤ S₁ := by
      simpa only [Finset.sum_const, nsmul_eq_mul, hA_card] using
        (Finset.sum_le_sum fun i (hi : i ∈ A) ↦ hu (Finset.mem_filter.mp hi).2)
    have hS1_sq : j ^ 2 * u k ^ 2 ≤ S₁ ^ 2 := by
      have hnn : 0 ≤ j * u k := by positivity
      nlinarith
    have hCS_A : S₁ ^ 2 / j ≤ ∑ i ∈ A, u i ^ 2 := by
      rw [div_le_iff₀ hj_pos, mul_comm]
      simpa only [hA_card] using (sq_sum_le_card_mul_sum_sq (s := A) (f := u))
    have hCS_B : S₁ ^ 2 / ((n : ℝ) - j) ≤ ∑ i ∈ B, u i ^ 2 := by
      have hsq12 : S₁ ^ 2 = S₂ ^ 2 := by rw [hS2_eq, neg_sq]
      rw [div_le_iff₀ hnj_pos, mul_comm, hsq12]
      simpa only [hB_card] using (sq_sum_le_card_mul_sum_sq (s := B) (f := u))
    have hsum_sq_split : (∑ i ∈ A, u i ^ 2) + (∑ i ∈ B, u i ^ 2) = ∑ i : Fin n, u i ^ 2 :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hcomb : S₁ ^ 2 * ((n : ℝ) / (j * ((n : ℝ) - j))) ≤ ∑ i : Fin n, u i ^ 2 := by
      have hfrac : S₁ ^ 2 * ((n : ℝ) / (j * ((n : ℝ) - j))) =
          S₁ ^ 2 / j + S₁ ^ 2 / ((n : ℝ) - j) := by field_simp [hj_pos.ne', hnj_pos.ne']; ring
      linarith
    have huk_sq_bound : u k ^ 2 * ((n : ℝ) * j / ((n : ℝ) - j)) ≤ ∑ i : Fin n, u i ^ 2 := by
      have hstep := mul_le_mul_of_nonneg_right hS1_sq
        (show 0 ≤ (n : ℝ) / (j * ((n : ℝ) - j)) by positivity)
      have hid : (j ^ 2 * u k ^ 2) * ((n : ℝ) / (j * ((n : ℝ) - j))) =
          u k ^ 2 * ((n : ℝ) * j / ((n : ℝ) - j)) := by field_simp [hj_pos.ne', hnj_pos.ne']
      linarith
    have huk_sq_le : u k ^ 2 ≤ (1 / (n : ℝ) * Real.sqrt ((((n : ℝ) - j) * Z) / j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp only [Z]
      rw [show (1 / (n : ℝ)) ^ 2 * ((((n : ℝ) - j) * ((n : ℝ) * ∑ i : Fin n, u i ^ 2)) / j) =
          (∑ i : Fin n, u i ^ 2) / ((n : ℝ) * j / ((n : ℝ) - j)) by
        field_simp [hn_pos.ne', hj_pos.ne', hnj_pos.ne']]
      exact (le_div_iff₀ (by positivity)).mpr huk_sq_bound
    have hrhs_nn : 0 ≤ 1 / (n : ℝ) * Real.sqrt ((((n : ℝ) - j) * Z) / j) := by positivity
    nlinarith [sq_le_sq.mp huk_sq_le, abs_of_pos huk_pos, abs_of_nonneg hrhs_nn]

private lemma lupas_first_lower_aux {n : ℕ} (hn : 2 < n) {u : Fin n → ℝ} (hu : Antitone u)
    (hsum : ∑ i : Fin n, u i = 0) :
    1 / (n : ℝ) * Real.sqrt (((n : ℝ) * ∑ i : Fin n, u i ^ 2) / ((n : ℝ) - 1)) ≤
      u ⟨0, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let Z : ℝ := (n : ℝ) * ∑ i : Fin n, u i ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hu0_ge : ∀ i : Fin n, u i ≤ u i0 := fun i ↦ hu (show (0 : ℕ) ≤ i.val from Nat.zero_le _)
  have hu0_nn : 0 ≤ u i0 := by
    have hle : (0 : ℝ) ≤ ∑ _ : Fin n, u i0 := by
      rw [← hsum]; exact Finset.sum_le_sum fun i _ ↦ hu0_ge i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    exact nonneg_of_mul_nonneg_right hle hn_pos
  have hterm_nn : ∀ i : Fin n, 0 ≤ (u i0 - u i) * (u i + ((n : ℝ) - 1) * u i0) := fun i ↦ by
    have herase : -u i = ∑ m ∈ Finset.univ.erase i, u m := by
      linarith [Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)]
    have hle_er : ∑ m ∈ Finset.univ.erase i, u m ≤ ((n : ℝ) - 1) * u i0 := by
      have h := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ.erase i) ↦ hu0_ge m
      rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    exact mul_nonneg (sub_nonneg.mpr (hu0_ge i)) (by linarith)
  have hsum_nn : 0 ≤ ∑ i : Fin n, (u i0 - u i) * (u i + ((n : ℝ) - 1) * u i0) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nn i
  have hsum_eval : (∑ i : Fin n, (u i0 - u i) * (u i + ((n : ℝ) - 1) * u i0)) =
      (n : ℝ) * ((n : ℝ) - 1) * u i0 ^ 2 - ∑ i : Fin n, u i ^ 2 := by
    have hexp : ∀ i : Fin n, (u i0 - u i) * (u i + ((n : ℝ) - 1) * u i0) =
        ((n : ℝ) - 1) * u i0 ^ 2 - (((n : ℝ) - 2) * u i0) * u i - u i ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum_eval] at hsum_nn
  have hZ_le : Z / ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 * u i0 ^ 2 := by
    rw [div_le_iff₀ hn1_pos]; dsimp only [Z]; nlinarith
  have hsq_le : (1 / (n : ℝ) * Real.sqrt (Z / ((n : ℝ) - 1))) ^ 2 ≤ u i0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hn_pos.le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hn1_pos.le),
      div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlhs_nn : 0 ≤ 1 / (n : ℝ) * Real.sqrt (Z / ((n : ℝ) - 1)) := by positivity
  nlinarith [sq_le_sq.mp hsq_le, abs_of_nonneg hlhs_nn, abs_of_nonneg hu0_nn]

/-- **Lupas's inequalities** (0-indexed tuple form): for `n > 2` and an antitone tuple
`x : Fin n → ℝ`, with mean `y = (∑ i, x i) / n` and `z = n * (∑ i, x i ^ 2) - (∑ i, x i) ^ 2`,
gives `0 ≤ z` together with sharp closed-interval bounds on `x 0`, `x (n - 1)`, and every
intermediate coordinate `x k` (`1 ≤ k ≤ n - 2`). -/
theorem lupas_root_bounds {n : ℕ} (hn : 2 < n) {x : Fin n → ℝ} (hx : Antitone x) :
    let y : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
    let z : ℝ := (n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2
    0 ≤ z ∧
      x ⟨0, by omega⟩ ∈ Set.Icc (y + 1 / (n : ℝ) * Real.sqrt (z / ((n : ℝ) - 1)))
        (y + 1 / (n : ℝ) * Real.sqrt (((n : ℝ) - 1) * z)) ∧
      x ⟨n - 1, by omega⟩ ∈ Set.Icc (y - 1 / (n : ℝ) * Real.sqrt (((n : ℝ) - 1) * z))
        (y - 1 / (n : ℝ) * Real.sqrt (z / ((n : ℝ) - 1))) ∧
      ∀ k : Fin n, 1 ≤ k.val → k.val ≤ n - 2 →
        x k ∈ Set.Icc
          (y - 1 / (n : ℝ) * Real.sqrt (((k.val : ℝ) * z) / ((n : ℝ) - (k.val : ℝ))))
          (y + 1 / (n : ℝ) * Real.sqrt
            ((((n : ℝ) - ((k.val : ℝ) + 1)) * z) / ((k.val : ℝ) + 1))) := by
  intro y z
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : Fin n → ℝ := fun i ↦ x i - y
  have hu_anti : Antitone u := fun a b hab ↦ sub_le_sub_right (hx hab) y
  have hu_sum : ∑ i : Fin n, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, y]; rw [mul_div_cancel₀ _ hn_ne, sub_self]
  have hu_z : (n : ℝ) * (∑ i : Fin n, u i ^ 2) = z := by
    have hpt : ∀ i : Fin n, u i ^ 2 = x i ^ 2 - 2 * y * x i + y ^ 2 := fun _ ↦ by
      dsimp only [u]; ring
    have hexp : (∑ i : Fin n, u i ^ 2) =
        (∑ i : Fin n, x i ^ 2) - 2 * y * (∑ i : Fin n, x i) + (n : ℝ) * y ^ 2 := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]; dsimp only [y, z]; field_simp [hn_ne]; ring
  have hz_nn : 0 ≤ z := by
    rw [← hu_z]; exact mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let v : Fin n → ℝ := fun i ↦ -u (Fin.rev i)
  have hv_anti : Antitone v := fun a b hab ↦ neg_le_neg (hu_anti (Fin.rev_le_rev.mpr hab))
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    dsimp only [v]; rw [Finset.sum_neg_distrib,
      Fintype.sum_equiv Fin.revPerm (fun i ↦ u (Fin.rev i)) u (fun _ ↦ rfl), hu_sum, neg_zero]
  have hv_z : (n : ℝ) * (∑ i : Fin n, v i ^ 2) = z := by
    have hsq : (∑ i : Fin n, v i ^ 2) = ∑ i : Fin n, u i ^ 2 := by
      dsimp only [v]; simp_rw [neg_sq]
      exact Fintype.sum_equiv Fin.revPerm (fun i ↦ u (Fin.rev i) ^ 2) (fun i ↦ u i ^ 2)
        (fun _ ↦ rfl)
    rw [hsq, hu_z]
  have hx0_lo : y + 1 / (n : ℝ) * Real.sqrt (z / ((n : ℝ) - 1)) ≤ x ⟨0, by omega⟩ := by
    have h := lupas_first_lower_aux hn hu_anti hu_sum; rw [hu_z] at h; dsimp only [u] at h; linarith
  have hx0_hi : x ⟨0, by omega⟩ ≤ y + 1 / (n : ℝ) * Real.sqrt (((n : ℝ) - 1) * z) := by
    have h := lupas_upper_aux hu_anti hu_sum (k := ⟨0, by omega⟩) (by dsimp; omega)
    rw [hu_z] at h; simp only [Nat.cast_zero, zero_add, div_one] at h; dsimp only [u] at h; linarith
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp
  have hxn_hi : x ⟨n - 1, by omega⟩ ≤ y - 1 / (n : ℝ) * Real.sqrt (z / ((n : ℝ) - 1)) := by
    have h := lupas_first_lower_aux hn hv_anti hv_sum
    rw [hv_z] at h; dsimp only [v] at h; rw [hrev0] at h; dsimp only [u] at h; linarith
  have hxn_lo : y - 1 / (n : ℝ) * Real.sqrt (((n : ℝ) - 1) * z) ≤ x ⟨n - 1, by omega⟩ := by
    have h := lupas_upper_aux hv_anti hv_sum (k := ⟨0, by omega⟩) (by dsimp; omega)
    rw [hv_z] at h; simp only [Nat.cast_zero, zero_add, div_one] at h
    dsimp only [v] at h; rw [hrev0] at h; dsimp only [u] at h; linarith
  refine ⟨hz_nn, ⟨hx0_lo, hx0_hi⟩, ⟨hxn_lo, hxn_hi⟩, fun k hk1 hk2 ↦ ⟨?_, ?_⟩⟩
  · have h := lupas_upper_aux hv_anti hv_sum (k := Fin.rev k) (by rw [Fin.val_rev]; omega)
    rw [hv_z] at h
    have hval : ((Fin.rev k).val : ℝ) + 1 = (n : ℝ) - (k.val : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub (by omega : k.val + 1 ≤ n), Nat.cast_add, Nat.cast_one]; ring
    rw [show (n : ℝ) - (((Fin.rev k).val : ℝ) + 1) = (k.val : ℝ) by linarith, hval,
      show v (Fin.rev k) = -(x k - y) by dsimp only [v, u]; rw [Fin.rev_rev]] at h
    linarith
  · have h := lupas_upper_aux hu_anti hu_sum (k := k) (by omega)
    rw [hu_z] at h; dsimp only [u] at h; linarith

/-- **Lupas's intermediate inequalities** (1-indexed `j ∈ Finset.Icc 2 (n - 1)` form matching the
source indexing `x_1 ≥ x_2 ≥ ⋯ ≥ x_n`): for `j ∈ {2, ..., n - 1}`,
`x ⟨j - 1, _⟩ ∈ [y - 1/n * √((j - 1) z / (n - j + 1)), y + 1/n * √((n - j) z / j)]`. -/
theorem lupas_root_bounds_Icc {n : ℕ} (hn : 2 < n) {x : Fin n → ℝ} (hx : Antitone x)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 (n - 1)) :
    let y : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
    let z : ℝ := (n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2
    x ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩ ∈ Set.Icc
      (y - 1 / (n : ℝ) * Real.sqrt ((((j : ℝ) - 1) * z) / ((n : ℝ) - (j : ℝ) + 1)))
      (y + 1 / (n : ℝ) * Real.sqrt ((((n : ℝ) - (j : ℝ)) * z) / (j : ℝ))) := by
  intro y z; have hj_bds := Finset.mem_Icc.mp hj
  let k : Fin n := ⟨j - 1, by omega⟩
  have hk := (lupas_root_bounds hn hx).2.2.2 k (by dsimp only [k]; omega) (by dsimp only [k]; omega)
  have h1 : (k.val : ℝ) = (j : ℝ) - 1 := by
    dsimp only [k]; rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  change x k ∈ Set.Icc _ _
  rwa [show (n : ℝ) - (k.val : ℝ) = (n : ℝ) - (j : ℝ) + 1 by linarith,
    show (k.val : ℝ) + 1 = (j : ℝ) by linarith, h1] at hk

/-- **Lupas's Lemma** (monic real-rooted polynomial form): if `P : Polynomial ℝ` is monic, splits
over `ℝ` (only real roots), and has degree `n = P.natDegree > 2`, then `P` factors as
`∏ i : Fin n, (X - C (x i))` for an antitone root tuple `x₁ ≥ x₂ ≥ ⋯ ≥ xₙ` satisfying all of
Lupas's root bounds. -/
theorem lupas_monic_splits_root_bounds {P : Polynomial ℝ} (hP : P.Monic) (hsplit : P.Splits)
    (hn : 2 < P.natDegree) :
    ∃ x : Fin P.natDegree → ℝ, Antitone x ∧
      P = (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (x i))) ∧
      P.roots = Multiset.ofList (List.ofFn x) ∧
      (let n : ℕ := P.natDegree
       let y : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
       let z : ℝ := (n : ℝ) * (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, x i) ^ 2
       0 ≤ z ∧
         x ⟨0, by omega⟩ ∈ Set.Icc (y + 1 / (n : ℝ) * Real.sqrt (z / ((n : ℝ) - 1)))
           (y + 1 / (n : ℝ) * Real.sqrt (((n : ℝ) - 1) * z)) ∧
         x ⟨n - 1, by omega⟩ ∈ Set.Icc (y - 1 / (n : ℝ) * Real.sqrt (((n : ℝ) - 1) * z))
           (y - 1 / (n : ℝ) * Real.sqrt (z / ((n : ℝ) - 1))) ∧
         ∀ (j : ℕ) (hj : j ∈ Finset.Icc 2 (n - 1)),
           x ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩ ∈ Set.Icc
             (y - 1 / (n : ℝ) * Real.sqrt ((((j : ℝ) - 1) * z) / ((n : ℝ) - (j : ℝ) + 1)))
             (y + 1 / (n : ℝ) * Real.sqrt ((((n : ℝ) - (j : ℝ)) * z) / (j : ℝ)))) := by
  let d : ℕ := P.natDegree
  let L : List ℝ := P.roots.sort (· ≤ ·)
  have hL_len : L.length = d := by simp [L, d, hsplit.natDegree_eq_card_roots]
  have hpair : L.Pairwise (· ≤ ·) := by simp [L]
  let x : Fin d → ℝ := fun i ↦ L[(Fin.rev i).val]'(by rw [hL_len]; exact (Fin.rev i).isLt)
  have hx_anti : Antitone x := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair (Fin.rev b).val (Fin.rev a).val
        (by rw [hL_len]; exact (Fin.rev b).isLt) (by rw [hL_len]; exact (Fin.rev a).isLt)
        (Fin.rev_lt_rev.mpr hlt)
  have hofFn : List.ofFn x = L.reverse :=
    List.ext_getElem (by simp [hL_len]) fun i hi1 hi2 ↦ by
      simp only [List.getElem_ofFn, List.getElem_reverse, hL_len, x]
      congr 1; rw [Fin.val_rev]; dsimp only; omega
  have hroots : P.roots = Multiset.ofList (List.ofFn x) := by simp [hofFn, L]
  have hP_eq : P = ∏ i : Fin d, (Polynomial.X - Polynomial.C (x i)) := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [hP.leadingCoeff, map_one, one_mul, hroots, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn]; rfl
  obtain ⟨hz, hb0, hbn, _⟩ := lupas_root_bounds hn hx_anti
  exact ⟨x, hx_anti, hP_eq, hroots, hz, hb0, hbn, fun j hj ↦ lupas_root_bounds_Icc hn hx_anti hj⟩
end LupasRootBounds
end Papers.arxiv_2309_11194
