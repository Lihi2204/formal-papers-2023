module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Emre Tuna, "Synchronization via impulsive deadbeat coupling", arXiv:2308.10237 (v1),
https://arxiv.org/abs/2308.10237. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.ODE.SemisimpleFlow
import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Directed Network Laplacians, Spanning-Tree Spectrum, and Block Triangularization

Spectral, combinatorial, and asymptotic theory of the directed network out-Laplacian $\Gamma$ from
S. Emre Tuna, *Synchronization via impulsive deadbeat coupling*, `arXiv:2308.10237v1`:

1. **Directed spanning tree predicate**: `HasDirectedSpanningTree` on
   `Matrix (Fin q) (Fin q) ℝ` as existence of a root vertex reachable along positive-weight arcs
   from every vertex, together with its loopless positive-weight walk characterization.
2. **Network Laplacian entry formulas**: diagonal and off-diagonal entry formulas for
   `Matrix.outLaplacian` matching `\eqref{eqn:lap}` and right annihilation of the all-ones vector.
3. **Connectivity spectral equivalence**: Gershgorin localization showing all nonzero eigenvalues of
   `γ.outLaplacian` have strictly positive real part for any nonnegative weight matrix `γ`
   (`re_pos_of_mem_roots_charpoly_outLaplacian`), and Tutte's directed Matrix-Tree bridge
   proving `HasDirectedSpanningTree γ` is equivalent to `0` having algebraic multiplicity `1` and
   all remaining `q - 1` eigenvalues having strictly positive real part
   (`hasDirectedSpanningTree_iff_simple_zero_and_pos_re`).
4. **Normalized left zero-eigenvector**: `laplacianLeftVec` defined via the normalized
   adjugate diagonal, satisfying `ℓᵀ Γ = 0`, `ℓᵀ 1 = 1`, uniqueness, and nonnegativity on connected
   directed network Laplacians.
5. **Second-smallest eigenvalue real part**: `secondSmallestLaplacianRe`
   (`\mathrm{Re}(\lambda_2)`), its strict positivity when `1 < q`, and its lower-bound property
   across all nonzero eigenvalues.
6. **Upper-triangular block decomposition and exponential consensus limit**: biorthogonal basis
   splitting `1 ℓᵀ + U Vᵀ = I` with `Vᵀ U = I`, `Vᵀ 1 = 0`, upper-triangular `Λ` satisfying
   `Vᵀ Γ = Λ Vᵀ`, `Γ U = U Λ`, `Vᵀ e^{-μ Γ} = e^{-μ Λ} Vᵀ`, and
   `\mathrm{Re}(\lambda_2) ≤ \mathrm{Re}(\Lambda_{r,r})`
   (`exists_laplacian_upperTriangular_decomp`,
   `exists_outLaplacian_upperTriangular_decomp`), together with continuous-time convergence
   `e^{-t Γ} → 1 ℓᵀ` as `t → ∞` (`tendsto_exp_neg_smul_laplacian`,
   `tendsto_exp_neg_smul_outLaplacian`) and concrete `Fin 2` and `Fin 3` benchmarks.

## Main declarations

- `HasDirectedSpanningTree`, `hasDirectedSpanningTree_def`,
  `hasDirectedSpanningTree_iff`, `hasDirectedSpanningTree_iff_ne_reflTransGen`,
  `hasDirectedSpanningTree_of_isStronglyConnected`.
- `outLaplacian_diag_of_diag_eq_zero`, `outLaplacian_eq_of_diag_eq_zero`,
  `outLaplacian_mulVec_one`.
- `re_pos_of_mem_roots_charpoly_outLaplacian`,
  `hasDirectedSpanningTree_iff_simple_zero_and_pos_re`.
- `laplacianLeftVec`, `laplacianLeftVec_def`, `laplacianLeftVec_apply`,
  `adjugate_apply_eq_diag_of_mulVec_one_eq_zero`, `trace_adjugate_ne_zero`,
  `vecMul_laplacianLeftVec`, `laplacianLeftVec_dotProduct_one`,
  `eq_laplacianLeftVec_of_vecMul_eq_zero`,
  `existsUnique_vecMul_eq_zero_and_dotProduct_one`,
  `vecMul_laplacianLeftVec_outLaplacian`,
  `laplacianLeftVec_outLaplacian_dotProduct_one`,
  `eq_laplacianLeftVec_outLaplacian_of_vecMul_eq_zero`,
  `existsUnique_vecMul_outLaplacian_eq_zero_and_dotProduct_one`,
  `laplacianLeftVec_outLaplacian_nonneg`.
- `secondSmallestLaplacianRe`, `secondSmallestLaplacianRe_def`,
  `secondSmallestLaplacianRe_pos`, `secondSmallestLaplacianRe_le_re_of_mem_roots`,
  `secondSmallestLaplacianRe_le_re_of_mem_spectrum`,
  `secondSmallestLaplacianRe_outLaplacian_pos`,
  `secondSmallestLaplacianRe_outLaplacian_le_re_of_mem_roots`,
  `secondSmallestLaplacianRe_outLaplacian_le_re_of_mem_spectrum`.
- `exists_laplacian_upperTriangular_decomp`,
  `exists_outLaplacian_upperTriangular_decomp`,
  `tendsto_exp_neg_smul_laplacian`, `tendsto_exp_neg_smul_outLaplacian`.
- `symmTwoWeight`, `symmTwoWeight_def`, `symmTwoWeight_apply`,
  `symmTwoWeight_properties`, `directedPathThreeWeight`,
  `directedPathThreeWeight_def`, `directedPathThreeWeight_apply`,
  `directedPathThreeWeight_properties`, `zeroFinTwo_not_hasDirectedSpanningTree`.

## Source correspondence

- `oblique.tex` (`arXiv:2308.10237v1`):
  - Section 2, `\eqref{eqn:lap}` (lines 159–168): `outLaplacian_diag_of_diag_eq_zero`,
    `Matrix.outLaplacian_apply_of_ne`, `outLaplacian_eq_of_diag_eq_zero`.
  - Section 2, Standing connectivity assumption & spectral equivalence (lines 171–175):
    `HasDirectedSpanningTree`, `re_pos_of_mem_roots_charpoly_outLaplacian`,
    `hasDirectedSpanningTree_iff_simple_zero_and_pos_re`.
  - Section 3, Eigenvalue ordering `\mathrm{Re}(\lambda_2)` and normalized left eigenvector `ℓ`
    with `e^{-\Gamma t} \to 1 \ell^\top` (lines 199–208): `laplacianLeftVec`,
    `vecMul_laplacianLeftVec`, `laplacianLeftVec_dotProduct_one`,
    `eq_laplacianLeftVec_of_vecMul_eq_zero`, `secondSmallestLaplacianRe`,
    `secondSmallestLaplacianRe_pos`, `secondSmallestLaplacianRe_le_re_of_mem_roots`,
    `tendsto_exp_neg_smul_laplacian`, `tendsto_exp_neg_smul_outLaplacian`.
  - Section 4, Proof of main theorem, upper-triangular block decomposition `[\mathbf{1}\ U]` and
    `[\ell\ V]^\top` with `V^\top e^{-\Gamma \mu} = e^{-\Lambda \mu} V^\top` (lines 494–534):
    `exists_laplacian_upperTriangular_decomp`,
    `exists_outLaplacian_upperTriangular_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_10237

/-! ### 1. Directed Spanning Tree Predicate -/

section DirectedSpanningTree

/-- A weight matrix `γ : Matrix (Fin q) (Fin q) ℝ` has a directed spanning tree (rooted
in-arborescence in `γ.supportDigraph`) if there exists a root vertex `r` reachable from every
vertex `i` along positive-weight directed arcs. -/
def HasDirectedSpanningTree {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∃ r : Fin q, ∀ i : Fin q, Relation.ReflTransGen γ.supportDigraph.Adj i r

/-- Definitional expansion of `HasDirectedSpanningTree`. -/
theorem hasDirectedSpanningTree_def {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ) :
    HasDirectedSpanningTree γ ↔
      ∃ r : Fin q, ∀ i : Fin q, Relation.ReflTransGen γ.supportDigraph.Adj i r :=
  Iff.rfl

@[simp, grind =]
theorem hasDirectedSpanningTree_iff {q : ℕ} {γ : Matrix (Fin q) (Fin q) ℝ} :
    HasDirectedSpanningTree γ ↔
      ∃ r : Fin q, ∀ i : Fin q, Relation.ReflTransGen γ.supportDigraph.Adj i r :=
  Iff.rfl

private lemma reflTransGen_supportDigraph_iff_ne {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ)
    (i r : Fin q) :
    Relation.ReflTransGen γ.supportDigraph.Adj i r ↔
      Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < γ x y) i r := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      by_cases hne : y = z
      · rwa [← hne]
      · exact ih.tail ⟨hne, (γ.supportDigraph_adj y z).mp hyz⟩
  · intro h
    induction h with
    | refl => exact .refl
    | @tail y z _ hyz ih => exact ih.tail ((γ.supportDigraph_adj y z).mpr hyz.2)

/-- `HasDirectedSpanningTree γ` is equivalent to reachability to a common root `r` along loopless
strictly positive arcs `x ≠ y ∧ 0 < γ x y`. -/
theorem hasDirectedSpanningTree_iff_ne_reflTransGen {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ) :
    HasDirectedSpanningTree γ ↔
      ∃ r : Fin q, ∀ i : Fin q, Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < γ x y) i r := by
  rw [hasDirectedSpanningTree_def]
  exact exists_congr fun r ↦ forall_congr' fun i ↦ reflTransGen_supportDigraph_iff_ne γ i r

/-- Every strongly connected weight matrix on a nonempty `Fin q` has a directed spanning tree. -/
theorem hasDirectedSpanningTree_of_isStronglyConnected {q : ℕ} [NeZero q]
    {γ : Matrix (Fin q) (Fin q) ℝ} (hconn : γ.IsStronglyConnected) :
    HasDirectedSpanningTree γ :=
  ⟨0, fun i ↦ γ.isStronglyConnected_iff.mp hconn i 0⟩

end DirectedSpanningTree

/-! ### 2. Network Out-Laplacian Entry Formulas -/

section EntryFormulas

/-- When `γ i i = 0`, the `i`-th diagonal entry of `γ.outLaplacian` equals the row sum
`∑ j, γ i j`. -/
theorem outLaplacian_diag_of_diag_eq_zero {q : ℕ} {γ : Matrix (Fin q) (Fin q) ℝ}
    (hdiag : ∀ i : Fin q, γ i i = 0) (i : Fin q) :
    γ.outLaplacian i i = ∑ j : Fin q, γ i j := by
  rw [outLaplacian_diag, outWeight_def, hdiag i, sub_zero]

/-- Entrywise formula for `γ.outLaplacian` when `∀ k, γ k k = 0`: diagonal entries equal
`∑ k, γ i k` and off-diagonal entries equal `-γ i j`. -/
theorem outLaplacian_eq_of_diag_eq_zero {q : ℕ} {γ : Matrix (Fin q) (Fin q) ℝ}
    (hdiag : ∀ k : Fin q, γ k k = 0) (i j : Fin q) :
    γ.outLaplacian i j = if i = j then ∑ k : Fin q, γ i k else -γ i j := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact outLaplacian_diag_of_diag_eq_zero hdiag i
  · simp only [hij, ↓reduceIte]
    exact outLaplacian_apply_of_ne γ hij

/-- The all-ones vector lies in the right kernel of `γ.outLaplacian`. -/
theorem outLaplacian_mulVec_one {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ) :
    γ.outLaplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
  γ.outLaplacian_mulVec_const 1

end EntryFormulas

/-! ### 3. Standing Connectivity Spectral Equivalence -/

section ConnectivitySpectrum

/-- Every nonzero complex root of the characteristic polynomial of `γ.outLaplacian` has strictly
positive real part whenever `γ` is a nonnegative weight matrix. -/
theorem re_pos_of_mem_roots_charpoly_outLaplacian {q : ℕ} {γ : Matrix (Fin q) (Fin q) ℝ}
    (hγ : γ.IsNonnegWeightMatrix) {z : ℂ}
    (hz : z ∈ (γ.outLaplacian.charpoly.map (algebraMap ℝ ℂ)).roots) (hne : z ≠ 0) :
    0 < z.re := by
  let Γℂ : Matrix (Fin q) (Fin q) ℂ := γ.outLaplacian.map (algebraMap ℝ ℂ)
  have hchar : Γℂ.charpoly = γ.outLaplacian.charpoly.map (algebraMap ℝ ℂ) :=
    γ.outLaplacian.charpoly_map (algebraMap ℝ ℂ)
  have hroot : Γℂ.charpoly.IsRoot z := by
    have hz' : z ∈ Γℂ.charpoly.roots := hchar.symm ▸ hz
    exact (Polynomial.mem_roots (Matrix.charpoly_monic Γℂ).ne_zero).mp hz'
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
  rw [Matrix.mem_gershgorinDisc_iff] at hi
  let d : ℝ := ∑ j ∈ Finset.univ.erase i, γ i j
  have hd_nonneg : 0 ≤ d :=
    Finset.sum_nonneg fun j _ ↦ γ.isNonnegWeightMatrix_iff.mp hγ i j
  have hdiag : Γℂ i i = (d : ℂ) := by
    change (γ.outLaplacian i i : ℂ) = (d : ℂ)
    congr 1
    rw [outLaplacian_diag, outWeight_def]
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ γ i j) (Finset.mem_univ i)
    dsimp [d]
    linarith
  have hoff : Γℂ.offDiagRowSum i = d := by
    rw [Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    change ‖(γ.outLaplacian i j : ℂ)‖ = γ i j
    rw [outLaplacian_apply_of_ne γ hij, Complex.ofReal_neg, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (γ.isNonnegWeightMatrix_iff.mp hγ i j)]
  rw [hdiag, hoff] at hi
  have hsq : ‖z - (d : ℂ)‖ ^ 2 ≤ d ^ 2 := by
    nlinarith [norm_nonneg (z - (d : ℂ))]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    ← sq] at hsq
  have hpos_nz : 0 < z.re ^ 2 + z.im ^ 2 := by
    simpa only [Complex.normSq_apply, ← sq] using Complex.normSq_pos.mpr hne
  nlinarith

private def completeLooplessDigraph (q : ℕ) :
    DirectedMultigraph (Fin q) {p : Fin q × Fin q // p.1 ≠ p.2} where
  src e := e.1.1
  tgt e := e.1.2

private def offDiagEdgeWeight {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ)
    (e : {p : Fin q × Fin q // p.1 ≠ p.2}) : ℝ :=
  γ e.1.1 e.1.2

private lemma outLaplacianMatrix_completeLooplessDigraph {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ) :
    (completeLooplessDigraph q).outLaplacianMatrix (offDiagEdgeWeight γ) = γ.outLaplacian := by
  let G := completeLooplessDigraph q
  let w := offDiagEdgeWeight γ
  ext u v
  rw [DirectedMultigraph.outLaplacianMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hfilt : (G.outEdges u).filter (fun e ↦ G.tgt e = u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he htgt
      exact e.2 (((G.mem_outEdges u e).mp he).trans htgt.symm)
    have hout : (∑ e ∈ G.outEdges u, w e) = ∑ j ∈ Finset.univ.erase u, γ u j := by
      refine (Finset.sum_bij
        (fun j hj ↦ (⟨(u, j), (Finset.mem_erase.mp hj).1.symm⟩ : {p : Fin q × Fin q // p.1 ≠ p.2}))
        (fun j hj ↦ (G.mem_outEdges u _).mpr rfl)
        (fun j₁ _ j₂ _ h ↦ by simpa using congrArg (fun e ↦ e.1.2) h)
        (fun e he ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      have hs : e.1.1 = u := (G.mem_outEdges u e).mp he
      refine ⟨e.1.2, Finset.mem_erase.mpr ⟨fun h ↦ e.2 (hs.trans h.symm), Finset.mem_univ _⟩, ?_⟩
      ext <;> simp [hs]
    simp only [↓reduceIte]
    rw [hfilt, Finset.sum_empty, sub_zero, hout, outLaplacian_diag, outWeight_def]
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ γ u j) (Finset.mem_univ u)]
  · simp only [huv, ↓reduceIte, zero_sub, outLaplacian_apply_of_ne γ huv]
    congr 1
    let e₀ : {p : Fin q × Fin q // p.1 ≠ p.2} := ⟨(u, v), huv⟩
    have hsingleton : (G.outEdges u).filter (fun e ↦ G.tgt e = v) = {e₀} := by
      ext e
      simp only [Finset.mem_filter, G.mem_outEdges, Finset.mem_singleton]
      refine ⟨fun ⟨hs, ht⟩ ↦ Subtype.ext (Prod.ext hs ht), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    rw [hsingleton, Finset.sum_singleton]
    rfl

private def reachesInSteps {α : Type*} (step : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, step x z ∧ reachesInSteps step n z y

private lemma exists_reachesInSteps_of_reflTransGen {α : Type*} {step : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen step x y) : ∃ n : ℕ, reachesInSteps step n x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, ⟨b, hab, hn⟩⟩

private lemma rootMultiplicity_zero_eq_one_iff_coeff_one_ne_zero {p : ℝ[X]} (hp0 : p ≠ 0)
    (hc0 : p.coeff 0 = 0) : p.rootMultiplicity 0 = 1 ↔ p.coeff 1 ≠ 0 := by
  have hge1 : 1 ≤ p.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hp0, C_0, sub_zero, pow_one, Polynomial.X_dvd_iff]
    exact hc0
  have hge2_iff : 2 ≤ p.rootMultiplicity 0 ↔ p.coeff 1 = 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hp0, C_0, sub_zero, Polynomial.X_pow_dvd_iff]
    refine ⟨fun h ↦ h 1 (by omega), fun hc1 d hd ↦ ?_⟩
    interval_cases d
    · exact hc0
    · exact hc1
  by_cases hc1 : p.coeff 1 = 0
  · have h2 : 2 ≤ p.rootMultiplicity 0 := hge2_iff.mpr hc1
    exact ⟨fun h1 ↦ by omega, fun hne ↦ absurd hc1 hne⟩
  · have hn2 : ¬ 2 ≤ p.rootMultiplicity 0 := mt hge2_iff.mp hc1
    exact ⟨fun _ ↦ hc1, fun _ ↦ by omega⟩

/-- **Standing connectivity spectral equivalence**: for a nonnegative `q × q` weight matrix `γ`
(`q > 0`), `HasDirectedSpanningTree γ` holds if and only if `0` is a simple root of
`γ.outLaplacian.charpoly` and all remaining roots over `ℂ` have strictly positive real part. -/
theorem hasDirectedSpanningTree_iff_simple_zero_and_pos_re {q : ℕ} [NeZero q]
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix) :
    HasDirectedSpanningTree γ ↔
      Polynomial.rootMultiplicity 0 γ.outLaplacian.charpoly = 1 ∧
        ∀ z ∈ (γ.outLaplacian.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 < z.re := by
  classical
  let G := completeLooplessDigraph q
  let w := offDiagEdgeWeight γ
  have hL : G.outLaplacianMatrix w = γ.outLaplacian := outLaplacianMatrix_completeLooplessDigraph γ
  have hne_fin : Nonempty (Fin q) := ⟨0⟩
  have hdet0 : γ.outLaplacian.det = 0 := by
    rw [← hL]
    exact G.det_outLaplacianMatrix_eq_zero w
  have hc0 : γ.outLaplacian.charpoly.coeff 0 = 0 := by
    have h := Matrix.det_eq_sign_charpoly_coeff γ.outLaplacian
    rw [hdet0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hp0 : γ.outLaplacian.charpoly ≠ 0 := (Matrix.charpoly_monic γ.outLaplacian).ne_zero
  have hmult_iff :
      Polynomial.rootMultiplicity 0 γ.outLaplacian.charpoly = 1 ↔
        ∑ r : Fin q, G.arborescenceWeightSum w r ≠ 0 := by
    rw [rootMultiplicity_zero_eq_one_iff_coeff_one_ne_zero hp0 hc0, ← hL,
      G.coeff_one_charpoly_outLaplacianMatrix w, mul_ne_zero_iff]
    exact and_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hw_nonneg : ∀ e : {p : Fin q × Fin q // p.1 ≠ p.2}, 0 ≤ w e :=
    fun e ↦ γ.isNonnegWeightMatrix_iff.mp hγ e.1.1 e.1.2
  have harb_nonneg : ∀ r : Fin q, 0 ≤ G.arborescenceWeightSum w r := fun r ↦ by
    rw [DirectedMultigraph.arborescenceWeightSum_def]
    exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun e _ ↦ hw_nonneg e
  have hsum_ne_iff :
      (∑ r : Fin q, G.arborescenceWeightSum w r ≠ 0) ↔
        ∃ (r : Fin q) (T : Finset {p : Fin q × Fin q // p.1 ≠ p.2}),
          G.IsInArborescence r T ∧ ∀ e ∈ T, 0 < w e := by
    rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ harb_nonneg r)]
    push Not
    simp only [Finset.mem_univ, true_and]
    refine exists_congr fun r ↦ ?_
    rw [DirectedMultigraph.arborescenceWeightSum_def, ne_eq,
      Finset.sum_eq_zero_iff_of_nonneg (fun T _ ↦ Finset.prod_nonneg fun e _ ↦ hw_nonneg e)]
    push Not
    refine ⟨fun ⟨T, hT, hprod⟩ ↦ ⟨T, (Finset.mem_filter.mp hT).2, fun e he ↦ ?_⟩,
      fun ⟨T, hT, hpos⟩ ↦ ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩,
        Finset.prod_ne_zero_iff.mpr fun e he ↦ (hpos e he).ne'⟩⟩
    have hne_e : w e ≠ 0 := (Finset.prod_ne_zero_iff.mp hprod) e he
    exact lt_of_le_of_ne (hw_nonneg e) hne_e.symm
  refine ⟨fun htree ↦ ⟨?_, fun z hz hzne ↦ re_pos_of_mem_roots_charpoly_outLaplacian hγ hz hzne⟩,
    fun ⟨hmult, _⟩ ↦ ?_⟩
  · rw [hmult_iff, hsum_ne_iff]
    obtain ⟨r, hr⟩ := (hasDirectedSpanningTree_iff_ne_reflTransGen γ).mp htree
    let step : Fin q → Fin q → Prop := fun x y ↦ x ≠ y ∧ 0 < γ x y
    have hex : ∀ i : Fin q, ∃ n : ℕ, reachesInSteps step n i r :=
      fun i ↦ exists_reachesInSteps_of_reflTransGen (hr i)
    let dist : Fin q → ℕ := fun i ↦ Nat.find (hex i)
    have hstep_choice : ∀ v : {v : Fin q // v ≠ r},
        ∃ u : Fin q, (v.1 ≠ u ∧ 0 < γ v.1 u) ∧ dist u < dist v.1 := fun v ↦ by
      have hd_ne : dist v.1 ≠ 0 := fun h0 ↦ by
        have hspec : reachesInSteps step (dist v.1) v.1 r := Nat.find_spec (hex v.1)
        rw [h0] at hspec
        exact v.2 hspec
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
      have hspec : reachesInSteps step (dist v.1) v.1 r := Nat.find_spec (hex v.1)
      rw [hm] at hspec
      obtain ⟨u, hvu, hur⟩ := hspec
      exact ⟨u, hvu, Nat.lt_of_le_of_lt (Nat.find_le hur) (by omega)⟩
    let φ : {v : Fin q // v ≠ r} → {p : Fin q × Fin q // p.1 ≠ p.2} :=
      fun v ↦ ⟨(v.1, Classical.choose (hstep_choice v)),
        (Classical.choose_spec (hstep_choice v)).1.1⟩
    have hφ_pos : ∀ v, 0 < w (φ v) :=
      fun v ↦ (Classical.choose_spec (hstep_choice v)).1.2
    have hφ_lt : ∀ v : {v : Fin q // v ≠ r}, dist (G.tgt (φ v)) < dist v.1 :=
      fun v ↦ (Classical.choose_spec (hstep_choice v)).2
    have hreach_φ : ∀ n : ℕ, ∀ x : Fin q, dist x = n →
        Relation.ReflTransGen (fun a b ↦ ∃ hv : a ≠ r, G.tgt (φ ⟨a, hv⟩) = b) x r := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x hdx
        by_cases hxr : x = r
        · subst hxr
          exact .refl
        · have hlt : dist (G.tgt (φ ⟨x, hxr⟩)) < n := hdx ▸ hφ_lt ⟨x, hxr⟩
          exact Relation.ReflTransGen.head ⟨hxr, rfl⟩ (ih _ hlt _ rfl)
    have hacyc : G.IsAcyclicChoice r φ :=
      DirectedMultigraph.isAcyclicChoice_def G r φ |>.mpr
        ⟨fun _ ↦ rfl, fun v ↦ hreach_φ (dist v.1) v.1 rfl⟩
    let T := ((G.inArborescenceEquivAcyclicChoice r).symm ⟨φ, hacyc⟩).1
    refine ⟨r, T, ((G.inArborescenceEquivAcyclicChoice r).symm ⟨φ, hacyc⟩).2, fun e he ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (G.mem_inArborescenceEquivAcyclicChoice_symm r ⟨φ, hacyc⟩ e).mp he
    exact hφ_pos v
  · obtain ⟨r, T, hT, hpos⟩ := hsum_ne_iff.mp (hmult_iff.mp hmult)
    refine ⟨r, fun i ↦ ?_⟩
    have hreach : G.ReachesIn T i r := (G.isInArborescence_def r T).mp hT |>.2.2 i
    clear hT
    rw [G.reachesIn_def] at hreach
    induction hreach with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      obtain ⟨e, he, hs, ht⟩ := hyz
      exact ih.tail (hs ▸ ht ▸ (γ.supportDigraph_adj _ _).mpr (hpos e he))

end ConnectivitySpectrum

/-! ### 4. Normalized Left Zero-Eigenvector -/

section LeftEigenvector

/-- The normalized left zero-eigenvector `ℓ` of a matrix `Γ : Matrix (Fin q) (Fin q) ℝ`, defined by
`ℓ j = (Γ.adjugate.trace)⁻¹ * Γ.adjugate j j`. -/
noncomputable def laplacianLeftVec {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) : Fin q → ℝ :=
  fun j ↦ (Γ.adjugate.trace)⁻¹ * Γ.adjugate j j

/-- Definitional expansion of `laplacianLeftVec`. -/
theorem laplacianLeftVec_def {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) :
    (laplacianLeftVec Γ) = fun j ↦ (Γ.adjugate.trace)⁻¹ * Γ.adjugate j j :=
  rfl

@[simp, grind =]
theorem laplacianLeftVec_apply {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) (j : Fin q) :
    (laplacianLeftVec Γ) j = (Γ.adjugate.trace)⁻¹ * Γ.adjugate j j :=
  rfl

/-- Every column of `Γ.adjugate` is constant (equal to its diagonal entry) whenever every row of `Γ`
sums to `0` (`Γ *ᵥ (fun _ ↦ 1) = 0`). -/
theorem adjugate_apply_eq_diag_of_mulVec_one_eq_zero {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (i j : Fin q) :
    Γ.adjugate i j = Γ.adjugate j j := by
  let N := Γ.updateRow j (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hrow0 : ∀ k : Fin q, ∑ l : Fin q, N k l = 0 := fun k ↦ by
    by_cases hk : k = j
    · subst hk
      simp [N, Matrix.updateRow_self, Finset.sum_sub_distrib, Pi.single_apply]
    · simp only [N, Matrix.updateRow_ne hk]
      simpa [Matrix.mulVec, dotProduct] using congrFun hone k
  have hdet := Matrix.det_updateCol_sum N j (fun _ ↦ (1 : ℝ))
  have hzero : N.updateCol j (fun k ↦ ∑ l : Fin q, (1 : ℝ) • N k l) = N.updateCol j 0 := by
    ext k l
    by_cases hl : l = j
    · subst hl
      simp only [Matrix.updateCol_self, Pi.zero_apply, one_smul]
      exact hrow0 k
    · simp [hl]
  rw [hzero, Matrix.det_eq_zero_of_column_eq_zero j (fun _ ↦ by simp)] at hdet
  have hN0 : N.det = 0 := by simpa using hdet.symm
  have hadd := Matrix.det_updateRow_add Γ j (Pi.single i (1 : ℝ) - Pi.single j 1) (Pi.single j 1)
  rw [sub_add_cancel, hN0, zero_add] at hadd
  rw [Matrix.adjugate_apply, hadd, ← Matrix.adjugate_apply]

private lemma charpoly_coeff_one_eq_sign_mul_trace_adjugate {q : ℕ} [NeZero q]
    (Γ : Matrix (Fin q) (Fin q) ℝ) :
    Γ.charpoly.coeff 1 = (-1 : ℝ) ^ (q - 1) * Γ.adjugate.trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have h1 : (1 : ℕ) = Fintype.card (Fin (m + 1)) - m := by simp
  conv_lhs => rw [h1]
  rw [Matrix.charpoly_coeff_eq_sum_minors Γ m (by simp)]
  congr 1
  rw [Matrix.trace]
  refine (Finset.sum_bij (fun r _ ↦ Finset.univ.erase r)
    (fun r _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
    (fun r₁ _ r₂ _ heq ↦ by
      by_contra hne
      have hr1 : r₁ ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← heq] at hr1
      exact (Finset.mem_erase.mp hr1).1 rfl)
    (fun s hs ↦ by
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
      have hcomp : (Finset.univ \ s).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcomp
      refine ⟨r, Finset.mem_univ _, ?_⟩
      ext v
      have hv_mem : v ∈ Finset.univ \ s ↔ v = r := by rw [hr, Finset.mem_singleton]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff, true_and] at *
      tauto)
    (fun r _ ↦ ?_)).symm
  let e : Fin m ≃ Finset.univ.erase r :=
    Equiv.ofBijective
      (fun k ↦ ⟨r.succAbove k, Finset.mem_erase.mpr ⟨Fin.succAbove_ne r k, Finset.mem_univ _⟩⟩)
      ⟨fun k₁ k₂ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hv).1
        exact ⟨k, Subtype.ext hk⟩⟩
  have hsub :
      Γ.submatrix r.succAbove r.succAbove =
        (Γ.submatrix (Subtype.val : Finset.univ.erase r → Fin (m + 1))
          (Subtype.val : Finset.univ.erase r → Fin (m + 1))).submatrix e e := by
    ext i j; rfl
  have hadj := Matrix.adjugate_fin_succ_eq_det_submatrix Γ r r
  have hsign : (-1 : ℝ) ^ ((r : ℕ) + (r : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul] at hadj
  rw [Matrix.diag_apply, hadj, hsub, Matrix.det_submatrix_equiv_self e]

/-- When `0` is a simple root of `Γ.charpoly` (`q > 0`), `Γ.adjugate.trace ≠ 0`. -/
theorem trace_adjugate_ne_zero {q : ℕ} [NeZero q] {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1) :
    Γ.adjugate.trace ≠ 0 := by
  have hp0 : Γ.charpoly ≠ 0 := (Matrix.charpoly_monic Γ).ne_zero
  have hge1 : 1 ≤ Polynomial.rootMultiplicity 0 Γ.charpoly := hmult.ge
  have hc0 : Γ.charpoly.coeff 0 = 0 := by
    rwa [Polynomial.le_rootMultiplicity_iff hp0, C_0, sub_zero, pow_one, Polynomial.X_dvd_iff]
      at hge1
  have hc1 : Γ.charpoly.coeff 1 ≠ 0 :=
    (rootMultiplicity_zero_eq_one_iff_coeff_one_ne_zero hp0 hc0).mp hmult
  rw [charpoly_coeff_one_eq_sign_mul_trace_adjugate] at hc1
  exact right_ne_zero_of_mul hc1

/-- `(laplacianLeftVec Γ)` lies in the left kernel of `Γ` whenever `Γ *ᵥ (fun _ ↦ 1) = 0`. -/
theorem vecMul_laplacianLeftVec {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    (laplacianLeftVec Γ) ᵥ* Γ = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · ext k
    exact Fin.elim0 k
  · have : NeZero q := ⟨hq_pos.ne'⟩
    have h1_ne : (fun _ : Fin q ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hdet0 : Γ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h1_ne, hone⟩
    have hadj_mul : Γ.adjugate * Γ = 0 := by rw [Matrix.adjugate_mul, hdet0, zero_smul]
    ext k
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hrow := congrFun (congrFun hadj_mul 0) k
    rw [Matrix.mul_apply, Matrix.zero_apply] at hrow
    have hsum : (∑ i : Fin q, Γ.adjugate i i * Γ i k) = 0 := by
      rw [← hrow]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [adjugate_apply_eq_diag_of_mulVec_one_eq_zero hone 0 i]
    calc
      ∑ i : Fin q, (laplacianLeftVec Γ) i * Γ i k
          = (Γ.adjugate.trace)⁻¹ * ∑ i : Fin q, Γ.adjugate i i * Γ i k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
      _ = 0 := by rw [hsum, mul_zero]

/-- `(laplacianLeftVec Γ)` has unit inner product with the all-ones vector whenever `0` is a simple
root of `Γ.charpoly` (`q > 0`). -/
theorem laplacianLeftVec_dotProduct_one {q : ℕ} [NeZero q] {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1) :
    (laplacianLeftVec Γ) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
  have htr : Γ.adjugate.trace ≠ 0 := trace_adjugate_ne_zero hmult
  rw [dotProduct]
  simp only [laplacianLeftVec_apply, mul_one, ← Finset.mul_sum]
  change (Γ.adjugate.trace)⁻¹ * Γ.adjugate.trace = 1
  exact inv_mul_cancel₀ htr

private lemma eq_smul_of_mem_ker_toLin'_of_rootMultiplicity_one {q : ℕ}
    {M : Matrix (Fin q) (Fin q) ℝ} (hmult : Polynomial.rootMultiplicity 0 M.charpoly = 1)
    {u₀ : Fin q → ℝ} (hu₀_ne : u₀ ≠ 0) (hu₀_ker : M *ᵥ u₀ = 0) {v : Fin q → ℝ}
    (hv_ker : M *ᵥ v = 0) : ∃ c : ℝ, v = c • u₀ := by
  have hle : Submodule.span ℝ {u₀} ≤ LinearMap.ker (Matrix.toLin' M) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hu₀_ker
  have hfin_le : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le (Matrix.toLin' M) 0
    rwa [Module.End.eigenspace_zero, Matrix.charpoly_toLin', hmult] at h
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {u₀}) = 1 := finrank_span_singleton hu₀_ne
  have heq : Submodule.span ℝ {u₀} = LinearMap.ker (Matrix.toLin' M) :=
    Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
  have hv_mem : v ∈ Submodule.span ℝ {u₀} := by
    rw [heq, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hv_ker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  exact ⟨c, hc.symm⟩

/-- **Uniqueness of the normalized left zero-eigenvector**: if `Γ *ᵥ 1 = 0`, `0` is a simple root
of `Γ.charpoly`, `w ᵥ* Γ = 0`, and `w ⬝ᵥ 1 = 1`, then `w = (laplacianLeftVec Γ)`. -/
theorem eq_laplacianLeftVec_of_vecMul_eq_zero {q : ℕ} [NeZero q] {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    {w : Fin q → ℝ} (hw : w ᵥ* Γ = 0) (hdot : w ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1) :
    w = (laplacianLeftVec Γ) := by
  have hmultT : Polynomial.rootMultiplicity 0 Γᵀ.charpoly = 1 := by
    rwa [Matrix.charpoly_transpose]
  have hℓ_dot : (laplacianLeftVec Γ) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 :=
    laplacianLeftVec_dotProduct_one hmult
  have hℓ_ne : (laplacianLeftVec Γ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dotProduct] at hℓ_dot
    exact zero_ne_one hℓ_dot
  have hℓ_ker : Γᵀ *ᵥ (laplacianLeftVec Γ) = 0 := by
    rw [Matrix.mulVec_transpose]
    exact vecMul_laplacianLeftVec hone
  have hw_ker : Γᵀ *ᵥ w = 0 := by
    rwa [Matrix.mulVec_transpose]
  obtain ⟨c, rfl⟩ := eq_smul_of_mem_ker_toLin'_of_rootMultiplicity_one hmultT hℓ_ne hℓ_ker hw_ker
  rw [smul_dotProduct, hℓ_dot, smul_eq_mul, mul_one] at hdot
  rw [hdot, one_smul]

/-- Existence and uniqueness of the normalized left zero-eigenvector `w` satisfying `w ᵥ* Γ = 0`
and `w ⬝ᵥ 1 = 1`. -/
theorem existsUnique_vecMul_eq_zero_and_dotProduct_one {q : ℕ} [NeZero q]
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1) :
    ∃! w : Fin q → ℝ, w ᵥ* Γ = 0 ∧ w ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 :=
  ⟨(laplacianLeftVec Γ), ⟨vecMul_laplacianLeftVec hone, laplacianLeftVec_dotProduct_one hmult⟩,
    fun _ ⟨hw, hdot⟩ ↦ eq_laplacianLeftVec_of_vecMul_eq_zero hone hmult hw hdot⟩

/-- `(laplacianLeftVec γ.outLaplacian)` annihilates `γ.outLaplacian` on the left. -/
theorem vecMul_laplacianLeftVec_outLaplacian {q : ℕ} (γ : Matrix (Fin q) (Fin q) ℝ) :
    (laplacianLeftVec γ.outLaplacian) ᵥ* γ.outLaplacian = 0 :=
  vecMul_laplacianLeftVec (outLaplacian_mulVec_one γ)

/-- For a nonnegative weight matrix `γ` with a directed spanning tree (`q > 0`), the normalized
left zero-eigenvector `(laplacianLeftVec γ.outLaplacian)` sums to `1`. -/
theorem laplacianLeftVec_outLaplacian_dotProduct_one {q : ℕ} [NeZero q]
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix)
    (htree : HasDirectedSpanningTree γ) :
    (laplacianLeftVec γ.outLaplacian) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 :=
  laplacianLeftVec_dotProduct_one
    ((hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree).1

/-- Uniqueness of the normalized left zero-eigenvector of `γ.outLaplacian` for a nonnegative weight
matrix `γ` with a directed spanning tree. -/
theorem eq_laplacianLeftVec_outLaplacian_of_vecMul_eq_zero {q : ℕ} [NeZero q]
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix)
    (htree : HasDirectedSpanningTree γ) {w : Fin q → ℝ}
    (hw : w ᵥ* γ.outLaplacian = 0) (hdot : w ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1) :
    w = (laplacianLeftVec γ.outLaplacian) :=
  eq_laplacianLeftVec_of_vecMul_eq_zero (outLaplacian_mulVec_one γ)
    ((hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree).1 hw hdot

/-- Existence and uniqueness of `w` with `w ᵥ* γ.outLaplacian = 0` and `w ⬝ᵥ 1 = 1` for a
nonnegative weight matrix `γ` with a directed spanning tree. -/
theorem existsUnique_vecMul_outLaplacian_eq_zero_and_dotProduct_one {q : ℕ} [NeZero q]
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix)
    (htree : HasDirectedSpanningTree γ) :
    ∃! w : Fin q → ℝ, w ᵥ* γ.outLaplacian = 0 ∧ w ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 :=
  existsUnique_vecMul_eq_zero_and_dotProduct_one (outLaplacian_mulVec_one γ)
    ((hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree).1

/-- Every entry of `(laplacianLeftVec γ.outLaplacian)` is nonnegative when `γ` is a nonnegative
weight matrix. -/
theorem laplacianLeftVec_outLaplacian_nonneg {q : ℕ} {γ : Matrix (Fin q) (Fin q) ℝ}
    (hγ : γ.IsNonnegWeightMatrix) (i : Fin q) :
    0 ≤ (laplacianLeftVec γ.outLaplacian) i := by
  let G := completeLooplessDigraph q
  let w := offDiagEdgeWeight γ
  have hL : G.outLaplacianMatrix w = γ.outLaplacian := outLaplacianMatrix_completeLooplessDigraph γ
  have hadj_nonneg : ∀ j : Fin q, 0 ≤ γ.outLaplacian.adjugate j j := fun j ↦ by
    rw [← hL, G.adjugate_outLaplacianMatrix w j j, DirectedMultigraph.arborescenceWeightSum_def]
    exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun e _ ↦
      γ.isNonnegWeightMatrix_iff.mp hγ e.1.1 e.1.2
  have htr_nonneg : 0 ≤ γ.outLaplacian.adjugate.trace :=
    Finset.sum_nonneg fun j _ ↦ hadj_nonneg j
  rw [laplacianLeftVec_apply]
  exact mul_nonneg (inv_nonneg.mpr htr_nonneg) (hadj_nonneg i)

end LeftEigenvector

/-! ### 5. Second-Smallest Eigenvalue Real Part -/

section SecondSmallestEigenvalue

/-- The second-smallest real part `\mathrm{Re}(\lambda_2)` among all `q` complex roots (counted with
multiplicity) of `Γ.charpoly`, defaulting to `0` when `q ≤ 1`. -/
noncomputable def secondSmallestLaplacianRe {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  (((Γ.charpoly.map (algebraMap ℝ ℂ)).roots.map Complex.re).sort (· ≤ ·)).getD 1 0

/-- Definitional expansion of `secondSmallestLaplacianRe`. -/
theorem secondSmallestLaplacianRe_def {q : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) :
    (secondSmallestLaplacianRe Γ) =
      (((Γ.charpoly.map (algebraMap ℝ ℂ)).roots.map Complex.re).sort (· ≤ ·)).getD 1 0 :=
  rfl

private lemma sort_roots_re_cons_erase_zero {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hq : 1 < q)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hnonneg : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 ≤ z.re) :
    ∃ (b : ℝ) (tail : List ℝ),
      (((Γ.charpoly.map (algebraMap ℝ ℂ)).roots.map Complex.re).sort (· ≤ ·)) = 0 :: b :: tail ∧
        b ∈ ((Γ.charpoly.map (algebraMap ℝ ℂ)).roots.erase 0).map Complex.re ∧
        ∀ x ∈ ((Γ.charpoly.map (algebraMap ℝ ℂ)).roots.erase 0).map Complex.re, b ≤ x := by
  let pℂ : ℂ[X] := Γ.charpoly.map (algebraMap ℝ ℂ)
  have hcard_roots : Multiset.card pℂ.roots = q := by
    rw [(IsAlgClosed.splits pℂ).natDegree_eq_card_roots.symm,
      Γ.charpoly.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcount0 : Multiset.count 0 pℂ.roots = 1 := by
    rw [Polynomial.count_roots]
    change pℂ.rootMultiplicity (algebraMap ℝ ℂ 0) = 1
    rwa [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective 0]
  have h0_mem : (0 : ℂ) ∈ pℂ.roots := Multiset.count_pos.mp (by omega)
  let M : Multiset ℂ := pℂ.roots.erase 0
  have hroots_eq : pℂ.roots = 0 ::ₘ M := (Multiset.cons_erase h0_mem).symm
  have hM_ne_zero : ∀ z ∈ M, z ≠ 0 := fun z hz h0 ↦ by
    subst h0
    have hc : Multiset.count 0 M = 0 := by
      dsimp [M]
      rw [Multiset.count_erase_self, hcount0]
    exact absurd hz (Multiset.count_eq_zero.mp hc)
  have hM_nonneg : ∀ x ∈ M.map Complex.re, 0 ≤ x := by
    intro x hx
    obtain ⟨z, hzM, rfl⟩ := Multiset.mem_map.mp hx
    exact hnonneg z (Multiset.mem_of_mem_erase hzM) (hM_ne_zero z hzM)
  have hsort0 : (pℂ.roots.map Complex.re).sort (· ≤ ·) =
      0 :: (M.map Complex.re).sort (· ≤ ·) := by
    rw [hroots_eq, Multiset.map_cons, Complex.zero_re]
    exact Multiset.sort_cons 0 (M.map Complex.re) (· ≤ ·) hM_nonneg
  let L' : List ℝ := (M.map Complex.re).sort (· ≤ ·)
  have hL'_len : L'.length + 1 = q := by
    have hlen : ((pℂ.roots.map Complex.re).sort (· ≤ ·)).length = q := by
      rw [Multiset.length_sort, Multiset.card_map, hcard_roots]
    rw [hsort0, List.length_cons] at hlen
    exact hlen
  have hL'_pw : L'.Pairwise (· ≤ ·) := Multiset.pairwise_sort (M.map Complex.re) (· ≤ ·)
  rcases hL' : L' with _ | ⟨b, tail⟩
  · simp [hL'] at hL'_len; omega
  · rw [hL', List.pairwise_cons] at hL'_pw
    have hb_in : b ∈ M.map Complex.re := by
      rw [← Multiset.mem_sort (· ≤ ·)]
      change b ∈ L'
      rw [hL']
      exact List.mem_cons_self
    refine ⟨b, tail, ?_, hb_in, fun x hx ↦ ?_⟩
    · rw [hsort0]
      exact congrArg (0 :: ·) hL'
    · have hx_in : x ∈ L' := (Multiset.mem_sort (· ≤ ·)).mpr hx
      rw [hL'] at hx_in
      rcases List.mem_cons.mp hx_in with rfl | hxt
      · exact le_rfl
      · exact hL'_pw.1 x hxt

/-- When `1 < q`, `0` is a simple root of `Γ.charpoly`, and every nonzero root over `ℂ` has strictly
positive real part, `0 < (secondSmallestLaplacianRe Γ)`. -/
theorem secondSmallestLaplacianRe_pos {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hq : 1 < q)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 < z.re) :
    0 < (secondSmallestLaplacianRe Γ) := by
  obtain ⟨b, tail, hsort, hb_mem, _⟩ := sort_roots_re_cons_erase_zero hq hmult
    (fun z hz hne ↦ (hpos z hz hne).le)
  rw [secondSmallestLaplacianRe_def, hsort]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hb_mem
  have hcount0 : Multiset.count 0 (Γ.charpoly.map (algebraMap ℝ ℂ)).roots = 1 := by
    rw [Polynomial.count_roots]
    change (Γ.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity (algebraMap ℝ ℂ 0) = 1
    rwa [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective 0]
  have hzne : z ≠ 0 := fun h0 ↦ by
    subst h0
    have hc : Multiset.count 0 ((Γ.charpoly.map (algebraMap ℝ ℂ)).roots.erase 0) = 0 := by
      rw [Multiset.count_erase_self, hcount0]
    exact absurd hz (Multiset.count_eq_zero.mp hc)
  exact hpos z (Multiset.mem_of_mem_erase hz) hzne

/-- When `1 < q`, `0` is a simple root of `Γ.charpoly`, and every nonzero root over `ℂ` has
nonnegative real part, `(secondSmallestLaplacianRe Γ) ≤ z.re` for every nonzero root `z` of
`Γ.charpoly.map (algebraMap ℝ ℂ)`. -/
theorem secondSmallestLaplacianRe_le_re_of_mem_roots {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hq : 1 < q) (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ w ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, w ≠ 0 → 0 < w.re) {z : ℂ}
    (hz : z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots) (hzne : z ≠ 0) :
    (secondSmallestLaplacianRe Γ) ≤ z.re := by
  obtain ⟨b, tail, hsort, _, hle⟩ := sort_roots_re_cons_erase_zero hq hmult
    (fun w hw hne ↦ (hpos w hw hne).le)
  rw [secondSmallestLaplacianRe_def, hsort]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  have hz_erase : z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots.erase 0 :=
    (Multiset.mem_erase_of_ne hzne).mpr hz
  exact hle z.re (Multiset.mem_map_of_mem Complex.re hz_erase)

/-- Spectrum form of `secondSmallestLaplacianRe_le_re_of_mem_roots`: for every nonzero
`z ∈ spectrum ℂ (Γ.map (algebraMap ℝ ℂ))`, `(secondSmallestLaplacianRe Γ) ≤ z.re`. -/
theorem secondSmallestLaplacianRe_le_re_of_mem_spectrum {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hq : 1 < q) (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ w ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, w ≠ 0 → 0 < w.re) {z : ℂ}
    (hz : z ∈ spectrum ℂ (Γ.map (algebraMap ℝ ℂ))) (hzne : z ≠ 0) :
    (secondSmallestLaplacianRe Γ) ≤ z.re := by
  have hroot := (Γ.map (algebraMap ℝ ℂ)).mem_spectrum_iff_isRoot_charpoly.mp hz
  have hmem : z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots := by
    rw [← Γ.charpoly_map (algebraMap ℝ ℂ)]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot
  exact secondSmallestLaplacianRe_le_re_of_mem_roots hq hmult hpos hmem hzne

/-- For `1 < q` and a nonnegative weight matrix `γ` with a directed spanning tree,
`0 < (secondSmallestLaplacianRe γ.outLaplacian)`. -/
theorem secondSmallestLaplacianRe_outLaplacian_pos {q : ℕ} (hq : 1 < q)
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix)
    (htree : HasDirectedSpanningTree γ) :
    0 < (secondSmallestLaplacianRe γ.outLaplacian) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hmult, hpos⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree
  exact secondSmallestLaplacianRe_pos hq hmult hpos

/-- For `1 < q` and a nonnegative weight matrix `γ` with a directed spanning tree, every nonzero
complex root `z` of `γ.outLaplacian.charpoly` satisfies
`(secondSmallestLaplacianRe γ.outLaplacian) ≤ z.re`. -/
theorem secondSmallestLaplacianRe_outLaplacian_le_re_of_mem_roots {q : ℕ} (hq : 1 < q)
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix)
    (htree : HasDirectedSpanningTree γ) {z : ℂ}
    (hz : z ∈ (γ.outLaplacian.charpoly.map (algebraMap ℝ ℂ)).roots) (hzne : z ≠ 0) :
    (secondSmallestLaplacianRe γ.outLaplacian) ≤ z.re := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hmult, hpos⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree
  exact secondSmallestLaplacianRe_le_re_of_mem_roots hq hmult hpos hz hzne

/-- Spectrum form of `secondSmallestLaplacianRe_outLaplacian_le_re_of_mem_roots`. -/
theorem secondSmallestLaplacianRe_outLaplacian_le_re_of_mem_spectrum {q : ℕ} (hq : 1 < q)
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix)
    (htree : HasDirectedSpanningTree γ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (γ.outLaplacian.map (algebraMap ℝ ℂ))) (hzne : z ≠ 0) :
    (secondSmallestLaplacianRe γ.outLaplacian) ≤ z.re := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hmult, hpos⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree
  exact secondSmallestLaplacianRe_le_re_of_mem_spectrum hq hmult hpos hz hzne

end SecondSmallestEigenvalue

/-! ### 6. Block-Triangular Decomposition and Exponential Consensus Limit -/

section BlockDecompAndExponential

open scoped Matrix.Norms.L2Operator

private lemma mul_exp_eq_exp_mul_of_intertwine {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L : Matrix m n ℂ} {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hinter : L * A = B * L) :
    L * NormedSpace.exp A = NormedSpace.exp B * L := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  have hpow : ∀ k : ℕ, L * A ^ k = B ^ k * L := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hinter, ← Matrix.mul_assoc,
        ← pow_succ]
  let mulL : Matrix n n ℂ →+ Matrix m n ℂ :=
    { toFun := fun X ↦ L * X
      map_zero' := Matrix.mul_zero L
      map_add' := Matrix.mul_add L }
  let mulR : Matrix m m ℂ →+ Matrix m n ℂ :=
    { toFun := fun Y ↦ Y * L
      map_zero' := Matrix.zero_mul L
      map_add' := fun X Y ↦ Matrix.add_mul X Y L }
  have hcontL : Continuous mulL := continuous_const.matrix_mul continuous_id
  have hcontR : Continuous mulR := continuous_id.matrix_mul continuous_const
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map mulL hcontL
  have hsumR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map mulR hcontR
  have hcongr : (mulL ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • A ^ k) =
      (mulR ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • B ^ k) := by
    ext k i j
    change (L * ((k.factorial⁻¹ : ℂ) • A ^ k)) i j = (((k.factorial⁻¹ : ℂ) • B ^ k) * L) i j
    rw [Matrix.mul_smul, Matrix.smul_mul, hpow k]
  rw [hcongr] at hsumL
  exact hsumL.unique hsumR

/-- **Laplacian upper-triangular block decomposition**: for `1 < q` and any
`Γ : Matrix (Fin q) (Fin q) ℝ` with `Γ *ᵥ 1 = 0`, a simple eigenvalue at `0`, and strictly positive
real parts for all nonzero complex eigenvalues, there exist `U V : Matrix (Fin q) (Fin (q - 1)) ℂ`
and an upper-triangular `Λ : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ` giving a biorthogonal
decomposition `1 ℓᵀ + U Vᵀ = 1` (`Vᵀ U = 1`, `Vᵀ 1 = 0`) that intertwines `Γ` and `exp (-μ • Γ)`
with `Λ` and `exp (-μ • Λ)`, whose diagonal entries satisfy
`(secondSmallestLaplacianRe Γ) ≤ (Λ r r).re` and `0 < (Λ r r).re`. -/
theorem exists_laplacian_upperTriangular_decomp {q : ℕ} (hq : 1 < q)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 < z.re) :
    ∃ (U V : Matrix (Fin q) (Fin (q - 1)) ℂ) (Λ : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ),
      Λ.IsUpperTriangular ∧
      Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℂ)) (fun i : Fin q ↦ ((laplacianLeftVec Γ) i : ℂ)) +
          U * Vᵀ = 1 ∧
      Vᵀ * U = 1 ∧
      Vᵀ *ᵥ (fun _ : Fin q ↦ (1 : ℂ)) = 0 ∧
      Vᵀ * Γ.map (algebraMap ℝ ℂ) = Λ * Vᵀ ∧
      Γ.map (algebraMap ℝ ℂ) * U = U * Λ ∧
      (∀ μ : ℝ,
        Vᵀ * (NormedSpace.exp ((-μ) • Γ)).map (algebraMap ℝ ℂ) =
          NormedSpace.exp ((-μ : ℂ) • Λ) * Vᵀ) ∧
      (∀ r : Fin (q - 1), (secondSmallestLaplacianRe Γ) ≤ (Λ r r).re) ∧
      (∀ r : Fin (q - 1), 0 < (Λ r r).re) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨m, rfl⟩
  let oneℂ : Fin (m + 1) → ℂ := fun _ ↦ 1
  let ℓℂ : Fin (m + 1) → ℂ := fun i ↦ ((laplacianLeftVec Γ) i : ℂ)
  let Γℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Γ.map (algebraMap ℝ ℂ)
  have hℓ_sum : ∑ i : Fin (m + 1), ℓℂ i = 1 := by
    have hdot := laplacianLeftVec_dotProduct_one hmult
    simp only [dotProduct, mul_one] at hdot
    change ∑ i : Fin (m + 1), algebraMap ℝ ℂ ((laplacianLeftVec Γ) i) = 1
    rw [← map_sum, hdot, map_one]
  have hΓ_one : Γℂ *ᵥ oneℂ = 0 := by
    ext i
    have hi : ∑ k : Fin (m + 1), Γ i k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hone i
    change ∑ k : Fin (m + 1), algebraMap ℝ ℂ (Γ i k) * 1 = 0
    simp only [mul_one, ← map_sum, hi, map_zero]
  have hℓ_Γ : ℓℂ ᵥ* Γℂ = 0 := by
    ext j
    have hj : ∑ k : Fin (m + 1), (laplacianLeftVec Γ) k * Γ k j = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun (vecMul_laplacianLeftVec hone) j
    change ∑ k : Fin (m + 1), algebraMap ℝ ℂ ((laplacianLeftVec Γ) k) * algebraMap ℝ ℂ (Γ k j) = 0
    simp only [← map_mul, ← map_sum, hj, map_zero]
  let U₀ : Matrix (Fin (m + 1)) (Fin m) ℂ :=
    Matrix.of fun i r ↦ (if i = r.succ then 1 else 0) - ℓℂ r.succ
  let V₀ : Matrix (Fin (m + 1)) (Fin m) ℂ :=
    Matrix.of fun i r ↦ (if i = r.succ then 1 else 0) - (if i = 0 then 1 else 0)
  have hV₀_one : V₀ᵀ *ᵥ oneℂ = 0 := by
    ext r
    simp [V₀, Matrix.mulVec, dotProduct, oneℂ, Finset.sum_sub_distrib]
  have hV₀_U₀ : V₀ᵀ * U₀ = 1 := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, V₀, U₀, Matrix.of_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.succ_inj, show (0 : Fin (m + 1)) ≠ s.succ from (Fin.succ_ne_zero s).symm,
      Matrix.one_apply]
    ring
  have hℓ_U₀ : ℓℂ ᵥ* U₀ = 0 := by
    ext s
    rw [Matrix.vecMul, dotProduct]
    simp only [U₀, Matrix.of_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hℓ_sum, Pi.zero_apply]
    ring
  have hproj_U₀_V₀ : Matrix.vecMulVec oneℂ ℓℂ + U₀ * V₀ᵀ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
    simp only [oneℂ, one_mul, Matrix.transpose_apply, U₀, V₀, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun s ↦ ?_) j
    · simp only [show ∀ r : Fin m, ¬ ((0 : Fin (m + 1)) = r.succ) from
        fun r ↦ (Fin.succ_ne_zero r).symm, ↓reduceIte, zero_sub, mul_neg, mul_one,
        Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      have hsum_succ : (∑ r : Fin m, ℓℂ r.succ) = 1 - ℓℂ 0 := by
        have h := Fin.sum_univ_succ ℓℂ
        rw [hℓ_sum] at h
        linear_combination -h
      refine Fin.cases ?_ (fun r₀ ↦ ?_) i
      · simp only [show ∀ r : Fin m, ¬ ((0 : Fin (m + 1)) = r.succ) from
          fun r ↦ (Fin.succ_ne_zero r).symm, ↓reduceIte, Finset.sum_const_zero, hsum_succ]
        ring
      · simp only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Fin.succ_ne_zero r₀, hsum_succ]
        ring
    · have hterm : ∀ r : Fin m,
          ((if i = r.succ then (1 : ℂ) else 0) - ℓℂ r.succ) *
            ((if s.succ = r.succ then 1 else 0) - if s.succ = 0 then 1 else 0) =
          if r = s then (if i = s.succ then 1 else 0) - ℓℂ s.succ else 0 := fun r ↦ by
        simp only [Fin.succ_ne_zero s, ↓reduceIte, sub_zero, Fin.succ_inj]
        by_cases hrs : r = s
        · subst hrs; simp
        · simp [Ne.symm hrs, hrs]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
  let M₀ : Matrix (Fin m) (Fin m) ℂ := V₀ᵀ * Γℂ * U₀
  have hΓ_vecMulVec : Γℂ * Matrix.vecMulVec oneℂ ℓℂ = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul]
    have hi : ∑ k : Fin (m + 1), Γℂ i k * oneℂ k = 0 := congrFun hΓ_one i
    rw [hi, zero_mul, Matrix.zero_apply]
  have hvecMulVec_Γ : Matrix.vecMulVec oneℂ ℓℂ * Γℂ = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply, oneℂ, one_mul]
    exact congrFun hℓ_Γ j
  have hV₀_Γ : V₀ᵀ * Γℂ = M₀ * V₀ᵀ := by
    calc
      V₀ᵀ * Γℂ = (V₀ᵀ * Γℂ) * (Matrix.vecMulVec oneℂ ℓℂ + U₀ * V₀ᵀ) := by
        rw [hproj_U₀_V₀, Matrix.mul_one]
      _ = V₀ᵀ * (Γℂ * Matrix.vecMulVec oneℂ ℓℂ) + (V₀ᵀ * Γℂ * U₀) * V₀ᵀ := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = M₀ * V₀ᵀ := by rw [hΓ_vecMulVec, Matrix.mul_zero, zero_add]
  have hΓ_U₀ : Γℂ * U₀ = U₀ * M₀ := by
    calc
      Γℂ * U₀ = (Matrix.vecMulVec oneℂ ℓℂ + U₀ * V₀ᵀ) * (Γℂ * U₀) := by
        rw [hproj_U₀_V₀, Matrix.one_mul]
      _ = (Matrix.vecMulVec oneℂ ℓℂ * Γℂ) * U₀ + U₀ * (V₀ᵀ * Γℂ * U₀) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = U₀ * M₀ := by rw [hvecMulVec_Γ, Matrix.zero_mul, zero_add]
  -- Characteristic polynomial factorization `Γℂ.charpoly = X * M₀.charpoly`
  let Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j ↦ Fin.cases 1 (fun r ↦ U₀ i r) j
  let Qmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j ↦ Fin.cases (ℓℂ j) (fun r ↦ V₀ j r) i
  have hPQ : Pmat * Qmat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simpa [Pmat, Qmat, Matrix.vecMulVec_apply, oneℂ, Matrix.mul_apply] using
      congrFun (congrFun hproj_U₀_V₀ i) j
  have hQΓP : Qmat * Γℂ * Pmat =
      Matrix.of fun i j ↦
        Fin.cases 0 (fun r ↦ Fin.cases 0 (fun s ↦ M₀ r s) j) i := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · simp only [Fin.cases_zero, Matrix.of_apply, Qmat]
      have h0 : ∀ k : Fin (m + 1), ∑ l : Fin (m + 1), ℓℂ l * Γℂ l k = 0 := fun k ↦ congrFun hℓ_Γ k
      calc
        ∑ l : Fin (m + 1), ℓℂ l * (Γℂ * Pmat) l j
            = ∑ k : Fin (m + 1), (∑ l : Fin (m + 1), ℓℂ l * Γℂ l k) * Pmat k j := by
              simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [h0 k, zero_mul]
    · simp only [Fin.cases_succ, Matrix.of_apply, Qmat]
      refine Fin.cases ?_ (fun s ↦ ?_) j
      · simp only [Fin.cases_zero]
        have hcol0 : ∀ l : Fin (m + 1), (Γℂ * Pmat) l 0 = 0 := fun l ↦ by
          simpa [Matrix.mul_apply, Pmat, Matrix.mulVec, dotProduct, oneℂ] using congrFun hΓ_one l
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hcol0 l, mul_zero]
      · simp only [Fin.cases_succ]
        change ∑ l : Fin (m + 1), V₀ l r * (∑ k : Fin (m + 1), Γℂ l k * U₀ k s) =
          (V₀ᵀ * Γℂ * U₀) r s
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm
  have hchar_Γℂ : Γℂ.charpoly = X * M₀.charpoly := by
    have hsim : (Qmat * Γℂ * Pmat).charpoly = Γℂ.charpoly := by
      rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    rw [← hsim]
    set B := Qmat * Γℂ * Pmat
    rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : ∑ r : Fin m, (-1 : ℂ[X]) ^ (r.succ : ℕ) * B.charmatrix r.succ 0 *
        (B.charmatrix.submatrix r.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have hB0 : B r.succ 0 = 0 := by rw [hQΓP]; simp
        rw [Matrix.charmatrix_apply_ne B r.succ 0 (Fin.succ_ne_zero r), hB0, map_zero, neg_zero,
          mul_zero, zero_mul]
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq,
      show B 0 0 = 0 by rw [hQΓP]; simp, map_zero, sub_zero, Fin.succAbove_zero]
    have hsub : B.charmatrix.submatrix Fin.succ Fin.succ = M₀.charmatrix := by
      ext r s
      have hBrs : B r.succ s.succ = M₀ r s := by rw [hQΓP]; simp
      by_cases hrs : r = s
      · subst hrs; simp [hBrs]
      · simp [hrs, Fin.succ_inj.mp.mt hrs, hBrs]
    rw [hsub, ← Matrix.charpoly]
  obtain ⟨W, hW, hΛ_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M₀
  let Λ : Matrix (Fin m) (Fin m) ℂ := star W * M₀ * W
  let U : Matrix (Fin (m + 1)) (Fin m) ℂ := U₀ * W
  let V : Matrix (Fin (m + 1)) (Fin m) ℂ := V₀ * (star W)ᵀ
  have hVT : Vᵀ = star W * V₀ᵀ := by
    dsimp [V]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hW_mul_star : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hstar_mul_W : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hUV : Matrix.vecMulVec oneℂ ℓℂ + U * Vᵀ = 1 := by
    rw [hVT]
    have hmul : U * (star W * V₀ᵀ) = U₀ * V₀ᵀ := by
      dsimp [U]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc W (star W), hW_mul_star, Matrix.one_mul]
    rw [hmul, hproj_U₀_V₀]
  have hVU : Vᵀ * U = 1 := by
    rw [hVT]
    dsimp [U]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᵀ U₀, hV₀_U₀, Matrix.one_mul, hstar_mul_W]
  have hV_one : Vᵀ *ᵥ oneℂ = 0 := by
    rw [hVT, ← Matrix.mulVec_mulVec, hV₀_one, Matrix.mulVec_zero]
  have hV_Γ : Vᵀ * Γℂ = Λ * Vᵀ := by
    rw [hVT]
    dsimp [Λ]
    calc
      (star W * V₀ᵀ) * Γℂ = star W * (V₀ᵀ * Γℂ) := Matrix.mul_assoc _ _ _
      _ = star W * (M₀ * V₀ᵀ) := by rw [hV₀_Γ]
      _ = star W * M₀ * 1 * V₀ᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (star W * M₀ * W) * (star W * V₀ᵀ) := by
        rw [← hW_mul_star]; simp only [Matrix.mul_assoc]
  have hΓ_U : Γℂ * U = U * Λ := by
    dsimp [U, Λ]
    calc
      Γℂ * (U₀ * W) = (Γℂ * U₀) * W := (Matrix.mul_assoc _ _ _).symm
      _ = (U₀ * M₀) * W := by rw [hΓ_U₀]
      _ = U₀ * (W * star W) * M₀ * W := by rw [hW_mul_star, Matrix.mul_one]
      _ = (U₀ * W) * (star W * M₀ * W) := by simp only [Matrix.mul_assoc]
  have hexp_inter : ∀ μ : ℝ,
      Vᵀ * (NormedSpace.exp ((-μ) • Γ)).map (algebraMap ℝ ℂ) =
        NormedSpace.exp ((-μ : ℂ) • Λ) * Vᵀ := fun μ ↦ by
    rw [Matrix.exp_map_ofReal]
    have hmap_smul : ((-μ) • Γ).map (algebraMap ℝ ℂ) = (-μ : ℂ) • Γℂ := by
      ext i j
      simp [Γℂ]
    rw [hmap_smul]
    exact mul_exp_eq_exp_mul_of_intertwine (by rw [Matrix.mul_smul, Matrix.smul_mul, hV_Γ])
  have hchar_M₀ : M₀.charpoly = ∏ s : Fin m, (X - C (Λ s s)) :=
    Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hW hΛ_tri
  have hdiag_mem_and_ne : ∀ r : Fin m,
      Λ r r ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots ∧ Λ r r ≠ 0 := fun r ↦ by
    have hmap_eq : Γ.charpoly.map (algebraMap ℝ ℂ) = X * ∏ s : Fin m, (X - C (Λ s s)) := by
      rw [← Γ.charpoly_map (algebraMap ℝ ℂ), ← hchar_M₀]
      exact hchar_Γℂ
    have hr_dvd : X - C (Λ r r) ∣ ∏ s : Fin m, (X - C (Λ s s)) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hr_root : (Γ.charpoly.map (algebraMap ℝ ℂ)).IsRoot (Λ r r) := by
      rw [Polynomial.IsRoot.def, hmap_eq, Polynomial.eval_mul,
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hr_dvd (by simp), mul_zero]
    have hpℂ_ne : Γ.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
      ((Matrix.charpoly_monic Γ).map (algebraMap ℝ ℂ)).ne_zero
    have hr_mem : Λ r r ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots :=
      (Polynomial.mem_roots hpℂ_ne).mpr hr_root
    have hr_ne : Λ r r ≠ 0 := fun h0 ↦ by
      rw [h0, C_0, sub_zero] at hr_dvd
      have hdvd2 : (X - C (0 : ℂ)) ^ 2 ∣ Γ.charpoly.map (algebraMap ℝ ℂ) := by
        rw [C_0, sub_zero, sq, hmap_eq]
        exact mul_dvd_mul_left X hr_dvd
      have hge2 : 2 ≤ (Γ.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 0 :=
        (Polynomial.le_rootMultiplicity_iff hpℂ_ne).mpr hdvd2
      have hmultC : (Γ.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 1 := by
        change (Γ.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity (algebraMap ℝ ℂ 0) = 1
        rwa [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective 0]
      omega
    exact ⟨hr_mem, hr_ne⟩
  refine ⟨U, V, Λ, hΛ_tri, hUV, hVU, hV_one, hV_Γ, hΓ_U, hexp_inter,
    fun r ↦ secondSmallestLaplacianRe_le_re_of_mem_roots hq hmult hpos
      (hdiag_mem_and_ne r).1 (hdiag_mem_and_ne r).2,
    fun r ↦ hpos (Λ r r) (hdiag_mem_and_ne r).1 (hdiag_mem_and_ne r).2⟩

/-- **Out-Laplacian upper-triangular block decomposition**: specialization of
`exists_laplacian_upperTriangular_decomp` to `γ.outLaplacian` for a nonnegative weight
matrix `γ` with a directed spanning tree (`1 < q`). -/
theorem exists_outLaplacian_upperTriangular_decomp {q : ℕ} (hq : 1 < q)
    {γ : Matrix (Fin q) (Fin q) ℝ} (hγ : γ.IsNonnegWeightMatrix)
    (htree : HasDirectedSpanningTree γ) :
    ∃ (U V : Matrix (Fin q) (Fin (q - 1)) ℂ) (Λ : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ),
      Λ.IsUpperTriangular ∧
      Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℂ))
          (fun i : Fin q ↦ ((laplacianLeftVec γ.outLaplacian) i : ℂ)) + U * Vᵀ = 1 ∧
      Vᵀ * U = 1 ∧
      Vᵀ *ᵥ (fun _ : Fin q ↦ (1 : ℂ)) = 0 ∧
      Vᵀ * γ.outLaplacian.map (algebraMap ℝ ℂ) = Λ * Vᵀ ∧
      γ.outLaplacian.map (algebraMap ℝ ℂ) * U = U * Λ ∧
      (∀ μ : ℝ,
        Vᵀ * (NormedSpace.exp ((-μ) • γ.outLaplacian)).map (algebraMap ℝ ℂ) =
          NormedSpace.exp ((-μ : ℂ) • Λ) * Vᵀ) ∧
      (∀ r : Fin (q - 1), (secondSmallestLaplacianRe γ.outLaplacian) ≤ (Λ r r).re) ∧
      (∀ r : Fin (q - 1), 0 < (Λ r r).re) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hmult, hpos⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree
  exact exists_laplacian_upperTriangular_decomp hq (outLaplacian_mulVec_one γ) hmult hpos

/-- **Continuous-time Laplacian exponential consensus limit**: for any
`Γ : Matrix (Fin q) (Fin q) ℝ` (`q > 0`) with `Γ *ᵥ 1 = 0`, a simple eigenvalue at `0`, and
strictly positive real parts for all nonzero complex eigenvalues, `NormedSpace.exp ((-t) • Γ)`
converges to the rank-one projection `Matrix.vecMulVec (fun _ ↦ 1) (laplacianLeftVec Γ)` as
`t → +∞`. -/
theorem tendsto_exp_neg_smul_laplacian {q : ℕ} [NeZero q] {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 < z.re) :
    Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • Γ)) Filter.atTop
      (nhds (Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ))) := by
  let P : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ)
  have hℓ_sum : ∑ k : Fin q, (laplacianLeftVec Γ) k = 1 := by
    simpa [dotProduct] using laplacianLeftVec_dotProduct_one hmult
  have hP_idem : IsIdempotentElem P := by
    ext i j
    change (P * P) i j = P i j
    rw [Matrix.mul_apply]
    simp only [P, Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul, hℓ_sum]
  have hAP : (-Γ) * P = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    have hi : ∑ k : Fin q, Γ i k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hone i
    simp only [P, Matrix.vecMulVec_apply, Matrix.neg_apply, one_mul, neg_mul,
      Finset.sum_neg_distrib, ← Finset.sum_mul, hi, zero_mul, neg_zero, Matrix.zero_apply]
  have hPA : P * (-Γ) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    have hj : ∑ k : Fin q, (laplacianLeftVec Γ) k * Γ k j = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun (vecMul_laplacianLeftVec hone) j
    simp only [P, Matrix.vecMulVec_apply, Matrix.neg_apply, one_mul, mul_neg,
      Finset.sum_neg_distrib, hj, neg_zero, Matrix.zero_apply]
  have hker : ∀ v : Fin q → ℝ, (-Γ) *ᵥ v = 0 → P *ᵥ v = v := by
    intro v hv
    rw [Matrix.neg_mulVec, neg_eq_zero] at hv
    have h1_ne : (fun _ : Fin q ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    obtain ⟨c, rfl⟩ := eq_smul_of_mem_ker_toLin'_of_rootMultiplicity_one hmult h1_ne hone hv
    ext i
    simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      one_mul, mul_one, ← Finset.sum_mul, hℓ_sum]
  have hspec : ∀ z : ℂ, Polynomial.aeval z (-Γ).charpoly = 0 → z ≠ 0 → z.re < 0 := by
    intro z hz hzne
    let Γℂ : Matrix (Fin q) (Fin q) ℂ := Γ.map (algebraMap ℝ ℂ)
    have heval : ((-Γ).map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
      rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    have hmap_neg : (-Γ).map (algebraMap ℝ ℂ) = -Γℂ := by ext i j; simp [Γℂ]
    rw [hmap_neg, Matrix.eval_charpoly] at heval
    have hmat : Matrix.scalar (Fin q) z - -Γℂ = -(Matrix.scalar (Fin q) (-z) - Γℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
    rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly] at heval
    have hroot_neg : Γℂ.charpoly.IsRoot (-z) :=
      (mul_eq_zero.mp heval).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hmem_neg : -z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots := by
      rw [← Γ.charpoly_map (algebraMap ℝ ℂ)]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic Γℂ).ne_zero).mpr hroot_neg
    have hre := hpos (-z) hmem_neg (neg_ne_zero.mpr hzne)
    simpa using hre
  have htend := Matrix.tendsto_exp_smul_eq_proj hP_idem hAP hPA hker hspec
  exact htend.congr fun t ↦ by rw [smul_neg, neg_smul]

/-- **Continuous-time out-Laplacian exponential consensus limit**: for any nonnegative weight matrix
`γ : Matrix (Fin q) (Fin q) ℝ` (`q > 0`, including both `q = 1` and `1 < q`) with a directed
spanning tree, `NormedSpace.exp ((-t) • γ.outLaplacian)` converges to
`Matrix.vecMulVec (fun _ ↦ 1) (laplacianLeftVec γ.outLaplacian)` as `t → +∞`. -/
theorem tendsto_exp_neg_smul_outLaplacian {q : ℕ} [NeZero q] {γ : Matrix (Fin q) (Fin q) ℝ}
    (hγ : γ.IsNonnegWeightMatrix) (htree : HasDirectedSpanningTree γ) :
    Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • γ.outLaplacian)) Filter.atTop
      (nhds (Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec γ.outLaplacian))) := by
  obtain ⟨hmult, hpos⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree
  exact tendsto_exp_neg_smul_laplacian (outLaplacian_mulVec_one γ) hmult hpos

end BlockDecompAndExponential

/-! ### 7. Concrete Sanity-Check Benchmarks on `Fin 2` and `Fin 3` -/

section Benchmarks

private lemma secondSmallestLaplacianRe_eq_of_forall_re_eq {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hq : 1 < q) (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1) {c : ℝ} (hc : 0 < c)
    (hall : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → z.re = c) :
    (secondSmallestLaplacianRe Γ) = c := by
  obtain ⟨b, tail, hsort, hb_mem, _⟩ := sort_roots_re_cons_erase_zero hq hmult
    (fun z hz hne ↦ (hall z hz hne) ▸ hc.le)
  rw [secondSmallestLaplacianRe_def, hsort]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hb_mem
  have hcount0 : Multiset.count 0 (Γ.charpoly.map (algebraMap ℝ ℂ)).roots = 1 := by
    rw [Polynomial.count_roots]
    change (Γ.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity (algebraMap ℝ ℂ 0) = 1
    rwa [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective 0]
  have hzne : z ≠ 0 := fun h0 ↦ by
    subst h0
    have hce : Multiset.count 0 ((Γ.charpoly.map (algebraMap ℝ ℂ)).roots.erase 0) = 0 := by
      rw [Multiset.count_erase_self, hcount0]
    exact absurd hz (Multiset.count_eq_zero.mp hce)
  exact hall z (Multiset.mem_of_mem_erase hz) hzne

/-- Symmetric `2 × 2` coupled-oscillator weight matrix `[[0, 1], [1, 0]]` on `Fin 2`. -/
def symmTwoWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional expansion of `symmTwoWeight`. -/
theorem symmTwoWeight_def :
    symmTwoWeight = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 :=
  rfl

@[simp, grind =]
theorem symmTwoWeight_apply (i j : Fin 2) :
    symmTwoWeight i j = if i = j then 0 else 1 :=
  rfl

/-- Benchmark check on `Fin 2`: `symmTwoWeight` (`[[0, 1], [1, 0]]`) is nonnegative, has a directed
spanning tree, has out-Laplacian `[[1, -1], [-1, 1]]`, `secondSmallestLaplacianRe = 2`, and
normalized left eigenvector `[1/2, 1/2]`. -/
theorem symmTwoWeight_properties :
    symmTwoWeight.IsNonnegWeightMatrix ∧
      HasDirectedSpanningTree symmTwoWeight ∧
      symmTwoWeight.outLaplacian = (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -1) ∧
      secondSmallestLaplacianRe symmTwoWeight.outLaplacian = 2 ∧
      laplacianLeftVec symmTwoWeight.outLaplacian = ![1 / 2, 1 / 2] := by
  have hnn : symmTwoWeight.IsNonnegWeightMatrix :=
    symmTwoWeight.isNonnegWeightMatrix_iff.mpr fun i j ↦ by simp; split_ifs <;> norm_num
  have htree : HasDirectedSpanningTree symmTwoWeight := ⟨0, fun i ↦ by
    fin_cases i
    · exact .refl
    · exact .single (by simp [supportDigraph_adj])⟩
  have hlap : symmTwoWeight.outLaplacian = Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [outWeight_def, Fin.sum_univ_two]
  have hchar : symmTwoWeight.outLaplacian.charpoly = X * (X - 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [hlap]
    ring
  obtain ⟨hmult, _⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hnn).mp htree
  have hre2 : secondSmallestLaplacianRe symmTwoWeight.outLaplacian = 2 := by
    refine secondSmallestLaplacianRe_eq_of_forall_re_eq (by decide) hmult (by norm_num)
      fun z hz hzne ↦ ?_
    have hroot : (symmTwoWeight.outLaplacian.charpoly.map (algebraMap ℝ ℂ)).IsRoot z :=
      (Polynomial.mem_roots ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero).mp hz
    rw [hchar, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat,
      Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_ofNat, mul_eq_zero, sub_eq_zero] at hroot
    rcases hroot with rfl | h2
    · exact (hzne rfl).elim
    · rw [h2]; simp
  have hleft : laplacianLeftVec symmTwoWeight.outLaplacian = ![1 / 2, 1 / 2] := by
    refine (eq_laplacianLeftVec_outLaplacian_of_vecMul_eq_zero hnn htree ?_ ?_).symm
    · rw [hlap]
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · simp [dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hnn, htree, hlap, hre2, hleft⟩

/-- Directed `3`-vertex path weight matrix on `Fin 3` with unit arcs `0 → 1 → 2` (`γ 0 1 = 1` and
`γ 1 2 = 1`, else `0`). -/
def directedPathThreeWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

/-- Definitional expansion of `directedPathThreeWeight`. -/
theorem directedPathThreeWeight_def :
    directedPathThreeWeight =
      Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 :=
  rfl

@[simp, grind =]
theorem directedPathThreeWeight_apply (i j : Fin 3) :
    directedPathThreeWeight i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 :=
  rfl

/-- Benchmark check on `Fin 3`: `directedPathThreeWeight` (`0 → 1 → 2`) is nonnegative, has a
directed spanning tree (rooted at `2`), is not strongly connected, and has
`secondSmallestLaplacianRe = 1` and normalized left eigenvector `[0, 0, 1]`. -/
theorem directedPathThreeWeight_properties :
    directedPathThreeWeight.IsNonnegWeightMatrix ∧
      HasDirectedSpanningTree directedPathThreeWeight ∧
      ¬ directedPathThreeWeight.IsStronglyConnected ∧
      secondSmallestLaplacianRe directedPathThreeWeight.outLaplacian = 1 ∧
      laplacianLeftVec directedPathThreeWeight.outLaplacian = ![0, 0, 1] := by
  have hnn : directedPathThreeWeight.IsNonnegWeightMatrix :=
    directedPathThreeWeight.isNonnegWeightMatrix_iff.mpr fun i j ↦ by simp; split_ifs <;> norm_num
  have h01 : directedPathThreeWeight.supportDigraph.Adj 0 1 := by simp [supportDigraph_adj]
  have h12 : directedPathThreeWeight.supportDigraph.Adj 1 2 := by simp [supportDigraph_adj]
  have htree : HasDirectedSpanningTree directedPathThreeWeight := ⟨2, fun i ↦ by
    fin_cases i
    · exact .tail (.single h01) h12
    · exact .single h12
    · exact .refl⟩
  have hnsc : ¬ directedPathThreeWeight.IsStronglyConnected := fun hsc ↦ by
    have h20 := directedPathThreeWeight.isStronglyConnected_iff.mp hsc 2 0
    have hsink : ∀ v : Fin 3,
        Relation.ReflTransGen directedPathThreeWeight.supportDigraph.Adj 2 v → v = 2 := by
      intro v hv
      induction hv with
      | refl => rfl
      | @tail y z _ hyz ih =>
        subst ih
        rw [supportDigraph_adj] at hyz
        fin_cases z <;> simp at hyz
    exact absurd (hsink 0 h20) (by decide)
  have htri : directedPathThreeWeight.outLaplacian.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    fin_cases i <;> fin_cases j <;> simp_all
  have hchar : directedPathThreeWeight.outLaplacian.charpoly = (X - C 1) * (X - C 1) * X := by
    rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_three]
    have hd0 : directedPathThreeWeight.outLaplacian 0 0 = 1 := by simp [outWeight_def]
    have hd1 : directedPathThreeWeight.outLaplacian 1 1 = 1 := by simp [outWeight_def]
    have hd2 : directedPathThreeWeight.outLaplacian 2 2 = 0 := by simp [outWeight_def]
    rw [hd0, hd1, hd2, C_0, sub_zero]
  obtain ⟨hmult, _⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hnn).mp htree
  have hre1 : secondSmallestLaplacianRe directedPathThreeWeight.outLaplacian = 1 := by
    refine secondSmallestLaplacianRe_eq_of_forall_re_eq (by decide) hmult (by norm_num)
      fun z hz hzne ↦ ?_
    have hroot : (directedPathThreeWeight.outLaplacian.charpoly.map (algebraMap ℝ ℂ)).IsRoot z :=
      (Polynomial.mem_roots ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero).mp hz
    rw [hchar, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, mul_eq_zero,
      sub_eq_zero] at hroot
    rcases hroot with (h1 | h1) | rfl
    · rw [h1]; simp
    · rw [h1]; simp
    · exact (hzne rfl).elim
  have hleft : laplacianLeftVec directedPathThreeWeight.outLaplacian = ![0, 0, 1] := by
    refine (eq_laplacianLeftVec_outLaplacian_of_vecMul_eq_zero hnn htree ?_ ?_).symm
    · ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, outWeight_def]
    · simp [dotProduct, Fin.sum_univ_three]
  exact ⟨hnn, htree, hnsc, hre1, hleft⟩

/-- Disconnected benchmark on `Fin 2`: the zero weight matrix has no directed spanning tree and has
`secondSmallestLaplacianRe = 0`. -/
theorem zeroFinTwo_not_hasDirectedSpanningTree :
    ¬ HasDirectedSpanningTree (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      secondSmallestLaplacianRe (0 : Matrix (Fin 2) (Fin 2) ℝ).outLaplacian = 0 := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, ?_⟩
  · have hstep_eq : ∀ u v : Fin 2,
        Relation.ReflTransGen (0 : Matrix (Fin 2) (Fin 2) ℝ).supportDigraph.Adj u v → u = v := by
      intro u v huv
      induction huv with
      | refl => rfl
      | @tail y z _ hyz ih =>
        rw [supportDigraph_adj] at hyz
        simp at hyz
    have h0 := hstep_eq 0 r (hr 0)
    have h1 := hstep_eq 1 r (hr 1)
    exact absurd (h0.trans h1.symm) (by decide)
  · rw [outLaplacian_zero, secondSmallestLaplacianRe_def, Matrix.charpoly_zero, Fintype.card_fin,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.roots_X_pow, Multiset.map_nsmul,
      Multiset.map_singleton, Complex.zero_re]
    set L := ((2 • ({0} : Multiset ℝ)).sort (· ≤ ·))
    cases hL : L with
    | nil => simp
    | cons a tail =>
      cases htail : tail with
      | nil => simp
      | cons b rest =>
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        have hb : b ∈ (2 • ({0} : Multiset ℝ)) := by
          rw [← Multiset.mem_sort (· ≤ ·)]
          change b ∈ L
          rw [hL, htail]
          simp
        exact Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hb).2

end Benchmarks

end Papers.arxiv_2308_10237
