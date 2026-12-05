module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert E. Kooij, Massimo A. Achterberg,
   "Minimizing the effective graph resistance by adding links is NP-hard", arXiv:2302.12628,
   https://arxiv.org/abs/2302.12628. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Effective Resistance and Effective Graph Resistance (Kirchhoff Index)

This module formalizes the pairwise effective resistance `effectiveResistance` and the effective
graph resistance (Kirchhoff index) `effectiveGraphResistance` for finite simple graphs via the
Moore–Penrose pseudoinverse of the combinatorial graph Laplacian `SimpleGraph.lapMatrix`,
corresponding to Section 2 (Equations (1) and (2)) of Kooij and Achterberg (`arXiv:2302.12628`).

## Main definitions

* `Papers.arxiv_2302_12628.laplacianPseudoInverse`: Moore–Penrose pseudoinverse `Q⁺` of the
  combinatorial Laplacian `G.lapMatrix ℝ`.
* `Papers.arxiv_2302_12628.effectiveResistance`: effective resistance `ω_{ij}` between vertices
  `i` and `j` of a finite simple graph `G`.
* `Papers.arxiv_2302_12628.effectiveGraphResistance`: effective graph resistance (Kirchhoff
  index) `R_G(G) = (1 / 2) * ∑ i, ∑ j, ω_{ij}`.

## Main results

* `Papers.arxiv_2302_12628.effectiveResistance_eq_potential_sub`: Kirchhoff's circuit law
  characterization `ω_{ij} = v i - v j` whenever `Q *ᵥ v = e_i - e_j`.
* `Papers.arxiv_2302_12628.effectiveGraphResistance_eq_sum_lt`: Eq. (1),
  `R_G(G) = ∑_{i < j} ω_{ij}` on `Fin N`.
* `Papers.arxiv_2302_12628.effectiveGraphResistance_eq_card_mul_sum_inv_pos_eigenvalues`:
  Eq. (2), `R_G(G) = N * ∑_{λ_k > 0} λ_k⁻¹`.
* `Papers.arxiv_2302_12628.effectiveGraphResistance_eq_card_mul_sum_inv_eigenvalues₀`:
  ordered-eigenvalue form of Eq. (2) for connected graphs.
* `Papers.arxiv_2302_12628.effectiveGraphResistance_iso`: graph isomorphism invariance of `R_G`.
* `Papers.arxiv_2302_12628.effectiveGraphResistance_top`: `R_G(K_N) = N - 1`.
* `Papers.arxiv_2302_12628.foster_first_theorem`: Foster's first theorem
  `(1 / 2) * ∑_{i ~ j} ω_{ij} = N - 1` for connected graphs.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12628

open Finset Matrix SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V]

private lemma toEuclideanLin_apply_ofLp (A : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin]

/-! ### Laplacian Pseudoinverse -/

/-- The Moore–Penrose pseudoinverse `Q⁺` of the real combinatorial graph Laplacian
`G.lapMatrix ℝ`. -/
def laplacianPseudoInverse (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (G.lapMatrix ℝ).covariancePseudoInverse

/-- `laplacianPseudoInverse G` is positive semidefinite. -/
theorem laplacianPseudoInverse_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] :
    (laplacianPseudoInverse G).PosSemidef :=
  Matrix.posSemidef_covariancePseudoInverse (G.lapMatrix ℝ)

/-- `laplacianPseudoInverse G` is Hermitian (hence symmetric over `ℝ`). -/
theorem laplacianPseudoInverse_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (laplacianPseudoInverse G).IsHermitian :=
  (laplacianPseudoInverse_posSemidef G).isHermitian

/-- `laplacianPseudoInverse G` is symmetric. -/
theorem laplacianPseudoInverse_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (laplacianPseudoInverse G).IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    laplacianPseudoInverse_isHermitian G

/-- Symmetry entrywise for `laplacianPseudoInverse G`. -/
theorem laplacianPseudoInverse_symm_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    laplacianPseudoInverse G i j = laplacianPseudoInverse G j i :=
  (laplacianPseudoInverse_isSymm G).apply j i

/-- The constant-ones vector lies in the kernel of `laplacianPseudoInverse G`. -/
theorem laplacianPseudoInverse_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianPseudoInverse G *ᵥ (1 : V → ℝ) = 0 := by
  have hQ : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix (R := ℝ)
  have hL1 : (G.lapMatrix ℝ).toEuclideanLin (WithLp.toLp 2 (1 : V → ℝ)) =
      (0 : ℝ) • WithLp.toLp 2 (1 : V → ℝ) := by
    apply WithLp.ofLp_injective 2
    rw [toEuclideanLin_apply_ofLp, WithLp.ofLp_toLp, G.lapMatrix_mulVec_one_eq_zero (R := ℝ),
      zero_smul, WithLp.ofLp_zero]
  have hcfc := hQ.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (fun x : ℝ ↦ x⁻¹) hL1
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hcfc
  change (cfc (fun x : ℝ ↦ x⁻¹) (G.lapMatrix ℝ)).toEuclideanLin (WithLp.toLp 2 (1 : V → ℝ)) =
    ((0 : ℝ)⁻¹) • WithLp.toLp 2 (1 : V → ℝ) at hcfc
  rw [_root_.inv_zero, zero_smul] at hcfc
  rw [laplacianPseudoInverse, Matrix.covariancePseudoInverse_of_posSemidef hQ]
  have hof := congrArg WithLp.ofLp hcfc
  rwa [toEuclideanLin_apply_ofLp, WithLp.ofLp_toLp, WithLp.ofLp_zero] at hof

/-- Every row of `laplacianPseudoInverse G` sums to zero. -/
theorem sum_laplacianPseudoInverse_row (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∑ j : V, laplacianPseudoInverse G i j = 0 := by
  have h := congrFun (laplacianPseudoInverse_mulVec_one G) i
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] using h

/-- Every column of `laplacianPseudoInverse G` sums to zero. -/
theorem sum_laplacianPseudoInverse_col (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    ∑ i : V, laplacianPseudoInverse G i j = 0 := by
  calc
    ∑ i : V, laplacianPseudoInverse G i j = ∑ i : V, laplacianPseudoInverse G j i :=
      Finset.sum_congr rfl fun i _ ↦ laplacianPseudoInverse_symm_apply G i j
    _ = 0 := sum_laplacianPseudoInverse_row G j

/-- For any vector `x`, `laplacianPseudoInverse G *ᵥ x` has zero coordinate sum. -/
theorem sum_laplacianPseudoInverse_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) : ∑ i : V, (laplacianPseudoInverse G *ᵥ x) i = 0 := by
  calc
    ∑ i : V, (laplacianPseudoInverse G *ᵥ x) i
        = ∑ i : V, ∑ j : V, laplacianPseudoInverse G i j * x j := rfl
    _ = ∑ j : V, (∑ i : V, laplacianPseudoInverse G i j) * x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ = 0 := by
        simp only [sum_laplacianPseudoInverse_col, zero_mul, Finset.sum_const_zero]

/-- For a connected graph `G`, any zero-sum vector `b` lies in the image of `G.lapMatrix ℝ`,
and `laplacianPseudoInverse G *ᵥ b` is a preimage of `b` under `G.lapMatrix ℝ`. -/
theorem lapMatrix_mulVec_laplacianPseudoInverse_of_sum_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {b : V → ℝ} (hb : ∑ i : V, b i = 0) :
    G.lapMatrix ℝ *ᵥ (laplacianPseudoInverse G *ᵥ b) = b := by
  have hQ : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix (R := ℝ)
  have hsymm : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian
  have hb_orth : WithLp.toLp 2 b ∈ (LinearMap.ker (G.lapMatrix ℝ).toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu_mul : G.lapMatrix ℝ *ᵥ u.ofLp = 0 := by
      have h := congrArg WithLp.ofLp hu
      rwa [toEuclideanLin_apply_ofLp, WithLp.ofLp_zero] at h
    have hconst : ∀ i j : V, u.ofLp i = u.ofLp j := fun i j ↦
      (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hu_mul) i j (hconn i j)
    obtain ⟨v₀⟩ := hconn.nonempty
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    calc
      ∑ i : V, b i * u.ofLp i = ∑ i : V, b i * u.ofLp v₀ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hconst i v₀]
      _ = (∑ i : V, b i) * u.ofLp v₀ := (Finset.sum_mul ..).symm
      _ = 0 := by rw [hb, zero_mul]
  have hrange : WithLp.toLp 2 b ∈ LinearMap.range (G.lapMatrix ℝ).toEuclideanLin := by
    rwa [LinearMap.orthogonal_ker, hsymm.adjoint_eq] at hb_orth
  obtain ⟨x, hx⟩ := hrange
  have hx_mul : G.lapMatrix ℝ *ᵥ x.ofLp = b := by
    have h := congrArg WithLp.ofLp hx
    rwa [toEuclideanLin_apply_ofLp, WithLp.ofLp_toLp] at h
  rw [← hx_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, laplacianPseudoInverse,
    Matrix.mul_covariancePseudoInverse_mul hQ]

/-- Entrywise formula for `G.lapMatrix ℝ * laplacianPseudoInverse G` on a connected graph:
it equals the orthogonal centering projection `I - (1 / N) J`. -/
theorem lapMatrix_mul_laplacianPseudoInverse_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (i j : V) :
    (G.lapMatrix ℝ * laplacianPseudoInverse G) i j =
      (if i = j then (1 : ℝ) else 0) - (1 : ℝ) / (Fintype.card V : ℝ) := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have := hconn.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
  let b : V → ℝ := Pi.single j (1 : ℝ) - ((1 : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ)
  have hb_sum : ∑ u : V, b u = 0 := by
    simp only [b, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hmul := lapMatrix_mulVec_laplacianPseudoInverse_of_sum_eq_zero hconn hb_sum
  have hQpb : laplacianPseudoInverse G *ᵥ b = laplacianPseudoInverse G *ᵥ Pi.single j (1 : ℝ) := by
    simp only [b, Matrix.mulVec_sub, Matrix.mulVec_smul, laplacianPseudoInverse_mulVec_one,
      smul_zero, sub_zero]
  rw [hQpb, Matrix.mulVec_mulVec] at hmul
  have hi := congrFun hmul i
  rw [Matrix.mulVec_single_one] at hi
  simpa only [b, Matrix.col_apply, Pi.sub_apply, Pi.single_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one, eq_comm] using hi

/-- For a connected graph `G`, `tr(Q * Q⁺) = N - 1`. -/
theorem trace_lapMatrix_mul_laplacianPseudoInverse {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    (G.lapMatrix ℝ * laplacianPseudoInverse G).trace = (Fintype.card V : ℝ) - 1 := by
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := by
    have := hconn.nonempty
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply, lapMatrix_mul_laplacianPseudoInverse_apply hconn,
    ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- The trace of `laplacianPseudoInverse G` equals the sum of reciprocals of the strictly
positive eigenvalues of `G.lapMatrix ℝ`. -/
theorem trace_laplacianPseudoInverse_eq_sum_inv_pos_eigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (laplacianPseudoInverse G).trace =
      ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
        ((G.isHermitian_lapMatrix ℝ).eigenvalues i)⁻¹ := by
  have hQ : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix (R := ℝ)
  rw [laplacianPseudoInverse, Matrix.covariancePseudoInverse_of_posSemidef hQ,
    hQ.isHermitian.trace_cfc (fun x : ℝ ↦ x⁻¹)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  rw [Finset.mem_filter] at hi
  push Not at hi
  have hnonneg : 0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues i :=
    (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i
  have hzero : (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0 :=
    le_antisymm (hi (Finset.mem_univ i)) hnonneg
  rw [hzero, _root_.inv_zero]

/-- Reindexing `laplacianPseudoInverse` under a graph isomorphism `e : G ≃g H`. -/
theorem laplacianPseudoInverse_iso [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    laplacianPseudoInverse H = Matrix.reindex e.toEquiv e.toEquiv (laplacianPseudoInverse G) := by
  have hQ : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix (R := ℝ)
  have hQH : (H.lapMatrix ℝ).PosSemidef := H.posSemidef_lapMatrix (R := ℝ)
  have hlap : H.lapMatrix ℝ = Matrix.reindex e.toEquiv e.toEquiv (G.lapMatrix ℝ) := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hdeg : H.degree u = G.degree (e.symm u) := by
      have h := e.degree_eq (e.symm u)
      rwa [e.apply_symm_apply] at h
    have hadj : H.Adj u v ↔ G.Adj (e.symm u) (e.symm v) := by
      have h := e.map_rel_iff (a := e.symm u) (b := e.symm v)
      rwa [e.apply_symm_apply, e.apply_symm_apply] at h
    change (if u = v then (H.degree u : ℝ) else 0) - (if H.Adj u v then 1 else 0) =
      (if e.symm u = e.symm v then (G.degree (e.symm u) : ℝ) else 0) -
        (if G.Adj (e.symm u) (e.symm v) then 1 else 0)
    congr 1
    · by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, hdeg]
      · have hne : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
        simp only [huv, hne, ↓reduceIte]
    · by_cases huv : H.Adj u v
      · simp only [huv, hadj.mp huv, ↓reduceIte]
      · simp only [huv, mt hadj.mpr huv, ↓reduceIte]
  rw [laplacianPseudoInverse, laplacianPseudoInverse,
    Matrix.covariancePseudoInverse_of_posSemidef hQH,
    Matrix.covariancePseudoInverse_of_posSemidef hQ, hlap, Matrix.cfc_reindex]

/-! ### Pairwise Effective Resistance -/

/-- The effective resistance `ω_{ij}` between vertices `i` and `j` of a finite simple graph `G`,
defined by the quadratic form `(e_i - e_j)ᵀ Q⁺ (e_i - e_j)` of the Laplacian pseudoinverse. -/
def effectiveResistance (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  (Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1) ⬝ᵥ
    (laplacianPseudoInverse G *ᵥ
      (Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1))

/-- Expansion of `effectiveResistance` in entries of `laplacianPseudoInverse G`:
`ω_{ij} = Q⁺_{ii} + Q⁺_{jj} - 2 Q⁺_{ij}`. -/
theorem effectiveResistance_eq_entries (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    effectiveResistance G i j =
      laplacianPseudoInverse G i i + laplacianPseudoInverse G j j -
        2 * laplacianPseudoInverse G i j := by
  have hsymm : laplacianPseudoInverse G j i = laplacianPseudoInverse G i j :=
    laplacianPseudoInverse_symm_apply G j i
  simp only [effectiveResistance, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    sub_dotProduct, dotProduct_sub, single_dotProduct, one_mul, Matrix.col_apply, hsymm]
  ring

/-- The effective resistance from a vertex to itself is zero. -/
@[simp]
theorem effectiveResistance_self (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    effectiveResistance G i i = 0 := by
  simp only [effectiveResistance, sub_self, Matrix.mulVec_zero, dotProduct_zero]

/-- Effective resistance is symmetric in its endpoints. -/
theorem effectiveResistance_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    effectiveResistance G i j = effectiveResistance G j i := by
  have hsymm : laplacianPseudoInverse G j i = laplacianPseudoInverse G i j :=
    laplacianPseudoInverse_symm_apply G j i
  rw [effectiveResistance_eq_entries, effectiveResistance_eq_entries, hsymm]
  ring

/-- Effective resistance is always nonnegative. -/
theorem effectiveResistance_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ effectiveResistance G i j := by
  simpa only [effectiveResistance, star_trivial] using
    (laplacianPseudoInverse_posSemidef G).dotProduct_mulVec_nonneg
      (Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1)

/-- Kirchhoff's circuit law characterization: on a connected graph `G`, if a voltage potential
`v : V → ℝ` satisfies `Q *ᵥ v = e_i - e_j` (unit current injected at `i` and extracted at `j`),
then `ω_{ij} = v i - v j`. -/
theorem effectiveResistance_eq_potential_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {i j : V} {v : V → ℝ}
    (hv : G.lapMatrix ℝ *ᵥ v =
      Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1) :
    effectiveResistance G i j = v i - v j := by
  let rhs : V → ℝ := Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1
  have hb_sum : ∑ u : V, rhs u = 0 := by
    simp only [rhs, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, sub_self]
  let w : V → ℝ := laplacianPseudoInverse G *ᵥ rhs
  have hw : G.lapMatrix ℝ *ᵥ w = rhs :=
    lapMatrix_mulVec_laplacianPseudoInverse_of_sum_eq_zero hconn hb_sum
  have hdiff : G.lapMatrix ℝ *ᵥ (w - v) = 0 := by
    rw [Matrix.mulVec_sub, hw, hv, sub_self]
  have hconst : (w - v) i = (w - v) j :=
    (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hdiff) i j (hconn i j)
  have hsub : w i - w j = v i - v j := by
    simp only [Pi.sub_apply] at hconst
    linarith
  have hR : effectiveResistance G i j = w i - w j := by
    simp only [effectiveResistance, w, rhs, sub_dotProduct, single_dotProduct, one_mul]
  rw [hR, hsub]

/-- Energy form of Kirchhoff's law: if `Q *ᵥ v = e_i - e_j` on a connected graph `G`, then
`ω_{ij} = v ⬝ᵥ (Q *ᵥ v)`. -/
theorem effectiveResistance_eq_quadForm_of_potential {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {i j : V} {v : V → ℝ}
    (hv : G.lapMatrix ℝ *ᵥ v =
      Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1) :
    effectiveResistance G i j = v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
  rw [effectiveResistance_eq_potential_sub hconn hv, hv]
  simp only [dotProduct_sub, dotProduct_single, mul_one]

/-- Graph isomorphisms preserve pairwise effective resistance. -/
theorem effectiveResistance_iso [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (i j : V) :
    effectiveResistance H (e i) (e j) = effectiveResistance G i j := by
  rw [effectiveResistance_eq_entries, effectiveResistance_eq_entries,
    laplacianPseudoInverse_iso e]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  change laplacianPseudoInverse G (e.symm (e i)) (e.symm (e i)) +
      laplacianPseudoInverse G (e.symm (e j)) (e.symm (e j)) -
      2 * laplacianPseudoInverse G (e.symm (e i)) (e.symm (e j)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-! ### Effective Graph Resistance (Kirchhoff Index) -/

/-- The effective graph resistance (Kirchhoff index) `R_G(G)` of a finite simple graph `G`,
defined as half the double sum of pairwise effective resistances (Eq. (1)). -/
def effectiveGraphResistance (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, effectiveResistance G i j

/-- Double-sum formula for `effectiveGraphResistance`. -/
theorem effectiveGraphResistance_eq_half_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    effectiveGraphResistance G = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, effectiveResistance G i j := by
  rfl

/-- Effective graph resistance is nonnegative. -/
theorem effectiveGraphResistance_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ effectiveGraphResistance G := by
  unfold effectiveGraphResistance
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ effectiveResistance_nonneg G _ _)

/-- Equation (1) of `arXiv:2302.12628`: on `Fin N`, `R_G(G)` equals the sum of `ω_{ij}` over
all unordered vertex pairs `i < j`. -/
theorem effectiveGraphResistance_eq_sum_lt {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    effectiveGraphResistance G =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        effectiveResistance G p.1 p.2 := by
  let Slt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1)
  let Seq := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)
  have hsum_gt : ∑ p ∈ Sgt, effectiveResistance G p.1 p.2 =
      ∑ p ∈ Slt, effectiveResistance G p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Sgt, Slt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro p _
      exact effectiveResistance_symm G p.1 p.2
  have hsum_eq : ∑ p ∈ Seq, effectiveResistance G p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, effectiveResistance_self]
  have hunion : (Finset.univ : Finset (Fin N × Fin N)) = (Slt ∪ Sgt) ∪ Seq := by
    ext p
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact iff_of_true trivial (Or.inl (Or.inl h))
    · exact iff_of_true trivial (Or.inr h)
    · exact iff_of_true trivial (Or.inl (Or.inr h))
  have hdisj1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at h1 h2
    rcases h1 with h | h <;> exact (ne_of_lt h) (by rw [h2])
  have htot : ∑ i : Fin N, ∑ j : Fin N, effectiveResistance G i j =
      2 * ∑ p ∈ Slt, effectiveResistance G p.1 p.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ, hunion, Finset.sum_union hdisj2,
      Finset.sum_union hdisj1, hsum_gt, hsum_eq, add_zero, two_mul]
  rw [effectiveGraphResistance, htot]
  ring

/-- Trace identity: `R_G(G) = N * tr(Q⁺)`. -/
theorem effectiveGraphResistance_eq_card_mul_trace (G : SimpleGraph V) [DecidableRel G.Adj] :
    effectiveGraphResistance G = (Fintype.card V : ℝ) * (laplacianPseudoInverse G).trace := by
  have hsum : ∑ i : V, ∑ j : V, effectiveResistance G i j =
      2 * (Fintype.card V : ℝ) * (laplacianPseudoInverse G).trace := by
    have hrewrite :
        ∑ i : V, ∑ j : V, effectiveResistance G i j =
          ∑ i : V, ∑ j : V, (laplacianPseudoInverse G i i + laplacianPseudoInverse G j j -
            2 * laplacianPseudoInverse G i j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        effectiveResistance_eq_entries G i j
    rw [hrewrite]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_laplacianPseudoInverse_row, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have htr : ∑ i : V, laplacianPseudoInverse G i i = (laplacianPseudoInverse G).trace := rfl
    rw [htr]
    ring
  rw [effectiveGraphResistance, hsum]
  ring

/-- Equation (2) of `arXiv:2302.12628`: `R_G(G) = N * ∑_{λ_k > 0} 1 / λ_k`. -/
theorem effectiveGraphResistance_eq_card_mul_sum_inv_pos_eigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    effectiveGraphResistance G =
      (Fintype.card V : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
          ((G.isHermitian_lapMatrix ℝ).eigenvalues i)⁻¹ := by
  rw [effectiveGraphResistance_eq_card_mul_trace,
    trace_laplacianPseudoInverse_eq_sum_inv_pos_eigenvalues]

/-- Ordered-eigenvalue form of Equation (2) for a connected graph `G`: letting `λ` be the
non-increasing spectrum `eigenvalues₀` of `G.lapMatrix ℝ`, the single zero eigenvalue sits at the
last index `N - 1`, and `R_G(G) = N * ∑_{k : k.val + 1 < N} (λ k)⁻¹`. -/
theorem effectiveGraphResistance_eq_card_mul_sum_inv_eigenvalues₀ {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    effectiveGraphResistance G =
      (Fintype.card V : ℝ) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ k.1 + 1 < Fintype.card V),
          ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ k)⁻¹ := by
  let hH := G.isHermitian_lapMatrix ℝ
  have hN_pos : 0 < Fintype.card V := by
    have := hconn.nonempty
    exact Fintype.card_pos
  have hmult : Multiset.map hH.eigenvalues Finset.univ.val =
      Multiset.map hH.eigenvalues₀ Finset.univ.val := by
    have h1 := hH.roots_charpoly_eq_eigenvalues
    have h2 := hH.roots_charpoly_eq_eigenvalues₀
    have hEq := h1.symm.trans h2
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hEq
  have hnonneg : ∀ k : Fin (Fintype.card V), 0 ≤ hH.eigenvalues₀ k := by
    intro k
    have hmem : hH.eigenvalues₀ k ∈ Multiset.map hH.eigenvalues Finset.univ.val := by
      rw [hmult]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    rw [← hi]
    exact (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues_nonneg i
  have hlast_zero : hH.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt hN_pos one_pos⟩ = 0 := by
    by_contra hne
    have hpos_last : 0 < hH.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt hN_pos one_pos⟩ :=
      lt_of_le_of_ne (hnonneg _) (Ne.symm hne)
    have hall_pos₀ : ∀ k : Fin (Fintype.card V), 0 < hH.eigenvalues₀ k := fun k ↦
      lt_of_lt_of_le hpos_last
        (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt)))
    have hall_pos : ∀ i : V, 0 < hH.eigenvalues i := by
      intro i
      have hmem : hH.eigenvalues i ∈ Multiset.map hH.eigenvalues₀ Finset.univ.val := by
        rw [← hmult]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp hmem
      rw [← hk]
      exact hall_pos₀ k
    have hdet_ne : (G.lapMatrix ℝ).det ≠ 0 := by
      rw [hH.det_eq_prod_eigenvalues]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hall_pos i).ne'
    have := hconn.nonempty
    exact hdet_ne (G.det_lapMatrix_eq_zero (R := ℝ))
  have hsum_all : ∑ i : V, (hH.eigenvalues i)⁻¹ =
      ∑ k : Fin (Fintype.card V), (hH.eigenvalues₀ k)⁻¹ := by
    have hmap := congrArg (Multiset.map Inv.inv) hmult
    have hsum := congrArg Multiset.sum hmap
    simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using hsum
  rw [effectiveGraphResistance_eq_card_mul_trace, laplacianPseudoInverse,
    Matrix.covariancePseudoInverse_of_posSemidef (G.posSemidef_lapMatrix (R := ℝ)),
    hH.trace_cfc (fun x : ℝ ↦ x⁻¹)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hsum_all]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  rw [Finset.mem_filter] at hk
  push Not at hk
  have hk_eq : k = ⟨Fintype.card V - 1, Nat.sub_lt hN_pos one_pos⟩ := by
    apply Fin.ext
    change k.1 = Fintype.card V - 1
    have hlt := k.isLt
    have hge := hk (Finset.mem_univ k)
    omega
  rw [hk_eq, hlast_zero, _root_.inv_zero]

/-- Graph isomorphisms preserve effective graph resistance. -/
theorem effectiveGraphResistance_iso [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    effectiveGraphResistance G = effectiveGraphResistance H := by
  unfold effectiveGraphResistance
  congr 1
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (effectiveResistance_iso e i j).symm

/-- For the complete graph `K_N` (`N ≥ 1`), the effective graph resistance equals `N - 1`. -/
theorem effectiveGraphResistance_top [Nonempty V] :
    effectiveGraphResistance (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) - 1 := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
  let Q := (⊤ : SimpleGraph V).lapMatrix ℝ
  have hQ_apply : ∀ u v : V, Q u v = (if u = v then (Fintype.card V : ℝ) else 0) - 1 := by
    intro u v
    simp only [Q, SimpleGraph.lapMatrix_top, Matrix.sub_apply, Matrix.natCast_apply,
      Matrix.of_apply, Pi.one_apply]
    split_ifs <;> simp
  have hQ_sq : Q * Q = (Fintype.card V : ℝ) • Q := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hQ_apply i j]
    simp_rw [hQ_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsplit :
          ∑ k : V, ((if i = k then (Fintype.card V : ℝ) else 0) - 1) *
            ((if k = i then (Fintype.card V : ℝ) else 0) - 1) =
          ∑ k : V, ((if k = i then ((Fintype.card V : ℝ) - 1) ^ 2 - 1 else 0) + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte]; ring
        · have hik : i ≠ k := Ne.symm hki
          simp only [hki, hik, ↓reduceIte]; ring
      rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    · simp only [hij, ↓reduceIte]
      have hsplit :
          ∑ k : V, ((if i = k then (Fintype.card V : ℝ) else 0) - 1) *
            ((if k = j then (Fintype.card V : ℝ) else 0) - 1) =
          ∑ k : V, ((if k = i then -(Fintype.card V : ℝ) else 0) +
            (if k = j then -(Fintype.card V : ℝ) else 0) + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp only [hij, ↓reduceIte]; ring
        · by_cases hkj : k = j
          · subst hkj; simp only [hij, hki, ↓reduceIte]; ring
          · have hik : i ≠ k := Ne.symm hki
            simp only [hki, hkj, hik, ↓reduceIte]; ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
  have hpinv : laplacianPseudoInverse (⊤ : SimpleGraph V) =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ • Q := by
    have hQ_psd : Q.PosSemidef := (⊤ : SimpleGraph V).posSemidef_lapMatrix (R := ℝ)
    have hQ_herm : Q.IsHermitian := hQ_psd.isHermitian
    symm
    refine Matrix.eq_covariancePseudoInverse_of_penrose hQ_psd ?_ ?_ ?_ ?_
    · rw [Matrix.mul_smul, Matrix.smul_mul, hQ_sq, Matrix.smul_mul, hQ_sq, smul_smul, smul_smul]
      have hc : ((Fintype.card V : ℝ) ^ 2)⁻¹ * (Fintype.card V : ℝ) *
          (Fintype.card V : ℝ) = 1 := by
        field_simp
      rw [hc, one_smul]
    · change (((Fintype.card V : ℝ) ^ 2)⁻¹ • Q) * Q * (((Fintype.card V : ℝ) ^ 2)⁻¹ • Q) =
        ((Fintype.card V : ℝ) ^ 2)⁻¹ • Q
      simp only [Matrix.smul_mul, Matrix.mul_smul, hQ_sq, smul_smul]
      congr 1
      field_simp
    · rw [Matrix.mul_smul, hQ_sq, smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        star_trivial, hQ_herm.eq]
    · rw [Matrix.smul_mul, hQ_sq, smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        star_trivial, hQ_herm.eq]
  rw [effectiveGraphResistance_eq_card_mul_trace, hpinv, Matrix.trace_smul, smul_eq_mul]
  have htrQ : Q.trace = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, hQ_apply, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [htrQ]
  field_simp

/-- **Foster's first theorem** for connected simple graphs: the sum of pairwise effective
resistances over all edges equals `N - 1`. -/
theorem foster_first_theorem {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (if G.Adj i j then effectiveResistance G i j else 0) =
      (Fintype.card V : ℝ) - 1 := by
  have hsum :
      ∑ i : V, ∑ j : V, (if G.Adj i j then effectiveResistance G i j else 0) =
        2 * (G.lapMatrix ℝ * laplacianPseudoInverse G).trace := by
    have h1 :
        ∑ i : V, ∑ j : V, (if G.Adj i j then effectiveResistance G i j else 0) =
          ∑ i : V, ∑ j : V, (if G.Adj i j then
            laplacianPseudoInverse G i i + laplacianPseudoInverse G j j -
              2 * laplacianPseudoInverse G i j else 0) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        split_ifs
        · exact effectiveResistance_eq_entries G i j
        · rfl
    rw [h1]
    have hsplit :
        ∀ i : V,
          ∑ j : V, (if G.Adj i j then
              laplacianPseudoInverse G i i + laplacianPseudoInverse G j j -
                2 * laplacianPseudoInverse G i j else 0) =
            (G.degree i : ℝ) * laplacianPseudoInverse G i i +
              (∑ j : V, if G.Adj i j then laplacianPseudoInverse G j j else 0) -
              2 * ∑ j : V, if G.Adj i j then laplacianPseudoInverse G i j else 0 := by
      intro i
      have hterm :
          ∑ j : V, (if G.Adj i j then
              laplacianPseudoInverse G i i + laplacianPseudoInverse G j j -
                2 * laplacianPseudoInverse G i j else 0) =
            ∑ j : V, ((if G.Adj i j then laplacianPseudoInverse G i i else 0) +
              (if G.Adj i j then laplacianPseudoInverse G j j else 0) -
              2 * (if G.Adj i j then laplacianPseudoInverse G i j else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdeg : ∑ j : V, (if G.Adj i j then laplacianPseudoInverse G i i else 0) =
          (G.degree i : ℝ) * laplacianPseudoInverse G i i := by
        rw [G.degree_eq_sum_if_adj (R := ℝ) i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hdeg]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmid :
        ∑ i : V, ∑ j : V, (if G.Adj i j then laplacianPseudoInverse G j j else 0) =
          ∑ i : V, (G.degree i : ℝ) * laplacianPseudoInverse G i i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [G.degree_eq_sum_if_adj (R := ℝ) j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadj : G.Adj i j ↔ G.Adj j i := G.adj_comm i j
      simp only [hadj]
      split_ifs <;> simp
    rw [hmid]
    have htr :
        (G.lapMatrix ℝ * laplacianPseudoInverse G).trace =
          ∑ i : V, ((G.degree i : ℝ) * laplacianPseudoInverse G i i -
            ∑ j : V, if G.Adj i j then laplacianPseudoInverse G i j else 0) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, SimpleGraph.lapMatrix,
        Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
        SimpleGraph.adjMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · exact laplacianPseudoInverse_symm_apply G j i
      · rfl
    rw [htr, Finset.sum_sub_distrib]
    ring
  rw [hsum, trace_lapMatrix_mul_laplacianPseudoInverse hconn]
  ring

end Papers.arxiv_2302_12628
