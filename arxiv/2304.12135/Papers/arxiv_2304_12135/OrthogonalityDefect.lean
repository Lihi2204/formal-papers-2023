module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Porter,
   "Strongly Reduced Lattice Bases", arXiv:2304.12135 (v1),
   https://arxiv.org/abs/2304.12135v1 (2023). Original paper copyright (c) 2023
   Christian Porter, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.HermiteConstant
public import PaperLib.NumberTheory.GeometryOfNumbers.OrthogonalityDefect
public import Papers.arxiv_2304_12135.DefectPolynomial
public import Papers.arxiv_2304_12135.StronglyReduced

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Orthogonality Defect Bounds, Rank-`n` Sublattices, and Critical Attainment

Main orthogonality defect theorem, explicit Blichfeldt upper bound, Korkine–Zolotarev (HKZ)
comparison, general rank-`n` sublattice reduction in ambient finite-dimensional real inner product
spaces (in particular `ℝ^m` with `n ≤ m`), critical-lattice optimality, and statement-clarification
counterexamples from Christian Porter, *Strongly Reduced Lattice Bases* (`arXiv:2304.12135v1`),
inside `namespace Papers.arxiv_2304_12135`.

## Main declarations

- **Minkowski's second theorem in Hermite-constant form on arbitrary inner product spaces**:
  `prod_euclideanSuccessiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq`,
  `prod_euclideanSuccessiveMin_sq_div_gsoVec_le_hermiteConstant_pow`.
- **Orthogonality defect upper bound and corollaries**:
  `IsStronglyReduced.prod_norm_sq_div_successiveMin_sq_le_strongDefectFactor`,
  `IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor`,
  `IsStronglyReduced.orthogonalityDefect_le_blichfeldt_mul_strongDefectFactor`,
  `IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_of_finrank_le_four`,
  `IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_mul_hkzDefectFactor`,
  `hermiteConstant_pow_mul_strongDefectFactor_lt_hkz`.
- **General rank-`n` discrete sublattices in ambient spaces `E` (including `ℝ^m` for `n ≤ m`)**:
  `ambientSpan`, `restrictToAmbientSpan`, `sublatticeSuccessiveMin`,
  `sublatticeSuccessiveMin_le_iff`, `IsStronglyReducedRank`, `isStronglyReducedRank_def`,
  `isStronglyReducedRank_iff`, `exists_isStronglyReducedRank`, `exists_gl_isStronglyReducedRank`,
  `IsStronglyReducedRank.norm_sq_le_max_mul_successiveMin_sq`,
  `IsStronglyReducedRank.norm_eq_successiveMin_of_lt_four`,
  `IsStronglyReducedRank.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor`,
  `IsStronglyReducedRank.orthogonalityDefect_le_blichfeldt_mul_strongDefectFactor`.
- **Critical-lattice optimality**:
  `exists_covolume_one_forall_basis_hermiteConstant_pow_le_orthogonalityDefect`,
  `exists_stronglyReduced_orthogonalityDefect_eq_hermiteConstant_pow_of_le_four`.
- **Statement-clarification counterexamples**:
  `d4LatticeMatrix`, `d4Lattice`, `errata_literal_theorem2_counterexample_d4`,
  `errata_intermediate_max_prod_gt_strongDefectFactor_rank_six`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.12135v1`):
- General rank-`n` lattices in `ℝ^m` and reduction to full rank (lines 58–62, 99):
  `ambientSpan`, `restrictToAmbientSpan`, `sublatticeSuccessiveMin`,
  `sublatticeSuccessiveMin_le_iff`, `IsStronglyReducedRank`, `exists_isStronglyReducedRank`,
  `exists_gl_isStronglyReducedRank`, `IsStronglyReducedRank.norm_sq_le_max_mul_successiveMin_sq`,
  `IsStronglyReducedRank.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor`.
- `\label{orthogonalitydefect}` and its proof (lines 91–97, 132–167):
  `prod_euclideanSuccessiveMin_sq_div_gsoVec_le_hermiteConstant_pow`,
  `IsStronglyReduced.prod_norm_sq_div_successiveMin_sq_le_strongDefectFactor`,
  `IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor`,
  `IsStronglyReduced.orthogonalityDefect_le_blichfeldt_mul_strongDefectFactor`.
- HKZ comparison and critical-lattice optimality remark (lines 168–172):
  `IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_mul_hkzDefectFactor`,
  `hermiteConstant_pow_mul_strongDefectFactor_lt_hkz`,
  `exists_covolume_one_forall_basis_hermiteConstant_pow_le_orthogonalityDefect`,
  `exists_stronglyReduced_orthogonalityDefect_eq_hermiteConstant_pow_of_le_four`.

## Formalization Notes

- In the displayed formula of `\label{orthogonalitydefect}` (line 94) and the summary definition of
  $f_S(n)$ (line 172) of `arXiv:2304.12135v1`, the product $\prod_{j=\alpha_n}^n
  (\frac{n - \alpha_n + 1}{4} + \frac{i}{16})$ contains an unbound index $i$, starts at
  $j = \alpha_n$ rather than $j = \alpha_n + 1$, and writes $n - \alpha_n + 1$ rather than
  $\alpha_n + 1$. `errata_literal_theorem2_counterexample_d4` shows on a strongly reduced basis of
  the root lattice $D_4 \subseteq \mathbb{R}^4$ (where $\Delta(B) \ge 4$ and $\gamma_4^4 < 6$) that
  both literal readings ($i = j - \alpha_4$ and $i = j$) fail at $n = 4$, whereas the corrected
  product `strongDefectFactor 4 = 1` holds with equality.
- In lines 139 and 143 of `arXiv:2304.12135v1`, applying $\max(1, (i - k_i) / 4 + k_i / 16)$ across
  all indices $1 \le i \le n$ rather than restricting to the strict-excess subset
  $\{i : \|\mathbf{b}_i\| > \lambda_i\}$ yields $15 / 8 > 105 / 64 = f_S(6)$ on a strongly reduced
  basis of $\mathbb{Z} \oplus D_5^* \subseteq \mathbb{R}^6$
  (`errata_intermediate_max_prod_gt_strongDefectFactor_rank_six`).
-/

public section

open MeasureTheory Module Set Submodule ZLattice
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2304_12135

/-! ## Minkowski's Second Theorem and Orthogonality Defect Bound (Full-Rank Spaces) -/

section FullRankDefect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Minkowski's second theorem in Hermite-constant form on arbitrary finite-dimensional real inner
product spaces**: for every full discrete `ℤ`-lattice `L ⊆ E` of dimension `n = finrank ℝ E`,
`∏ i, λᵢ(L)² ≤ γₙⁿ · covol(L)²`. -/
theorem prod_euclideanSuccessiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    (∏ i : Fin (Module.finrank ℝ E), euclideanSuccessiveMin L i ^ 2) ≤
      hermiteConstant (Module.finrank ℝ E) ^ Module.finrank ℝ E *
        ZLattice.covolume L volume ^ 2 := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    mapLinearIsometryEquiv e L
  have hmin := prod_successiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq (Module.finrank ℝ E) L'
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    e.toLinearEquiv.finrank_eq
  have hprod :
      (∏ i : Fin (Module.finrank ℝ E), euclideanSuccessiveMin L i ^ 2) =
        ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
          ZLattice.successiveMin L' (ConvexBody.euclideanUnitBall (Module.finrank ℝ E)) j ^ 2 := by
    rw [← Equiv.prod_comp (finCongr hdim)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← euclideanSuccessiveMin_euclideanSpace_eq L']
    change euclideanSuccessiveMin L i ^ 2 =
      euclideanSuccessiveMin (mapLinearIsometryEquiv e L) (Fin.cast hdim i) ^ 2
    rw [euclideanSuccessiveMin_mapLinearIsometryEquiv_cast e L i]
  rw [hprod]
  simpa only [L', covolume_mapLinearIsometryEquiv] using hmin

/-- Gram–Schmidt ratio form of Minkowski's second theorem (coordinate-free, requiring no ambient
`MeasureSpace`): for every `ℤ`-basis `b` of a full discrete `ℤ`-lattice `L ⊆ E`,
`∏ i, λᵢ(L)² / ‖bᵢ*‖² ≤ γₙⁿ`. -/
theorem prod_euclideanSuccessiveMin_sq_div_gsoVec_le_hermiteConstant_pow
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    (∏ i : Fin (Module.finrank ℝ E),
      euclideanSuccessiveMin L i ^ 2 / ‖gsoVec (fun j ↦ (b j : E)) i‖ ^ 2) ≤
      hermiteConstant (Module.finrank ℝ E) ^ Module.finrank ℝ E := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    mapLinearIsometryEquiv e L
  let b' := basisMapLinearIsometryEquiv e b
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    e.toLinearEquiv.finrank_eq
  have hnum :
      (∏ i : Fin (Module.finrank ℝ E), euclideanSuccessiveMin L i ^ 2) =
        ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
          ZLattice.successiveMin L' (ConvexBody.euclideanUnitBall (Module.finrank ℝ E)) j ^ 2 := by
    rw [← Equiv.prod_comp (finCongr hdim)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← euclideanSuccessiveMin_euclideanSpace_eq L']
    change euclideanSuccessiveMin L i ^ 2 =
      euclideanSuccessiveMin (mapLinearIsometryEquiv e L) (Fin.cast hdim i) ^ 2
    rw [euclideanSuccessiveMin_mapLinearIsometryEquiv_cast e L i]
  have hgram :
      Matrix.gram ℝ (fun j ↦ (b' j : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
        (Matrix.gram ℝ (fun i ↦ (b i : E))).reindex (finCongr hdim) (finCongr hdim) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
      finCongr_apply, b', coe_basisMapLinearIsometryEquiv_apply, e.inner_map_map]
  have hden :
      (∏ i : Fin (Module.finrank ℝ E), ‖gsoVec (fun j ↦ (b j : E)) i‖ ^ 2) =
        ZLattice.covolume L' volume ^ 2 := by
    rw [prod_gsoVec_norm_sq_eq_det_gram, ← Matrix.det_reindex_self (finCongr hdim), ← hgram,
      ← prod_gsoVec_norm_sq_eq_det_gram, prod_gsoVec_norm_sq_eq_covolume_sq L' b']
  rw [Finset.prod_div_distrib, hnum, hden]
  have hcov : 0 < ZLattice.covolume L' volume ^ 2 := sq_pos_of_pos (covolume_pos L' volume)
  rw [div_le_iff₀ hcov]
  exact prod_successiveMin_sq_le_hermiteConstant_pow_mul_covolume_sq (Module.finrank ℝ E) L'

/-- Product of squared length-to-successive-minimum ratios for a strongly reduced basis is bounded
above by the algebraic defect factor `f_S(n)`. -/
theorem IsStronglyReduced.prod_norm_sq_div_successiveMin_sq_le_strongDefectFactor
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b) :
    (∏ i : Fin (Module.finrank ℝ E), ‖(b i : E)‖ ^ 2 / euclideanSuccessiveMin L i ^ 2) ≤
      strongDefectFactor (Module.finrank ℝ E) := by
  classical
  let T : Finset (Fin (Module.finrank ℝ E)) :=
    Finset.univ.filter fun i ↦ euclideanSuccessiveMin L i < ‖(b i : E)‖
  have hprod_eq :
      (∏ i : Fin (Module.finrank ℝ E), ‖(b i : E)‖ ^ 2 / euclideanSuccessiveMin L i ^ 2) =
        ∏ i ∈ T, ‖(b i : E)‖ ^ 2 / euclideanSuccessiveMin L i ^ 2 := by
    symm
    refine Finset.prod_subset (Finset.subset_univ T) fun i _ hiT ↦ ?_
    have hle : ‖(b i : E)‖ ≤ euclideanSuccessiveMin L i := by
      simpa [T] using hiT
    have heq : ‖(b i : E)‖ = euclideanSuccessiveMin L i :=
      le_antisymm hle (hb.euclideanSuccessiveMin_le_norm i)
    have hpos : euclideanSuccessiveMin L i ≠ 0 := (euclideanSuccessiveMin_pos L i).ne'
    rw [heq, div_self (pow_ne_zero 2 hpos)]
  have hcard_eq : ∀ i : Fin (Module.finrank ℝ E),
      (T.filter (· < i)).card = strongExcessCount L b i := fun i ↦ by
    rw [strongExcessCount_def]
    congr 1
    ext j
    simp [T, and_comm]
  have hT_ge4 : ∀ i ∈ T, 4 ≤ (i : ℕ) := by
    intro i hiT
    have hlt : euclideanSuccessiveMin L i < ‖(b i : E)‖ := (Finset.mem_filter.mp hiT).2
    by_contra! hi4
    rw [hb.norm_eq_successiveMin_of_lt_four hi4] at hlt
    exact lt_irrefl _ hlt
  have hle_subset :
      (∏ i ∈ T, ‖(b i : E)‖ ^ 2 / euclideanSuccessiveMin L i ^ 2) ≤
        ∏ i ∈ T,
          ((((i : ℕ) : ℝ) + 1 - ((T.filter (· < i)).card : ℝ)) / 4 +
            ((T.filter (· < i)).card : ℝ) / 16) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun i hiT ↦ ?_
    have hlt : euclideanSuccessiveMin L i < ‖(b i : E)‖ := (Finset.mem_filter.mp hiT).2
    have hpos : 0 < euclideanSuccessiveMin L i ^ 2 :=
      sq_pos_of_pos (euclideanSuccessiveMin_pos L i)
    rw [hcard_eq i, div_le_iff₀ hpos]
    exact hb.norm_sq_le_of_lt hlt
  rw [hprod_eq]
  exact hle_subset.trans (prod_subset_le_strongDefectFactor T hT_ge4)

/-- **Orthogonality defect bound for strongly reduced bases**: every strongly reduced `ℤ`-basis `b`
of a full discrete `ℤ`-lattice `L` in an `n`-dimensional real inner product space satisfies
`Δ(b) ≤ γₙⁿ · f_S(n)`. -/
theorem IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b) :
    orthogonalityDefect (fun j ↦ (b j : E)) ≤
      hermiteConstant (Module.finrank ℝ E) ^ Module.finrank ℝ E *
        strongDefectFactor (Module.finrank ℝ E) := by
  have hsplit :
      orthogonalityDefect (fun j ↦ (b j : E)) =
        (∏ i : Fin (Module.finrank ℝ E),
          euclideanSuccessiveMin L i ^ 2 / ‖gsoVec (fun j ↦ (b j : E)) i‖ ^ 2) *
        (∏ i : Fin (Module.finrank ℝ E),
          ‖(b i : E)‖ ^ 2 / euclideanSuccessiveMin L i ^ 2) := by
    rw [orthogonalityDefect_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hlam : euclideanSuccessiveMin L i ^ 2 ≠ 0 :=
      pow_ne_zero 2 (euclideanSuccessiveMin_pos L i).ne'
    rw [div_mul_div_comm, mul_comm (euclideanSuccessiveMin L i ^ 2),
      mul_div_mul_right _ _ hlam]
  rw [hsplit]
  refine mul_le_mul
    (prod_euclideanSuccessiveMin_sq_div_gsoVec_le_hermiteConstant_pow L b)
    hb.prod_norm_sq_div_successiveMin_sq_le_strongDefectFactor
    (Finset.prod_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (pow_nonneg (hermiteConstant_pos _).le _)

/-- **Explicit Blichfeldt orthogonality defect bound**: substituting Blichfeldt's bound
`γₙ ≤ n / 8 + 6 / 5` into the orthogonality defect theorem yields
`Δ(b) ≤ (n / 8 + 6 / 5)ⁿ · f_S(n)` for every strongly reduced basis `b`. -/
theorem IsStronglyReduced.orthogonalityDefect_le_blichfeldt_mul_strongDefectFactor
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b) :
    orthogonalityDefect (fun j ↦ (b j : E)) ≤
      (((Module.finrank ℝ E : ℝ) / 8 + 6 / 5) ^ Module.finrank ℝ E) *
        strongDefectFactor (Module.finrank ℝ E) := by
  have hbl :
      hermiteConstant (Module.finrank ℝ E) ^ Module.finrank ℝ E ≤
        ((Module.finrank ℝ E : ℝ) / 8 + 6 / 5) ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (hermiteConstant_pos _).le
      (hermiteConstant_le_div_eight_add_six_fifths _) _
  have hf_nonneg : 0 ≤ strongDefectFactor (Module.finrank ℝ E) :=
    le_trans zero_le_one (one_le_strongDefectFactor _)
  exact hb.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor.trans
    (mul_le_mul_of_nonneg_right hbl hf_nonneg)

/-- In dimension `finrank ℝ E ≤ 4`, every strongly reduced basis satisfies `Δ(b) ≤ γₙⁿ`. -/
theorem IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_of_finrank_le_four
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b)
    (hdim : Module.finrank ℝ E ≤ 4) :
    orthogonalityDefect (fun j ↦ (b j : E)) ≤
      hermiteConstant (Module.finrank ℝ E) ^ Module.finrank ℝ E := by
  simpa [strongDefectFactor_eq_one_of_le_four hdim] using
    hb.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor

/-- Every strongly reduced basis also satisfies the HKZ orthogonality defect upper bound
`Δ(b) ≤ γₙⁿ · f_H(n)`. -/
theorem IsStronglyReduced.orthogonalityDefect_le_hermiteConstant_pow_mul_hkzDefectFactor
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b) :
    orthogonalityDefect (fun j ↦ (b j : E)) ≤
      hermiteConstant (Module.finrank ℝ E) ^ Module.finrank ℝ E *
        hkzDefectFactor (Module.finrank ℝ E) := by
  have hγ : 0 ≤ hermiteConstant (Module.finrank ℝ E) ^ Module.finrank ℝ E :=
    pow_nonneg (hermiteConstant_pos _).le _
  exact hb.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor.trans
    (mul_le_mul_of_nonneg_left (strongDefectFactor_le_hkzDefectFactor _) hγ)

/-- For every rank `n ≥ 2`, the strongly reduced orthogonality defect bound `γₙⁿ · f_S(n)` is
strictly sharper than the HKZ bound `γₙⁿ · f_H(n)`. -/
theorem hermiteConstant_pow_mul_strongDefectFactor_lt_hkz {n : ℕ} (hn : 2 ≤ n) :
    hermiteConstant n ^ n * strongDefectFactor n <
      hermiteConstant n ^ n * hkzDefectFactor n :=
  mul_lt_mul_of_pos_left (strongDefectFactor_lt_hkzDefectFactor hn)
    (pow_pos (hermiteConstant_pos n) n)

end FullRankDefect

/-! ## General Rank-`n` Discrete Sublattices in Ambient Inner Product Spaces (`ℝ^m`, `n ≤ m`) -/

section RankNSublatticesAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The real linear span of a `ℤ`-submodule `L ⊆ E`, viewed as a real subspace of `E`. -/
def ambientSpan (L : Submodule ℤ E) : Submodule ℝ E :=
  Submodule.span ℝ (L : Set E)

/-- Definitional unfolding of `ambientSpan`. -/
theorem ambientSpan_def (L : Submodule ℤ E) :
    ambientSpan L = Submodule.span ℝ (L : Set E) := (rfl)

/-- The `ℤ`-submodule `L` viewed inside its own real span `ambientSpan L`. -/
def restrictToAmbientSpan (L : Submodule ℤ E) : Submodule ℤ (ambientSpan L) :=
  L.comap ((ambientSpan L).subtype.restrictScalars ℤ)

/-- Definitional unfolding of `restrictToAmbientSpan`. -/
theorem restrictToAmbientSpan_def (L : Submodule ℤ E) :
    restrictToAmbientSpan L = L.comap ((ambientSpan L).subtype.restrictScalars ℤ) := (rfl)

/-- Membership in `restrictToAmbientSpan L` coincides with ambient membership in `L`. -/
@[simp, grind =]
theorem mem_restrictToAmbientSpan (L : Submodule ℤ E) (w : ambientSpan L) :
    w ∈ restrictToAmbientSpan L ↔ (w : E) ∈ L := (Iff.rfl)

/-- Canonical `ℤ`-linear equivalence identifying `L` with `restrictToAmbientSpan L`. -/
def equivRestrictToAmbientSpan (L : Submodule ℤ E) :
    L ≃ₗ[ℤ] restrictToAmbientSpan L where
  toFun x := ⟨⟨(x : E), Submodule.subset_span x.2⟩, x.2⟩
  invFun y := ⟨((y : ambientSpan L) : E), y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ambient vector evaluation of `equivRestrictToAmbientSpan`. -/
@[simp, grind =]
theorem coe_equivRestrictToAmbientSpan_apply (L : Submodule ℤ E) (x : L) :
    ((equivRestrictToAmbientSpan L x : ambientSpan L) : E) = (x : E) := (rfl)

end RankNSublatticesAlgebra

section RankNSublattices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Discreteness of `L` in `E` transfers to `restrictToAmbientSpan L` in `ambientSpan L`. -/
instance instDiscreteTopologyRestrictToAmbientSpan (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (restrictToAmbientSpan L) := by
  let f : restrictToAmbientSpan L → L := fun y ↦ ⟨((y : ambientSpan L) : E), y.2⟩
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ h
    have hval : (((y₁ : ambientSpan L) : E)) = (((y₂ : ambientSpan L) : E)) :=
      congrArg (fun x : L ↦ (x : E)) h
    exact Subtype.ext (Subtype.ext hval)
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp continuous_subtype_val
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- Every discrete `ℤ`-submodule `L ⊆ E` is a full `ℤ`-lattice in its real span `ambientSpan L`. -/
instance instIsZLatticeRestrictToAmbientSpan (L : Submodule ℤ E) [DiscreteTopology L] :
    IsZLattice ℝ (restrictToAmbientSpan L) where
  span_top := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ _
    refine Submodule.span_induction (p := fun u hu ↦
        (⟨u, hu⟩ : ambientSpan L) ∈
          Submodule.span ℝ (restrictToAmbientSpan L : Set (ambientSpan L)))
      ?_ ?_ ?_ ?_ hv
    · intro x hx
      exact Submodule.subset_span hx
    · exact Submodule.zero_mem _
    · intro x y hx hy hxm hym
      exact Submodule.add_mem _ hxm hym
    · intro a x hx hxm
      exact Submodule.smul_mem _ a hxm

omit [FiniteDimensional ℝ E] in
/-- If `L` admits a `ℤ`-basis `b : Module.Basis (Fin n) ℤ L` whose ambient vectors are
`ℝ`-linearly independent, then `ambientSpan L` has real dimension `n`. -/
theorem finrank_ambientSpan_eq_of_linearIndependent {n : ℕ} (L : Submodule ℤ E)
    (b : Module.Basis (Fin n) ℤ L) (hli : LinearIndependent ℝ (fun j ↦ (b j : E))) :
    Module.finrank ℝ (ambientSpan L) = n := by
  let v : Fin n → ambientSpan L := fun j ↦ ⟨(b j : E), Submodule.subset_span (b j).2⟩
  have hv_li : LinearIndependent ℝ v :=
    hli.of_comp (ambientSpan L).subtype
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx⟩ _
    refine Submodule.span_induction
      (p := fun u hu ↦ (⟨u, hu⟩ : ambientSpan L) ∈ Submodule.span ℝ (Set.range v))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      have hy_eq : (⟨y, Submodule.subset_span hy⟩ : ambientSpan L) =
          ∑ j : Fin n, (b.repr ⟨y, hy⟩ j : ℝ) • v j := by
        apply Subtype.ext
        have hsum := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
        rw [Submodule.coe_sum] at hsum
        rw [← hsum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [v, Int.cast_smul_eq_zsmul ℝ]
      rw [hy_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.zero_mem _
    · intro x y hx hy hxm hym
      exact Submodule.add_mem _ hxm hym
    · intro a x hx hxm
      exact Submodule.smul_mem _ a hxm
  let B := Module.Basis.mk hv_li hv_span
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- Transport of a rank-`n` `ℤ`-basis `b` of `L` to a full-rank `ℤ`-basis of
`restrictToAmbientSpan L`. -/
noncomputable def basisRestrictToAmbientSpan (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L) :
    Module.Basis (Fin (Module.finrank ℝ (ambientSpan L))) ℤ (restrictToAmbientSpan L) :=
  (b.map (equivRestrictToAmbientSpan L)).reindex (finCongr hn.symm)

omit [FiniteDimensional ℝ E] in
/-- Ambient vector evaluation of `basisRestrictToAmbientSpan`. -/
@[simp, grind =]
theorem coe_basisRestrictToAmbientSpan_apply (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L)
    (j : Fin (Module.finrank ℝ (ambientSpan L))) :
    (((basisRestrictToAmbientSpan L hn b j : restrictToAmbientSpan L) : ambientSpan L) : E) =
      (b (Fin.cast hn j) : E) := by
  simp [basisRestrictToAmbientSpan]

/-- The `i`-th Euclidean successive minimum of a rank-`n` discrete sublattice `L ⊆ E` (with
`finrank ℝ (ambientSpan L) = n`). -/
noncomputable def sublatticeSuccessiveMin (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (i : Fin n) : ℝ :=
  euclideanSuccessiveMin (restrictToAmbientSpan L) (Fin.cast hn.symm i)

/-- Definitional unfolding of `sublatticeSuccessiveMin`. -/
theorem sublatticeSuccessiveMin_def (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (i : Fin n) :
    sublatticeSuccessiveMin L hn i =
      euclideanSuccessiveMin (restrictToAmbientSpan L) (Fin.cast hn.symm i) := (rfl)

/-- Ambient ball characterization of `sublatticeSuccessiveMin`: for `0 ≤ t`,
`λᵢ(L) ≤ t` if and only if `L` contains `i + 1` `ℝ`-linearly independent vectors in `E` of Euclidean
norm at most `t`. -/
theorem sublatticeSuccessiveMin_le_iff (L : Submodule ℤ E) [DiscreteTopology L] {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) {i : Fin n} {t : ℝ} (ht : 0 ≤ t) :
    sublatticeSuccessiveMin L hn i ≤ t ↔
      ∃ v : Fin (i.1 + 1) → E, LinearIndependent ℝ v ∧ ∀ j, v j ∈ L ∧ ‖v j‖ ≤ t := by
  rw [sublatticeSuccessiveMin_def, euclideanSuccessiveMin_le_iff (restrictToAmbientSpan L) ht]
  constructor
  · rintro ⟨w, hw_li, hw⟩
    refine ⟨fun j ↦ (w j : E),
      hw_li.map' (ambientSpan L).subtype (Submodule.ker_subtype _),
      fun j ↦ ⟨(hw j).1, (hw j).2⟩⟩
  · rintro ⟨v, hv_li, hv⟩
    refine ⟨fun j ↦ ⟨v j, Submodule.subset_span (hv j).1⟩,
      hv_li.of_comp (ambientSpan L).subtype,
      fun j ↦ ⟨(hv j).1, (hv j).2⟩⟩

/-- Strong reduction for a rank-`n` `ℤ`-basis `b` of a discrete sublattice `L ⊆ E` (with
`finrank ℝ (ambientSpan L) = n`, covering `L ⊆ ℝ^m` with `n ≤ m`). -/
def IsStronglyReducedRank (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L) : Prop :=
  (∃ (v : Fin n → E) (x : Fin n → Fin n → ℤ),
    LinearIndependent ℝ v ∧
    (∀ i, v i = ∑ j : Fin n, x i j • (b j : E)) ∧
    (∀ i, ‖v i‖ = sublatticeSuccessiveMin L hn i) ∧
    (∀ i, x i i ≠ 0) ∧
    (∀ i j, i < j → x i j = 0)) ∧
  (∀ (i : Fin n) (x : Fin n → ℤ),
    ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖)

/-- Definitional unfolding of `IsStronglyReducedRank`. -/
theorem isStronglyReducedRank_def (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L) :
    IsStronglyReducedRank L hn b =
      ((∃ (v : Fin n → E) (x : Fin n → Fin n → ℤ),
        LinearIndependent ℝ v ∧
        (∀ i, v i = ∑ j : Fin n, x i j • (b j : E)) ∧
        (∀ i, ‖v i‖ = sublatticeSuccessiveMin L hn i) ∧
        (∀ i, x i i ≠ 0) ∧
        (∀ i j, i < j → x i j = 0)) ∧
      (∀ (i : Fin n) (x : Fin n → ℤ),
        ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖)) := (rfl)

/-- Equivalence between `IsStronglyReducedRank L hn b` in the ambient space `E` and full-rank
`IsStronglyReduced` on `restrictToAmbientSpan L` inside `ambientSpan L`. -/
theorem isStronglyReducedRank_iff (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L) :
    IsStronglyReducedRank L hn b ↔
      IsStronglyReduced (restrictToAmbientSpan L) (basisRestrictToAmbientSpan L hn b) := by
  rw [isStronglyReducedRank_def, isStronglyReduced_iff]
  constructor
  · rintro ⟨⟨v, x, hv_li, hv_eq, hv_norm, hx_diag, hx_tri⟩, hcoset⟩
    have hv_mem : ∀ i, v i ∈ ambientSpan L := fun i ↦ by
      rw [hv_eq i]
      exact Submodule.subset_span (L.sum_mem fun j _ ↦ L.smul_mem (x i j) (b j).2)
    refine ⟨⟨fun i ↦ ⟨v (Fin.cast hn i), hv_mem (Fin.cast hn i)⟩,
        fun i j ↦ x (Fin.cast hn i) (Fin.cast hn j), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (hv_li.comp _ (Fin.cast_injective hn)).of_comp (ambientSpan L).subtype
    · intro i
      apply Subtype.ext
      dsimp only
      rw [hv_eq (Fin.cast hn i), Submodule.coe_sum]
      rw [← Equiv.sum_comp (finCongr hn) fun k ↦ x (Fin.cast hn i) k • (b k : E)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [coe_basisRestrictToAmbientSpan_apply]
    · intro i
      dsimp only
      change ‖v (Fin.cast hn i)‖ = _
      rw [hv_norm (Fin.cast hn i), sublatticeSuccessiveMin_def]
      simp
    · exact fun i ↦ hx_diag (Fin.cast hn i)
    · exact fun i j hij ↦ hx_tri _ _ hij
    · intro i z
      let iN : Fin n := Fin.cast hn i
      let zN : Fin n → ℤ := fun k ↦ z (Fin.cast hn.symm k)
      have hsum :
          (((basisRestrictToAmbientSpan L hn b i : _) : ambientSpan L) : E) +
            ∑ j ∈ Finset.Iio i,
              z j • (((basisRestrictToAmbientSpan L hn b j : _) : ambientSpan L) : E) =
            (b iN : E) + ∑ k ∈ Finset.Iio iN, zN k • (b k : E) := by
        rw [coe_basisRestrictToAmbientSpan_apply]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ Fin.cast hn j)
          (fun j hj ↦ by
            have hj' : j < i := Finset.mem_Iio.mp hj
            exact Finset.mem_Iio.mpr (Fin.lt_def.mpr hj'))
          (fun _ _ _ _ h ↦ Fin.cast_injective hn h)
          (fun k hk ↦ by
            have hk' : k < iN := Finset.mem_Iio.mp hk
            exact ⟨Fin.cast hn.symm k, Finset.mem_Iio.mpr (Fin.lt_def.mpr hk'), by simp⟩)
          fun j _ ↦ ?_
        simp [zN, coe_basisRestrictToAmbientSpan_apply]
      have hcoe :
          ‖((basisRestrictToAmbientSpan L hn b i : _) : ambientSpan L) +
              ∑ j ∈ Finset.Iio i,
                z j • ((basisRestrictToAmbientSpan L hn b j : _) : ambientSpan L)‖ =
            ‖(b iN : E) + ∑ k ∈ Finset.Iio iN, zN k • (b k : E)‖ := by
        rw [← Submodule.norm_coe]
        congr 1
        rw [Submodule.coe_add, Submodule.coe_sum, ← hsum]
        congr 1
      have hbi :
          ‖((basisRestrictToAmbientSpan L hn b i : _) : ambientSpan L)‖ = ‖(b iN : E)‖ := by
        rw [← Submodule.norm_coe, coe_basisRestrictToAmbientSpan_apply]
      rw [hbi, hcoe]
      exact hcoset iN zN
  · rintro ⟨⟨w, y, hw_li, hw_eq, hw_norm, hy_diag, hy_tri⟩, hcoset⟩
    refine ⟨⟨fun i ↦ (w (Fin.cast hn.symm i) : E),
        fun i j ↦ y (Fin.cast hn.symm i) (Fin.cast hn.symm j), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (hw_li.comp _ (Fin.cast_injective hn.symm)).map' (ambientSpan L).subtype
        (Submodule.ker_subtype _)
    · intro i
      dsimp only
      have hsub := congrArg Subtype.val (hw_eq (Fin.cast hn.symm i))
      rw [Submodule.coe_sum] at hsub
      rw [hsub, ← Equiv.sum_comp (finCongr hn) fun k ↦
        y (Fin.cast hn.symm i) (Fin.cast hn.symm k) • (b k : E)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [coe_basisRestrictToAmbientSpan_apply]
    · intro i
      dsimp only
      rw [sublatticeSuccessiveMin_def, ← hw_norm (Fin.cast hn.symm i)]
      rfl
    · exact fun i ↦ hy_diag (Fin.cast hn.symm i)
    · exact fun i j hij ↦ hy_tri _ _ hij
    · intro i z
      let iW : Fin (Module.finrank ℝ (ambientSpan L)) := Fin.cast hn.symm i
      let zW : Fin (Module.finrank ℝ (ambientSpan L)) → ℤ := fun j ↦ z (Fin.cast hn j)
      have hle := hcoset iW zW
      have hbi :
          ‖((basisRestrictToAmbientSpan L hn b iW : _) : ambientSpan L)‖ = ‖(b i : E)‖ := by
        rw [← Submodule.norm_coe, coe_basisRestrictToAmbientSpan_apply]
        simp [iW]
      have hsum :
          ∑ j ∈ Finset.Iio iW,
              zW j • (((basisRestrictToAmbientSpan L hn b j : _) : ambientSpan L) : E) =
            ∑ k ∈ Finset.Iio i, z k • (b k : E) := by
        refine Finset.sum_bij (fun j _ ↦ Fin.cast hn j)
          (fun j hj ↦ by
            have hj' : j < iW := Finset.mem_Iio.mp hj
            exact Finset.mem_Iio.mpr (Fin.lt_def.mpr hj'))
          (fun _ _ _ _ h ↦ Fin.cast_injective hn h)
          (fun k hk ↦ by
            have hk' : k < i := Finset.mem_Iio.mp hk
            exact ⟨Fin.cast hn.symm k, Finset.mem_Iio.mpr (Fin.lt_def.mpr hk'), by simp⟩)
          fun j _ ↦ ?_
        simp [zW, coe_basisRestrictToAmbientSpan_apply]
      have hcoe :
          ‖((basisRestrictToAmbientSpan L hn b iW : _) : ambientSpan L) +
              ∑ j ∈ Finset.Iio iW,
                zW j • ((basisRestrictToAmbientSpan L hn b j : _) : ambientSpan L)‖ =
            ‖(b i : E) + ∑ k ∈ Finset.Iio i, z k • (b k : E)‖ := by
        rw [← Submodule.norm_coe]
        congr 1
        rw [Submodule.coe_add, Submodule.coe_sum, coe_basisRestrictToAmbientSpan_apply, ← hsum]
        have hcast : Fin.cast hn iW = i := by simp [iW]
        rw [hcast]
        rfl
      rwa [hbi, hcoe] at hle

omit [FiniteDimensional ℝ E] in
/-- Orthogonality defect of a rank-`n` basis `b` of `L ⊆ E` equals the orthogonality defect of
its restriction `basisRestrictToAmbientSpan L hn b` in `ambientSpan L`. -/
theorem orthogonalityDefect_basisRestrictToAmbientSpan (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L) :
    orthogonalityDefect
      (fun j ↦ ((basisRestrictToAmbientSpan L hn b j : restrictToAmbientSpan L) : ambientSpan L)) =
      orthogonalityDefect (fun j ↦ (b j : E)) := by
  rw [orthogonalityDefect_eq_prod_norm_sq_div_det_gram,
    orthogonalityDefect_eq_prod_norm_sq_div_det_gram]
  have hprod :
      (∏ j : Fin (Module.finrank ℝ (ambientSpan L)),
        ‖((basisRestrictToAmbientSpan L hn b j : _) : ambientSpan L)‖ ^ 2) =
      ∏ k : Fin n, ‖(b k : E)‖ ^ 2 := by
    rw [← Equiv.prod_comp (finCongr hn)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Submodule.norm_coe, coe_basisRestrictToAmbientSpan_apply]
    rfl
  have hgram :
      Matrix.gram ℝ (fun j ↦ ((basisRestrictToAmbientSpan L hn b j : _) : ambientSpan L)) =
        (Matrix.gram ℝ (fun k ↦ (b k : E))).reindex (finCongr hn.symm) (finCongr hn.symm) := by
    ext i j
    change inner ℝ
        (((basisRestrictToAmbientSpan L hn b i : _) : ambientSpan L) : E)
        (((basisRestrictToAmbientSpan L hn b j : _) : ambientSpan L) : E) =
      inner ℝ (b (Fin.cast hn i) : E) (b (Fin.cast hn j) : E)
    simp [coe_basisRestrictToAmbientSpan_apply]
  rw [hprod, hgram, Matrix.det_reindex_self]

/-- **Unconditional existence of strongly reduced bases for rank-`n` sublattices** in any ambient
finite-dimensional real inner product space `E` (in particular `ℝ^m` with `n ≤ m`). -/
theorem exists_isStronglyReducedRank (L : Submodule ℤ E) [DiscreteTopology L] {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) :
    ∃ b : Module.Basis (Fin n) ℤ L, IsStronglyReducedRank L hn b := by
  obtain ⟨bW, hbW⟩ := exists_isStronglyReduced (restrictToAmbientSpan L)
  let b : Module.Basis (Fin n) ℤ L :=
    (bW.map (equivRestrictToAmbientSpan L).symm).reindex (finCongr hn)
  have hrestr : basisRestrictToAmbientSpan L hn b = bW := by
    ext j
    simp [b, basisRestrictToAmbientSpan]
  exact ⟨b, (isStronglyReducedRank_iff L hn b).mpr (hrestr.symm ▸ hbW)⟩

/-- **Unimodular transformation to a strongly reduced basis for rank-`n` sublattices**: any
rank-`n` `ℤ`-basis `b₀` of `L ⊆ E` is `GL_n(ℤ)`-equivalent to a strongly reduced basis `b`. -/
theorem exists_gl_isStronglyReducedRank (L : Submodule ℤ E) [DiscreteTopology L] {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b₀ : Module.Basis (Fin n) ℤ L) :
    ∃ (U : GL (Fin n) ℤ) (b : Module.Basis (Fin n) ℤ L),
      (∀ j, (b j : E) = ∑ k, (U : Matrix _ _ ℤ) k j • (b₀ k : E)) ∧
        IsStronglyReducedRank L hn b := by
  obtain ⟨b, hb⟩ := exists_isStronglyReducedRank L hn
  let U : GL (Fin n) ℤ :=
    { val := b₀.toMatrix b
      inv := b.toMatrix b₀
      val_inv := b₀.toMatrix_mul_toMatrix_flip b
      inv_val := b.toMatrix_mul_toMatrix_flip b₀ }
  refine ⟨U, b, fun j ↦ ?_, hb⟩
  have hsum := congrArg Subtype.val (b₀.sum_repr (b j))
  rw [Submodule.coe_sum] at hsum
  exact hsum.symm.trans (Finset.sum_congr rfl fun k _ ↦ by
    rw [SetLike.val_smul, ← b₀.toMatrix_apply])

/-- Count of strict-excess preceding indices `j < i` for a rank-`n` basis `b` of `L ⊆ E`. -/
noncomputable def strongExcessCountRank (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L) (i : Fin n) : ℕ :=
  ((Finset.Iio i).filter fun j ↦ sublatticeSuccessiveMin L hn j < ‖(b j : E)‖).card

/-- Definitional unfolding of `strongExcessCountRank`. -/
theorem strongExcessCountRank_def (L : Submodule ℤ E) {n : ℕ}
    (hn : Module.finrank ℝ (ambientSpan L) = n) (b : Module.Basis (Fin n) ℤ L) (i : Fin n) :
    strongExcessCountRank L hn b i =
      ((Finset.Iio i).filter fun j ↦ sublatticeSuccessiveMin L hn j < ‖(b j : E)‖).card := (rfl)

/-- **Successive-minima length bound for rank-`n` strongly reduced sublattice bases** in `E`
(in particular `L ⊆ ℝ^m` for `n ≤ m`). -/
theorem IsStronglyReducedRank.norm_sq_le_max_mul_successiveMin_sq {L : Submodule ℤ E}
    [DiscreteTopology L] {n : ℕ} {hn : Module.finrank ℝ (ambientSpan L) = n}
    {b : Module.Basis (Fin n) ℤ L} (hb : IsStronglyReducedRank L hn b) (i : Fin n) :
    ‖(b i : E)‖ ^ 2 ≤
      max 1 ((((i : ℕ) : ℝ) + 1 - (strongExcessCountRank L hn b i : ℝ)) / 4 +
        (strongExcessCountRank L hn b i : ℝ) / 16) * sublatticeSuccessiveMin L hn i ^ 2 := by
  have hbW := (isStronglyReducedRank_iff L hn b).mp hb
  let iW : Fin (Module.finrank ℝ (ambientSpan L)) := Fin.cast hn.symm i
  have hbound := hbW.norm_sq_le_max_mul_successiveMin_sq iW
  have hcount :
      strongExcessCount (restrictToAmbientSpan L) (basisRestrictToAmbientSpan L hn b) iW =
        strongExcessCountRank L hn b i := by
    rw [strongExcessCount_def, strongExcessCountRank_def]
    refine Finset.card_bij (fun j _ ↦ Fin.cast hn j)
      (fun j hj ↦ by
        obtain ⟨hji, hlt⟩ := Finset.mem_filter.mp hj
        have hji' : j < iW := Finset.mem_Iio.mp hji
        refine Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (Fin.lt_def.mpr hji'), ?_⟩
        rw [sublatticeSuccessiveMin_def]
        simpa [coe_basisRestrictToAmbientSpan_apply] using hlt)
      (fun _ _ _ _ h ↦ Fin.cast_injective hn h)
      (fun k hk ↦ by
        obtain ⟨hki, hlt⟩ := Finset.mem_filter.mp hk
        have hki' : k < i := Finset.mem_Iio.mp hki
        refine ⟨Fin.cast hn.symm k, Finset.mem_filter.mpr
          ⟨Finset.mem_Iio.mpr (Fin.lt_def.mpr hki'), ?_⟩, by simp⟩
        rw [sublatticeSuccessiveMin_def] at hlt
        change euclideanSuccessiveMin (restrictToAmbientSpan L) (Fin.cast hn.symm k) <
          ‖(((basisRestrictToAmbientSpan L hn b (Fin.cast hn.symm k) : _) : ambientSpan L) : E)‖
        simpa [coe_basisRestrictToAmbientSpan_apply] using hlt)
  have hbi : ‖((basisRestrictToAmbientSpan L hn b iW : _) : ambientSpan L)‖ = ‖(b i : E)‖ := by
    rw [← Submodule.norm_coe, coe_basisRestrictToAmbientSpan_apply]
    simp [iW]
  have hval : (iW : ℕ) = (i : ℕ) := rfl
  rw [hbi, hcount, hval, ← sublatticeSuccessiveMin_def] at hbound
  exact hbound

/-- **Four-vector exactness for rank-`n` strongly reduced sublattice bases**: `‖b i‖ = λᵢ(L)` for
all `(i : ℕ) < 4`. -/
theorem IsStronglyReducedRank.norm_eq_successiveMin_of_lt_four {L : Submodule ℤ E}
    [DiscreteTopology L] {n : ℕ} {hn : Module.finrank ℝ (ambientSpan L) = n}
    {b : Module.Basis (Fin n) ℤ L} (hb : IsStronglyReducedRank L hn b)
    {i : Fin n} (hi : (i : ℕ) < 4) :
    ‖(b i : E)‖ = sublatticeSuccessiveMin L hn i := by
  have hbW := (isStronglyReducedRank_iff L hn b).mp hb
  let iW : Fin (Module.finrank ℝ (ambientSpan L)) := Fin.cast hn.symm i
  have heq := hbW.norm_eq_successiveMin_of_lt_four (i := iW) hi
  have hbi : ‖((basisRestrictToAmbientSpan L hn b iW : _) : ambientSpan L)‖ = ‖(b i : E)‖ := by
    rw [← Submodule.norm_coe, coe_basisRestrictToAmbientSpan_apply]
    simp [iW]
  rw [hbi, ← sublatticeSuccessiveMin_def] at heq
  exact heq

/-- **Orthogonality defect bound for rank-`n` strongly reduced sublattice bases** in any ambient
finite-dimensional real inner product space `E` (in particular `ℝ^m` with `n ≤ m`). -/
theorem IsStronglyReducedRank.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor
    {L : Submodule ℤ E} [DiscreteTopology L] {n : ℕ} {hn : Module.finrank ℝ (ambientSpan L) = n}
    {b : Module.Basis (Fin n) ℤ L} (hb : IsStronglyReducedRank L hn b) :
    orthogonalityDefect (fun j ↦ (b j : E)) ≤
      hermiteConstant n ^ n * strongDefectFactor n := by
  have hbW := (isStronglyReducedRank_iff L hn b).mp hb
  have hbound := hbW.orthogonalityDefect_le_hermiteConstant_pow_mul_strongDefectFactor
  rw [orthogonalityDefect_basisRestrictToAmbientSpan L hn b, hn] at hbound
  exact hbound

/-- **Blichfeldt explicit orthogonality defect bound for rank-`n` strongly reduced sublattice
bases**: `Δ(b) ≤ (n / 8 + 6 / 5)ⁿ · f_S(n)`. -/
theorem IsStronglyReducedRank.orthogonalityDefect_le_blichfeldt_mul_strongDefectFactor
    {L : Submodule ℤ E} [DiscreteTopology L] {n : ℕ} {hn : Module.finrank ℝ (ambientSpan L) = n}
    {b : Module.Basis (Fin n) ℤ L} (hb : IsStronglyReducedRank L hn b) :
    orthogonalityDefect (fun j ↦ (b j : E)) ≤
      (((n : ℝ) / 8 + 6 / 5) ^ n) * strongDefectFactor n := by
  have hbW := (isStronglyReducedRank_iff L hn b).mp hb
  have hbound := hbW.orthogonalityDefect_le_blichfeldt_mul_strongDefectFactor
  rw [orthogonalityDefect_basisRestrictToAmbientSpan L hn b, hn] at hbound
  exact hbound

end RankNSublattices

/-! ## Critical-Lattice Optimality and Exact Attainment for `n ≤ 4` -/

section CriticalOptimality

/-- For every rank `n ≥ 1`, there exists a full discrete unimodular lattice `L ⊆ ℝ^n`
(`covol(L) = 1`) such that every `ℤ`-basis `b` of `L` has orthogonality defect at least `γₙⁿ`. -/
theorem exists_covolume_one_forall_basis_hermiteConstant_pow_le_orthogonalityDefect
    {n : ℕ} (hn : 0 < n) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L volume = 1 ∧
      ∀ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℤ L,
        hermiteConstant n ^ n ≤ orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨L, _, _, hcov, hmin⟩ :=
    exists_covolume_one_and_successiveMin_sq_eq_hermiteConstant hn
  refine ⟨L, inferInstance, inferInstance, hcov, fun b ↦ ?_⟩
  rw [orthogonalityDefect_eq_prod_norm_sq_div_covolume_sq L b, hcov, one_pow, div_one]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hconst : hermiteConstant n ^ n =
      ∏ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), hermiteConstant n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdim]
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (hermiteConstant_pos n).le) fun i _ ↦ ?_
  have hB_li := (b.ofZLatticeBasis ℝ L).linearIndependent
  have hbi_ne : (b i : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    rw [← b.ofZLatticeBasis_apply ℝ L i]
    exact hB_li.ne_zero i
  have hpos_dim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by omega
  have hle : euclideanSuccessiveMin L ⟨0, hpos_dim⟩ ≤ ‖(b i : EuclideanSpace ℝ (Fin n))‖ :=
    euclideanSuccessiveMin_zero_le_norm L hpos_dim (b i).2 hbi_ne
  have hsq : euclideanSuccessiveMin L ⟨0, hpos_dim⟩ ^ 2 ≤
      ‖(b i : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    pow_le_pow_left₀ (euclideanSuccessiveMin_nonneg L _) hle 2
  rw [euclideanSuccessiveMin_euclideanSpace_eq, hmin ⟨0, hpos_dim⟩] at hsq
  exact hsq

/-- For every rank `1 ≤ n ≤ 4`, there exists a full discrete unimodular lattice `L ⊆ ℝ^n` and a
strongly reduced basis `b` of `L` whose orthogonality defect equals `γₙⁿ` and is minimal among all
`ℤ`-bases of `L`. -/
theorem exists_stronglyReduced_orthogonalityDefect_eq_hermiteConstant_pow_of_le_four
    {n : ℕ} (hn0 : 0 < n) (hn4 : n ≤ 4) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℤ L),
      ZLattice.covolume L volume = 1 ∧
      IsStronglyReduced L b ∧
      orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin n))) = hermiteConstant n ^ n ∧
      ∀ b' : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℤ L,
        orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin n))) ≤
          orthogonalityDefect (fun j ↦ (b' j : EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨L, _, _, hcov, hmin⟩ :=
    exists_covolume_one_and_successiveMin_sq_eq_hermiteConstant hn0
  obtain ⟨b, hb⟩ := exists_isStronglyReduced L
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hdef_eq :
      orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin n))) = hermiteConstant n ^ n := by
    rw [orthogonalityDefect_eq_prod_norm_sq_div_covolume_sq L b, hcov, one_pow, div_one]
    have hterm :
        (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          ‖(b i : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
        ∏ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), hermiteConstant n := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi4 : (i : ℕ) < 4 := lt_of_lt_of_le (i.isLt.trans_eq hdim) hn4
      rw [hb.norm_eq_successiveMin_of_lt_four hi4, euclideanSuccessiveMin_euclideanSpace_eq, hmin i]
    rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdim]
  refine ⟨L, inferInstance, inferInstance, b, hcov, hb, hdef_eq, fun b' ↦ ?_⟩
  rw [hdef_eq, orthogonalityDefect_eq_prod_norm_sq_div_covolume_sq L b', hcov, one_pow, div_one]
  have hconst : hermiteConstant n ^ n =
      ∏ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), hermiteConstant n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdim]
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (hermiteConstant_pos n).le) fun i _ ↦ ?_
  have hB_li := (b'.ofZLatticeBasis ℝ L).linearIndependent
  have hbi_ne : (b' i : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    rw [← b'.ofZLatticeBasis_apply ℝ L i]
    exact hB_li.ne_zero i
  have hpos_dim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by omega
  have hle : euclideanSuccessiveMin L ⟨0, hpos_dim⟩ ≤ ‖(b' i : EuclideanSpace ℝ (Fin n))‖ :=
    euclideanSuccessiveMin_zero_le_norm L hpos_dim (b' i).2 hbi_ne
  have hsq : euclideanSuccessiveMin L ⟨0, hpos_dim⟩ ^ 2 ≤
      ‖(b' i : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    pow_le_pow_left₀ (euclideanSuccessiveMin_nonneg L _) hle 2
  rw [euclideanSuccessiveMin_euclideanSpace_eq, hmin ⟨0, hpos_dim⟩] at hsq
  exact hsq

end CriticalOptimality

/-! ## Errata Counterexamples (`D₄` Literal Display and Rank-6 Intermediate Product) -/

section ErrataCounterexamples

private lemma norm_sq_euclidean_fin {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ k : Fin d, v.ofLp k ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma ofLp_finset_sum {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ a ∈ s, f a).ofLp k = ∑ a ∈ s, (f a).ofLp k := by
  simp

private lemma ofLp_zsmul_toLp {d : ℕ} (c : ℤ) (g : Fin d → ℝ) (k : Fin d) :
    (c • WithLp.toLp 2 g).ofLp k = (c : ℝ) * g k := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  rfl

/-- Upper-triangular integer matrix generating the four-dimensional checkerboard root lattice `D₄`
of covolume `2`. -/
def d4LatticeMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if i = j then 1 else 0)

/-- Definitional unfolding of `d4LatticeMatrix`. -/
theorem d4LatticeMatrix_def :
    d4LatticeMatrix =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if i = j then 1 else 0) :=
  (rfl)

/-- Entry evaluation of `d4LatticeMatrix`. -/
@[simp, grind =]
theorem d4LatticeMatrix_apply (i j : Fin 4) :
    d4LatticeMatrix i j =
      if i = 0 then (if j = 0 then 2 else 1) else (if i = j then 1 else 0) := (rfl)

/-- `d4LatticeMatrix` has determinant `2`. -/
theorem d4LatticeMatrix_det : d4LatticeMatrix.det = 2 := by
  have htri : d4LatticeMatrix.BlockTriangular id := by
    intro i j hij
    have hi0 : i ≠ 0 := by
      intro h; subst h; exact Nat.not_lt_zero j.1 hij
    have hij_ne : i ≠ j := hij.ne'
    simp [d4LatticeMatrix, hi0, hij_ne]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
  simp [d4LatticeMatrix]

/-- The four-dimensional checkerboard root lattice `D₄ ⊆ EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def d4Lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  d4LatticeMatrix.euclideanColLattice

/-- Definitional unfolding of `d4Lattice`. -/
theorem d4Lattice_def : d4Lattice = d4LatticeMatrix.euclideanColLattice := (rfl)

/-- Discrete topology on `d4Lattice`. -/
instance instDiscreteTopologyD4Lattice : DiscreteTopology d4Lattice :=
  Matrix.discreteTopology_euclideanColLattice (by rw [d4LatticeMatrix_det]; norm_num)

/-- Full-lattice instance on `d4Lattice`. -/
instance instIsZLatticeD4Lattice : IsZLattice ℝ d4Lattice := by
  have hdet : d4LatticeMatrix.det ≠ 0 := by rw [d4LatticeMatrix_det]; norm_num
  have : DiscreteTopology d4LatticeMatrix.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hdet
  exact Matrix.isZLattice_euclideanColLattice hdet

private lemma d4_nonzero_norm_sq_ge_two {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ d4Lattice) (hv0 : v ≠ 0) : (2 : ℝ) ≤ ‖v‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff d4LatticeMatrix v).mp hv
  let m : Fin 4 → ℤ := ![2 * z 0 + z 1 + z 2 + z 3, z 1, z 2, z 3]
  have hcoords : ∀ i : Fin 4, (d4LatticeMatrix *ᵥ fun j ↦ (z j : ℝ)) i = (m i : ℝ) := fun i ↦ by
    fin_cases i <;> simp [d4LatticeMatrix, m, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hm0 : m ≠ 0 := fun h0 ↦ hv0 (by ext i; simp [hcoords i, h0])
  have heven : m 0 + m 1 + m 2 + m 3 = 2 * (z 0 + z 1 + z 2 + z 3) := by simp [m]; ring
  have hpos : (1 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
    have hex : ∃ i : Fin 4, m i ≠ 0 := by by_contra! hall; exact hm0 (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hi_sq : (1 : ℤ) ≤ m i ^ 2 := by obtain hlt | hgt := lt_or_gt_of_ne hi <;> nlinarith
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi_sq <;>
      linarith [sq_nonneg (m 0), sq_nonneg (m 1), sq_nonneg (m 2), sq_nonneg (m 3)]
  have hge2 : (2 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
    by_contra hlt
    set a0 := m 0; set a1 := m 1; set a2 := m 2; set a3 := m 3
    have heq1 : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1 := by omega
    have h0l : -1 ≤ a0 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
    have h0u : a0 ≤ 1 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
    have h1l : -1 ≤ a1 := by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3]
    have h1u : a1 ≤ 1 := by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3]
    have h2l : -1 ≤ a2 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a3]
    have h2u : a2 ≤ 1 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a3]
    have h3l : -1 ≤ a3 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
    have h3u : a3 ≤ 1 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
    interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> omega
  rw [norm_sq_euclidean_fin, Fin.sum_univ_four]
  simp only [hcoords]
  exact_mod_cast hge2

/-- Counterexample on the four-dimensional root lattice `D₄ ⊆ ℝ^4` to the unshifted
orthogonality defect product `∏_{j=α₄}^4 ((4 - α₄ + 1) / 4 + i / 16)`: on a strongly reduced
basis `b` of `D₄`, one has `4 ≤ Δ(b)` while `β₄ = 4` and `γ₄⁴ < 6`, so multiplying `γ₄⁴` by the
unshifted product (with either `i = j - α₄` or `i = j`) strictly underestimates `Δ(b)`. -/
theorem errata_literal_theorem2_counterexample_d4 :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℤ d4Lattice,
      IsStronglyReduced d4Lattice b ∧
      (4 : ℝ) ≤ orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin 4))) ∧
      hermiteConstant 4 ^ 4 *
        (∏ j ∈ Finset.Icc ⌊strongDefectBeta 4⌋ (4 : ℤ),
          (((4 : ℝ) - (⌊strongDefectBeta 4⌋ : ℝ) + 1) / 4 +
            ((j : ℝ) - (⌊strongDefectBeta 4⌋ : ℝ)) / 16)) <
        orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin 4))) ∧
      hermiteConstant 4 ^ 4 *
        (∏ j ∈ Finset.Icc ⌊strongDefectBeta 4⌋ (4 : ℤ),
          (((4 : ℝ) - (⌊strongDefectBeta 4⌋ : ℝ) + 1) / 4 + (j : ℝ) / 16)) <
        orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin 4))) := by
  obtain ⟨b, hb⟩ := exists_isStronglyReduced d4Lattice
  have hdet_ne : d4LatticeMatrix.det ≠ 0 := by rw [d4LatticeMatrix_det]; norm_num
  have hcov : ZLattice.covolume d4Lattice volume = 2 := by
    rw [d4Lattice_def, Matrix.covolume_euclideanColLattice hdet_ne, d4LatticeMatrix_det]
    norm_num
  have hge4 : (4 : ℝ) ≤ orthogonalityDefect (fun j ↦ (b j : EuclideanSpace ℝ (Fin 4))) := by
    rw [orthogonalityDefect_eq_prod_norm_sq_div_covolume_sq d4Lattice b, hcov]
    have hprod_ge : (16 : ℝ) ≤
        ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))),
          ‖(b i : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
      have h16 : (16 : ℝ) =
          ∏ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))), (2 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin]
        norm_num
      rw [h16]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
      have hB_li := (b.ofZLatticeBasis ℝ d4Lattice).linearIndependent
      have hne : (b i : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
        rw [← b.ofZLatticeBasis_apply ℝ d4Lattice i]
        exact hB_li.ne_zero i
      exact d4_nonzero_norm_sq_ge_two (b i).2 hne
    linarith
  have hfl : ⌊strongDefectBeta 4⌋ = (4 : ℤ) := by rw [strongDefectBeta_four]; norm_num
  have hgamma := hermiteConstant_four_pow_four_lt_six
  have hprod1 :
      (∏ j ∈ Finset.Icc ⌊strongDefectBeta 4⌋ (4 : ℤ),
        (((4 : ℝ) - (⌊strongDefectBeta 4⌋ : ℝ) + 1) / 4 +
          ((j : ℝ) - (⌊strongDefectBeta 4⌋ : ℝ)) / 16)) = 1 / 4 := by
    rw [hfl, Finset.Icc_self, Finset.prod_singleton]; norm_num
  have hprod2 :
      (∏ j ∈ Finset.Icc ⌊strongDefectBeta 4⌋ (4 : ℤ),
        (((4 : ℝ) - (⌊strongDefectBeta 4⌋ : ℝ) + 1) / 4 + (j : ℝ) / 16)) = 1 / 2 := by
    rw [hfl, Finset.Icc_self, Finset.prod_singleton]; norm_num
  refine ⟨b, hb, hge4, ?_, ?_⟩
  · rw [hprod1]; linarith
  · rw [hprod2]; linarith

/-- Generating `6 × 6` upper-triangular real matrix of `ℤ ⊕ D₅*`, with columns
`e₀, e₁, e₂, e₃, e₄` and `(0, 1/2, 1/2, 1/2, 1/2, 1/2)`. -/
private noncomputable def zPlusD5DualMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if j = 5 then (if i = 0 then 0 else (1 / 2 : ℝ)) else (if i = j then 1 else 0)

private lemma zPlusD5DualMatrix_det : zPlusD5DualMatrix.det = 1 / 2 := by
  rw [Matrix.det_of_isUpperTriangular fun i j hji ↦ by
    change j < i at hji
    have hj5 : j ≠ 5 := by omega
    simp [zPlusD5DualMatrix, hj5, hji.ne']]
  rw [Fin.prod_univ_six]
  simp [zPlusD5DualMatrix]

private lemma odd_half_sq_ge_quarter (m : ℤ) : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
  have hodd : (1 : ℤ) ≤ (2 * m + 1) ^ 2 := by
    have hne : 2 * m + 1 ≠ 0 := by omega
    nlinarith [Int.one_le_abs hne, sq_abs (2 * m + 1)]
  have hreal : (1 : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by exact_mod_cast hodd
  linarith [show ((m : ℝ) + 1 / 2) ^ 2 = (2 * (m : ℝ) + 1) ^ 2 / 4 by ring]

private lemma zPlusD5Dual_nonzero_norm_sq_ge_one {y : EuclideanSpace ℝ (Fin 6)}
    (hy : y ∈ zPlusD5DualMatrix.euclideanColLattice) (hy0 : y ≠ 0) : (1 : ℝ) ≤ ‖y‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := (Matrix.mem_euclideanColLattice_iff zPlusD5DualMatrix y).mp hy
  rw [norm_sq_euclidean_fin]
  have hmul : ∀ k : Fin 6, (zPlusD5DualMatrix *ᵥ fun j ↦ (z j : ℝ)) k =
      if k = 0 then (z 0 : ℝ) else if k = 5 then (z 5 : ℝ) / 2 else (z k : ℝ) + (z 5 : ℝ) / 2 := by
    intro k
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    fin_cases k <;> simp [zPlusD5DualMatrix] <;> ring
  by_cases heven : 2 ∣ z 5
  · obtain ⟨q, hq⟩ := heven
    have hint : ∀ k : Fin 6, ∃ m : ℤ,
        (WithLp.toLp 2 (zPlusD5DualMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp k = m := fun k ↦ by
      rw [WithLp.ofLp_toLp, hmul k]
      by_cases hk0 : k = 0
      · exact ⟨z 0, by simp [hk0]⟩
      · by_cases hk5 : k = 5
        · refine ⟨q, ?_⟩
          rw [ite_eq_right hk0, ite_eq_left hk5, hq]
          push_cast; ring
        · refine ⟨z k + q, ?_⟩
          rw [ite_eq_right hk0, ite_eq_right hk5, hq]
          push_cast; ring
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 6,
        (WithLp.toLp 2 (zPlusD5DualMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp k ≠ 0 := by
      by_contra! hall; exact hy0 (by ext k; exact hall k)
    obtain ⟨m, hm⟩ := hint k₀
    have hm0 : m ≠ 0 := fun h ↦ hk₀ (by rw [hm, h, Int.cast_zero])
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hm0, sq_abs m] : (1 : ℤ) ≤ m ^ 2)
    exact hm1.trans ((by rw [hm] : (m : ℝ) ^ 2 = _).trans_le
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)))
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, z 5 = 2 * q + 1 :=
      ⟨z 5 / 2, by have := Int.emod_two_eq_zero_or_one (z 5); omega⟩
    have hqtr : ∀ k : Fin 6, k ≠ 0 →
        (1 / 4 : ℝ) ≤
          ((WithLp.toLp 2 (zPlusD5DualMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp k) ^ 2 := by
      intro k hk0
      rw [WithLp.ofLp_toLp, hmul k, ite_eq_right hk0]
      split_ifs with hk5
      · rw [hq, show ((2 * q + 1 : ℤ) : ℝ) / 2 = (q : ℝ) + 1 / 2 by push_cast; ring]
        exact odd_half_sq_ge_quarter q
      · rw [hq, show (z k : ℝ) + ((2 * q + 1 : ℤ) : ℝ) / 2 = ((z k + q : ℤ) : ℝ) + 1 / 2 by
          push_cast; ring]
        exact odd_half_sq_ge_quarter (z k + q)
    rw [Fin.sum_univ_six]
    have h1 := hqtr 1 (by decide)
    have h2 := hqtr 2 (by decide)
    have h3 := hqtr 3 (by decide)
    have h4 := hqtr 4 (by decide)
    have h5 := hqtr 5 (by decide)
    have h0 : 0 ≤ ((WithLp.toLp 2 (zPlusD5DualMatrix *ᵥ fun j ↦ (z j : ℝ))).ofLp 0) ^ 2 :=
      sq_nonneg _
    linarith

private def zPlusD5DualXMat (i j : Fin 6) : ℤ :=
  if i = 5 then (if j = 0 then 0 else if j = 5 then 2 else -1) else (if i = j then 1 else 0)

private lemma zPlusD5DualXMat_diag_ne_zero (i6 : Fin 6) : zPlusD5DualXMat i6 i6 ≠ 0 := by
  fin_cases i6 <;> decide

private lemma zPlusD5DualXMat_eq_zero_of_lt {i6 j6 : Fin 6} (h : i6 < j6) :
    zPlusD5DualXMat i6 j6 = 0 := by
  fin_cases i6 <;> fin_cases j6 <;> simp_all [zPlusD5DualXMat]

private lemma zPlusD5DualXMat_sum_col (i6 : Fin 6) :
    EuclideanSpace.basisFun (Fin 6) ℝ i6 =
      ∑ k : Fin 6, zPlusD5DualXMat i6 k • WithLp.toLp 2 (zPlusD5DualMatrix.col k) := by
  ext r
  rw [EuclideanSpace.basisFun_apply, ofLp_finset_sum, Fin.sum_univ_six]
  simp_rw [ofLp_zsmul_toLp, Matrix.col_apply]
  fin_cases i6 <;> fin_cases r <;> simp [zPlusD5DualXMat, zPlusD5DualMatrix]

/-- Counterexample on the rank-6 lattice `ℤ ⊕ D₅* ⊆ ℝ^6` to bounding the all-index maximum product
by `f_S(6)`: on the strongly reduced basis `(e₀, e₁, e₂, e₃, e₄, (0, 1/2, 1/2, 1/2, 1/2, 1/2))`,
only the final vector exceeds its successive minimum (`kᵢ = 0` for all `i`), so the full product
`∏_{i=0}^5 max(1, (i + 1 - kᵢ) / 4 + kᵢ / 16)` evaluates to `15 / 8 > 105 / 64 = f_S(6)`. -/
theorem errata_intermediate_max_prod_gt_strongDefectFactor_rank_six :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 6))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)))) ℤ L),
      IsStronglyReduced L b ∧
      strongDefectFactor 6 <
        ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6))),
          max (1 : ℝ)
            ((((i : ℕ) : ℝ) + 1 - (strongExcessCount L b i : ℝ)) / 4 +
              (strongExcessCount L b i : ℝ) / 16) := by
  have hdet_ne : zPlusD5DualMatrix.det ≠ 0 := by rw [zPlusD5DualMatrix_det]; norm_num
  let L := zPlusD5DualMatrix.euclideanColLattice
  have : DiscreteTopology L := Matrix.discreteTopology_euclideanColLattice hdet_ne
  have : IsZLattice ℝ L := Matrix.isZLattice_euclideanColLattice hdet_ne
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6 := finrank_euclideanSpace_fin
  have hli_col : LinearIndependent ℝ (fun j : Fin 6 ↦ WithLp.toLp 2 (zPlusD5DualMatrix.col j)) :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne).map'
      (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)))) ℤ L :=
    ((Module.Basis.span (hli_col.restrict_scalars' ℤ)).map
      (LinearEquiv.ofEq _ _ zPlusD5DualMatrix.euclideanColLattice_def.symm)).reindex
      (finCongr hdim.symm)
  have hb_apply : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6))),
      (b i : EuclideanSpace ℝ (Fin 6)) = WithLp.toLp 2 (zPlusD5DualMatrix.col (Fin.cast hdim i)) :=
    fun i ↦ by simp [b, Module.Basis.span_apply]
  have hstd_mem : ∀ k : Fin 6, EuclideanSpace.basisFun (Fin 6) ℝ k ∈ L := fun k ↦ by
    rw [zPlusD5DualXMat_sum_col k]
    refine L.sum_mem fun j _ ↦ L.smul_mem _ ?_
    rw [Matrix.mem_euclideanColLattice_iff]
    refine ⟨Pi.single j 1, ?_⟩
    ext r
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hlam : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6))),
      euclideanSuccessiveMin L i = 1 := fun i ↦ by
    have h6 : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) := by simp
    refine le_antisymm ?_ ?_
    · rw [euclideanSuccessiveMin_le_iff L zero_le_one]
      let stdB := EuclideanSpace.basisFun (Fin 6) ℝ
      exact ⟨fun j ↦ stdB (Fin.cast hdim (Fin.castLE i.isLt j)),
        stdB.toBasis.linearIndependent.comp _
          ((Fin.cast_injective hdim).comp (Fin.castLE_injective i.isLt)),
        fun j ↦ ⟨hstd_mem _, (stdB.norm_eq_one _).le⟩⟩
    · obtain ⟨a, ha_li, haL⟩ := exists_linearIndependent_norm_eq_euclideanSuccessiveMin L
      have ha0_sq := zPlusD5Dual_nonzero_norm_sq_ge_one (haL ⟨0, h6⟩).1 (ha_li.ne_zero _)
      have ha0 : 1 ≤ ‖a ⟨0, h6⟩‖ := by nlinarith [norm_nonneg (a ⟨0, h6⟩)]
      rw [(haL ⟨0, h6⟩).2] at ha0
      exact ha0.trans (monotone_euclideanSuccessiveMin L (Nat.zero_le i.1))
  have hnorm_lt5 : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6))),
      (i : ℕ) < 5 → ‖(b i : EuclideanSpace ℝ (Fin 6))‖ = 1 := by
    intro i hi5
    have hsq : ‖(b i : EuclideanSpace ℝ (Fin 6))‖ ^ 2 = 1 := by
      rw [hb_apply, norm_sq_euclidean_fin]
      have hc5 : Fin.cast hdim i ≠ 5 := Fin.ne_of_val_ne (by simpa using hi5.ne)
      simp [Matrix.col_apply, zPlusD5DualMatrix, hc5]
    nlinarith [norm_nonneg (b i : EuclideanSpace ℝ (Fin 6))]
  have hSR : IsStronglyReduced L b := by
    rw [isStronglyReduced_iff]
    let stdB := EuclideanSpace.basisFun (Fin 6) ℝ
    refine ⟨⟨fun i ↦ stdB (Fin.cast hdim i),
        fun i j ↦ zPlusD5DualXMat (Fin.cast hdim i) (Fin.cast hdim j),
        stdB.toBasis.linearIndependent.comp _ (Fin.cast_injective hdim), ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      have hsum6 : ∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6))),
          zPlusD5DualXMat (Fin.cast hdim i) (Fin.cast hdim j) • (b j : EuclideanSpace ℝ (Fin 6)) =
          ∑ k : Fin 6, zPlusD5DualXMat (Fin.cast hdim i) k •
            WithLp.toLp 2 (zPlusD5DualMatrix.col k) := by
        simp only [hb_apply]
        exact Equiv.sum_comp (finCongr hdim) fun k ↦
          zPlusD5DualXMat (Fin.cast hdim i) k • WithLp.toLp 2 (zPlusD5DualMatrix.col k)
      rw [hsum6]
      exact zPlusD5DualXMat_sum_col (Fin.cast hdim i)
    · intro i
      rw [hlam i]
      exact stdB.norm_eq_one (Fin.cast hdim i)
    · exact fun i ↦ zPlusD5DualXMat_diag_ne_zero (Fin.cast hdim i)
    · exact fun i j hij ↦ zPlusD5DualXMat_eq_zero_of_lt hij
    · intro i z
      let i6 : Fin 6 := Fin.cast hdim i
      set w := (b i : EuclideanSpace ℝ (Fin 6)) +
        ∑ j ∈ Finset.Iio i, z j • (b j : EuclideanSpace ℝ (Fin 6))
      have hw_mem : w ∈ L := L.add_mem (b i).2 (L.sum_mem fun j _ ↦ L.smul_mem (z j) (b j).2)
      have hw_coord : ∀ k : Fin 6, w.ofLp k =
          zPlusD5DualMatrix k i6 +
            ∑ j ∈ Finset.Iio i, (z j : ℝ) * zPlusD5DualMatrix k (Fin.cast hdim j) := fun k ↦ by
        have h1 : w.ofLp k = (b i : EuclideanSpace ℝ (Fin 6)).ofLp k +
            (∑ j ∈ Finset.Iio i, z j • (b j : EuclideanSpace ℝ (Fin 6))).ofLp k := rfl
        rw [h1, hb_apply, WithLp.ofLp_toLp, Matrix.col_apply, ofLp_finset_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hb_apply, ofLp_zsmul_toLp, Matrix.col_apply]
      by_cases hi5 : i6.1 < 5
      · have hbi1 : ‖(b i : EuclideanSpace ℝ (Fin 6))‖ = 1 := hnorm_lt5 i hi5
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hval := (hw_coord i6).symm.trans
            (congrArg (fun u : EuclideanSpace ℝ (Fin 6) ↦ u.ofLp i6) hw0)
          have hsum0 : ∑ j ∈ Finset.Iio i,
              (z j : ℝ) * zPlusD5DualMatrix i6 (Fin.cast hdim j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj' : j < i := Finset.mem_Iio.mp hj
              have hj_lt : (Fin.cast hdim j).1 < i6.1 := hj'
              have hj5 : Fin.cast hdim j ≠ 5 := by omega
              have hne : i6 ≠ Fin.cast hdim j := Fin.ne_of_val_ne (by omega)
              simp [zPlusD5DualMatrix, hj5, hne]
          have hi65 : i6 ≠ 5 := by omega
          have hbi_eq : zPlusD5DualMatrix i6 i6 = 1 := by simp [zPlusD5DualMatrix, hi65]
          have h0 : (0 : EuclideanSpace ℝ (Fin 6)).ofLp i6 = 0 := rfl
          rw [h0, hbi_eq, hsum0] at hval
          linarith
        have hw1 := zPlusD5Dual_nonzero_norm_sq_ge_one hw_mem hw_ne
        rw [hbi1]
        nlinarith [norm_nonneg w]
      · have hi6_eq : i6 = 5 := Fin.ext (by omega)
        have hbi_sq : ‖(b i : EuclideanSpace ℝ (Fin 6))‖ ^ 2 = 5 / 4 := by
          rw [hb_apply]
          change ‖WithLp.toLp 2 (zPlusD5DualMatrix.col i6)‖ ^ 2 = 5 / 4
          rw [hi6_eq, norm_sq_euclidean_fin, Fin.sum_univ_six]
          norm_num [Matrix.col_apply, zPlusD5DualMatrix]
        have hw_sq : 5 / 4 ≤ ‖w‖ ^ 2 := by
          rw [norm_sq_euclidean_fin]
          have hqtr : ∀ k : Fin 6, k ≠ 0 → (1 / 4 : ℝ) ≤ (w.ofLp k) ^ 2 := fun k hk0 ↦ by
            rw [hw_coord k]
            have hbi_k : zPlusD5DualMatrix k i6 = 1 / 2 := by
              rw [hi6_eq]; simp [zPlusD5DualMatrix, hk0]
            let m : ℤ := ∑ j ∈ Finset.Iio i, z j * (if k = Fin.cast hdim j then 1 else 0)
            have hm : ∑ j ∈ Finset.Iio i, (z j : ℝ) * zPlusD5DualMatrix k (Fin.cast hdim j) =
                (m : ℝ) := by
              dsimp only [m]
              push_cast
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' : j < i := Finset.mem_Iio.mp hj
              have hj_lt : (Fin.cast hdim j).1 < i6.1 := hj'
              have hj5 : Fin.cast hdim j ≠ 5 := by omega
              simp [zPlusD5DualMatrix, hj5]
            rw [hbi_k, hm, add_comm]
            exact odd_half_sq_ge_quarter m
          rw [Fin.sum_univ_six]
          have h0 : 0 ≤ (w.ofLp 0) ^ 2 := sq_nonneg _
          linarith [hqtr 1 (by decide), hqtr 2 (by decide), hqtr 3 (by decide),
            hqtr 4 (by decide), hqtr 5 (by decide)]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hbi_sq.le.trans hw_sq)
  have hk_zero : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6))),
      strongExcessCount L b i = 0 := fun i ↦ by
    rw [strongExcessCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have hj5 : (j : ℕ) < 5 := by
      have hjlt : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
      have hi6 : (i : ℕ) < 6 := i.isLt.trans_eq hdim
      omega
    rw [hnorm_lt5 j hj5, hlam j]
    exact lt_irrefl _
  refine ⟨L, inferInstance, inferInstance, b, hSR, ?_⟩
  have hprod_val :
      (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6))),
        max (1 : ℝ)
          ((((i : ℕ) : ℝ) + 1 - (strongExcessCount L b i : ℝ)) / 4 +
            (strongExcessCount L b i : ℝ) / 16)) = 15 / 8 := by
    simp only [hk_zero, Nat.cast_zero, sub_zero, zero_div, add_zero]
    rw [← Equiv.prod_comp (finCongr hdim).symm, Fin.prod_univ_six]
    norm_num
  rw [hprod_val, strongDefectFactor_six]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2304_12135
