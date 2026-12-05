module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2308_13342.MapCriticalGroup

import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Quasi-Tree Enumeration, Group Order, Weighted Generating Polynomials, and Bicycle Spaces

Formalizes Section 6 (`\label{sec:qtrees}`) of Criel Merino, Iain Moffatt, and Steven Noble,
*The critical group of a combinatorial map* (`arXiv:2308.13342v2`), under standard Lean axioms:

1. **Genus-enumerating characteristic polynomial for bouquets (`\label{charpolycount}`,
   `\label{savgh}`)**: `charpolyRev_bouquetInterlaceMatrix`,
   `reverse_charpoly_bouquetInterlaceMatrix`, `pow_edgeCount_mul_eval_inv_charpoly_bouquet`, and
   the regular delta-matroid principal-minor enumeration `pow_card_mul_eval_inv_charpoly_of_pu`.
2. **Matrix--Quasi-tree Theorem (`\label{basdh}`)**:
   `det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount` and plane specialization
   `IsPlaneMap.det_interlaceMatrix_add_one_eq_spanningTreeCount`.
3. **Order of the critical group and plane converse (`\label{order}`, `\label{planeconv}`)**:
   `instFiniteMapCriticalGroup`, `natCard_mapCriticalGroup_eq_spanningQuasiTreeCount`,
   `natCard_mapCriticalGroup_eq_prod_components`, and
   `nonempty_mapCriticalGroup_equiv_classical_iff_isPlaneMap`.
4. **Weighted Matrix--Quasi-tree Theorems and Hurwitz stability (`\label{thm:wmqtt}`,
   `\label{thm:wmqtt2}`, `\label{thm:hurst}`)**: `weightedQuasiTreePoly`,
   `weightedQuasiTreePoly_bouquet_eq_det`, `eval_weightedQuasiTreePoly_bouquet`,
   `eval_weightedQuasiTreePoly_eq_det_mul_prod`, `eval_weightedQuasiTreePoly_field`, and
   `isHurwitzStable_weightedQuasiTreePoly`.
5. **Bicycle space of a map and Berman divisibility (`\label{thm:bic}`)**:
   `binaryInterlaceMatrix`, `ker_binaryInterlaceMatrix_add_one_eq`, `mapBicycleSpace`,
   `natCard_mapBicycleSpace_dvd_spanningQuasiTreeCount`, and classical graph bicycle divisibility
   `natCard_graphCycleCocycleMod2Ker_dvd_spanningTreeCount`.
-/

public section

namespace Papers.arxiv_2308_13342

open scoped Matrix Polynomial Graph

universe u

/-! ### 1. Characteristic Polynomial Enumeration (`\label{charpolycount}`, `\label{savgh}`) -/

/-- For any bouquet `B` and spanning quasi-tree edge subset `X` of `B`, twice the genus of the
induced submap `B[X]` equals `X.card`. -/
theorem two_mul_mapGenus_inducedSubmap_eq_card_of_isBouquet {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) {X : Finset B.Edge} (hX : IsSpanningQuasiTree B X) :
    2 * mapGenus (inducedSubmap B X) = X.card := by
  obtain ⟨hQX, hvX⟩ := (isSpanningQuasiTree_iff B X).mp hX
  have hg := two_mul_mapGenus_eq hQX.isConnectedMap
  rw [hvX, (isBouquet_iff B).mp hB, edgeCount_inducedSubmap, (isQuasiTree_iff _).mp hQX] at hg
  omega

/-- Evaluation of `Polynomial.eval` over a finite sum. -/
theorem poly_eval_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat, Polynomial.eval_add, ih]

/-- Reciprocal evaluation identity `t^n P_A(t⁻¹) = charpolyRev_A(t)` for any square matrix `A`
over a field and any nonzero scalar `t`. -/
theorem pow_card_mul_eval_inv_charpoly {E F : Type*} [Fintype E] [DecidableEq E] [Field F]
    (A : Matrix E E F) {t : F} (ht : t ≠ 0) :
    t ^ Fintype.card E * Polynomial.eval t⁻¹ A.charpoly =
      Polynomial.eval t A.charpolyRev := by
  let n := Fintype.card E
  have hdegA : A.charpoly.natDegree < n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; omega
  have hdegR : A.charpolyRev.natDegree < n + 1 :=
    Nat.lt_succ_of_le (Matrix.natDegree_charpolyRev_le A)
  rw [Polynomial.as_sum_range_C_mul_X_pow' A.charpoly hdegA,
    Polynomial.as_sum_range_C_mul_X_pow' A.charpolyRev hdegR]
  simp only [poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcoeff : A.charpolyRev.coeff k = A.charpoly.coeff (n - k) := by
    rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hkle]
  rw [hcoeff, mul_left_comm (t ^ n), inv_pow]
  have hpow : t ^ n * (t ^ (n - k))⁻¹ = t ^ k := by
    rw [show t ^ n = t ^ k * t ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkle],
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
  rw [hpow]

/-- **Remark 6.6 (`\label{savgh}`)**: for any skew-symmetric principally unimodular matrix `A` over
a linearly ordered field `F` (such as `ℝ`) and `t ≠ 0`, `t^{|E|} P_A(t⁻¹)` enumerates the feasible
sets `{X | det (A[X]) ≠ 0}` of the associated regular delta-matroid by cardinality. -/
theorem pow_card_mul_eval_inv_charpoly_of_pu {E F : Type*} [Fintype E] [DecidableEq E]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] {A : Matrix E E F}
    (hSkew : Aᵀ = -A) (hPU : IsPrincipallyUnimodular A) {t : F} (ht : t ≠ 0) :
    t ^ Fintype.card E * Polynomial.eval t⁻¹ A.charpoly =
      ∑ X ∈ Finset.univ.filter (fun X : Finset E ↦ (finsetSubmatrix A X).det ≠ 0),
        t ^ X.card := by
  rw [pow_card_mul_eval_inv_charpoly A ht, ← Matrix.reverse_charpoly,
    (sum_principalMinors_X_pow_eq_nonsingular_of_skewSymm_pu hSkew hPU).2,
    poly_eval_finset_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X]

/-- **Theorem 6.1 (`\label{charpolycount}`, `charpolyRev` polynomial identity)**: for any directed
bouquet `(B, ω)`, `(bouquetInterlaceMatrix B ω).charpolyRev` enumerates the spanning quasi-trees of
`B` by twice their genus. -/
theorem charpolyRev_bouquetInterlaceMatrix {B : PaperLib.RibbonGraph.{u}} (hB : IsBouquet B)
    (ω : MapOrientation B) :
    (bouquetInterlaceMatrix B ω).charpolyRev =
      ∑ X ∈ spanningQuasiTreeFinset B,
        (Polynomial.X : ℤ[X]) ^ (2 * mapGenus (inducedSubmap B X)) := by
  classical
  have hSkew := bouquetInterlaceMatrix_transpose B ω
  have hPU := isPrincipallyUnimodular_bouquetInterlaceMatrix hB ω
  rw [← Matrix.reverse_charpoly,
    (sum_principalMinors_X_pow_eq_nonsingular_of_skewSymm_pu hSkew hPU).2]
  have hfilt : Finset.univ.filter
      (fun X : Finset B.Edge ↦ (finsetSubmatrix (bouquetInterlaceMatrix B ω) X).det ≠ 0) =
      spanningQuasiTreeFinset B := by
    ext X
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), mem_spanningQuasiTreeFinset_iff,
      det_finsetSubmatrix_bouquetInterlaceMatrix hB ω X]
    by_cases hX : IsSpanningQuasiTree B X
    · rw [ite_eq_left hX]; exact ⟨fun _ ↦ hX, fun _ ↦ one_ne_zero⟩
    · rw [ite_eq_right hX]; exact ⟨fun h0 ↦ absurd rfl h0, fun h ↦ absurd h hX⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rw [two_mul_mapGenus_inducedSubmap_eq_card_of_isBouquet hB
    ((mem_spanningQuasiTreeFinset_iff B X).mp hX)]

/-- **Theorem 6.1 (`\label{charpolycount}`, reversed `charpoly` identity)**:
`(bouquetInterlaceMatrix B ω).charpoly.reverse` equals the spanning quasi-tree genus polynomial. -/
theorem reverse_charpoly_bouquetInterlaceMatrix {B : PaperLib.RibbonGraph.{u}} (hB : IsBouquet B)
    (ω : MapOrientation B) :
    (bouquetInterlaceMatrix B ω).charpoly.reverse =
      ∑ X ∈ spanningQuasiTreeFinset B,
        (Polynomial.X : ℤ[X]) ^ (2 * mapGenus (inducedSubmap B X)) := by
  rw [Matrix.reverse_charpoly, charpolyRev_bouquetInterlaceMatrix hB ω]

/-- **Theorem 6.1 (`\label{charpolycount}`, `t^{|E|} P_{A(B)}(t⁻¹)` formula)**: over any field `F`
and for any `t ≠ 0`, `t^{|E|} P_{A(B)}(t⁻¹) = ∑_{T} t^{2 g(T)}` summed over all spanning quasi-trees
of the bouquet `B`. -/
theorem pow_edgeCount_mul_eval_inv_charpoly_bouquet {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) {F : Type*} [Field F] {t : F} (ht : t ≠ 0) :
    t ^ B.edgeCount *
        Polynomial.eval t⁻¹ (((bouquetInterlaceMatrix B ω).map (Int.castRingHom F)).charpoly) =
      ∑ X ∈ spanningQuasiTreeFinset B, t ^ (2 * mapGenus (inducedSubmap B X)) := by
  rw [B.edgeCount_def,
    pow_card_mul_eval_inv_charpoly ((bouquetInterlaceMatrix B ω).map (Int.castRingHom F)) ht,
    Matrix.charpolyRev_map, charpolyRev_bouquetInterlaceMatrix hB ω, Polynomial.map_sum,
    poly_eval_finset_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X]

/-! ### 2. Matrix--Quasi-Tree Theorem (`\label{basdh}`), Group Order (`\label{order}`), and Plane
Converse (`\label{planeconv}`) -/

/-- **Theorem 6.3 (`\label{basdh}`, Matrix--Quasi-tree Theorem)**: for any connected map `M`,
orientation `ω`, and spanning quasi-tree `T` of `M`, `det (A(M, ω, T) + I)` equals the number of
spanning quasi-trees in `M`. -/
theorem det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount {M : PaperLib.RibbonGraph.{u}}
    {T : Finset M.Edge} (hT : IsSpanningQuasiTree M T) (ω : MapOrientation M) :
    (interlaceMatrix M ω T + 1).det = (spanningQuasiTreeCount M : ℤ) := by
  classical
  let B := partialDual M T
  have hB : IsBouquet B := (isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT
  let φ : M.Edge ≃ B.Edge := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : (bouquetInterlaceMatrix B (ω.toPartialDual T) + 1).submatrix φ φ =
      interlaceMatrix M ω T + 1 := by
    ext i j
    have hij := congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω T) i) j
    by_cases h : i = j
    · subst h
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.one_apply_eq]
      exact congrArg (· + 1) hij
    · have hφ : φ i ≠ φ j := fun hc ↦ h (φ.injective hc)
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply_ne hφ, Matrix.one_apply_ne h, add_zero, add_zero]
      exact hij
  rw [← hsub, Matrix.det_submatrix_equiv_self,
    det_add_one_eq_card_nonsingular_of_skewSymm_pu
      (bouquetInterlaceMatrix_transpose B (ω.toPartialDual T))
      (isPrincipallyUnimodular_bouquetInterlaceMatrix hB (ω.toPartialDual T))]
  have hfilt : Finset.univ.filter (fun X : Finset B.Edge ↦
      (finsetSubmatrix (bouquetInterlaceMatrix B (ω.toPartialDual T)) X).det ≠ 0) =
      spanningQuasiTreeFinset B := by
    ext X
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), mem_spanningQuasiTreeFinset_iff,
      det_finsetSubmatrix_bouquetInterlaceMatrix hB (ω.toPartialDual T) X]
    by_cases hX : IsSpanningQuasiTree B X
    · rw [ite_eq_left hX]; exact ⟨fun _ ↦ hX, fun _ ↦ one_ne_zero⟩
    · rw [ite_eq_right hX]; exact ⟨fun h0 ↦ absurd rfl h0, fun h ↦ absurd h hX⟩
  rw [hfilt, ← spanningQuasiTreeCount_def, spanningQuasiTreeCount_partialDual]

/-- Plane-map specialization of Theorem 6.3 (`\label{basdh}`): when `M` is plane,
`det (A(M, ω, T) + I)` counts the spanning trees of `underlyingGraph M`. -/
theorem IsPlaneMap.det_interlaceMatrix_add_one_eq_spanningTreeCount {M : PaperLib.RibbonGraph.{u}}
    (hM : IsPlaneMap M) {T : Finset M.Edge} (hT : IsSpanningQuasiTree M T)
    (ω : MapOrientation M) :
    (interlaceMatrix M ω T + 1).det = ((underlyingGraph M).spanningTreeCount : ℤ) := by
  rw [det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount hT ω,
    hM.spanningQuasiTreeCount_eq_spanningTreeCount]

/-- Positive spanning quasi-tree count for every connected map. -/
theorem spanningQuasiTreeCount_pos {M : PaperLib.RibbonGraph.{u}} (hM : IsConnectedMap M) :
    0 < spanningQuasiTreeCount M := by
  obtain ⟨T, hT⟩ := hM.exists_isSpanningQuasiTree
  rw [spanningQuasiTreeCount_def]
  exact Finset.card_pos.mpr ⟨T, (mem_spanningQuasiTreeFinset_iff M T).mpr hT⟩

private lemma finite_and_natCard_interlaceQuot {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (ω : MapOrientation M) :
    Finite ((M.Edge → ℤ) ⧸ interlaceRowSpan M ω) ∧
      Nat.card ((M.Edge → ℤ) ⧸ interlaceRowSpan M ω) = spanningQuasiTreeCount M := by
  obtain ⟨T, hT⟩ := hM.exists_isSpanningQuasiTree
  have hpos : 0 < spanningQuasiTreeCount M := spanningQuasiTreeCount_pos hM
  have hdet_eq := det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount hT ω
  have hdet_ne : (interlaceMatrix M ω T + 1).det ≠ 0 := by
    rw [hdet_eq]; exact_mod_cast hpos.ne'
  let eqv : ((M.Edge → ℤ) ⧸ interlaceRowSpan M ω) ≃+ rowCokernel (interlaceMatrix M ω T + 1) :=
    (Submodule.quotEquivOfEq _ _ (interlaceRowSpan_eq_rowSpan hT ω)).toAddEquiv
  have hfin : Finite (rowCokernel (interlaceMatrix M ω T + 1)) :=
    finite_rowCokernel_of_det_ne_zero hdet_ne
  refine ⟨Finite.of_equiv _ eqv.symm.toEquiv, ?_⟩
  rw [Nat.card_congr eqv.toEquiv, natCard_rowCokernel_of_det_ne_zero hdet_ne, hdet_eq,
    Int.natAbs_natCast]

/-- The critical group `mapCriticalGroup M` of any combinatorial map `M` is finite. -/
noncomputable instance instFiniteMapCriticalGroup (M : PaperLib.RibbonGraph.{u}) :
    Finite (mapCriticalGroup M) := by
  have : ∀ c : MapComponent M,
      Finite (((componentMap M c).Edge → ℤ) ⧸
        interlaceRowSpan (componentMap M c) (defaultMapOrientation (componentMap M c))) :=
    fun c ↦ (finite_and_natCard_interlaceQuot (isConnectedMap_componentMap M c) _).1
  exact @Pi.finite _ _ inferInstance this

/-- General componentwise order formula for `mapCriticalGroup M` (connected or disconnected). -/
theorem natCard_mapCriticalGroup_eq_prod_components (M : PaperLib.RibbonGraph.{u}) :
    Nat.card (mapCriticalGroup M) =
      ∏ c : MapComponent M, spanningQuasiTreeCount (componentMap M c) := by
  let _ : Fintype (MapComponent M) := Fintype.ofFinite (MapComponent M)
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun c _ ↦
    (finite_and_natCard_interlaceQuot (isConnectedMap_componentMap M c) _).2

/-- The order of `mapCriticalGroup M` is strictly positive for every combinatorial map `M`. -/
theorem natCard_mapCriticalGroup_pos (M : PaperLib.RibbonGraph.{u}) :
    0 < Nat.card (mapCriticalGroup M) := by
  let _ : Fintype (MapComponent M) := Fintype.ofFinite (MapComponent M)
  rw [natCard_mapCriticalGroup_eq_prod_components]
  exact Finset.prod_pos fun c _ ↦ spanningQuasiTreeCount_pos (isConnectedMap_componentMap M c)

/-- **Theorem 6.4 (`\label{order}`)**: the order of `mapCriticalGroup M` of a connected map `M`
equals `spanningQuasiTreeCount M`. -/
theorem natCard_mapCriticalGroup_eq_spanningQuasiTreeCount {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    Nat.card (mapCriticalGroup M) = spanningQuasiTreeCount M := by
  obtain ⟨T, hT⟩ := hM.exists_isSpanningQuasiTree
  let ω := defaultMapOrientation M
  have hdet_eq := det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount hT ω
  have hdet_ne : (interlaceMatrix M ω T + 1).det ≠ 0 := by
    rw [hdet_eq]; exact_mod_cast (spanningQuasiTreeCount_pos hM).ne'
  rw [Nat.card_congr (mapCriticalGroupEquivInterlaceCokernel hT ω).toEquiv,
    natCard_rowCokernel_of_det_ne_zero hdet_ne, hdet_eq, Int.natAbs_natCast]

/-- **Corollary 6.5 (`\label{planeconv}`)**: the critical group `mapCriticalGroup M` of a connected
map `M` is isomorphic to `classicalCriticalGroup (underlyingGraph M)` if and only if `M` is plane.
-/
theorem nonempty_mapCriticalGroup_equiv_classical_iff_isPlaneMap {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    Nonempty (mapCriticalGroup M ≃+ classicalCriticalGroup (underlyingGraph M)) ↔ IsPlaneMap M := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hp ↦ ⟨hp.mapCriticalGroupEquivClassical⟩⟩
  by_contra hnp
  let _ : Finite V(underlyingGraph M) := Set.toFinite _
  let _ : Finite E(underlyingGraph M) := Set.toFinite _
  have hG : (underlyingGraph M).Connected := (connected_underlyingGraph_iff M).mpr hM
  have hcard_eq : spanningQuasiTreeCount M = (underlyingGraph M).spanningTreeCount := by
    rw [← natCard_mapCriticalGroup_eq_spanningQuasiTreeCount hM,
      ← natCard_classicalCriticalGroup_eq_spanningTreeCount (underlyingGraph M) hG]
    exact Nat.card_congr e.toEquiv
  have hlt := spanningTreeCount_lt_spanningQuasiTreeCount_of_not_isPlaneMap hM hnp
  omega

/-! ### 3. Weighted Matrix--Quasi-Tree Theorems (`\label{thm:wmqtt}`, `\label{thm:wmqtt2}`) and
Hurwitz Stability (`\label{thm:hurst}`) -/

/-- The weighted quasi-tree generating polynomial
`Q(M) := ∑_{X ∈ spanningQuasiTreeFinset M} ∏_{e ∈ X} z_e` over a commutative ring `R`. -/
noncomputable def weightedQuasiTreePoly (R : Type*) [CommRing R] (M : PaperLib.RibbonGraph.{u}) :
    MvPolynomial M.Edge R :=
  ∑ X ∈ spanningQuasiTreeFinset M, ∏ e ∈ X, MvPolynomial.X e

/-- Evaluation of `weightedQuasiTreePoly R M` at edge weights `z : M.Edge → R`. -/
@[simp]
theorem eval_weightedQuasiTreePoly {R : Type*} [CommRing R] (M : PaperLib.RibbonGraph.{u})
    (z : M.Edge → R) :
    MvPolynomial.eval z (weightedQuasiTreePoly R M) =
      ∑ X ∈ spanningQuasiTreeFinset M, ∏ e ∈ X, z e := by
  simp [weightedQuasiTreePoly, map_sum, map_prod]

/-- Mapping `weightedQuasiTreePoly ℤ M` along `Int.castRingHom R` yields
`weightedQuasiTreePoly R M`. -/
theorem map_intCast_weightedQuasiTreePoly (R : Type*) [CommRing R] (M : PaperLib.RibbonGraph.{u}) :
    MvPolynomial.map (Int.castRingHom R) (weightedQuasiTreePoly ℤ M) =
      weightedQuasiTreePoly R M := by
  simp [weightedQuasiTreePoly, map_sum, map_prod]

/-- **Theorem 6.8 (`\label{thm:wmqtt}`, polynomial identity)**: for any directed bouquet `(B, ω)`
and commutative ring `R`, `Q(B) = det (A(B) · diag(X) + I)`. -/
theorem weightedQuasiTreePoly_bouquet_eq_det (R : Type*) [CommRing R]
    {B : PaperLib.RibbonGraph.{u}} (hB : IsBouquet B) (ω : MapOrientation B) :
    weightedQuasiTreePoly R B =
      ((bouquetInterlaceMatrix B ω).map ((MvPolynomial.C : R →+* MvPolynomial B.Edge R).comp
        (Int.castRingHom R)) * Matrix.diagonal MvPolynomial.X + 1).det := by
  classical
  have hZ : weightedQuasiTreePoly ℤ B =
      ((bouquetInterlaceMatrix B ω).map MvPolynomial.C *
        Matrix.diagonal MvPolynomial.X + 1).det := by
    rw [det_mul_diagonal_add_one, weightedQuasiTreePoly]
    have hsub_det (X : Finset B.Edge) :
        (finsetSubmatrix ((bouquetInterlaceMatrix B ω).map
          (MvPolynomial.C : ℤ →+* MvPolynomial B.Edge ℤ)) X).det =
          MvPolynomial.C (finsetSubmatrix (bouquetInterlaceMatrix B ω) X).det := by
      rw [← map_finsetSubmatrix]
      exact (RingHom.map_det (MvPolynomial.C : ℤ →+* MvPolynomial B.Edge ℤ) _).symm
    simp_rw [hsub_det, det_finsetSubmatrix_bouquetInterlaceMatrix hB ω]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsSpanningQuasiTree B)]
    have h1 : ∑ X ∈ Finset.univ.filter (IsSpanningQuasiTree B),
        MvPolynomial.C (@ite ℤ (IsSpanningQuasiTree B X) (Classical.propDecidable _) 1 0) *
          ∏ i ∈ X, (MvPolynomial.X i : MvPolynomial B.Edge ℤ) =
        ∑ X ∈ spanningQuasiTreeFinset B, ∏ i ∈ X, MvPolynomial.X i := by
      have hf : Finset.univ.filter (IsSpanningQuasiTree B) = spanningQuasiTreeFinset B := by
        ext X; simp
      rw [hf]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [ite_eq_left ((mem_spanningQuasiTreeFinset_iff B X).mp hX), map_one, one_mul]
    have h0 : ∑ X ∈ Finset.univ.filter (fun X ↦ ¬ IsSpanningQuasiTree B X),
        MvPolynomial.C (@ite ℤ (IsSpanningQuasiTree B X) (Classical.propDecidable _) 1 0) *
          ∏ i ∈ X, (MvPolynomial.X i : MvPolynomial B.Edge ℤ) = 0 := by
      refine Finset.sum_eq_zero fun X hX ↦ ?_
      rw [ite_eq_right (Finset.mem_filter.mp hX).2, map_zero, zero_mul]
    rw [h1, h0, add_zero]
  rw [← map_intCast_weightedQuasiTreePoly R B, hZ, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.mul_diagonal, hij]

/-- **Theorem 6.8 (`\label{thm:wmqtt}`, evaluation identity)**: for any directed bouquet `(B, ω)`
and edge weights `z : B.Edge → R` over a commutative ring `R`,
`Q(B)(z) = det (A(B) · diag(z) + I)`. -/
theorem eval_weightedQuasiTreePoly_bouquet {R : Type*} [CommRing R]
    {B : PaperLib.RibbonGraph.{u}} (hB : IsBouquet B) (ω : MapOrientation B) (z : B.Edge → R) :
    MvPolynomial.eval z (weightedQuasiTreePoly R B) =
      ((bouquetInterlaceMatrix B ω).map (Int.castRingHom R) * Matrix.diagonal z + 1).det := by
  rw [weightedQuasiTreePoly_bouquet_eq_det R hB ω, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.mul_diagonal, hij]

/-- **Theorem 6.9 (`\label{thm:wmqtt2}`, Weighted Matrix--Quasi-tree Theorem over any `CommRing`)**:
for any connected map `M`, orientation `ω`, spanning quasi-tree `T`, and invertible weights
`z : M.Edge → Rˣ`, `Q(M)(z) = det (A(M, ω, T) · Z_T + I) · ∏_{e ∈ T} z_e`, where `Z_T` has diagonal
entries `z_e⁻¹` for `e ∈ T` and `z_e` for `e ∉ T`. -/
theorem eval_weightedQuasiTreePoly_eq_det_mul_prod {R : Type*} [CommRing R]
    {M : PaperLib.RibbonGraph.{u}} {T : Finset M.Edge} (hT : IsSpanningQuasiTree M T)
    (ω : MapOrientation M) (z : M.Edge → Rˣ) :
    MvPolynomial.eval (fun e ↦ (z e : R)) (weightedQuasiTreePoly R M) =
      ((interlaceMatrix M ω T).map (Int.castRingHom R) *
        Matrix.diagonal (fun e ↦ if e ∈ T then (↑(z e)⁻¹ : R) else (z e : R)) + 1).det *
        ∏ e ∈ T, (z e : R) := by
  classical
  let B := partialDual M T
  have hB : IsBouquet B := (isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT
  let φ : M.Edge ≃ B.Edge := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let w : B.Edge → R := fun e ↦ if φ.symm e ∈ T then (↑(z (φ.symm e))⁻¹ : R) else (z (φ.symm e) : R)
  have hmat : (((bouquetInterlaceMatrix B (ω.toPartialDual T)).map (Int.castRingHom R) *
      Matrix.diagonal w + 1).submatrix φ φ) =
      ((interlaceMatrix M ω T).map (Int.castRingHom R) *
        Matrix.diagonal (fun e ↦ if e ∈ T then (↑(z e)⁻¹ : R) else (z e : R)) + 1) := by
    ext i j
    have hij := congrArg (Int.castRingHom R)
      (congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω T) i) j)
    change (Int.castRingHom R) (bouquetInterlaceMatrix B (ω.toPartialDual T) (φ i) (φ j)) =
      (Int.castRingHom R) (interlaceMatrix M ω T i j) at hij
    by_cases h : i = j
    · subst h
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply, Matrix.mul_diagonal,
        Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply, Matrix.one_apply_eq,
        Matrix.one_apply_eq, hij]
      simp only [w, Equiv.symm_apply_apply]
    · have hφ : φ i ≠ φ j := fun hc ↦ h (φ.injective hc)
      rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply, Matrix.mul_diagonal,
        Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply, Matrix.one_apply_ne hφ,
        Matrix.one_apply_ne h, add_zero, add_zero, hij]
      simp only [w, Equiv.symm_apply_apply]
  rw [← hmat, Matrix.det_submatrix_equiv_self,
    ← eval_weightedQuasiTreePoly_bouquet hB (ω.toPartialDual T) w,
    eval_weightedQuasiTreePoly, eval_weightedQuasiTreePoly, Finset.sum_mul]
  have hinj : Function.Injective
      (fun X : Finset M.Edge ↦ (symmDiff X T).map φ.toEmbedding) := fun X₁ X₂ h ↦ by
    have h' : symmDiff X₁ T = symmDiff X₂ T := Finset.map_injective φ.toEmbedding h
    ext e
    have he := Finset.ext_iff.mp h' e
    simp only [Finset.mem_symmDiff] at he
    tauto
  let emb : Finset M.Edge ↪ Finset B.Edge := ⟨fun X ↦ (symmDiff X T).map φ.toEmbedding, hinj⟩
  have hemb (Y : Finset M.Edge) : emb Y = (symmDiff Y T : Finset B.Edge) := by
    ext b; change b ∈ (symmDiff Y T).map φ.toEmbedding ↔ _; rw [Finset.mem_map_equiv]; rfl
  have hmap : spanningQuasiTreeFinset B = (spanningQuasiTreeFinset M).map emb := by
    ext S
    let S' : Finset M.Edge := S.map φ.symm.toEmbedding
    rw [mem_spanningQuasiTreeFinset_iff, Finset.mem_map]
    have hc : (symmDiff (symmDiff S' T) T).map φ.toEmbedding = S := by
      ext b
      simp only [S', Finset.mem_map_equiv, Finset.mem_symmDiff]
      tauto
    refine ⟨fun hS ↦ ⟨symmDiff S' T, ?_, hc⟩, ?_⟩
    · rw [mem_spanningQuasiTreeFinset_iff, isSpanningQuasiTree_partialDual_symmDiff_iff M T]
      have hS_eq : (symmDiff (symmDiff S' T) T : Finset B.Edge) = S :=
        (hemb (symmDiff S' T)).symm.trans hc
      exact hS_eq.symm ▸ hS
    · rintro ⟨X, hX, rfl⟩
      rw [hemb X]
      exact (isSpanningQuasiTree_partialDual_symmDiff_iff M T X).mp
        ((mem_spanningQuasiTreeFinset_iff M X).mp hX)
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  change ∏ e ∈ X, (z e : R) =
    (∏ b ∈ (symmDiff X T).map φ.toEmbedding, w b) * ∏ e ∈ T, (z e : R)
  rw [Finset.prod_map]
  have hw_eq : ∀ e : M.Edge, w (φ e) = if e ∈ T then (↑(z e)⁻¹ : R) else (z e : R) :=
    fun _ ↦ rfl
  simp_rw [Equiv.coe_toEmbedding, hw_eq]
  have hpf (S : Finset M.Edge) (g : M.Edge → R) :
      ∏ e ∈ S, g e = ∏ e : M.Edge, if e ∈ S then g e else 1 := by
    conv_lhs => rw [← Finset.univ_inter S]
    exact (Finset.prod_ite_mem Finset.univ S g).symm
  rw [hpf X, hpf (symmDiff X T), hpf T, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases heX : e ∈ X <;> by_cases heT : e ∈ T <;> simp [Finset.mem_symmDiff, heX, heT]

/-- Field formulation of Theorem 6.9 (`\label{thm:wmqtt2}`) for nonzero field weights
`z : M.Edge → F`. -/
theorem eval_weightedQuasiTreePoly_field {F : Type*} [Field F] {M : PaperLib.RibbonGraph.{u}}
    {T : Finset M.Edge} (hT : IsSpanningQuasiTree M T) (ω : MapOrientation M)
    (z : M.Edge → F) (hz : ∀ e, z e ≠ 0) :
    MvPolynomial.eval z (weightedQuasiTreePoly F M) =
      ((interlaceMatrix M ω T).map (Int.castRingHom F) *
        Matrix.diagonal (fun e ↦ if e ∈ T then (z e)⁻¹ else z e) + 1).det *
        ∏ e ∈ T, z e := by
  let u : M.Edge → Fˣ := fun e ↦ Units.mk0 (z e) (hz e)
  simpa [u] using eval_weightedQuasiTreePoly_eq_det_mul_prod hT ω u

/-- **Theorem 6.10 (`\label{thm:hurst}`)**: for any connected combinatorial map `M`, the complex
weighted quasi-tree generating polynomial `weightedQuasiTreePoly ℂ M` is Hurwitz stable. -/
theorem isHurwitzStable_weightedQuasiTreePoly {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    IsHurwitzStable (weightedQuasiTreePoly ℂ M) := by
  classical
  rw [isHurwitzStable_iff]
  intro w hw
  obtain ⟨T, hT⟩ := hM.exists_isSpanningQuasiTree
  let ω := defaultMapOrientation M
  have hwnz : ∀ e, w e ≠ 0 := fun e ↦ (ne_zero_and_inv_re_pos_of_re_pos (hw e)).1
  rw [eval_weightedQuasiTreePoly_field hT ω w hwnz]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hwnz e)
  let AR : Matrix M.Edge M.Edge ℝ := (interlaceMatrix M ω T).map (Int.castRingHom ℝ)
  have hSkewR : ARᵀ = -AR := by
    ext i j
    simpa [AR] using congrArg (Int.cast : ℤ → ℝ)
      (congrFun (congrFun (interlaceMatrix_transpose M ω T) i) j)
  have hcast : (interlaceMatrix M ω T).map (Int.castRingHom ℂ) = AR.map (algebraMap ℝ ℂ) := by
    ext i j; simp [AR]
  rw [hcast]
  refine det_skewSymm_mul_diagonal_add_one_ne_zero_of_re_pos hSkewR fun e ↦ ?_
  split_ifs with heT
  · exact (ne_zero_and_inv_re_pos_of_re_pos (hw e)).2
  · exact hw e

/-! ### 4. Bicycle Space `B₂(M)` and Berman's Divisibility Theorem (`\label{thm:bic}`) -/

private lemma mem_ker_map_zmod2_iff_rowSpan {E : Type*} [Fintype E]
    (B : Matrix E E ℤ) (v : E → ZMod 2) :
    v ∈ LinearMap.ker ((B.map (Int.castRingHom (ZMod 2))).mulVecLin) ↔
      ∀ w ∈ rowSpan B, ∑ j : E, (w j : ZMod 2) * v j = 0 := by
  classical
  let φ := Int.castRingHom (ZMod 2)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro hv w hw
    rcases mem_rowSpan_iff.mp hw with ⟨u, rfl⟩
    calc
      ∑ j : E, φ ((u ᵥ* B) j) * v j
        = ∑ j : E, (∑ i : E, φ (u i) * φ (B i j)) * v j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
      _ = ∑ i : E, φ (u i) * ∑ j : E, φ (B i j) * v j := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : E, φ (u i) * ((B.map φ *ᵥ v) i) := rfl
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hv i, Pi.zero_apply, mul_zero]
  · intro hw i
    have hi := hw (Pi.single i 1 ᵥ* B) (mem_rowSpan_iff.mpr ⟨Pi.single i 1, rfl⟩)
    rw [Pi.zero_apply, ← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- The unsigned binary interlace matrix `A₂(M, T)` over `ZMod 2`, obtained by reducing
`interlaceMatrix M ω T` modulo `2` (independent of `ω`). -/
noncomputable def binaryInterlaceMatrix (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) :
    Matrix M.Edge M.Edge (ZMod 2) :=
  (interlaceMatrix M (defaultMapOrientation M) T).map (Int.castRingHom (ZMod 2))

/-- `binaryInterlaceMatrix M T` agrees with `(interlaceMatrix M ω T).map (Int.castRingHom (ZMod 2))`
for every map orientation `ω` (independence from edge directions). -/
theorem binaryInterlaceMatrix_eq_map (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (T : Finset M.Edge) :
    (interlaceMatrix M ω T).map (Int.castRingHom (ZMod 2)) = binaryInterlaceMatrix M T := by
  let ω₀ := defaultMapOrientation M
  have hω : ω₀.reverseEdges (ω₀.diffEdges ω) = ω := ω₀.reverseEdges_diffEdges ω
  rw [← hω, interlaceMatrix_reverseEdges]
  ext i j
  simp only [binaryInterlaceMatrix, ω₀, Matrix.map_apply, matrixNegSet_apply]
  split_ifs
  · rfl
  · rw [map_neg, CharTwo.neg_eq]

/-- `binaryInterlaceMatrix M T` is symmetric. -/
@[simp]
theorem binaryInterlaceMatrix_transpose (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) :
    (binaryInterlaceMatrix M T)ᵀ = binaryInterlaceMatrix M T := by
  ext i j
  have h := congrArg (Int.castRingHom (ZMod 2))
    (congrFun (congrFun (interlaceMatrix_transpose M (defaultMapOrientation M) T) i) j)
  simpa [binaryInterlaceMatrix, CharTwo.neg_eq] using h

/-- `binaryInterlaceMatrix M T` has zero diagonal. -/
@[simp]
theorem binaryInterlaceMatrix_diag (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge)
    (e : M.Edge) :
    binaryInterlaceMatrix M T e e = 0 := by
  simp [binaryInterlaceMatrix]

/-- Independence of `ker (A₂(M, T) + I)` from the choice of spanning quasi-tree `T` (§6.4). -/
theorem ker_binaryInterlaceMatrix_add_one_eq {M : PaperLib.RibbonGraph.{u}} {T₁ T₂ : Finset M.Edge}
    (hT₁ : IsSpanningQuasiTree M T₁) (hT₂ : IsSpanningQuasiTree M T₂) :
    LinearMap.ker (binaryInterlaceMatrix M T₁ + 1).mulVecLin =
      LinearMap.ker (binaryInterlaceMatrix M T₂ + 1).mulVecLin := by
  let ω := defaultMapOrientation M
  have hmap (T : Finset M.Edge) :
      binaryInterlaceMatrix M T + 1 =
        (interlaceMatrix M ω T + 1).map (Int.castRingHom (ZMod 2)) := by
    ext i j; by_cases hij : i = j <;> simp [binaryInterlaceMatrix, ω, hij]
  rw [hmap T₁, hmap T₂]
  ext v
  rw [mem_ker_map_zmod2_iff_rowSpan, mem_ker_map_zmod2_iff_rowSpan,
    rowSpan_interlaceMatrix_add_one_eq hT₁ hT₂ ω]

/-- **Bicycle space `B₂(M)` of a combinatorial map** (§6.4): defined canonically as the infimum of
`ker (A₂(M, T) + I)` over all spanning quasi-trees `T` of `M` (which all coincide when `M` is
connected by `ker_binaryInterlaceMatrix_add_one_eq`). -/
noncomputable def mapBicycleSpace (M : PaperLib.RibbonGraph.{u}) :
    Submodule (ZMod 2) (M.Edge → ZMod 2) :=
  ⨅ (T : Finset M.Edge) (_ : IsSpanningQuasiTree M T),
    LinearMap.ker (binaryInterlaceMatrix M T + 1).mulVecLin

/-- On any map `M` and spanning quasi-tree `T` of `M`, `mapBicycleSpace M` equals
`LinearMap.ker (binaryInterlaceMatrix M T + 1).mulVecLin`. -/
theorem mapBicycleSpace_eq_ker {M : PaperLib.RibbonGraph.{u}} {T : Finset M.Edge}
    (hT : IsSpanningQuasiTree M T) :
    mapBicycleSpace M = LinearMap.ker (binaryInterlaceMatrix M T + 1).mulVecLin :=
  le_antisymm (iInf₂_le T hT)
    (le_iInf₂ fun _T' hT' ↦ (ker_binaryInterlaceMatrix_add_one_eq hT hT').le)

/-- **Theorem 6.11 (`\label{thm:bic}`)**: for any connected map `M`, the cardinality of its bicycle
space `mapBicycleSpace M` divides `spanningQuasiTreeCount M` (and hence `|K(M)|`). -/
theorem natCard_mapBicycleSpace_dvd_spanningQuasiTreeCount {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    Nat.card (mapBicycleSpace M) ∣ spanningQuasiTreeCount M := by
  obtain ⟨T, hT⟩ := hM.exists_isSpanningQuasiTree
  let ω := defaultMapOrientation M
  have hmap : binaryInterlaceMatrix M T + 1 =
      (interlaceMatrix M ω T + 1).map (Int.castRingHom (ZMod 2)) := by
    ext i j; by_cases hij : i = j <;> simp [binaryInterlaceMatrix, ω, hij]
  have hdet_eq := det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount hT ω
  have hdet_ne : (interlaceMatrix M ω T + 1).det ≠ 0 := by
    rw [hdet_eq]; exact_mod_cast (spanningQuasiTreeCount_pos hM).ne'
  rw [mapBicycleSpace_eq_ker hT, hmap]
  have hdvd := natCard_ker_zmod2_dvd_natCard_rowCokernel hdet_ne
  rwa [natCard_rowCokernel_of_det_ne_zero hdet_ne, hdet_eq, Int.natAbs_natCast] at hdvd

/-- Equivalent group-order divisibility form of Theorem 6.11 (`\label{thm:bic}`). -/
theorem natCard_mapBicycleSpace_dvd_natCard_mapCriticalGroup {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    Nat.card (mapBicycleSpace M) ∣ Nat.card (mapCriticalGroup M) := by
  rw [natCard_mapCriticalGroup_eq_spanningQuasiTreeCount hM]
  exact natCard_mapBicycleSpace_dvd_spanningQuasiTreeCount hM

/-- Classical Berman divisibility for connected finite multigraphs (§6.4): for any spanning tree `T`
of a connected multigraph `G`, the cardinality of the binary cycle--cocycle kernel
`ker (M₂(G, T))` divides `G.spanningTreeCount`. -/
theorem natCard_graphCycleCocycleMod2Ker_dvd_spanningTreeCount {α β : Type*}
    {G : Graph α β} [Finite V(G)] [Fintype E(G)] (hG : G.Connected)
    (o : G.Orientation) {T : Set β} (hT : T ∈ G.spanningTreeSets) :
    Nat.card (LinearMap.ker
      (((signedCycleCocycleMatrix G o hT).map (Int.castRingHom (ZMod 2))).mulVecLin)) ∣
      G.spanningTreeCount := by
  classical
  let M_int := signedCycleCocycleMatrix G o hT
  have heqv := classicalCriticalGroupEquivCycleCocycle o hT
  have hcoker_card : Nat.card (rowCokernel M_int) = G.spanningTreeCount := by
    rw [← Nat.card_congr heqv.toEquiv, natCard_classicalCriticalGroup_eq_spanningTreeCount G hG]
  have hpos : 0 < G.spanningTreeCount := hG.spanningTreeCount_pos
  have hdet_ne : M_int.det ≠ 0 := by
    by_contra h0
    let e := (Fintype.equivFin E(G)).symm
    obtain ⟨r, hrk, _, U, V, d, hd_pos, _, hSNF⟩ :=
      Matrix.exists_rect_smith_normal_form (M_int.submatrix e e)
    have hr_lt : r < Fintype.card E(G) := by
      by_contra hge
      have hrek : r = Fintype.card E(G) := le_antisymm hrk (not_lt.mp hge)
      subst hrek
      have hd0 : (Matrix.rectDiagonal (Fintype.card E(G)) (Fintype.card E(G)) d).det = 0 := by
        rw [← hSNF, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, h0,
          mul_zero, zero_mul]
      rw [Matrix.rectDiagonal_eq_diagonal, Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hd0
      obtain ⟨i, _, hi0⟩ := hd0
      exact (hd_pos i).ne' hi0
    have hinf : Infinite (rowCokernel M_int) := by
      have hU : IsUnit (U : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
      have hV : IsUnit (V : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp V.isUnit
      let eq_snf : rowCokernel (Matrix.rectDiagonal (Fintype.card E(G)) (Fintype.card E(G)) d) ≃+
          rowCokernel ((U : Matrix _ _ ℤ) * M_int.submatrix e e * (V : Matrix _ _ ℤ)) :=
        QuotientAddGroup.quotientAddEquivOfEq (by rw [hSNF])
      let eq_tot := eq_snf.trans
        ((rowCokernelEquivOfUnitMul hU hV).trans (rowCokernelEquivSubmatrix e M_int))
      let r_fin : Fin (Fintype.card E(G)) := ⟨r, hr_lt⟩
      let proj : rowCokernel (Matrix.rectDiagonal (Fintype.card E(G)) (Fintype.card E(G)) d) →+
          ℤ :=
        QuotientAddGroup.lift _
          { toFun := fun v ↦ v r_fin
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
          (fun v hv ↦ by
            rw [AddMonoidHom.mem_ker]
            rcases mem_rowSpan_iff.mp hv with ⟨u, rfl⟩
            change ∑ i : Fin (Fintype.card E(G)),
              u i * Matrix.rectDiagonal (Fintype.card E(G)) (Fintype.card E(G)) d i r_fin = 0
            exact Finset.sum_eq_zero fun i _ ↦ by
              by_cases hij : (i : ℕ) = r
              · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (le_of_eq hij.symm), mul_zero]
              · rw [Matrix.rectDiagonal_apply_ne _ _ _ hij, mul_zero])
      have hsurj : Function.Surjective proj := fun z ↦
        ⟨QuotientAddGroup.mk (fun j ↦ if j = r_fin then z else 0), by
          change (if r_fin = r_fin then z else 0) = z
          exact ite_eq_left rfl⟩
      have hinfR : Infinite
          (rowCokernel (Matrix.rectDiagonal (Fintype.card E(G)) (Fintype.card E(G)) d)) :=
        Infinite.of_surjective proj hsurj
      exact @Infinite.of_injective _ _ hinfR eq_tot eq_tot.injective
    have : Nat.card (rowCokernel M_int) = 0 := @Nat.card_eq_zero_of_infinite _ hinf
    omega
  rw [← hcoker_card]
  exact natCard_ker_zmod2_dvd_natCard_rowCokernel hdet_ne

end Papers.arxiv_2308_13342
