module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Silversmith, "Cross‐ratio degrees and
   triangulations", arXiv:2310.07377 (v2), https://arxiv.org/abs/2310.07377v2, DOI:
   https://doi.org/10.1112/blms.13148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polytope.PolygonTriangulation.Decompose
public import Papers.arxiv_2310_07377.DoubleMultiplicativity

/-!
# Cross-Ratio Degrees of Polygon Triangulations

This module completes the formalization of Rob Silversmith's *"Cross-ratio degrees and
triangulations"* (`arXiv:2310.07377v2`) under standard Lean axioms, establishing:

1. The moduli forgetful map `triangulationForgetMap K T`, the intrinsic
   triangulation cross-ratio degree `triangulationDegree T`, generic Zariski-open fiber counting,
   uniqueness, and dihedral invariance under rotation and reflection.
2. Corollary 2.6: `triangulationDegree T = 1` whenever
   `T` has no internal triangles (`T.internalTriangleCount = 0`).
3. Theorem 1.1: `triangulationDegree T = 2 ^ T.internalTriangleCount` for
   every triangulation `T` of a convex `n`-gon (`3 ≤ n`), together with the generic Zariski-open
   moduli fiber count over arbitrary algebraically closed characteristic-zero fields.
4. Bounds and exact small values for the maximum cross-ratio degree `C(n)` (`maxCrossRatioDegree`):
   `2 ^ (n / 2 - 2) ≤ maxCrossRatioDegree n` for `4 ≤ n`, and `C(3) = C(4) = C(5) = 1`,
   `C(6) = 2`.
5. Exact verification of Figure 1: the `13`-gon triangulation
   with `3` internal triangles, its explicit `10` incident boundary-edge quadruples, and
   `triangulationDegree example13Triangulation = 8`.

## Main declarations

* `Papers.arxiv_2310_07377.triangulationForgetMap`,
  `Papers.arxiv_2310_07377.triangulationDegree`: forgetful moduli map and triangulation
  cross-ratio degree.
* `Papers.arxiv_2310_07377.triangulationDegree_eq_one_of_internalTriangleCount_eq_zero`:
  Corollary 2.6 (`d_T = 1` when `I(T) = 0`).
* `Papers.arxiv_2310_07377.triangulationDegree_eq_pow_internalTriangleCount`,
  `Papers.arxiv_2310_07377.exists_zariskiOpen_triangulation_fiber_ncard_eq_pow`:
  Theorem 1.1 (`d_T = 2 ^ I(T)`) and generic moduli fiber cardinality.
* `Papers.arxiv_2310_07377.maxCrossRatioDegree`,
  `Papers.arxiv_2310_07377.two_pow_half_sub_two_le_maxCrossRatioDegree`,
  `Papers.arxiv_2310_07377.maxCrossRatioDegree_three`,
  `Papers.arxiv_2310_07377.maxCrossRatioDegree_four`,
  `Papers.arxiv_2310_07377.maxCrossRatioDegree_five`,
  `Papers.arxiv_2310_07377.maxCrossRatioDegree_six`: maximum cross-ratio degree `C(n)`.
* `Papers.arxiv_2310_07377.example13Triangulation`,
  `Papers.arxiv_2310_07377.example13Triangulation_internalTriangleCount`,
  `Papers.arxiv_2310_07377.triangulationDegree_example13Triangulation`: Figure 1 verification.

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`:
  * Section 1: `triangulationForgetMap`, `triangulationDegree`.
  * Section 1, Theorem 1.1:
    `triangulationDegree_eq_pow_internalTriangleCount`,
    `exists_zariskiOpen_triangulation_fiber_ncard_eq_pow`.
  * Section 1, Figure 1: `example13Diags`,
    `example13Triangulation`, `example13Triangulation_quadruples_oneIndexed`,
    `example13Triangulation_internalTriangleCount`, `triangulationDegree_example13Triangulation`.
  * Section 1, Open Problem (`C(n)`): `validCrossRatioFamilies`, `maxCrossRatioDegree`,
    `two_pow_half_sub_two_le_maxCrossRatioDegree`, `maxCrossRatioDegree_three`,
    `maxCrossRatioDegree_four`, `maxCrossRatioDegree_five`, `maxCrossRatioDegree_six`.
  * Section 2, Corollary 2.6:
    `triangulationDegree_eq_one_of_internalTriangleCount_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

open PaperLib PaperLib.AlgebraicGeometry

/-! ### 1. Triangulation forgetful map, cross-ratio degree, and dihedral invariance -/

section TriangulationDegreeDef

/-- The product of forgetful maps `π_T : M_{0, Fin n}(K) → ∏_{S ∈ U_T} M_{0, S}(K)` associated
to a convex `n`-gon triangulation `T`. -/
def triangulationForgetMap (K : Type*) [Field K] [DecidableEq K] {n : ℕ}
    (T : PolygonTriangulation n) :
    GenusZeroModuli K (Fin n) → ∀ S : T.diagonalQuadruples, GenusZeroModuli K S.1 :=
  GenusZeroModuli.forgetProd Subtype.val

lemma triangulationForgetMap_def (K : Type*) [Field K] [DecidableEq K] {n : ℕ}
    (T : PolygonTriangulation n) :
    triangulationForgetMap K T = GenusZeroModuli.forgetProd Subtype.val := rfl

/-- The cross-ratio degree `d_T` of a convex `n`-gon triangulation `T`. -/
noncomputable def triangulationDegree {n : ℕ} (T : PolygonTriangulation n) : ℕ :=
  crossRatioDegree (Fin n) T.diagonalQuadruples

lemma triangulationDegree_def {n : ℕ} (T : PolygonTriangulation n) :
    triangulationDegree T = crossRatioDegree (Fin n) T.diagonalQuadruples := rfl

/-- Generic Zariski-open moduli fiber counting for `triangulationForgetMap K T`. -/
theorem exists_zariskiOpen_triangulation_fiber_ncard_eq {n : ℕ} (hn : 3 ≤ n)
    (T : PolygonTriangulation n) (eS : ∀ S : T.diagonalQuadruples, Fin 4 ≃ S.1) :
    ∃ W : MvPolynomial T.diagonalQuadruples ℚ, W ≠ 0 ∧
      ∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
        (target : ∀ S : T.diagonalQuadruples, GenusZeroModuli K S.1),
        MvPolynomial.aeval
          (fun S : T.diagonalQuadruples ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1)
          W ≠ 0 →
        ({c : GenusZeroModuli K (Fin n) | triangulationForgetMap K T c = target}).Finite ∧
        ({c : GenusZeroModuli K (Fin n) | triangulationForgetMap K T c = target}).ncard =
          triangulationDegree T := by
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hU : T.diagonalQuadruples.card + 3 = Fintype.card (Fin n) := by
    rw [T.card_diagonalQuadruples, Fintype.card_fin]; omega
  simpa only [triangulationForgetMap_def, triangulationDegree_def] using
    exists_zariskiOpen_crossRatio_fiber_ncard_eq hcard hU eS

/-- Uniqueness of `triangulationDegree T` from an open moduli fiber count. -/
theorem triangulationDegree_eq_of_exists_zariskiOpen {n : ℕ} {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K] (hn : 3 ≤ n)
    (T : PolygonTriangulation n) (eS : ∀ S : T.diagonalQuadruples, Fin 4 ≃ S.1) {d : ℕ}
    (hopen : ∃ W₀ : MvPolynomial T.diagonalQuadruples K, W₀ ≠ 0 ∧
      ∀ target : ∀ S : T.diagonalQuadruples, GenusZeroModuli K S.1,
        MvPolynomial.eval
          (fun S : T.diagonalQuadruples ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1)
          W₀ ≠ 0 →
        ({c : GenusZeroModuli K (Fin n) | triangulationForgetMap K T c = target}).Finite ∧
        ({c : GenusZeroModuli K (Fin n) | triangulationForgetMap K T c = target}).ncard = d) :
    triangulationDegree T = d := by
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hU : T.diagonalQuadruples.card + 3 = Fintype.card (Fin n) := by
    rw [T.card_diagonalQuadruples, Fintype.card_fin]; omega
  exact crossRatioDegree_eq_of_exists_zariskiOpen hcard hU eS hopen

/-- Cyclic rotation preserves `triangulationDegree`. -/
@[simp] theorem triangulationDegree_rotate {n : ℕ} (T : PolygonTriangulation n) :
    triangulationDegree T.rotate = triangulationDegree T := by
  rw [triangulationDegree_def, triangulationDegree_def,
    PolygonTriangulation.diagonalQuadruples_rotate,
    ← funext (PolygonDiagonal.edgeRotateEquiv_apply (n := n))]
  exact crossRatioDegree_reindex (PolygonDiagonal.edgeRotateEquiv n) T.diagonalQuadruples

/-- Reflection preserves `triangulationDegree`. -/
@[simp] theorem triangulationDegree_reflect {n : ℕ} (T : PolygonTriangulation n) :
    triangulationDegree T.reflect = triangulationDegree T := by
  rw [triangulationDegree_def, triangulationDegree_def,
    PolygonTriangulation.diagonalQuadruples_reflect,
    ← funext (PolygonDiagonal.edgeReflectEquiv_apply (n := n))]
  exact crossRatioDegree_reindex (PolygonDiagonal.edgeReflectEquiv n) T.diagonalQuadruples

end TriangulationDegreeDef

/-! ### 2. Triangulations with no internal triangles and Theorem 1.1 (`d_T = 2 ^ I(T)`) -/

section MainTheorem

private lemma crossRatioDegree_subtype_of_image_coe {n m : ℕ} {U : Finset (Finset (Fin n))}
    {W : Finset (Fin n)} {U_sub : Finset (Finset (Fin m))} (e : Fin m ≃ W)
    (hQ : U.filter (· ⊆ W) = U_sub.image (fun A ↦ A.image (fun j ↦ (e j : Fin n)))) :
    crossRatioDegree W ((U.filter (· ⊆ W)).image (Finset.subtype (· ∈ W))) =
      crossRatioDegree (Fin m) U_sub := by
  have himg : (U.filter (· ⊆ W)).image (Finset.subtype (· ∈ W)) =
      U_sub.image (Finset.image e) := by
    rw [hQ, Finset.image_image]
    refine Finset.image_congr fun A _ ↦ ?_
    ext w
    simp only [Function.comp_apply, Finset.mem_subtype, Finset.mem_image, Subtype.ext_iff]
  rw [himg, crossRatioDegree_reindex e U_sub]

/-- **Corollary 2.6** (`cor:NoInternalTriangles`): any triangulation `T` of a convex `n`-gon
(`3 ≤ n`) with no internal triangles satisfies `triangulationDegree T = 1`. -/
theorem triangulationDegree_eq_one_of_internalTriangleCount_eq_zero :
    ∀ {n : ℕ}, 3 ≤ n → ∀ (T : PolygonTriangulation n), T.internalTriangleCount = 0 →
      triangulationDegree T = 1
  | n, hn, T, hI => by
    by_cases hn3 : n = 3
    · subst hn3
      have hU0 : T.diagonalQuadruples = ∅ := by
        rw [← Finset.card_eq_zero, T.card_diagonalQuadruples]
      rw [triangulationDegree_def, hU0, crossRatioDegree_three_empty (Fintype.card_fin 3)]
    · by_cases hn4 : n = 4
      · subst hn4
        have hcard : T.diagonalQuadruples.card = 1 := by rw [T.card_diagonalQuadruples]
        obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hcard
        have hS4 : S.card = 4 :=
          T.card_mem_diagonalQuadruples (hS ▸ Finset.mem_singleton_self S)
        rw [triangulationDegree_def, hS, crossRatioDegree_four_singleton (Fintype.card_fin 4) hS4]
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨i₁, i₂, i₃, X, Y, h12, h13, h23, hTX, hTY, hXY, huniv, hXn, hYn, hpart,
          T₁, T₂, e₁, e₂, hI₁, hI₂, hC₁, _, hQ₁, hQ₂⟩ :=
          T.exists_noInternal_binary_decomp hn5 hI
        have ih₁ := triangulationDegree_eq_one_of_internalTriangleCount_eq_zero
          (by omega : 3 ≤ X.card + 3) T₁ hI₁
        have ih₂ := triangulationDegree_eq_one_of_internalTriangleCount_eq_zero
          (by omega : 3 ≤ Y.card + 3) T₂ hI₂
        rw [triangulationDegree_def] at ih₁ ih₂ ⊢
        rw [crossRatioDegree_three_overlap h12 h13 h23 hTX hTY hXY huniv hpart]
        simp only [hC₁, ↓reduceIte]
        rw [crossRatioDegree_subtype_of_image_coe e₁ hQ₁,
          crossRatioDegree_subtype_of_image_coe e₂ hQ₂, ih₁, ih₂, one_mul]
termination_by n => n

private theorem triangulationDegree_eq_pow_aux :
    ∀ k : ℕ, ∀ {n : ℕ} (_ : 3 ≤ n) (T : PolygonTriangulation n),
      T.internalTriangleCount = k → triangulationDegree T = 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hn T hI
    rcases k with _ | k
    · rw [pow_zero]
      exact triangulationDegree_eq_one_of_internalTriangleCount_eq_zero hn T hI
    · obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, X, Y, Z, hnd, hSX, hSY, hSZ, hXY, hXZ, hYZ, huniv,
        hS₁, hS₂, hS₃, _, _, _, hpart, T_X, T_Y, T_Z, e_X, e_Y, e_Z, hIeq, _, _, _,
        hQX, hQY, hQZ⟩ := T.exists_internal_ternary_decomp (by omega)
      have ihX := ih T_X.internalTriangleCount (by omega) (by omega : 3 ≤ X.card + 4) T_X rfl
      have ihY := ih T_Y.internalTriangleCount (by omega) (by omega : 3 ≤ Y.card + 4) T_Y rfl
      have ihZ := ih T_Z.internalTriangleCount (by omega) (by omega : 3 ≤ Z.card + 4) T_Z rfl
      rw [triangulationDegree_def] at ihX ihY ihZ ⊢
      have hU_card : T.diagonalQuadruples.card + 3 = Fintype.card (Fin n) := by
        rw [T.card_diagonalQuadruples, Fintype.card_fin]; omega
      have hdm := crossRatioDegree_double_multiplicative hnd hSX hSY hSZ hXY hXZ hYZ huniv
        hU_card (fun _ hS ↦ T.card_mem_diagonalQuadruples hS) hS₁ hS₂ hS₃ hpart
      dsimp only at hdm
      have hX_deg := crossRatioDegree_subtype_of_image_coe e_X hQX
      have hY_deg := crossRatioDegree_subtype_of_image_coe e_Y hQY
      have hZ_deg := crossRatioDegree_subtype_of_image_coe e_Z hQZ
      rw [hdm, hX_deg, hY_deg, hZ_deg, ihX, ihY, ihZ]
      have hpow : k + 1 = T_X.internalTriangleCount + T_Y.internalTriangleCount +
          T_Z.internalTriangleCount + 1 := by omega
      rw [hpow, pow_add, pow_add, pow_add, pow_one]; ring

/-- **Theorem 1.1** (`thm:main`): for every triangulation `T` of a convex `n`-gon (`3 ≤ n`),
`triangulationDegree T = 2 ^ T.internalTriangleCount`. -/
theorem triangulationDegree_eq_pow_internalTriangleCount {n : ℕ} (hn : 3 ≤ n)
    (T : PolygonTriangulation n) :
    triangulationDegree T = 2 ^ T.internalTriangleCount :=
  triangulationDegree_eq_pow_aux T.internalTriangleCount hn T rfl

/-- Generic Zariski-open moduli fiber cardinality formulation of Theorem 1.1: for every
triangulation `T` of a convex `n`-gon (`3 ≤ n`) and choice of `4`-element markings `eS`, there
exists a nonzero rational polynomial `W` such that over every algebraically closed
characteristic-zero field `K` and every `target` outside `{W = 0}`, the fiber of
`triangulationForgetMap K T` over `target` is finite of cardinality
`2 ^ T.internalTriangleCount`. -/
theorem exists_zariskiOpen_triangulation_fiber_ncard_eq_pow {n : ℕ} (hn : 3 ≤ n)
    (T : PolygonTriangulation n) (eS : ∀ S : T.diagonalQuadruples, Fin 4 ≃ S.1) :
    ∃ W : MvPolynomial T.diagonalQuadruples ℚ, W ≠ 0 ∧
      ∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
        (target : ∀ S : T.diagonalQuadruples, GenusZeroModuli K S.1),
        MvPolynomial.aeval
          (fun S : T.diagonalQuadruples ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1)
          W ≠ 0 →
        ({c : GenusZeroModuli K (Fin n) | triangulationForgetMap K T c = target}).Finite ∧
        ({c : GenusZeroModuli K (Fin n) | triangulationForgetMap K T c = target}).ncard =
          2 ^ T.internalTriangleCount := by
  obtain ⟨W, hW0, hW⟩ := exists_zariskiOpen_triangulation_fiber_ncard_eq hn T eS
  exact ⟨W, hW0, fun K _ _ _ _ target hy ↦
    ⟨(hW K target hy).1, (hW K target hy).2.trans
      (triangulationDegree_eq_pow_internalTriangleCount hn T)⟩⟩

/-- Every fan triangulation has cross-ratio degree `1`. -/
@[simp] theorem triangulationDegree_fan {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    triangulationDegree (PolygonTriangulation.fan n v) = 1 := by
  rw [triangulationDegree_eq_pow_internalTriangleCount hn,
    PolygonTriangulation.internalTriangleCount_fan, pow_zero]

end MainTheorem

/-! ### 3. Open problem: maximum cross-ratio degree `C(n)` and exact small values -/

section OpenProblem

/-- The finite set of all valid cross-ratio families `U` of `n - 3` four-element subsets of
`Fin n`. -/
def validCrossRatioFamilies (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter fun U ↦ U.card + 3 = n ∧ ∀ S ∈ U, S.card = 4

lemma validCrossRatioFamilies_def (n : ℕ) :
    validCrossRatioFamilies n =
      Finset.univ.filter (fun U ↦ U.card + 3 = n ∧ ∀ S ∈ U, S.card = 4) := rfl

@[simp, grind =] theorem mem_validCrossRatioFamilies_iff {n : ℕ} {U : Finset (Finset (Fin n))} :
    U ∈ validCrossRatioFamilies n ↔ U.card + 3 = n ∧ ∀ S ∈ U, S.card = 4 := by
  simp [validCrossRatioFamilies_def]

/-- The maximum cross-ratio degree `C(n)` over all valid collections of `n - 3` four-element
subsets of `Fin n`. -/
noncomputable def maxCrossRatioDegree (n : ℕ) : ℕ :=
  (validCrossRatioFamilies n).sup (crossRatioDegree (Fin n))

lemma maxCrossRatioDegree_def (n : ℕ) :
    maxCrossRatioDegree n = (validCrossRatioFamilies n).sup (crossRatioDegree (Fin n)) := rfl

/-- Any valid cross-ratio degree on `Fin n` is at most `maxCrossRatioDegree n`. -/
theorem crossRatioDegree_le_maxCrossRatioDegree {n : ℕ} {U : Finset (Finset (Fin n))}
    (hU_card : U.card + 3 = n) (hU_four : ∀ S ∈ U, S.card = 4) :
    crossRatioDegree (Fin n) U ≤ maxCrossRatioDegree n :=
  Finset.le_sup (f := crossRatioDegree (Fin n))
    (mem_validCrossRatioFamilies_iff.mpr ⟨hU_card, hU_four⟩)

/-- Every triangulation cross-ratio degree is bounded above by `maxCrossRatioDegree n`. -/
theorem triangulationDegree_le_maxCrossRatioDegree {n : ℕ} (hn : 3 ≤ n)
    (T : PolygonTriangulation n) :
    triangulationDegree T ≤ maxCrossRatioDegree n :=
  crossRatioDegree_le_maxCrossRatioDegree
    (by rw [T.card_diagonalQuadruples]; omega)
    (fun _ hS ↦ T.card_mem_diagonalQuadruples hS)

/-- Lower bound `2 ^ (⌊n / 2⌋ - 2) ≤ C(n)` for `4 ≤ n` via the inscribed `⌊n / 2⌋`-gon
triangulation. -/
theorem two_pow_half_sub_two_le_maxCrossRatioDegree {n : ℕ} (hn : 4 ≤ n) :
    2 ^ (n / 2 - 2) ≤ maxCrossRatioDegree n := by
  have h := triangulationDegree_le_maxCrossRatioDegree (by omega : 3 ≤ n)
    (PolygonTriangulation.inscribedHalfGon n hn)
  rwa [triangulationDegree_eq_pow_internalTriangleCount (by omega : 3 ≤ n),
    PolygonTriangulation.internalTriangleCount_inscribedHalfGon n hn] at h

/-- Exact value `C(3) = 1`. -/
theorem maxCrossRatioDegree_three : maxCrossRatioDegree 3 = 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun U hU ↦ ?_
    obtain ⟨hU_card, -⟩ := mem_validCrossRatioFamilies_iff.mp hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hU0, crossRatioDegree_three_empty (Fintype.card_fin 3)]
  · simpa [triangulationDegree_fan (by omega : 3 ≤ 3) ⟨0, by omega⟩] using
      triangulationDegree_le_maxCrossRatioDegree (by omega : 3 ≤ 3)
        (PolygonTriangulation.fan 3 ⟨0, by omega⟩)

/-- Exact value `C(4) = 1`. -/
theorem maxCrossRatioDegree_four : maxCrossRatioDegree 4 = 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun U hU ↦ ?_
    obtain ⟨hU_card, hU_four⟩ := mem_validCrossRatioFamilies_iff.mp hU
    obtain ⟨S, hS⟩ := Finset.card_eq_one.mp (by omega : U.card = 1)
    have hS4 : S.card = 4 := hU_four S (hS ▸ Finset.mem_singleton_self S)
    rw [hS, crossRatioDegree_four_singleton (Fintype.card_fin 4) hS4]
  · simpa [triangulationDegree_fan (by omega : 3 ≤ 4) ⟨0, by omega⟩] using
      triangulationDegree_le_maxCrossRatioDegree (by omega : 3 ≤ 4)
        (PolygonTriangulation.fan 4 ⟨0, by omega⟩)

/-- Every valid cross-ratio family on a `5`-element index set has cross-ratio degree `1`. -/
theorem crossRatioDegree_eq_one_of_card_five {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 5) {U : Finset (Finset I)}
    (hU_card : U.card + 3 = 5) (hU_four : ∀ S ∈ U, S.card = 4) :
    crossRatioDegree I U = 1 := by
  obtain ⟨S₁, S₂, hne, rfl⟩ := Finset.card_eq_two.mp (by omega : U.card = 2)
  have h14 : S₁.card = 4 := hU_four S₁ (Finset.mem_insert_self _ _)
  have h24 : S₂.card = 4 := hU_four S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hun : (S₁ ∪ S₂).card ≤ 5 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, hcard])
  have hinter_sum := Finset.card_inter_add_card_union S₁ S₂
  have hinter_le4 : (S₁ ∩ S₂).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_left).trans h14.le
  have hne_inter : (S₁ ∩ S₂).card ≠ 4 := fun h4 ↦ hne (by
    have h1 : S₁ ∩ S₂ = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [h4, h14])
    have h2 : S₁ ∩ S₂ = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [h4, h24])
    exact h1.symm.trans h2)
  have hinter3 : (S₁ ∩ S₂).card = 3 := by omega
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hIeq⟩ := Finset.card_eq_three.mp hinter3
  let T : Finset I := {i₁, i₂, i₃}
  let X : Finset I := S₁ \ T
  let Y : Finset I := S₂ \ T
  have hT1 : T ⊆ S₁ := by dsimp only [T]; rw [← hIeq]; exact Finset.inter_subset_left
  have hT2 : T ⊆ S₂ := by dsimp only [T]; rw [← hIeq]; exact Finset.inter_subset_right
  have hX1 : (S₁ \ T).card + T.card = S₁.card := Finset.card_sdiff_add_card_eq_card hT1
  have hY2 : (S₂ \ T).card + T.card = S₂.card := Finset.card_sdiff_add_card_eq_card hT2
  have hT3 : T.card = 3 := by dsimp only [T]; rw [← hIeq]; exact hinter3
  have hX1c : X.card = 1 := by dsimp only [X]; omega
  have hY1c : Y.card = 1 := by dsimp only [Y]; omega
  have hTX : Disjoint T X := disjoint_sdiff_self_right
  have hTY : Disjoint T Y := disjoint_sdiff_self_right
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    (Finset.mem_sdiff.mp hz1).2 (by
      dsimp only [T]; rw [← hIeq]
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz1).1, (Finset.mem_sdiff.mp hz2).1⟩)
  have hTX_eq : T ∪ X = S₁ := Finset.union_sdiff_of_subset hT1
  have hTY_eq : T ∪ Y = S₂ := Finset.union_sdiff_of_subset hT2
  have huniv : T ∪ X ∪ Y = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hd : Disjoint (T ∪ X) Y := Finset.disjoint_union_left.mpr ⟨hTY, hXY⟩
    rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hTX, hT3, hX1c, hY1c, hcard]
  have hpart : ∀ S ∈ ({S₁, S₂} : Finset (Finset I)), S ⊆ T ∪ X ∨ S ⊆ T ∪ Y := by
    intro S hS; rcases Finset.mem_insert.mp hS with rfl | hS'
    · left; rw [hTX_eq]
    · right; rw [Finset.mem_singleton.mp hS', hTY_eq]
  rw [crossRatioDegree_three_overlap h12 h13 h23 hTX hTY hXY huniv hpart]
  have hnot_S₂X : ¬ S₂ ⊆ T ∪ X := fun h ↦ by
    have hEq := Finset.eq_of_subset_of_card_le (h.trans hTX_eq.le) (by rw [h14, h24])
    exact hne hEq.symm
  have hnot_S₁Y : ¬ S₁ ⊆ T ∪ Y := fun h ↦ by
    have hEq := Finset.eq_of_subset_of_card_le (h.trans hTY_eq.le) (by rw [h14, h24])
    exact hne hEq
  have hUX_eq : ({S₁, S₂} : Finset (Finset I)).filter (· ⊆ T ∪ X) = {S₁} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hsub⟩ ↦ h.elim id (fun h2 ↦ absurd (h2 ▸ hsub) hnot_S₂X),
      fun h ↦ ⟨Or.inl h, h ▸ hTX_eq ▸ le_rfl⟩⟩
  have hUY_eq : ({S₁, S₂} : Finset (Finset I)).filter (· ⊆ T ∪ Y) = {S₂} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hsub⟩ ↦ h.elim (fun h1 ↦ absurd (h1 ▸ hsub) hnot_S₁Y) id,
      fun h ↦ ⟨Or.inr h, h ▸ hTY_eq ▸ le_rfl⟩⟩
  rw [hUX_eq, hUY_eq, Finset.card_singleton, hX1c]; simp only [↓reduceIte]
  rw [Finset.image_singleton, Finset.image_singleton]
  have hAX4 : Fintype.card ↥(T ∪ X) = 4 := by rw [Fintype.card_coe, hTX_eq, h14]
  have hAY4 : Fintype.card ↥(T ∪ Y) = 4 := by rw [Fintype.card_coe, hTY_eq, h24]
  have hsub1 : (S₁.subtype (· ∈ T ∪ X)).card = 4 := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ hTX_eq ▸ hx), h14]
  have hsub2 : (S₂.subtype (· ∈ T ∪ Y)).card = 4 := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ hTY_eq ▸ hx), h24]
  rw [crossRatioDegree_four_singleton hAX4 hsub1, crossRatioDegree_four_singleton hAY4 hsub2,
    mul_one]

/-- Exact value `C(5) = 1`. -/
theorem maxCrossRatioDegree_five : maxCrossRatioDegree 5 = 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun U hU ↦ ?_
    obtain ⟨hU_card, hU_four⟩ := mem_validCrossRatioFamilies_iff.mp hU
    rw [crossRatioDegree_eq_one_of_card_five (Fintype.card_fin 5) hU_card hU_four]
  · simpa [triangulationDegree_fan (by omega : 3 ≤ 5) ⟨0, by omega⟩] using
      triangulationDegree_le_maxCrossRatioDegree (by omega : 3 ≤ 5)
        (PolygonTriangulation.fan 5 ⟨0, by omega⟩)

private lemma finset_eq_pair_of_six {I : Type*} [DecidableEq I] {i₁ i₂ i₃ i₄ i₅ i₆ : I}
    (hmem : ∀ x : I, x = i₁ ∨ x = i₂ ∨ x = i₃ ∨ x = i₄ ∨ x = i₅ ∨ x = i₆) {A : Finset I}
    (h1 : i₁ ∈ A) (h2 : i₂ ∈ A) (h3 : i₃ ∉ A) (h4 : i₄ ∉ A) (h5 : i₅ ∉ A) (h6 : i₆ ∉ A) :
    A = {i₁, i₂} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ h1) (· ▸ h2)⟩
  rcases hmem x with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl, absurd hx h3, absurd hx h4, absurd hx h5, absurd hx h6]

private lemma finset_eq_triple5_of_six {I : Type*} [DecidableEq I] {i₁ i₂ i₃ i₄ i₅ i₆ : I}
    (hmem : ∀ x : I, x = i₁ ∨ x = i₂ ∨ x = i₃ ∨ x = i₄ ∨ x = i₅ ∨ x = i₆) {A : Finset I}
    (h1 : i₁ ∈ A) (h2 : i₂ ∈ A) (h3 : i₃ ∉ A) (h4 : i₄ ∉ A) (h5 : i₅ ∈ A) (h6 : i₆ ∉ A) :
    A = {i₁, i₂, i₅} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases hmem x with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), absurd hx h3, absurd hx h4, Or.inr (Or.inr rfl),
      absurd hx h6]
  · rintro (rfl | rfl | rfl) <;> assumption

private lemma finset_eq_triple6_of_six {I : Type*} [DecidableEq I] {i₁ i₂ i₃ i₄ i₅ i₆ : I}
    (hmem : ∀ x : I, x = i₁ ∨ x = i₂ ∨ x = i₃ ∨ x = i₄ ∨ x = i₅ ∨ x = i₆) {A : Finset I}
    (h1 : i₁ ∈ A) (h2 : i₂ ∈ A) (h3 : i₃ ∉ A) (h4 : i₄ ∉ A) (h5 : i₅ ∉ A) (h6 : i₆ ∈ A) :
    A = {i₁, i₂, i₆} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases hmem x with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), absurd hx h3, absurd hx h4, absurd hx h5,
      Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl) <;> assumption

private lemma finset_compl_eq_pair_of_six {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ i₅ i₆ : I}
    (hmem : ∀ x : I, x = i₁ ∨ x = i₂ ∨ x = i₃ ∨ x = i₄ ∨ x = i₅ ∨ x = i₆) {A : Finset I}
    (h1 : i₁ ∈ A) (h2 : i₂ ∈ A) (h3 : i₃ ∉ A) (h4 : i₄ ∉ A) (h5 : i₅ ∈ A) (h6 : i₆ ∈ A) :
    (Aᶜ : Finset I) = {i₃, i₄} := by
  ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ h3) (· ▸ h4)⟩
  rcases hmem x with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [absurd h1 hx, absurd h2 hx, Or.inl rfl, Or.inr rfl, absurd h5 hx, absurd h6 hx]

private lemma finset_ext_six {I : Type*} {i₁ i₂ i₃ i₄ i₅ i₆ : I}
    (hmem : ∀ x : I, x = i₁ ∨ x = i₂ ∨ x = i₃ ∨ x = i₄ ∨ x = i₅ ∨ x = i₆) {A B : Finset I}
    (ha1 : i₁ ∈ A) (ha2 : i₂ ∈ A) (ha3 : i₃ ∉ A) (ha4 : i₄ ∉ A)
    (hb1 : i₁ ∈ B) (hb2 : i₂ ∈ B) (hb3 : i₃ ∉ B) (hb4 : i₄ ∉ B)
    (h5 : i₅ ∈ A ↔ i₅ ∈ B) (h6 : i₆ ∈ A ↔ i₆ ∈ B) : A = B := by
  ext x; rcases hmem x with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true ha1 hb1, iff_of_true ha2 hb2, iff_of_false ha3 hb3, iff_of_false ha4 hb4,
    h5, h6]

/-- Every valid cross-ratio family on a `6`-element index set has cross-ratio degree at most `2`. -/
theorem crossRatioDegree_le_two_of_card_six {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 6) {U : Finset (Finset I)}
    (hU_card : U.card + 3 = 6) (hU_four : ∀ S ∈ U, S.card = 4) :
    crossRatioDegree I U ≤ 2 := by
  obtain ⟨S₁, hS₁⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨i₁, i₂, i₃, i₄, h12, h13, h14, h23, h24, h34, hS₁eq⟩ :=
    Finset.card_eq_four.mp (hU_four S₁ hS₁)
  subst hS₁eq
  have hSc_card : (({i₁, i₂, i₃, i₄} : Finset I)ᶜ : Finset I).card = 2 := by
    have h4 : ({i₁, i₂, i₃, i₄} : Finset I).card = 4 := by
      simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    have hsum := Finset.card_add_card_compl ({i₁, i₂, i₃, i₄} : Finset I)
    rw [h4, hcard] at hsum; omega
  obtain ⟨i₅, i₆, h56, hSce⟩ := Finset.card_eq_two.mp hSc_card
  have hi5 : i₅ ∉ ({i₁, i₂, i₃, i₄} : Finset I) :=
    Finset.mem_compl.mp (hSce ▸ Finset.mem_insert_self _ _)
  have hi6 : i₆ ∉ ({i₁, i₂, i₃, i₄} : Finset I) :=
    Finset.mem_compl.mp (hSce ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [crossRatioDegree_goldner_recursion_valid (by rw [hcard]; exact hU_card) hU_four
    h12 h13 h14 h23 h24 h34 hS₁]
  set ValidA₁ := (goldnerPartitions U i₁ i₂ i₃ i₄).filter fun A₁ ↦
    (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2 ∧
    (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2
  have hmem_I : ∀ x : I, x = i₁ ∨ x = i₂ ∨ x = i₃ ∨ x = i₄ ∨ x = i₅ ∨ x = i₆ := fun x ↦ by
    by_cases hx : x ∈ ({i₁, i₂, i₃, i₄} : Finset I)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
    · have hxc : x ∈ ({i₁, i₂, i₃, i₄} : Finset I)ᶜ := Finset.mem_compl.mpr hx
      rw [hSce, Finset.mem_insert, Finset.mem_singleton] at hxc
      rcases hxc with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hA₁_card_bound : ∀ A₁ ∈ ValidA₁, 2 ≤ A₁.card ∧ A₁.card ≤ 4 := fun A₁ hA₁ ↦ by
    obtain ⟨hi1, hi2, hi3, hi4, -⟩ :=
      mem_goldnerPartitions_iff.mp (Finset.mem_filter.mp hA₁).1
    have h2 : 2 ≤ A₁.card := by
      simpa [Finset.card_pair h12] using Finset.card_le_card
        (Finset.insert_subset hi1 (Finset.singleton_subset_iff.mpr hi2))
    have h2c : 2 ≤ A₁ᶜ.card := by
      simpa [Finset.card_pair h34] using Finset.card_le_card
        (Finset.insert_subset (Finset.mem_compl.mpr hi3)
          (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi4)))
    have hsum := Finset.card_add_card_compl A₁; rw [hcard] at hsum; omega
  have hterm_one : ∀ A₁ ∈ ValidA₁,
      crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) *
      crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) = 1 := by
    intro A₁ hA₁
    obtain ⟨hgp, hb1, hb2⟩ := Finset.mem_filter.mp hA₁
    have hsum := Finset.card_add_card_compl A₁; rw [hcard] at hsum
    obtain ⟨hlo, hhi⟩ := hA₁_card_bound A₁ hA₁
    have hfour1 : ∀ s ∈ splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁, s.card = 4 := fun s hs ↦ by
      rw [splitSubsetsOne_def, Finset.mem_image] at hs
      rcases hs with ⟨S, hSF, rfl⟩
      rw [splitFilterOne_def, Finset.mem_filter, Finset.mem_erase] at hSF
      exact card_image_mapToOne_of_card_inter (hU_four S hSF.1.2) hSF.2
    have hfour2 : ∀ s ∈ splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁, s.card = 4 := fun s hs ↦ by
      rw [splitSubsetsTwo_def, Finset.mem_image] at hs
      rcases hs with ⟨S, hSF, rfl⟩
      rw [splitFilterTwo_def, Finset.mem_filter, Finset.mem_erase] at hSF
      exact card_image_mapToTwo_of_card_inter (hU_four S hSF.1.2) hSF.2
    have hd1 : crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) = 1 := by
      have hc : Fintype.card (Option A₁) = A₁.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
      rcases Nat.lt_trichotomy A₁.card 3 with h2 | h3 | h4
      · have he0 : splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁ = ∅ :=
          Finset.card_eq_zero.mp (by rw [hb1]; omega)
        rw [he0, crossRatioDegree_three_empty (by omega)]
      · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp
          (by rw [hb1, h3] : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = 1)
        have hs4 : s.card = 4 := hfour1 s (hs ▸ Finset.mem_singleton_self s)
        rw [hs, crossRatioDegree_four_singleton (by omega) hs4]
      · exact crossRatioDegree_eq_one_of_card_five (by omega) (by rw [hb1]; omega) hfour1
    have hd2 : crossRatioDegree (Option (A₁ᶜ : Finset I))
        (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) = 1 := by
      have hc : Fintype.card (Option (A₁ᶜ : Finset I)) = A₁ᶜ.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
      rcases Nat.lt_trichotomy A₁ᶜ.card 3 with h2 | h3 | h4
      · have he0 : splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁ = ∅ :=
          Finset.card_eq_zero.mp (by rw [hb2]; omega)
        rw [he0, crossRatioDegree_three_empty (by omega)]
      · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp
          (by rw [hb2, h3] : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = 1)
        have hs4 : s.card = 4 := hfour2 s (hs ▸ Finset.mem_singleton_self s)
        rw [hs, crossRatioDegree_four_singleton (by omega) hs4]
      · exact crossRatioDegree_eq_one_of_card_five (by omega) (by rw [hb2]; omega) hfour2
    rw [hd1, hd2, one_mul]
  let tag : Finset I → Bool × Bool := fun A₁ ↦ (decide (i₅ ∈ A₁), decide (i₆ ∈ A₁))
  have htag_inj : Set.InjOn tag ValidA₁ := fun A hA B hB hEq ↦ by
    obtain ⟨ha1, ha2, ha3, ha4, -⟩ := mem_goldnerPartitions_iff.mp (Finset.mem_filter.mp hA).1
    obtain ⟨hb1, hb2, hb3, hb4, -⟩ := mem_goldnerPartitions_iff.mp (Finset.mem_filter.mp hB).1
    have h5 : i₅ ∈ A ↔ i₅ ∈ B := by simpa [tag] using congrArg Prod.fst hEq
    have h6 : i₆ ∈ A ↔ i₆ ∈ B := by simpa [tag] using congrArg Prod.snd hEq
    exact finset_ext_six hmem_I ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 h5 h6
  have hno_ff_mid : ∀ A B : Finset I, A ∈ ValidA₁ → B ∈ ValidA₁ →
      tag A = (false, false) → (tag B = (true, false) ∨ tag B = (false, true)) → False := by
    intro A B hA hB htagA htagB
    obtain ⟨hgpA, hb1A, -⟩ := Finset.mem_filter.mp hA
    obtain ⟨hgpB, hb1B, -⟩ := Finset.mem_filter.mp hB
    obtain ⟨ha1, ha2, ha3, ha4, hnoA⟩ := mem_goldnerPartitions_iff.mp hgpA
    obtain ⟨hb1, hb2, hb3, hb4, -⟩ := mem_goldnerPartitions_iff.mp hgpB
    have h5An : i₅ ∉ A := by simpa [tag] using congrArg Prod.fst htagA
    have h6An : i₆ ∉ A := by simpa [tag] using congrArg Prod.snd htagA
    have hA_eq : A = {i₁, i₂} := finset_eq_pair_of_six hmem_I ha1 ha2 ha3 ha4 h5An h6An
    have hB_card3 : B.card = 3 := by
      rcases htagB with htf | hft
      · have h5 : i₅ ∈ B := by simpa [tag] using congrArg Prod.fst htf
        have h6n : i₆ ∉ B := by simpa [tag] using congrArg Prod.snd htf
        have hBeq := finset_eq_triple5_of_six hmem_I hb1 hb2 hb3 hb4 h5 h6n
        have h15 : i₁ ≠ i₅ := fun h ↦ hi5 (h ▸ by simp)
        have h25 : i₂ ≠ i₅ := fun h ↦ hi5 (h ▸ by simp)
        rw [hBeq]; simp [Finset.card_insert_of_notMem, h12, h15, h25]
      · have h5n : i₅ ∉ B := by simpa [tag] using congrArg Prod.fst hft
        have h6 : i₆ ∈ B := by simpa [tag] using congrArg Prod.snd hft
        have hBeq := finset_eq_triple6_of_six hmem_I hb1 hb2 hb3 hb4 h5n h6
        have h16 : i₁ ≠ i₆ := fun h ↦ hi6 (h ▸ by simp)
        have h26 : i₂ ≠ i₆ := fun h ↦ hi6 (h ▸ by simp)
        rw [hBeq]; simp [Finset.card_insert_of_notMem, h12, h16, h26]
    have hsplitA0 : (splitFilterOne U {i₁, i₂, i₃, i₄} A).card = 0 := by
      have hsub : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A).card = 0 := by
        rw [hb1A, hA_eq, Finset.card_pair h12]
      rwa [splitSubsetsOne_def, Finset.card_eq_zero, Finset.image_eq_empty,
        ← Finset.card_eq_zero] at hsub
    have hT_le1 : ∀ T ∈ U.erase {i₁, i₂, i₃, i₄}, (T ∩ A).card ≤ 1 := fun T hT ↦ by
      have hge3 : ¬ (3 ≤ (T ∩ A).card) := fun h3 ↦ by
        have hm : T ∈ splitFilterOne U {i₁, i₂, i₃, i₄} A := by
          rw [splitFilterOne_def, Finset.mem_filter]; exact ⟨hT, h3⟩
        have hpos : 0 < (splitFilterOne U {i₁, i₂, i₃, i₄} A).card := Finset.card_pos.mpr ⟨T, hm⟩
        omega
      have hne2 := hnoA T hT; omega
    have hsplitB0 : (splitFilterOne U {i₁, i₂, i₃, i₄} B).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [splitFilterOne_def, Finset.mem_filter] at hT
      have hleA := hT_le1 T hT.1
      have hB_sub : ∀ c, B ⊆ A ∪ {c} → (T ∩ B).card ≤ 2 := fun c hc ↦ by
        have hsub : T ∩ B ⊆ (T ∩ A) ∪ {c} := fun x hx ↦ by
          rcases Finset.mem_inter.mp hx with ⟨hxT, hxB⟩
          rcases Finset.mem_union.mp (hc hxB) with hxA | hxc
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxT, hxA⟩)
          · exact Finset.mem_union_right _ hxc
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le (T ∩ A) {c}
        rw [Finset.card_singleton] at hu; omega
      have hcardB : (T ∩ B).card ≤ 2 := by
        rcases htagB with htf | hft
        · have h5 : i₅ ∈ B := by simpa [tag] using congrArg Prod.fst htf
          have h6n : i₆ ∉ B := by simpa [tag] using congrArg Prod.snd htf
          refine hB_sub i₅ fun x hx ↦ ?_
          rw [finset_eq_triple5_of_six hmem_I hb1 hb2 hb3 hb4 h5 h6n] at hx
          rw [hA_eq]; simpa [Finset.mem_union] using hx
        · have h5n : i₅ ∉ B := by simpa [tag] using congrArg Prod.fst hft
          have h6 : i₆ ∈ B := by simpa [tag] using congrArg Prod.snd hft
          refine hB_sub i₆ fun x hx ↦ ?_
          rw [finset_eq_triple6_of_six hmem_I hb1 hb2 hb3 hb4 h5n h6] at hx
          rw [hA_eq]; simpa [Finset.mem_union] using hx
      have := hT.2; omega
    have hB_one : (splitSubsetsOne U {i₁, i₂, i₃, i₄} B).card = 1 := by omega
    have hle : (splitSubsetsOne U {i₁, i₂, i₃, i₄} B).card ≤
        (splitFilterOne U {i₁, i₂, i₃, i₄} B).card := by
      rw [splitSubsetsOne_def]; exact Finset.card_image_le
    omega
  have hno_tt_mid : ∀ A B : Finset I, A ∈ ValidA₁ → B ∈ ValidA₁ →
      tag A = (true, true) → (tag B = (true, false) ∨ tag B = (false, true)) → False := by
    intro A B hA hB htagA htagB
    obtain ⟨hgpA, -, hb2A⟩ := Finset.mem_filter.mp hA
    obtain ⟨hgpB, -, hb2B⟩ := Finset.mem_filter.mp hB
    obtain ⟨ha1, ha2, ha3, ha4, hnoA⟩ := mem_goldnerPartitions_iff.mp hgpA
    obtain ⟨hb1, hb2, hb3, hb4, -⟩ := mem_goldnerPartitions_iff.mp hgpB
    have h5A : i₅ ∈ A := by simpa [tag] using congrArg Prod.fst htagA
    have h6A : i₆ ∈ A := by simpa [tag] using congrArg Prod.snd htagA
    have hAc_eq : (Aᶜ : Finset I) = {i₃, i₄} :=
      finset_compl_eq_pair_of_six hmem_I ha1 ha2 ha3 ha4 h5A h6A
    have hBc_card3 : Bᶜ.card = 3 := by
      have hBc_sub := Finset.card_add_card_compl B; rw [hcard] at hBc_sub
      have hB_eq3 : B.card = 3 := by
        rcases htagB with htf | hft
        · have h5 : i₅ ∈ B := by simpa [tag] using congrArg Prod.fst htf
          have h6n : i₆ ∉ B := by simpa [tag] using congrArg Prod.snd htf
          have hBeq := finset_eq_triple5_of_six hmem_I hb1 hb2 hb3 hb4 h5 h6n
          have h15 : i₁ ≠ i₅ := fun h ↦ hi5 (h ▸ by simp)
          have h25 : i₂ ≠ i₅ := fun h ↦ hi5 (h ▸ by simp)
          rw [hBeq]; simp [Finset.card_insert_of_notMem, h12, h15, h25]
        · have h5n : i₅ ∉ B := by simpa [tag] using congrArg Prod.fst hft
          have h6 : i₆ ∈ B := by simpa [tag] using congrArg Prod.snd hft
          have hBeq := finset_eq_triple6_of_six hmem_I hb1 hb2 hb3 hb4 h5n h6
          have h16 : i₁ ≠ i₆ := fun h ↦ hi6 (h ▸ by simp)
          have h26 : i₂ ≠ i₆ := fun h ↦ hi6 (h ▸ by simp)
          rw [hBeq]; simp [Finset.card_insert_of_notMem, h12, h16, h26]
      omega
    have hsplitA0 : (splitFilterTwo U {i₁, i₂, i₃, i₄} A).card = 0 := by
      have hsub : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A).card = 0 := by
        rw [hb2A, hAc_eq, Finset.card_pair h34]
      rwa [splitSubsetsTwo_def, Finset.card_eq_zero, Finset.image_eq_empty,
        ← Finset.card_eq_zero] at hsub
    have hT_le1 : ∀ T ∈ U.erase {i₁, i₂, i₃, i₄}, (T ∩ Aᶜ).card ≤ 1 := fun T hT ↦ by
      have hge3 : ¬ (3 ≤ (T ∩ Aᶜ).card) := fun h3 ↦ by
        have hm : T ∈ splitFilterTwo U {i₁, i₂, i₃, i₄} A := by
          rw [splitFilterTwo_def, Finset.mem_filter]; exact ⟨hT, h3⟩
        have hpos : 0 < (splitFilterTwo U {i₁, i₂, i₃, i₄} A).card := Finset.card_pos.mpr ⟨T, hm⟩
        omega
      have hc := card_inter_add_card_inter_compl T A
      have hT4 := hU_four T (Finset.mem_of_mem_erase hT)
      have hne2 := hnoA T hT; omega
    have hsplitB0 : (splitFilterTwo U {i₁, i₂, i₃, i₄} B).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [splitFilterTwo_def, Finset.mem_filter] at hT
      have hleAc := hT_le1 T hT.1
      have hBc_sub : ∀ c, Bᶜ ⊆ Aᶜ ∪ {c} → (T ∩ Bᶜ).card ≤ 2 := fun c hc ↦ by
        have hsub : T ∩ Bᶜ ⊆ (T ∩ Aᶜ) ∪ {c} := fun x hx ↦ by
          rcases Finset.mem_inter.mp hx with ⟨hxT, hxBc⟩
          rcases Finset.mem_union.mp (hc hxBc) with hxAc | hxc
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxT, hxAc⟩)
          · exact Finset.mem_union_right _ hxc
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le (T ∩ Aᶜ) {c}
        rw [Finset.card_singleton] at hu; omega
      have hcardBc : (T ∩ Bᶜ).card ≤ 2 := by
        rcases htagB with htf | hft
        · have h5 : i₅ ∈ B := by simpa [tag] using congrArg Prod.fst htf
          refine hBc_sub i₆ fun x hx ↦ ?_
          rw [Finset.mem_compl] at hx
          rw [Finset.mem_union, Finset.mem_singleton, hAc_eq, Finset.mem_insert,
            Finset.mem_singleton]
          rcases hmem_I x with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [absurd hb1 hx, absurd hb2 hx, Or.inl (Or.inl rfl), Or.inl (Or.inr rfl),
            absurd h5 hx, Or.inr rfl]
        · have h6 : i₆ ∈ B := by simpa [tag] using congrArg Prod.snd hft
          refine hBc_sub i₅ fun x hx ↦ ?_
          rw [Finset.mem_compl] at hx
          rw [Finset.mem_union, Finset.mem_singleton, hAc_eq, Finset.mem_insert,
            Finset.mem_singleton]
          rcases hmem_I x with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [absurd hb1 hx, absurd hb2 hx, Or.inl (Or.inl rfl), Or.inl (Or.inr rfl),
            Or.inr rfl, absurd h6 hx]
      have := hT.2; omega
    have hB_one : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} B).card = 1 := by omega
    have hle : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} B).card ≤
        (splitFilterTwo U {i₁, i₂, i₃, i₄} B).card := by
      rw [splitSubsetsTwo_def]; exact Finset.card_image_le
    omega
  have himg_sub : ValidA₁.image tag ⊆ {(false, false), (true, true)} ∨
      ValidA₁.image tag ⊆ {(true, false), (false, true)} := by
    by_cases hff : (false, false) ∈ ValidA₁.image tag
    · left; obtain ⟨A, hA, htagA⟩ := Finset.mem_image.mp hff
      intro p hp; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hp
      rcases hEq : tag B with ⟨_ | _, _ | _⟩
      · exact Finset.mem_insert_self _ _
      · exact absurd (Or.inr hEq) (hno_ff_mid A B hA hB htagA)
      · exact absurd (Or.inl hEq) (hno_ff_mid A B hA hB htagA)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · by_cases htt : (true, true) ∈ ValidA₁.image tag
      · left; obtain ⟨A, hA, htagA⟩ := Finset.mem_image.mp htt
        intro p hp; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hp
        rcases hEq : tag B with ⟨_ | _, _ | _⟩
        · exact Finset.mem_insert_self _ _
        · exact absurd (Or.inr hEq) (hno_tt_mid A B hA hB htagA)
        · exact absurd (Or.inl hEq) (hno_tt_mid A B hA hB htagA)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · right; intro p hp
        rcases hp' : p with ⟨_ | _, _ | _⟩
        · exact absurd (hp' ▸ hp) hff
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact Finset.mem_insert_self _ _
        · exact absurd (hp' ▸ hp) htt
  have hcard_le2 : ValidA₁.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn htag_inj]
    rcases himg_sub with h | h <;> exact (Finset.card_le_card h).trans Finset.card_le_two
  rw [Finset.sum_congr rfl hterm_one, Finset.sum_const, smul_eq_mul, mul_one]
  exact hcard_le2

/-- Exact value `C(6) = 2`. -/
theorem maxCrossRatioDegree_six : maxCrossRatioDegree 6 = 2 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun U hU ↦ ?_
    obtain ⟨hU_card, hU_four⟩ := mem_validCrossRatioFamilies_iff.mp hU
    exact crossRatioDegree_le_two_of_card_six (Fintype.card_fin 6) hU_card hU_four
  · simpa using two_pow_half_sub_two_le_maxCrossRatioDegree (n := 6) (by omega)

end OpenProblem

/-! ### 4. Figure 1: explicit `13`-gon triangulation with `3` internal triangles (`d_T = 8`) -/

section ExampleFigureOne

private def mkTri13 (a b c : ℕ) (ha : a < 13 := by omega) (hb : b < 13 := by omega)
    (hc : c < 13 := by omega) (hab : a < b := by omega) (hbc : b < c := by omega) :
    PolygonTriangle 13 :=
  ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hab, hbc⟩

/-- The `10` diagonals of the `13`-gon triangulation in Figure 1
(`CrossRatioEmbeddings_v2.tex`).
-/
def example13Diags : Finset (PolygonDiagonal 13) :=
  { ⟨0, 2, by decide, by decide⟩, ⟨0, 3, by decide, by decide⟩,
    ⟨0, 9, by decide, by decide⟩, ⟨0, 11, by decide, by decide⟩,
    ⟨3, 5, by decide, by decide⟩, ⟨3, 8, by decide, by decide⟩,
    ⟨3, 9, by decide, by decide⟩, ⟨5, 7, by decide, by decide⟩,
    ⟨5, 8, by decide, by decide⟩, ⟨9, 11, by decide, by decide⟩ }

lemma example13Diags_isNClique :
    (polygonDiagonalGraph 13).IsNClique (13 - 3) example13Diags := by
  rw [SimpleGraph.isNClique_iff]
  refine ⟨fun d₁ hd₁ d₂ hd₂ hne ↦ ⟨hne, ?_⟩, ?_⟩
  · rw [Finset.mem_coe] at hd₁ hd₂
    simp only [example13Diags, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · decide

/-- The `13`-gon triangulation `T` from Figure 1. -/
def example13Triangulation : PolygonTriangulation 13 :=
  ⟨example13Diags, example13Diags_isNClique⟩

private def example13Tris : Finset (PolygonTriangle 13) :=
  { mkTri13 0 1 2, mkTri13 0 2 3, mkTri13 0 3 9, mkTri13 0 9 11, mkTri13 0 11 12,
    mkTri13 3 4 5, mkTri13 3 5 8, mkTri13 3 8 9,
    mkTri13 5 6 7, mkTri13 5 7 8, mkTri13 9 10 11 }

private lemma example13Tris_card : example13Tris.card = 11 := by
  have hinj : Function.Injective
      (fun Δ : PolygonTriangle 13 ↦ (Δ.v0.val, Δ.v1.val, Δ.v2.val)) :=
    fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      exact PolygonTriangle.ext (Fin.ext h.1) (Fin.ext h.2.1) (Fin.ext h.2.2)
  rw [← Finset.card_image_of_injective example13Tris hinj]
  simp only [example13Tris, mkTri13, Finset.image_insert, Finset.image_singleton]
  decide

private lemma example13Tris_mem : ∀ Δ ∈ example13Tris, Δ.Mem example13Triangulation := by
  intro Δ hΔ
  simp only [example13Tris, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma example13Triangulation_triangles_eq :
    example13Triangulation.triangles = example13Tris := by
  refine (Finset.eq_of_subset_of_card_le (fun Δ hΔ ↦ ?_) ?_).symm
  · exact PolygonTriangulation.mem_triangles_iff.mpr (example13Tris_mem Δ hΔ)
  · rw [example13Triangulation.card_triangles (by omega), example13Tris_card]

/-- The `1`-indexed boundary-edge quadruples of `example13Triangulation` match the `10` four-element
subsets listed in Figure 1: `{1,2,3,13}`, `{1,3,4,13}`, `{1,9,10,13}`, `{1,11,12,13}`,
`{3,4,5,6}`, `{3,4,8,9}`, `{3,4,9,10}`, `{5,6,7,8}`, `{5,6,8,9}`, and `{9,10,11,12}`. -/
theorem example13Triangulation_quadruples_oneIndexed :
    example13Triangulation.diagonalQuadruples.image (Finset.image fun e : Fin 13 ↦ e.val + 1) =
      { {1, 2, 3, 13}, {1, 3, 4, 13}, {1, 9, 10, 13}, {1, 11, 12, 13},
        {3, 4, 5, 6}, {3, 4, 8, 9}, {3, 4, 9, 10}, {5, 6, 7, 8}, {5, 6, 8, 9},
        {9, 10, 11, 12} } := by
  rw [PolygonTriangulation.diagonalQuadruples_def, example13Triangulation]
  simp only [example13Diags, Finset.image_insert, Finset.image_singleton,
    PolygonDiagonal.incidentEdges_def, PolygonDiagonal.prevEdge_val]
  decide

/-- The `13`-gon triangulation of Figure 1 has exactly `3` internal triangles. -/
theorem example13Triangulation_internalTriangleCount :
    example13Triangulation.internalTriangleCount = 3 := by
  rw [PolygonTriangulation.internalTriangleCount_def, PolygonTriangulation.internalTriangles_def,
    example13Triangulation_triangles_eq]
  have hinj : Function.Injective
      (fun Δ : PolygonTriangle 13 ↦ (Δ.v0.val, Δ.v1.val, Δ.v2.val)) :=
    fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      exact PolygonTriangle.ext (Fin.ext h.1) (Fin.ext h.2.1) (Fin.ext h.2.2)
  have hfilt : (example13Tris.filter PolygonTriangle.IsInternal).image
      (fun Δ : PolygonTriangle 13 ↦ (Δ.v0.val, Δ.v1.val, Δ.v2.val)) =
      (example13Tris.image (fun Δ : PolygonTriangle 13 ↦ (Δ.v0.val, Δ.v1.val, Δ.v2.val))).filter
        (fun t ↦ t.1 + 1 < t.2.1 ∧ t.2.1 + 1 < t.2.2 ∧ ¬(t.1 = 0 ∧ t.2.2 + 1 = 13)) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, PolygonTriangle.isInternal_iff]
    constructor
    · rintro ⟨Δ, ⟨hΔ, hI⟩, rfl⟩; exact ⟨⟨Δ, hΔ, rfl⟩, hI⟩
    · rintro ⟨⟨Δ, hΔ, rfl⟩, hI⟩; exact ⟨Δ, ⟨hΔ, hI⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj, hfilt]
  simp only [example13Tris, mkTri13, Finset.image_insert, Finset.image_singleton]
  decide

/-- Figure 1 verification: `triangulationDegree example13Triangulation = 8`. -/
theorem triangulationDegree_example13Triangulation :
    triangulationDegree example13Triangulation = 8 := by
  rw [triangulationDegree_eq_pow_internalTriangleCount (by omega),
    example13Triangulation_internalTriangleCount]
  norm_num

end ExampleFigureOne

end Papers.arxiv_2310_07377
