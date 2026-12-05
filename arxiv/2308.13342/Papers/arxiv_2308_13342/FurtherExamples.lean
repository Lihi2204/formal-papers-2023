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

public import Papers.arxiv_2308_13342.Examples

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Further Examples: Toroidal Embeddings and Pairwise-Interlaced Bouquets (§9)

Formalizes Section 9 (`\label{sec:examples}`) of Criel Merino, Iain Moffatt, and Steven Noble,
*The critical group of a combinatorial map* (`arXiv:2308.13342v2`), under standard Lean axioms:

1. **`torusK5Bouquet` and `torusK5Map` (`K_5` quadrangulation on the torus, `\label{ex91a}`)**:
   exact `10 × 10` interlace matrix `\eqref{exmatr2}`, genus polynomial
   `16 t^8 + 116 t^6 + 96 t^4 + 21 t^2 + 1`, `250` spanning quasi-trees, `6 × 6` Schur matrix, and
   `mapCriticalGroup torusK5Map ≃+ ZMod 5 × ZMod 5 × ZMod 10`.
2. **`torusK33Map` (`K_{3,3}` on the torus, `\label{ex91b}`)**: topological invariants
   (`v = 6, e = 9, f = 3, g = 1`) and `mapCriticalGroup torusK33Map ≃+ ZMod 6 × ZMod 18`.
3. **`torusPetersenMap` (Petersen graph on the torus, `\label{ex91c}`)**: topological invariants
   (`v = 10, e = 15, f = 5, g = 1`) and `mapCriticalGroup torusPetersenMap ≃+ ZMod 2 × ZMod 1270`.
4. **`torusK7Map` and `torusHeawoodMap` (`K_7` and Heawood dual pair, `\label{ex91d}`)**:
   invariants, `mapCriticalGroup torusHeawoodMap ≃+ (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14)`,
   `mapCriticalGroup torusK7Map ≃+ (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14)`, and Smith normal form of
   the paper's displayed `8 × 8` matrix.
5. **`pairwiseInterlacedBouquet m` (`ℕ_m` for all `m ≥ 1`)**: closed-form `A(ℕ_m) + I`, unimodular
   Smith reduction to `(1, 2, ..., 2)`,
   `mapCriticalGroup (pairwiseInterlacedBouquet m) ≃+ (Fin (m - 1) → ZMod 2)`,
   `spanningQuasiTreeCount (pairwiseInterlacedBouquet m) = 2 ^ (m - 1)`, partial-dual vertex bound
   `mapVertexCount ≤ 2`, and `mapCriticalGroup (pairwiseInterlacedBouquet 3) ≃+ ZMod 2 × ZMod 2`.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv
open scoped Matrix Polynomial

/-! ### 0. Remark 6.7 (`\label{dfth}`): Counterexample to Delta-Matroid Determination -/

/-- First 6-edge bouquet `G₁` of Remark 6.7 (`\label{dfth}`), with
`σ₁ = (1⁺ 2⁺ 3⁺ 4⁺ 5⁺ 6⁺ 1⁻ 3⁻ 2⁻ 4⁻ 6⁻ 5⁻)`. -/
@[expose]
def remark67Cyc1 : List (Fin 6 × Bool) :=
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true),
    (0, false), (2, false), (1, false), (3, false), (5, false), (4, false)]

/-- Dart rotation permutation of the first 6-edge bouquet `G₁` of Remark 6.7. -/
@[expose]
def remark67Rot1 : Equiv.Perm (Fin 6 × Bool) where
  toFun := cycleStep remark67Cyc1
  invFun := cycleStep remark67Cyc1.reverse
  left_inv d := by revert d; decide
  right_inv d := by revert d; decide

/-- First 6-edge bouquet map `G₁` of Remark 6.7 (`\label{dfth}`). -/
@[expose]
def remark67Bouquet1 : PaperLib.RibbonGraph.{0} :=
  mkDirectedRibbonGraph 6 remark67Rot1

/-- Second 6-edge bouquet `G₂` of Remark 6.7 (`\label{dfth}`), with
`σ₂ = (1⁺ 2⁺ 3⁺ 6⁺ 5⁺ 4⁺ 1⁻ 3⁻ 2⁻ 5⁻ 6⁻ 4⁻)`. -/
@[expose]
def remark67Cyc2 : List (Fin 6 × Bool) :=
  [(0, true), (1, true), (2, true), (5, true), (4, true), (3, true),
    (0, false), (2, false), (1, false), (4, false), (5, false), (3, false)]

/-- Dart rotation permutation of the second 6-edge bouquet `G₂` of Remark 6.7. -/
@[expose]
def remark67Rot2 : Equiv.Perm (Fin 6 × Bool) where
  toFun := cycleStep remark67Cyc2
  invFun := cycleStep remark67Cyc2.reverse
  left_inv d := by revert d; decide
  right_inv d := by revert d; decide

/-- Second 6-edge bouquet map `G₂` of Remark 6.7 (`\label{dfth}`). -/
@[expose]
def remark67Bouquet2 : PaperLib.RibbonGraph.{0} :=
  mkDirectedRibbonGraph 6 remark67Rot2

theorem isBouquet_remark67Bouquet1 : IsBouquet remark67Bouquet1 := by
  have ⟨h, _⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 6) (by decide)
    remark67Rot1 ∅ remark67Cyc1 (by decide) (by decide)
  rw [Finset.map_empty] at h
  rwa [isSpanningQuasiTree_iff_isBouquet_partialDual, partialDual_empty] at h

theorem isBouquet_remark67Bouquet2 : IsBouquet remark67Bouquet2 := by
  have ⟨h, _⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 6) (by decide)
    remark67Rot2 ∅ remark67Cyc2 (by decide) (by decide)
  rw [Finset.map_empty] at h
  rwa [isSpanningQuasiTree_iff_isBouquet_partialDual, partialDual_empty] at h

/-- General regular delta-matroid principle from Remark 6.7 (`\label{dfth}`): two principally
unimodular integer matrices congruent modulo `2` have the exact same nonsingular principal
submatrices (`det A₁[X] ≠ 0 ↔ det A₂[X] ≠ 0`). -/
theorem det_finsetSubmatrix_ne_zero_iff_of_pu_mod_two {E : Type*} [DecidableEq E]
    {A₁ A₂ : Matrix E E ℤ} (hPU₁ : IsPrincipallyUnimodular A₁)
    (hPU₂ : IsPrincipallyUnimodular A₂)
    (hmod2 : A₁.map (Int.castRingHom (ZMod 2)) = A₂.map (Int.castRingHom (ZMod 2)))
    (X : Finset E) :
    (finsetSubmatrix A₁ X).det ≠ 0 ↔ (finsetSubmatrix A₂ X).det ≠ 0 := by
  have hunit_mod2 {B : Matrix E E ℤ} (hPU : IsPrincipallyUnimodular B) :
      (finsetSubmatrix B X).det ≠ 0 ↔
        ((finsetSubmatrix B X).det : ZMod 2) ≠ 0 := by
    refine ⟨fun hne ↦ ?_, fun hne h0 ↦ hne (by simp [h0])⟩
    rcases isUnimodularMatrix_iff.mp (isPrincipallyUnimodular_iff.mp hPU X hne) with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  rw [hunit_mod2 hPU₁, hunit_mod2 hPU₂]
  have hm : ((finsetSubmatrix A₁ X).det : ZMod 2) = ((finsetSubmatrix A₂ X).det : ZMod 2) := by
    change Int.castRingHom (ZMod 2) (finsetSubmatrix A₁ X).det =
      Int.castRingHom (ZMod 2) (finsetSubmatrix A₂ X).det
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      map_finsetSubmatrix, map_finsetSubmatrix, hmod2]
  rw [hm]

/-- **Remark 6.7 (`\label{dfth}`)**: `remark67Bouquet1` and `remark67Bouquet2` have equal binary
interlace matrices and equal spanning quasi-tree delta-matroids. -/
theorem remark67_binaryInterlace_and_deltaMatroid_eq :
    let e₁ := directedEdgeEquiv 6 remark67Rot1
    let e₂ := directedEdgeEquiv 6 remark67Rot2
    (binaryInterlaceMatrix remark67Bouquet1 ∅).submatrix e₁.symm e₁.symm =
        (binaryInterlaceMatrix remark67Bouquet2 ∅).submatrix e₂.symm e₂.symm ∧
      ∀ S : Finset (Fin 6),
        IsSpanningQuasiTree remark67Bouquet1 (S.map e₁.symm.toEmbedding) ↔
          IsSpanningQuasiTree remark67Bouquet2 (S.map e₂.symm.toEmbedding) := by
  dsimp only
  let e₁ := directedEdgeEquiv 6 remark67Rot1
  let e₂ := directedEdgeEquiv 6 remark67Rot2
  let ω₁ := canonicalFinOrientation 6 remark67Rot1
  let ω₂ := canonicalFinOrientation 6 remark67Rot2
  have ⟨_, hA₁⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 6) (by decide)
    remark67Rot1 ∅ remark67Cyc1 (by decide) (by decide)
  rw [Finset.map_empty] at hA₁
  have ⟨_, hA₂⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 6) (by decide)
    remark67Rot2 ∅ remark67Cyc2 (by decide) (by decide)
  rw [Finset.map_empty] at hA₂
  have hmod : ((interlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot1) ω₁ ∅).submatrix
      e₁.symm e₁.symm).map (Int.castRingHom (ZMod 2)) =
      ((interlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot2) ω₂ ∅).submatrix
        e₂.symm e₂.symm).map (Int.castRingHom (ZMod 2)) := by
    rw [hA₁, hA₂]
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    have hfin : ∀ a b : Fin 6,
        (computableFinInterlace (by decide) remark67Cyc1 a b : ZMod 2) =
          (computableFinInterlace (by decide) remark67Cyc2 a b : ZMod 2) := by
      decide
    exact hfin i j
  have hbin : (binaryInterlaceMatrix remark67Bouquet1 ∅).submatrix e₁.symm e₁.symm =
      (binaryInterlaceMatrix remark67Bouquet2 ∅).submatrix e₂.symm e₂.symm := by
    change (binaryInterlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot1) ∅).submatrix
        e₁.symm e₁.symm =
      (binaryInterlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot2) ∅).submatrix
        e₂.symm e₂.symm
    rw [← binaryInterlaceMatrix_eq_map (mkDirectedRibbonGraph 6 remark67Rot1) ω₁ ∅,
      ← binaryInterlaceMatrix_eq_map (mkDirectedRibbonGraph 6 remark67Rot2) ω₂ ∅]
    ext i j
    have hm_ij := congrFun (congrFun hmod i) j
    rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.submatrix_apply] at hm_ij
    rw [Matrix.submatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.map_apply]
    exact hm_ij
  refine ⟨hbin, fun S ↦ ?_⟩
  have hdet_iff {B : PaperLib.RibbonGraph.{0}} (hB : IsBouquet B) (ω : MapOrientation B)
      (eE : B.Edge ≃ Fin 6) :
      IsSpanningQuasiTree B (S.map eE.symm.toEmbedding) ↔
        (finsetSubmatrix ((bouquetInterlaceMatrix B ω).submatrix eE.symm eE.symm) S).det ≠ 0 := by
    have hd := det_finsetSubmatrix_bouquetInterlaceMatrix hB ω (S.map eE.symm.toEmbedding)
    let eqS : {x : Fin 6 // x ∈ S} ≃ {y : B.Edge // y ∈ S.map eE.symm.toEmbedding} :=
      { toFun := fun x ↦ ⟨eE.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨eE y.1, by
          obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp y.2
          have : eE y.1 = z := by simpa using congrArg eE hze.symm
          exact this ▸ hz⟩
        left_inv := fun x ↦ Subtype.ext (eE.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eE.symm_apply_apply y.1) }
    have hsubS : finsetSubmatrix ((bouquetInterlaceMatrix B ω).submatrix eE.symm eE.symm) S =
        (finsetSubmatrix (bouquetInterlaceMatrix B ω) (S.map eE.symm.toEmbedding)).submatrix
          eqS eqS := by
      ext a b; simp [finsetSubmatrix_apply, eqS]
    rw [hsubS, Matrix.det_submatrix_equiv_self, hd]
    by_cases hS : IsSpanningQuasiTree B (S.map eE.symm.toEmbedding)
    · rw [ite_eq_left hS]
      exact ⟨fun _ ↦ one_ne_zero, fun _ ↦ hS⟩
    · rw [ite_eq_right hS]
      exact ⟨fun h ↦ absurd h hS, fun h ↦ absurd rfl h⟩
  have hB₁ : IsBouquet (mkDirectedRibbonGraph 6 remark67Rot1) := isBouquet_remark67Bouquet1
  have hB₂ : IsBouquet (mkDirectedRibbonGraph 6 remark67Rot2) := isBouquet_remark67Bouquet2
  change IsSpanningQuasiTree (mkDirectedRibbonGraph 6 remark67Rot1) (S.map e₁.symm.toEmbedding) ↔
    IsSpanningQuasiTree (mkDirectedRibbonGraph 6 remark67Rot2) (S.map e₂.symm.toEmbedding)
  rw [hdet_iff hB₁ ω₁ e₁, hdet_iff hB₂ ω₂ e₂]
  have hPU_reidx {B : PaperLib.RibbonGraph.{0}} (hB : IsBouquet B) (ω : MapOrientation B)
      (eE : B.Edge ≃ Fin 6) :
      IsPrincipallyUnimodular ((bouquetInterlaceMatrix B ω).submatrix eE.symm eE.symm) := by
    rw [isPrincipallyUnimodular_iff]
    intro X hne
    let eqX : {x : Fin 6 // x ∈ X} ≃ {y : B.Edge // y ∈ X.map eE.symm.toEmbedding} :=
      { toFun := fun x ↦ ⟨eE.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨eE y.1, by
          obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp y.2
          have : eE y.1 = z := by simpa using congrArg eE hze.symm
          exact this ▸ hz⟩
        left_inv := fun x ↦ Subtype.ext (eE.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eE.symm_apply_apply y.1) }
    have hs : finsetSubmatrix ((bouquetInterlaceMatrix B ω).submatrix eE.symm eE.symm) X =
        (finsetSubmatrix (bouquetInterlaceMatrix B ω) (X.map eE.symm.toEmbedding)).submatrix
          eqX eqX := by
      ext a b; simp [finsetSubmatrix_apply, eqX]
    have hd : (finsetSubmatrix ((bouquetInterlaceMatrix B ω).submatrix eE.symm eE.symm) X).det =
        (finsetSubmatrix (bouquetInterlaceMatrix B ω) (X.map eE.symm.toEmbedding)).det := by
      rw [hs, Matrix.det_submatrix_equiv_self]
    rw [isUnimodularMatrix_iff, hd]
    exact isUnimodularMatrix_iff.mp (isPrincipallyUnimodular_iff.mp
      (isPrincipallyUnimodular_bouquetInterlaceMatrix hB ω) _ (hd ▸ hne))
  have hmod_bouq : ((bouquetInterlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot1) ω₁).submatrix
      e₁.symm e₁.symm).map (Int.castRingHom (ZMod 2)) =
      ((bouquetInterlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot2) ω₂).submatrix
        e₂.symm e₂.symm).map (Int.castRingHom (ZMod 2)) := by
    rw [bouquetInterlaceMatrix_def, bouquetInterlaceMatrix_def]
    exact hmod
  exact det_finsetSubmatrix_ne_zero_iff_of_pu_mod_two
    (hPU_reidx hB₁ ω₁ e₁) (hPU_reidx hB₂ ω₂ e₂) hmod_bouq S

/-- **Remark 6.7 (`\label{dfth}`)**: `mapCriticalGroup remark67Bouquet1 ≃+ ZMod 3 × ZMod 6`. -/
noncomputable def mapCriticalGroup_remark67Bouquet1_equiv :
    mapCriticalGroup remark67Bouquet1 ≃+ ZMod 3 × ZMod 6 := by
  let e₁ := directedEdgeEquiv 6 remark67Rot1
  let ω₁ := canonicalFinOrientation 6 remark67Rot1
  have ⟨hsqt, hA⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 6) (by decide)
    remark67Rot1 ∅ remark67Cyc1 (by decide) (by decide)
  rw [Finset.map_empty] at hsqt hA
  let m₁Tab : Fin 6 → Fin 6 → ℤ := fun i j ↦
    computableFinInterlace (by decide) remark67Cyc1 i j + if i = j then 1 else 0
  let M₁ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of m₁Tab
  have hsub : (interlaceMatrix remark67Bouquet1 ω₁ ∅ + 1).submatrix e₁.symm e₁.symm = M₁ := by
    ext i j
    have hij := congrFun (congrFun hA i) j
    rw [Matrix.submatrix_apply, Matrix.of_apply] at hij
    change ((interlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot1) ω₁ ∅ + 1).submatrix
      e₁.symm e₁.symm) i j = m₁Tab i j
    rw [Matrix.submatrix_apply, Matrix.add_apply]
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, hij]
      simp [m₁Tab]
    · rw [Matrix.one_apply_ne (e₁.symm.injective.ne h), hij]
      simp [m₁Tab, h]
  let U : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 1, 0, 0, 0, 1, 0;
      -1, -2, 1, 2, -2, 0; 1, 0, 0, 0, 2, -1; -3, -8, 4, 7, -6, 0]
  let Ui : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0; -1, 2, -2, -7, 0, 2;
      -1, 0, 2, 4, 0, -1; -1, 0, 1, 0, 0, 0; -1, 0, 2, 0, -1, 0]
  let V : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, -1, 1, 3, 0, -5; 0, 0, 0, 1, 0, -2; 0, 1, -2, -6, 0, 10;
      0, 0, 0, 2, 1, -3; 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, -2, 0]
  let Vi : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 1, 1, 1, 1, 1; 0, 2, 1, 2, 2, 2; 0, 0, 0, 0, 2, 1;
      0, -3, 0, 2, -2, 0; 0, 0, 0, 0, 1, 0; 0, -2, 0, 1, -1, 0]
  have hU : U * Ui = 1 := by dsimp only [U, Ui]; exact matrix_of_mul_eq_one (by decide)
  have hV : V * Vi = 1 := by dsimp only [V, Vi]; exact matrix_of_mul_eq_one (by decide)
  have hSNF : U * M₁ * V =
      Matrix.diagonal (fun i : Fin 6 ↦ ((![1, 1, 1, 1, 3, 6] : Fin 6 → ℕ) i : ℤ)) := by
    dsimp only [U, M₁, m₁Tab, V]
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide
  exact (mapCriticalGroupEquivInterlaceCokernel hsqt ω₁).trans <|
    (rowCokernelEquivSubmatrix e₁.symm _).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hsub)).toAddEquiv.trans <|
        (rowCokernelEquivOfSNFWitness hU hV hSNF).trans
          (piZMod1EquivPair ![1, 1, 1, 1, 3, 6] 4 5 (by decide)
            fun i h4 h5 ↦ by fin_cases i <;> simp_all)

/-- **Remark 6.7 (`\label{dfth}`)**: `mapCriticalGroup remark67Bouquet2 ≃+ ZMod 18`. -/
noncomputable def mapCriticalGroup_remark67Bouquet2_equiv :
    mapCriticalGroup remark67Bouquet2 ≃+ ZMod 18 := by
  let e₂ := directedEdgeEquiv 6 remark67Rot2
  let ω₂ := canonicalFinOrientation 6 remark67Rot2
  have ⟨hsqt, hA⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 6) (by decide)
    remark67Rot2 ∅ remark67Cyc2 (by decide) (by decide)
  rw [Finset.map_empty] at hsqt hA
  let m₂Tab : Fin 6 → Fin 6 → ℤ := fun i j ↦
    computableFinInterlace (by decide) remark67Cyc2 i j + if i = j then 1 else 0
  let M₂ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of m₂Tab
  have hsub : (interlaceMatrix remark67Bouquet2 ω₂ ∅ + 1).submatrix e₂.symm e₂.symm = M₂ := by
    ext i j
    have hij := congrFun (congrFun hA i) j
    rw [Matrix.submatrix_apply, Matrix.of_apply] at hij
    change ((interlaceMatrix (mkDirectedRibbonGraph 6 remark67Rot2) ω₂ ∅ + 1).submatrix
      e₂.symm e₂.symm) i j = m₂Tab i j
    rw [Matrix.submatrix_apply, Matrix.add_apply]
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, hij]
      simp [m₂Tab]
    · rw [Matrix.one_apply_ne (e₂.symm.injective.ne h), hij]
      simp [m₂Tab, h]
  let U : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 1, 0, 0, 0, 1, 0;
      1, -2, 1, 0, 2, 0; 6, -16, 8, -1, 14, 1; 9, -24, 12, -1, 20, 2]
  let Ui : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0; -1, 2, -2, 1, 0, 0;
      -1, 0, 0, 4, -2, 1; -1, 0, 1, 0, 0, 0; -1, 0, 2, -4, -1, 1]
  let V : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, -1, 1, -1, 0, 1; 0, 0, 0, 1, 0, -2; 0, 1, -2, 2, 0, -2;
      0, 0, 0, 2, -1, 9; 0, 0, 0, 0, 1, -12; 0, 0, 1, -4, 0, 6]
  let Vi : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 1, 1, 1, 1, 1; 0, 2, 1, 2, 2, 2; 0, 0, 0, 2, 2, 1;
      0, -3, 0, 2, 2, 0; 0, -24, 0, 12, 13, 0; 0, -2, 0, 1, 1, 0]
  have hU : U * Ui = 1 := by dsimp only [U, Ui]; exact matrix_of_mul_eq_one (by decide)
  have hV : V * Vi = 1 := by dsimp only [V, Vi]; exact matrix_of_mul_eq_one (by decide)
  have hSNF : U * M₂ * V =
      Matrix.diagonal (fun i : Fin 6 ↦ ((![1, 1, 1, 1, 1, 18] : Fin 6 → ℕ) i : ℤ)) := by
    dsimp only [U, M₂, m₂Tab, V]
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide
  exact (mapCriticalGroupEquivInterlaceCokernel hsqt ω₂).trans <|
    (rowCokernelEquivSubmatrix e₂.symm _).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hsub)).toAddEquiv.trans <|
        (rowCokernelEquivOfSNFWitness hU hV hSNF).trans
          (piZMod1EquivSingle ![1, 1, 1, 1, 1, 18] 5 fun i hi ↦ by fin_cases i <;> simp_all)

/-- **Remark 6.7 (`\label{dfth}`)**: despite having identical delta-matroids, `remark67Bouquet1`
and `remark67Bouquet2` have non-isomorphic critical groups. -/
theorem not_nonempty_mapCriticalGroup_remark67_equiv :
    ¬ Nonempty (mapCriticalGroup remark67Bouquet1 ≃+ mapCriticalGroup remark67Bouquet2) := by
  rintro ⟨φ⟩
  let ψ : ZMod 3 × ZMod 6 ≃+ ZMod 18 :=
    mapCriticalGroup_remark67Bouquet1_equiv.symm.trans
      (φ.trans mapCriticalGroup_remark67Bouquet2_equiv)
  have h6all : ∀ z : ZMod 3 × ZMod 6, (6 : ℕ) • z = 0 := by decide
  let x : ZMod 3 × ZMod 6 := ψ.symm 1
  have h6x : (6 : ℕ) • x = 0 := h6all x
  have h6one : (6 : ℕ) • (1 : ZMod 18) = 0 := by
    calc
      (6 : ℕ) • (1 : ZMod 18) = (6 : ℕ) • ψ x := by simp [x]
      _ = ψ ((6 : ℕ) • x) := (map_nsmul ψ 6 x).symm
      _ = 0 := by rw [h6x, map_zero]
  exact absurd h6one (by decide)

/-! ### 1. Toroidal Embeddings `G₁, G₂, G₃, G₄` -/

/-- Bouquet `B₁` from Section 9 (`\label{ex91a}`), obtained as the `{1, 2, 6, 9}` partial dual of
`K_5` in the torus (`0`-indexed `T₁ = {0, 1, 5, 8}`). -/
@[expose]
def torusK5BouquetCyc : List (Fin 10 × Bool) :=
  [(0, false), (8, true), (7, true), (9, true), (2, true), (8, false), (5, true), (3, true),
    (7, false), (6, true), (5, false), (1, true), (4, true), (3, false), (2, false), (1, false),
    (0, true), (9, false), (4, false), (6, false)]

/-- Dart rotation permutation of the 10-edge bouquet `B₁` for `K_5` in the torus. -/
@[expose]
def torusK5BouquetRot : Equiv.Perm (Fin 10 × Bool) where
  toFun := cycleStep torusK5BouquetCyc
  invFun := cycleStep torusK5BouquetCyc.reverse
  left_inv d := by revert d; decide
  right_inv d := by revert d; decide

/-- The 10-edge bouquet `B₁ = G₁^{T₁}` for `K_5` in the torus (`\label{ex91a}`). -/
@[expose]
def torusK5Bouquet : PaperLib.RibbonGraph.{0} :=
  mkDirectedRibbonGraph 10 torusK5BouquetRot

/-- The self-dual quadrangulation `G₁` of `K_5` in the torus (`\label{ex91a}`), defined as
`partialDual torusK5Bouquet T₁` (`B₁^{T₁} = G₁`). -/
@[expose]
def torusK5Map : PaperLib.RibbonGraph.{0} :=
  partialDual torusK5Bouquet
    (({0, 1, 5, 8} : Finset (Fin 10)).map
      (directedEdgeEquiv 10 torusK5BouquetRot).symm.toEmbedding)

theorem isBouquet_torusK5Bouquet : IsBouquet torusK5Bouquet := by
  have ⟨h, _⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 10) (by decide)
    torusK5BouquetRot ∅ torusK5BouquetCyc (by decide) (by decide)
  rw [Finset.map_empty] at h
  rwa [isSpanningQuasiTree_iff_isBouquet_partialDual, partialDual_empty] at h

/-- **Section 9 (`\eqref{exmatr2}`)**: exact `10 × 10` interlace matrix `A(B₁) = A(G₁, T₁)`. -/
theorem bouquetInterlaceMatrix_torusK5Bouquet :
    (bouquetInterlaceMatrix torusK5Bouquet
      (canonicalFinOrientation 10 torusK5BouquetRot)).submatrix
        (directedEdgeEquiv 10 torusK5BouquetRot).symm
        (directedEdgeEquiv 10 torusK5BouquetRot).symm =
      !![(0 : ℤ), 0, 0, 0, -1, 0, -1, 0, 0, -1;
        0, 0, -1, -1, 1, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 1, 0, 1, -1, -1, 0;
        0, 1, 0, 0, 1, -1, 1, -1, 0, 0;
        1, -1, -1, -1, 0, 0, 0, 0, 0, -1;
        0, 0, 0, 1, 0, 0, 1, -1, 0, 0;
        1, 0, -1, -1, 0, -1, 0, 0, 0, -1;
        0, 0, 1, 1, 0, 1, 0, 0, -1, 1;
        0, 0, 1, 0, 0, 0, 0, 1, 0, 1;
        1, 0, 0, 0, 1, 0, 1, -1, -1, 0] := by
  have ⟨_, hA⟩ := isSpanningQuasiTree_and_interlace_mkDirected (m := 10) (by decide)
    torusK5BouquetRot ∅ torusK5BouquetCyc (by decide) (by decide)
  rw [Finset.map_empty] at hA
  change (bouquetInterlaceMatrix (mkDirectedRibbonGraph 10 torusK5BouquetRot)
    (canonicalFinOrientation 10 torusK5BouquetRot)).submatrix _ _ = _
  rw [bouquetInterlaceMatrix_def]
  exact hA.trans (matrix_of_eq (by decide))

private def maskCard : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + maskCard (fun i ↦ f i.succ)

private def maskCount : ∀ (m : ℕ), ((Fin m → Bool) → Bool) → ℕ
  | 0, P => if P Fin.elim0 then 1 else 0
  | m + 1, P =>
    maskCount m (fun f ↦ P (Fin.cons false f)) +
      maskCount m (fun f ↦ P (Fin.cons true f))

private lemma card_filter_univ_fin_bool :
    ∀ (m : ℕ) (P : (Fin m → Bool) → Bool),
      ((Finset.univ : Finset (Fin m → Bool)).filter (fun f ↦ P f = true)).card = maskCount m P
  | 0, P => by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [huniv, Finset.filter_singleton]
    cases h : P Fin.elim0 <;> simp [maskCount, h]
  | m + 1, P => by
    let eqv : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨b, g⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ by
          ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hbij : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun f ↦ P f = true)) =
        (((Finset.univ : Finset (Bool × (Fin m → Bool))).filter
          (fun p ↦ P (Fin.cons p.1 p.2) = true)).map eqv.toEmbedding) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
      have heq : Fin.cons (eqv.symm f).1 (eqv.symm f).2 = f := eqv.right_inv f
      rw [heq]
    have hprod : ((Finset.univ : Finset (Bool × (Fin m → Bool))).filter
        (fun p ↦ P (Fin.cons p.1 p.2) = true)).card =
        ((Finset.univ : Finset (Fin m → Bool)).filter
          (fun g ↦ P (Fin.cons false g) = true)).card +
        ((Finset.univ : Finset (Fin m → Bool)).filter
          (fun g ↦ P (Fin.cons true g) = true)).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rw [hbij, Finset.card_map, hprod,
      card_filter_univ_fin_bool m (fun g ↦ P (Fin.cons false g)),
      card_filter_univ_fin_bool m (fun g ↦ P (Fin.cons true g))]
    rfl

private lemma card_filter_true_eq_maskCard :
    ∀ {m : ℕ} (f : Fin m → Bool),
      ((Finset.univ : Finset (Fin m)).filter (fun i ↦ f i = true)).card = maskCard f
  | 0, _ => by simp [maskCard]
  | _ + 1, f => by
    rw [Finset.card_filter, Fin.sum_univ_succ, maskCard, ← Finset.card_filter,
      card_filter_true_eq_maskCard (fun i ↦ f i.succ)]

private lemma card_filter_finset_cycle_eq_maskCount {m : ℕ} (hm : 0 < m)
    (rot0 : Fin m × Bool → Fin m × Bool) (k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦
      decide (S.card = k) &&
        isSingleCycle hm (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d)))).card =
      maskCount m (fun f ↦
        decide (maskCard f = k) &&
          isSingleCycle hm (fun d ↦
            let y := rot0 d
            if f y.1 then (y.1, !y.2) else y)) := by
  let eqv : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun f ↦ Finset.univ.filter (fun i ↦ f i = true)
      invFun := fun S i ↦ decide (i ∈ S)
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun S ↦ by ext i; simp }
  have hbij : ((Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦
      (decide (S.card = k) &&
        isSingleCycle hm (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d))) = true)) =
      (((Finset.univ : Finset (Fin m → Bool)).filter (fun f ↦
        (decide (maskCard f = k) &&
          isSingleCycle hm (fun d ↦
            let y := rot0 d
            if f y.1 then (y.1, !y.2) else y)) = true)).map eqv.toEmbedding) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have hcard : S.card = maskCard (eqv.symm S) := by
      conv_lhs => rw [← eqv.right_inv S]
      exact card_filter_true_eq_maskCard (eqv.symm S)
    have hstep : (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d)) =
        (fun d ↦ let y := rot0 d; if eqv.symm S y.1 then (y.1, !y.2) else y) := by
      ext d <;> simp [finEdgeRevRestrict_toFun, eqv]
    rw [hcard, hstep]
  rw [hbij, Finset.card_map, card_filter_univ_fin_bool]

private def torusK5Step : Fin 10 × Bool → Fin 10 × Bool
  | (0, false) => (8, true) | (8, true) => (7, true) | (7, true) => (9, true)
  | (9, true) => (2, true) | (2, true) => (8, false) | (8, false) => (5, true)
  | (5, true) => (3, true) | (3, true) => (7, false) | (7, false) => (6, true)
  | (6, true) => (5, false) | (5, false) => (1, true) | (1, true) => (4, true)
  | (4, true) => (3, false) | (3, false) => (2, false) | (2, false) => (1, false)
  | (1, false) => (0, true) | (0, true) => (9, false) | (9, false) => (4, false)
  | (4, false) => (6, false) | (6, false) => (0, false)

private lemma torusK5Step_eq : cycleStep torusK5BouquetCyc = torusK5Step :=
  funext fun d ↦ by revert d; decide

private def torusK5MaskCount (k : ℕ) : ℕ :=
  maskCount 10 (fun f ↦
    decide (maskCard f = k) &&
      isSingleCycle (by decide) (fun d ↦
        let y := torusK5Step d
        if f y.1 then (y.1, !y.2) else y))

private lemma torusK5_mc0 : torusK5MaskCount 0 = 1 := by decide
private lemma torusK5_mc1 : torusK5MaskCount 1 = 0 := by decide
private lemma torusK5_mc2 : torusK5MaskCount 2 = 21 := by decide
private lemma torusK5_mc3 : torusK5MaskCount 3 = 0 := by decide
private lemma torusK5_mc4 : torusK5MaskCount 4 = 96 := by decide
private lemma torusK5_mc5 : torusK5MaskCount 5 = 0 := by decide
private lemma torusK5_mc6 : torusK5MaskCount 6 = 116 := by decide
private lemma torusK5_mc7 : torusK5MaskCount 7 = 0 := by decide
private lemma torusK5_mc8 : torusK5MaskCount 8 = 16 := by decide
private lemma torusK5_mc9 : torusK5MaskCount 9 = 0 := by decide
private lemma torusK5_mc10 : torusK5MaskCount 10 = 0 := by decide

/-- **Section 9 (`G₁` genus polynomial and quasi-tree count)**: `torusK5Bouquet` has genus
polynomial `16 X^8 + 116 X^6 + 96 X^4 + 21 X^2 + 1`, and `torusK5Map` has `250` spanning
quasi-trees. -/
theorem charpolyRev_torusK5Bouquet_and_count :
    (bouquetInterlaceMatrix torusK5Bouquet
      (canonicalFinOrientation 10 torusK5BouquetRot)).charpolyRev =
        16 * Polynomial.X ^ 8 + 116 * Polynomial.X ^ 6 + 96 * Polynomial.X ^ 4 +
          21 * Polynomial.X ^ 2 + 1 ∧
      spanningQuasiTreeCount torusK5Map = 250 := by
  let eE := directedEdgeEquiv 10 torusK5BouquetRot
  let ω := canonicalFinOrientation 10 torusK5BouquetRot
  have hcyc : ∀ S : Finset (Fin 10),
      IsSpanningQuasiTree torusK5Bouquet (S.map eE.symm.toEmbedding) ↔
        isSingleCycle (by decide)
          (fun d ↦ (finEdgeRevRestrict S).toFun (torusK5Step d)) = true := by
    intro S
    rw [isSpanningQuasiTree_iff_isCyclicPerm]
    refine isCyclicPerm_iff_isSingleCycle_of_eq (by decide) (Equiv.refl _)
      (partialDual torusK5Bouquet (S.map eE.symm.toEmbedding)).rot _ fun d ↦ ?_
    rw [← torusK5Step_eq]
    exact congrFun (congrArg Equiv.toFun
      (edgeRevRestrict_mkDirectedRibbonGraph torusK5BouquetRot S))
      (cycleStep torusK5BouquetCyc d)
  have hrev : (bouquetInterlaceMatrix torusK5Bouquet ω).charpolyRev =
      16 * Polynomial.X ^ 8 + 116 * Polynomial.X ^ 6 + 96 * Polynomial.X ^ 4 +
        21 * Polynomial.X ^ 2 + 1 := by
    have hB₁₀ : IsBouquet (mkDirectedRibbonGraph 10 torusK5BouquetRot) := isBouquet_torusK5Bouquet
    change (bouquetInterlaceMatrix (mkDirectedRibbonGraph 10 torusK5BouquetRot) ω).charpolyRev = _
    rw [bouquetCharpolyRev_of_finBouquet (by decide) hB₁₀ ω eE torusK5Step hcyc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      card_filter_finset_cycle_eq_maskCount]
    change (0 : ℤ[X]) + (torusK5MaskCount 0 : ℤ[X]) * Polynomial.X ^ 0 +
      (torusK5MaskCount 1 : ℤ[X]) * Polynomial.X ^ 1 +
      (torusK5MaskCount 2 : ℤ[X]) * Polynomial.X ^ 2 +
      (torusK5MaskCount 3 : ℤ[X]) * Polynomial.X ^ 3 +
      (torusK5MaskCount 4 : ℤ[X]) * Polynomial.X ^ 4 +
      (torusK5MaskCount 5 : ℤ[X]) * Polynomial.X ^ 5 +
      (torusK5MaskCount 6 : ℤ[X]) * Polynomial.X ^ 6 +
      (torusK5MaskCount 7 : ℤ[X]) * Polynomial.X ^ 7 +
      (torusK5MaskCount 8 : ℤ[X]) * Polynomial.X ^ 8 +
      (torusK5MaskCount 9 : ℤ[X]) * Polynomial.X ^ 9 +
      (torusK5MaskCount 10 : ℤ[X]) * Polynomial.X ^ 10 = _
    rw [torusK5_mc0, torusK5_mc1, torusK5_mc2, torusK5_mc3, torusK5_mc4,
      torusK5_mc5, torusK5_mc6, torusK5_mc7, torusK5_mc8, torusK5_mc9, torusK5_mc10]
    push_cast; ring
  refine ⟨hrev, ?_⟩
  have hcnt_pd : spanningQuasiTreeCount torusK5Map =
      spanningQuasiTreeCount (mkDirectedRibbonGraph 10 torusK5BouquetRot) :=
    spanningQuasiTreeCount_partialDual (mkDirectedRibbonGraph 10 torusK5BouquetRot) _
  rw [hcnt_pd]
  have heval := congrArg (Polynomial.eval 1) hrev
  have hB₁₀ : IsBouquet (mkDirectedRibbonGraph 10 torusK5BouquetRot) := isBouquet_torusK5Bouquet
  change Polynomial.eval 1
    (bouquetInterlaceMatrix (mkDirectedRibbonGraph 10 torusK5BouquetRot) ω).charpolyRev = _ at heval
  rw [charpolyRev_bouquetInterlaceMatrix hB₁₀ ω, poly_eval_finset_sum] at heval
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← spanningQuasiTreeCount_def] at heval
  norm_num at heval
  exact_mod_cast heval

private def torusK5PartEquiv : Fin 4 ⊕ Fin 6 ≃ Fin 10 where
  toFun
    | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 5 | Sum.inl 3 => 8
    | Sum.inr 0 => 2 | Sum.inr 1 => 3 | Sum.inr 2 => 4
    | Sum.inr 3 => 6 | Sum.inr 4 => 7 | Sum.inr 5 => 9
  invFun
    | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1 | 4 => Sum.inr 2
    | 5 => Sum.inl 2 | 6 => Sum.inr 3 | 7 => Sum.inr 4 | 8 => Sum.inl 3 | 9 => Sum.inr 5
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

/-- **Section 9 (`G₁`)**: `mapCriticalGroup torusK5Map ≃+ ZMod 5 × ZMod 5 × ZMod 10` via the exact
`6 × 6` Schur matrix `Bᵀ B + D' + I` on p. 28. -/
noncomputable def mapCriticalGroup_torusK5Map_equiv :
    mapCriticalGroup torusK5Map ≃+ ZMod 5 × ZMod 5 × ZMod 10 := by
  have hsqtA := isSpanningQuasiTree_and_interlace_mkDirected (m := 10) (by decide)
    torusK5BouquetRot ∅ torusK5BouquetCyc (by decide) (by decide)
  let s₁Tab : Fin 6 → Fin 6 → ℤ :=
    ![![3, 1, 0, 1, 0, 1], ![1, 3, 0, 2, -2, 0], ![-2, -2, 3, 1, 0, 0],
      ![-1, 0, 1, 3, -1, 0], ![2, 0, 0, -1, 3, 2], ![1, 0, 2, 2, 0, 3]]
  let eqBouq := mapCriticalGroupEquivSchurOfFinCycle (by decide) torusK5BouquetCyc hsqtA
    torusK5PartEquiv s₁Tab (by decide) (by decide)
  let U : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0; 3, -1, 0, 0, 0, 0; -9, 3, 0, 1, 0, 0;
      3, -1, 0, 0, 1, 0; 11, -3, 1, -3, -3, 0; 5, -1, 1, -1, -1, -1]
  let Ui : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0; 3, -1, 0, 0, 0, 0; -2, 3, 3, 3, 1, 0;
      0, 3, 1, 0, 0, 0; 0, -1, 0, 1, 0, 0; 0, 2, 2, 2, 1, -1]
  let V : Matrix (Fin 6) (Fin 6) ℤ :=
    !![0, 0, 0, 0, 0, 1; 1, -1, 0, 2, 0, 1; 0, 0, 1, 7, 2, 1;
      0, 1, 0, -2, -1, 1; 0, 0, 0, 1, -1, 3; 0, 0, 0, 0, 1, -5]
  let Vi : Matrix (Fin 6) (Fin 6) ℤ :=
    !![3, 1, 0, 1, 0, 1; 8, 0, 0, 1, 2, 3; -25, 0, 1, 0, -7, -9;
      2, 0, 0, 0, 1, 1; 5, 0, 0, 0, 0, 1; 1, 0, 0, 0, 0, 0]
  have hU : U * Ui = 1 := by dsimp only [U, Ui]; exact matrix_of_mul_eq_one (by decide)
  have hV : V * Vi = 1 := by dsimp only [V, Vi]; exact matrix_of_mul_eq_one (by decide)
  have hSNF : U * Matrix.of s₁Tab * V =
      Matrix.diagonal (fun i : Fin 6 ↦ ((![1, 1, 1, 5, 5, 10] : Fin 6 → ℕ) i : ℤ)) := by
    dsimp only [U, s₁Tab, V]
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide
  exact (mapCriticalGroupPartialDualEquiv torusK5Bouquet _).trans <|
    eqBouq.trans ((rowCokernelEquivOfSNFWitness hU hV hSNF).trans piZMod1EquivG1)

/-- Toroidal embedding `G₂` of `K_{3,3}` (`\label{ex91b}`, `v = 6, e = 9, f = 3, g = 1`). -/
@[expose]
def torusK33VertexCycles : List (List (Fin 9 × Bool)) :=
  [[(0, false), (1, false), (2, false)],
   [(0, true), (3, true), (4, true)],
   [(1, true), (5, true), (7, true)],
   [(2, true), (6, true), (8, true)],
   [(3, false), (5, false), (6, false)],
   [(4, false), (7, false), (8, false)]]

/-- Dart rotation permutation of `K_{3,3}` in the torus (`\label{ex91b}`). -/
@[expose]
def torusK33Rot : Equiv.Perm (Fin 9 × Bool) where
  toFun := cyclesStep torusK33VertexCycles
  invFun := cyclesStep (torusK33VertexCycles.map List.reverse)
  left_inv d := by revert d; decide
  right_inv d := by revert d; decide

/-- Toroidal combinatorial map `G₂` of `K_{3,3}` (`\label{ex91b}`). -/
@[expose]
def torusK33Map : PaperLib.RibbonGraph.{0} :=
  mkDirectedRibbonGraph 9 torusK33Rot

private def torusK33BouquetCyc : List (Fin 9 × Bool) :=
  [(0, false), (1, true), (5, true), (7, true), (1, false), (2, true), (6, true), (8, true),
    (2, false), (0, true), (3, false), (5, false), (6, false), (3, true), (4, false), (7, false),
    (8, false), (4, true)]

/-- `torusK33Map` has `6` vertices, `9` edges, `3` faces, and genus `1`. -/
theorem invariants_torusK33Map :
    mapVertexCount torusK33Map = 6 ∧
      torusK33Map.edgeCount = 9 ∧
      mapFaceCount torusK33Map = 3 ∧
      mapGenus torusK33Map = 1 :=
  invariants_mkDirected (B := 6) (by decide) (by decide) (by decide) torusK33Rot
    ![(0, false), (0, true), (1, true), (2, true), (3, false), (4, false)]
    ![(0, false), (0, true), (1, false)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Section 9 (`G₂`)**: `mapCriticalGroup torusK33Map ≃+ ZMod 6 × ZMod 18`. -/
noncomputable def mapCriticalGroup_torusK33Map_equiv :
    mapCriticalGroup torusK33Map ≃+ ZMod 6 × ZMod 18 := by
  have hsqtA := isSpanningQuasiTree_and_interlace_mkDirected (m := 9) (by decide)
    torusK33Rot {0, 1, 2, 3, 4} torusK33BouquetCyc (by decide) (by decide)
  let s₂Tab : Fin 4 → Fin 4 → ℤ :=
    ![![4, 3, 3, 2], ![1, 4, 1, 3], ![1, 1, 4, 3], ![0, 1, 1, 4]]
  let eqSchur := mapCriticalGroupEquivSchurOfFinCycle (by decide) torusK33BouquetCyc hsqtA
    finSumFinEquiv s₂Tab (by decide) (by decide)
  let U : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; -1, 4, 0, 0; -1, 4, 0, -1; -2, 7, 1, -5]
  let Ui : Matrix (Fin 4) (Fin 4) ℤ := !![4, -1, 0, 0; 1, 0, 0, 0; 1, 3, -5, 1; 0, 1, -1, 0]
  let V : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 7, -5; 0, 0, 0, 1; 0, 1, -10, 7; 0, 0, 1, -2]
  let Vi : Matrix (Fin 4) (Fin 4) ℤ := !![1, 4, 1, 3; 0, 13, 1, 10; 0, 2, 0, 1; 0, 1, 0, 0]
  have hU : U * Ui = 1 := by dsimp only [U, Ui]; exact matrix_of_mul_eq_one (by decide)
  have hV : V * Vi = 1 := by dsimp only [V, Vi]; exact matrix_of_mul_eq_one (by decide)
  have hSNF : U * Matrix.of s₂Tab * V =
      Matrix.diagonal (fun i : Fin 4 ↦ ((![1, 1, 6, 18] : Fin 4 → ℕ) i : ℤ)) := by
    dsimp only [U, s₂Tab, V]
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide
  exact eqSchur.trans <|
    (rowCokernelEquivOfSNFWitness hU hV hSNF).trans
      (piZMod1EquivPair ![1, 1, 6, 18] 2 3 (by decide) fun i h2 h3 ↦ by fin_cases i <;> simp_all)

/-- Toroidal embedding `G₃` of the Petersen graph (`\label{ex91c}`, `v = 10, e = 15, f = 5,
g = 1`). -/
@[expose]
def torusPetersenVertexCycles : List (List (Fin 15 × Bool)) :=
  [[(0, false), (5, false), (4, true)],
   [(0, true), (1, false), (6, false)],
   [(1, true), (2, false), (7, false)],
   [(2, true), (3, false), (8, false)],
   [(3, true), (4, false), (9, false)],
   [(5, true), (10, false), (13, true)],
   [(6, true), (11, false), (14, true)],
   [(7, true), (10, true), (12, false)],
   [(8, true), (11, true), (13, false)],
   [(9, true), (12, true), (14, false)]]

/-- Dart rotation permutation of the Petersen graph in the torus (`\label{ex91c}`). -/
@[expose]
def torusPetersenRot : Equiv.Perm (Fin 15 × Bool) where
  toFun := cyclesStep torusPetersenVertexCycles
  invFun := cyclesStep (torusPetersenVertexCycles.map List.reverse)
  left_inv d := by revert d; decide
  right_inv d := by revert d; decide

/-- Toroidal combinatorial map `G₃` of the Petersen graph (`\label{ex91c}`). -/
@[expose]
def torusPetersenMap : PaperLib.RibbonGraph.{0} :=
  mkDirectedRibbonGraph 15 torusPetersenRot

private def torusPetersenBouquetCyc : List (Fin 15 × Bool) :=
  [(0, false), (5, true), (10, false), (13, true), (5, false), (4, true), (0, true), (1, true),
    (2, true), (3, true), (4, false), (9, true), (12, true), (14, false), (9, false), (3, false),
    (8, true), (11, true), (13, false), (8, false), (2, false), (7, true), (10, true), (12, false),
    (7, false), (1, false), (6, true), (11, false), (14, true), (6, false)]

private def torusPetersenPartEquiv : Fin 9 ⊕ Fin 6 ≃ Fin 15 where
  toFun
    | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inl 3 => 3 | Sum.inl 4 => 5
    | Sum.inl 5 => 6 | Sum.inl 6 => 7 | Sum.inl 7 => 8 | Sum.inl 8 => 9
    | Sum.inr 0 => 4 | Sum.inr 1 => 10 | Sum.inr 2 => 11
    | Sum.inr 3 => 12 | Sum.inr 4 => 13 | Sum.inr 5 => 14
  invFun
    | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2 | 3 => Sum.inl 3 | 4 => Sum.inr 0
    | 5 => Sum.inl 4 | 6 => Sum.inl 5 | 7 => Sum.inl 6 | 8 => Sum.inl 7 | 9 => Sum.inl 8
    | 10 => Sum.inr 1 | 11 => Sum.inr 2 | 12 => Sum.inr 3 | 13 => Sum.inr 4 | 14 => Sum.inr 5
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

/-- `torusPetersenMap` has `10` vertices, `15` edges, `5` faces, and genus `1`. -/
theorem invariants_torusPetersenMap :
    mapVertexCount torusPetersenMap = 10 ∧
      torusPetersenMap.edgeCount = 15 ∧
      mapFaceCount torusPetersenMap = 5 ∧
      mapGenus torusPetersenMap = 1 :=
  invariants_mkDirected (B := 9) (by decide) (by decide) (by decide) torusPetersenRot
    ![(0, false), (0, true), (1, true), (2, true), (3, true),
      (5, true), (6, true), (7, true), (8, true), (9, true)]
    ![(0, false), (0, true), (1, false), (2, false), (3, false)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Section 9 (`G₃`)**: `mapCriticalGroup torusPetersenMap ≃+ ZMod 2 × ZMod 1270`. -/
noncomputable def mapCriticalGroup_torusPetersenMap_equiv :
    mapCriticalGroup torusPetersenMap ≃+ ZMod 2 × ZMod 1270 := by
  have hsqtA := isSpanningQuasiTree_and_interlace_mkDirected (m := 15) (by decide)
    torusPetersenRot {0, 1, 2, 3, 5, 6, 7, 8, 9} torusPetersenBouquetCyc
    (by decide) (by decide)
  let s₃Tab : Fin 6 → Fin 6 → ℤ := fun i j ↦
    finSum 9 (fun k ↦
      computableFinInterlace (by decide) torusPetersenBouquetCyc
          (torusPetersenPartEquiv (Sum.inl k)) (torusPetersenPartEquiv (Sum.inr i)) *
        computableFinInterlace (by decide) torusPetersenBouquetCyc
          (torusPetersenPartEquiv (Sum.inl k)) (torusPetersenPartEquiv (Sum.inr j))) +
      computableFinInterlace (by decide) torusPetersenBouquetCyc
        (torusPetersenPartEquiv (Sum.inr i)) (torusPetersenPartEquiv (Sum.inr j)) +
      if i = j then 1 else 0
  let eqSchur := mapCriticalGroupEquivSchurOfFinCycle (by decide) torusPetersenBouquetCyc hsqtA
    torusPetersenPartEquiv s₃Tab (by decide) (fun _ _ ↦ rfl)
  let U : Matrix (Fin 6) (Fin 6) ℤ :=
    !![0, 0, 0, 0, 1, 0; 0, 0, -1, 0, -3, 0; 0, -1, 0, 0, 0, 0;
      -2, 9, -2, -1, -4, 0; -155, 712, -155, -76, -310, 1;
      -5394, 24787, -5391, -2642, -10781, 37]
  let Ui : Matrix (Fin 6) (Fin 6) ℤ :=
    !![3, 4, -27, 170, -37, 1; 0, 0, -1, 0, 0, 0; -3, -1, 0, 0, 0, 0;
      -4, -6, 45, -341, 74, -2; 1, 0, 0, 0, 0, 0; 6, 9, -53, 434, -110, 3]
  let V : Matrix (Fin 6) (Fin 6) ℤ :=
    !![0, 0, 0, -15, 8, -139; 0, 0, 1, -8, -1, 22; 0, 1, -7, 63, -35, 609;
      0, 0, 3, -17, 0, 8; 0, 0, 0, 8, -7, 124; 1, 2, -11, 99, -55, 957]
  let Vi : Matrix (Fin 6) (Fin 6) ℤ :=
    !![3, -3, -2, 0, 6, 1; -7, 7, 1, 0, -14, 0; 2, -5, 0, 2, 3, 0;
      -34, 57, 0, -19, -47, 0; -1332, 2244, 0, -748, -1843, 0;
      -73, 123, 0, -41, -101, 0]
  have hU : U * Ui = 1 := by dsimp only [U, Ui]; exact matrix_of_mul_eq_one (by decide)
  have hV : V * Vi = 1 := by dsimp only [V, Vi]; exact matrix_of_mul_eq_one (by decide)
  have hSNF : U * Matrix.of s₃Tab * V =
      Matrix.diagonal (fun i : Fin 6 ↦ ((![1, 1, 1, 1, 2, 1270] : Fin 6 → ℕ) i : ℤ)) := by
    dsimp only [U, s₃Tab, V]
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide
  exact eqSchur.trans <|
    (rowCokernelEquivOfSNFWitness hU hV hSNF).trans
      (piZMod1EquivPair ![1, 1, 1, 1, 2, 1270] 4 5 (by decide)
        fun i h4 h5 ↦ by fin_cases i <;> simp_all)

/-- Symmetric triangulation of `K_7` in the torus (`v = 7, e = 21, f = 14, g = 1`), dual to the
toroidal Heawood embedding `G₄` (`\label{ex91d}`). -/
@[expose]
def torusK7VertexCycles : List (List (Fin 21 × Bool)) :=
  [[(0, false), (14, false), (7, false), (6, true), (18, true), (12, true)],
   [(1, false), (15, false), (8, false), (0, true), (19, true), (13, true)],
   [(2, false), (16, false), (9, false), (1, true), (20, true), (7, true)],
   [(3, false), (17, false), (10, false), (2, true), (14, true), (8, true)],
   [(4, false), (18, false), (11, false), (3, true), (15, true), (9, true)],
   [(5, false), (19, false), (12, false), (4, true), (16, true), (10, true)],
   [(6, false), (20, false), (13, false), (5, true), (17, true), (11, true)]]

/-- Dart rotation permutation of the symmetric triangulation of `K_7` in the torus. -/
@[expose]
def torusK7Rot : Equiv.Perm (Fin 21 × Bool) where
  toFun := cyclesStep torusK7VertexCycles
  invFun := cyclesStep (torusK7VertexCycles.map List.reverse)
  left_inv d := by revert d; decide
  right_inv d := by revert d; decide

/-- Toroidal triangulation map of `K_7`, dual to `torusHeawoodMap` (`\label{ex91d}`). -/
@[expose]
def torusK7Map : PaperLib.RibbonGraph.{0} :=
  mkDirectedRibbonGraph 21 torusK7Rot

/-- Toroidal embedding `G₄` of the Heawood graph (`\label{ex91d}`), defined as the geometric dual
`chmutovDual torusK7Map` (`v = 14, e = 21, f = 7, g = 1`). -/
@[expose]
def torusHeawoodMap : PaperLib.RibbonGraph.{0} :=
  chmutovDual torusK7Map

private def torusHeawoodBouquetCyc : List (Fin 21 × Bool) :=
  [(0, false), (14, true), (8, true), (3, false), (17, true), (11, true), (6, false), (20, true),
    (7, true), (2, false), (16, true), (10, true), (5, false), (19, true), (13, false), (5, true),
    (17, false), (10, false), (2, true), (14, false), (7, false), (6, true), (18, false),
    (11, false), (3, true), (15, false), (8, false), (0, true), (19, false), (12, false),
    (4, true), (16, false), (9, false), (1, true), (20, false), (13, true), (1, false), (15, true),
    (9, true), (4, false), (18, true), (12, true)]

/-- `torusK7Map` has `7` vertices, `21` edges, `14` faces, and genus `1`; its dual
`torusHeawoodMap` has `14` vertices, `21` edges, `7` faces, and genus `1`. -/
theorem invariants_torusK7_and_Heawood :
    (mapVertexCount torusK7Map = 7 ∧ torusK7Map.edgeCount = 21 ∧
        mapFaceCount torusK7Map = 14 ∧ mapGenus torusK7Map = 1) ∧
      (mapVertexCount torusHeawoodMap = 14 ∧ torusHeawoodMap.edgeCount = 21 ∧
        mapFaceCount torusHeawoodMap = 7 ∧ mapGenus torusHeawoodMap = 1) := by
  have hk : mapVertexCount torusK7Map = 7 ∧ torusK7Map.edgeCount = 21 ∧
      mapFaceCount torusK7Map = 14 ∧ mapGenus torusK7Map = 1 :=
    invariants_mkDirected (B := 6) (by decide) (by decide) (by decide) torusK7Rot
      ![(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false)]
      ![(0, false), (0, true), (1, false), (1, true), (2, false), (2, true), (3, false),
        (3, true), (4, false), (4, true), (5, false), (5, true), (6, false), (6, true)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hk, ?_⟩
  rw [torusHeawoodMap, mapVertexCount_chmutovDual, edgeCount_chmutovDual,
    mapFaceCount_chmutovDual, mapGenus_chmutovDual]
  exact ⟨hk.2.2.1, hk.2.1, hk.1, hk.2.2.2⟩

private def torusK7SchurTab : Fin 8 → Fin 8 → ℤ :=
  ![![14, 6, 6, -8, 6, 6, -8, -8],
    ![4, 6, 1, -4, 3, 3, -4, -3],
    ![4, 1, 6, -3, 0, 3, -1, -4],
    ![-10, -6, -5, 10, -5, -6, 7, 7],
    ![4, 3, 0, -3, 6, 1, -4, -1],
    ![4, 3, 3, -4, 1, 6, -3, -4],
    ![-10, -6, -3, 7, -6, -5, 10, 5],
    ![-10, -5, -6, 7, -3, -6, 5, 10]]

private theorem isSpanningQuasiTree_and_interlace_torusK7 :
    let eE := directedEdgeEquiv 21 torusK7Rot
    let ω := canonicalFinOrientation 21 torusK7Rot
    let S : Finset (Fin 21) := {13, 14, 15, 16, 17, 18, 19, 20}
    IsSpanningQuasiTree torusK7Map (S.map eE.symm.toEmbedding) ∧
      (interlaceMatrix torusK7Map ω (S.map eE.symm.toEmbedding)).submatrix eE.symm eE.symm =
        Matrix.of (computableFinInterlace (by decide) torusHeawoodBouquetCyc) :=
  isSpanningQuasiTree_and_interlace_mkDirected (m := 21) (by decide) torusK7Rot
    {13, 14, 15, 16, 17, 18, 19, 20} torusHeawoodBouquetCyc (by decide) (by decide)

private noncomputable def rowCokernel_torusK7SchurTab_equiv :
    rowCokernel (Matrix.of torusK7SchurTab) ≃+ (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14) := by
  let U : Matrix (Fin 8) (Fin 8) ℤ :=
    !![0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 6, -1, 0, -15, 0, 0, 0;
      0, 1, -1, -1, -6, 0, 0, 0; 0, 2, 1, 1, 2, 0, 1, 0; 0, 4, 1, -1, 3, 1, 6, 0;
      -1, -2, 0, 2, -4, -2, -8, 0; 3, 1, -1, -1, 1, 1, 5, 1]
  let Ui : Matrix (Fin 8) (Fin 8) ℤ :=
    !![6, -12, -2, 4, 4, -2, -1, 0; 1, 0, 0, 0, 0, 0, 0, 0; 6, -15, -1, 0, 0, 0, 0, 0;
      -5, 9, 1, -1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 3, -3, 2, -7, -6, 1, 0, 0;
      -3, 4, 0, 1, 1, 0, 0, 0; -6, 12, 4, -11, -11, 5, 3, 1]
  let V : Matrix (Fin 8) (Fin 8) ℤ :=
    !![0, 0, 0, 0, 0, 0, 1, 2; 0, 0, 0, 0, 0, 1, 2, 1; 1, -3, 0, -5, -5, 3, 4, 1;
      0, 0, 0, 1, 4, -3, -4, -1; 0, 0, 0, 0, 1, -1, -2, -1; 0, 1, 1, -21, -18, 4, 2, 1;
      0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 1, -24, -24, 10, 12, 5]
  let Vi : Matrix (Fin 8) (Fin 8) ℤ :=
    !![4, 6, 1, -4, 3, 3, -4, -3; 4, 3, 0, -3, 6, 1, -4, -1;
      -40, -10, 0, 24, -72, 0, 37, 1; -2, -1, 0, 1, -4, 0, 2, 0;
      0, 1, 0, 0, 1, 0, 0, 0; -2, 1, 0, 0, 0, 0, 3, 0;
      1, 0, 0, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, 0, 1, 0]
  have hU : U * Ui = 1 := by dsimp only [U, Ui]; exact matrix_of_mul_eq_one (by decide)
  have hV : V * Vi = 1 := by dsimp only [V, Vi]; exact matrix_of_mul_eq_one (by decide)
  have hSNF : U * Matrix.of torusK7SchurTab * V =
      Matrix.diagonal (fun i : Fin 8 ↦ ((![1, 1, 1, 7, 7, 7, 14, 14] : Fin 8 → ℕ) i : ℤ)) := by
    dsimp only [U, torusK7SchurTab, V]
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide
  exact (rowCokernelEquivOfSNFWitness hU hV hSNF).trans piZMod1EquivG4

/-- **Section 9 (`G₄^*`)**:
`mapCriticalGroup torusK7Map ≃+ (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14)` via the compressed `8 × 8`
Schur matrix on spanning quasi-tree `{13, ..., 20}`. -/
noncomputable def mapCriticalGroup_torusK7Map_equiv :
    mapCriticalGroup torusK7Map ≃+ (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14) :=
  (mapCriticalGroupEquivSchurOfFinCycle (by decide) torusHeawoodBouquetCyc
    isSpanningQuasiTree_and_interlace_torusK7 finSumFinEquiv torusK7SchurTab
    (by decide) (by decide)).trans rowCokernel_torusK7SchurTab_equiv

/-- **Section 9 (`G₄`)**: by geometric-dual invariance (`mapCriticalGroupChmutovDualEquiv`),
`mapCriticalGroup torusHeawoodMap ≃+ (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14)`. -/
noncomputable def mapCriticalGroup_torusHeawoodMap_equiv :
    mapCriticalGroup torusHeawoodMap ≃+ (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14) :=
  (mapCriticalGroupChmutovDualEquiv torusK7Map).trans mapCriticalGroup_torusK7Map_equiv

/-- Smith normal form `[1, 1, 1, 7, 7, 7, 14, 14]` of the paper's displayed `8 × 8` matrix on p. 29
of Section 9. -/
theorem snf_displayed_heawood_schur_matrix :
    ∃ U Ui V Vi : Matrix (Fin 8) (Fin 8) ℤ,
      U * Ui = 1 ∧ V * Vi = 1 ∧
        U * !![(14 : ℤ), 4, 4, 4, 4, 10, 10, 10;
              6, 6, 3, 1, 0, 6, 5, 3;
              6, 3, 6, 3, 1, 6, 6, 5;
              6, 1, 3, 6, 3, 5, 6, 6;
              6, 0, 1, 3, 6, 3, 5, 6;
              8, 4, 4, 3, 1, 10, 7, 5;
              8, 3, 4, 4, 3, 7, 10, 7;
              8, 1, 3, 4, 4, 5, 7, 10] * V =
          Matrix.diagonal (fun i : Fin 8 ↦
            ((![1, 1, 1, 7, 7, 7, 14, 14] : Fin 8 → ℕ) i : ℤ)) := by
  refine ⟨!![0, 1, 0, 0, 0, 0, 0, 0; 0, -3, 1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 1, 0, 0;
      0, -3, -7, -1, 0, 10, 0, 0; 0, 2, 14, -1, 0, -14, 1, 0; 0, 3, 4, 1, -1, -10, 3, 0;
      -1, -4, -2, -2, 2, 12, -4, 0; -2, -1, -1, -1, 1, 5, -1, 1],
    !![4, 4, 40, -2, 2, -2, -1, 0; 1, 0, 0, 0, 0, 0, 0, 0; 3, 1, 0, 0, 0, 0, 0, 0;
      6, 3, 10, -1, 0, 0, 0, 0; 3, 6, 72, -4, 3, -1, 0, 0; 3, 1, 1, 0, 0, 0, 0, 0;
      4, 3, 24, -1, 1, 0, 0, 0; 4, 4, 37, -2, 2, -3, -2, 1],
    !![0, 0, 0, 0, 0, 0, 1, -3; 0, 0, 1, -1, 0, 0, 0, 1; 0, 0, 0, 0, 0, 1, 2, -1;
      1, 0, -6, 1, -3, 2, 2, -1; 0, 1, 15, -6, 4, 1, 4, -1; 0, 0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 1, 0, 2, 2, -1; 0, 0, 0, 0, 1, -5, -8, 5],
    !![6, 6, 3, 1, 0, 6, 5, 3; -12, -15, -3, 0, 1, -12, -9, -4; 2, 1, -2, 0, 0, 4, 1, 0;
      2, 0, -2, 0, 0, 5, 1, 0; -2, 0, 5, 0, 0, -6, 0, 1; -2, 0, 1, 0, 0, -5, 0, 0;
      1, 0, 0, 0, 0, 3, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0],
    matrix_of_mul_eq_one (by decide),
    matrix_of_mul_eq_one (by decide),
    ?_⟩
  refine matrix_of_mul3_eq_diagonal _ ?_
  decide

/-! ### 2. Pairwise-Interlaced Bouquet Family `ℕ_m` (`m ≥ 1`) -/

/-- Dart enumeration `Fin (2 * m) ≃ Fin m × Bool` ordering `(0, true), ..., (m - 1, true),
(0, false), ..., (m - 1, false)`. -/
@[expose]
def pairwiseDartEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m × Bool where
  toFun k := if h : k.1 < m then (⟨k.1, h⟩, true) else (⟨k.1 - m, by omega⟩, false)
  invFun
    | (i, true) => ⟨i.1, by omega⟩
    | (i, false) => ⟨i.1 + m, by omega⟩
  left_inv k := by
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp; omega)
  right_inv := fun ⟨i, s⟩ ↦ by
    cases s
    · have hn : ¬ (i.1 + m < m) := by omega
      simp [hn]
    · simp [i.2]

/-- Cyclic shift permutation `k ↦ (k + 1) mod N` on `Fin N` (`0 < N`). -/
@[expose]
def finShiftPerm (N : ℕ) (hN : 0 < N) : Equiv.Perm (Fin N) where
  toFun k := ⟨(k.1 + 1) % N, Nat.mod_lt _ hN⟩
  invFun k := ⟨(k.1 + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv k := by
    apply Fin.ext; dsimp only
    by_cases hk : k.1 + 1 < N
    · rw [Nat.mod_eq_of_lt hk, show k.1 + 1 + N - 1 = k.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    · have hkN : k.1 + 1 = N := by omega
      have hlt : N - 1 < N := by omega
      rw [hkN, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hlt]
      omega
  right_inv k := by
    apply Fin.ext; dsimp only
    by_cases hk : k.1 = 0
    · have hlt : N - 1 < N := by omega
      rw [hk, Nat.zero_add, Nat.mod_eq_of_lt hlt, show N - 1 + 1 = N by omega,
        Nat.mod_self]
    · have hlt : k.1 - 1 < N := by omega
      rw [show k.1 + N - 1 = (k.1 - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt k.2]

/-- Pure `Fin m × Bool` vertex rotation of `pairwiseInterlacedBouquet m`. -/
@[expose]
def pairwiseInterlacedRot (m : ℕ) : Equiv.Perm (Fin m × Bool) :=
  if hm : 0 < m then (pairwiseDartEquiv m).permCongr (finShiftPerm (2 * m) (by omega)) else 1

/-- The bouquet `ℕ_m` of `m` pairwise-interlaced edges (§9, p. 29) with single dart cycle
`(0⁺ 1⁺ ... (m - 1)⁺ 0⁻ 1⁻ ... (m - 1)⁻)`. -/
@[expose]
def pairwiseInterlacedBouquet (m : ℕ) : PaperLib.RibbonGraph.{0} :=
  mkDirectedRibbonGraph m (pairwiseInterlacedRot m)

/-- `pairwiseInterlacedBouquet m` is a bouquet for every `m ≥ 1`. -/
theorem isBouquet_pairwiseInterlacedBouquet {m : ℕ} (hm : 0 < m) :
    IsBouquet (pairwiseInterlacedBouquet m) := by
  let B := mkDirectedRibbonGraph m (pairwiseInterlacedRot m)
  have ⟨h, _⟩ := isSpanningQuasiTree_and_interlaceMatrix_eq_computable hm
    (directedEdgeEquiv m (pairwiseInterlacedRot m))
    (canonicalFinOrientation m (pairwiseInterlacedRot m)) ∅
    (pairwiseDartEquiv m) (pairwiseDartEquiv m).symm
    (by change Fintype.card (Fin m × Bool) = 2 * m; simp [mul_comm])
    (pairwiseDartEquiv m).apply_symm_apply
    (fun k ↦ by
      change (edgeRevRestrict B ∅ * B.rot) (pairwiseDartEquiv m k) = _
      rw [edgeRevRestrict_empty, one_mul]
      change pairwiseInterlacedRot m (pairwiseDartEquiv m k) = _
      unfold pairwiseInterlacedRot
      rw [dite_eq_left hm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl)
  change IsBouquet B
  rwa [isSpanningQuasiTree_iff_isBouquet_partialDual, partialDual_empty] at h

/-- **Section 9 (`A(ℕ_m) + I`)**: for every `m ≥ 1`, `A(ℕ_m) + I` has `1` on and above the main
diagonal and `-1` strictly below the main diagonal. -/
theorem bouquetInterlaceMatrix_pairwiseInterlacedBouquet_add_one {m : ℕ} (hm : 0 < m) :
    (interlaceMatrix (pairwiseInterlacedBouquet m)
      (canonicalFinOrientation m (pairwiseInterlacedRot m)) ∅ + 1).submatrix
        (directedEdgeEquiv m (pairwiseInterlacedRot m)).symm
        (directedEdgeEquiv m (pairwiseInterlacedRot m)).symm =
      Matrix.of (fun i j : Fin m ↦ if i ≤ j then (1 : ℤ) else -1) := by
  let B := mkDirectedRibbonGraph m (pairwiseInterlacedRot m)
  let eE := directedEdgeEquiv m (pairwiseInterlacedRot m)
  let ω := canonicalFinOrientation m (pairwiseInterlacedRot m)
  have ⟨_, hA⟩ := isSpanningQuasiTree_and_interlaceMatrix_eq_computable hm eE ω ∅
    (pairwiseDartEquiv m) (pairwiseDartEquiv m).symm
    (by change Fintype.card (Fin m × Bool) = 2 * m; simp [mul_comm])
    (pairwiseDartEquiv m).apply_symm_apply
    (fun k ↦ by
      change (edgeRevRestrict B ∅ * B.rot) (pairwiseDartEquiv m k) = _
      rw [edgeRevRestrict_empty, one_mul]
      change pairwiseInterlacedRot m (pairwiseDartEquiv m k) = _
      unfold pairwiseInterlacedRot
      rw [dite_eq_left hm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl)
  ext i j
  have hij := congrFun (congrFun hA i) j
  change ((interlaceMatrix B ω ∅ + 1).submatrix eE.symm eE.symm) i j =
    Matrix.of (fun i j : Fin m ↦ if i ≤ j then (1 : ℤ) else -1) i j
  have hh (x : Fin m) : ((pairwiseDartEquiv m).symm (ω.head (eE.symm x))).1 = x.1 := by
    change ((pairwiseDartEquiv m).symm (eE (eE.symm x), true)).1 = x.1
    rw [Equiv.apply_symm_apply]; rfl
  have ht (x : Fin m) : ((pairwiseDartEquiv m).symm (ω.tail (eE.symm x))).1 = x.1 + m := by
    have htl : ω.tail (eE.symm x) = (x, false) := by
      rw [← MapOrientation.edgeRev_head]
      change B.edgeRev (eE (eE.symm x), true) = (x, false)
      rw [Equiv.apply_symm_apply]; rfl
    rw [htl]; rfl
  by_cases heq : i = j
  · subst heq
    simp [Matrix.submatrix_apply]
  · rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply_ne (eE.symm.injective.ne heq),
      add_zero]
    rw [Matrix.submatrix_apply] at hij
    rw [hij, Matrix.of_apply, Matrix.of_apply]
    refine (computableInterlace_def (fun d : B.D ↦ (pairwiseDartEquiv m).symm d) ω eE i j).trans ?_
    rw [hh i, ht i, hh j, ht j]
    have hsi : (i.1 + m + 2 * m - i.1) % (2 * m) = m := by
      rw [show i.1 + m + 2 * m - i.1 = m + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hsi]
    by_cases hle : i ≤ j
    · have hlt : i.1 < j.1 := Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne heq)
      have hdh : (j.1 + 2 * m - i.1) % (2 * m) = j.1 - i.1 := by
        rw [show j.1 + 2 * m - i.1 = (j.1 - i.1) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hdt : (j.1 + m + 2 * m - i.1) % (2 * m) = j.1 - i.1 + m := by
        rw [show j.1 + m + 2 * m - i.1 = (j.1 - i.1 + m) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hdh, hdt, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left hle]
      norm_num
    · have hgt : j.1 < i.1 := Nat.lt_of_not_ge hle
      have hdh : (j.1 + 2 * m - i.1) % (2 * m) = j.1 + 2 * m - i.1 :=
        Nat.mod_eq_of_lt (by omega)
      have hdt : (j.1 + m + 2 * m - i.1) % (2 * m) = m + j.1 - i.1 := by
        rw [show j.1 + m + 2 * m - i.1 = (m + j.1 - i.1) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hdh, hdt, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_right hle]
      norm_num

/-- Invariant-factor sequence `(1, 2, ..., 2)` of `pairwiseInterlacedBouquet m`. -/
@[expose]
def pairwiseSNFDiag (m : ℕ) : Fin m → ℕ
  | ⟨0, _⟩ => 1
  | ⟨_ + 1, _⟩ => 2

/-- Closed-form unimodular Smith reduction of
`Matrix.of (fun i j : Fin m ↦ if i ≤ j then 1 else -1)` to `diag(1, 2, ..., 2)` for all `m ≥ 1`. -/
theorem snf_upperOnesLowerNegOnes {m : ℕ} (hm : 0 < m) :
    let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ if i ≤ j then 1 else -1
    let U : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun i k ↦ if i = k then 1 else if k = ⟨0, hm⟩ then 1 else 0
    let Ui : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun i k ↦ if i = k then 1 else if k = ⟨0, hm⟩ then -1 else 0
    let V : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun k j ↦ if k = j then 1 else if k.1 + 1 = j.1 then -1 else 0
    let Vi : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun k j ↦ if k ≤ j then 1 else 0
    U * Ui = 1 ∧ Vi * V = 1 ∧
      U * M * V = Matrix.diagonal (fun i : Fin m ↦ (pairwiseSNFDiag m i : ℤ)) := by
  dsimp only
  let z0 : Fin m := ⟨0, hm⟩
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ if i ≤ j then 1 else -1
  let U : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i k ↦ if i = k then 1 else if k = z0 then 1 else 0
  let Ui : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i k ↦ if i = k then 1 else if k = z0 then -1 else 0
  let V : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun k j ↦ if k = j then 1 else if k.1 + 1 = j.1 then -1 else 0
  let Vi : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun k j ↦ if k ≤ j then 1 else 0
  have hU : U * Ui = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    by_cases hi0 : i = z0
    · subst hi0
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [U, Finset.ne_of_mem_erase hk,
        (Finset.ne_of_mem_erase hk).symm]]
      by_cases hj : z0 = j
      · subst hj; simp [U, Ui]
      · simp [U, Ui, hj, Ne.symm hj]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ z0⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ z0 := Finset.ne_of_mem_erase hk
          have hki : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
          simp [U, hki, hk0]]
      by_cases hij : i = j
      · subst hij; simp [U, Ui, hi0, Ne.symm hi0]
      · by_cases hj0 : j = z0
        · subst hj0; simp [U, Ui, hi0]
        · simp [U, Ui, hij, hi0, hj0, Ne.symm hj0]
  have hUM : U * M =
      Matrix.of (fun i j : Fin m ↦ if i = z0 then 1 else if i ≤ j then 2 else 0) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hz0_le : z0 ≤ j := Nat.zero_le j.1
    by_cases hi0 : i = z0
    · subst hi0
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [U, (Finset.ne_of_mem_erase hk).symm,
        Finset.ne_of_mem_erase hk]]
      simp [U, M, hz0_le]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ z0⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ z0 := Finset.ne_of_mem_erase hk
          have hki : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
          simp [U, hki, hk0]]
      by_cases hij : i ≤ j <;> simp [U, M, hi0, hij, hz0_le]
  have hcol_V (f : Fin m → ℤ) (j : Fin m) :
      (∑ k : Fin m, f k * V k j) =
        if hj0 : j.1 = 0 then f j else f j - f ⟨j.1 - 1, by omega⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    by_cases hj0 : j.1 = 0
    · rw [dite_eq_left hj0, Finset.sum_eq_zero fun k hk ↦ by
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [V, hkj, show k.1 + 1 ≠ j.1 by omega]]
      simp [V]
    · rw [dite_eq_right hj0]
      let j' : Fin m := ⟨j.1 - 1, by omega⟩
      have hj'j : j' ≠ j := Fin.ne_of_val_ne (by dsimp [j']; omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj'j, Finset.mem_univ j'⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          have hkj' : k ≠ j' := Finset.ne_of_mem_erase hk
          have hkj : k ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          have hk1 : k.1 + 1 ≠ j.1 := fun hc ↦ hkj' (Fin.ext (by dsimp [j']; omega))
          simp [V, hkj, hk1]]
      simp [V, hj'j, show j'.1 + 1 = j.1 by dsimp [j']; omega]
      ring
  have hV : Vi * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, hcol_V (fun k ↦ Vi i k) j]
    by_cases hj0 : j.1 = 0
    · rw [dite_eq_left hj0]
      have hjz : j = z0 := Fin.ext hj0
      subst hjz
      by_cases hi0 : i = z0
      · subst hi0; simp [Vi]
      · have hnle : ¬ (i ≤ z0) := fun h ↦ hi0 (Fin.ext (by change i.1 ≤ 0 at h; omega))
        simp [Vi, hi0, hnle]
    · rw [dite_eq_right hj0]
      by_cases hij : i = j
      · subst hij
        have hnle : ¬ (i ≤ ⟨i.1 - 1, by omega⟩) := by change ¬ (i.1 ≤ i.1 - 1); omega
        simp [Vi, hnle]
      · by_cases hle : i ≤ j
        · have hle' : i ≤ ⟨j.1 - 1, by omega⟩ := by
            have hlt : i.1 < j.1 := Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hij)
            change i.1 ≤ j.1 - 1; omega
          simp [Vi, hij, hle, hle']
        · have hnle' : ¬ (i ≤ ⟨j.1 - 1, by omega⟩) := by
            change ¬ (i.1 ≤ j.1 - 1); change ¬ (i.1 ≤ j.1) at hle; omega
          simp [Vi, hij, hle, hnle']
  refine ⟨hU, hV, ?_⟩
  rw [hUM]
  ext i j
  rw [Matrix.mul_apply, hcol_V _ j]
  rcases i with ⟨iv, hi⟩
  cases iv with
  | zero =>
    have hiz : (⟨0, hi⟩ : Fin m) = z0 := rfl
    by_cases hj0 : j.1 = 0
    · rw [dite_eq_left hj0]
      have hjz : j = z0 := Fin.ext hj0
      subst hjz; simp [pairwiseSNFDiag, z0]
    · rw [dite_eq_right hj0]
      have hjz : z0 ≠ j := Fin.ne_of_val_ne (Ne.symm hj0)
      simp [hiz, hjz]
  | succ iv =>
    have hiz : (⟨iv + 1, hi⟩ : Fin m) ≠ z0 := Fin.ne_of_val_ne (Nat.succ_ne_zero iv)
    by_cases hj0 : j.1 = 0
    · rw [dite_eq_left hj0]
      have hjz : j = z0 := Fin.ext hj0
      subst hjz
      have hnle : ¬ ((⟨iv + 1, hi⟩ : Fin m) ≤ z0) := by change ¬ (iv + 1 ≤ 0); omega
      simp [hiz, hnle]
    · rw [dite_eq_right hj0]
      by_cases hij : (⟨iv + 1, hi⟩ : Fin m) = j
      · subst hij
        have hnle : ¬ ((⟨iv + 1, hi⟩ : Fin m) ≤ ⟨iv + 1 - 1, by omega⟩) := by
          change ¬ (iv + 1 ≤ iv); omega
        simp [hiz, pairwiseSNFDiag]
      · by_cases hle : (⟨iv + 1, hi⟩ : Fin m) ≤ j
        · have hle' : (⟨iv + 1, hi⟩ : Fin m) ≤ ⟨j.1 - 1, by omega⟩ := by
            have hlt : iv + 1 < j.1 := Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hij)
            change iv + 1 ≤ j.1 - 1; omega
          simp [hiz, hij, hle, hle']
        · have hnle' : ¬ ((⟨iv + 1, hi⟩ : Fin m) ≤ ⟨j.1 - 1, by omega⟩) := by
            change ¬ (iv + 1 ≤ j.1 - 1); change ¬ (iv + 1 ≤ j.1) at hle; omega
          simp [hiz, hij, hle, hnle']

/-- **Section 9 (`K(ℕ_m) ≃+ (ℤ/2ℤ)^{m-1}`)**: for every `m ≥ 1`,
`mapCriticalGroup (pairwiseInterlacedBouquet m) ≃+ (Fin (m - 1) → ZMod 2)`. -/
noncomputable def mapCriticalGroup_pairwiseInterlacedBouquet_equiv {m : ℕ} (hm : 0 < m) :
    mapCriticalGroup (pairwiseInterlacedBouquet m) ≃+ (Fin (m - 1) → ZMod 2) := by
  let B := mkDirectedRibbonGraph m (pairwiseInterlacedRot m)
  let eE := directedEdgeEquiv m (pairwiseInterlacedRot m)
  let ω := canonicalFinOrientation m (pairwiseInterlacedRot m)
  have hsqt : IsSpanningQuasiTree B ∅ := by
    change IsSpanningQuasiTree (pairwiseInterlacedBouquet m) ∅
    rw [isSpanningQuasiTree_iff_isBouquet_partialDual, partialDual_empty]
    exact isBouquet_pairwiseInterlacedBouquet hm
  have hsub : (interlaceMatrix B ω ∅ + 1).submatrix eE.symm eE.symm =
      Matrix.of (fun i j : Fin m ↦ if i ≤ j then (1 : ℤ) else -1) :=
    bouquetInterlaceMatrix_pairwiseInterlacedBouquet_add_one hm
  obtain ⟨hU, hV, hSNF⟩ := snf_upperOnesLowerNegOnes hm
  have hU_unit : IsUnit (Matrix.of fun i k : Fin m ↦
      if i = k then (1 : ℤ) else if k = ⟨0, hm⟩ then 1 else 0).det :=
    IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hU, Matrix.det_one])
  have hV_unit : IsUnit (Matrix.of fun k j : Fin m ↦
      if k = j then (1 : ℤ) else if k.1 + 1 = j.1 then -1 else 0).det :=
    IsUnit.of_mul_eq_one_right _ (by rw [← Matrix.det_mul, hV, Matrix.det_one])
  let piEquiv : (∀ i : Fin m, ZMod (pairwiseSNFDiag m i)) ≃+ (Fin (m - 1) → ZMod 2) :=
    { toFun := fun f j ↦ f ⟨j.1 + 1, by omega⟩
      invFun := fun g i ↦ match i with
        | ⟨0, _⟩ => 0
        | ⟨k + 1, hk⟩ => g ⟨k, by omega⟩
      left_inv := fun f ↦ by
        ext ⟨k, hk⟩
        cases k with
        | zero => exact @Subsingleton.elim (ZMod 1) inferInstance _ _
        | succ k => rfl
      right_inv := fun _ ↦ by ext ⟨k, hk⟩; rfl
      map_add' := fun _ _ ↦ rfl }
  exact (mapCriticalGroupEquivInterlaceCokernel hsqt ω).trans <|
    (rowCokernelEquivSubmatrix eE.symm _).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hsub)).toAddEquiv.trans <|
        (rowCokernelEquivOfUnitMul hU_unit hV_unit).symm.trans <|
          (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hSNF)).toAddEquiv.trans <|
            (rowCokernelDiagonalEquiv (pairwiseSNFDiag m)).trans piEquiv

/-- **Section 9 (`spanningQuasiTreeCount ℕ_m = 2^{m-1}`)**: for every `m ≥ 1`, `ℕ_m` has `2^{m-1}`
spanning quasi-trees. -/
theorem spanningQuasiTreeCount_pairwiseInterlacedBouquet {m : ℕ} (hm : 0 < m) :
    spanningQuasiTreeCount (pairwiseInterlacedBouquet m) = 2 ^ (m - 1) := by
  rw [← natCard_mapCriticalGroup_eq_spanningQuasiTreeCount
      (isBouquet_pairwiseInterlacedBouquet hm).isConnectedMap,
    Nat.card_congr (mapCriticalGroup_pairwiseInterlacedBouquet_equiv hm).toEquiv,
    Nat.card_pi]
  simp

/-- **Section 9 (`mapVertexCount (ℕ_m^A) ≤ 2`)**: every partial dual of
`pairwiseInterlacedBouquet m` has at most `2` vertices. -/
theorem mapVertexCount_partialDual_pairwiseInterlacedBouquet_le_two (m : ℕ)
    (A : Finset (pairwiseInterlacedBouquet m).Edge) :
    mapVertexCount (partialDual (pairwiseInterlacedBouquet m) A) ≤ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (partialDual (pairwiseInterlacedBouquet 0) A).D :=
      ⟨fun d ↦ Fin.elim0 d.1⟩
    rw [mapVertexCount_of_isEmpty]
    decide
  · have : Nonempty (partialDual (pairwiseInterlacedBouquet m) A).D := ⟨(⟨0, hm⟩, true)⟩
    rw [mapVertexCount_of_nonempty,
      (partialDual (pairwiseInterlacedBouquet m) A).vertexCount_eq_orbitCount]
    let B := pairwiseInterlacedBouquet m
    let τ := (partialDual B A).rot
    let τ₀ : Equiv.Perm (Fin m × Bool) := (Equiv.refl (Fin m × Bool)).permCongr τ
    have hrot_fst (i : Fin m) (s : Bool) :
        (pairwiseInterlacedRot m (i, s)).1 = ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ := by
      unfold pairwiseInterlacedRot
      rw [dite_eq_left hm, Equiv.permCongr_apply]
      cases s <;> dsimp only [pairwiseDartEquiv, finShiftPerm, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]
      · by_cases hi1 : i.1 + 1 < m
        · have hlt : (i.1 + m + 1) % (2 * m) = i.1 + m + 1 := Nat.mod_eq_of_lt (by omega)
          have hn : ¬ (i.1 + m + 1 < m) := by omega
          simp only [hlt, hn, ↓reduceDIte]
          exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hi1]; omega)
        · have him : i.1 + 1 = m := by omega
          have h0 : (i.1 + m + 1) % (2 * m) = 0 := by
            rw [show i.1 + m + 1 = 2 * m by omega, Nat.mod_self]
          simp only [h0, hm, ↓reduceDIte]
          exact Fin.ext (by dsimp; rw [him, Nat.mod_self])
      · by_cases hi1 : i.1 + 1 < m
        · have hlt : (i.1 + 1) % (2 * m) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hlt, hi1, ↓reduceDIte]
          exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hi1])
        · have him : i.1 + 1 = m := by omega
          have hlt : (i.1 + 1) % (2 * m) = m := by rw [him, Nat.mod_eq_of_lt (by omega)]
          simp only [hlt, lt_irrefl m, ↓reduceDIte]
          exact Fin.ext (by dsimp; rw [him, Nat.mod_self, Nat.sub_self])
    have hfst : ∀ d : Fin m × Bool, (τ₀ d).1 = ⟨(d.1.1 + 1) % m, Nat.mod_lt _ hm⟩ := by
      rintro ⟨i, s⟩
      have ha : (τ₀ (i, s) : Fin m × Bool) =
          if B.edgeOf (B.rot (i, s)) ∈ A then B.edgeRev (B.rot (i, s)) else B.rot (i, s) :=
        edgeRevRestrict_apply B A (B.rot (i, s))
      by_cases hmem : B.edgeOf (B.rot (i, s)) ∈ A
      · rw [ite_eq_left hmem] at ha
        exact (congrArg Prod.fst ha).trans (hrot_fst i s)
      · rw [ite_eq_right hmem] at ha
        exact (congrArg Prod.fst ha).trans (hrot_fst i s)
    have hrot_true (i : Fin m) :
        pairwiseInterlacedRot m (i, true) =
          if hi1 : i.1 + 1 < m then (⟨i.1 + 1, hi1⟩, true) else (⟨0, hm⟩, false) := by
      unfold pairwiseInterlacedRot
      rw [dite_eq_left hm, Equiv.permCongr_apply]
      change pairwiseDartEquiv m ⟨(i.1 + 1) % (2 * m), _⟩ = _
      dsimp only [pairwiseDartEquiv, Equiv.coe_fn_mk]
      by_cases hi1 : i.1 + 1 < m
      · have h1 : (i.1 + 1) % (2 * m) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [h1, hi1, ↓reduceDIte]
      · have him : i.1 + 1 = m := by omega
        have h1 : (i.1 + 1) % (2 * m) = m := by rw [him, Nat.mod_eq_of_lt (by omega)]
        simp only [h1, hi1, lt_irrefl m, ↓reduceDIte, Nat.sub_self]
    have hrot_false (i : Fin m) :
        pairwiseInterlacedRot m (i, false) =
          if hi1 : i.1 + 1 < m then (⟨i.1 + 1, hi1⟩, false) else (⟨0, hm⟩, true) := by
      unfold pairwiseInterlacedRot
      rw [dite_eq_left hm, Equiv.permCongr_apply]
      change pairwiseDartEquiv m ⟨(i.1 + m + 1) % (2 * m), _⟩ = _
      dsimp only [pairwiseDartEquiv, Equiv.coe_fn_mk]
      by_cases hi1 : i.1 + 1 < m
      · have h2 : (i.1 + m + 1) % (2 * m) = i.1 + m + 1 := Nat.mod_eq_of_lt (by omega)
        have hn : ¬ (i.1 + m + 1 < m) := by omega
        simp only [h2, hi1, hn, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · have him : i.1 + 1 = m := by omega
        have h2 : (i.1 + m + 1) % (2 * m) = 0 := by
          rw [show i.1 + m + 1 = 2 * m by omega, Nat.mod_self]
        simp only [h2, hi1, hm, ↓reduceDIte]
    have hrot_flip (i : Fin m) (s : Bool) :
        pairwiseInterlacedRot m (i, !s) =
          ((pairwiseInterlacedRot m (i, s)).1, !(pairwiseInterlacedRot m (i, s)).2) := by
      cases s
      · change pairwiseInterlacedRot m (i, true) = _
        rw [hrot_true, hrot_false]
        by_cases hi1 : i.1 + 1 < m <;> simp [hi1]
      · change pairwiseInterlacedRot m (i, false) = _
        rw [hrot_false, hrot_true]
        by_cases hi1 : i.1 + 1 < m <;> simp [hi1]
    have hflip : ∀ d : Fin m × Bool, τ₀ (d.1, !d.2) = ((τ₀ d).1, !(τ₀ d).2) := by
      rintro ⟨i, s⟩
      let u : B.D := B.rot (i, s)
      let u' : B.D := B.rot (i, !s)
      have hu' : u' = B.edgeRev u := hrot_flip i s
      have ha1 : (τ₀ (i, !s) : Fin m × Bool) =
          if B.edgeOf u' ∈ A then B.edgeRev u' else u' :=
        edgeRevRestrict_apply B A u'
      have ha2 : (τ₀ (i, s) : Fin m × Bool) =
          if B.edgeOf u ∈ A then B.edgeRev u else u :=
        edgeRevRestrict_apply B A u
      have hedge : B.edgeOf u' = B.edgeOf u := by
        rw [hu']; exact B.edgeOf_edgeRev u
      by_cases huA : B.edgeOf u ∈ A
      · have hu'A : B.edgeOf u' ∈ A := hedge.symm ▸ huA
        rw [ite_eq_left hu'A] at ha1
        rw [ite_eq_left huA] at ha2
        have hrev2 : (B.edgeRev u' : Fin m × Bool) = (u : Fin m × Bool) := by
          have hr : B.edgeRev u' = u := by rw [hu', B.edgeRev_apply_apply]
          exact hr
        rw [ha1, hrev2, ha2]
        exact Prod.ext rfl (Bool.not_not (u : Fin m × Bool).2).symm
      · have hu'A : B.edgeOf u' ∉ A := fun h ↦ huA (hedge ▸ h)
        rw [ite_eq_right hu'A] at ha1
        rw [ite_eq_right huA] at ha2
        have hu'_fin : (u' : Fin m × Bool) = ((u : Fin m × Bool).1, !(u : Fin m × Bool).2) :=
          hrot_flip i s
        rw [ha1, hu'_fin, ha2]
    have hpow_fst : ∀ k : ℕ, ((τ₀ ^ k) (⟨0, hm⟩, true)).1 = ⟨k % m, Nat.mod_lt _ hm⟩ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hfst, ih]
        exact Fin.ext (by dsimp; rw [Nat.mod_add_mod])
    have hpow_flip : ∀ k : ℕ,
        (τ₀ ^ k) (⟨0, hm⟩, false) =
          (((τ₀ ^ k) (⟨0, hm⟩, true)).1, !((τ₀ ^ k) (⟨0, hm⟩, true)).2) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hflip, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hpow_eq : ∀ (k : ℕ) (p : Fin m × Bool),
        ((τ ^ k) (p : (partialDual B A).D) : Fin m × Bool) = (τ₀ ^ k) p := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro p
        let d : (partialDual B A).D := p
        have hL : (τ ^ (k + 1)) d = τ ((τ ^ k) d) := by rw [pow_succ', Equiv.Perm.mul_apply]
        have hR : (τ₀ ^ (k + 1)) p = τ₀ ((τ₀ ^ k) p) := by rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrArg (fun x : (partialDual B A).D ↦ (x : Fin m × Bool)) hL).trans
          ((congrArg τ₀ (ih p)).trans hR.symm)
    have htwo : ∀ d : (partialDual B A).D,
        τ.SameCycle (⟨0, hm⟩, true) d ∨ τ.SameCycle (⟨0, hm⟩, false) d := by
      intro d
      let p : Fin m × Bool := d
      let pt := (τ₀ ^ p.1.1) (⟨0, hm⟩, true)
      have hpt1 : pt.1 = p.1 := (hpow_fst p.1.1).trans (Fin.ext (Nat.mod_eq_of_lt p.1.2))
      by_cases hs : pt.2 = p.2
      · left
        refine ⟨(p.1.1 : ℤ), ?_⟩
        rw [zpow_natCast]
        exact (hpow_eq p.1.1 (⟨0, hm⟩, true)).trans (Prod.ext hpt1 hs)
      · right
        have hbool : ∀ b1 b2 : Bool, ¬ b1 = b2 → (!b1) = b2 := by decide
        have hs' : (!pt.2) = p.2 := hbool pt.2 p.2 hs
        refine ⟨(p.1.1 : ℤ), ?_⟩
        rw [zpow_natCast]
        exact (hpow_eq p.1.1 (⟨0, hm⟩, false)).trans
          ((hpow_flip p.1.1).trans (Prod.ext hpt1 hs'))
    let f : Bool → Quotient (Equiv.Perm.SameCycle.setoid τ) :=
      fun b ↦ Quotient.mk _ (⟨0, hm⟩, b)
    have hsurj : Function.Surjective f := fun q ↦ by
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      rcases htwo d with h1 | h2
      · exact ⟨true, Quotient.sound h1⟩
      · exact ⟨false, Quotient.sound h2⟩
    rw [TauCeti.orbitCount_def]
    exact (Nat.card_le_card_of_surjective f hsurj).trans (by simp)

/-- **Section 9 (`K(ℕ_3) ≃+ ℤ/2ℤ × ℤ/2ℤ`)**: the non-separable 3-edge pairwise-interlaced bouquet
`ℕ_3` has critical group isomorphic to `ZMod 2 × ZMod 2`. -/
noncomputable def mapCriticalGroup_pairwiseInterlacedBouquet_three_equiv :
    mapCriticalGroup (pairwiseInterlacedBouquet 3) ≃+ ZMod 2 × ZMod 2 :=
  (mapCriticalGroup_pairwiseInterlacedBouquet_equiv (by decide : 0 < 3)).trans
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ fun | 0 => p.1 | 1 => p.2
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

end Papers.arxiv_2308_13342
