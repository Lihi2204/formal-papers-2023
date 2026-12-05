module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Analysis.OperatorSystem.Duality
public import PaperLib.Analysis.OperatorSystem.FreeDuality
public import PaperLib.Analysis.OperatorSystem.FreeShadow
public import PaperLib.Optimization.Conic.ProperCone

import PaperLib.Analysis.OperatorSystem.ShadowDuality
import Mathlib.Analysis.Matrix.PosDef

/-!
# Abstract Operator Systems, Duality, and Free Spectrahedral Shadows

This module formalizes Section 2 of Berger, Drescher, and Netzer,
*Classifying linear matrix inequalities via abstract operator systems* (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».choi_effros_realization`,
  `Papers.«arxiv-2301.11054».isFreeSpectrahedron_iff_exists_freeSpectrahedron`.
- `Papers.«arxiv-2301.11054».freeSpectrahedron_levelOne`,
  `Papers.«arxiv-2301.11054».blockDiag_mem_iff`,
  `Papers.«arxiv-2301.11054».isFreeNumericalRange_iff_single_generator`,
  `Papers.«arxiv-2301.11054».freeNumericalRange_single_generator`,
  `Papers.«arxiv-2301.11054».jointNumericalRange_slice_eq_convexHull`.
- `Papers.«arxiv-2301.11054».exists_separating_freeSpectrahedron`,
  `Papers.«arxiv-2301.11054».abstractOperatorSystem_eq_iInter_freeSpectrahedra`.
- `Papers.«arxiv-2301.11054».levelOne_smallestOver`,
  `Papers.«arxiv-2301.11054».levelOne_largestOver`,
  `Papers.«arxiv-2301.11054».smallestOver_le_of_levelOne_le`,
  `Papers.«arxiv-2301.11054».le_largestOver_of_levelOne_le`,
  `Papers.«arxiv-2301.11054».smallestOver_le_largestOver`.
- `Papers.«arxiv-2301.11054».freeDual_cone`, `Papers.«arxiv-2301.11054».isRegular_freeDualCone`,
  `Papers.«arxiv-2301.11054».freeDual_freeDual_eq`,
  `Papers.«arxiv-2301.11054».freeDual_smallestOver_eq`,
  `Papers.«arxiv-2301.11054».freeDual_largestOver_eq`,
  `Papers.«arxiv-2301.11054».freeDual_freeSpectrahedron_eq`,
  `Papers.«arxiv-2301.11054».freeDual_freeNumericalRange_eq`,
  `Papers.«arxiv-2301.11054».freeDual_freeSpectrahedron_le_iff`.
- `Papers.«arxiv-2301.11054».freeSpectrahedron_containment_tfae`.
- `Papers.«arxiv-2301.11054».erratum1M`, `Papers.«arxiv-2301.11054».erratum1Tuple`,
  `Papers.«arxiv-2301.11054».exists_regular_freeSpectrahedron_for_dualshadow`,
  `Papers.«arxiv-2301.11054».freeDualShadowSet_erratum1_one`,
  `Papers.«arxiv-2301.11054».not_freeDualShadow_always_shadow`,
  `Papers.«arxiv-2301.11054».isFreeSpectrahedralShadow_freeDualShadow_iff_salient`,
  `Papers.«arxiv-2301.11054».freeDual_freeSpectrahedralShadow_of_salient`,
  `Papers.«arxiv-2301.11054».freeDual_isFreeSpectrahedralShadow`,
  `Papers.«arxiv-2301.11054».freeNumericalRange_isFreeSpectrahedralShadow`.

## Source correspondence

- `OSaNRfinal.tex:58-96` (`\label{sec:prel}`): abstract operator systems, Choi–Effros
  realization, free spectrahedra, and free numerical ranges.
- `OSaNRfinal.tex:99-111` (`\label{thm:sep}`): Effros–Winkler separation and extremal systems
  `smallestOver` and `largestOver`.
- `OSaNRfinal.tex:113-136` (`\label{thm:dual}`, `\label{thm:cont}`): free duals and
  Helton–Klep–McCullough free spectrahedron containment.
- `OSaNRfinal.tex:138-148` (`\label{thm:dualshadow}`): free spectrahedral shadows and duality.

## Formalization notes

- `OSaNRfinal.tex:146-148` (`\label{thm:dualshadow}`, `arXiv:2301.11054v1`): without salience of
  the closed level-1 shadow, the dual cone need not be solid; `not_freeDualShadow_always_shadow`
  refutes the unguarded claim via `erratum1Tuple`, while
  `isFreeSpectrahedralShadow_freeDualShadow_iff_salient` and
  `freeDual_freeSpectrahedralShadow_of_salient` restore the sharp theorem under salience.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder OperatorSystemOrder
  Topology

open OperatorSystemOrder

/-! ### Abstract Operator Systems and Choi–Effros Realization -/

/-- **Choi–Effros realization theorem**: every finite-dimensional abstract operator system `C`
with interior order unit `u ∈ interior C.levelOneCone` admits a concrete unital `⋆`-linear
complete order embedding into bounded operators on a separable Hilbert space. -/
theorem choi_effros_realization {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) {u : selfAdjoint V}
    (hu : u ∈ interior (C.levelOneCone : Set (selfAdjoint V))) :
    ∃ (r : ℕ → ℕ)
      (φ : V →ₗ[ℂ]
        (lp (fun n : ℕ ↦ EuclideanSpace ℂ (Fin (r n))) 2 →L[ℂ]
          lp (fun n : ℕ ↦ EuclideanSpace ℂ (Fin (r n))) 2)),
      C.IsRealization u φ :=
  OperatorSystemOrder.exists_realization C hu

/-! ### Free Spectrahedra and Free Numerical Ranges -/

/-- An abstract operator system on `EuclideanSpace ℂ (Fin d)` is a free spectrahedron if and
only if it equals `OperatorSystemOrder.freeSpectrahedron M hM hReg` for some Hermitian matrix
tuple `M` with regular spectrahedral cone and an interior unital point. -/
theorem isFreeSpectrahedron_iff_exists_freeSpectrahedron {d : ℕ}
    (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :
    C.IsFreeSpectrahedron ↔
      ∃ (r : ℕ) (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
        (hReg : (ProperCone.spectrahedralCone M hM).IsRegular)
        (u : EuclideanSpace ℝ (Fin d)),
        u ∈ interior (ProperCone.spectrahedralCone M hM : Set _) ∧
        (∑ i : Fin d, (u i : ℂ) • M i = 1) ∧ C = freeSpectrahedron M hM hReg :=
  ⟨exists_eq_freeSpectrahedron_of_isFreeSpectrahedron,
    fun ⟨_, _, _, hReg, _, _, _, hC⟩ ↦ hC ▸ isFreeSpectrahedron_freeSpectrahedron _ _ hReg⟩

/-- The level-1 cone of the coordinate free spectrahedron `freeSpectrahedron M hM hReg`
identifies with the classical spectrahedral cone `ProperCone.spectrahedralCone M hM`. -/
theorem freeSpectrahedron_levelOne {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeSpectrahedron M hM hReg).levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap =
      ProperCone.spectrahedralCone M hM :=
  levelOne_freeSpectrahedron M hM hReg

/-- Abstract operator systems are closed under block-diagonal direct sums and projections. -/
theorem blockDiag_mem_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [StarAddMonoid V] [StarModule ℂ V] [ContinuousStar V]
    (C : OperatorSystemOrder V) {s t : ℕ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) V)}
    {B : selfAdjoint (Matrix (Fin t) (Fin t) V)} :
    Matrix.hermBlockDiag A B ∈ C.cone (s + t) ↔ A ∈ C.cone s ∧ B ∈ C.cone t :=
  C.hermBlockDiag_mem_iff

/-- Every free numerical range is generated by a single matrix element at some level `r ≥ 1`. -/
theorem isFreeNumericalRange_iff_single_generator {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [StarAddMonoid V] [StarModule ℂ V] [ContinuousStar V]
    (C : OperatorSystemOrder V) :
    C.IsFreeNumericalRange ↔
      ∃ (r : ℕ), 1 ≤ r ∧ ∃ M₀ ∈ C.cone r, ∀ D : OperatorSystemOrder V, M₀ ∈ D.cone r → C ≤ D :=
  isFreeNumericalRange_iff_exists_single_generator C

/-- Level-`s` membership in the coordinate free numerical range `freeNumericalRange M hM hReg`
coincides with finite sums of complex matrix congruences of `M`. -/
theorem freeNumericalRange_single_generator {d r s : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    A ∈ (freeNumericalRange M hM hReg).cone s ↔
      ∃ (m : ℕ) (W : Fin m → Matrix (Fin r) (Fin s) ℂ),
        ∀ i : Fin d,
          (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) =
            ∑ j : Fin m, (W j)ᴴ * M i * W j := by
  rw [mem_freeNumericalRange_cone_iff, Matrix.mem_congruenceConeSet_iff]

/-- Universal property of `freeNumericalRange`: containment in `D` holds iff the canonical
generator tuple lies in `D.cone r`. -/
theorem freeNumericalRange_le_iff_gen {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular)
    (D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :
    freeNumericalRange M hM hReg ≤ D ↔ canonicalTupleGen M hM ∈ D.cone r :=
  freeNumericalRange_le_iff M hM hReg D

/-- Under the unital normalization `∑ i, u_i M_i = 1`, the affine slice `{a ∈ W₁(M) | ⟪u, a⟫ = 1}`
equals the convex hull of the joint numerical range of `M`. -/
theorem jointNumericalRange_slice_eq_convexHull {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) (u : EuclideanSpace ℝ (Fin d))
    (hu : ∑ i : Fin d, (u i : ℂ) • M i = 1) :
    {a : EuclideanSpace ℝ (Fin d) |
        (euclideanSelfAdjointEquiv d).symm a ∈ (freeNumericalRange M hM hReg).levelOneCone ∧
          inner ℝ u a = 1} =
      convexHull ℝ (Matrix.euclidJointNumericalRange M) :=
  levelOne_freeNumericalRange_slice_eq_convexHull_jointNumericalRange M hM hReg u hu

/-! ### Effros–Winkler Separation -/

/-- **Effros–Winkler separation**: any element `B ∉ C.cone t` outside a finite-dimensional
abstract operator system is separated from `C` by a dominating free spectrahedron `S ≥ C`. -/
theorem exists_separating_freeSpectrahedron {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) (t : ℕ)
    (B : selfAdjoint (Matrix (Fin t) (Fin t) V)) (hB : B ∉ C.cone t) :
    ∃ S : OperatorSystemOrder V, S.IsFreeSpectrahedron ∧ C ≤ S ∧ B ∉ S.cone t :=
  exists_freeSpectrahedron_separating C t B hB

/-- Every finite-dimensional abstract operator system equals the levelwise intersection of all
free spectrahedra containing it. -/
theorem abstractOperatorSystem_eq_iInter_freeSpectrahedra {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    [ContinuousStar V] (C : OperatorSystemOrder V) (s : ℕ)
    (B : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    B ∈ C.cone s ↔
      ∀ S : OperatorSystemOrder V, S.IsFreeSpectrahedron → C ≤ S → B ∈ S.cone s :=
  sInf_freeSpectrahedra_eq C s B

/-! ### Smallest and Largest Operator Systems over a Cone -/

/-- The level-1 cone of `smallestOver C hC` equals `C`. -/
theorem levelOne_smallestOver {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : C.IsRegular) :
    (smallestOver C hC).levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C :=
  OperatorSystemOrder.levelOne_smallestOver C hC

/-- The level-1 cone of `largestOver C hC` equals `C`. -/
theorem levelOne_largestOver {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : C.IsRegular) :
    (largestOver C hC).levelOneCone.comap
        (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap = C :=
  OperatorSystemOrder.levelOne_largestOver C hC

/-- If `C` is contained in the level-1 cone of `D`, then `smallestOver C hC ≤ D`. -/
theorem smallestOver_le_of_levelOne_le {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : C.IsRegular) (D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)))
    (hCD : C ≤ D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap) :
    smallestOver C hC ≤ D :=
  (smallestOver_le_iff C hC D).mpr hCD

/-- If the level-1 cone of `D` is contained in `C`, then `D ≤ largestOver C hC`. -/
theorem le_largestOver_of_levelOne_le {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : C.IsRegular) (D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)))
    (hDC : D.levelOneCone.comap (euclideanSelfAdjointEquiv d).symm.toContinuousLinearMap ≤ C) :
    D ≤ largestOver C hC :=
  (le_largestOver_iff C hC D).mpr hDC

/-- `smallestOver C hC ≤ largestOver C hC` for every regular proper cone `C`. -/
theorem smallestOver_le_largestOver {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : C.IsRegular) : smallestOver C hC ≤ largestOver C hC :=
  OperatorSystemOrder.smallestOver_le_largestOver C hC

/-! ### Free Duality and Containment -/

/-- Each level cone of `C.freeDual` is `ProperCone.freeDualCone C s`. -/
theorem freeDual_cone {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) (s : ℕ) :
    (C.freeDual).cone s = ProperCone.freeDualCone C s :=
  OperatorSystemOrder.freeDual_cone C s

/-- Every level cone `ProperCone.freeDualCone C s` of the free dual is regular. -/
theorem isRegular_freeDualCone {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)))
    (s : ℕ) : (ProperCone.freeDualCone C s).IsRegular :=
  OperatorSystemOrder.isRegular_freeDualCone C s

/-- Free biduality: `(C.freeDual).freeDual = C` for every coordinate abstract operator system. -/
theorem freeDual_freeDual_eq {d : ℕ} (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))) :
    C.freeDual.freeDual = C :=
  freeDual_freeDual C

/-- The free dual of `smallestOver C hC` is `largestOver` of `ProperCone.innerDual C`. -/
theorem freeDual_smallestOver_eq {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : C.IsRegular) :
    (smallestOver C hC).freeDual =
      largestOver (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
        (ProperCone.isRegular_innerDual_iff.mpr hC) :=
  freeDual_smallestOver C hC

/-- The free dual of `largestOver C hC` is `smallestOver` of `ProperCone.innerDual C`. -/
theorem freeDual_largestOver_eq {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : C.IsRegular) :
    (largestOver C hC).freeDual =
      smallestOver (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
        (ProperCone.isRegular_innerDual_iff.mpr hC) :=
  freeDual_largestOver C hC

/-- The free dual of `freeSpectrahedron M hM hReg` equals `freeNumericalRange M hM hReg`. -/
theorem freeDual_freeSpectrahedron_eq {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeSpectrahedron M hM hReg).freeDual = freeNumericalRange M hM hReg :=
  freeDual_freeSpectrahedron M hM hReg

/-- The free dual of `freeNumericalRange M hM hReg` equals `freeSpectrahedron M hM hReg`. -/
theorem freeDual_freeNumericalRange_eq {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeNumericalRange M hM hReg).freeDual = freeSpectrahedron M hM hReg :=
  freeDual_freeNumericalRange M hM hReg

/-- `S(M)^∨ ≤ S(M)` holds if and only if `∑ i, M i ⊗ₖ M i` is positive semidefinite. -/
theorem freeDual_freeSpectrahedron_le_iff {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeSpectrahedron M hM hReg).freeDual ≤ freeSpectrahedron M hM hReg ↔
      (∑ i : Fin d, M i ⊗ₖ M i).PosSemidef :=
  OperatorSystemOrder.freeDual_freeSpectrahedron_le_iff M hM hReg

/-- **Helton–Klep–McCullough free spectrahedron containment**: three-way equivalence (`List.TFAE`)
between `S(M) ≤ S(N)`, `W(N) ≤ W(M)`, and finite Kraus congruence representation of `N` from
`M`. -/
theorem freeSpectrahedron_containment_tfae {d r₁ r₂ : ℕ}
    (M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hRegM : (ProperCone.spectrahedralCone M hM).IsRegular)
    (N : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hRegN : (ProperCone.spectrahedralCone N hN).IsRegular) :
    List.TFAE
      [freeSpectrahedron M hM hRegM ≤ freeSpectrahedron N hN hRegN,
       freeNumericalRange N hN hRegN ≤ freeNumericalRange M hM hRegM,
       ∃ (m : ℕ) (V : Fin m → Matrix (Fin r₁) (Fin r₂) ℂ),
         ∀ i : Fin d, ∑ j : Fin m, (V j)ᴴ * M i * V j = N i] :=
  freeSpectrahedron_le_tfae M hM hRegM N hN hRegN

/-! ### Free Spectrahedral Shadows, Counterexample, and Salience-Repaired Shadow Duality -/

/-- Counterexample generator `M₁ = diag(1, -1)` whose projected shadow fails salience. -/
def erratum1M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

lemma erratum1M_def : erratum1M = !![(1 : ℂ), 0; 0, -1] := by rw [erratum1M]

@[simp, grind =] lemma erratum1M_apply (i j : Fin 2) :
    erratum1M i j = !![(1 : ℂ), 0; 0, -1] i j := by
  rw [erratum1M_def]

/-- Regular `2 × 2` Hermitian matrix pair `(diag(1, -1), I₂)` on `ℂ^(1+1)` whose level-1 shadow
along the first coordinate is all of `ℝ` and hence non-salient. -/
def erratum1Tuple : Fin (1 + 1) → Matrix (Fin 2) (Fin 2) ℂ := ![erratum1M, 1]

lemma erratum1Tuple_def : erratum1Tuple = ![erratum1M, 1] := by rw [erratum1Tuple]

@[simp, grind =] lemma erratum1Tuple_zero : erratum1Tuple 0 = erratum1M := by
  rw [erratum1Tuple_def]; rfl

@[simp, grind =] lemma erratum1Tuple_one : erratum1Tuple 1 = 1 := by
  rw [erratum1Tuple_def]; rfl

/-- Both matrices in `erratum1Tuple` are Hermitian. -/
theorem isHermitian_erratum1Tuple : ∀ k, (erratum1Tuple k).IsHermitian := by
  intro k
  fin_cases k
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp

/-- **Non-vacuity witness**: `ProperCone.spectrahedralCone erratum1Tuple` is a genuine regular
cone in `ℝ^(1+1)`, so `erratum1Tuple` defines a bona fide regular free spectrahedron. -/
theorem exists_regular_freeSpectrahedron_for_dualshadow :
    (ProperCone.spectrahedralCone erratum1Tuple isHermitian_erratum1Tuple).IsRegular := by
  refine ⟨fun x hx hneg ↦ ?_, ?_⟩
  · rw [ProperCone.mem_spectrahedralCone_iff] at hx hneg
    have hx_mat : (∑ k : Fin (1 + 1), (x.ofLp k : ℂ) • erratum1Tuple k) =
        Matrix.diagonal ![((x.ofLp 1 + x.ofLp 0 : ℝ) : ℂ), ((x.ofLp 1 - x.ofLp 0 : ℝ) : ℂ)] := by
      ext i j
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]
    have hneg_mat : (∑ k : Fin (1 + 1), ((-x).ofLp k : ℂ) • erratum1Tuple k) =
        Matrix.diagonal ![((-(x.ofLp 1 + x.ofLp 0) : ℝ) : ℂ),
          ((-(x.ofLp 1 - x.ofLp 0) : ℝ) : ℂ)] := by
      ext i j
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp; ring
    rw [hx_mat, Matrix.posSemidef_diagonal_iff] at hx
    rw [hneg_mat, Matrix.posSemidef_diagonal_iff] at hneg
    have h0p : 0 ≤ x.ofLp 1 + x.ofLp 0 := by
      simpa [Complex.ofReal_re] using (Complex.nonneg_iff.mp (hx 0)).1
    have h0m : 0 ≤ x.ofLp 1 - x.ofLp 0 := by
      simpa [Complex.ofReal_re] using (Complex.nonneg_iff.mp (hx 1)).1
    have h1p : 0 ≤ -(x.ofLp 1 + x.ofLp 0) := by
      simpa [Complex.ofReal_re] using (Complex.nonneg_iff.mp (hneg 0)).1
    have h1m : 0 ≤ -(x.ofLp 1 - x.ofLp 0) := by
      simpa [Complex.ofReal_re] using (Complex.nonneg_iff.mp (hneg 1)).1
    apply (WithLp.ext_iff 2).mpr; ext k; fin_cases k <;> simp <;> linarith
  · rw [ProperCone.isSolid_iff]
    let u : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 ![0, 1]
    have hu_eval : Matrix.lmiHermCLM erratum1Tuple isHermitian_erratum1Tuple u ∈
        interior (ProperCone.hermPsdCone (Fin 2) : Set _) := by
      rw [ProperCone.mem_interior_hermPsdCone_iff, Matrix.toMatrix_lmiHermCLM]
      have h1 : (∑ k : Fin (1 + 1), (u.ofLp k : ℂ) • erratum1Tuple k) = 1 := by
        rw [Fin.sum_univ_two]; simp [u]
      rw [h1]
      exact Matrix.PosDef.one
    refine ⟨u, mem_interior.mpr ⟨_, Set.preimage_mono interior_subset,
      isOpen_interior.preimage
        (Matrix.lmiHermCLM erratum1Tuple isHermitian_erratum1Tuple).continuous, hu_eval⟩⟩

/-- The level-1 free dual shadow of `erratum1Tuple` collapses to `{0}` (and hence is not solid). -/
theorem freeDualShadowSet_erratum1_one :
    Matrix.freeDualShadowSet erratum1Tuple 1 = {0} := by
  ext A
  rw [Set.mem_singleton_iff, Matrix.mem_freeDualShadowSet_iff]
  refine ⟨fun hA ↦ ?_, fun hA0 t B _ ↦ ?_⟩
  · let abPos : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 ![1, 1]
    let abNeg : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 ![-1, 1]
    have habPos : abPos ∈ Matrix.spectrahedralCone erratum1Tuple := by
      rw [Matrix.mem_spectrahedralCone_iff]
      have hmat : (∑ k : Fin (1 + 1), (abPos.ofLp k : ℂ) • erratum1Tuple k) =
          Matrix.diagonal ![(2 : ℂ), 0] := by
        rw [Fin.sum_univ_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [abPos]; norm_num
      rw [hmat, Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp
    have habNeg : abNeg ∈ Matrix.spectrahedralCone erratum1Tuple := by
      rw [Matrix.mem_spectrahedralCone_iff]
      have hmat : (∑ k : Fin (1 + 1), (abNeg.ofLp k : ℂ) • erratum1Tuple k) =
          Matrix.diagonal ![(0 : ℂ), 2] := by
        rw [Fin.sum_univ_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [abNeg]; norm_num
      rw [hmat, Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp
    let ABPos := Matrix.hermOneContinuousLinearEquiv.symm
      ((euclideanSelfAdjointEquiv (1 + 1)).symm abPos)
    let ABNeg := Matrix.hermOneContinuousLinearEquiv.symm
      ((euclideanSelfAdjointEquiv (1 + 1)).symm abNeg)
    let BPos := Matrix.hermOneContinuousLinearEquiv.symm
      ((euclideanSelfAdjointEquiv 1).symm (WithLp.toLp 2 ![1]))
    let BNeg := Matrix.hermOneContinuousLinearEquiv.symm
      ((euclideanSelfAdjointEquiv 1).symm (WithLp.toLp 2 ![-1]))
    have hABPos : ABPos ∈ Matrix.freeSpectrahedralSet erratum1Tuple 1 := by
      rw [mem_freeSpectrahedralSet_one_iff]
      simpa [ABPos] using habPos
    have hABNeg : ABNeg ∈ Matrix.freeSpectrahedralSet erratum1Tuple 1 := by
      rw [mem_freeSpectrahedralSet_one_iff]
      simpa [ABNeg] using habNeg
    have hBPos : BPos ∈ Matrix.freeSpectrahedralShadowSet erratum1Tuple 1 := by
      rw [Matrix.mem_freeSpectrahedralShadowSet_iff]
      refine ⟨ABPos, hABPos, fun i ↦ ?_⟩
      fin_cases i; apply Subtype.ext; ext p q; fin_cases p; fin_cases q
      simp [BPos, ABPos, abPos]
    have hBNeg : BNeg ∈ Matrix.freeSpectrahedralShadowSet erratum1Tuple 1 := by
      rw [Matrix.mem_freeSpectrahedralShadowSet_iff]
      refine ⟨ABNeg, hABNeg, fun i ↦ ?_⟩
      fin_cases i; apply Subtype.ext; ext p q; fin_cases p; fin_cases q
      simp [BNeg, ABNeg, abNeg]
    let x : ℝ := (euclideanSelfAdjointEquiv 1 (Matrix.hermOneContinuousLinearEquiv A)).ofLp 0
    have hpsdPos := (hA 1 BPos hBPos).re_dotProduct_nonneg (fun _ ↦ 1)
    have hpsdNeg := (hA 1 BNeg hBNeg).re_dotProduct_nonneg (fun _ ↦ 1)
    have hxPos : RCLike.re (star (fun _ : Fin 1 × Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        ((∑ i : Fin 1, (coordHermMatrixEquiv 1 1 BPos i : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
          (coordHermMatrixEquiv 1 1 A i : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
            fun _ ↦ 1)) = x := by
      simp only [Fin.sum_univ_one, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Matrix.kronecker_apply, coordHermMatrixEquiv_one_apply, Pi.star_apply, star_one, one_mul,
        mul_one, RCLike.re_to_complex]
      simp [BPos, x]
    have hxNeg : RCLike.re (star (fun _ : Fin 1 × Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        ((∑ i : Fin 1, (coordHermMatrixEquiv 1 1 BNeg i : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
          (coordHermMatrixEquiv 1 1 A i : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
            fun _ ↦ 1)) = -x := by
      simp only [Fin.sum_univ_one, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Matrix.kronecker_apply, coordHermMatrixEquiv_one_apply, Pi.star_apply, star_one, one_mul,
        mul_one, RCLike.re_to_complex]
      simp [BNeg, x]
    rw [hxPos] at hpsdPos
    rw [hxNeg] at hpsdNeg
    have hx0 : x = 0 := le_antisymm (by linarith) hpsdPos
    have ha0 : euclideanSelfAdjointEquiv 1 (Matrix.hermOneContinuousLinearEquiv A) = 0 := by
      apply (WithLp.ext_iff 2).mpr; ext i; fin_cases i; exact hx0
    have hA1 := congrArg (euclideanSelfAdjointEquiv 1).symm ha0
    rw [ContinuousLinearEquiv.symm_apply_apply, map_zero] at hA1
    have hA2 := congrArg Matrix.hermOneContinuousLinearEquiv.symm hA1
    rwa [ContinuousLinearEquiv.symm_apply_apply, map_zero] at hA2
  · subst hA0
    have hzero : (∑ i : Fin 1, (coordHermMatrixEquiv 1 t B i : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ
        (coordHermMatrixEquiv 1 1 0 i : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
      simp
    rw [hzero]
    exact Matrix.PosSemidef.zero

/-- **Counterexample disproof (unrepaired dual-of-shadow claim)**: there exists a regular free
spectrahedron (namely `erratum1Tuple`) whose free dual shadow is NOT equal to any free
spectrahedral shadow of a regular free spectrahedron. -/
theorem not_freeDualShadow_always_shadow :
    ∃ (d e r : ℕ) (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ)
      (hMN : ∀ k, (MN k).IsHermitian),
      (ProperCone.spectrahedralCone MN hMN).IsRegular ∧
        ¬ ∃ (e' r' : ℕ) (MN' : Fin (d + e') → Matrix (Fin r') (Fin r') ℂ)
          (hMN' : ∀ k, (MN' k).IsHermitian),
          (ProperCone.spectrahedralCone MN' hMN').IsRegular ∧
            ∀ s : ℕ, Matrix.freeDualShadowSet MN s =
              Matrix.freeSpectrahedralShadowSet MN' s := by
  refine ⟨1, 1, 2, erratum1Tuple, isHermitian_erratum1Tuple,
    exists_regular_freeSpectrahedron_for_dualshadow, ?_⟩
  rintro ⟨e', r', MN', hMN', hReg', hEq⟩
  have hEq1 : Matrix.freeSpectrahedralShadowSet MN' 1 = {0} :=
    (hEq 1).symm.trans freeDualShadowSet_erratum1_one
  obtain ⟨ab₀, hab₀⟩ := hReg'.isSolid
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hab₀)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let ab₁ : EuclideanSpace ℝ (Fin (1 + e')) :=
    ab₀ + δ • EuclideanSpace.single (0 : Fin (1 + e')) 1
  have hab₀_cone : ab₀ ∈ Matrix.spectrahedralCone MN' := by
    rw [← ProperCone.coe_spectrahedralCone MN' hMN']
    exact interior_subset hab₀
  have hab₁_cone : ab₁ ∈ Matrix.spectrahedralCone MN' := by
    rw [← ProperCone.coe_spectrahedralCone MN' hMN']
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le, PiLp.norm_single, norm_one, mul_one]
    exact half_lt_self hε
  let AB₀ := Matrix.hermOneContinuousLinearEquiv.symm
    ((euclideanSelfAdjointEquiv (1 + e')).symm ab₀)
  let AB₁ := Matrix.hermOneContinuousLinearEquiv.symm
    ((euclideanSelfAdjointEquiv (1 + e')).symm ab₁)
  let A₀ := Matrix.hermOneContinuousLinearEquiv.symm
    ((euclideanSelfAdjointEquiv 1).symm (WithLp.toLp 2 fun _ : Fin 1 ↦ ab₀.ofLp 0))
  let A₁ := Matrix.hermOneContinuousLinearEquiv.symm
    ((euclideanSelfAdjointEquiv 1).symm (WithLp.toLp 2 fun _ : Fin 1 ↦ ab₁.ofLp 0))
  have hA₀_mem : A₀ ∈ Matrix.freeSpectrahedralShadowSet MN' 1 := by
    rw [Matrix.mem_freeSpectrahedralShadowSet_iff]
    refine ⟨AB₀, ?_, fun i ↦ ?_⟩
    · rw [mem_freeSpectrahedralSet_one_iff]; simpa [AB₀] using hab₀_cone
    · fin_cases i; apply Subtype.ext; ext p q; fin_cases p; fin_cases q
      change (coordHermMatrixEquiv 1 1 A₀ 0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
        (coordHermMatrixEquiv (1 + e') 1 AB₀ 0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      simp [A₀, AB₀]
  have hA₁_mem : A₁ ∈ Matrix.freeSpectrahedralShadowSet MN' 1 := by
    rw [Matrix.mem_freeSpectrahedralShadowSet_iff]
    refine ⟨AB₁, ?_, fun i ↦ ?_⟩
    · rw [mem_freeSpectrahedralSet_one_iff]; simpa [AB₁] using hab₁_cone
    · fin_cases i; apply Subtype.ext; ext p q; fin_cases p; fin_cases q
      change (coordHermMatrixEquiv 1 1 A₁ 0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
        (coordHermMatrixEquiv (1 + e') 1 AB₁ 0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      simp [A₁, AB₁]
  rw [hEq1, Set.mem_singleton_iff] at hA₀_mem hA₁_mem
  have h0_eq : ab₀.ofLp 0 = 0 := by
    have h := congrArg (fun X ↦ (euclideanSelfAdjointEquiv 1
      (Matrix.hermOneContinuousLinearEquiv X)).ofLp 0) hA₀_mem
    simpa [A₀] using h
  have h1_eq : ab₁.ofLp 0 = 0 := by
    have h := congrArg (fun X ↦ (euclideanSelfAdjointEquiv 1
      (Matrix.hermOneContinuousLinearEquiv X)).ofLp 0) hA₁_mem
    simpa [A₁] using h
  have h1_val : ab₁.ofLp 0 = ab₀.ofLp 0 + δ := by
    simp [ab₁]
  linarith

/-- Exact salience criterion for duals of free spectrahedral shadows: `Matrix.freeDualShadowSet MN`
is the cone family of a free spectrahedral shadow iff `ProperCone.closedShadowCone MN hMN` is
salient. -/
theorem isFreeSpectrahedralShadow_freeDualShadow_iff_salient {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular) :
    (∃ D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)),
      D.IsFreeSpectrahedralShadow ∧
        ∀ s : ℕ,
          (D.cone s : Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
            Matrix.freeDualShadowSet MN s) ↔
      (ProperCone.closedShadowCone MN hMN).IsSalient :=
  OperatorSystemOrder.isFreeSpectrahedralShadow_freeDualShadow_iff_salient MN hMN hRegMN

/-- **Repaired dual-shadow theorem (salient shadow)**: whenever the closed level-1 shadow
`ProperCone.closedShadowCone MN hMN` is salient, `freeDualShadow MN hMN hRegMN hSal` is a free
spectrahedral shadow. -/
theorem freeDual_freeSpectrahedralShadow_of_salient {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (hSal : (ProperCone.closedShadowCone MN hMN).IsSalient) :
    (freeDualShadow MN hMN hRegMN hSal).IsFreeSpectrahedralShadow :=
  isFreeSpectrahedralShadow_freeDualShadow MN hMN hRegMN hSal

/-- **Repaired dual-shadow theorem (operator-system shadow)**: if an abstract operator system `C`
is a free spectrahedral shadow, then its free dual `C.freeDual` is also a free spectrahedral
shadow. -/
theorem freeDual_isFreeSpectrahedralShadow {d : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    (hC : C.IsFreeSpectrahedralShadow) : C.freeDual.IsFreeSpectrahedralShadow :=
  hC.freeDual

/-- Every coordinate free numerical range `freeNumericalRange M hM hReg` is unconditionally a free
spectrahedral shadow. -/
theorem freeNumericalRange_isFreeSpectrahedralShadow {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeNumericalRange M hM hReg).IsFreeSpectrahedralShadow :=
  isFreeSpectrahedralShadow_freeNumericalRange M hM hReg

end Papers.arxiv_2301_11054

end
