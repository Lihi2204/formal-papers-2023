module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam J. Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19525.Basic
public import PaperLib.Analysis.ODE.MassAction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Atmospheric Photochemical Ozone Model and $CQ_3$

Formalizes Section 3.3 (`Atmospheric chemistry`) and Appendix B (`app:chem` and `sec:CQ3_not_H`)
of Liu, Sturm, Bharadwaj, Silva, and Tegmark, *Discovering New Interpretable Conservation Laws as
Sparse Invariants* (`arXiv:2305.19525`).

## Main declarations

- `ozoneNetwork`, `ozoneStoichMatrix`, `ozoneStoichMatrixRing`: the 11-species, 10-reaction
  photochemical ozone production network (`ODE.MassActionNetwork (Fin 11) (Fin 17) (Fin 10) ℝ`)
  matching Eq. (11) and its mass-action ODE system matching Eq. (14), together with forward
  invariance of the nonnegative orthant.
- `c_C`, `c_N`, `H_C`, `H_N`: carbon and nitrogen atom conservation laws
  (`IsStoichiometricFirstIntegral` and exact trajectory invariants), proving
  `stoichiometricRank = 9` and
  `LinearMap.ker (ozoneStoichMatrixRing ℝ)ᵀ.mulVecLin = Submodule.span ℝ {c_C, c_N}`
  (dimension `2`).
- `cq3Weights`, `CQ3`: parameterized third invariant `CQ₃(cH2)` balancing 8 of 10 reactions,
  exact drift `(12 * k 3 + (-6 + cH2) * k 4) * C 3`, exact dynamical conservation when `k 4 ≠ 0`
  and `cH2 = 6 - 12 * k 3 / k 4` despite failing `IsStoichiometricFirstIntegral`, linear
  independence of `{c_C, c_N, cq3Weights cH2}`, and gradient Jacobian rank `3`.
- `ozoneH2ONetwork`, `c_C_12`, `c_N_12`, `c_H_12`, `H_H`, `cq3Weights_12`: the 12-species
  `H₂O`-augmented network (adding `H₂O` production in R6 and R10), proving exact stoichiometric
  conservation of hydrogen `H_H` and linear independence (rank `4`) of
  `{c_C_12, c_N_12, c_H_12, cq3Weights_12 cH2}`.

## Source correspondence

- Section 3.3, Eq. (9) (`poincare_application.tex`, lines 421–439).
- Appendix B, Eqs. (10)–(17) and Section B.3 (`poincare_application.tex`, lines 469–574).
  Note that Eq. (9) prints `2 C_{OH}` relative to the Eq. (16) (`B'`) weight `3 C_{OH}` used here.
-/

public section

namespace Papers.arxiv_2305_19525

open ODE ODE.MassActionNetwork
open scoped InnerProductSpace Matrix

section LinearInvariantBridge

/-- Linear conserved-quantity candidate `H_w(x) = w ⬝ᵥ x` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def linearInvariant {d : ℕ} (w : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  w ⬝ᵥ x.ofLp

theorem linearInvariant_def {d : ℕ} (w : Fin d → ℝ) :
    linearInvariant w = fun x ↦ w ⬝ᵥ x.ofLp := rfl

@[simp]
theorem linearInvariant_apply {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearInvariant w x = w ⬝ᵥ x.ofLp := rfl

theorem hasGradientAt_linearInvariant {d : ℕ} (w : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (linearInvariant w) (WithLp.toLp 2 w) x := by
  have hinner : linearInvariant w =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w)) := by
    ext y
    simp only [linearInvariant_apply, dotProduct, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hasGradientAt_iff_hasFDerivAt, hinner]
  exact ContinuousLinearMap.hasFDerivAt _

theorem gradient_linearInvariant {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (linearInvariant w) x = WithLp.toLp 2 w :=
  (hasGradientAt_linearInvariant w x).gradient

theorem isConservedAt_linearInvariant_iff {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ)
    (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsConservedAt (fun y ↦ WithLp.toLp 2 (F y.ofLp)) (linearInvariant w) x ↔
      w ⬝ᵥ F x.ofLp = 0 := by
  rw [isConservedAt_def, gradient_linearInvariant]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  have hsum : (∑ i : Fin d, F x.ofLp i * w i) = ∑ i : Fin d, w i * F x.ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp only [hsum]

theorem isConservedAlong_linearInvariant_iff {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ)
    (w : Fin d → ℝ) :
    IsConservedAlong (fun y ↦ WithLp.toLp 2 (F y.ofLp)) (linearInvariant w) ↔
      ∀ C : Fin d → ℝ, w ⬝ᵥ F C = 0 := by
  rw [isConservedAlong_def]
  constructor
  · intro h C
    simpa using (isConservedAt_linearInvariant_iff F w (WithLp.toLp 2 C)).mp (h (WithLp.toLp 2 C))
  · intro h x
    exact (isConservedAt_linearInvariant_iff F w x).mpr (h x.ofLp)

theorem gradMatrix_linearInvariant_apply {d M : ℕ} (W : Fin M → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin M) :
    gradMatrix (fun k ↦ linearInvariant (W k)) x i j = W j i := by
  simp [gradMatrix_apply, gradient_linearInvariant]

theorem rank_gradMatrix_linearInvariant {d M : ℕ} (W : Fin M → Fin d → ℝ)
    (hli : LinearIndependent ℝ W) (x : EuclideanSpace ℝ (Fin d)) :
    (gradMatrix (fun k ↦ linearInvariant (W k)) x).rank = M := by
  let A := gradMatrix (fun k ↦ linearInvariant (W k)) x
  have hle : A.rank ≤ M := by simpa using A.rank_le_width
  let cols : Fin M → LinearMap.range A.mulVecLin := fun j ↦
    ⟨W j, ⟨Pi.single j 1, funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, A, gradMatrix_apply, gradient_linearInvariant,
        Pi.single_apply]⟩⟩
  have hcols : LinearIndependent ℝ cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine (Fintype.linearIndependent_iff.mp hli) g ?_
    simpa [cols] using congrArg Subtype.val hg
  have hge : M ≤ A.rank := by
    simpa [A, Matrix.rank] using hcols.fintype_card_le_finrank
  exact le_antisymm hle hge

end LinearInvariantBridge

section ElevenSpeciesModel

/-- Complex matrix `Y ∈ ℕ^{11 × 17}` for the 11-species, 17-complex ozone photochemistry
network. Species order: `(0: O₃, 1: NO, 2: NO₂, 3: HCHO, 4: HO₂, 5: HO₂H, 6: OH, 7: O,
8: HNO₃, 9: CO, 10: H₂)`. -/
@[expose] def ozoneComplexMatrix : Matrix (Fin 11) (Fin 17) ℕ :=
  ![![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 1, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem ozoneComplexMatrix_def : ozoneComplexMatrix =
  ![![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 1, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := rfl

/-- Source complex index map for reactions `R1`–`R10`. -/
@[expose] def ozoneSourceComplex : Fin 10 → Fin 17 :=
  ![0, 2, 4, 5, 5, 8, 10, 11, 13, 15]

/-- Target complex index map for reactions `R1`–`R10`. -/
@[expose] def ozoneTargetComplex : Fin 10 → Fin 17 :=
  ![1, 3, 0, 6, 7, 9, 11, 12, 14, 16]

/-- The 11-species, 10-reaction photochemical ozone network (Appendix B, Eqs. (11)–(14) of
`arXiv:2305.19525`) as a canonical `ODE.MassActionNetwork`. -/
@[expose] def ozoneNetwork (k : Fin 10 → ℝ) :
    ODE.MassActionNetwork (Fin 11) (Fin 17) (Fin 10) ℝ where
  complexMatrix := ozoneComplexMatrix
  sourceComplex := ozoneSourceComplex
  targetComplex := ozoneTargetComplex
  rate := k

@[simp]
theorem ozoneNetwork_complexMatrix (k : Fin 10 → ℝ) :
    (ozoneNetwork k).complexMatrix = ozoneComplexMatrix := rfl

@[simp]
theorem ozoneNetwork_rate (k : Fin 10 → ℝ) :
    (ozoneNetwork k).rate = k := rfl

private lemma ozoneComplexMatrix_injective :
    ∀ u v : Fin 17, (∀ i : Fin 11, ozoneComplexMatrix i u = ozoneComplexMatrix i v) → u = v := by
  decide

theorem ozoneNetwork_hasDistinctComplexes (k : Fin 10 → ℝ) :
    (ozoneNetwork k).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]
  exact ozoneComplexMatrix_injective

private lemma ozone_source_ne_target :
    ∀ j : Fin 10, ozoneSourceComplex j ≠ ozoneTargetComplex j := by
  decide

theorem ozoneNetwork_isLoopless (k : Fin 10 → ℝ) :
    (ozoneNetwork k).IsLoopless := by
  rw [isLoopless_def]
  exact ozone_source_ne_target

/-- Integer stoichiometric matrix `B ∈ ℤ^{11 × 10}` from Eq. (11) of `arXiv:2305.19525`. -/
@[expose] def ozoneStoichMatrix : Matrix (Fin 11) (Fin 10) ℤ :=
  ![![ 0,  1, -1,  0,  0,  0,  0,  0,  0,  0],
    ![ 1,  0, -1,  0,  0,  0, -1,  0,  0,  0],
    ![-1,  0,  1,  0,  0,  0,  1, -1,  0,  0],
    ![ 0,  0,  0, -1, -1, -1,  0,  0,  0,  0],
    ![ 0,  0,  0,  2,  0,  1, -1,  0,  0,  1],
    ![ 0,  0,  0,  0,  0,  0,  0,  0, -1, -1],
    ![ 0,  0,  0,  0,  0, -1,  1, -1,  2, -1],
    ![ 1, -1,  0,  0,  0,  0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
    ![ 0,  0,  0,  1,  1,  1,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  1,  0,  0,  0,  0,  0]]

/-- Stoichiometric matrix `B` cast into an arbitrary ring `S`. -/
@[expose] def ozoneStoichMatrixRing (S : Type*) [Ring S] : Matrix (Fin 11) (Fin 10) S :=
  ozoneStoichMatrix.map (Int.cast : ℤ → S)

@[simp]
theorem ozoneStoichMatrixRing_apply {S : Type*} [Ring S] (i : Fin 11) (j : Fin 10) :
    ozoneStoichMatrixRing S i j = (ozoneStoichMatrix i j : S) := rfl

private lemma ozone_stoich_entries (i : Fin 11) (j : Fin 10) :
    (ozoneComplexMatrix i (ozoneTargetComplex j) : ℤ) -
        (ozoneComplexMatrix i (ozoneSourceComplex j) : ℤ) =
      ozoneStoichMatrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem ozoneNetwork_stoichiometricMatrix_eq (k : Fin 10 → ℝ) :
    (ozoneNetwork k).stoichiometricMatrix = ozoneStoichMatrix := by
  ext i j
  exact ozone_stoich_entries i j

theorem ozoneNetwork_stoichiometricMatrixRing_eq (k : Fin 10 → ℝ) (S : Type*) [Ring S] :
    (ozoneNetwork k).stoichiometricMatrixRing S = ozoneStoichMatrixRing S := by
  rw [stoichiometricMatrixRing_def, ozoneNetwork_stoichiometricMatrix_eq]
  rfl

private lemma prod_univ_eleven {α : Type*} [CommMonoid α] (f : Fin 11 → α) :
    ∏ i : Fin 11, f i =
      f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * (f 8 * (f 9 * f 10))))))))) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private lemma sum_univ_ten {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ j : Fin 10, f j =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma sum_univ_eleven {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) :
    ∑ i : Fin 11, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem ozoneNetwork_massActionFlux_eq (k : Fin 10 → ℝ) (C : Fin 11 → ℝ) :
    (ozoneNetwork k).massActionFlux C =
      ![k 0 * C 2, k 1 * C 7, k 2 * (C 0 * C 1), k 3 * C 3, k 4 * C 3,
        k 5 * (C 3 * C 6), k 6 * (C 1 * C 4), k 7 * (C 2 * C 6),
        k 8 * C 5, k 9 * (C 5 * C 6)] := by
  ext j
  rw [massActionFlux_def, complexMonomial_def, prod_univ_eleven]
  fin_cases j <;>
    simp [ozoneNetwork, ozoneSourceComplex, ozoneComplexMatrix, Matrix.cons_val_zero]

/-- Exact match between `(ozoneNetwork k).massActionDrift C` and Eq. (14)
(`poincare_application.tex`, lines 501–511). -/
theorem ozoneNetwork_massActionDrift_eq (k : Fin 10 → ℝ) (C : Fin 11 → ℝ) :
    (ozoneNetwork k).massActionDrift C =
      ![k 1 * C 7 - k 2 * C 0 * C 1,
        k 0 * C 2 - k 2 * C 0 * C 1 - k 6 * C 1 * C 4,
        -k 0 * C 2 + k 2 * C 0 * C 1 + k 6 * C 1 * C 4 - k 7 * C 2 * C 6,
        -k 3 * C 3 - k 4 * C 3 - k 5 * C 3 * C 6,
        2 * k 3 * C 3 + k 5 * C 3 * C 6 - k 6 * C 1 * C 4 + k 9 * C 5 * C 6,
        -k 8 * C 5 - k 9 * C 5 * C 6,
        -k 5 * C 3 * C 6 + k 6 * C 1 * C 4 - k 7 * C 2 * C 6 +
          2 * k 8 * C 5 - k 9 * C 5 * C 6,
        k 0 * C 2 - k 1 * C 7,
        k 7 * C 2 * C 6,
        k 3 * C 3 + k 4 * C 3 + k 5 * C 3 * C 6,
        k 4 * C 3] := by
  ext i
  rw [massActionDrift_apply, ozoneNetwork_stoichiometricMatrixRing_eq,
    ozoneNetwork_massActionFlux_eq, sum_univ_ten]
  fin_cases i <;>
    simp [ozoneStoichMatrixRing_apply, ozoneStoichMatrix, Matrix.cons_val_zero] <;> ring

/-- Vector field of `ozoneNetwork k` on `EuclideanSpace ℝ (Fin 11)`. -/
@[expose] def ozoneVectorField (k : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 11)) :
    EuclideanSpace ℝ (Fin 11) :=
  WithLp.toLp 2 ((ozoneNetwork k).massActionDrift x.ofLp)

theorem ozoneVectorField_def (k : Fin 10 → ℝ) :
    ozoneVectorField k = fun x ↦ WithLp.toLp 2 ((ozoneNetwork k).massActionDrift x.ofLp) := rfl

@[simp]
theorem ozoneVectorField_apply (k : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 11)) (i : Fin 11) :
    ozoneVectorField k x i = (ozoneNetwork k).massActionDrift x.ofLp i := rfl

/-- Forward invariance of the nonnegative orthant for `ozoneNetwork k` on `[a, ∞)` whenever all
reaction rate constants are nonnegative. -/
theorem ozoneNetwork_nonneg_along_trajectory_on_Ici {k : Fin 10 → ℝ} (hk : ∀ j, 0 ≤ k j)
    {a : ℝ} {C : ℝ → Fin 11 → ℝ} (hC_cont : ContinuousOn C (Set.Ici a))
    (hC_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt C ((ozoneNetwork k).massActionDrift (C t)) t)
    (hCa : ∀ i, 0 ≤ C a i) :
    ∀ t ≥ a, ∀ i, 0 ≤ C t i :=
  (ozoneNetwork k).nonneg_along_trajectory_on_Ici
    ((hasNonnegRates_def _).mpr hk) hC_cont hC_deriv hCa

end ElevenSpeciesModel

section StoichiometricSpaceAndAtoms

/-- Carbon conservation weights `c_C` (`H_C = C_{HCHO} + C_{CO}`). -/
@[expose] def c_C : Fin 11 → ℝ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]

/-- Nitrogen conservation weights `c_N` (`H_N = C_{NO} + C_{NO₂} + C_{HNO₃}`). -/
@[expose] def c_N : Fin 11 → ℝ := ![0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Carbon invariant `H_C` on `EuclideanSpace ℝ (Fin 11)`. -/
@[expose] def H_C : EuclideanSpace ℝ (Fin 11) → ℝ := linearInvariant c_C

/-- Nitrogen invariant `H_N` on `EuclideanSpace ℝ (Fin 11)`. -/
@[expose] def H_N : EuclideanSpace ℝ (Fin 11) → ℝ := linearInvariant c_N

@[simp]
theorem H_C_apply (x : EuclideanSpace ℝ (Fin 11)) : H_C x = x 3 + x 9 := by
  simp [H_C, linearInvariant_apply, c_C, dotProduct, sum_univ_eleven]

@[simp]
theorem H_N_apply (x : EuclideanSpace ℝ (Fin 11)) : H_N x = x 1 + x 2 + x 8 := by
  simp [H_N, linearInvariant_apply, c_N, dotProduct, sum_univ_eleven]
  ring

theorem c_C_isStoichiometricFirstIntegral (k : Fin 10 → ℝ) :
    (ozoneNetwork k).IsStoichiometricFirstIntegral c_C := by
  intro j
  rw [ozoneNetwork_stoichiometricMatrixRing_eq, sum_univ_eleven]
  fin_cases j <;> norm_num [c_C, ozoneStoichMatrixRing_apply, ozoneStoichMatrix]

theorem c_N_isStoichiometricFirstIntegral (k : Fin 10 → ℝ) :
    (ozoneNetwork k).IsStoichiometricFirstIntegral c_N := by
  intro j
  rw [ozoneNetwork_stoichiometricMatrixRing_eq, sum_univ_eleven]
  fin_cases j <;> norm_num [c_N, ozoneStoichMatrixRing_apply, ozoneStoichMatrix]

theorem isConservedAlong_H_C (k : Fin 10 → ℝ) :
    IsConservedAlong (ozoneVectorField k) H_C := by
  rw [H_C, ozoneVectorField_def, isConservedAlong_linearInvariant_iff]
  exact (ozoneNetwork k).dotProduct_massActionDrift_eq_zero
    (c_C_isStoichiometricFirstIntegral k)

theorem isConservedAlong_H_N (k : Fin 10 → ℝ) :
    IsConservedAlong (ozoneVectorField k) H_N := by
  rw [H_N, ozoneVectorField_def, isConservedAlong_linearInvariant_iff]
  exact (ozoneNetwork k).dotProduct_massActionDrift_eq_zero
    (c_N_isStoichiometricFirstIntegral k)

theorem hC_conserved_along_trajectory (k : Fin 10 → ℝ) {a b : ℝ} {C : ℝ → Fin 11 → ℝ}
    (hC_cont : ContinuousOn C (Set.Icc a b))
    (hC_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt C ((ozoneNetwork k).massActionDrift (C t)) t) :
    ∀ t ∈ Set.Icc a b, c_C ⬝ᵥ C t = c_C ⬝ᵥ C a :=
  (ozoneNetwork k).dotProduct_eq_const_of_isStoichiometricFirstIntegral
    (c_C_isStoichiometricFirstIntegral k) hC_cont hC_deriv

theorem hN_conserved_along_trajectory (k : Fin 10 → ℝ) {a b : ℝ} {C : ℝ → Fin 11 → ℝ}
    (hC_cont : ContinuousOn C (Set.Icc a b))
    (hC_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt C ((ozoneNetwork k).massActionDrift (C t)) t) :
    ∀ t ∈ Set.Icc a b, c_N ⬝ᵥ C t = c_N ⬝ᵥ C a :=
  (ozoneNetwork k).dotProduct_eq_const_of_isStoichiometricFirstIntegral
    (c_N_isStoichiometricFirstIntegral k) hC_cont hC_deriv

private lemma ozone_col0_eq_neg_col1_sub_col2 :
    (fun i : Fin 11 ↦ ozoneStoichMatrixRing ℝ i 0) =
      -(fun i : Fin 11 ↦ ozoneStoichMatrixRing ℝ i 1) -
        (fun i : Fin 11 ↦ ozoneStoichMatrixRing ℝ i 2) := by
  ext i
  fin_cases i <;> norm_num [ozoneStoichMatrixRing_apply, ozoneStoichMatrix]

private lemma linearIndependent_ozone_cols_succ :
    LinearIndependent ℝ (fun j : Fin 9 ↦ fun i : Fin 11 ↦ ozoneStoichMatrixRing ℝ i j.succ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrow (i : Fin 11) :
      (∑ j : Fin 9, g j * ozoneStoichMatrixRing ℝ i j.succ) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ozoneStoichMatrixRing_apply] at hrow
  have h7 := hrow 7
  have h0 := hrow 0
  have h10 := hrow 10
  have h8 := hrow 8
  have h1 := hrow 1
  have h5 := hrow 5
  have h6 := hrow 6
  have h3 := hrow 3
  have h4 := hrow 4
  norm_num [ozoneStoichMatrix] at h7 h0 h10 h8 h1 h5 h6 h3 h4
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg3 : g 3 = 0 := by linarith
  have hg6 : g 6 = 0 := by linarith
  have hg5 : g 5 = 0 := by linarith
  have hg7 : g 7 = 0 := by linarith
  have hg8 : g 8 = 0 := by linarith
  have hg4 : g 4 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  intro j
  fin_cases j <;> assumption

theorem ozoneNetwork_stoichiometricRank_eq_nine (k : Fin 10 → ℝ) :
    (ozoneNetwork k).stoichiometricRank ℝ = 9 := by
  rw [stoichiometricRank_def, stoichiometricSubspace_def]
  have heq : (fun j i ↦ (ozoneNetwork k).stoichiometricMatrixRing ℝ i j) =
      fun j i ↦ ozoneStoichMatrixRing ℝ i j := by
    ext j i
    rw [ozoneNetwork_stoichiometricMatrixRing_eq]
  rw [heq]
  let cols : Fin 9 → Fin 11 → ℝ := fun j i ↦ ozoneStoichMatrixRing ℝ i j.succ
  have hspan : Submodule.span ℝ (Set.range fun j i ↦ ozoneStoichMatrixRing ℝ i j) =
      Submodule.span ℝ (Set.range cols) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · dsimp only
        rw [ozone_col0_eq_neg_col1_sub_col2]
        exact Submodule.sub_mem _
          (Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.subset_span ⟨j', rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.succ, rfl⟩
  rw [hspan, finrank_span_eq_card linearIndependent_ozone_cols_succ, Fintype.card_fin]

theorem rank_ozoneStoichMatrixRing_eq_nine :
    (ozoneStoichMatrixRing ℝ).rank = 9 := by
  have h := ozoneNetwork_stoichiometricRank_eq_nine 0
  rw [stoichiometricRank_def, stoichiometricSubspace_eq_range_mulVecLin,
    ozoneNetwork_stoichiometricMatrixRing_eq 0 ℝ] at h
  exact h

theorem linearIndependent_c_C_c_N : LinearIndependent ℝ ![c_C, c_N] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h3 : (∑ i : Fin 2, g i * (![c_C, c_N] i) 3) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg 3
  have h1 : (∑ i : Fin 2, g i * (![c_C, c_N] i) 1) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg 1
  simp [Fin.sum_univ_two, c_C, c_N] at h3 h1
  intro i
  fin_cases i <;> assumption

theorem ker_transpose_ozoneStoichMatrixRing_eq_span :
    LinearMap.ker (ozoneStoichMatrixRing ℝ)ᵀ.mulVecLin = Submodule.span ℝ {c_C, c_N} := by
  refine le_antisymm ?_ ?_
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hcol (j : Fin 10) : (∑ i : Fin 11, v i * ozoneStoichMatrixRing ℝ i j) = 0 := by
      have hj := congrFun hv j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
      simpa only [mul_comm] using hj
    have h1 := hcol 1
    have h2 := hcol 2
    have h3 := hcol 3
    have h4 := hcol 4
    have h5 := hcol 5
    have h6 := hcol 6
    have h7 := hcol 7
    have h8 := hcol 8
    have h9 := hcol 9
    rw [sum_univ_eleven] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [ozoneStoichMatrixRing_apply] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    norm_num [ozoneStoichMatrix] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hv_eq : v = v 9 • c_C + v 1 • c_N := by
      ext i
      fin_cases i <;>
        simp [Pi.add_apply, smul_eq_mul, c_C, c_N, Matrix.cons_val_zero] <;>
        linarith
    rw [hv_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← ozoneNetwork_stoichiometricMatrixRing_eq 0 ℝ,
        ← isStoichiometricFirstIntegral_iff_transpose_mulVec]
      exact c_C_isStoichiometricFirstIntegral 0
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← ozoneNetwork_stoichiometricMatrixRing_eq 0 ℝ,
        ← isStoichiometricFirstIntegral_iff_transpose_mulVec]
      exact c_N_isStoichiometricFirstIntegral 0

theorem finrank_ker_transpose_ozoneStoichMatrixRing :
    Module.finrank ℝ (LinearMap.ker (ozoneStoichMatrixRing ℝ)ᵀ.mulVecLin) = 2 := by
  rw [ker_transpose_ozoneStoichMatrixRing_eq_span]
  have hrange : ({c_C, c_N} : Set (Fin 11 → ℝ)) = Set.range ![c_C, c_N] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hrange, finrank_span_eq_card linearIndependent_c_C_c_N, Fintype.card_fin]

end StoichiometricSpaceAndAtoms

section CQ3Analysis

/-- Parameterized weights for the third conserved quantity `CQ₃(cH2)` from `B'` in Eq. (16) of
`arXiv:2305.19525` (`cH2 = -2` in snapped `B'`, `cH2 ≈ -2.213115` in numerical SID). -/
@[expose] def cq3Weights (cH2 : ℝ) : Fin 11 → ℝ :=
  ![6, -5, 1, 3, 9, 6, 3, 6, 4, -3, cH2]

theorem cq3Weights_def (cH2 : ℝ) :
    cq3Weights cH2 = ![6, -5, 1, 3, 9, 6, 3, 6, 4, -3, cH2] := rfl

/-- Scalar `CQ₃(cH2)` functional on `EuclideanSpace ℝ (Fin 11)`. -/
@[expose] def CQ3 (cH2 : ℝ) : EuclideanSpace ℝ (Fin 11) → ℝ :=
  linearInvariant (cq3Weights cH2)

theorem cq3Weights_vecMul_ozoneStoichMatrixRing (cH2 : ℝ) :
    cq3Weights cH2 ᵥ* ozoneStoichMatrixRing ℝ = ![0, 0, 0, 12, -6 + cH2, 0, 0, 0, 0, 0] := by
  ext j
  simp only [Matrix.vecMul, dotProduct, sum_univ_eleven, ozoneStoichMatrixRing_apply]
  fin_cases j <;> norm_num [cq3Weights, ozoneStoichMatrix]; ring

/-- **8-of-10 reaction balance**: `cq3Weights cH2` annihilates all reactions except `R4` (`j = 3`)
and `R5` (`j = 4`) for every value of `cH2`. -/
theorem cq3Weights_reaction_balance (cH2 : ℝ) {j : Fin 10} (hj3 : j ≠ 3) (hj4 : j ≠ 4) :
    cq3Weights cH2 ⬝ᵥ (fun i ↦ ozoneStoichMatrixRing ℝ i j) = 0 := by
  have hj := congrFun (cq3Weights_vecMul_ozoneStoichMatrixRing cH2) j
  fin_cases j <;> simp_all [Matrix.vecMul, dotProduct]

theorem cq3Weights_dot_R4 (cH2 : ℝ) :
    cq3Weights cH2 ⬝ᵥ (fun i ↦ ozoneStoichMatrixRing ℝ i 3) = 12 := by
  have hj := congrFun (cq3Weights_vecMul_ozoneStoichMatrixRing cH2) 3
  simpa [Matrix.vecMul, dotProduct] using hj

theorem cq3Weights_dot_R5 (cH2 : ℝ) :
    cq3Weights cH2 ⬝ᵥ (fun i ↦ ozoneStoichMatrixRing ℝ i 4) = -6 + cH2 := by
  have hj := congrFun (cq3Weights_vecMul_ozoneStoichMatrixRing cH2) 4
  simpa [Matrix.vecMul, dotProduct] using hj

theorem cq3Weights_snapped_dot_R5 :
    cq3Weights (-2) ⬝ᵥ (fun i ↦ ozoneStoichMatrixRing ℝ i 4) = -8 := by
  rw [cq3Weights_dot_R5]
  norm_num

/-- Exact drift identity: because `R4` and `R5` share reactant `HCHO` (`C 3`), the drift of
`CQ₃(cH2)` reduces to `(12 * k 3 + (-6 + cH2) * k 4) * C 3`. -/
theorem cq3Weights_dotProduct_massActionDrift (k : Fin 10 → ℝ) (cH2 : ℝ) (C : Fin 11 → ℝ) :
    cq3Weights cH2 ⬝ᵥ (ozoneNetwork k).massActionDrift C =
      (12 * k 3 + (-6 + cH2) * k 4) * C 3 := by
  rw [massActionDrift_eq_mulVec, ozoneNetwork_stoichiometricMatrixRing_eq,
    Matrix.dotProduct_mulVec, cq3Weights_vecMul_ozoneStoichMatrixRing,
    ozoneNetwork_massActionFlux_eq, dotProduct, sum_univ_ten]
  simp [Matrix.cons_val_zero]
  ring

/-- `cq3Weights cH2` is never a stoichiometric first integral of `ozoneNetwork k` (because `R4`
always has nonzero balance `12`). -/
theorem not_isStoichiometricFirstIntegral_cq3Weights (k : Fin 10 → ℝ) (cH2 : ℝ) :
    ¬ (ozoneNetwork k).IsStoichiometricFirstIntegral (cq3Weights cH2) := by
  intro h
  have h3 := h 3
  rw [ozoneNetwork_stoichiometricMatrixRing_eq] at h3
  have h12 := cq3Weights_dot_R4 cH2
  simp only [dotProduct] at h12
  linarith

/-- **Exact non-stoichiometric conservation**: whenever `k 4 ≠ 0` and `cH2 = 6 - 12 * k 3 / k 4`,
`CQ₃(cH2)` is an exact conserved quantity of the 11-species ODE, even though `cq3Weights cH2` does
not belong to `ker Bᵀ` (is not a stoichiometric first integral). -/
theorem cq3Weights_exact_conservation_of_rate_ratio {k : Fin 10 → ℝ} (hk4 : k 4 ≠ 0)
    {cH2 : ℝ} (hc : cH2 = 6 - 12 * k 3 / k 4) :
    IsConservedAlong (ozoneVectorField k) (CQ3 cH2) ∧
      ¬ (ozoneNetwork k).IsStoichiometricFirstIntegral (cq3Weights cH2) := by
  refine ⟨?_, not_isStoichiometricFirstIntegral_cq3Weights k cH2⟩
  rw [CQ3, ozoneVectorField_def, isConservedAlong_linearInvariant_iff]
  intro C
  rw [cq3Weights_dotProduct_massActionDrift, hc]
  have hzero : 12 * k 3 + (-6 + (6 - 12 * k 3 / k 4)) * k 4 = 0 := by
    field_simp [hk4]
    ring
  rw [hzero, zero_mul]

theorem cq3Weights_conserved_along_trajectory_of_rate_ratio {k : Fin 10 → ℝ} (hk4 : k 4 ≠ 0)
    {cH2 : ℝ} (hc : cH2 = 6 - 12 * k 3 / k 4) {a b : ℝ} {C : ℝ → Fin 11 → ℝ}
    (hC_cont : ContinuousOn C (Set.Icc a b))
    (hC_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt C ((ozoneNetwork k).massActionDrift (C t)) t) :
    ∀ t ∈ Set.Icc a b, cq3Weights cH2 ⬝ᵥ C t = cq3Weights cH2 ⬝ᵥ C a := by
  let g : ℝ → ℝ := fun u ↦ cq3Weights cH2 ⬝ᵥ C u
  have hcoord (i : Fin 11) : ContinuousOn (fun u ↦ C u i) (Set.Icc a b) :=
    (continuous_apply i).comp_continuousOn hC_cont
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    change ContinuousOn (fun u ↦ ∑ i : Fin 11, cq3Weights cH2 i * C u i) (Set.Icc a b)
    fun_prop
  have hdrift0 (y : Fin 11 → ℝ) : cq3Weights cH2 ⬝ᵥ (ozoneNetwork k).massActionDrift y = 0 := by
    rw [cq3Weights_dotProduct_massActionDrift, hc]
    have hzero : 12 * k 3 + (-6 + (6 - 12 * k 3 / k 4)) * k 4 = 0 := by
      field_simp [hk4]
      ring
    rw [hzero, zero_mul]
  have hg_deriv : ∀ t ∈ interior (Set.Icc a b),
      HasDerivWithinAt g 0 (interior (Set.Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt g (cq3Weights cH2 ⬝ᵥ (ozoneNetwork k).massActionDrift (C t)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp (hC_deriv t ht) i).const_mul _
    rw [hdrift0] at hd
    exact hd.hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hg_deriv
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_deriv
    (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- Mid-day Southern California table rate constants (`T = 298 K`, `P = 1 atm`) from Appendix B
(`poincare_application.tex`, line 522). -/
@[expose] def socalRates : Fin 10 → ℝ :=
  ![0.5, 22.179, 26.937, 0.015, 0.022, 13844.97, 12652.43, 15454.98, 0.0003, 2492.71]

theorem socalRates_hasPosRates : (ozoneNetwork socalRates).HasPosRates := by
  intro j
  fin_cases j <;> norm_num [socalRates]

/-- Residual drift bound for the paper's `cH2 = -2.213115` (`CQ₃`) under the Appendix B table
rates (`k₄ = 0.015, k₅ = 0.022`). -/
theorem cq3Weights_socal_approx_drift (C : Fin 11 → ℝ) :
    |cq3Weights (-2.213115) ⬝ᵥ (ozoneNetwork socalRates).massActionDrift C| ≤
      (0.0007 : ℝ) * |C 3| := by
  rw [cq3Weights_dotProduct_massActionDrift, abs_mul]
  have hk3 : socalRates 3 = 0.015 := rfl
  have hk4 : socalRates 4 = 0.022 := rfl
  rw [hk3, hk4]
  have hcoef : |12 * (0.015 : ℝ) + (-6 + -2.213115) * 0.022| ≤ 0.0007 := by norm_num
  exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

theorem linearIndependent_c_C_c_N_cq3Weights (cH2 : ℝ) :
    LinearIndependent ℝ ![c_C, c_N, cq3Weights cH2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : (∑ i : Fin 3, g i * (![c_C, c_N, cq3Weights cH2] i) 0) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg 0
  have h9 : (∑ i : Fin 3, g i * (![c_C, c_N, cq3Weights cH2] i) 9) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg 9
  have h1 : (∑ i : Fin 3, g i * (![c_C, c_N, cq3Weights cH2] i) 1) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg 1
  simp [Fin.sum_univ_three, c_C, c_N, cq3Weights] at h0 h9 h1
  have hg2 : g 2 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

theorem rank_gradMatrix_c_C_c_N_cq3Weights (cH2 : ℝ) (x : EuclideanSpace ℝ (Fin 11)) :
    (gradMatrix ![H_C, H_N, CQ3 cH2] x).rank = 3 := by
  have heq : (![H_C, H_N, CQ3 cH2] : Fin 3 → EuclideanSpace ℝ (Fin 11) → ℝ) =
      fun k ↦ linearInvariant (![c_C, c_N, cq3Weights cH2] k) := by
    ext k y
    fin_cases k <;> rfl
  rw [heq]
  exact rank_gradMatrix_linearInvariant _ (linearIndependent_c_C_c_N_cq3Weights cH2) x

end CQ3Analysis

section H2OAugmentedModel

/-- Complex matrix `Y ∈ ℕ^{12 × 17}` for the 12-species `H₂O`-augmented model (Section B.3 of
`arXiv:2305.19525`), adding `H₂O` (index `11`) produced in `R6` (complex `9`) and `R10`
(complex `16`). -/
@[expose] def ozoneH2OComplexMatrix : Matrix (Fin 12) (Fin 17) ℕ :=
  Matrix.of fun i j ↦
    if h : i.1 < 11 then ozoneComplexMatrix ⟨i.1, h⟩ j
    else (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 17 → ℕ) j

@[simp]
theorem ozoneH2OComplexMatrix_castSucc (i : Fin 11) (j : Fin 17) :
    ozoneH2OComplexMatrix i.castSucc j = ozoneComplexMatrix i j := by
  simp [ozoneH2OComplexMatrix, i.isLt]

@[simp]
theorem ozoneH2OComplexMatrix_eleven (j : Fin 17) :
    ozoneH2OComplexMatrix 11 j =
      (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 17 → ℕ) j := by
  simp [ozoneH2OComplexMatrix]

/-- The 12-species `H₂O`-augmented photochemical ozone network (Section B.3). -/
@[expose] def ozoneH2ONetwork (k : Fin 10 → ℝ) :
    ODE.MassActionNetwork (Fin 12) (Fin 17) (Fin 10) ℝ where
  complexMatrix := ozoneH2OComplexMatrix
  sourceComplex := ozoneSourceComplex
  targetComplex := ozoneTargetComplex
  rate := k

theorem ozoneH2ONetwork_hasDistinctComplexes (k : Fin 10 → ℝ) :
    (ozoneH2ONetwork k).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]
  intro u v huv
  exact ozoneComplexMatrix_injective u v fun i ↦ by
    simpa [ozoneH2ONetwork] using huv i.castSucc

theorem ozoneH2ONetwork_isLoopless (k : Fin 10 → ℝ) :
    (ozoneH2ONetwork k).IsLoopless :=
  ozoneNetwork_isLoopless k

/-- Integer stoichiometric matrix `B_{12} ∈ ℤ^{12 × 10}` of the `H₂O`-augmented model. -/
@[expose] def ozoneH2OStoichMatrix : Matrix (Fin 12) (Fin 10) ℤ :=
  Matrix.of fun i j ↦
    if h : i.1 < 11 then ozoneStoichMatrix ⟨i.1, h⟩ j
    else (![0, 0, 0, 0, 0, 1, 0, 0, 0, 1] : Fin 10 → ℤ) j

@[simp]
theorem ozoneH2OStoichMatrix_castSucc (i : Fin 11) (j : Fin 10) :
    ozoneH2OStoichMatrix i.castSucc j = ozoneStoichMatrix i j := by
  simp [ozoneH2OStoichMatrix, i.isLt]

@[simp]
theorem ozoneH2OStoichMatrix_eleven (j : Fin 10) :
    ozoneH2OStoichMatrix 11 j = (![0, 0, 0, 0, 0, 1, 0, 0, 0, 1] : Fin 10 → ℤ) j := by
  simp [ozoneH2OStoichMatrix]

/-- Stoichiometric matrix `B_{12}` cast into an arbitrary ring `S`. -/
@[expose] def ozoneH2OStoichMatrixRing (S : Type*) [Ring S] : Matrix (Fin 12) (Fin 10) S :=
  ozoneH2OStoichMatrix.map (Int.cast : ℤ → S)

@[simp]
theorem ozoneH2OStoichMatrixRing_apply {S : Type*} [Ring S] (i : Fin 12) (j : Fin 10) :
    ozoneH2OStoichMatrixRing S i j = (ozoneH2OStoichMatrix i j : S) := rfl

private lemma ozoneH2O_stoich_last (j : Fin 10) :
    ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 17 → ℕ)
        (ozoneTargetComplex j) : ℤ) -
      ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] : Fin 17 → ℕ)
        (ozoneSourceComplex j) : ℤ) =
      (![0, 0, 0, 0, 0, 1, 0, 0, 0, 1] : Fin 10 → ℤ) j := by
  fin_cases j <;> rfl

theorem ozoneH2ONetwork_stoichiometricMatrix_eq (k : Fin 10 → ℝ) :
    (ozoneH2ONetwork k).stoichiometricMatrix = ozoneH2OStoichMatrix := by
  ext i j
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · simp [stoichiometricMatrix_apply, ozoneH2ONetwork, ozone_stoich_entries i' j]
  · change (ozoneH2OComplexMatrix 11 (ozoneTargetComplex j) : ℤ) -
        (ozoneH2OComplexMatrix 11 (ozoneSourceComplex j) : ℤ) = ozoneH2OStoichMatrix 11 j
    simp [ozoneH2O_stoich_last j]

theorem ozoneH2ONetwork_stoichiometricMatrixRing_eq (k : Fin 10 → ℝ) (S : Type*) [Ring S] :
    (ozoneH2ONetwork k).stoichiometricMatrixRing S = ozoneH2OStoichMatrixRing S := by
  rw [stoichiometricMatrixRing_def, ozoneH2ONetwork_stoichiometricMatrix_eq]
  rfl

private lemma sum_univ_twelve {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ i : Fin 12, f i = (∑ i : Fin 11, f i.castSucc) + f 11 :=
  Fin.sum_univ_castSucc f

private lemma prod_univ_twelve {α : Type*} [CommMonoid α] (f : Fin 12 → α) :
    ∏ i : Fin 12, f i = (∏ i : Fin 11, f i.castSucc) * f 11 :=
  Fin.prod_univ_castSucc f

theorem ozoneH2ONetwork_massActionFlux_eq (k : Fin 10 → ℝ) (C : Fin 12 → ℝ) :
    (ozoneH2ONetwork k).massActionFlux C =
      (ozoneNetwork k).massActionFlux (fun i ↦ C i.castSucc) := by
  ext j
  rw [massActionFlux_def, massActionFlux_def, complexMonomial_def, complexMonomial_def,
    prod_univ_twelve]
  have h11 : (ozoneH2ONetwork k).complexMatrix 11 ((ozoneH2ONetwork k).sourceComplex j) = 0 := by
    change ozoneH2OComplexMatrix 11 (ozoneSourceComplex j) = 0
    rw [ozoneH2OComplexMatrix_eleven]
    fin_cases j <;> simp [ozoneSourceComplex, Matrix.cons_val_zero]
  have hcast (i : Fin 11) :
      (ozoneH2ONetwork k).complexMatrix i.castSucc ((ozoneH2ONetwork k).sourceComplex j) =
        (ozoneNetwork k).complexMatrix i ((ozoneNetwork k).sourceComplex j) := by
    simp [ozoneH2ONetwork, ozoneNetwork]
  simp_rw [hcast, h11, pow_zero, mul_one]
  rfl

/-- Every original species `i : Fin 11` has identical drift in `ozoneH2ONetwork` and
`ozoneNetwork`, while `H₂O` (`i = 11`) accumulates `k 5 * C 3 * C 6 + k 9 * C 5 * C 6`. -/
theorem ozoneH2ONetwork_massActionDrift_eq (k : Fin 10 → ℝ) (C : Fin 12 → ℝ) :
    (∀ i : Fin 11, (ozoneH2ONetwork k).massActionDrift C i.castSucc =
        (ozoneNetwork k).massActionDrift (fun j ↦ C j.castSucc) i) ∧
      (ozoneH2ONetwork k).massActionDrift C 11 = k 5 * C 3 * C 6 + k 9 * C 5 * C 6 := by
  constructor
  · intro i
    simp only [massActionDrift_apply, ozoneH2ONetwork_stoichiometricMatrixRing_eq,
      ozoneNetwork_stoichiometricMatrixRing_eq, ozoneH2ONetwork_massActionFlux_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ozoneH2OStoichMatrixRing_apply]
  · rw [massActionDrift_apply, ozoneH2ONetwork_stoichiometricMatrixRing_eq,
      ozoneH2ONetwork_massActionFlux_eq, ozoneNetwork_massActionFlux_eq, sum_univ_ten]
    simp [ozoneH2OStoichMatrixRing_apply, Matrix.cons_val_zero]
    ring

/-- Vector field of `ozoneH2ONetwork k` on `EuclideanSpace ℝ (Fin 12)`. -/
@[expose] def ozoneH2OVectorField (k : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 12)) :
    EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 ((ozoneH2ONetwork k).massActionDrift x.ofLp)

theorem ozoneH2OVectorField_def (k : Fin 10 → ℝ) :
    ozoneH2OVectorField k =
      fun x ↦ WithLp.toLp 2 ((ozoneH2ONetwork k).massActionDrift x.ofLp) := rfl

theorem ozoneH2ONetwork_nonneg_along_trajectory_on_Ici {k : Fin 10 → ℝ} (hk : ∀ j, 0 ≤ k j)
    {a : ℝ} {C : ℝ → Fin 12 → ℝ} (hC_cont : ContinuousOn C (Set.Ici a))
    (hC_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt C ((ozoneH2ONetwork k).massActionDrift (C t)) t)
    (hCa : ∀ i, 0 ≤ C a i) :
    ∀ t ≥ a, ∀ i, 0 ≤ C t i :=
  (ozoneH2ONetwork k).nonneg_along_trajectory_on_Ici
    ((hasNonnegRates_def _).mpr hk) hC_cont hC_deriv hCa

/-- Carbon conservation weights extended by `0` on `H₂O`. -/
@[expose] def c_C_12 : Fin 12 → ℝ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Nitrogen conservation weights extended by `0` on `H₂O`. -/
@[expose] def c_N_12 : Fin 12 → ℝ := ![0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Hydrogen atom count weights `c_H_12` from Eq. (17) of `arXiv:2305.19525`. -/
@[expose] def c_H_12 : Fin 12 → ℝ := ![0, 0, 0, 2, 1, 2, 1, 0, 1, 0, 2, 2]

/-- `CQ₃(cH2)` weights extended by `0` on `H₂O`. -/
@[expose] def cq3Weights_12 (cH2 : ℝ) : Fin 12 → ℝ :=
  ![6, -5, 1, 3, 9, 6, 3, 6, 4, -3, cH2, 0]

/-- Carbon invariant `H_C` on `EuclideanSpace ℝ (Fin 12)`. -/
@[expose] def H_C_12 : EuclideanSpace ℝ (Fin 12) → ℝ := linearInvariant c_C_12

/-- Nitrogen invariant `H_N` on `EuclideanSpace ℝ (Fin 12)`. -/
@[expose] def H_N_12 : EuclideanSpace ℝ (Fin 12) → ℝ := linearInvariant c_N_12

/-- Exact hydrogen atom count `H_H` from Eq. (17) on `EuclideanSpace ℝ (Fin 12)`. -/
@[expose] def H_H : EuclideanSpace ℝ (Fin 12) → ℝ := linearInvariant c_H_12

/-- Extended `CQ₃(cH2)` invariant on `EuclideanSpace ℝ (Fin 12)`. -/
@[expose] def CQ3_12 (cH2 : ℝ) : EuclideanSpace ℝ (Fin 12) → ℝ :=
  linearInvariant (cq3Weights_12 cH2)

@[simp]
theorem H_H_apply (x : EuclideanSpace ℝ (Fin 12)) :
    H_H x = 2 * x 3 + x 4 + 2 * x 5 + x 6 + x 8 + 2 * x 10 + 2 * x 11 := by
  simp [H_H, linearInvariant_apply, c_H_12, dotProduct, sum_univ_twelve, sum_univ_eleven]
  ring

theorem c_C_12_isStoichiometricFirstIntegral (k : Fin 10 → ℝ) :
    (ozoneH2ONetwork k).IsStoichiometricFirstIntegral c_C_12 := by
  intro j
  rw [ozoneH2ONetwork_stoichiometricMatrixRing_eq, sum_univ_twelve, sum_univ_eleven]
  fin_cases j <;>
    norm_num [c_C_12, ozoneH2OStoichMatrixRing_apply, ozoneH2OStoichMatrix, ozoneStoichMatrix]

theorem c_N_12_isStoichiometricFirstIntegral (k : Fin 10 → ℝ) :
    (ozoneH2ONetwork k).IsStoichiometricFirstIntegral c_N_12 := by
  intro j
  rw [ozoneH2ONetwork_stoichiometricMatrixRing_eq, sum_univ_twelve, sum_univ_eleven]
  fin_cases j <;>
    norm_num [c_N_12, ozoneH2OStoichMatrixRing_apply, ozoneH2OStoichMatrix, ozoneStoichMatrix]

/-- Hydrogen atom conservation `H_H` is an exact stoichiometric first integral of the
`H₂O`-augmented 12-species network. -/
theorem c_H_12_isStoichiometricFirstIntegral (k : Fin 10 → ℝ) :
    (ozoneH2ONetwork k).IsStoichiometricFirstIntegral c_H_12 := by
  intro j
  rw [ozoneH2ONetwork_stoichiometricMatrixRing_eq, sum_univ_twelve, sum_univ_eleven]
  fin_cases j <;>
    norm_num [c_H_12, ozoneH2OStoichMatrixRing_apply, ozoneH2OStoichMatrix, ozoneStoichMatrix]

theorem hH_conserved_along_trajectory (k : Fin 10 → ℝ) {a b : ℝ} {C : ℝ → Fin 12 → ℝ}
    (hC_cont : ContinuousOn C (Set.Icc a b))
    (hC_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt C ((ozoneH2ONetwork k).massActionDrift (C t)) t) :
    ∀ t ∈ Set.Icc a b, c_H_12 ⬝ᵥ C t = c_H_12 ⬝ᵥ C a :=
  (ozoneH2ONetwork k).dotProduct_eq_const_of_isStoichiometricFirstIntegral
    (c_H_12_isStoichiometricFirstIntegral k) hC_cont hC_deriv

theorem ozoneH2ONetwork_stoichiometricRank_eq_nine (k : Fin 10 → ℝ) :
    (ozoneH2ONetwork k).stoichiometricRank ℝ = 9 := by
  rw [stoichiometricRank_def, stoichiometricSubspace_def]
  have heq : (fun j i ↦ (ozoneH2ONetwork k).stoichiometricMatrixRing ℝ i j) =
      fun j i ↦ ozoneH2OStoichMatrixRing ℝ i j := by
    ext j i
    rw [ozoneH2ONetwork_stoichiometricMatrixRing_eq]
  rw [heq]
  let cols : Fin 9 → Fin 12 → ℝ := fun j i ↦ ozoneH2OStoichMatrixRing ℝ i j.succ
  have hcol0 : (fun i : Fin 12 ↦ ozoneH2OStoichMatrixRing ℝ i 0) =
      -(fun i : Fin 12 ↦ ozoneH2OStoichMatrixRing ℝ i 1) -
        (fun i : Fin 12 ↦ ozoneH2OStoichMatrixRing ℝ i 2) := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · have hi := congrFun ozone_col0_eq_neg_col1_sub_col2 i'
      simpa [ozoneH2OStoichMatrixRing_apply] using hi
    · change ozoneH2OStoichMatrixRing ℝ 11 0 =
          -ozoneH2OStoichMatrixRing ℝ 11 1 - ozoneH2OStoichMatrixRing ℝ 11 2
      simp [ozoneH2OStoichMatrixRing_apply]
  have hspan : Submodule.span ℝ (Set.range fun j i ↦ ozoneH2OStoichMatrixRing ℝ i j) =
      Submodule.span ℝ (Set.range cols) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · dsimp only
        rw [hcol0]
        exact Submodule.sub_mem _
          (Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.subset_span ⟨j', rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.succ, rfl⟩
  have hli : LinearIndependent ℝ cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine (Fintype.linearIndependent_iff.mp linearIndependent_ozone_cols_succ) g ?_
    ext i
    have hi := congrFun hg i.castSucc
    simpa [cols, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ozoneH2OStoichMatrixRing_apply] using hi
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

theorem linearIndependent_c_C_c_N_c_H_12 :
    LinearIndependent ℝ ![c_C_12, c_N_12, c_H_12] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrow (i : Fin 12) :
      (∑ k : Fin 3, g k * (![c_C_12, c_N_12, c_H_12] k) i) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg i
  have h9 := hrow 9
  have h1 := hrow 1
  have h11 := hrow 11
  simp [Fin.sum_univ_three, c_C_12, c_N_12, c_H_12] at h9 h1 h11
  intro i
  fin_cases i <;> assumption

theorem ker_transpose_ozoneH2OStoichMatrixRing_eq_span :
    LinearMap.ker (ozoneH2OStoichMatrixRing ℝ)ᵀ.mulVecLin =
      Submodule.span ℝ {c_C_12, c_N_12, c_H_12} := by
  refine le_antisymm ?_ ?_
  · intro v hv
    let w : Fin 12 → ℝ := v - (v 11 / 2) • c_H_12
    have hH : c_H_12 ∈ LinearMap.ker (ozoneH2OStoichMatrixRing ℝ)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← ozoneH2ONetwork_stoichiometricMatrixRing_eq 0 ℝ,
        ← isStoichiometricFirstIntegral_iff_transpose_mulVec]
      exact c_H_12_isStoichiometricFirstIntegral 0
    have hw_ker : w ∈ LinearMap.ker (ozoneH2OStoichMatrixRing ℝ)ᵀ.mulVecLin :=
      Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hH)
    have hw11 : w 11 = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      norm_num [c_H_12]
    have hw_cast_ker : (fun i : Fin 11 ↦ w i.castSucc) ∈
        LinearMap.ker (ozoneStoichMatrixRing ℝ)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_ker ⊢
      ext j
      have hj := congrFun hw_ker j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        sum_univ_twelve] at hj ⊢
      have hwlast : ozoneH2OStoichMatrixRing ℝ 11 j * w 11 = 0 := by rw [hw11, mul_zero]
      rw [hwlast, add_zero] at hj
      simpa [ozoneH2OStoichMatrixRing_apply] using hj
    rw [ker_transpose_ozoneStoichMatrixRing_eq_span] at hw_cast_ker
    have hcast_eq : (fun i : Fin 11 ↦ w i.castSucc) = w 9 • c_C + w 1 • c_N := by
      rcases Submodule.mem_span_pair.mp hw_cast_ker with ⟨a, b, hab⟩
      have ha : a = w 9 := by simpa [c_C, c_N] using congrFun hab 9
      have hb : b = w 1 := by simpa [c_C, c_N] using congrFun hab 1
      rw [← hab, ha, hb]
    have hw_eq : w = w 9 • c_C_12 + w 1 • c_N_12 := by
      ext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · have hi := congrFun hcast_eq i'
        have hcC : c_C_12 i'.castSucc = c_C i' := by fin_cases i' <;> rfl
        have hcN : c_N_12 i'.castSucc = c_N i' := by fin_cases i' <;> rfl
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcC, hcN] using hi
      · change w 11 = w 9 * c_C_12 11 + w 1 * c_N_12 11
        simp [hw11, c_C_12, c_N_12]
    have hv_eq : v = w 9 • c_C_12 + w 1 • c_N_12 + (v 11 / 2) • c_H_12 := by
      dsimp [w] at hw_eq ⊢
      rw [← hw_eq]
      abel
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← ozoneH2ONetwork_stoichiometricMatrixRing_eq 0 ℝ,
        ← isStoichiometricFirstIntegral_iff_transpose_mulVec]
      exact c_C_12_isStoichiometricFirstIntegral 0
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← ozoneH2ONetwork_stoichiometricMatrixRing_eq 0 ℝ,
        ← isStoichiometricFirstIntegral_iff_transpose_mulVec]
      exact c_N_12_isStoichiometricFirstIntegral 0
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← ozoneH2ONetwork_stoichiometricMatrixRing_eq 0 ℝ,
        ← isStoichiometricFirstIntegral_iff_transpose_mulVec]
      exact c_H_12_isStoichiometricFirstIntegral 0

theorem finrank_ker_transpose_ozoneH2OStoichMatrixRing :
    Module.finrank ℝ (LinearMap.ker (ozoneH2OStoichMatrixRing ℝ)ᵀ.mulVecLin) = 3 := by
  rw [ker_transpose_ozoneH2OStoichMatrixRing_eq_span]
  have hrange : ({c_C_12, c_N_12, c_H_12} : Set (Fin 12 → ℝ)) =
      Set.range ![c_C_12, c_N_12, c_H_12] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
  rw [hrange, finrank_span_eq_card linearIndependent_c_C_c_N_c_H_12, Fintype.card_fin]

theorem cq3Weights_12_dotProduct_massActionDrift (k : Fin 10 → ℝ) (cH2 : ℝ) (C : Fin 12 → ℝ) :
    cq3Weights_12 cH2 ⬝ᵥ (ozoneH2ONetwork k).massActionDrift C =
      (12 * k 3 + (-6 + cH2) * k 4) * C 3 := by
  have h11 : cq3Weights_12 cH2 ⬝ᵥ (ozoneH2ONetwork k).massActionDrift C =
      cq3Weights cH2 ⬝ᵥ (ozoneNetwork k).massActionDrift (fun i ↦ C i.castSucc) := by
    simp only [dotProduct, sum_univ_twelve]
    have hlast : cq3Weights_12 cH2 11 = 0 := rfl
    rw [hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(ozoneH2ONetwork_massActionDrift_eq k C).1 i]
    have hcast : cq3Weights_12 cH2 i.castSucc = cq3Weights cH2 i := by
      fin_cases i <;> rfl
    rw [hcast]
  rw [h11, cq3Weights_dotProduct_massActionDrift]
  rfl

theorem not_isStoichiometricFirstIntegral_cq3Weights_12 (k : Fin 10 → ℝ) (cH2 : ℝ) :
    ¬ (ozoneH2ONetwork k).IsStoichiometricFirstIntegral (cq3Weights_12 cH2) := by
  intro h
  have h3 := h 3
  rw [ozoneH2ONetwork_stoichiometricMatrixRing_eq, sum_univ_twelve, sum_univ_eleven] at h3
  norm_num [cq3Weights_12, ozoneH2OStoichMatrixRing_apply, ozoneH2OStoichMatrix,
    ozoneStoichMatrix] at h3

theorem cq3Weights_12_exact_conservation_of_rate_ratio {k : Fin 10 → ℝ} (hk4 : k 4 ≠ 0)
    {cH2 : ℝ} (hc : cH2 = 6 - 12 * k 3 / k 4) :
    IsConservedAlong (ozoneH2OVectorField k) (CQ3_12 cH2) ∧
      ¬ (ozoneH2ONetwork k).IsStoichiometricFirstIntegral (cq3Weights_12 cH2) := by
  refine ⟨?_, not_isStoichiometricFirstIntegral_cq3Weights_12 k cH2⟩
  rw [CQ3_12, ozoneH2OVectorField_def, isConservedAlong_linearInvariant_iff]
  intro C
  rw [cq3Weights_12_dotProduct_massActionDrift, hc]
  have hzero : 12 * k 3 + (-6 + (6 - 12 * k 3 / k 4)) * k 4 = 0 := by
    field_simp [hk4]
    ring
  rw [hzero, zero_mul]

theorem linearIndependent_c_C_c_N_c_H_cq3Weights_12 (cH2 : ℝ) :
    LinearIndependent ℝ ![c_C_12, c_N_12, c_H_12, cq3Weights_12 cH2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrow (i : Fin 12) :
      (∑ k : Fin 4, g k * (![c_C_12, c_N_12, c_H_12, cq3Weights_12 cH2] k) i) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg i
  have h0 := hrow 0
  have h9 := hrow 9
  have h1 := hrow 1
  have h11 := hrow 11
  simp [Fin.sum_univ_four, c_C_12, c_N_12, c_H_12, cq3Weights_12] at h0 h9 h1 h11
  have hg3 : g 3 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

theorem rank_gradMatrix_12 (cH2 : ℝ) (x : EuclideanSpace ℝ (Fin 12)) :
    (gradMatrix ![H_C_12, H_N_12, H_H, CQ3_12 cH2] x).rank = 4 := by
  have heq : (![H_C_12, H_N_12, H_H, CQ3_12 cH2] :
        Fin 4 → EuclideanSpace ℝ (Fin 12) → ℝ) =
      fun k ↦ linearInvariant (![c_C_12, c_N_12, c_H_12, cq3Weights_12 cH2] k) := by
    ext k y
    fin_cases k <;> rfl
  rw [heq]
  exact rank_gradMatrix_linearInvariant _
    (linearIndependent_c_C_c_N_c_H_cq3Weights_12 cH2) x

end H2OAugmentedModel

end Papers.arxiv_2305_19525
