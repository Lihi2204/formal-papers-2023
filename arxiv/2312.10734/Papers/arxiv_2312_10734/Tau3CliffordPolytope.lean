module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Papers.arxiv_2312_10734.Lambda2Vertices
public import Papers.arxiv_2312_10734.VertexEnumeration

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The $\tau_3$ Orbit, Two-Qubit Clifford Polytope, and Howard–Vala CHSH Corollary

This module formalizes Section 4.3 Remark 4.12 of Ipek–Okay (`ClassInt-v32.tex`, lines
1571–1579), under standard Lean axioms:
1. The $24$ non-local stabilizer expectation vectors (`nonLocalStabVecs`) and the two-qubit
   Clifford polytope `cliffordPolytopeSet ⊆ lambda2Set` defined as their convex hull.
2. Identification of the local Clifford orbit `tau3Orbit` of `uVec 1` with the projected
   non-local stabilizer vertices `piProj '' nonLocalStabVecs`, establishing
   `piProj '' cliffordPolytopeSet = convexHull ℝ tau3Orbit`.
3. Extremality `tau3Orbit ⊆ barMPSet.extremePoints ℝ` and the strict inclusion chain
   $\mathrm{Conv}(\tau_3) \subsetneq \overline{\mathrm{MP}} \subsetneq \overline{\mathrm{CL}}$.
4. The Howard–Vala nonlocality corollary: any two-qubit quantum density operator $\rho$ whose
   non-local coordinates violate a CHSH inequality lies outside `cliffordPolytopeSet`, admits an
   explicit separating affine halfspace, and is witnessed by an explicit pure two-qubit state
   `chshViolatingWitness`.

## Main declarations

- `nonLocalStabVecs`, `nonLocalStabVecs_card`, `cliffordPolytopeSet`,
  `cliffordPolytopeSet_subset_lambda2Set`: $24$ non-local stabilizer expectation vectors and the
  Clifford polytope inside $\Lambda_2$.
- `tau3Orbit`, `tau3Orbit_eq_piProj_image_nonLocalStabVecs`,
  `tau3Orbit_subset_extremePoints_barMPSet`,
  `piProj_image_cliffordPolytopeSet_eq_convexHull_tau3Orbit`:
  exact identification of $\tau_3 = G \cdot u_1$ with $\pi(\text{non-local stabilizer states})$.
- `convexHull_tau3Orbit_ssubset_barMPSet`, `barMPSet_ssubset_barCLSet`: strict polytope chain
  $\mathrm{Conv}(\tau_3) \subsetneq \overline{\mathrm{MP}} \subsetneq \overline{\mathrm{CL}}$.
- `howard_vala_chsh_outside_cliffordPolytopeSet`, `howard_vala_chsh_separating_halfspace`,
  `chshViolatingWitness`, `chshViolatingWitness_isDensityOperator`,
  `chshViolatingWitness_violates_chsh`,
  `expectationVecOfOp_chshViolatingWitness_notMem_cliffordPolytopeSet`: Howard–Vala CHSH
  benchmarking corollary and pure-state separation witness.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 4.3, Remark 4.12 (lines 1571–1579): identification of $\tau_3$ with the $\pi$-image of
    non-local stabilizer states, strict inclusion chain
    $\mathrm{Conv}(\tau_3) \subset \overline{\mathrm{MP}} \subset \overline{\mathrm{CL}}$, and
    Howard–Vala CHSH corollary.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10734

open scoped ComplexOrder

/-! ### 1. Non-Local Stabilizer States and the Clifford Polytope -/

/-- Finite set of the $24$ non-local stabilizer state expectation vectors
$\mathrm{expectationVecOfOp}(\Pi_s)$ in $\mathbb{R}^{15}$. -/
noncomputable def nonLocalStabVecs : Finset ExpectationVec :=
  @Finset.image _ _ (Classical.typeDecidableEq _)
    (fun s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} =>
      expectationVecOfOp (stabilizerProjector s.1))
    Finset.univ

/-- Membership criterion for `nonLocalStabVecs`. -/
@[simp] lemma mem_nonLocalStabVecs_iff (x : ExpectationVec) :
    x ∈ nonLocalStabVecs ↔
      ∃ s : StabilizerParam, IsNonLocalMaxIsotropic s.I ∧
        expectationVecOfOp (stabilizerProjector s) = x := by
  classical
  rw [nonLocalStabVecs, @Finset.mem_image _ _ (Classical.typeDecidableEq _)]
  simp only [Finset.mem_univ, true_and, Subtype.exists, exists_prop]

private lemma expectationVecOfOp_stabilizerProjector_injective :
    Function.Injective (fun s : StabilizerParam => expectationVecOfOp (stabilizerProjector s)) := by
  intro s1 s2 h
  have h1 := opOfExpectationVec_expectationVecOfOp
    (stabilizerProjector_isHermitian s1) (trace_stabilizerProjector s1)
  have h2 := opOfExpectationVec_expectationVecOfOp
    (stabilizerProjector_isHermitian s2) (trace_stabilizerProjector s2)
  exact stabilizerProjector_injective (h1.symm.trans ((congrArg opOfExpectationVec h).trans h2))

/-- There are exactly $24$ non-local stabilizer state expectation vectors. -/
theorem nonLocalStabVecs_card : nonLocalStabVecs.card = 24 := by
  classical
  have heq : nonLocalStabVecs =
      Finset.univ.image (fun s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} =>
        expectationVecOfOp (stabilizerProjector s.1)) := by
    ext x; simp [mem_nonLocalStabVecs_iff]
  have hinj : Function.Injective (fun s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} =>
      expectationVecOfOp (stabilizerProjector s.1)) := fun s1 s2 h =>
    Subtype.ext (expectationVecOfOp_stabilizerProjector_injective h)
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, card_nonLocalStabilizerParam]

/-- The two-qubit Clifford polytope $\mathrm{Conv}(\{\Pi_s : s \text{ non-local}\}) \subset
\mathbb{R}^{15}$. -/
noncomputable def cliffordPolytopeSet : Set ExpectationVec :=
  convexHull ℝ (nonLocalStabVecs : Set ExpectationVec)

/-- Definitional expansion of `cliffordPolytopeSet`. -/
lemma cliffordPolytopeSet_def :
    cliffordPolytopeSet = convexHull ℝ (nonLocalStabVecs : Set ExpectationVec) := by rfl

/-- Any two-qubit quantum density operator $\rho$ maps under `expectationVecOfOp` into
$\Lambda_2$. -/
theorem densityOp_expectationVecOfOp_mem_lambda2Set {ρ : Qubit2Op}
    (hρ : QuantumInformation.IsDensityOperator (Matrix.toEuclideanLin ρ)) :
    expectationVecOfOp ρ ∈ lambda2Set := by
  have hPos : ρ.PosSemidef := Matrix.isPositive_toEuclideanLin_iff.mp hρ.isPositive
  have hH : ρ.IsHermitian := hPos.isHermitian
  have htr : Matrix.trace ρ = 1 := by
    have h1 := hρ.trace_eq_one
    rwa [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq] at h1
  rw [lambda2Set_iff_op_trace_nonneg hH htr]
  intro s
  have hre := QuantumInformation.re_trace_mul_nonneg_of_isPositive
    hρ.isPositive (stabilizerProjector_isDensityOperator s).isPositive
  have hmul : Matrix.toEuclideanLin ρ * Matrix.toEuclideanLin (stabilizerProjector s) =
      Matrix.toEuclideanLin (ρ * stabilizerProjector s) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.toLin_mul _ _ _ ρ (stabilizerProjector s)).symm
  rw [hmul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq] at hre
  exact hre

/-- The Clifford polytope is contained in $\Lambda_2$: `cliffordPolytopeSet ⊆ lambda2Set`. -/
theorem cliffordPolytopeSet_subset_lambda2Set : cliffordPolytopeSet ⊆ lambda2Set := by
  rw [cliffordPolytopeSet_def]
  refine convexHull_min ?_ (by rw [lambda2Set_def]; exact Convex.convex_polyhedron _)
  intro x hx
  obtain ⟨s, _, rfl⟩ := (mem_nonLocalStabVecs_iff x).mp (Finset.mem_coe.mp hx)
  exact densityOp_expectationVecOfOp_mem_lambda2Set (stabilizerProjector_isDensityOperator s)

/-! ### 2. Identification of the $\tau_3$ Orbit with $\pi(\mathrm{nonLocalStabVecs})$ -/

/-- The $\tau_3$ orbit of `uVec 1` under the local Clifford group $G = \mathrm{localCliffordGroup}$
in $\mathbb{R}^9$. -/
def tau3Orbit : Set NonLocalVec :=
  {y | ∃ g ∈ localCliffordGroup, cliffordActNonLocal g (uVec 1) = y}

/-- Definitional expansion of `tau3Orbit`. -/
lemma tau3Orbit_def :
    tau3Orbit = {y | ∃ g ∈ localCliffordGroup, cliffordActNonLocal g (uVec 1) = y} := by rfl

/-- Membership criterion for `tau3Orbit`. -/
@[simp, grind =] lemma mem_tau3Orbit_iff (y : NonLocalVec) :
    y ∈ tau3Orbit ↔ ∃ g ∈ localCliffordGroup, cliffordActNonLocal g (uVec 1) = y := Iff.rfl

private lemma piProj_expectationVecOfOp_stabilizerProjector_eq
    (k : Fin 6) (c1 c2 : ZMod 2) :
    piProj (expectationVecOfOp (stabilizerProjector (nonLocalStabParamOf k c1 c2).1)) =
      vecOfIntRow (merminRowInt k c1 c2) := by
  ext a
  obtain ⟨idx, rfl⟩ := nlAt_surjective a
  rw [piProj_apply, expectationVecOfOp_apply, vecOfIntRow_nlAt]
  have hre : (Matrix.trace (stabilizerProjector (nonLocalStabParamOf k c1 c2).1 *
      pauli2Op (nlAt idx).toNonZeroPauli.1)).re =
      stabilizerCoeff (nonLocalStabParamOf k c1 c2).1 (nlAt idx).1 := by
    change (Matrix.trace (stabilizerProjector (nonLocalStabParamOf k c1 c2).1 *
      pauli2Op (nlAt idx).1)).re = _
    rw [← coe_stabilizerCoeff, Complex.ofReal_re]
  let f : NonLocalVec := Pi.single (nlAt idx) 1
  have h1 := merminHalfspace_lin_apply (nonLocalStabParamOf k c1 c2) f
  have h2 := DFunLike.congr_fun (merminHalfspace_lin_eq_linOfIntRow k c1 c2) f
  rw [h1, linOfIntRow_apply] at h2
  have hlhs : (∑ b : NonLocalPauli,
      stabilizerCoeff (nonLocalStabParamOf k c1 c2).1 b.1 * f b) =
      stabilizerCoeff (nonLocalStabParamOf k c1 c2).1 (nlAt idx).1 := by
    rw [Finset.sum_eq_single (nlAt idx)]
    · simp [f]
    · intro b _ hb; simp [f, hb]
    · intro h; exact absurd (Finset.mem_univ (nlAt idx)) h
  have hrhs : (∑ j : Fin 9, (merminRowInt k c1 c2 j : ℝ) * f (nlAt j)) =
      (merminRowInt k c1 c2 idx : ℝ) := by
    rw [Finset.sum_eq_single idx]
    · simp [f]
    · intro j _ hj; simp [f, nlAt_injective.ne hj]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hre, ← hlhs, h2, hrhs]

private def u1Int : Fin 9 → ℤ := ![1, 0, 0, 0, -1, 0, 0, 0, 1]

private lemma uVec_one_eq_vecOfIntRow : uVec 1 = vecOfIntRow u1Int := by
  symm
  rw [uVec_one]
  refine vecOfIntRow_eq_mkNonLocalVec u1Int _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [u1Int]

private lemma merminRowInt_base_eq_u1Int : merminRowInt 5 0 1 = u1Int := by decide

private noncomputable def tauGenUnit : Fin 2 → Matrix.unitaryGroup Qubit2Idx ℂ
  | 0 => uHI | 1 => uSI

private lemma tauGenUnit_mem_localCliffordGroup (k : Fin 2) :
    tauGenUnit k ∈ localCliffordGroup := by
  rw [localCliffordGroup_def]
  fin_cases k <;> exact Subgroup.subset_closure (by simp [tauGenUnit])

private def tauGenPerm : Fin 2 → (PauliIdx ≃+ PauliIdx)
  | 0 => AddEquiv.prodCongr hadamardPerm (AddEquiv.refl _)
  | 1 => AddEquiv.prodCongr phaseSPerm (AddEquiv.refl _)

private def tauGenPermFun : Fin 2 → PauliIdx → PauliIdx
  | 0, a => ((a.1.2, a.1.1), a.2)
  | 1, a => ((a.1.1 + a.1.2, a.1.2), a.2)

private lemma tauGenPerm_eq_fun (k : Fin 2) (a : PauliIdx) :
    tauGenPerm k a = tauGenPermFun k a := by
  fin_cases k
  · exact Prod.ext (hadamardPerm_apply a.1) rfl
  · exact Prod.ext (phaseSPerm_apply a.1) rfl

private def tauGenSign : Fin 2 → PauliIdx → ZMod 2
  | 0, a => hadamardSign a.1 | 1, a => phaseSSign a.1

private def tauGenSignFun : Fin 2 → PauliIdx → ZMod 2
  | 0, a | 1, a => if a.1 == (1, 1) then 1 else 0

private lemma tauGenSign_eq_fun (k : Fin 2) (a : PauliIdx) :
    tauGenSign k a = tauGenSignFun k a := by
  fin_cases k <;> simp [tauGenSign, tauGenSignFun, hadamardSign_apply, phaseSSign_apply]

private lemma isNonLocalPauli_tauGenPerm_iff (k : Fin 2) (a : PauliIdx) :
    IsNonLocalPauli (tauGenPerm k a) ↔ IsNonLocalPauli a := by
  rw [tauGenPerm_eq_fun, isNonLocalPauli_iff, isNonLocalPauli_iff]
  exact (by decide : ∀ (k' : Fin 2) (a' : PauliIdx),
    ((tauGenPermFun k' a').1 ≠ 0 ∧ (tauGenPermFun k' a').2 ≠ 0) ↔ (a'.1 ≠ 0 ∧ a'.2 ≠ 0)) k a

private lemma tauGenUnit_conj (k : Fin 2) (a : PauliIdx) :
    (tauGenUnit k).1 * pauli2Op a * star (tauGenUnit k).1 =
      (-1 : ℂ) ^ (tauGenSign k a).val • pauli2Op (tauGenPerm k a) := by
  rw [pauli2Op_def, pauli2Op_def, Matrix.star_eq_conjTranspose]
  fin_cases k <;>
    simp only [tauGenUnit, uHI_def, uSI_def, tauGenSign, kronecker_conj,
      hadamardMat_conj_singlePauliMat, phaseSMat_conj_singlePauliMat, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_kronecker] <;>
    rfl

private def tauGenPrevIdx (k : Fin 2) (i : Fin 9) : Fin 9 :=
  ((List.finRange 9).find? fun j => (tauGenPermFun k (nlAt j).1 == (nlAt i).1)).getD 0

private def tauGenPrevSign (k : Fin 2) (i : Fin 9) : ℤ :=
  if tauGenSignFun k (nlAt (tauGenPrevIdx k i)).1 == 1 then -1 else 1

private def tauGenActInt (k : Fin 2) (z : Fin 9 → ℤ) (i : Fin 9) : ℤ :=
  tauGenPrevSign k i * z (tauGenPrevIdx k i)

private def tauWordActInt : List (Fin 2) → (Fin 9 → ℤ) → (Fin 9 → ℤ)
  | [], z => z
  | k :: ks, z => tauGenActInt k (tauWordActInt ks z)

private noncomputable def tauWordUnit : List (Fin 2) → Matrix.unitaryGroup Qubit2Idx ℂ
  | [] => 1
  | k :: ks => tauGenUnit k * tauWordUnit ks

private lemma tauWordUnit_mem_localCliffordGroup :
    ∀ w : List (Fin 2), tauWordUnit w ∈ localCliffordGroup
  | [] => one_mem _
  | k :: ks => Subgroup.mul_mem _ (tauGenUnit_mem_localCliffordGroup k)
      (tauWordUnit_mem_localCliffordGroup ks)

private lemma tauGenPerm_nlAt_prev (k : Fin 2) (i : Fin 9) :
    tauGenPerm k (nlAt (tauGenPrevIdx k i)).1 = (nlAt i).1 := by
  rw [tauGenPerm_eq_fun]
  exact (by decide : ∀ (k' : Fin 2) (i' : Fin 9),
    tauGenPermFun k' (nlAt (tauGenPrevIdx k' i')).1 = (nlAt i').1) k i

private lemma tauGenSign_nlAt_prev_cast (k : Fin 2) (i : Fin 9) :
    ((-1 : ℝ) ^ (tauGenSign k (nlAt (tauGenPrevIdx k i)).1).val) =
      (tauGenPrevSign k i : ℝ) := by
  rw [tauGenSign_eq_fun]
  rcases zmod2_cases (tauGenSignFun k (nlAt (tauGenPrevIdx k i)).1) with h0 | h1
  · simp [tauGenPrevSign, h0, ZMod.val_zero]
  · simp [tauGenPrevSign, h1, ZMod.val_one]

private lemma cliffordActNonLocal_tauGenUnit_vecOfIntRow (k : Fin 2) (z : Fin 9 → ℤ) :
    cliffordActNonLocal (tauGenUnit k) (vecOfIntRow z) = vecOfIntRow (tauGenActInt k z) := by
  ext a
  obtain ⟨i, rfl⟩ := nlAt_surjective a
  rw [cliffordActNonLocal_of_conj (tauGenUnit k) (isNonLocalPauli_tauGenPerm_iff k)
    (tauGenUnit_conj k), vecOfIntRow_nlAt]
  have hsymm : (tauGenPerm k).symm (nlAt i).1 = (nlAt (tauGenPrevIdx k i)).1 := by
    rw [AddEquiv.symm_apply_eq, tauGenPerm_nlAt_prev]
  have hsub : (⟨(tauGenPerm k).symm (nlAt i).1, (isNonLocalPauli_tauGenPerm_iff k _).mp
      (by rw [AddEquiv.apply_symm_apply]; exact (nlAt i).2)⟩ : NonLocalPauli) =
      nlAt (tauGenPrevIdx k i) := Subtype.ext hsymm
  rw [hsub, hsymm, vecOfIntRow_nlAt, tauGenSign_nlAt_prev_cast, tauGenActInt, Int.cast_mul]

private lemma cliffordActNonLocal_tauWordUnit_vecOfIntRow (w : List (Fin 2)) (z : Fin 9 → ℤ) :
    cliffordActNonLocal (tauWordUnit w) (vecOfIntRow z) = vecOfIntRow (tauWordActInt w z) := by
  induction w with
  | nil => rw [tauWordUnit, cliffordActNonLocal_one, tauWordActInt]
  | cons k ks ih =>
    rw [tauWordUnit, cliffordActNonLocal_mul (tauGenUnit_mem_localCliffordGroup k), ih,
      cliffordActNonLocal_tauGenUnit_vecOfIntRow, tauWordActInt]

private def tauPermWord : Fin 6 → List (Fin 2)
  | 0 => [1]
  | 1 => [1, 0, 1]
  | 2 => [0]
  | 3 => [1, 0]
  | 4 => [0, 1]
  | 5 => []

private def tauSignWord : Fin 4 → List (Fin 2)
  | 0 => []
  | 1 => [1, 1]
  | 2 => [0, 1, 1, 0]
  | 3 => [1, 1, 0, 1, 1, 0]

private def tauToMerminWord (k : Fin 6) (c1 c2 : ZMod 2) : List (Fin 2) :=
  let base := tauPermWord k
  let s := ((List.finRange 4).find? fun i =>
    tauWordActInt (tauSignWord i ++ base) u1Int == merminRowInt k c1 c2).getD 0
  tauSignWord s ++ base

private lemma tauWordActInt_tauToMerminWord (k : Fin 6) (c1 c2 : ZMod 2) :
    tauWordActInt (tauToMerminWord k c1 c2) u1Int = merminRowInt k c1 c2 := by
  revert k c1 c2
  decide

/-- The $\tau_3$ orbit of `uVec 1` under `localCliffordGroup` equals the $\pi$-projection of the
$24$ non-local stabilizer expectation vectors. -/
theorem tau3Orbit_eq_piProj_image_nonLocalStabVecs :
    tau3Orbit = piProj '' (nonLocalStabVecs : Set ExpectationVec) := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    let s0 := nonLocalStabParamOf 5 0 1
    have hs0 : piProj (expectationVecOfOp (stabilizerProjector s0.1)) = uVec 1 := by
      rw [piProj_expectationVecOfOp_stabilizerProjector_eq, merminRowInt_base_eq_u1Int,
        ← uVec_one_eq_vecOfIntRow]
    refine ⟨expectationVecOfOp (stabilizerProjector (cliffordActStabilizer hg s0.1)), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_nonLocalStabVecs_iff]
      exact ⟨_, (isNonLocalMaxIsotropic_cliffordActStabilizer_iff hg s0.1).mpr s0.2, rfl⟩
    · rw [← cliffordActOp_stabilizerProjector hg s0.1, ← opOfExpectationVec_expectationVecOfOp
        (stabilizerProjector_isHermitian s0.1) (trace_stabilizerProjector s0.1),
        ← cliffordActExpectation_eq_expectationVecOfOp, piProj_cliffordActExpectation hg, hs0]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (mem_nonLocalStabVecs_iff x).mp (Finset.mem_coe.mp hx)
    obtain ⟨⟨k, c1, c2⟩, hparam⟩ := nonLocalStabParamOf_surjective ⟨s, hs⟩
    have hs_eq : s = (nonLocalStabParamOf k c1 c2).1 := congrArg Subtype.val hparam.symm
    refine ⟨tauWordUnit (tauToMerminWord k c1 c2), tauWordUnit_mem_localCliffordGroup _, ?_⟩
    rw [hs_eq, piProj_expectationVecOfOp_stabilizerProjector_eq, uVec_one_eq_vecOfIntRow,
      cliffordActNonLocal_tauWordUnit_vecOfIntRow, tauWordActInt_tauToMerminWord]

/-- Every element of `tau3Orbit` is an extreme point of $\overline{\mathrm{MP}}$. -/
theorem tau3Orbit_subset_extremePoints_barMPSet :
    tau3Orbit ⊆ barMPSet.extremePoints ℝ := by
  rintro y ⟨g, hg, rfl⟩
  exact cliffordActNonLocal_uVec_mem_extremePoints_barMPSet hg 1

/-- The $\pi$-image of the Clifford polytope equals $\mathrm{Conv}(\tau_3)$. -/
theorem piProj_image_cliffordPolytopeSet_eq_convexHull_tau3Orbit :
    piProj '' cliffordPolytopeSet = convexHull ℝ tau3Orbit := by
  rw [cliffordPolytopeSet_def, LinearMap.image_convexHull,
    ← tau3Orbit_eq_piProj_image_nonLocalStabVecs]

/-! ### 3. Strict Polytope Inclusion Chain
$\mathrm{Conv}(\tau_3) \subsetneq \overline{\mathrm{MP}} \subsetneq \overline{\mathrm{CL}}$ -/

private noncomputable def sepRow0Lin : NonLocalVec →ₗ[ℝ] ℝ where
  toFun y := y (jointNonLocal 0 0) + y (jointNonLocal 0 1) + y (jointNonLocal 0 2)
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma sepRow0Lin_apply (y : NonLocalVec) :
    sepRow0Lin y = y (jointNonLocal 0 0) + y (jointNonLocal 0 1) + y (jointNonLocal 0 2) := by
  rfl

private lemma merminRowInt_row0_sum_le_one :
    ∀ (k : Fin 6) (c1 c2 : ZMod 2),
      merminRowInt k c1 c2 0 + merminRowInt k c1 c2 1 + merminRowInt k c1 c2 2 ≤ 1 := by
  decide

private lemma sepRow0Lin_le_one_of_mem_tau3Orbit {y : NonLocalVec} (hy : y ∈ tau3Orbit) :
    sepRow0Lin y ≤ 1 := by
  rw [tau3Orbit_eq_piProj_image_nonLocalStabVecs] at hy
  rcases hy with ⟨x, hx, rfl⟩
  obtain ⟨s, hs, rfl⟩ := (mem_nonLocalStabVecs_iff x).mp (Finset.mem_coe.mp hx)
  obtain ⟨⟨k, c1, c2⟩, hparam⟩ := nonLocalStabParamOf_surjective ⟨s, hs⟩
  have hs_eq : s = (nonLocalStabParamOf k c1 c2).1 := congrArg Subtype.val hparam.symm
  rw [hs_eq, piProj_expectationVecOfOp_stabilizerProjector_eq, sepRow0Lin_apply]
  have hn0 : jointNonLocal 0 0 = nlAt 0 := by decide
  have hn1 : jointNonLocal 0 1 = nlAt 1 := by decide
  have hn2 : jointNonLocal 0 2 = nlAt 2 := by decide
  rw [hn0, hn1, hn2, vecOfIntRow_nlAt, vecOfIntRow_nlAt, vecOfIntRow_nlAt]
  exact_mod_cast merminRowInt_row0_sum_le_one k c1 c2

private lemma repT1BarVertex_mem_barMPSet : repT1BarVertex ∈ barMPSet := by
  have ht1 : repT1BarVertex ∈ merminT1VertexFinset := by
    rw [← Finset.mem_coe, ← merminT1VertexFinset_eq_orbit]
    exact ⟨1, one_mem _, (cliffordActNonLocal_one repT1BarVertex).symm⟩
  refine (mem_barMPSet_iff _).mpr ⟨?_, merminT1VertexFinset_subset_barCLSet ht1⟩
  obtain ⟨p, _, hp⟩ := (mem_merminT1VertexFinset_iff _).mp ht1
  exact hp ▸ merminVertex_mem_merminPolytopeSet p

private lemma repT1BarVertex_notMem_convexHull_tau3Orbit :
    repT1BarVertex ∉ convexHull ℝ tau3Orbit := by
  intro hmem
  have hle : ∀ y ∈ convexHull ℝ tau3Orbit, y ∈ {y : NonLocalVec | sepRow0Lin y ≤ 1} :=
    convexHull_min (fun _ hy => sepRow0Lin_le_one_of_mem_tau3Orbit hy) <| by
      intro x hx y hy a b ha hb hab
      change sepRow0Lin x ≤ 1 at hx
      change sepRow0Lin y ≤ 1 at hy
      change sepRow0Lin (a • x + b • y) ≤ 1
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith
  have h1 : sepRow0Lin repT1BarVertex ≤ 1 := hle repT1BarVertex hmem
  rw [sepRow0Lin_apply, repT1BarVertex_def, mkNonLocalVec_jointNonLocal,
    mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal] at h1
  norm_num at h1

/-- Strict inclusion $\mathrm{Conv}(\tau_3) \subsetneq \overline{\mathrm{MP}}$. -/
theorem convexHull_tau3Orbit_ssubset_barMPSet : convexHull ℝ tau3Orbit ⊂ barMPSet := by
  refine LE.le.ssubset_of_ne ?_ ?_
  · refine convexHull_min (tau3Orbit_subset_extremePoints_barMPSet.trans extremePoints_subset) ?_
    rw [barMPSet_def, merminPolytopeSet_def, barCLSet_eq_polyhedron]
    exact (Convex.convex_polyhedron _).inter (Convex.convex_polyhedron _)
  · intro heq
    exact repT1BarVertex_notMem_convexHull_tau3Orbit (heq ▸ repT1BarVertex_mem_barMPSet)

/-- Strict inclusion $\overline{\mathrm{MP}} \subsetneq \overline{\mathrm{CL}}$. -/
theorem barMPSet_ssubset_barCLSet : barMPSet ⊂ barCLSet := by
  have hsub : barMPSet ⊆ barCLSet := by rw [barMPSet_def]; exact Set.inter_subset_right
  refine LE.le.ssubset_of_ne hsub ?_
  intro heq
  let d00 := piProj (detVertexOfBits 0 0)
  have hd_cl : d00 ∈ barCLSet := by
    rw [barCLSet_eq_convexHull]
    exact subset_convexHull ℝ _ ((mem_detProjVertexFinset_iff _).mpr ⟨0, 0, rfl⟩)
  have hd_mp : d00 ∈ merminPolytopeSet := ((mem_barMPSet_iff _).mp (heq ▸ hd_cl)).1
  rw [merminPolytopeSet_def, Convex.mem_polyhedron_iff] at hd_mp
  have h5 := hd_mp (merminHalfspace (nonLocalStabParamOf 5 1 1))
    ((mem_merminHalfspaces_iff _).mpr ⟨_, rfl⟩)
  rw [merminHalfspace_rhs, merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_apply,
    show merminRowInt 5 1 1 = ![-1, 0, 0, 0, -1, 0, 0, 0, -1] by decide] at h5
  have hd_val : ∀ k : Fin 9, d00 (nlAt k) = 1 := by
    intro k
    rw [nlAt_eq_jointNonLocal_div_mod k]
    change piProj (detVertexOfBits 0 0)
      (jointNonLocal ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩) = 1
    rw [piProj_apply, show (jointNonLocal _ _).toNonZeroPauli = jointNonLocalPauli _ _ from rfl,
      detVertexOfBits_joint]
    simp
  simp only [hd_val, Fin.sum_univ_succ, Fin.sum_univ_zero] at h5
  norm_num at h5

/-! ### 4. Howard–Vala CHSH Corollary and Explicit Pure-State Witness -/

/-- Any expectation vector whose $\pi$-projection violates a CHSH inequality lies outside the
Clifford polytope `cliffordPolytopeSet`. -/
theorem notMem_cliffordPolytopeSet_of_chsh_violation {x : ExpectationVec}
    (hchsh : ∃ h ∈ chshHalfspaces, halfspaceSlack h (piProj x) < 0) :
    x ∉ cliffordPolytopeSet := by
  intro hx
  obtain ⟨h, hh, hlt⟩ := hchsh
  have hpi_barCL : piProj x ∈ barCLSet := by
    have hmem : piProj x ∈ piProj '' cliffordPolytopeSet := ⟨x, hx, rfl⟩
    rw [piProj_image_cliffordPolytopeSet_eq_convexHull_tau3Orbit] at hmem
    exact (barMPSet_ssubset_barCLSet.subset
      (convexHull_tau3Orbit_ssubset_barMPSet.subset hmem))
  rw [barCLSet_eq_polyhedron, Convex.mem_polyhedron_iff] at hpi_barCL
  have hge := hpi_barCL h ((mem_barCLHalfspaces_iff h).mpr (Or.inl hh))
  rw [halfspaceSlack_apply] at hlt
  linarith

/-- **Howard–Vala CHSH corollary (Remark 4.12)**: if a two-qubit quantum density operator $\rho$
violates any CHSH inequality, then `expectationVecOfOp ρ` lies in $\Lambda_2$ outside the
Clifford polytope `cliffordPolytopeSet`. -/
theorem howard_vala_chsh_outside_cliffordPolytopeSet {ρ : Qubit2Op}
    (hρ : QuantumInformation.IsDensityOperator (Matrix.toEuclideanLin ρ))
    (hchsh : ∃ h ∈ chshHalfspaces, halfspaceSlack h (piProj (expectationVecOfOp ρ)) < 0) :
    expectationVecOfOp ρ ∈ lambda2Set ∧ expectationVecOfOp ρ ∉ cliffordPolytopeSet :=
  ⟨densityOp_expectationVecOfOp_mem_lambda2Set hρ,
    notMem_cliffordPolytopeSet_of_chsh_violation hchsh⟩

/-- **Howard–Vala separating halfspace (Remark 4.12)**: if a two-qubit quantum density operator
$\rho$ violates a CHSH inequality, then `expectationVecOfOp ρ` lies in $\Lambda_2$ and pulling
back that CHSH halfspace along $\pi$ separates `expectationVecOfOp ρ` from the Clifford polytope
`cliffordPolytopeSet`. -/
theorem howard_vala_chsh_separating_halfspace {ρ : Qubit2Op}
    (hρ : QuantumInformation.IsDensityOperator (Matrix.toEuclideanLin ρ))
    (hchsh : ∃ h ∈ chshHalfspaces, halfspaceSlack h (piProj (expectationVecOfOp ρ)) < 0) :
    expectationVecOfOp ρ ∈ lambda2Set ∧
      ∃ H : Convex.AffineHalfspace ℝ ExpectationVec,
        (∀ x ∈ cliffordPolytopeSet, H.rhs ≤ H.lin x) ∧ H.lin (expectationVecOfOp ρ) < H.rhs := by
  refine ⟨densityOp_expectationVecOfOp_mem_lambda2Set hρ, ?_⟩
  obtain ⟨h, hh, hlt⟩ := hchsh
  refine ⟨⟨h.lin.comp piProj, h.rhs⟩, ?_, ?_⟩
  · intro x hx
    have hpi_barCL : piProj x ∈ barCLSet := by
      have hmem : piProj x ∈ piProj '' cliffordPolytopeSet := ⟨x, hx, rfl⟩
      rw [piProj_image_cliffordPolytopeSet_eq_convexHull_tau3Orbit] at hmem
      exact barMPSet_ssubset_barCLSet.subset
        (convexHull_tau3Orbit_ssubset_barMPSet.subset hmem)
    rw [barCLSet_eq_polyhedron, Convex.mem_polyhedron_iff] at hpi_barCL
    exact hpi_barCL h ((mem_barCLHalfspaces_iff h).mpr (Or.inl hh))
  · rw [halfspaceSlack_apply] at hlt
    exact sub_lt_zero.mp hlt

/-- Unnormalized two-qubit state vector $(2, -1, 1, 2)^\top$ used for `chshViolatingWitness`. -/
def chshWitnessKet : Qubit2Idx → ℂ
  | (0, 0) => 2
  | (0, 1) => -1
  | (1, 0) => 1
  | (1, 1) => 2

/-- Pure two-qubit quantum state $|\psi\rangle\langle\psi|$ with $|\psi\rangle =
\frac{1}{\sqrt{10}}(2|00\rangle - |01\rangle + |10\rangle + 2|11\rangle)$, violating the
CHSH inequality by $-4/5$. -/
noncomputable def chshViolatingWitness : Qubit2Op :=
  (1 / 10 : ℝ) • Matrix.vecMulVec chshWitnessKet (star chshWitnessKet)

/-- Definitional expansion of `chshViolatingWitness`. -/
lemma chshViolatingWitness_def :
    chshViolatingWitness =
      (1 / 10 : ℝ) • Matrix.vecMulVec chshWitnessKet (star chshWitnessKet) := by rfl

/-- `chshViolatingWitness` is a valid quantum density operator. -/
theorem chshViolatingWitness_isDensityOperator :
    QuantumInformation.IsDensityOperator (Matrix.toEuclideanLin chshViolatingWitness) := by
  rw [QuantumInformation.isDensityOperator_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isPositive_toEuclideanLin_iff, chshViolatingWitness_def]
    exact (Matrix.posSemidef_vecMulVec_self_star chshWitnessKet).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
  · rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
      chshViolatingWitness_def, Matrix.trace_smul, Matrix.trace_vecMulVec]
    have hdot : chshWitnessKet ⬝ᵥ star chshWitnessKet = 10 := by
      (apply Complex.ext <;>
        simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, chshWitnessKet])
      norm_num
    rw [hdot, Complex.real_smul]
    norm_num

private lemma chshViolatingWitness_expectation_eval (u v : SinglePauliIdx) :
    (Matrix.trace (chshViolatingWitness *
      Matrix.kroneckerMap (· * ·) (singlePauliMat u) (singlePauliMat v))).re =
      (1 / 10 : ℝ) * (∑ p : Qubit2Idx, ∑ q : Qubit2Idx,
        chshWitnessKet p * star (chshWitnessKet q) *
          (singlePauliMat u q.1 p.1 * singlePauliMat v q.2 p.2)).re := by
  rw [chshViolatingWitness_def, smul_mul_assoc, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  congr 2

/-- `chshViolatingWitness` strictly violates the CHSH inequality `((1, 1), (1, 1, 0))` with
slack $-4/5 < 0$. -/
theorem chshViolatingWitness_violates_chsh :
    ∃ h ∈ chshHalfspaces,
      halfspaceSlack h (piProj (expectationVecOfOp chshViolatingWitness)) < 0 := by
  let p := chshParamEquiv.symm ((1, 1), (1, 1, 0))
  refine ⟨chshHalfspace p, (mem_chshHalfspaces_iff _).mpr ⟨p, rfl⟩, ?_⟩
  rw [halfspaceSlack_apply, chshHalfspace_rhs, chshHalfspace_lin_eq_linOfIntRow, linOfIntRow_apply,
    show chshIntRow ((1, 1), (1, 1, 0)) = ![-1, 0, -1, 0, 0, 0, 1, 0, -1] by decide]
  have hexp (i j : Fin 3) :
      piProj (expectationVecOfOp chshViolatingWitness) (jointNonLocal i j) =
        (Matrix.trace (chshViolatingWitness * pauli2Op (jointNonLocal i j).1)).re := by
    rw [piProj_apply, expectationVecOfOp_apply]; rfl
  have h00 : piProj (expectationVecOfOp chshViolatingWitness) (jointNonLocal 0 0) = 3 / 5 := by
    rw [hexp, pauli2Op_def, chshViolatingWitness_expectation_eval]
    change (1 / 10 : ℝ) * (∑ p : Qubit2Idx, ∑ q : Qubit2Idx, _ * _ *
      (singlePauliMat (0, 1) q.1 p.1 * singlePauliMat (0, 1) q.2 p.2)).re = 3 / 5
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, chshWitnessKet]
    norm_num
  have h02 : piProj (expectationVecOfOp chshViolatingWitness) (jointNonLocal 0 2) = 4 / 5 := by
    rw [hexp, pauli2Op_def, chshViolatingWitness_expectation_eval]
    change (1 / 10 : ℝ) * (∑ p : Qubit2Idx, ∑ q : Qubit2Idx, _ * _ *
      (singlePauliMat (0, 1) q.1 p.1 * singlePauliMat (1, 0) q.2 p.2)).re = 4 / 5
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, chshWitnessKet]
    norm_num
  have h20 : piProj (expectationVecOfOp chshViolatingWitness) (jointNonLocal 2 0) = -(4 / 5) := by
    rw [hexp, pauli2Op_def, chshViolatingWitness_expectation_eval]
    change (1 / 10 : ℝ) * (∑ p : Qubit2Idx, ∑ q : Qubit2Idx, _ * _ *
      (singlePauliMat (1, 0) q.1 p.1 * singlePauliMat (0, 1) q.2 p.2)).re = -(4 / 5)
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, chshWitnessKet]
    norm_num
  have h22 : piProj (expectationVecOfOp chshViolatingWitness) (jointNonLocal 2 2) = 3 / 5 := by
    rw [hexp, pauli2Op_def, chshViolatingWitness_expectation_eval]
    change (1 / 10 : ℝ) * (∑ p : Qubit2Idx, ∑ q : Qubit2Idx, _ * _ *
      (singlePauliMat (1, 0) q.1 p.1 * singlePauliMat (1, 0) q.2 p.2)).re = 3 / 5
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, chshWitnessKet]
    norm_num
  have hfin (f : Fin 9 → ℝ) :
      (∑ k : Fin 9, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]; norm_num; ring
  rw [hfin]
  have hn0 : nlAt 0 = jointNonLocal 0 0 := by decide
  have hn2 : nlAt 2 = jointNonLocal 0 2 := by decide
  have hn6 : nlAt 6 = jointNonLocal 2 0 := by decide
  have hn8 : nlAt 8 = jointNonLocal 2 2 := by decide
  rw [hn0, hn2, hn6, hn8, h00, h02, h20, h22]
  norm_num

/-- Non-vacuity witness for the Howard–Vala corollary: `expectationVecOfOp chshViolatingWitness`
lies in $\Lambda_2 \setminus \mathrm{cliffordPolytopeSet}$. -/
theorem expectationVecOfOp_chshViolatingWitness_notMem_cliffordPolytopeSet :
    expectationVecOfOp chshViolatingWitness ∈ lambda2Set ∧
      expectationVecOfOp chshViolatingWitness ∉ cliffordPolytopeSet :=
  howard_vala_chsh_outside_cliffordPolytopeSet
    chshViolatingWitness_isDensityOperator chshViolatingWitness_violates_chsh

end Papers.arxiv_2312_10734
