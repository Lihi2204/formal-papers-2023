module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19525.LotkaVolterra
public import Papers.arxiv_2305_19525.AtmosphericChemistry
public import Papers.arxiv_2305_19525.Fluid2D
public import Papers.arxiv_2305_19525.Fluid3DDefs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

Counterexamples and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for compiled-source discrepancies in `poincare_application.tex` (`arXiv:2305.19525`):
- Eq. (6) (`line 331`): `x⁴ + 2 x² p² + p²` instead of `x⁴ + 2 x² p² + p⁴` (`hoH2Literal`).
- Eq. (9) (`lines 432–434`): `2 C_{OH}` instead of `3 C_{OH}` (`CO_3`/`O_3`, `HCNO`/`HCHO`).
- 2D syzygy (`line 749`): `IK = EA - Lω - DG` instead of `-(EA - Lω - DG)`.
- 3D defs (`lines 835, 836, 851`): `- w₂ A^y₁` (`ω_x`), `- u₂ A^z₁` (`ω_y`), `K_{yz}` (`K_{zy}`).
-/

public section

namespace Papers.arxiv_2305_19525

open scoped InnerProductSpace Matrix

section HarmonicOscillatorErratum

/-- Literal printed quartic polynomial `x⁴ + 2 x² p² + p²` for the 1D harmonic oscillator. -/
def hoH2Literal (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2

/-- Definitional expansion of `hoH2Literal`. -/
theorem hoH2Literal_def :
    hoH2Literal = fun x ↦ x 0 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 := by rfl

/-- Pointwise evaluation of `hoH2Literal`. -/
@[simp]
theorem hoH2Literal_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hoH2Literal x = x 0 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 := by rfl

/-- Counterexample showing `hoH2Literal ≠ hoH2` at `(0, 2)` (`4 ≠ 16`). -/
theorem hoH2Literal_ne_hoH2 :
    hoH2Literal (WithLp.toLp 2 ![0, 2]) ≠ hoH2 (WithLp.toLp 2 ![0, 2]) := by
  simp only [hoH2Literal_apply, hoH2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Exact gradient of `hoH2Literal` at `x`. -/
theorem hasGradientAt_hoH2Literal (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt hoH2Literal
      (WithLp.toLp 2 ![4 * x 0 ^ 3 + 4 * x 0 * x 1 ^ 2, 4 * x 0 ^ 2 * x 1 + 2 * x 1]) x := by
  have hcoord (i : Fin 2) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) x := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt (x := x)
    rwa [show ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) = fun y ↦ y i from
      funext fun y ↦ PiLp.proj_apply _ _ i y] at h
  have h0 := hcoord 0; have h1 := hcoord 1
  have hf := ((h0.pow 4).fun_add (((h0.pow 2).const_mul (2 : ℝ)).fun_mul (h1.pow 2))).fun_add
    (h1.pow 2)
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 4 + (2 * y 0 ^ 2) * y 1 ^ 2 + y 1 ^ 2) =
      hoH2Literal from by ext y; rw [hoH2Literal_apply]] at hf
  refine hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, PiLp.proj_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num; ring

/-- Explicit formula for `gradient hoH2Literal x`. -/
theorem gradient_hoH2Literal (x : EuclideanSpace ℝ (Fin 2)) :
    gradient hoH2Literal x =
      WithLp.toLp 2 ![4 * x 0 ^ 3 + 4 * x 0 * x 1 ^ 2, 4 * x 0 ^ 2 * x 1 + 2 * x 1] :=
  (hasGradientAt_hoH2Literal x).gradient

/-- Directional derivative of `hoH2Literal` along `hoVectorField` equals `2 x p (2 p² - 1)`. -/
theorem inner_gradient_hoH2Literal_hoVectorField (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (gradient hoH2Literal x) (hoVectorField x) = 2 * x 0 * x 1 * (2 * x 1 ^ 2 - 1) := by
  rw [gradient_hoH2Literal, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, hoVectorField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Counterexample showing `hoH2Literal` fails pointwise conservation at `(1, 1)` (`2 ≠ 0`). -/
theorem not_isConservedAt_hoH2Literal :
    ¬ IsConservedAt hoVectorField hoH2Literal (WithLp.toLp 2 ![1, 1]) := by
  rw [isConservedAt_def, inner_gradient_hoH2Literal_hoVectorField]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- `hoH2Literal` is not globally conserved along `hoVectorField`. -/
theorem not_isConservedAlong_hoH2Literal : ¬ IsConservedAlong hoVectorField hoH2Literal :=
  fun h ↦ not_isConservedAt_hoH2Literal (h _)

/-- Repaired quartic `hoH2` matches `x⁴ + 2 x² p² + p⁴` and is globally conserved. -/
theorem hoH2_repaired_isConservedAlong :
    (∀ x, hoH2 x = x 0 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4) ∧
      IsConservedAlong hoVectorField hoH2 :=
  ⟨hoH2_eq_expanded, hoH2_isConservedAlong⟩

end HarmonicOscillatorErratum

section AtmosphericChemistryErratum

private lemma sum_univ_eleven {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) :
    ∑ i : Fin 11, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

/-- Literal printed `CQ₃` weights with coefficient `2` on `OH` instead of `3`. -/
def cq3LiteralWeights (cH2 : ℝ) : Fin 11 → ℝ := ![6, -5, 1, 3, 9, 6, 2, 6, 4, -3, cH2]

/-- Definitional expansion of `cq3LiteralWeights`. -/
theorem cq3LiteralWeights_def (cH2 : ℝ) :
    cq3LiteralWeights cH2 = ![6, -5, 1, 3, 9, 6, 2, 6, 4, -3, cH2] := by rfl

/-- Coordinate evaluation of `cq3LiteralWeights`. -/
@[simp]
theorem cq3LiteralWeights_apply (cH2 : ℝ) (i : Fin 11) :
    cq3LiteralWeights cH2 i = (![6, -5, 1, 3, 9, 6, 2, 6, 4, -3, cH2] : Fin 11 → ℝ) i := by rfl

/-- Literal printed scalar functional on `EuclideanSpace ℝ (Fin 11)` with weight `2` on `OH`. -/
def cq3Literal (cH2 : ℝ) : EuclideanSpace ℝ (Fin 11) → ℝ := linearInvariant (cq3LiteralWeights cH2)

/-- Definitional expansion of `cq3Literal`. -/
theorem cq3Literal_def (cH2 : ℝ) : cq3Literal cH2 = linearInvariant (cq3LiteralWeights cH2) := by
  rfl

/-- Pointwise evaluation of `cq3Literal`. -/
@[simp]
theorem cq3Literal_apply (cH2 : ℝ) (x : EuclideanSpace ℝ (Fin 11)) :
    cq3Literal cH2 x = cq3LiteralWeights cH2 ⬝ᵥ x.ofLp := by rfl

/-- Reaction-balance vector of `cq3LiteralWeights cH2` against `ozoneStoichMatrixRing ℝ`. -/
theorem cq3LiteralWeights_vecMul_ozoneStoichMatrixRing (cH2 : ℝ) :
    cq3LiteralWeights cH2 ᵥ* ozoneStoichMatrixRing ℝ =
      ![0, 0, 0, 12, -6 + cH2, 1, -1, 1, -2, 1] := by
  have hw : cq3LiteralWeights cH2 = cq3Weights cH2 - Pi.single 6 1 := by
    ext i; rw [cq3LiteralWeights_apply, cq3Weights_def]; fin_cases i <;> simp; norm_num
  ext j
  have hflux : (ozoneNetwork (Pi.single j (1 : ℝ))).massActionFlux (fun _ ↦ 1) =
      Pi.single j 1 := by ext r; rw [ozoneNetwork_massActionFlux_eq]; fin_cases r <;> simp
  have hdrift := congrFun (ODE.MassActionNetwork.massActionDrift_eq_mulVec
    (ozoneNetwork (Pi.single j (1 : ℝ))) (fun _ ↦ 1)) 6
  rw [ozoneNetwork_stoichiometricMatrixRing_eq, hflux, ozoneNetwork_massActionDrift_eq] at hdrift
  have hrow6 : (Pi.single (6 : Fin 11) (1 : ℝ) ᵥ* ozoneStoichMatrixRing ℝ) j =
      (![0, 0, 0, 0, 0, -1, 1, -1, 2, -1] : Fin 10 → ℝ) j := by
    have hmul : (ozoneStoichMatrixRing ℝ *ᵥ Pi.single j (1 : ℝ)) 6 =
        ozoneStoichMatrixRing ℝ 6 j := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hvec : (Pi.single (6 : Fin 11) (1 : ℝ) ᵥ* ozoneStoichMatrixRing ℝ) j =
        ozoneStoichMatrixRing ℝ 6 j := by simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hvec, ← hmul, ← hdrift]
    fin_cases j <;> simp
  rw [hw, Matrix.sub_vecMul, Pi.sub_apply, cq3Weights_vecMul_ozoneStoichMatrixRing, hrow6]
  fin_cases j <;> simp

/-- `cq3LiteralWeights cH2` balances only the first three reactions (`R1`, `R2`, `R3`). -/
theorem cq3LiteralWeights_R1_R3_balance (cH2 : ℝ) {j : Fin 10} (hj : j.1 < 3) :
    cq3LiteralWeights cH2 ⬝ᵥ (fun i ↦ ozoneStoichMatrixRing ℝ i j) = 0 := by
  have hvec := congrFun (cq3LiteralWeights_vecMul_ozoneStoichMatrixRing cH2) j
  fin_cases j <;> simp_all [Matrix.vecMul, dotProduct]

/-- Literal `cq3LiteralWeights` fails reaction balance on `R6`–`R10` (indices `5..9`). -/
theorem cq3LiteralWeights_fails_five_of_last_five (cH2 : ℝ) :
    ∀ j : Fin 10, 5 ≤ j.1 →
      cq3LiteralWeights cH2 ⬝ᵥ (fun i ↦ ozoneStoichMatrixRing ℝ i j) ≠ 0 := by
  intro j hj
  have hvec := congrFun (cq3LiteralWeights_vecMul_ozoneStoichMatrixRing cH2) j
  fin_cases j <;> simp_all [Matrix.vecMul, dotProduct]

/-- Exact drift of `cq3LiteralWeights cH2` at the unit `HO₂H` basis state `Pi.single 5 1`. -/
theorem cq3LiteralWeights_dotProduct_massActionDrift_single5 (k : Fin 10 → ℝ) (cH2 : ℝ) :
    cq3LiteralWeights cH2 ⬝ᵥ (ozoneNetwork k).massActionDrift (Pi.single 5 1) = -2 * k 8 := by
  rw [dotProduct, sum_univ_eleven, ozoneNetwork_massActionDrift_eq]
  simp only [cq3LiteralWeights_apply, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num; ring

/-- `cq3Literal cH2` fails conservation at `Pi.single 5 1` when `k 8 ≠ 0`. -/
theorem not_isConservedAt_cq3Literal_of_rate_ne_zero {k : Fin 10 → ℝ} (hk8 : k 8 ≠ 0) (cH2 : ℝ) :
    ¬ IsConservedAt (ozoneVectorField k) (cq3Literal cH2) (WithLp.toLp 2 (Pi.single 5 1)) := by
  rw [cq3Literal_def, ozoneVectorField_def, isConservedAt_linearInvariant_iff]
  change cq3LiteralWeights cH2 ⬝ᵥ (ozoneNetwork k).massActionDrift (Pi.single 5 1) ≠ 0
  rw [cq3LiteralWeights_dotProduct_massActionDrift_single5]
  exact mul_ne_zero (by norm_num) hk8

/-- `cq3Literal cH2` is not globally conserved along `ozoneVectorField k` whenever `k 8 ≠ 0`. -/
theorem not_isConservedAlong_cq3Literal_of_rate_ne_zero {k : Fin 10 → ℝ} (hk8 : k 8 ≠ 0)
    (cH2 : ℝ) : ¬ IsConservedAlong (ozoneVectorField k) (cq3Literal cH2) :=
  fun h ↦ not_isConservedAt_cq3Literal_of_rate_ne_zero hk8 cH2 (h _)

/-- For every `cH2`, `cq3Literal cH2` is not conserved along `ozoneVectorField socalRates`. -/
theorem not_isConservedAlong_cq3Literal_socal (cH2 : ℝ) :
    ¬ IsConservedAlong (ozoneVectorField socalRates) (cq3Literal cH2) := by
  have hk8 : 0 < (ozoneNetwork socalRates).rate 8 := socalRates_hasPosRates 8
  rw [ozoneNetwork_rate] at hk8
  exact not_isConservedAlong_cq3Literal_of_rate_ne_zero hk8.ne' cH2

/-- Repaired `cq3Weights` balances 8 of 10 reactions and is conserved for matching rates. -/
theorem cq3_repaired_reaction_balance_and_conservation {k : Fin 10 → ℝ} (hk4 : k 4 ≠ 0)
    {cH2 : ℝ} (hc : cH2 = 6 - 12 * k 3 / k 4) :
    (∀ j : Fin 10, j ≠ 3 → j ≠ 4 →
      cq3Weights cH2 ⬝ᵥ (fun i ↦ ozoneStoichMatrixRing ℝ i j) = 0) ∧
      IsConservedAlong (ozoneVectorField k) (CQ3 cH2) :=
  ⟨fun _ hj3 hj4 ↦ cq3Weights_reaction_balance cH2 hj3 hj4,
    (cq3Weights_exact_conservation_of_rate_ratio hk4 hc).1⟩

end AtmosphericChemistryErratum

section Fluid2DErratum

private lemma p2x_witness (i : Fin 3) : p2x i fluid2DWitness = (![0, 1, 0] : Fin 3 → ℝ) i := by
  fin_cases i <;> (rw [p2x_apply, fluid2DWitness_apply]; simp [Matrix.cons_val_zero])

private lemma p2y_witness (i : Fin 3) : p2y i fluid2DWitness = (![0, 0, 1] : Fin 3 → ℝ) i := by
  fin_cases i <;> (rw [p2y_apply, fluid2DWitness_apply]; simp [Matrix.cons_val_zero])

/-- Moment of inertia `fluid2DI` at the non-degenerate incompressible `fluid2DWitness`. -/
theorem fluid2DI_witness : fluid2DI fluid2DWitness = 4 / 3 := by
  simp only [fluid2DI_apply, Fin.sum_univ_three, fluid2DBarX_apply, fluid2DBarY_apply,
    fluid2DXcm_apply, fluid2DYcm_apply, p2x_witness, p2y_witness, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Non-degeneracy and incompressibility at `fluid2DWitness`. -/
theorem fluid2DWitness_nondegenerate_incompressible :
    fluid2DA fluid2DWitness ≠ 0 ∧ fluid2DQ fluid2DWitness ≠ 0 ∧ fluid2DD fluid2DWitness = 0 :=
  ⟨fluid2DA_witness_ne_zero, fluid2DQ_witness_ne_zero, fluid2DD_witness⟩

/-- The right-hand side `E * A - L * ω - D * G` evaluates to `-4 / 3` at `fluid2DWitness`. -/
theorem fluid2DEALOmegaDG_witness :
    fluid2DE fluid2DWitness * fluid2DA fluid2DWitness -
        fluid2DL fluid2DWitness * fluid2DOmega fluid2DWitness -
        fluid2DD fluid2DWitness * fluid2DG fluid2DWitness = -(4 / 3 : ℝ) := by
  have hsyz := fluid2D_syzygy fluid2DWitness
  rw [fluid2DI_witness, fluid2DK_witness, mul_one] at hsyz; linarith

/-- Counterexample to `I * K = E * A - L * ω - D * G` at `fluid2DWitness` (`4 / 3 ≠ -4 / 3`). -/
theorem fluid2D_literal_syzygy_false :
    fluid2DI fluid2DWitness * fluid2DK fluid2DWitness ≠
      fluid2DE fluid2DWitness * fluid2DA fluid2DWitness -
        fluid2DL fluid2DWitness * fluid2DOmega fluid2DWitness -
        fluid2DD fluid2DWitness * fluid2DG fluid2DWitness := by
  rw [fluid2DI_witness, fluid2DK_witness, fluid2DEALOmegaDG_witness]; norm_num

/-- Repaired signed syzygy `I * K = -(E * A - L * ω - D * G)` holds everywhere. -/
theorem fluid2D_repaired_syzygy (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DI z * fluid2DK z =
      -(fluid2DE z * fluid2DA z - fluid2DL z * fluid2DOmega z - fluid2DD z * fluid2DG z) :=
  fluid2D_syzygy z

end Fluid2DErratum

section Fluid3DErratum

/-- Non-degenerate incompressible 3D tetrahedron witness (`V = 1`, `Q = 6`, `D = 0`). -/
def fluid3DErrataWitness : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 3, -2]

/-- Definitional expansion of `fluid3DErrataWitness`. -/
theorem fluid3DErrataWitness_def : fluid3DErrataWitness = WithLp.toLp 2
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 3, -2] := by rfl

/-- Coordinate evaluation of `fluid3DErrataWitness`. -/
@[simp]
theorem fluid3DErrataWitness_apply (k : Fin 24) : fluid3DErrataWitness k =
    (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 3, -2] :
      Fin 24 → ℝ) k := by rfl

private lemma p3xW (i : Fin 4) : p3x i fluid3DErrataWitness = (![0, 1, 0, 0] : Fin 4 → ℝ) i := by
  fin_cases i <;> (rw [p3x_apply, fluid3DErrataWitness_apply]; simp [Matrix.cons_val_zero])
private lemma p3yW (i : Fin 4) : p3y i fluid3DErrataWitness = (![0, 0, 1, 0] : Fin 4 → ℝ) i := by
  fin_cases i <;> (rw [p3y_apply, fluid3DErrataWitness_apply]; simp [Matrix.cons_val_zero])
private lemma p3zW (i : Fin 4) : p3z i fluid3DErrataWitness = (![0, 0, 0, 1] : Fin 4 → ℝ) i := by
  fin_cases i <;> (rw [p3z_apply, fluid3DErrataWitness_apply]; simp [Matrix.cons_val_zero])
private lemma p3uW (i : Fin 4) : p3u i fluid3DErrataWitness = (![0, 1, 0, 1] : Fin 4 → ℝ) i := by
  fin_cases i <;> (rw [p3u_apply, fluid3DErrataWitness_apply]; simp [Matrix.cons_val_zero])
private lemma p3vW (i : Fin 4) : p3v i fluid3DErrataWitness = (![0, 0, 1, 3] : Fin 4 → ℝ) i := by
  fin_cases i <;> (rw [p3v_apply, fluid3DErrataWitness_apply]; simp [Matrix.cons_val_zero])
private lemma p3wW (i : Fin 4) : p3w i fluid3DErrataWitness = (![0, 1, 2, -2] : Fin 4 → ℝ) i := by
  fin_cases i <;> (rw [p3w_apply, fluid3DErrataWitness_apply]; simp [Matrix.cons_val_zero])

private lemma faceAreaW (i : Fin 4) (c : Fin 3) : faceAreaVec i fluid3DErrataWitness c =
    (![![-1, -1, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ) i c := by
  rw [faceAreaVec_apply]; fin_cases i <;> fin_cases c <;>
    simp only [p3xW, p3yW, p3zW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

private lemma velCrossW (i : Fin 4) (c : Fin 3) : velCrossVec i fluid3DErrataWitness c =
    (![![6, 3, 3], ![-8, 2, -1], ![3, -3, -3], ![-1, -2, 1]] : Fin 4 → Fin 3 → ℝ) i c := by
  rw [velCrossVec_apply]; fin_cases i <;> fin_cases c <;>
    simp only [p3uW, p3vW, p3wW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

/-- Signed volume `fluid3DV` at `fluid3DErrataWitness` equals `1`. -/
theorem fluid3DV_errataWitness : fluid3DV fluid3DErrataWitness = 1 := by
  rw [fluid3DV_apply, Fin.sum_univ_four]
  simp only [p3xW, p3yW, p3zW, faceAreaW, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; norm_num

/-- Constraint denominator `fluid3DQ` at `fluid3DErrataWitness` equals `6`. -/
theorem fluid3DQ_errataWitness : fluid3DQ fluid3DErrataWitness = 6 := by
  rw [fluid3DQ_apply]
  simp only [p3xW, p3yW, p3zW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Volume divergence `fluid3DD` at `fluid3DErrataWitness` equals `0` (incompressibility). -/
theorem fluid3DD_errataWitness : fluid3DD fluid3DErrataWitness = 0 := by
  rw [fluid3DD_apply, Fin.sum_univ_four]
  simp only [p3uW, p3vW, p3wW, faceAreaW, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; norm_num

/-- Non-degeneracy and incompressibility at `fluid3DErrataWitness`. -/
theorem fluid3DErrataWitness_nondegenerate_incompressible :
    fluid3DV fluid3DErrataWitness ≠ 0 ∧ fluid3DQ fluid3DErrataWitness ≠ 0 ∧
      fluid3DD fluid3DErrataWitness = 0 := by
  rw [fluid3DV_errataWitness, fluid3DQ_errataWitness, fluid3DD_errataWitness]; norm_num

/-- Literal printed definition of `ω_x` using `- w₂ A^y₁` instead of `- w₂ A^y₂`. -/
def fluid3DOmegaXLiteral (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3v 0 z * faceAreaVec 0 z 2 - p3w 0 z * faceAreaVec 0 z 1) +
    (p3v 1 z * faceAreaVec 1 z 2 - p3w 1 z * faceAreaVec 0 z 1) +
    (p3v 2 z * faceAreaVec 2 z 2 - p3w 2 z * faceAreaVec 2 z 1) +
    (p3v 3 z * faceAreaVec 3 z 2 - p3w 3 z * faceAreaVec 3 z 1)

/-- Definitional expansion of `fluid3DOmegaXLiteral`. -/
theorem fluid3DOmegaXLiteral_def : fluid3DOmegaXLiteral = fun z ↦
    (p3v 0 z * faceAreaVec 0 z 2 - p3w 0 z * faceAreaVec 0 z 1) +
      (p3v 1 z * faceAreaVec 1 z 2 - p3w 1 z * faceAreaVec 0 z 1) +
      (p3v 2 z * faceAreaVec 2 z 2 - p3w 2 z * faceAreaVec 2 z 1) +
      (p3v 3 z * faceAreaVec 3 z 2 - p3w 3 z * faceAreaVec 3 z 1) := by rfl

/-- Pointwise evaluation of `fluid3DOmegaXLiteral`. -/
@[simp]
theorem fluid3DOmegaXLiteral_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DOmegaXLiteral z =
    (p3v 0 z * faceAreaVec 0 z 2 - p3w 0 z * faceAreaVec 0 z 1) +
      (p3v 1 z * faceAreaVec 1 z 2 - p3w 1 z * faceAreaVec 0 z 1) +
      (p3v 2 z * faceAreaVec 2 z 2 - p3w 2 z * faceAreaVec 2 z 1) +
      (p3v 3 z * faceAreaVec 3 z 2 - p3w 3 z * faceAreaVec 3 z 1) := by rfl

/-- Literal printed definition of `ω_y` using `- u₂ A^z₁` instead of `- u₂ A^z₂`. -/
def fluid3DOmegaYLiteral (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3w 0 z * faceAreaVec 0 z 0 - p3u 0 z * faceAreaVec 0 z 2) +
    (p3w 1 z * faceAreaVec 1 z 0 - p3u 1 z * faceAreaVec 0 z 2) +
    (p3w 2 z * faceAreaVec 2 z 0 - p3u 2 z * faceAreaVec 2 z 2) +
    (p3w 3 z * faceAreaVec 3 z 0 - p3u 3 z * faceAreaVec 3 z 2)

/-- Definitional expansion of `fluid3DOmegaYLiteral`. -/
theorem fluid3DOmegaYLiteral_def : fluid3DOmegaYLiteral = fun z ↦
    (p3w 0 z * faceAreaVec 0 z 0 - p3u 0 z * faceAreaVec 0 z 2) +
      (p3w 1 z * faceAreaVec 1 z 0 - p3u 1 z * faceAreaVec 0 z 2) +
      (p3w 2 z * faceAreaVec 2 z 0 - p3u 2 z * faceAreaVec 2 z 2) +
      (p3w 3 z * faceAreaVec 3 z 0 - p3u 3 z * faceAreaVec 3 z 2) := by rfl

/-- Pointwise evaluation of `fluid3DOmegaYLiteral`. -/
@[simp]
theorem fluid3DOmegaYLiteral_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DOmegaYLiteral z =
    (p3w 0 z * faceAreaVec 0 z 0 - p3u 0 z * faceAreaVec 0 z 2) +
      (p3w 1 z * faceAreaVec 1 z 0 - p3u 1 z * faceAreaVec 0 z 2) +
      (p3w 2 z * faceAreaVec 2 z 0 - p3u 2 z * faceAreaVec 2 z 2) +
      (p3w 3 z * faceAreaVec 3 z 0 - p3u 3 z * faceAreaVec 3 z 2) := by rfl

/-- Literal printed definition of `K_{zy}` duplicating `∑ y_i B^z_i` instead of `∑ z_i B^y_i`. -/
def fluid3DKzyLiteral (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, p3y i z * velCrossVec i z 2

/-- Definitional expansion of `fluid3DKzyLiteral`. -/
theorem fluid3DKzyLiteral_def :
    fluid3DKzyLiteral = fun z ↦ ∑ i : Fin 4, p3y i z * velCrossVec i z 2 := by rfl

/-- Pointwise evaluation of `fluid3DKzyLiteral`. -/
@[simp]
theorem fluid3DKzyLiteral_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKzyLiteral z = ∑ i : Fin 4, p3y i z * velCrossVec i z 2 := by rfl

/-- The literal printed `K_{zy}` equals `K_{yz}` (`fluid3DKyz`). -/
theorem fluid3DKzyLiteral_eq_fluid3DKyz (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKzyLiteral z = fluid3DKyz z := by rw [fluid3DKzyLiteral_apply, fluid3DKyz_apply]

/-- Counterexample showing `fluid3DOmegaXLiteral ≠ fluid3DOmegaX` (`2 ≠ 1`). -/
theorem fluid3DOmegaXLiteral_ne_fluid3DOmegaX :
    fluid3DOmegaXLiteral fluid3DErrataWitness ≠ fluid3DOmegaX fluid3DErrataWitness := by
  rw [fluid3DOmegaXLiteral_apply, fluid3DOmegaX_apply, Fin.sum_univ_four]
  simp only [p3vW, p3wW, faceAreaW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Counterexample showing `fluid3DOmegaYLiteral ≠ fluid3DOmegaY` (`1 ≠ 0`). -/
theorem fluid3DOmegaYLiteral_ne_fluid3DOmegaY :
    fluid3DOmegaYLiteral fluid3DErrataWitness ≠ fluid3DOmegaY fluid3DErrataWitness := by
  rw [fluid3DOmegaYLiteral_apply, fluid3DOmegaY_apply, Fin.sum_univ_four]
  simp only [p3uW, p3wW, faceAreaW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Counterexample showing `fluid3DKzyLiteral ≠ fluid3DKzy` (`-3 ≠ -2`). -/
theorem fluid3DKzyLiteral_ne_fluid3DKzy :
    fluid3DKzyLiteral fluid3DErrataWitness ≠ fluid3DKzy fluid3DErrataWitness := by
  rw [fluid3DKzyLiteral_apply, fluid3DKzy_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [p3yW, p3zW, velCrossW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end Fluid3DErratum

end Papers.arxiv_2305_19525
