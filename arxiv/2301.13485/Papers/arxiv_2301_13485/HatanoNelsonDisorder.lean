module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayan Banerjee, Rimika Jaiswal, Madhusudan
   Manjunath, Awadhesh Narayan, "A Tropical Geometric Approach To Exceptional Points",
   arXiv:2301.13485 (v3), https://arxiv.org/abs/2301.13485v3, DOI:
   https://doi.org/10.1073/pnas.2302572120. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2301_13485.TropicalCharacterization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Disordered Hatano–Nelson Model, Tropical Universality, and Eigenmode Holonomy

Four-site Hatano–Nelson Hamiltonian, scaling-disordered family, tropical homotopy universality,
anisotropic exceptional-point sections, and Riemann-sheet eigenmode holonomy of
`arXiv:2301.13485v3` under standard Lean axioms.

## Main declarations
* `disorderedHatanoNelson`, `hatanoNelson4`, `charpoly_disorderedHatanoNelson`
* `tropicalEval_disorderedHatanoNelson_eq`,
  `exceptionalPointOrder_disorderedHatanoNelson_generic`,
  `hatanoNelsonDisorderHomotopy_universality`,
  `disorderedHatanoNelson_zero_disorder_counterexample`
* `disorderedHatanoNelson_theta_zero_phi_pi_div_four`,
  `disorderedHatanoNelson_theta_zero_phi_zero`,
  `disorderedHatanoNelson_theta_pi_div_four_phi_zero`
* `epHolonomyBranch`, `epHolonomyPerm`, `epHolonomyBranch_add_two_pi`, `orderOf_epHolonomyPerm`,
  `epHolonomyBranch_disorder_rescale`, `disorderedHatanoNelsonAtLoop`,
  `disorderedHatanoNelson_ep4_loop_holonomy`, `disorderedHatanoNelson_ep3_loop_holonomy`,
  `disorderedHatanoNelson_ep2_loop_holonomy`, `epPetalBranch`,
  `disorderedHatanoNelsonAtTouchLoop`, `disorderedHatanoNelson_ep4_touch_petal_holonomy`,
  `disorderedHatanoNelson_ep3_touch_petal_holonomy`,
  `disorderedHatanoNelson_ep2_touch_petal_holonomy`

## Source correspondence
* `main.tex` (`arXiv:2301.13485v3`):
  * Lines 195–198 (Fig. 4): `disorderedHatanoNelson_theta_*`,
    `hatanoNelson4_anisotropic_ep_orders`, `epHolonomyBranch`, `epHolonomyPerm`,
    `epHolonomyBranch_add_two_pi`, `disorderedHatanoNelson_ep4_loop_holonomy`,
    `disorderedHatanoNelson_ep3_loop_holonomy`, `disorderedHatanoNelson_ep2_loop_holonomy`,
    `epPetalBranch`, `disorderedHatanoNelson_ep4_touch_petal_holonomy`,
    `disorderedHatanoNelson_ep3_touch_petal_holonomy`,
    `disorderedHatanoNelson_ep2_touch_petal_holonomy`.
  * Lines 247–271 (Eqs. (11)–(12)): `hnDelta`, `hnCapDelta`, `hnEta`, `disorderedHatanoNelson`,
    `hatanoNelson4`, `hatanoNelson4_eq_add_companion`, `charpoly_disorderedHatanoNelson`.
  * Lines 273–280 (Eq. (13), universality, holonomy): `tropicalEval_disorderedHatanoNelson_eq`,
    `exceptionalPointOrder_disorderedHatanoNelson_generic`,
    `hatanoNelsonDisorderHomotopy_universality`, `orderOf_epHolonomyPerm`,
    `epHolonomyBranch_disorder_rescale`.

## Formalization Notes
* `main.tex` (`arXiv:2301.13485v3`), lines 262–280 (Eqs. (12)–(13)):
  `main.tex` describes `a, b, c, [d,] m, n` as arbitrary real disorder parameters, whereas
  Eq. (13) and straight-line homotopy invariance require `c, d, n ≠ 0` (respectively
  `0 < c, d, n`); see `disorderedHatanoNelson_zero_disorder_counterexample` (`c = 0` yields EP-2
  and `c = -1` hits `c = 0` at `s = 1 / 2`).
-/

public section
namespace Papers.arxiv_2301_13485
open Filter Topology Polynomial
open scoped Polynomial Matrix

/-! ### Four-site Hatano–Nelson and scaling-disordered Hamiltonians -/

/-- Radial perturbation polynomial `δ(r) = (cos θ cos φ) r` in `ℂ[r]`. -/
noncomputable def hnDelta (θ φ : ℝ) : ℂ[X] := C ((Real.cos θ * Real.cos φ : ℝ) : ℂ) * X
theorem hnDelta_def (θ φ : ℝ) : hnDelta θ φ = C ((Real.cos θ * Real.cos φ : ℝ) : ℂ) * X := by rfl

/-- Radial upper-corner perturbation polynomial `Δ(r) = (cos θ sin φ) r` in `ℂ[r]`. -/
noncomputable def hnCapDelta (θ φ : ℝ) : ℂ[X] := C ((Real.cos θ * Real.sin φ : ℝ) : ℂ) * X
theorem hnCapDelta_def (θ φ : ℝ) :
    hnCapDelta θ φ = C ((Real.cos θ * Real.sin φ : ℝ) : ℂ) * X := by rfl

/-- Radial next-to-corner perturbation polynomial `η(r) = (sin θ) r` in `ℂ[r]`. -/
noncomputable def hnEta (θ : ℝ) : ℂ[X] := C ((Real.sin θ : ℝ) : ℂ) * X
theorem hnEta_def (θ : ℝ) : hnEta θ = C ((Real.sin θ : ℝ) : ℂ) * X := by rfl

/-- Four-site Hatano–Nelson Hamiltonian with scaling disorder `(a, b, c, d, m, n)`. -/
noncomputable def disorderedHatanoNelson (a b c d m n θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ[X] :=
  let δ := hnDelta θ φ
  Matrix.of ![![0, C (a : ℂ) * δ, hnEta θ, hnCapDelta θ φ],
    ![(C 2 + δ) * C (c : ℂ), 0, δ * C (b : ℂ), 0],
    ![0, (C 2 + δ) * C (d : ℂ), 0, δ * C (m : ℂ)], ![0, 0, (C 2 + δ) * C (n : ℂ), 0]]
theorem disorderedHatanoNelson_def (a b c d m n θ φ : ℝ) :
    disorderedHatanoNelson a b c d m n θ φ = Matrix.of
      ![![0, C (a : ℂ) * hnDelta θ φ, hnEta θ, hnCapDelta θ φ],
        ![(C 2 + hnDelta θ φ) * C (c : ℂ), 0, hnDelta θ φ * C (b : ℂ), 0],
        ![0, (C 2 + hnDelta θ φ) * C (d : ℂ), 0, hnDelta θ φ * C (m : ℂ)],
        ![0, 0, (C 2 + hnDelta θ φ) * C (n : ℂ), 0]] := by rfl

/-- Clean four-site Hatano–Nelson Hamiltonian with unit hopping scales. -/
noncomputable def hatanoNelson4 (θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ[X] :=
  disorderedHatanoNelson 1 1 1 1 1 1 θ φ
theorem hatanoNelson4_def (θ φ : ℝ) :
    hatanoNelson4 θ φ = disorderedHatanoNelson 1 1 1 1 1 1 θ φ := by rfl
theorem hatanoNelson4_eq_matrix (θ φ : ℝ) :
    hatanoNelson4 θ φ = Matrix.of ![![0, hnDelta θ φ, hnEta θ, hnCapDelta θ φ],
      ![C 2 + hnDelta θ φ, 0, hnDelta θ φ, 0], ![0, C 2 + hnDelta θ φ, 0, hnDelta θ φ],
      ![0, 0, C 2 + hnDelta θ φ, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hatanoNelson4_def, disorderedHatanoNelson_def]

/-- Weighted lower-shift companion summand of `hatanoNelson4`. -/
noncomputable def hatanoNelsonLowerCompanion (θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ[X] :=
  Matrix.of ![![0, 0, hnEta θ, hnCapDelta θ φ], ![C 2 + hnDelta θ φ, 0, 0, 0],
    ![0, C 2 + hnDelta θ φ, 0, 0], ![0, 0, C 2 + hnDelta θ φ, 0]]
theorem hatanoNelsonLowerCompanion_def (θ φ : ℝ) :
    hatanoNelsonLowerCompanion θ φ = Matrix.of ![![0, 0, hnEta θ, hnCapDelta θ φ],
      ![C 2 + hnDelta θ φ, 0, 0, 0], ![0, C 2 + hnDelta θ φ, 0, 0],
      ![0, 0, C 2 + hnDelta θ φ, 0]] := by rfl

/-- Upper-shift superdiagonal perturbation summand of `hatanoNelson4`. -/
noncomputable def hatanoNelsonUpperShift (θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ[X] :=
  Matrix.of ![![0, hnDelta θ φ, 0, 0], ![0, 0, hnDelta θ φ, 0],
    ![0, 0, 0, hnDelta θ φ], ![0, 0, 0, 0]]
theorem hatanoNelsonUpperShift_def (θ φ : ℝ) :
    hatanoNelsonUpperShift θ φ = Matrix.of ![![0, hnDelta θ φ, 0, 0], ![0, 0, hnDelta θ φ, 0],
      ![0, 0, 0, hnDelta θ φ], ![0, 0, 0, 0]] := by rfl

/-- Decomposition of `hatanoNelson4` into lower-companion plus upper-shift matrices. -/
theorem hatanoNelson4_eq_add_companion (θ φ : ℝ) :
    hatanoNelson4 θ φ = hatanoNelsonLowerCompanion θ φ + hatanoNelsonUpperShift θ φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hatanoNelson4_eq_matrix, hatanoNelsonLowerCompanion_def, hatanoNelsonUpperShift_def]

/-! ### Exact characteristic polynomial and valuation helpers -/

/-- Exact characteristic polynomial of `disorderedHatanoNelson a b c d m n θ φ` in `(ℂ[r])[λ]`. -/
theorem charpoly_disorderedHatanoNelson (a b c d m n θ φ : ℝ) :
    (disorderedHatanoNelson a b c d m n θ φ).charpoly = X ^ 4 -
      C (C ((a * c + b * d + m * n : ℝ) : ℂ) * hnDelta θ φ * (C 2 + hnDelta θ φ)) * X ^ 2 -
      C (C ((c * d : ℝ) : ℂ) * (C 2 + hnDelta θ φ) ^ 2 * hnEta θ) * X +
      C (C ((a * c * m * n : ℝ) : ℂ) * hnDelta θ φ ^ 2 * (C 2 + hnDelta θ φ) ^ 2 -
        C ((c * d * n : ℝ) : ℂ) * (C 2 + hnDelta θ φ) ^ 3 * hnCapDelta θ φ) := by
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, disorderedHatanoNelson_def, Fin.succAbove]; ring

/-- Exact characteristic polynomial of `hatanoNelson4`. -/
theorem charpoly_hatanoNelson4 (θ φ : ℝ) :
    (hatanoNelson4 θ φ).charpoly = X ^ 4 - C (C 3 * hnDelta θ φ * (C 2 + hnDelta θ φ)) * X ^ 2 -
      C ((C 2 + hnDelta θ φ) ^ 2 * hnEta θ) * X +
      C (hnDelta θ φ ^ 2 * (C 2 + hnDelta θ φ) ^ 2 -
        (C 2 + hnDelta θ φ) ^ 3 * hnCapDelta θ φ) := by
  rw [hatanoNelson4_def, charpoly_disorderedHatanoNelson]; norm_num

private noncomputable abbrev pVal := TauCeti.puiseuxField.addVal ℂ
private noncomputable abbrev pChar (a b c d m n θ φ : ℝ) :=
  puiseuxCharpoly (disorderedHatanoNelson a b c d m n θ φ)
private theorem cos0_ne : Real.cos 0 ≠ 0 := by simp
private theorem cos4_ne : Real.cos (Real.pi / 4) ≠ 0 := Real.cos_pi_div_four.symm ▸ by positivity
private theorem sin4_ne : Real.sin (Real.pi / 4) ≠ 0 := Real.sin_pi_div_four.symm ▸ by positivity

private theorem charpoly_disorderedHN_coeffs (a b c d m n θ φ : ℝ) :
    let H := disorderedHatanoNelson a b c d m n θ φ
    H.charpoly.coeff 4 = 1 ∧ H.charpoly.coeff 3 = 0 ∧
      H.charpoly.coeff 2 =
        -(C ((a * c + b * d + m * n : ℝ) : ℂ) * hnDelta θ φ * (C 2 + hnDelta θ φ)) ∧
      H.charpoly.coeff 1 = -(C ((c * d : ℝ) : ℂ) * (C 2 + hnDelta θ φ) ^ 2 * hnEta θ) ∧
      H.charpoly.coeff 0 =
        C ((a * c * m * n : ℝ) : ℂ) * hnDelta θ φ ^ 2 * (C 2 + hnDelta θ φ) ^ 2 -
          C ((c * d * n : ℝ) : ℂ) * (C 2 + hnDelta θ φ) ^ 3 * hnCapDelta θ φ := by
  dsimp only; rw [charpoly_disorderedHatanoNelson]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
private theorem tropicalTopEval_pChar_eq (a b c d m n θ φ ω : ℝ) :
    let p := pChar a b c d m n θ φ; let v := pVal.castReal
    tropicalTopEval v p ω = min (min (((4 * ω : ℝ) : WithTop ℝ)) (tropicalTerm v p ω 2))
      (min (tropicalTerm v p ω 1) (tropicalTerm v p ω 0)) := by
  intro p v; have ht4 : tropicalTerm v p ω 4 = ((4 * ω : ℝ) : WithTop ℝ) := by
    rw [tropicalTerm_apply, coeff_puiseuxCharpoly,
      (charpoly_disorderedHN_coeffs a b c d m n θ φ).1, map_one, v.map_one, zero_add,
      nsmul_eq_mul, Nat.cast_ofNat]
  refine le_antisymm
    (le_min (le_min ((tropicalTopEval_le v p ω 4).trans_eq ht4) (tropicalTopEval_le v p ω 2))
      (le_min (tropicalTopEval_le v p ω 1) (tropicalTopEval_le v p ω 0))) ?_
  rw [le_tropicalTopEval_iff]; intro i hi
  rw [mem_support_iff, coeff_puiseuxCharpoly, ne_eq, polyToPuiseux_eq_zero_iff] at hi
  rcases i with _ | _ | _ | _ | _ | k
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact absurd (charpoly_disorderedHN_coeffs a b c d m n θ φ).2.1 hi
  · rw [ht4]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  · have hdeg : (disorderedHatanoNelson a b c d m n θ φ).charpoly.natDegree = 4 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact absurd (coeff_eq_zero_of_natDegree_lt (by omega)) hi
private theorem le_tropicalTerm_of_eval_zero {H : Matrix (Fin 4) (Fin 4) ℂ[X]} {i : ℕ}
    (hf0 : (H.charpoly.coeff i).eval 0 = 0) (ω : ℝ) :
    (((i : ℝ) * ω + 1 : ℝ) : WithTop ℝ) ≤
      tropicalTerm pVal.castReal (puiseuxCharpoly H) ω i := by
  rw [tropicalTerm_apply, coeff_puiseuxCharpoly, nsmul_eq_mul, add_comm ((i : ℝ) * ω) 1,
    WithTop.coe_add]
  set f := H.charpoly.coeff i; refine add_le_add ?_ le_rfl
  by_cases hf : f = 0; · simp [hf]
  rw [AddValuation.castReal_apply, addVal_polyToPuiseux_of_ne_zero hf, WithTop.map_coe,
    WithTop.coe_le_coe]
  have htr : f.coeff f.natTrailingDegree ≠ 0 := trailingCoeff_ne_zero.mpr hf
  have hc0 : f.coeff 0 = 0 := (coeff_zero_eq_eval_zero f).trans hf0
  exact_mod_cast (show 1 ≤ f.natTrailingDegree by
    by_contra hlt; exact htr ((show f.natTrailingDegree = 0 by omega) ▸ hc0))
private theorem tropicalTerm_of_addVal_eq_nat {p : (TauCeti.puiseuxField ℂ)[X]} {i k : ℕ}
    (hv : pVal (p.coeff i) = (k : WithTop ℚ)) (ω : ℝ) :
    tropicalTerm pVal.castReal p ω i = (((i : ℝ) * ω + (k : ℝ) : ℝ) : WithTop ℝ) := by
  have hv' : pVal (p.coeff i) = ((k : ℚ) : WithTop ℚ) := by simpa using hv
  rw [tropicalTerm_apply, AddValuation.castReal_apply, hv', WithTop.map_coe, nsmul_eq_mul,
    ← WithTop.coe_add, Rat.cast_natCast, add_comm]
private theorem addVal_C_mul_X_add_sq {c : ℂ} (hc : c ≠ 0) (q : ℂ[X]) :
    pVal (polyToPuiseux (C c * X + X ^ 2 * q)) = 1 :=
  addVal_polyToPuiseux_eq_one_of_coeff (by simp) (by simpa [coeff_X_pow_mul'] using hc)
private theorem addVal_C_mul_X_sq_add_cube {c : ℂ} (hc : c ≠ 0) (q : ℂ[X]) :
    pVal (polyToPuiseux (C c * X ^ 2 + X ^ 3 * q)) = 2 :=
  addVal_polyToPuiseux_eq_two_of_coeff (by simp [coeff_X_pow])
    (by simp [coeff_X_pow_mul', coeff_X_pow]) (by simpa [coeff_X_pow_mul', coeff_X_pow] using hc)
private theorem addVal_coeff_two_disorderedHN {a b c d m n θ φ : ℝ}
    (hsum : a * c + b * d + m * n ≠ 0) (hcosθ : Real.cos θ ≠ 0) (hcosφ : Real.cos φ ≠ 0) :
    pVal ((pChar a b c d m n θ φ).coeff 2) = 1 := by
  set s := a * c + b * d + m * n; set α := Real.cos θ * Real.cos φ
  rw [coeff_puiseuxCharpoly, (charpoly_disorderedHN_coeffs a b c d m n θ φ).2.2.1,
    show -(C (s : ℂ) * hnDelta θ φ * (C 2 + hnDelta θ φ)) =
      C ((-2 * s * α : ℝ) : ℂ) * X + X ^ 2 * C ((-(s * α ^ 2) : ℝ) : ℂ) by
      rw [hnDelta_def]; dsimp only [α]; push_cast; simp only [map_neg, map_mul, map_pow]; ring]
  exact addVal_C_mul_X_add_sq (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) hsum) (mul_ne_zero hcosθ hcosφ))) _
private theorem addVal_coeff_one_disorderedHN {a b c d m n θ φ : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    pVal ((pChar a b c d m n θ φ).coeff 1) = 1 := by
  set α := Real.cos θ * Real.cos φ
  rw [coeff_puiseuxCharpoly, (charpoly_disorderedHN_coeffs a b c d m n θ φ).2.2.2.1,
    show -(C ((c * d : ℝ) : ℂ) * (C 2 + hnDelta θ φ) ^ 2 * hnEta θ) =
      C ((-4 * (c * d) * Real.sin θ : ℝ) : ℂ) * X +
        X ^ 2 * (-(C ((c * d * α * Real.sin θ : ℝ) : ℂ) * (C 4 + hnDelta θ φ))) by
      rw [hnDelta_def, hnEta_def]; dsimp only [α]; push_cast
      simp only [map_neg, map_mul, map_ofNat]; ring]
  exact addVal_C_mul_X_add_sq (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hc hd)) hsinθ)) _
private theorem addVal_coeff_zero_disorderedHN_eq_one {a b c d m n θ φ : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    pVal ((pChar a b c d m n θ φ).coeff 0) = 1 := by
  set α := Real.cos θ * Real.cos φ; set β := Real.cos θ * Real.sin φ; set δ := hnDelta θ φ
  rw [coeff_puiseuxCharpoly, (charpoly_disorderedHN_coeffs a b c d m n θ φ).2.2.2.2,
    show C ((a * c * m * n : ℝ) : ℂ) * δ ^ 2 * (C 2 + δ) ^ 2 -
        C ((c * d * n : ℝ) : ℂ) * (C 2 + δ) ^ 3 * hnCapDelta θ φ =
      C ((-8 * (c * d * n) * β : ℝ) : ℂ) * X +
        X ^ 2 * (C ((a * c * m * n * α ^ 2 : ℝ) : ℂ) * (C 2 + δ) ^ 2 -
          C ((c * d * n * α * β : ℝ) : ℂ) * (C 12 + C 6 * δ + δ ^ 2)) by
      dsimp only [δ, α, β]; rw [hnDelta_def, hnCapDelta_def]; push_cast
      simp only [map_neg, map_mul, map_pow, map_ofNat]; ring]
  exact addVal_C_mul_X_add_sq (Complex.ofReal_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hc hd) hn)) (mul_ne_zero hcosθ hsinφ))) _
private theorem addVal_coeff_zero_disorderedHN_eq_two {a b c d m n θ : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) (hcosθ : Real.cos θ ≠ 0) :
    pVal ((pChar a b c d m n θ 0).coeff 0) = 2 := by
  set u := a * c * m * n
  rw [coeff_puiseuxCharpoly, (charpoly_disorderedHN_coeffs a b c d m n θ 0).2.2.2.2,
    show C (u : ℂ) * hnDelta θ 0 ^ 2 * (C 2 + hnDelta θ 0) ^ 2 -
        C ((c * d * n : ℝ) : ℂ) * (C 2 + hnDelta θ 0) ^ 3 * hnCapDelta θ 0 =
      C ((4 * u * Real.cos θ ^ 2 : ℝ) : ℂ) * X ^ 2 +
        X ^ 3 * (C ((u * Real.cos θ ^ 3 : ℝ) : ℂ) * (C 4 + hnDelta θ 0)) by
      rw [hnDelta_def, hnCapDelta_def, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; push_cast
      simp only [map_zero, zero_mul, mul_zero, sub_zero, map_mul, map_pow, map_ofNat]; ring]
  exact addVal_C_mul_X_sq_add_cube (Complex.ofReal_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) hm) hn))
    (pow_ne_zero 2 hcosθ))) _
private theorem diffAt_on {f : ℝ → ℝ} {U : Set ℝ} {ω₀ v₀ s : ℝ} (hU : U ∈ 𝓝 ω₀)
    (heq : ∀ ω ∈ U, f ω = v₀ + s * ω) : DifferentiableAt ℝ f ω₀ :=
  (((hasDerivAt_id' ω₀).const_mul s).const_add v₀).differentiableAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem hU heq)
private theorem not_diffAt_kink {f : ℝ → ℝ} {U₁ U₂ : Set ℝ} {ω₀ v₁ s₁ v₂ s₂ : ℝ} (hs : s₁ ≠ s₂)
    (hU₁ : U₁ ∈ 𝓝[<] ω₀) (h1 : ∀ ω ∈ U₁, f ω = v₁ + s₁ * ω) (h10 : f ω₀ = v₁ + s₁ * ω₀)
    (hU₂ : U₂ ∈ 𝓝[>] ω₀) (h2 : ∀ ω ∈ U₂, f ω = v₂ + s₂ * ω) (h20 : f ω₀ = v₂ + s₂ * ω₀) :
    ¬ DifferentiableAt ℝ f ω₀ := fun hf ↦ by
  have hd : ∀ (s : Set ℝ) (v c : ℝ), UniqueDiffWithinAt ℝ s ω₀ →
      (∀ᶠ ω in 𝓝[s] ω₀, f ω = v + c * ω) → f ω₀ = v + c * ω₀ → deriv f ω₀ = c :=
    fun s v c hu hev h0 ↦ by
      have hg := (((hasDerivAt_id' ω₀).const_mul c).const_add v).hasDerivWithinAt (s := s)
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        (hu.eq hf.hasDerivAt.hasDerivWithinAt (hg.congr_of_eventuallyEq hev h0))
  have hl := hd _ v₁ s₁ (uniqueDiffWithinAt_Iio ω₀) (Filter.eventually_of_mem hU₁ h1) h10
  have hr := hd _ v₂ s₂ (uniqueDiffWithinAt_Ioi ω₀) (Filter.eventually_of_mem hU₂ h2) h20
  exact hs (hl.symm.trans hr)
private theorem not_differentiableAt_min_four_mul_iff (r ω₀ : ℝ) :
    ¬ DifferentiableAt ℝ (fun ω : ℝ ↦ min (4 * ω) r) ω₀ ↔ ω₀ = r / 4 := by
  have hl : ∀ ω ≤ r / 4, min (4 * ω) r = 0 + 4 * ω := fun ω _ ↦ by
    rw [zero_add, min_eq_left (by linarith)]
  have hr : ∀ ω ≥ r / 4, min (4 * ω) r = r + 0 * ω := fun ω _ ↦ by
    rw [zero_mul, add_zero, min_eq_right (by linarith)]
  refine ⟨fun hnot ↦ ?_, fun h ↦ h ▸ not_diffAt_kink (by norm_num) self_mem_nhdsWithin
    (fun ω hω ↦ hl ω (le_of_lt hω)) (hl _ le_rfl) self_mem_nhdsWithin
    (fun ω hω ↦ hr ω (le_of_lt hω)) (hr _ le_rfl)⟩
  rcases lt_trichotomy ω₀ (r / 4) with hlt | heq | hgt
  · exact absurd (diffAt_on (Iio_mem_nhds hlt) fun ω hω ↦ hl ω (le_of_lt hω)) hnot
  · exact heq
  · exact absurd (diffAt_on (Ioi_mem_nhds hgt) fun ω hω ↦ hr ω (le_of_lt hω)) hnot
private theorem not_differentiableAt_min_four_one_two_iff (ω₀ : ℝ) :
    ¬ DifferentiableAt ℝ (fun ω : ℝ ↦ min (4 * ω) (min (ω + 1) 2)) ω₀ ↔
      ω₀ = 1 / 3 ∨ ω₀ = 1 := by
  let g : ℝ → ℝ := fun ω ↦ min (4 * ω) (min (ω + 1) 2)
  have hlt : ∀ ω ≤ 1 / 3, g ω = 0 + 4 * ω := fun ω _ ↦ by
    change min _ _ = _; rw [zero_add, min_eq_left (le_min (by linarith) (by linarith))]
  have hmid : ∀ ω, 1 / 3 ≤ ω → ω ≤ 1 → g ω = 1 + 1 * ω := fun ω _ _ ↦ by
    change min _ _ = _
    rw [min_eq_left (by linarith : ω + 1 ≤ 2), min_eq_right (by linarith : ω + 1 ≤ 4 * ω)]; ring
  have hgt : ∀ ω, 1 ≤ ω → g ω = 2 + 0 * ω := fun ω _ ↦ by
    change min _ _ = _; rw [zero_mul, add_zero, min_eq_right (by linarith : (2 : ℝ) ≤ ω + 1),
      min_eq_right (by linarith : (2 : ℝ) ≤ 4 * ω)]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · rcases lt_trichotomy ω₀ (1 / 3) with h1 | rfl | h1
    · exact absurd (diffAt_on (Iio_mem_nhds h1) fun ω hω ↦ hlt ω (le_of_lt hω)) hnot
    · exact Or.inl rfl
    · rcases lt_trichotomy ω₀ 1 with h2 | rfl | h2
      · exact absurd (diffAt_on (Ioo_mem_nhds h1 h2) fun ω hω ↦
          hmid ω (le_of_lt hω.1) (le_of_lt hω.2)) hnot
      · exact Or.inr rfl
      · exact absurd (diffAt_on (Ioi_mem_nhds h2) fun ω hω ↦ hgt ω (le_of_lt hω)) hnot
  · rintro (rfl | rfl)
    · exact not_diffAt_kink (by norm_num) self_mem_nhdsWithin (fun ω hω ↦ hlt ω (le_of_lt hω))
        (hlt _ le_rfl) (Ioo_mem_nhdsGT (by norm_num : (1 / 3 : ℝ) < 1))
        (fun ω hω ↦ hmid ω (le_of_lt hω.1) (le_of_lt hω.2)) (hmid _ le_rfl (by norm_num))
    · exact not_diffAt_kink (by norm_num) (Ioo_mem_nhdsLT (by norm_num : (1 / 3 : ℝ) < 1))
        (fun ω hω ↦ hmid ω (le_of_lt hω.1) (le_of_lt hω.2)) (hmid _ (by norm_num) le_rfl)
        self_mem_nhdsWithin (fun ω hω ↦ hgt ω (le_of_lt hω)) (hgt _ le_rfl)

private theorem min_four_le_two_add_one {r : ℝ} (hr : r ≤ 2) (ω : ℝ) :
    min (4 * ω) r ≤ 2 * ω + 1 := by
  rcases le_total (4 * ω) r with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
private theorem min_four_one_le_add_one (ω : ℝ) : min (4 * ω) 1 ≤ ω + 1 := by
  rcases le_total (4 * ω) 1 with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
private theorem ep_of_min_four {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0) {q : ℚ}
    (hq : q ≠ 0) (heval : ∀ ω : ℝ, puiseuxTropicalEval p ω = min (4 * ω) (4 * (q : ℝ))) :
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = (q : ℝ)) ∧ nonzeroTropicalRootFinset p = {q} ∧
      HasNontrivialPuiseuxRoot p ∧ exceptionalPointOrder p = q.den := by
  have hroot : ∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = (q : ℝ) := fun ω₀ ↦ by
    rw [isPuiseuxTropicalRoot_iff_not_differentiableAt hp, funext heval,
      not_differentiableAt_min_four_mul_iff, mul_div_cancel_left₀ _ (by norm_num)]
  have hord := exceptionalPointOrder_of_unique_nonzero_tropicalRoot hp hq fun ω₀ _ ↦ hroot ω₀
  exact ⟨hroot, hord.1, (exists_nonzero_tropicalRoot_iff_hasNontrivialPuiseuxRoot hp).mp
    ⟨(q : ℝ), Rat.cast_ne_zero.mpr hq, (hroot q).mpr rfl⟩, hord.2⟩

/-! ### Disorder universality and tropical homotopy invariance -/

/-- Exact Puiseux valuations `(0, 1, 1, 1)` of `(coeff 4, coeff 2, coeff 1, coeff 0)` in the
generic scaling-disordered regime. -/
theorem coeff_addVal_disorderedHatanoNelson_generic {a b c d m n θ φ : ℝ}
    (hsum : a * c + b * d + m * n ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (hcosθ : Real.cos θ ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hcosφ : Real.cos φ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    let p := puiseuxCharpoly (disorderedHatanoNelson a b c d m n θ φ)
    let v := TauCeti.puiseuxField.addVal ℂ
    v (p.coeff 4) = 0 ∧ p.coeff 3 = 0 ∧
      v (p.coeff 2) = 1 ∧ v (p.coeff 1) = 1 ∧ v (p.coeff 0) = 1 := by
  dsimp only; refine ⟨?_, ?_, addVal_coeff_two_disorderedHN hsum hcosθ hcosφ,
    addVal_coeff_one_disorderedHN hc hd hsinθ,
    addVal_coeff_zero_disorderedHN_eq_one hc hd hn hcosθ hsinφ⟩
  · rw [coeff_puiseuxCharpoly, (charpoly_disorderedHN_coeffs a b c d m n θ φ).1, map_one,
      pVal.map_one]
  · rw [coeff_puiseuxCharpoly, (charpoly_disorderedHN_coeffs a b c d m n θ φ).2.1, map_zero]

private theorem puiseuxTropicalEval_disorderedHN_min_one (a b m : ℝ) {c d n θ φ : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0)
    (ω : ℝ) : puiseuxTropicalEval (pChar a b c d m n θ φ) ω = min (4 * ω) 1 := by
  let H := disorderedHatanoNelson a b c d m n θ φ
  have h2 := min_four_le_two_add_one (r := 1) (by norm_num) ω
  have h1 : min (4 * ω) 1 ≤ 1 * ω + 1 := by simpa using min_four_one_le_add_one ω
  apply WithTop.coe_injective
  rw [puiseuxTropicalEval_apply,
    ← tropicalTopEval_eq_coe_tropicalEval pVal.castReal (puiseuxCharpoly_ne_zero H) ω,
    tropicalTopEval_pChar_eq]
  have ht0 : tropicalTerm pVal.castReal (puiseuxCharpoly H) ω 0 = ((1 : ℝ) : WithTop ℝ) := by
    simpa only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] using
      tropicalTerm_of_addVal_eq_nat (k := 1)
        (addVal_coeff_zero_disorderedHN_eq_one hc hd hn hcosθ hsinφ) ω
  have ht2 := le_tropicalTerm_of_eval_zero (H := H) (i := 2) (by
    rw [(charpoly_disorderedHN_coeffs a b c d m n θ φ).2.2.1]; simp [hnDelta_def]) ω
  have ht1 := le_tropicalTerm_of_eval_zero (H := H) (i := 1) (by
    rw [(charpoly_disorderedHN_coeffs a b c d m n θ φ).2.2.2.1]; simp [hnDelta_def, hnEta_def]) ω
  simp only [Nat.cast_ofNat, Nat.cast_one] at ht2 ht1; rw [ht0]
  refine le_antisymm ?_
    (le_min (le_min (WithTop.coe_le_coe.mpr (min_le_left _ _))
        (le_trans (WithTop.coe_le_coe.mpr h2) ht2))
      (le_min (le_trans (WithTop.coe_le_coe.mpr h1) ht1)
        (WithTop.coe_le_coe.mpr (min_le_right _ _))))
  rw [WithTop.coe_min]
  exact le_min (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))

/-- **Disorder Universality of Tropicalization**: for `c, d, n ≠ 0` and `cos θ, sin φ ≠ 0`,
`puiseuxTropicalEval` of `disorderedHatanoNelson` equals `min(4ω, 2ω + 1, ω + 1, 1) = min(4ω, 1)`
and coincides with `hatanoNelson4`. -/
theorem tropicalEval_disorderedHatanoNelson_eq (a b m : ℝ) {c d n θ φ : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0)
    (ω : ℝ) :
    let p := puiseuxCharpoly (disorderedHatanoNelson a b c d m n θ φ)
    puiseuxTropicalEval p ω = min (min (4 * ω) (2 * ω + 1)) (min (ω + 1) 1) ∧
      puiseuxTropicalEval p ω = min (4 * ω) 1 ∧
      puiseuxTropicalEval p ω = puiseuxTropicalEval (puiseuxCharpoly (hatanoNelson4 θ φ)) ω := by
  intro p
  have hdis := puiseuxTropicalEval_disorderedHN_min_one a b m hc hd hn hcosθ hsinφ ω
  have hclean := puiseuxTropicalEval_disorderedHN_min_one 1 1 1
    one_ne_zero one_ne_zero one_ne_zero hcosθ hsinφ ω
  have hmin : min (min (4 * ω) (2 * ω + 1)) (min (ω + 1) 1) = min (4 * ω) 1 :=
    le_antisymm (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)))
      (le_min (le_min (min_le_left _ _) (min_four_le_two_add_one (by norm_num) ω))
        (le_min (min_four_one_le_add_one ω) (min_le_right _ _)))
  rw [hatanoNelson4_def]; exact ⟨hdis.trans hmin.symm, hdis, hdis.trans hclean.symm⟩

/-- **Universal Fourth-Order Exceptional Point under Scaling Disorder**: unique tropical root
`1 / 4` and exceptional point order `4`. -/
theorem exceptionalPointOrder_disorderedHatanoNelson_generic (a b m : ℝ) {c d n θ φ : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    let p := puiseuxCharpoly (disorderedHatanoNelson a b c d m n θ φ)
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 4) ∧ nonzeroTropicalRootFinset p = {1 / 4} ∧
      HasNontrivialPuiseuxRoot p ∧ exceptionalPointOrder p = 4 := by
  intro p; have h := ep_of_min_four (puiseuxCharpoly_ne_zero _) (q := 1 / 4) (by norm_num)
    fun ω ↦ (puiseuxTropicalEval_disorderedHN_min_one a b m hc hd hn hcosθ hsinφ ω).trans
      (by norm_num)
  exact ⟨fun ω₀ ↦ (h.1 ω₀).trans (by norm_num), h.2.1, h.2.2.1, h.2.2.2.trans (by simp)⟩

theorem exceptionalPointOrder_hatanoNelson4_generic {θ φ : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    let p := puiseuxCharpoly (hatanoNelson4 θ φ)
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 4) ∧ nonzeroTropicalRootFinset p = {1 / 4} ∧
      HasNontrivialPuiseuxRoot p ∧ exceptionalPointOrder p = 4 :=
  exceptionalPointOrder_disorderedHatanoNelson_generic 1 1 1
    one_ne_zero one_ne_zero one_ne_zero hcosθ hsinφ

/-- Straight-line disorder homotopy from `hatanoNelson4` (`s = 0`) to `disorderedHatanoNelson`
(`s = 1`). -/
noncomputable def hatanoNelsonDisorderHomotopy (a b c d m n θ φ s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ[X] :=
  disorderedHatanoNelson ((1 - s) + s * a) ((1 - s) + s * b) ((1 - s) + s * c)
    ((1 - s) + s * d) ((1 - s) + s * m) ((1 - s) + s * n) θ φ
theorem hatanoNelsonDisorderHomotopy_def (a b c d m n θ φ s : ℝ) :
    hatanoNelsonDisorderHomotopy a b c d m n θ φ s =
      disorderedHatanoNelson ((1 - s) + s * a) ((1 - s) + s * b) ((1 - s) + s * c)
        ((1 - s) + s * d) ((1 - s) + s * m) ((1 - s) + s * n) θ φ := by rfl
@[simp] theorem hatanoNelsonDisorderHomotopy_zero (a b c d m n θ φ : ℝ) :
    hatanoNelsonDisorderHomotopy a b c d m n θ φ 0 = hatanoNelson4 θ φ := by
  simp [hatanoNelsonDisorderHomotopy_def, hatanoNelson4_def]
@[simp] theorem hatanoNelsonDisorderHomotopy_one (a b c d m n θ φ : ℝ) :
    hatanoNelsonDisorderHomotopy a b c d m n θ φ 1 = disorderedHatanoNelson a b c d m n θ φ := by
  simp [hatanoNelsonDisorderHomotopy_def]
theorem hatanoNelsonDisorderHomotopy_eq_convex_comb (a b c d m n θ φ s : ℝ) :
    hatanoNelsonDisorderHomotopy a b c d m n θ φ s =
      C ((1 - s : ℝ) : ℂ) • hatanoNelson4 θ φ +
        C (s : ℂ) • disorderedHatanoNelson a b c d m n θ φ := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
    simp [hatanoNelsonDisorderHomotopy_def, hatanoNelson4_def, disorderedHatanoNelson_def,
      smul_eq_mul] <;> ring

/-- **Tropical Homotopy Invariance**: for `c, d, n > 0` and `cos θ, sin φ ≠ 0`, the tropical
polynomial, root set `{1 / 4}`, and order `4` are invariant across `s ∈ [0, 1]`. -/
theorem hatanoNelsonDisorderHomotopy_universality (a b m : ℝ) {c d n θ φ s : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < n) (hcosθ : Real.cos θ ≠ 0) (hsinφ : Real.sin φ ≠ 0)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let p := puiseuxCharpoly (hatanoNelsonDisorderHomotopy a b c d m n θ φ s)
    (∀ ω : ℝ, puiseuxTropicalEval p ω =
      puiseuxTropicalEval (puiseuxCharpoly (hatanoNelson4 θ φ)) ω) ∧
      nonzeroTropicalRootFinset p = {1 / 4} ∧ exceptionalPointOrder p = 4 := by
  have hpos : ∀ {x : ℝ}, 0 < x → (1 - s) + s * x ≠ 0 := fun hx ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0; · norm_num
    have := sub_nonneg.mpr hs.2; have := mul_pos hs0 hx; linarith
  have hord := exceptionalPointOrder_disorderedHatanoNelson_generic ((1 - s) + s * a)
    ((1 - s) + s * b) ((1 - s) + s * m) (hpos hc) (hpos hd) (hpos hn) hcosθ hsinφ
  exact ⟨fun ω ↦ (tropicalEval_disorderedHatanoNelson_eq _ _ _
    (hpos hc) (hpos hd) (hpos hn) hcosθ hsinφ ω).2.2, hord.2.1, hord.2.2.2⟩

/-- **Disorder-Vanishing & Negative-Scaling Counterexample**: Eqs. (12)–(13) fail over arbitrary
real disorder parameters when `c = 0` (`trop(p)(ω) = min(4ω, 2ω + 1)`, yielding EP-2 rather than
EP-4 even though `cos θ, sin θ, cos φ, sin φ ≠ 0`), and straight-line homotopy invariance fails when
`c = -1` at `s = 1 / 2 ∈ [0, 1]` where `(1 - s) + s * (-1) = 0`. -/
theorem disorderedHatanoNelson_zero_disorder_counterexample :
    let p0 := puiseuxCharpoly (disorderedHatanoNelson 1 1 0 1 1 1 (Real.pi / 4) (Real.pi / 4))
    let ph := puiseuxCharpoly
      (hatanoNelsonDisorderHomotopy 1 1 (-1) 1 1 1 (Real.pi / 4) (Real.pi / 4) (1 / 2))
    (∀ ω : ℝ, puiseuxTropicalEval p0 ω = min (4 * ω) (2 * ω + 1)) ∧
    exceptionalPointOrder p0 = 2 ∧
    hatanoNelsonDisorderHomotopy 1 1 (-1) 1 1 1 (Real.pi / 4) (Real.pi / 4) (1 / 2) =
      disorderedHatanoNelson 1 1 0 1 1 1 (Real.pi / 4) (Real.pi / 4) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    exceptionalPointOrder ph ≠ 4 := by
  intro p0 ph
  have hhom : hatanoNelsonDisorderHomotopy 1 1 (-1) 1 1 1 (Real.pi / 4) (Real.pi / 4) (1 / 2) =
      disorderedHatanoNelson 1 1 0 1 1 1 (Real.pi / 4) (Real.pi / 4) := by
    rw [hatanoNelsonDisorderHomotopy_def]; norm_num
  have hcp0 : (disorderedHatanoNelson 1 1 0 1 1 1 (Real.pi / 4) (Real.pi / 4)).charpoly =
      X ^ 4 - C (C 2 * hnDelta (Real.pi / 4) (Real.pi / 4) *
        (C 2 + hnDelta (Real.pi / 4) (Real.pi / 4))) * X ^ 2 := by
    rw [charpoly_disorderedHatanoNelson]; norm_num
  have hc2 : pVal (p0.coeff 2) = 1 :=
    addVal_coeff_two_disorderedHN (by norm_num) cos4_ne cos4_ne
  have hc1 : p0.coeff 1 = 0 := by
    dsimp only [p0]; rw [coeff_puiseuxCharpoly, hcp0, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]; norm_num
  have hc0 : p0.coeff 0 = 0 := by
    dsimp only [p0]; rw [coeff_puiseuxCharpoly, hcp0, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]; norm_num
  have hp0 : p0 ≠ 0 := puiseuxCharpoly_ne_zero _
  let v := pVal.castReal
  have ht2 (ω : ℝ) : tropicalTerm v p0 ω 2 = (((2 * ω + 1 : ℝ)) : WithTop ℝ) := by
    rw [tropicalTerm_apply, AddValuation.castReal_apply, hc2]
    simp [nsmul_eq_mul, add_comm]
  have htop (ω : ℝ) : tropicalTopEval v p0 ω = ((min (4 * ω) (2 * ω + 1) : ℝ) : WithTop ℝ) := by
    rw [tropicalTopEval_pChar_eq, ht2,
      show tropicalTerm v p0 ω 1 = ⊤ by rw [tropicalTerm_apply, hc1, v.map_zero, WithTop.top_add],
      show tropicalTerm v p0 ω 0 = ⊤ by rw [tropicalTerm_apply, hc0, v.map_zero, WithTop.top_add],
      top_inf_eq, inf_top_eq, ← WithTop.coe_min]
  have heval (ω : ℝ) : puiseuxTropicalEval p0 ω = min (4 * ω) (2 * ω + 1) :=
    puiseuxTropicalEval_apply p0 ω ▸ WithTop.coe_injective
      ((tropicalTopEval_eq_coe_tropicalEval v hp0 ω).symm.trans (htop ω))
  have hroot : ∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p0 ω₀ ↔ ω₀ = 1 / 2 := by
    intro ω₀
    rw [isPuiseuxTropicalRoot_iff_not_differentiableAt hp0, funext heval]
    have hl : ∀ ω ≤ (1 / 2 : ℝ), min (4 * ω) (2 * ω + 1) = 0 + 4 * ω := fun ω _ ↦ by
      rw [zero_add, min_eq_left (by linarith)]
    have hr : ∀ ω ≥ (1 / 2 : ℝ), min (4 * ω) (2 * ω + 1) = 1 + 2 * ω := fun ω _ ↦ by
      rw [min_eq_right (by linarith)]; ring
    refine ⟨fun hnot ↦ ?_, fun h ↦ h ▸ not_diffAt_kink (by norm_num) self_mem_nhdsWithin
      (fun ω hω ↦ hl ω (le_of_lt hω)) (hl _ le_rfl) self_mem_nhdsWithin
      (fun ω hω ↦ hr ω (le_of_lt hω)) (hr _ le_rfl)⟩
    rcases lt_trichotomy ω₀ (1 / 2) with hlt | heq | hgt
    · exact absurd (diffAt_on (Iio_mem_nhds hlt) fun ω hω ↦ hl ω (le_of_lt hω)) hnot
    · exact heq
    · exact absurd (diffAt_on (Ioi_mem_nhds hgt) fun ω hω ↦ hr ω (le_of_lt hω)) hnot
  obtain ⟨_, hord⟩ := exceptionalPointOrder_of_unique_nonzero_tropicalRoot hp0 (q := 1 / 2)
    (by norm_num) fun ω₀ _ ↦ by rw [hroot]; norm_num
  have hord2 : exceptionalPointOrder p0 = 2 := by
    have hden : ((1 / 2 : ℚ)).den = 2 := by simp
    rwa [hden] at hord
  have hph2 : exceptionalPointOrder ph = 2 := by
    dsimp only [ph]; rw [hhom]; exact hord2
  exact ⟨heval, hord2, hhom, ⟨by norm_num, by norm_num⟩, by omega⟩

/-! ### Anisotropic exceptional-point sections across parameter space -/

private theorem puiseuxTropicalEval_of_val_two {a b c d m n θ φ : ℝ}
    (hv2 : pVal ((pChar a b c d m n θ φ).coeff 2) = 1)
    (hv0 : pVal ((pChar a b c d m n θ φ).coeff 0) = 2) (ω : ℝ) :
    let p := pChar a b c d m n θ φ
    (p.coeff 1 = 0 → puiseuxTropicalEval p ω = min (4 * ω) (min (2 * ω + 1) 2)) ∧
      (pVal (p.coeff 1) = 1 →
        puiseuxTropicalEval p ω = min (min (4 * ω) (2 * ω + 1)) (min (ω + 1) 2)) := by
  intro p; have hp : p ≠ 0 := puiseuxCharpoly_ne_zero _
  have ht2 := tropicalTerm_of_addVal_eq_nat (k := 1) hv2 ω
  have ht0 := tropicalTerm_of_addVal_eq_nat (k := 2) hv0 ω
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add] at ht2 ht0
  refine ⟨fun hc1 ↦ WithTop.coe_injective ?_, fun hv1 ↦ WithTop.coe_injective ?_⟩ <;>
    rw [puiseuxTropicalEval_apply, ← tropicalTopEval_eq_coe_tropicalEval pVal.castReal hp ω,
      tropicalTopEval_pChar_eq]
  · have ht1 : tropicalTerm pVal.castReal p ω 1 = ⊤ := by
      rw [tropicalTerm_apply, hc1, pVal.castReal.map_zero, WithTop.top_add]
    rw [ht2, ht1, ht0, top_inf_eq, ← WithTop.coe_min, ← WithTop.coe_min, min_assoc]
  · have ht1 := tropicalTerm_of_addVal_eq_nat (k := 1) hv1 ω
    simp only [Nat.cast_one, one_mul] at ht1
    rw [ht2, ht1, ht0, ← WithTop.coe_min, ← WithTop.coe_min, ← WithTop.coe_min]

private theorem coeff_one_theta_zero (a b c d m n φ : ℝ) :
    (pChar a b c d m n 0 φ).coeff 1 = 0 := by
  rw [coeff_puiseuxCharpoly, (charpoly_disorderedHN_coeffs a b c d m n 0 φ).2.2.2.1]
  simp [hnEta_def]

/-- **Fourth-Order Section `(θ = 0, φ = π / 4)`**: for arbitrary `a, b, m : ℝ` and `c, d, n ≠ 0`
(with `a * c + b * d + m * n ≠ 0` for the active `2ω + 1` term valuation), `trop(p)(ω) = min(4ω, 1)`
and order `4`. -/
theorem disorderedHatanoNelson_theta_zero_phi_pi_div_four {a b c d m n : ℝ}
    (hsum : a * c + b * d + m * n ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) :
    let p := puiseuxCharpoly (disorderedHatanoNelson a b c d m n 0 (Real.pi / 4))
    let v := TauCeti.puiseuxField.addVal ℂ
    (v (p.coeff 2) = 1 ∧ p.coeff 1 = 0 ∧ v (p.coeff 0) = 1) ∧
      (∀ ω : ℝ, puiseuxTropicalEval p ω = min (4 * ω) (min (2 * ω + 1) 1) ∧
        puiseuxTropicalEval p ω = min (4 * ω) 1) ∧
      (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 4) ∧
      nonzeroTropicalRootFinset p = {1 / 4} ∧ exceptionalPointOrder p = 4 := by
  intro p v; have hgen := exceptionalPointOrder_disorderedHatanoNelson_generic a b m
    hc hd hn cos0_ne sin4_ne
  refine ⟨⟨addVal_coeff_two_disorderedHN hsum cos0_ne cos4_ne, coeff_one_theta_zero _ _ _ _ _ _ _,
      addVal_coeff_zero_disorderedHN_eq_one hc hd hn cos0_ne sin4_ne⟩,
    fun ω ↦ ?_, hgen.1, hgen.2.1, hgen.2.2.2⟩
  have heq := puiseuxTropicalEval_disorderedHN_min_one a b m hc hd hn cos0_ne sin4_ne ω
  exact ⟨heq.trans (le_antisymm
    (le_min (min_le_left _ _) (le_min (min_four_le_two_add_one (by norm_num) ω)
      (min_le_right _ _)))
    (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))), heq⟩
theorem hatanoNelson4_theta_zero_phi_pi_div_four :
    let p := puiseuxCharpoly (hatanoNelson4 0 (Real.pi / 4))
    (∀ ω : ℝ, puiseuxTropicalEval p ω = min (4 * ω) (min (2 * ω + 1) 1) ∧
      puiseuxTropicalEval p ω = min (4 * ω) 1) ∧
      nonzeroTropicalRootFinset p = {1 / 4} ∧ exceptionalPointOrder p = 4 := by
  have h := disorderedHatanoNelson_theta_zero_phi_pi_div_four
    (a := 1) (b := 1) (c := 1) (d := 1) (m := 1) (n := 1)
    (by norm_num) one_ne_zero one_ne_zero one_ne_zero
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Second-Order Section `(θ = 0, φ = 0)`**: for nonzero `a, c, m, n ≠ 0` and
`a * c + b * d + m * n ≠ 0`, `trop(p)(ω) = min(4ω, 2ω + 1, 2) = min(4ω, 2)`, and order `2`. -/
theorem disorderedHatanoNelson_theta_zero_phi_zero {a b c d m n : ℝ}
    (hsum : a * c + b * d + m * n ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    let p := puiseuxCharpoly (disorderedHatanoNelson a b c d m n 0 0)
    let v := TauCeti.puiseuxField.addVal ℂ
    (v (p.coeff 2) = 1 ∧ p.coeff 1 = 0 ∧ v (p.coeff 0) = 2) ∧
      (∀ ω : ℝ, puiseuxTropicalEval p ω = min (4 * ω) (min (2 * ω + 1) 2) ∧
        puiseuxTropicalEval p ω = min (4 * ω) 2) ∧
      (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 2) ∧
      nonzeroTropicalRootFinset p = {1 / 2} ∧ exceptionalPointOrder p = 2 := by
  intro p v
  have hv2 := addVal_coeff_two_disorderedHN (n := n) hsum cos0_ne cos0_ne
  have hc1 := coeff_one_theta_zero a b c d m n 0
  have hv0 := addVal_coeff_zero_disorderedHN_eq_two (b := b) (d := d) ha hc hm hn cos0_ne
  have heval3 : ∀ ω : ℝ, puiseuxTropicalEval p ω = min (4 * ω) (min (2 * ω + 1) 2) :=
    fun ω ↦ (puiseuxTropicalEval_of_val_two hv2 hv0 ω).1 hc1
  have hmin : ∀ ω : ℝ, min (4 * ω) (min (2 * ω + 1) 2) = min (4 * ω) 2 := fun ω ↦
    le_antisymm (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      (le_min (min_le_left _ _) (le_min (min_four_le_two_add_one le_rfl ω) (min_le_right _ _)))
  have hep := ep_of_min_four (puiseuxCharpoly_ne_zero _) (q := 1 / 2) (by norm_num)
    fun ω ↦ (heval3 ω).trans ((hmin ω).trans (by norm_num))
  exact ⟨⟨hv2, hc1, hv0⟩, fun ω ↦ ⟨heval3 ω, (heval3 ω).trans (hmin ω)⟩,
    fun ω₀ ↦ (hep.1 ω₀).trans (by norm_num), hep.2.1, hep.2.2.2.trans (by simp)⟩
theorem hatanoNelson4_theta_zero_phi_zero :
    let p := puiseuxCharpoly (hatanoNelson4 0 0)
    (∀ ω : ℝ, puiseuxTropicalEval p ω = min (4 * ω) (min (2 * ω + 1) 2) ∧
      puiseuxTropicalEval p ω = min (4 * ω) 2) ∧
      nonzeroTropicalRootFinset p = {1 / 2} ∧ exceptionalPointOrder p = 2 := by
  have h := disorderedHatanoNelson_theta_zero_phi_zero
    (a := 1) (b := 1) (c := 1) (d := 1) (m := 1) (n := 1)
    (by norm_num) one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Third-Order Section `(θ = π / 4, φ = 0)`**: for nonzero `a, c, d, m, n ≠ 0` and
`a * c + b * d + m * n ≠ 0`, `trop(p)(ω) = min(4ω, 2ω + 1, ω + 1, 2)`, roots `1 / 3, 1`, and
order `3`. -/
theorem disorderedHatanoNelson_theta_pi_div_four_phi_zero {a b c d m n : ℝ}
    (hsum : a * c + b * d + m * n ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    let p := puiseuxCharpoly (disorderedHatanoNelson a b c d m n (Real.pi / 4) 0)
    let v := TauCeti.puiseuxField.addVal ℂ
    (v (p.coeff 2) = 1 ∧ v (p.coeff 1) = 1 ∧ v (p.coeff 0) = 2) ∧
      (∀ ω : ℝ, puiseuxTropicalEval p ω = min (min (4 * ω) (2 * ω + 1)) (min (ω + 1) 2) ∧
        puiseuxTropicalEval p ω = min (4 * ω) (min (ω + 1) 2)) ∧
      (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 3 ∨ ω₀ = 1) ∧
      nonzeroTropicalRootFinset p = {1 / 3, 1} ∧ exceptionalPointOrder p = 3 := by
  intro p v; have hp : p ≠ 0 := puiseuxCharpoly_ne_zero _
  have hv2 := addVal_coeff_two_disorderedHN (n := n) hsum cos4_ne cos0_ne
  have hv1 := addVal_coeff_one_disorderedHN (a := a) (b := b) (m := m) (n := n) (φ := 0)
    hc hd sin4_ne
  have hv0 := addVal_coeff_zero_disorderedHN_eq_two (b := b) (d := d) ha hc hm hn cos4_ne
  have heval4 : ∀ ω : ℝ,
      puiseuxTropicalEval p ω = min (min (4 * ω) (2 * ω + 1)) (min (ω + 1) 2) :=
    fun ω ↦ (puiseuxTropicalEval_of_val_two hv2 hv0 ω).2 hv1
  have hmin : ∀ ω : ℝ,
      min (min (4 * ω) (2 * ω + 1)) (min (ω + 1) 2) = min (4 * ω) (min (ω + 1) 2) := fun ω ↦ by
    have h2 : min (4 * ω) (min (ω + 1) 2) ≤ 2 * ω + 1 := by
      rcases le_total ω 0 with h | h
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    exact le_antisymm (le_min (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _))
      (le_min (le_min (min_le_left _ _) h2) (min_le_right _ _))
  have hroot : ∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 3 ∨ ω₀ = 1 := fun ω₀ ↦ by
    rw [isPuiseuxTropicalRoot_iff_not_differentiableAt hp,
      funext fun ω ↦ (heval4 ω).trans (hmin ω), not_differentiableAt_min_four_one_two_iff]
  have hfin : nonzeroTropicalRootFinset p = {1 / 3, 1} := by
    ext q; rw [mem_nonzeroTropicalRootFinset_iff, hroot, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ h.imp
      (fun hq ↦ Rat.cast_injective (hq.trans (by norm_num : (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ))))
      (fun hq ↦ Rat.cast_injective (hq.trans (by norm_num : (1 : ℝ) = ((1 : ℚ) : ℝ)))), ?_⟩
    rintro (rfl | rfl) <;> [exact ⟨by norm_num, Or.inl (by norm_num)⟩;
      exact ⟨by norm_num, Or.inr (by norm_num)⟩]
  obtain ⟨_, hord⟩ := exceptionalPointOrder_eq_max_tropicalRoot_den hp
    ⟨1 / 3, by norm_num, (hroot (1 / 3)).mpr (Or.inl rfl)⟩
  have hord3 : exceptionalPointOrder p = 3 := by
    rw [hord, Finset.sup'_eq_sup, hfin, Finset.sup_insert, Finset.sup_singleton]
    change max (1 / 3 : ℚ).den (1 : ℚ).den = 3; simp
  exact ⟨⟨hv2, hv1, hv0⟩, fun ω ↦ ⟨heval4 ω, (heval4 ω).trans (hmin ω)⟩, hroot, hfin, hord3⟩
theorem hatanoNelson4_theta_pi_div_four_phi_zero :
    let p := puiseuxCharpoly (hatanoNelson4 (Real.pi / 4) 0)
    (∀ ω : ℝ, puiseuxTropicalEval p ω = min (min (4 * ω) (2 * ω + 1)) (min (ω + 1) 2) ∧
      puiseuxTropicalEval p ω = min (4 * ω) (min (ω + 1) 2)) ∧
      nonzeroTropicalRootFinset p = {1 / 3, 1} ∧ exceptionalPointOrder p = 3 := by
  have h := disorderedHatanoNelson_theta_pi_div_four_phi_zero
    (a := 1) (b := 1) (c := 1) (d := 1) (m := 1) (n := 1)
    (by norm_num) one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩
/-- Anisotropic coexistence of fourth-, second-, and third-order exceptional points in `H_4`. -/
theorem hatanoNelson4_anisotropic_ep_orders :
    exceptionalPointOrder (puiseuxCharpoly (hatanoNelson4 0 (Real.pi / 4))) = 4 ∧
      exceptionalPointOrder (puiseuxCharpoly (hatanoNelson4 0 0)) = 2 ∧
      exceptionalPointOrder (puiseuxCharpoly (hatanoNelson4 (Real.pi / 4) 0)) = 3 :=
  ⟨hatanoNelson4_theta_zero_phi_pi_div_four.2.2, hatanoNelson4_theta_zero_phi_zero.2.2,
    hatanoNelson4_theta_pi_div_four_phi_zero.2.2⟩

/-! ### Riemann-sheet eigenmode holonomy around higher-order exceptional points -/

/-- Fractional-power Riemann-sheet eigenmode branch `k : Fin N` along `R(ψ) = c e^{i ψ}`. -/
noncomputable def epHolonomyBranch (N : ℕ) (c : ℝ) (k : Fin N) (ψ : ℝ) : ℂ :=
  ((c ^ (1 / (N : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((ψ + 2 * Real.pi * (k.val : ℝ)) / (N : ℝ) : ℝ) : ℂ))
theorem epHolonomyBranch_def (N : ℕ) (c : ℝ) (k : Fin N) (ψ : ℝ) :
    epHolonomyBranch N c k ψ = ((c ^ (1 / (N : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((ψ + 2 * Real.pi * (k.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)) := by rfl

/-- Cyclic `N`-sheet holonomy permutation `k ↦ (k + 1) mod N` on `Fin N`. -/
def epHolonomyPerm (N : ℕ) (hN : 0 < N) : Equiv.Perm (Fin N) where
  toFun k := ⟨(k.val + 1) % N, Nat.mod_lt _ hN⟩
  invFun k := ⟨(k.val + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv k := by
    ext; dsimp only; by_cases hk : k.val + 1 < N
    · rw [Nat.mod_eq_of_lt hk, show k.val + 1 + N - 1 = k.val + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · rw [show k.val + 1 = N by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
  right_inv k := by
    ext; dsimp only; by_cases hk0 : k.val = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
        show N - 1 + 1 = N by omega, Nat.mod_self]
    · rw [show k.val + N - 1 = (k.val - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.val - 1 < N), show k.val - 1 + 1 = k.val by omega,
        Nat.mod_eq_of_lt k.isLt]
@[simp] theorem epHolonomyPerm_apply (N : ℕ) (hN : 0 < N) (k : Fin N) :
    epHolonomyPerm N hN k = ⟨(k.val + 1) % N, Nat.mod_lt _ hN⟩ := by rfl
theorem val_epHolonomyPerm_apply (N : ℕ) (hN : 0 < N) (k : Fin N) :
    (epHolonomyPerm N hN k).val = (k.val + 1) % N := by rfl

/-- Every branch `epHolonomyBranch N c k ψ` (`c > 0`) solves `λ ^ N = c e^{i ψ}`. -/
theorem epHolonomyBranch_pow {N : ℕ} {c : ℝ} (hc : 0 < c) (k : Fin N) (ψ : ℝ) :
    epHolonomyBranch N c k ψ ^ N = (c : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [epHolonomyBranch_def, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hc.le, one_div_mul_cancel hN_ne, Real.rpow_one, ← Complex.exp_nat_mul]
  congr 1; have harg : (N : ℂ) * (Complex.I * (((ψ + 2 * Real.pi * (k.val : ℝ)) / (N : ℝ) : ℝ) :
      ℂ)) = Complex.I * (ψ : ℂ) + (k.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hN_c]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- At any loop angle `ψ` and radius `c > 0`, the `N` branches are pairwise distinct. -/
theorem epHolonomyBranch_injective {N : ℕ} {c : ℝ} (hc : 0 < c) (ψ : ℝ) :
    Function.Injective (fun k : Fin N ↦ epHolonomyBranch N c k ψ) := by
  intro k₁ k₂ heq; have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr k₁.pos).ne'
  have hrad : ((c ^ (1 / (N : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne'
  dsimp only at heq; rw [epHolonomyBranch_def, epHolonomyBranch_def] at heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hrad heq)
  have hI : Complex.I * (((ψ + 2 * Real.pi * (k₁.val : ℝ)) / (N : ℝ) : ℝ) : ℂ) =
      Complex.I * (((ψ + 2 * Real.pi * (k₂.val : ℝ)) / (N : ℝ) +
        (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hm]; push_cast; ring
  have hreal := Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hI)
  field_simp [hN_ne] at hreal
  have hk_real : (k₁.val : ℝ) - (k₂.val : ℝ) = (m : ℝ) * (N : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
  have hk_int : (k₁.val : ℤ) - (k₂.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hk_real
  have hm0 : m = 0 := by
    have : (k₁.val : ℤ) < (N : ℤ) := by exact_mod_cast k₁.isLt
    have : (k₂.val : ℤ) < (N : ℤ) := by exact_mod_cast k₂.isLt
    nlinarith
  rw [hm0, zero_mul, sub_eq_zero] at hk_int; exact Fin.ext (by omega)

/-- **Cyclic Holonomy Permutation After One `2π` Loop**: advancing `ψ ↦ ψ + 2π` shifts branch `k`
into branch `(k + 1) mod N`. -/
theorem epHolonomyBranch_add_two_pi {N : ℕ} (hN : 0 < N) (c : ℝ) (k : Fin N) (ψ : ℝ) :
    epHolonomyBranch N c k (ψ + 2 * Real.pi) =
      epHolonomyBranch N c (epHolonomyPerm N hN k) ψ := by
  rw [epHolonomyBranch_def, epHolonomyBranch_def, val_epHolonomyPerm_apply]; congr 1
  have hdiv : ((k.val + 1 : ℕ) : ℝ) =
      (N : ℝ) * (((k.val + 1) / N : ℕ) : ℝ) + (((k.val + 1) % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (k.val + 1) N).symm
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : Complex.I * (((ψ + 2 * Real.pi + 2 * Real.pi * (k.val : ℝ)) / (N : ℝ) : ℝ) : ℂ) =
      Complex.I * (((ψ + 2 * Real.pi * (((k.val + 1) % N : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) +
        (((k.val + 1) / N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [show ψ + 2 * Real.pi + 2 * Real.pi * (k.val : ℝ) =
      ψ + 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) by push_cast; ring, hdiv]
    push_cast; field_simp [hN_c]; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
private theorem val_epHolonomyPerm_pow_apply {N : ℕ} (hN : 0 < N) (m : ℕ) (k : Fin N) :
    ((epHolonomyPerm N hN ^ m) k).val = (k.val + m) % N := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, val_epHolonomyPerm_apply, ih,
      Nat.mod_add_mod, ← Nat.add_assoc]

/-- Winding `m` full `2π` loops around the exceptional point applies `epHolonomyPerm N hN ^ m`. -/
theorem epHolonomyBranch_add_mul_two_pi {N : ℕ} (hN : 0 < N) (c : ℝ) (k : Fin N) (ψ : ℝ) (m : ℕ) :
    epHolonomyBranch N c k (ψ + (m : ℝ) * (2 * Real.pi)) =
      epHolonomyBranch N c ((epHolonomyPerm N hN ^ m) k) ψ := by
  induction m generalizing ψ with
  | zero => simp
  | succ m ih => rw [show ψ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
      (ψ + 2 * Real.pi) + (m : ℝ) * (2 * Real.pi) by push_cast; ring,
      ih (ψ + 2 * Real.pi), epHolonomyBranch_add_two_pi, ← Equiv.Perm.mul_apply, ← pow_succ']
/-- Iterating `epHolonomyPerm N hN` `m` times fixes branch `k` if and only if `N ∣ m`. -/
theorem epHolonomyPerm_pow_apply_eq_self_iff {N : ℕ} (hN : 0 < N) (k : Fin N) (m : ℕ) :
    (epHolonomyPerm N hN ^ m) k = k ↔ N ∣ m := by
  rw [Fin.ext_iff, val_epHolonomyPerm_pow_apply]; refine ⟨fun hmod ↦ ?_, ?_⟩
  · have hdiv := Nat.div_add_mod (k.val + m) N
    rw [hmod] at hdiv; exact ⟨(k.val + m) / N, by omega⟩
  · rintro ⟨q, rfl⟩; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
/-- The cyclic Riemann-sheet holonomy permutation `epHolonomyPerm N hN` has group order `N`. -/
theorem orderOf_epHolonomyPerm {N : ℕ} (hN : 0 < N) : orderOf (epHolonomyPerm N hN) = N := by
  refine orderOf_eq_iff hN |>.mpr ⟨?_, fun m hm_lt hm_pos hp ↦ ?_⟩
  · ext k; exact Fin.ext_iff.mp ((epHolonomyPerm_pow_apply_eq_self_iff hN k N).mpr (dvd_refl N))
  · have hfix : (epHolonomyPerm N hN ^ m) ⟨0, hN⟩ = ⟨0, hN⟩ := by rw [hp, Equiv.Perm.one_apply]
    exact not_le_of_gt hm_lt
      (Nat.le_of_dvd hm_pos ((epHolonomyPerm_pow_apply_eq_self_iff hN ⟨0, hN⟩ m).mp hfix))
/-- **Disorder Rescaling Invariance of Eigenmode Holonomy**: rescaling `c ↦ κ * c` (`κ, c > 0`)
scales all `N` branches uniformly by `κ ^ (1 / N)` while preserving holonomy and injectivity. -/
theorem epHolonomyBranch_disorder_rescale {N : ℕ} (hN : 0 < N) {κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (k : Fin N) (ψ : ℝ) :
    epHolonomyBranch N (κ * c) k ψ = ((κ ^ (1 / (N : ℝ)) : ℝ) : ℂ) * epHolonomyBranch N c k ψ ∧
      epHolonomyBranch N (κ * c) k (ψ + 2 * Real.pi) =
        epHolonomyBranch N (κ * c) (epHolonomyPerm N hN k) ψ ∧
      Function.Injective (fun j : Fin N ↦ epHolonomyBranch N (κ * c) j ψ) := by
  refine ⟨?_, epHolonomyBranch_add_two_pi hN (κ * c) k ψ,
    epHolonomyBranch_injective (mul_pos hκ hc) ψ⟩
  rw [epHolonomyBranch_def, epHolonomyBranch_def, Real.mul_rpow hκ.le hc.le,
    Complex.ofReal_mul, mul_assoc]

/-- Complex specialization of `disorderedHatanoNelson` along an upper-corner loop
`R = r₀ e^{i ψ}` at `δ = η = 0`, `(θ = 0, φ = π / 2)` (EP-4) or `(θ = π / 2, φ = 0)` (EP-3). -/
noncomputable def disorderedHatanoNelsonAtLoop (a b c d m n θ φ : ℝ) (r₀ ψ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (disorderedHatanoNelson a b c d m n θ φ).map
    (Polynomial.eval ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))))
theorem disorderedHatanoNelsonAtLoop_def (a b c d m n θ φ r₀ ψ : ℝ) :
    disorderedHatanoNelsonAtLoop a b c d m n θ φ r₀ ψ =
      (disorderedHatanoNelson a b c d m n θ φ).map
        (Polynomial.eval ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))) := by rfl

/-- Along the EP-4 loop `(θ, φ) = (0, π / 2)`, the eigenvalues of
`disorderedHatanoNelsonAtLoop a b c d m n 0 (π / 2) r₀ ψ` are precisely the `4` branches
`epHolonomyBranch 4 (8 * (c * d * n) * r₀) k ψ`, uniformly rescaling the clean `hatanoNelson4`
eigenvalues by `(c * d * n) ^ (1 / 4)` while preserving the cyclic order-`4` permutation under
`ψ ↦ ψ + 2π`. -/
theorem disorderedHatanoNelson_ep4_loop_holonomy {c d n r₀ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hn : 0 < n) (hr₀ : 0 < r₀) (a b m ψ : ℝ) :
    let Hclean := (hatanoNelson4 0 (Real.pi / 2)).map
      (Polynomial.eval ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))))
    let Hdis := disorderedHatanoNelsonAtLoop a b c d m n 0 (Real.pi / 2) r₀ ψ
    Hdis.charpoly = X ^ 4 - C (8 * ((c * d * n : ℝ) : ℂ) *
        ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))) ∧
      (∀ k : Fin 4, Hdis.charpoly.IsRoot (epHolonomyBranch 4 (8 * (c * d * n) * r₀) k ψ) ∧
        Hclean.charpoly.IsRoot (epHolonomyBranch 4 (8 * r₀) k ψ) ∧
        epHolonomyBranch 4 (8 * (c * d * n) * r₀) k ψ =
          ((((c * d * n) ^ (1 / (4 : ℝ)) : ℝ) : ℂ)) * epHolonomyBranch 4 (8 * r₀) k ψ ∧
        epHolonomyBranch 4 (8 * (c * d * n) * r₀) k (ψ + 2 * Real.pi) =
          epHolonomyBranch 4 (8 * (c * d * n) * r₀)
            (epHolonomyPerm 4 (by decide) k) ψ) ∧
      Function.Injective (fun k : Fin 4 ↦ epHolonomyBranch 4 (8 * (c * d * n) * r₀) k ψ) := by
  intro Hclean Hdis
  let R : ℂ := (r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))
  have hcp_gen (a' b' c' d' m' n' : ℝ) :
      ((disorderedHatanoNelson a' b' c' d' m' n' 0 (Real.pi / 2)).map
        (Polynomial.eval R)).charpoly = X ^ 4 - C (8 * ((c' * d' * n' : ℝ) : ℂ) * R) := by
    change ((disorderedHatanoNelson a' b' c' d' m' n' 0 (Real.pi / 2)).map
      (Polynomial.evalRingHom R)).charpoly = _
    rw [Matrix.charpoly_map, charpoly_disorderedHatanoNelson]
    have hδ0 : hnDelta 0 (Real.pi / 2) = 0 := by simp [hnDelta_def]
    have hη0 : hnEta 0 = 0 := by simp [hnEta_def]
    have hΔR : (hnCapDelta 0 (Real.pi / 2)).eval R = R := by simp [hnCapDelta_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom, hδ0, hη0]
    norm_num [Polynomial.C_ofNat]; rw [hΔR]; ring
  have hdis_cp : Hdis.charpoly = X ^ 4 - C (8 * ((c * d * n : ℝ) : ℂ) * R) :=
    hcp_gen a b c d m n
  have hclean_cp : Hclean.charpoly = X ^ 4 - C (8 * R) := by
    dsimp only [Hclean]; rw [hatanoNelson4_def, hcp_gen 1 1 1 1 1 1]; norm_num
  have hcdn : 0 < c * d * n := mul_pos (mul_pos hc hd) hn
  have h8r : 0 < 8 * r₀ := by positivity
  refine ⟨hdis_cp, fun k ↦ ?_,
    epHolonomyBranch_injective (by positivity : 0 < 8 * (c * d * n) * r₀) ψ⟩
  · have hpow_dis := epHolonomyBranch_pow (N := 4) (by positivity : 0 < 8 * (c * d * n) * r₀)
      k ψ
    have hpow_clean := epHolonomyBranch_pow (N := 4) h8r k ψ
    have hres := epHolonomyBranch_disorder_rescale (by decide : 0 < 4) hcdn h8r k ψ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Polynomial.IsRoot, hdis_cp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, hpow_dis]
      push_cast; ring
    · rw [Polynomial.IsRoot, hclean_cp, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, hpow_clean]
      push_cast; ring
    · rw [show 8 * (c * d * n) * r₀ = c * d * n * (8 * r₀) by ring]; exact hres.1
    · rw [show 8 * (c * d * n) * r₀ = c * d * n * (8 * r₀) by ring]; exact hres.2.1

/-- Along the EP-3 loop `(θ, φ) = (π / 2, 0)` (`δ = Δ = 0, η = R`), `Hdis` has characteristic
polynomial `λ * (λ ^ 3 - 4 c d R)`, whose `3` nonzero eigenvalues are
`epHolonomyBranch 3 (4 * (c * d) * r₀) k ψ`, uniformly rescaling the clean `hatanoNelson4`
branches by `(c * d) ^ (1 / 3)` and cycling with order `3` under `ψ ↦ ψ + 2π`. -/
theorem disorderedHatanoNelson_ep3_loop_holonomy {c d r₀ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hr₀ : 0 < r₀) (a b m n ψ : ℝ) :
    let Hclean := (hatanoNelson4 (Real.pi / 2) 0).map
      (Polynomial.eval ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))))
    let Hdis := disorderedHatanoNelsonAtLoop a b c d m n (Real.pi / 2) 0 r₀ ψ
    Hdis.charpoly = X * (X ^ 3 - C (4 * ((c * d : ℝ) : ℂ) *
        ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))))) ∧
      (∀ k : Fin 3, Hdis.charpoly.IsRoot (epHolonomyBranch 3 (4 * (c * d) * r₀) k ψ) ∧
        Hclean.charpoly.IsRoot (epHolonomyBranch 3 (4 * r₀) k ψ) ∧
        epHolonomyBranch 3 (4 * (c * d) * r₀) k ψ =
          ((((c * d) ^ (1 / (3 : ℝ)) : ℝ) : ℂ)) * epHolonomyBranch 3 (4 * r₀) k ψ ∧
        epHolonomyBranch 3 (4 * (c * d) * r₀) k (ψ + 2 * Real.pi) =
          epHolonomyBranch 3 (4 * (c * d) * r₀)
            (epHolonomyPerm 3 (by decide) k) ψ) ∧
      Function.Injective (fun k : Fin 3 ↦ epHolonomyBranch 3 (4 * (c * d) * r₀) k ψ) := by
  intro Hclean Hdis
  let R : ℂ := (r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))
  have hcp_gen (a' b' c' d' m' n' : ℝ) :
      ((disorderedHatanoNelson a' b' c' d' m' n' (Real.pi / 2) 0).map
        (Polynomial.eval R)).charpoly = X * (X ^ 3 - C (4 * ((c' * d' : ℝ) : ℂ) * R)) := by
    change ((disorderedHatanoNelson a' b' c' d' m' n' (Real.pi / 2) 0).map
      (Polynomial.evalRingHom R)).charpoly = _
    rw [Matrix.charpoly_map, charpoly_disorderedHatanoNelson]
    have hδ0 : hnDelta (Real.pi / 2) 0 = 0 := by simp [hnDelta_def]
    have hΔ0 : hnCapDelta (Real.pi / 2) 0 = 0 := by simp [hnCapDelta_def]
    have hηR : (hnEta (Real.pi / 2)).eval R = R := by simp [hnEta_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom, hδ0, hΔ0]
    norm_num [Polynomial.C_ofNat]; rw [hηR]; ring
  have hdis_cp : Hdis.charpoly = X * (X ^ 3 - C (4 * ((c * d : ℝ) : ℂ) * R)) :=
    hcp_gen a b c d m n
  have hclean_cp : Hclean.charpoly = X * (X ^ 3 - C (4 * R)) := by
    dsimp only [Hclean]; rw [hatanoNelson4_def, hcp_gen 1 1 1 1 1 1]; norm_num
  have hcd : 0 < c * d := mul_pos hc hd
  have h4r : 0 < 4 * r₀ := by positivity
  refine ⟨hdis_cp, fun k ↦ ?_, epHolonomyBranch_injective (by positivity) ψ⟩
  · have hpow_dis := epHolonomyBranch_pow (N := 3) (by positivity : 0 < 4 * (c * d) * r₀) k ψ
    have hpow_clean := epHolonomyBranch_pow (N := 3) h4r k ψ
    have hres := epHolonomyBranch_disorder_rescale (by decide : 0 < 3) hcd h4r k ψ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Polynomial.IsRoot, hdis_cp, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hpow_dis]
      push_cast; ring
    · rw [Polynomial.IsRoot, hclean_cp, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hpow_clean]
      push_cast; ring
    · rw [show 4 * (c * d) * r₀ = c * d * (4 * r₀) by ring]; exact hres.1
    · rw [show 4 * (c * d) * r₀ = c * d * (4 * r₀) by ring]; exact hres.2.1

private theorem disorderedHatanoNelson_theta_zero_phi_zero_charpoly (a b c d m n : ℝ) (R : ℂ) :
    ((disorderedHatanoNelson a b c d m n 0 0).map (Polynomial.eval R)).charpoly =
      X ^ 4 - C (((a * c + b * d + m * n : ℝ) : ℂ) * R * (2 + R)) * X ^ 2 +
        C (((a * c * m * n : ℝ) : ℂ) * R ^ 2 * (2 + R) ^ 2) := by
  change ((disorderedHatanoNelson a b c d m n 0 0).map (Polynomial.evalRingHom R)).charpoly = _
  rw [Matrix.charpoly_map, charpoly_disorderedHatanoNelson]
  have hη0 : hnEta 0 = 0 := by simp [hnEta_def]
  have hΔ0 : hnCapDelta 0 0 = 0 := by simp [hnCapDelta_def]
  have hδR : (hnDelta 0 0).eval R = R := by simp [hnDelta_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom, hη0, hΔ0]
  norm_num [Polynomial.C_ofNat]
  rw [hδR]

private theorem ep2_quad_disc_pos {a b c d m n : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    0 < (a * c + b * d + m * n) ^ 2 - 4 * (a * c * m * n) := by
  have heq : (a * c + b * d + m * n) ^ 2 - 4 * (a * c * m * n) =
      (a * c - m * n) ^ 2 + b * d * (b * d + 2 * a * c + 2 * m * n) := by ring
  rw [heq]
  have hbd : 0 < b * d := mul_pos hb hd
  have hac : 0 < a * c := mul_pos ha hc
  have hmn : 0 < m * n := mul_pos hm hn
  positivity

private theorem ep2_quad_roots_pos {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (hdisc : 0 < s ^ 2 - 4 * p) :
    0 < (s + Real.sqrt (s ^ 2 - 4 * p)) / 2 ∧ 0 < (s - Real.sqrt (s ^ 2 - 4 * p)) / 2 ∧
      (s + Real.sqrt (s ^ 2 - 4 * p)) / 2 ≠ (s - Real.sqrt (s ^ 2 - 4 * p)) / 2 ∧
      (s + Real.sqrt (s ^ 2 - 4 * p)) / 2 + (s - Real.sqrt (s ^ 2 - 4 * p)) / 2 = s ∧
      ((s + Real.sqrt (s ^ 2 - 4 * p)) / 2) * ((s - Real.sqrt (s ^ 2 - 4 * p)) / 2) = p := by
  have hsq : Real.sqrt (s ^ 2 - 4 * p) < s := by
    rw [Real.sqrt_lt' hs]; linarith
  have hsq_pos : 0 < Real.sqrt (s ^ 2 - 4 * p) := Real.sqrt_pos.mpr hdisc
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
  have hsq2 : Real.sqrt (s ^ 2 - 4 * p) ^ 2 = s ^ 2 - 4 * p := Real.sq_sqrt hdisc.le
  linarith

/-- Along the EP-2 circular enclosing loop `(θ, φ) = (0, 0)` (`η = Δ = 0, δ = R = r₀ e^{i ψ}`
with `0 < r₀ < 2`) and positive disorder `a, b, c, d, m, n > 0`, `Hdis.charpoly` splits into two
distinct quadratic factors `(λ² - μ₁ R (2 + R))(λ² - μ₂ R (2 + R))` with `μ₁ > μ₂ > 0`. Its `4`
pairwise distinct eigenvalues `epHolonomyBranch 2 (μⱼ * r₀) k ψ * (2 + R) ^ (1 / 2)` form two
disjoint `2`-cycles under `ψ ↦ ψ + 2π` (order-`2` holonomy), matching the two-pair EP-2 behavior
of `hatanoNelson4` (`μclean₁,₂ = (3 ± √5) / 2`). -/
theorem disorderedHatanoNelson_ep2_loop_holonomy {a b c d m n r₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    (hr₀ : 0 < r₀) (hr₀2 : r₀ < 2) (ψ : ℝ) :
    let R : ℂ := (r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))
    let s : ℝ := a * c + b * d + m * n
    let p : ℝ := a * c * m * n
    let μ₁ : ℝ := (s + Real.sqrt (s ^ 2 - 4 * p)) / 2
    let μ₂ : ℝ := (s - Real.sqrt (s ^ 2 - 4 * p)) / 2
    let g : ℝ → ℂ := fun φ ↦
      ((2 : ℂ) + (r₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ ((2 : ℂ)⁻¹)
    let branch₁ : Fin 2 → ℝ → ℂ := fun k φ ↦ epHolonomyBranch 2 (μ₁ * r₀) k φ * g φ
    let branch₂ : Fin 2 → ℝ → ℂ := fun k φ ↦ epHolonomyBranch 2 (μ₂ * r₀) k φ * g φ
    let Hdis := disorderedHatanoNelsonAtLoop a b c d m n 0 0 r₀ ψ
    Hdis.charpoly =
        (X ^ 2 - C (((μ₁ : ℂ) * R) * (2 + R))) * (X ^ 2 - C (((μ₂ : ℂ) * R) * (2 + R))) ∧
      (∀ k : Fin 2,
        Hdis.charpoly.IsRoot (branch₁ k ψ) ∧ Hdis.charpoly.IsRoot (branch₂ k ψ) ∧
        branch₁ k (ψ + 2 * Real.pi) = branch₁ (epHolonomyPerm 2 (by decide) k) ψ ∧
        branch₂ k (ψ + 2 * Real.pi) = branch₂ (epHolonomyPerm 2 (by decide) k) ψ) ∧
      Function.Injective
        (Sum.elim (fun k : Fin 2 ↦ branch₁ k ψ) (fun k : Fin 2 ↦ branch₂ k ψ)) := by
  intro R s p μ₁ μ₂ g branch₁ branch₂ Hdis
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hdisc : 0 < s ^ 2 - 4 * p := ep2_quad_disc_pos ha hb hc hd hm hn
  obtain ⟨hμ₁_pos, hμ₂_pos, hμ_ne, hμ_sum, hμ_prod⟩ := ep2_quad_roots_pos hs_pos hp_pos hdisc
  have hcp : Hdis.charpoly =
      (X ^ 2 - C (((μ₁ : ℂ) * R) * (2 + R))) * (X ^ 2 - C (((μ₂ : ℂ) * R) * (2 + R))) := by
    dsimp only [Hdis, disorderedHatanoNelsonAtLoop]
    rw [disorderedHatanoNelson_theta_zero_phi_zero_charpoly]
    have hsumC : ((μ₁ : ℂ) + (μ₂ : ℂ)) = (s : ℂ) := by exact_mod_cast hμ_sum
    have hprodC : ((μ₁ : ℂ) * (μ₂ : ℂ)) = (p : ℂ) := by exact_mod_cast hμ_prod
    trans (X ^ 4 - C (((μ₁ : ℂ) + (μ₂ : ℂ)) * R * (2 + R)) * X ^ 2 +
        C (((μ₁ : ℂ) * (μ₂ : ℂ)) * R ^ 2 * (2 + R) ^ 2))
    · rw [hsumC, hprodC]
    · simp only [map_add, map_mul, map_pow]; ring
  have hg_sq : ∀ φ : ℝ, (g φ) ^ 2 = (2 : ℂ) + (r₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) :=
    fun φ ↦ Complex.cpow_nat_inv_pow _ (by decide)
  have hg_per : g (ψ + 2 * Real.pi) = g ψ := by
    dsimp only [g]
    rw [Complex.ofReal_add, mul_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2R_ne : (2 : ℂ) + R ≠ 0 := by
    intro h0
    have hnorm : ‖R‖ = ‖(-2 : ℂ)‖ := by rw [← eq_neg_of_add_eq_zero_right h0]
    have hRnorm : ‖R‖ = r₀ := by
      simp [R, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
    have h2norm : ‖(-2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hg_ne : g ψ ≠ 0 := by
    intro h0
    apply h2R_ne
    have hsq := hg_sq ψ
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact hsq.symm
  have hR_ne : R ≠ 0 := by
    simp [R, hr₀.ne', Complex.exp_ne_zero]
  refine ⟨hcp, fun k ↦ ?_, ?_⟩
  · have hpow₁ : epHolonomyBranch 2 (μ₁ * r₀) k ψ ^ 2 = ((μ₁ : ℂ) * R) := by
      rw [epHolonomyBranch_pow (N := 2) (mul_pos hμ₁_pos hr₀) k ψ]
      dsimp only [R, μ₁]; push_cast; ring
    have hpow₂ : epHolonomyBranch 2 (μ₂ * r₀) k ψ ^ 2 = ((μ₂ : ℂ) * R) := by
      rw [epHolonomyBranch_pow (N := 2) (mul_pos hμ₂_pos hr₀) k ψ]
      dsimp only [R, μ₂]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Polynomial.IsRoot, hcp]
      simp only [branch₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, mul_pow, hpow₁, hg_sq ψ]
      dsimp only [R]; ring
    · rw [Polynomial.IsRoot, hcp]
      simp only [branch₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, mul_pow, hpow₂, hg_sq ψ]
      dsimp only [R]; ring
    · dsimp only [branch₁]; rw [epHolonomyBranch_add_two_pi (by decide), hg_per]
    · dsimp only [branch₂]; rw [epHolonomyBranch_add_two_pi (by decide), hg_per]
  · intro x y hxy
    rcases x with k₁ | k₁ <;> rcases y with k₂ | k₂
    · simp only [Sum.elim_inl] at hxy
      congr 1
      exact epHolonomyBranch_injective (mul_pos hμ₁_pos hr₀) ψ (mul_right_cancel₀ hg_ne hxy)
    · exfalso
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      have hsq := congrArg (· ^ 2) hxy
      dsimp only [branch₁, branch₂] at hsq
      have hp₁ : epHolonomyBranch 2 (μ₁ * r₀) k₁ ψ ^ 2 = (μ₁ : ℂ) * R := by
        rw [epHolonomyBranch_pow (N := 2) (mul_pos hμ₁_pos hr₀) k₁ ψ]
        dsimp only [R, μ₁]; push_cast; ring
      have hp₂ : epHolonomyBranch 2 (μ₂ * r₀) k₂ ψ ^ 2 = (μ₂ : ℂ) * R := by
        rw [epHolonomyBranch_pow (N := 2) (mul_pos hμ₂_pos hr₀) k₂ ψ]
        dsimp only [R, μ₂]; push_cast; ring
      rw [mul_pow, mul_pow, hp₁, hp₂, hg_sq ψ] at hsq
      have h12 : ((μ₁ : ℂ) * R) * (2 + R) = ((μ₂ : ℂ) * R) * (2 + R) := by
        simpa [R] using hsq
      have hμeq : (μ₁ : ℂ) = (μ₂ : ℂ) :=
        mul_right_cancel₀ hR_ne (mul_right_cancel₀ h2R_ne h12)
      exact hμ_ne (Complex.ofReal_inj.mp hμeq)
    · exfalso
      simp only [Sum.elim_inr, Sum.elim_inl] at hxy
      have hsq := congrArg (· ^ 2) hxy
      dsimp only [branch₁, branch₂] at hsq
      have hp₁ : epHolonomyBranch 2 (μ₁ * r₀) k₂ ψ ^ 2 = (μ₁ : ℂ) * R := by
        rw [epHolonomyBranch_pow (N := 2) (mul_pos hμ₁_pos hr₀) k₂ ψ]
        dsimp only [R, μ₁]; push_cast; ring
      have hp₂ : epHolonomyBranch 2 (μ₂ * r₀) k₁ ψ ^ 2 = (μ₂ : ℂ) * R := by
        rw [epHolonomyBranch_pow (N := 2) (mul_pos hμ₂_pos hr₀) k₁ ψ]
        dsimp only [R, μ₂]; push_cast; ring
      rw [mul_pow, mul_pow, hp₂, hp₁, hg_sq ψ] at hsq
      have h21 : ((μ₂ : ℂ) * R) * (2 + R) = ((μ₁ : ℂ) * R) * (2 + R) := by
        simpa [R] using hsq
      have hμeq : (μ₂ : ℂ) = (μ₁ : ℂ) :=
        mul_right_cancel₀ hR_ne (mul_right_cancel₀ h2R_ne h21)
      exact hμ_ne (Complex.ofReal_inj.mp hμeq).symm
    · simp only [Sum.elim_inr] at hxy
      congr 1
      exact epHolonomyBranch_injective (mul_pos hμ₂_pos hr₀) ψ (mul_right_cancel₀ hg_ne hxy)

/-- Eigenmode petal branch `k : Fin N` along the marginally touching loop
`R_touch(ψ) = c (1 - e^{i ψ})` for `ψ ∈ [0, 2π]` (touching the exceptional point `R = 0` at
`ψ = 0, 2π` without enclosing it). -/
noncomputable def epPetalBranch (N : ℕ) (c : ℝ) (k : Fin N) (ψ : ℝ) : ℂ :=
  (((2 * c * Real.sin (ψ / 2)) ^ (1 / (N : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I *
      (((ψ - Real.pi + 4 * Real.pi * (k.val : ℝ)) / (2 * (N : ℝ)) : ℝ) : ℂ))

theorem epPetalBranch_def (N : ℕ) (c : ℝ) (k : Fin N) (ψ : ℝ) :
    epPetalBranch N c k ψ = (((2 * c * Real.sin (ψ / 2)) ^ (1 / (N : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((ψ - Real.pi + 4 * Real.pi * (k.val : ℝ)) / (2 * (N : ℝ)) : ℝ) : ℂ)) := by rfl

/-- Each petal branch starts and ends at the coalescent EP eigenvalue `0` (`ψ = 0` and `ψ = 2π`). -/
theorem epPetalBranch_zero_and_two_pi {N : ℕ} (c : ℝ) (k : Fin N) :
    epPetalBranch N c k 0 = 0 ∧ epPetalBranch N c k (2 * Real.pi) = 0 := by
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr k.pos.ne')
  refine ⟨?_, ?_⟩
  · simp [epPetalBranch_def, hN]
  · simp [epPetalBranch_def, show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi, hN]

/-- Along `ψ ∈ [0, 2π]` (`c > 0`), every petal branch solves `λ ^ N = c (1 - e^{i ψ})`. -/
theorem epPetalBranch_pow {N : ℕ} {c : ℝ} (hc : 0 < c) (k : Fin N) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc 0 (2 * Real.pi)) :
    epPetalBranch N c k ψ ^ N = (c : ℂ) * (1 - Complex.exp (Complex.I * (ψ : ℂ))) := by
  rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
  · rw [(epPetalBranch_zero_and_two_pi c k).1, zero_pow k.pos.ne']; simp
  rcases eq_or_lt_of_le hψ.2 with rfl | hψ2pi
  · rw [(epPetalBranch_zero_and_two_pi c k).2, zero_pow k.pos.ne']
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat,
        show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_two_pi_mul_I]
    rw [hexp, sub_self, mul_zero]
  have hsin : 0 < Real.sin (ψ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hrad_nonneg : 0 ≤ 2 * c * Real.sin (ψ / 2) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [epPetalBranch_def, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hrad_nonneg, one_div_mul_cancel hN_ne, Real.rpow_one, ← Complex.exp_nat_mul]
  have harg : (N : ℂ) * (Complex.I *
      (((ψ - Real.pi + 4 * Real.pi * (k.val : ℝ)) / (2 * (N : ℝ)) : ℝ) : ℂ)) =
      (Complex.I * ((ψ : ℂ) / 2) - Complex.I * ((Real.pi : ℂ) / 2)) +
        (k.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hN_c]; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_sub,
    show Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]
  have hsinC : (Real.sin (ψ / 2) : ℂ) =
      (Complex.exp (Complex.I * ((ψ : ℂ) / 2)) - Complex.exp (-Complex.I * ((ψ : ℂ) / 2))) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    rw [show -((ψ : ℂ) / 2) * Complex.I = -Complex.I * ((ψ : ℂ) / 2) by ring,
      show ((ψ : ℂ) / 2) * Complex.I = Complex.I * ((ψ : ℂ) / 2) by ring]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, hsinC]
  have hexp_mul : Complex.exp (Complex.I * ((ψ : ℂ) / 2)) *
      Complex.exp (Complex.I * ((ψ : ℂ) / 2)) = Complex.exp (Complex.I * (ψ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_inv : Complex.exp (-Complex.I * ((ψ : ℂ) / 2)) *
      Complex.exp (Complex.I * ((ψ : ℂ) / 2)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ((ψ : ℂ) / 2) + Complex.I * ((ψ : ℂ) / 2) = 0 by ring,
      Complex.exp_zero]
  calc (2 * (c : ℂ) * ((Complex.exp (Complex.I * ((ψ : ℂ) / 2)) -
        Complex.exp (-Complex.I * ((ψ : ℂ) / 2))) / (2 * Complex.I))) *
      (Complex.exp (Complex.I * ((ψ : ℂ) / 2)) / Complex.I)
      = (c : ℂ) * -(Complex.exp (Complex.I * ((ψ : ℂ) / 2)) *
          Complex.exp (Complex.I * ((ψ : ℂ) / 2)) -
          Complex.exp (-Complex.I * ((ψ : ℂ) / 2)) *
          Complex.exp (Complex.I * ((ψ : ℂ) / 2))) := by
        field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    _ = (c : ℂ) * (1 - Complex.exp (Complex.I * (ψ : ℂ))) := by
        rw [hexp_mul, hexp_inv]; ring

/-- Along the open arc `ψ ∈ (0, 2π)` (`c > 0`), all `N` petal branches are pairwise distinct. -/
theorem epPetalBranch_injective {N : ℕ} {c : ℝ} (hc : 0 < c) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Function.Injective (fun k : Fin N ↦ epPetalBranch N c k ψ) := by
  intro k₁ k₂ heq
  have hsin : 0 < Real.sin (ψ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.1]) (by linarith [hψ.2])
  have hrad : (((2 * c * Real.sin (ψ / 2)) ^ (1 / (N : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  dsimp only at heq
  rw [epPetalBranch_def, epPetalBranch_def] at heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hrad heq)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k₁.pos.ne'
  have hI : Complex.I * (((ψ - Real.pi + 4 * Real.pi * (k₁.val : ℝ)) / (2 * (N : ℝ)) : ℝ) : ℂ) =
      Complex.I * (((ψ - Real.pi + 4 * Real.pi * (k₂.val : ℝ)) / (2 * (N : ℝ)) +
        (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hm]; push_cast; ring
  have hreal := Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hI)
  field_simp [hN_ne] at hreal
  have hk_real : (k₁.val : ℝ) - (k₂.val : ℝ) = (m : ℝ) * (N : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero) (by linarith)
  have hk_int : (k₁.val : ℤ) - (k₂.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hk_real
  have hm0 : m = 0 := by
    have : (k₁.val : ℤ) < (N : ℤ) := by exact_mod_cast k₁.isLt
    have : (k₂.val : ℤ) < (N : ℤ) := by exact_mod_cast k₂.isLt
    nlinarith
  rw [hm0, zero_mul, sub_eq_zero] at hk_int
  exact Fin.ext (by omega)

/-- Disorder scaling `c ↦ κ * c` (`κ, c > 0`) scales every petal uniformly by `κ ^ (1 / N)`
without changing the `N`-petal closed-loop geometry. -/
theorem epPetalBranch_disorder_rescale {N : ℕ} {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (k : Fin N) {ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 (2 * Real.pi)) :
    epPetalBranch N (κ * c) k ψ = ((κ ^ (1 / (N : ℝ)) : ℝ) : ℂ) * epPetalBranch N c k ψ := by
  have hsin : 0 ≤ Real.sin (ψ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2])
  rw [epPetalBranch_def, epPetalBranch_def,
    show 2 * (κ * c) * Real.sin (ψ / 2) = κ * (2 * c * Real.sin (ψ / 2)) by ring,
    Real.mul_rpow hκ.le (by positivity), Complex.ofReal_mul, mul_assoc]

/-- Complex specialization of `disorderedHatanoNelson` along the marginally touching loop
`R_touch(ψ) = r₀ (1 - e^{i ψ})` (`ψ ∈ [0, 2π]`, touching `R = 0` at `ψ = 0, 2π`). -/
noncomputable def disorderedHatanoNelsonAtTouchLoop (a b c d m n θ φ r₀ ψ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (disorderedHatanoNelson a b c d m n θ φ).map
    (Polynomial.eval ((r₀ : ℂ) * (1 - Complex.exp (Complex.I * (ψ : ℂ)))))

theorem disorderedHatanoNelsonAtTouchLoop_def (a b c d m n θ φ r₀ ψ : ℝ) :
    disorderedHatanoNelsonAtTouchLoop a b c d m n θ φ r₀ ψ =
      (disorderedHatanoNelson a b c d m n θ φ).map
        (Polynomial.eval ((r₀ : ℂ) * (1 - Complex.exp (Complex.I * (ψ : ℂ))))) := by rfl

/-- Along the EP-4 marginally touching loop `(θ, φ) = (0, π / 2)` (`R = r₀ (1 - e^{i ψ})`,
`ψ ∈ [0, 2π]`), the `4` eigenmode branches form `4` closed petals meeting at `0` at `ψ = 0, 2π`
without permuting sheets, stay pairwise distinct on `(0, 2π)`, and rescale radially by
`(c * d * n) ^ (1 / 4)` under disorder. -/
theorem disorderedHatanoNelson_ep4_touch_petal_holonomy {c d n r₀ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hn : 0 < n) (hr₀ : 0 < r₀) (a b m : ℝ) {ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 (2 * Real.pi)) :
    let R : ℂ := (r₀ : ℂ) * (1 - Complex.exp (Complex.I * (ψ : ℂ)))
    let Hclean := (hatanoNelson4 0 (Real.pi / 2)).map (Polynomial.eval R)
    let Hdis := disorderedHatanoNelsonAtTouchLoop a b c d m n 0 (Real.pi / 2) r₀ ψ
    Hdis.charpoly = X ^ 4 - C (8 * ((c * d * n : ℝ) : ℂ) * R) ∧
      (∀ k : Fin 4,
        Hdis.charpoly.IsRoot (epPetalBranch 4 (8 * (c * d * n) * r₀) k ψ) ∧
        Hclean.charpoly.IsRoot (epPetalBranch 4 (8 * r₀) k ψ) ∧
        epPetalBranch 4 (8 * (c * d * n) * r₀) k 0 = 0 ∧
        epPetalBranch 4 (8 * (c * d * n) * r₀) k (2 * Real.pi) = 0 ∧
        epPetalBranch 4 (8 * (c * d * n) * r₀) k ψ =
          ((((c * d * n) ^ (1 / (4 : ℝ)) : ℝ) : ℂ)) * epPetalBranch 4 (8 * r₀) k ψ) ∧
      (ψ ∈ Set.Ioo 0 (2 * Real.pi) →
        Function.Injective (fun k : Fin 4 ↦ epPetalBranch 4 (8 * (c * d * n) * r₀) k ψ)) := by
  intro R Hclean Hdis
  have hcp_gen (a' b' c' d' m' n' : ℝ) :
      ((disorderedHatanoNelson a' b' c' d' m' n' 0 (Real.pi / 2)).map
        (Polynomial.eval R)).charpoly = X ^ 4 - C (8 * ((c' * d' * n' : ℝ) : ℂ) * R) := by
    change ((disorderedHatanoNelson a' b' c' d' m' n' 0 (Real.pi / 2)).map
      (Polynomial.evalRingHom R)).charpoly = _
    rw [Matrix.charpoly_map, charpoly_disorderedHatanoNelson]
    have hδ0 : hnDelta 0 (Real.pi / 2) = 0 := by simp [hnDelta_def]
    have hη0 : hnEta 0 = 0 := by simp [hnEta_def]
    have hΔR : (hnCapDelta 0 (Real.pi / 2)).eval R = R := by simp [hnCapDelta_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom, hδ0, hη0]
    norm_num [Polynomial.C_ofNat]; rw [hΔR]; ring
  have hdis_cp : Hdis.charpoly = X ^ 4 - C (8 * ((c * d * n : ℝ) : ℂ) * R) :=
    hcp_gen a b c d m n
  have hclean_cp : Hclean.charpoly = X ^ 4 - C (8 * R) := by
    dsimp only [Hclean]; rw [hatanoNelson4_def, hcp_gen 1 1 1 1 1 1]; norm_num
  have hcdn : 0 < c * d * n := mul_pos (mul_pos hc hd) hn
  have h8r : 0 < 8 * r₀ := by positivity
  refine ⟨hdis_cp, fun k ↦ ?_, fun hψo ↦ epPetalBranch_injective (by positivity) hψo⟩
  · have hpow_dis := epPetalBranch_pow (N := 4) (by positivity : 0 < 8 * (c * d * n) * r₀) k hψ
    have hpow_clean := epPetalBranch_pow (N := 4) h8r k hψ
    have h0 := epPetalBranch_zero_and_two_pi (8 * (c * d * n) * r₀) k
    have hres := epPetalBranch_disorder_rescale (N := 4) hcdn h8r k hψ
    refine ⟨?_, ?_, h0.1, h0.2, ?_⟩
    · rw [Polynomial.IsRoot, hdis_cp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, hpow_dis]
      dsimp only [R]; push_cast; ring
    · rw [Polynomial.IsRoot, hclean_cp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, hpow_clean]
      dsimp only [R]; push_cast; ring
    · rw [show 8 * (c * d * n) * r₀ = c * d * n * (8 * r₀) by ring]; exact hres

/-- Along the EP-3 marginally touching loop `(θ, φ) = (π / 2, 0)` (`R = r₀ (1 - e^{i ψ})`,
`ψ ∈ [0, 2π]`), the `3` nonzero eigenmode branches form `3` closed petals meeting at `0` at
`ψ = 0, 2π`, stay pairwise distinct on `(0, 2π)`, and rescale radially by `(c * d) ^ (1 / 3)`. -/
theorem disorderedHatanoNelson_ep3_touch_petal_holonomy {c d r₀ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hr₀ : 0 < r₀) (a b m n : ℝ) {ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 (2 * Real.pi)) :
    let R : ℂ := (r₀ : ℂ) * (1 - Complex.exp (Complex.I * (ψ : ℂ)))
    let Hclean := (hatanoNelson4 (Real.pi / 2) 0).map (Polynomial.eval R)
    let Hdis := disorderedHatanoNelsonAtTouchLoop a b c d m n (Real.pi / 2) 0 r₀ ψ
    Hdis.charpoly = X * (X ^ 3 - C (4 * ((c * d : ℝ) : ℂ) * R)) ∧
      (∀ k : Fin 3,
        Hdis.charpoly.IsRoot (epPetalBranch 3 (4 * (c * d) * r₀) k ψ) ∧
        Hclean.charpoly.IsRoot (epPetalBranch 3 (4 * r₀) k ψ) ∧
        epPetalBranch 3 (4 * (c * d) * r₀) k 0 = 0 ∧
        epPetalBranch 3 (4 * (c * d) * r₀) k (2 * Real.pi) = 0 ∧
        epPetalBranch 3 (4 * (c * d) * r₀) k ψ =
          ((((c * d) ^ (1 / (3 : ℝ)) : ℝ) : ℂ)) * epPetalBranch 3 (4 * r₀) k ψ) ∧
      (ψ ∈ Set.Ioo 0 (2 * Real.pi) →
        Function.Injective (fun k : Fin 3 ↦ epPetalBranch 3 (4 * (c * d) * r₀) k ψ)) := by
  intro R Hclean Hdis
  have hcp_gen (a' b' c' d' m' n' : ℝ) :
      ((disorderedHatanoNelson a' b' c' d' m' n' (Real.pi / 2) 0).map
        (Polynomial.eval R)).charpoly = X * (X ^ 3 - C (4 * ((c' * d' : ℝ) : ℂ) * R)) := by
    change ((disorderedHatanoNelson a' b' c' d' m' n' (Real.pi / 2) 0).map
      (Polynomial.evalRingHom R)).charpoly = _
    rw [Matrix.charpoly_map, charpoly_disorderedHatanoNelson]
    have hδ0 : hnDelta (Real.pi / 2) 0 = 0 := by simp [hnDelta_def]
    have hΔ0 : hnCapDelta (Real.pi / 2) 0 = 0 := by simp [hnCapDelta_def]
    have hηR : (hnEta (Real.pi / 2)).eval R = R := by simp [hnEta_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom, hδ0, hΔ0]
    norm_num [Polynomial.C_ofNat]; rw [hηR]; ring
  have hdis_cp : Hdis.charpoly = X * (X ^ 3 - C (4 * ((c * d : ℝ) : ℂ) * R)) :=
    hcp_gen a b c d m n
  have hclean_cp : Hclean.charpoly = X * (X ^ 3 - C (4 * R)) := by
    dsimp only [Hclean]; rw [hatanoNelson4_def, hcp_gen 1 1 1 1 1 1]; norm_num
  have hcd : 0 < c * d := mul_pos hc hd
  have h4r : 0 < 4 * r₀ := by positivity
  refine ⟨hdis_cp, fun k ↦ ?_, fun hψo ↦ epPetalBranch_injective (by positivity) hψo⟩
  · have hpow_dis := epPetalBranch_pow (N := 3) (by positivity : 0 < 4 * (c * d) * r₀) k hψ
    have hpow_clean := epPetalBranch_pow (N := 3) h4r k hψ
    have h0 := epPetalBranch_zero_and_two_pi (4 * (c * d) * r₀) k
    have hres := epPetalBranch_disorder_rescale (N := 3) hcd h4r k hψ
    refine ⟨?_, ?_, h0.1, h0.2, ?_⟩
    · rw [Polynomial.IsRoot, hdis_cp, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hpow_dis]
      refine mul_eq_zero_of_right _ ?_
      dsimp only [R]; push_cast; ring
    · rw [Polynomial.IsRoot, hclean_cp, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hpow_clean]
      refine mul_eq_zero_of_right _ ?_
      dsimp only [R]; push_cast; ring
    · rw [show 4 * (c * d) * r₀ = c * d * (4 * r₀) by ring]; exact hres

/-- Along the EP-2 marginally touching loop `(θ, φ) = (0, 0)` (`R = r₀ (1 - e^{i ψ})`,
`0 < r₀ < 1`, `ψ ∈ [0, 2π]`) with `a, b, c, d, m, n > 0`, the `4` eigenmode branches form two
pairs of closed `2`-petals meeting at `0` at `ψ = 0, 2π` and staying pairwise distinct on
`(0, 2π)`. -/
theorem disorderedHatanoNelson_ep2_touch_petal_holonomy {a b c d m n r₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) {ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 (2 * Real.pi)) :
    let R : ℝ → ℂ := fun φ ↦ (r₀ : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ)))
    let s : ℝ := a * c + b * d + m * n
    let p : ℝ := a * c * m * n
    let μ₁ : ℝ := (s + Real.sqrt (s ^ 2 - 4 * p)) / 2
    let μ₂ : ℝ := (s - Real.sqrt (s ^ 2 - 4 * p)) / 2
    let g : ℝ → ℂ := fun φ ↦ ((2 : ℂ) + R φ) ^ ((2 : ℂ)⁻¹)
    let petal₁ : Fin 2 → ℝ → ℂ := fun k φ ↦ epPetalBranch 2 (μ₁ * r₀) k φ * g φ
    let petal₂ : Fin 2 → ℝ → ℂ := fun k φ ↦ epPetalBranch 2 (μ₂ * r₀) k φ * g φ
    let Hdis := disorderedHatanoNelsonAtTouchLoop a b c d m n 0 0 r₀ ψ
    Hdis.charpoly =
        (X ^ 2 - C (((μ₁ : ℂ) * R ψ) * (2 + R ψ))) *
          (X ^ 2 - C (((μ₂ : ℂ) * R ψ) * (2 + R ψ))) ∧
      (∀ k : Fin 2,
        Hdis.charpoly.IsRoot (petal₁ k ψ) ∧ Hdis.charpoly.IsRoot (petal₂ k ψ) ∧
        petal₁ k 0 = 0 ∧ petal₁ k (2 * Real.pi) = 0 ∧
        petal₂ k 0 = 0 ∧ petal₂ k (2 * Real.pi) = 0) ∧
      (ψ ∈ Set.Ioo 0 (2 * Real.pi) → Function.Injective
        (Sum.elim (fun k : Fin 2 ↦ petal₁ k ψ) (fun k : Fin 2 ↦ petal₂ k ψ))) := by
  intro R s p μ₁ μ₂ g petal₁ petal₂ Hdis
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hdisc : 0 < s ^ 2 - 4 * p := ep2_quad_disc_pos ha hb hc hd hm hn
  obtain ⟨hμ₁_pos, hμ₂_pos, hμ_ne, hμ_sum, hμ_prod⟩ := ep2_quad_roots_pos hs_pos hp_pos hdisc
  have hcp : Hdis.charpoly =
      (X ^ 2 - C (((μ₁ : ℂ) * R ψ) * (2 + R ψ))) *
        (X ^ 2 - C (((μ₂ : ℂ) * R ψ) * (2 + R ψ))) := by
    dsimp only [Hdis, disorderedHatanoNelsonAtTouchLoop]
    rw [disorderedHatanoNelson_theta_zero_phi_zero_charpoly]
    have hsumC : ((μ₁ : ℂ) + (μ₂ : ℂ)) = (s : ℂ) := by exact_mod_cast hμ_sum
    have hprodC : ((μ₁ : ℂ) * (μ₂ : ℂ)) = (p : ℂ) := by exact_mod_cast hμ_prod
    trans (X ^ 4 - C (((μ₁ : ℂ) + (μ₂ : ℂ)) * R ψ * (2 + R ψ)) * X ^ 2 +
        C (((μ₁ : ℂ) * (μ₂ : ℂ)) * (R ψ) ^ 2 * (2 + R ψ) ^ 2))
    · rw [hsumC, hprodC]
    · simp only [map_add, map_mul, map_pow]; ring
  have hg_sq : ∀ φ : ℝ, (g φ) ^ 2 = (2 : ℂ) + R φ :=
    fun φ ↦ Complex.cpow_nat_inv_pow _ (by decide)
  have h2R_ne : (2 : ℂ) + R ψ ≠ 0 := by
    intro h0
    have hnorm : ‖R ψ‖ = ‖(-2 : ℂ)‖ := by rw [← eq_neg_of_add_eq_zero_right h0]
    have hRle : ‖R ψ‖ ≤ 2 * r₀ := by
      dsimp only [R]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
      have h1 : ‖1 - Complex.exp (Complex.I * (ψ : ℂ))‖ ≤ 2 := by
        calc ‖1 - Complex.exp (Complex.I * (ψ : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (ψ : ℂ))‖ := norm_sub_le _ _
          _ = 1 + 1 := by simp
          _ = 2 := by norm_num
      nlinarith
    have h2norm : ‖(-2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hg_ne : g ψ ≠ 0 := by
    intro h0
    apply h2R_ne
    have hsq := hg_sq ψ
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact hsq.symm
  refine ⟨hcp, fun k ↦ ?_, fun hψo ↦ ?_⟩
  · have hpow₁ : epPetalBranch 2 (μ₁ * r₀) k ψ ^ 2 = ((μ₁ : ℂ) * R ψ) := by
      rw [epPetalBranch_pow (N := 2) (mul_pos hμ₁_pos hr₀) k hψ]
      dsimp only [R, μ₁]; push_cast; ring
    have hpow₂ : epPetalBranch 2 (μ₂ * r₀) k ψ ^ 2 = ((μ₂ : ℂ) * R ψ) := by
      rw [epPetalBranch_pow (N := 2) (mul_pos hμ₂_pos hr₀) k hψ]
      dsimp only [R, μ₂]; push_cast; ring
    have h01 := epPetalBranch_zero_and_two_pi (μ₁ * r₀) k
    have h02 := epPetalBranch_zero_and_two_pi (μ₂ * r₀) k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Polynomial.IsRoot, hcp]
      simp only [petal₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, mul_pow, hpow₁, hg_sq ψ]
      dsimp only [R]; ring
    · rw [Polynomial.IsRoot, hcp]
      simp only [petal₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, mul_pow, hpow₂, hg_sq ψ]
      dsimp only [R]; ring
    · dsimp only [petal₁]; rw [h01.1, zero_mul]
    · dsimp only [petal₁]; rw [h01.2, zero_mul]
    · dsimp only [petal₂]; rw [h02.1, zero_mul]
    · dsimp only [petal₂]; rw [h02.2, zero_mul]
  · have hR_ne : R ψ ≠ 0 := by
      dsimp only [R]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') ?_
      intro h0
      have hexp1 : Complex.exp (Complex.I * (ψ : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
      rw [Complex.exp_eq_one_iff] at hexp1
      rcases hexp1 with ⟨m, hm⟩
      have hI : Complex.I * (ψ : ℂ) = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        rw [hm]; push_cast; ring
      have hreal := Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hI)
      have h0lt := hψo.1
      have hlt2pi := hψo.2
      have hm_lt : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hm_gt : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
      have hm_int_lt : m < 1 := by exact_mod_cast hm_lt
      have hm_int_gt : 0 < m := by exact_mod_cast hm_gt
      omega
    intro x y hxy
    rcases x with k₁ | k₁ <;> rcases y with k₂ | k₂
    · simp only [Sum.elim_inl] at hxy
      congr 1
      exact epPetalBranch_injective (mul_pos hμ₁_pos hr₀) hψo (mul_right_cancel₀ hg_ne hxy)
    · exfalso
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      have hsq := congrArg (· ^ 2) hxy
      dsimp only [petal₁, petal₂] at hsq
      have hp₁ : epPetalBranch 2 (μ₁ * r₀) k₁ ψ ^ 2 = (μ₁ : ℂ) * R ψ := by
        rw [epPetalBranch_pow (N := 2) (mul_pos hμ₁_pos hr₀) k₁ hψ]
        dsimp only [R, μ₁]; push_cast; ring
      have hp₂ : epPetalBranch 2 (μ₂ * r₀) k₂ ψ ^ 2 = (μ₂ : ℂ) * R ψ := by
        rw [epPetalBranch_pow (N := 2) (mul_pos hμ₂_pos hr₀) k₂ hψ]
        dsimp only [R, μ₂]; push_cast; ring
      rw [mul_pow, mul_pow, hp₁, hp₂, hg_sq ψ] at hsq
      have h12 : ((μ₁ : ℂ) * R ψ) * (2 + R ψ) = ((μ₂ : ℂ) * R ψ) * (2 + R ψ) := by
        simpa [R] using hsq
      exact hμ_ne (Complex.ofReal_inj.mp
        (mul_right_cancel₀ hR_ne (mul_right_cancel₀ h2R_ne h12)))
    · exfalso
      simp only [Sum.elim_inr, Sum.elim_inl] at hxy
      have hsq := congrArg (· ^ 2) hxy
      dsimp only [petal₁, petal₂] at hsq
      have hp₁ : epPetalBranch 2 (μ₁ * r₀) k₂ ψ ^ 2 = (μ₁ : ℂ) * R ψ := by
        rw [epPetalBranch_pow (N := 2) (mul_pos hμ₁_pos hr₀) k₂ hψ]
        dsimp only [R, μ₁]; push_cast; ring
      have hp₂ : epPetalBranch 2 (μ₂ * r₀) k₁ ψ ^ 2 = (μ₂ : ℂ) * R ψ := by
        rw [epPetalBranch_pow (N := 2) (mul_pos hμ₂_pos hr₀) k₁ hψ]
        dsimp only [R, μ₂]; push_cast; ring
      rw [mul_pow, mul_pow, hp₂, hp₁, hg_sq ψ] at hsq
      have h21 : ((μ₂ : ℂ) * R ψ) * (2 + R ψ) = ((μ₁ : ℂ) * R ψ) * (2 + R ψ) := by
        simpa [R] using hsq
      exact hμ_ne (Complex.ofReal_inj.mp
        (mul_right_cancel₀ hR_ne (mul_right_cancel₀ h2R_ne h21))).symm
    · simp only [Sum.elim_inr] at hxy
      congr 1
      exact epPetalBranch_injective (mul_pos hμ₂_pos hr₀) hψo (mul_right_cancel₀ hg_ne hxy)

end Papers.arxiv_2301_13485
