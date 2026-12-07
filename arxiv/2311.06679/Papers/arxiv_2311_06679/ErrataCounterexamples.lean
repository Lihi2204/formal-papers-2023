module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v3), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06679.BipartiteWeakEntanglement
public import Papers.arxiv_2311_06679.CompressionChannels
public import Papers.arxiv_2311_06679.WeakValueChannels

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Constructive joint-hypothesis non-vacuity witnesses for `IsMinRetainedEfficientLCC` and
`IsEfficientLCC` (with non-trivial gauge operator in dimension 3), together with explicit
counterexamples on canonical carriers documenting verified source discrepancies in
`LCC-main-v3.tex` (`L156-L158`, `L337-L339`, `L373`, `L423`,
`L429`, `L492`, `L701-L703`, `L991`), all proved under standard Lean axioms.

## Main declarations

- Joint-hypothesis non-vacuity witnesses: `nonvacuity_isMinRetainedEfficientLCC`,
  `nonvacuity_isEfficientLCC_nontrivialGauge`.
- Note 1 (`L156-L158`, `L701-L703` — null-POVM post-measurement QFI limit):
  `nullPOVMExState`, `nullPOVMExStateDeriv`, `nullPOVMExPOVM`,
  `tendsto_postStateQFI_nullPOVMEx_one`, `not_tendsto_postStateQFI_nullPOVMEx_zero`.
- Note 2 (`L337-L339`, Eq. (9) — missing factor `1/2` in two-level LCC):
  `printedTwoLevelLCCMatrix`, `printedTwoLevelLCCPOVM`,
  `printedTwoLevelLCCMatrix_not_isEfficientLCC`.
- Note 3 (`L423`, `L429` — WVA rank-1 gain at `θ = π/2` and meter-side LCC scaling):
  `wvaSpinPOVM_pi_div_two_gain_ne_inv_sin_sq`, `meterLCC_gain_ne_inv_sq`.
- Note 4 (`L373`, `L991`, `L492` — weak-entanglement cross-term factor and ket index):
  `partialTraceRight_weakEntanglement_cross_ne_without_factor`, `spinKet_self_not_orthogonal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace Filter
open scoped ComplexOrder Topology Kronecker Matrix

section NonVacuityWitnesses

/-- Unconditional joint-hypothesis non-vacuity witness for `IsMinRetainedEfficientLCC` on
`EuclideanSpace ℂ (Fin 2)` using `twoLevelLCCPOVM 1 (1 / 4) 0`, achieving zero loss and
compression capacity and gain `4 > 1`. -/
theorem nonvacuity_isMinRetainedEfficientLCC :
    let ψ := twoLevelState 1 0
    let ψ' := twoLevelStateDeriv 1 0
    let E := twoLevelLCCPOVM 1 (1 / 4) 0
    ‖ψ‖ = 1 ∧ 0 < pureQFI ψ ψ' ∧
      IsMinRetainedEfficientLCC ψ ψ' E {true} ∧
      compressionLoss ψ ψ' E {true} = 0 ∧
      1 < compressionCapacity ψ E {true} ∧
      1 < compressionGain ψ ψ' E {true} := by
  intro ψ ψ' E
  obtain ⟨hlcc, hcap, hgain⟩ :=
    twoLevelLCCPOVM_isMinRetainedEfficientLCC (Δ := 1) (lam := 1 / 4)
      one_ne_zero (by norm_num) (by norm_num) 0
  have heff := (isMinRetainedEfficientLCC_iff.mp hlcc).1
  refine ⟨norm_twoLevelState 1 0, ?_, hlcc, (isEfficientLCC_iff.mp heff).2.2.2.1, ?_, ?_⟩
  · rw [pureQFI_twoLevelState]; norm_num
  · rw [hcap]; norm_num
  · rw [hgain]; norm_num

/-- Non-degenerate 3-dimensional witness for `IsEfficientLCC` (and `IsMinRetainedEfficientLCC`)
using `jasBinaryPOVM` on `EuclideanSpace ℂ (Fin 3)`, showing that the Theorem 2 gauge operator
`Λ` is genuinely non-trivial (`∀ c : ℂ, Λ ≠ c • |ψ⟩⟨ψ|`) when `dim H ≥ 3`. -/
theorem nonvacuity_isEfficientLCC_nontrivialGauge :
    let ψ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let ψ' : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let E := jasBinaryPOVM ψ (1 / 4)
    ‖ψ‖ = 1 ∧ 0 < pureQFI ψ ψ' ∧
      IsEfficientLCC ψ ψ' E {true} ∧
      IsMinRetainedEfficientLCC ψ ψ' E {true} ∧
      ∀ c : ℂ, lccGauge ψ ψ' E true ≠ c • pureDensity ψ := by
  intro ψ ψ' E
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have horth_inner : ⟪ψ, ψ'⟫_ℂ = 0 := by simp [ψ, ψ', EuclideanSpace.inner_single_left]
  have horth : orthDeriv ψ ψ' = ψ' := by rw [orthDeriv_def, horth_inner, zero_smul, sub_zero]
  have hψ' : ‖ψ'‖ = 1 := by simp [ψ']
  have hne : orthDeriv ψ ψ' ≠ 0 := by
    rw [horth]; exact norm_ne_zero_iff.mp (by rw [hψ']; exact one_ne_zero)
  obtain ⟨hmin, _, _⟩ :=
    jasBinaryPOVM_isMinRetainedEfficientLCC (lam := 1 / 4) hψ hne (by norm_num) (by norm_num)
  have heff : IsEfficientLCC ψ ψ' E {true} := (isMinRetainedEfficientLCC_iff.mp hmin).1
  have hq : lccWeight ψ ψ' E true = 1 := (lcc_binary_retained heff).1
  refine ⟨hψ, (pureQFI_pos_iff ψ ψ').mpr hne, heff, hmin, fun c hc ↦ ?_⟩
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦ T e₂) hc
  have hlhs : lccGauge ψ ψ' E true e₂ = e₂ := by
    dsimp only [E]
    rw [lccGauge_apply, hq, Complex.ofReal_one, one_smul, jasBinaryPOVM_true, add_apply, smul_apply,
      one_apply_eq_self, pureDensity_apply, orthProj_apply, normOrthDeriv_def, horth, hψ']
    simp [ψ, ψ', e₂, EuclideanSpace.inner_single_left]
  have hrhs : (c • pureDensity ψ) e₂ = 0 := by simp [ψ, e₂, EuclideanSpace.inner_single_left]
  rw [hlhs, hrhs] at h1
  have he2 : e₂ ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) h0
    simp [e₂] at this
  exact he2 h1

end NonVacuityWitnesses

section Erratum1NullPOVM

/-- Smooth normalized 3-level state curve `|ψ_y⟩ = (cos y, sin y cos(y/2), sin y sin(y/2))`
exhibiting a null POVM operator at `y = 0` with constant post-measurement QFI `1` for `y ≠ 0`. -/
def nullPOVMExState (y : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2
    ![(Real.cos y : ℂ), (Real.sin y * Real.cos (y / 2) : ℂ),
      (Real.sin y * Real.sin (y / 2) : ℂ)]

/-- Definitional expansion of `nullPOVMExState`. -/
theorem nullPOVMExState_def (y : ℝ) :
    nullPOVMExState y = WithLp.toLp 2
      ![(Real.cos y : ℂ), (Real.sin y * Real.cos (y / 2) : ℂ),
        (Real.sin y * Real.sin (y / 2) : ℂ)] := by rfl

/-- Coordinate evaluation of `nullPOVMExState`. -/
@[simp]
theorem nullPOVMExState_apply (y : ℝ) (i : Fin 3) :
    nullPOVMExState y i =
      ![(Real.cos y : ℂ), (Real.sin y * Real.cos (y / 2) : ℂ),
        (Real.sin y * Real.sin (y / 2) : ℂ)] i := by rfl

/-- Parameter derivative `|∂_y ψ_y⟩` of `nullPOVMExState`. -/
def nullPOVMExStateDeriv (y : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2
    ![(-Real.sin y : ℂ),
      (Real.cos y * Real.cos (y / 2) - (1 / 2 : ℝ) * Real.sin y * Real.sin (y / 2) : ℂ),
      (Real.cos y * Real.sin (y / 2) + (1 / 2 : ℝ) * Real.sin y * Real.cos (y / 2) : ℂ)]

/-- Definitional expansion of `nullPOVMExStateDeriv`. -/
theorem nullPOVMExStateDeriv_def (y : ℝ) :
    nullPOVMExStateDeriv y = WithLp.toLp 2
      ![(-Real.sin y : ℂ),
        (Real.cos y * Real.cos (y / 2) - (1 / 2 : ℝ) * Real.sin y * Real.sin (y / 2) : ℂ),
        (Real.cos y * Real.sin (y / 2) + (1 / 2 : ℝ) * Real.sin y * Real.cos (y / 2) : ℂ)] := by
  rfl

/-- Coordinate evaluation of `nullPOVMExStateDeriv`. -/
@[simp]
theorem nullPOVMExStateDeriv_apply (y : ℝ) (i : Fin 3) :
    nullPOVMExStateDeriv y i =
      ![(-Real.sin y : ℂ),
        (Real.cos y * Real.cos (y / 2) - (1 / 2 : ℝ) * Real.sin y * Real.sin (y / 2) : ℂ),
        (Real.cos y * Real.sin (y / 2) + (1 / 2 : ℝ) * Real.sin y * Real.cos (y / 2) : ℂ)] i := by
  rfl

/-- Binary rank-2 / rank-1 projective POVM `E_true = |1⟩⟨1| + |2⟩⟨2|`, `E_false = |0⟩⟨0|` on
`EuclideanSpace ℂ (Fin 3)`. -/
def nullPOVMExPOVM : Bool →
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
  | true =>
      pureDensity (EuclideanSpace.single 1 (1 : ℂ)) +
        pureDensity (EuclideanSpace.single 2 (1 : ℂ))
  | false => pureDensity (EuclideanSpace.single 0 (1 : ℂ))

/-- Definitional expansion of `nullPOVMExPOVM`. -/
theorem nullPOVMExPOVM_def (b : Bool) :
    nullPOVMExPOVM b =
      if b then
        pureDensity (EuclideanSpace.single 1 (1 : ℂ)) +
          pureDensity (EuclideanSpace.single 2 (1 : ℂ))
      else pureDensity (EuclideanSpace.single 0 (1 : ℂ)) := by
  cases b <;> rfl

/-- Evaluation of `nullPOVMExPOVM` on `true`. -/
@[simp]
theorem nullPOVMExPOVM_true :
    nullPOVMExPOVM true =
      pureDensity (EuclideanSpace.single 1 (1 : ℂ)) +
        pureDensity (EuclideanSpace.single 2 (1 : ℂ)) := by rfl

/-- Evaluation of `nullPOVMExPOVM` on `false`. -/
@[simp]
theorem nullPOVMExPOVM_false :
    nullPOVMExPOVM false = pureDensity (EuclideanSpace.single 0 (1 : ℂ)) := by rfl

private lemma hasDerivAt_nullPOVMExState (y : ℝ) :
    HasDerivAt nullPOVMExState (nullPOVMExStateDeriv y) y := by
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) y := by
    simpa using (hasDerivAt_id y).div_const 2
  have hd0 : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) ((-Real.sin y : ℝ) : ℂ) y :=
    (Real.hasDerivAt_cos y).ofReal_comp
  have hd1 : HasDerivAt (fun t : ℝ ↦ ((Real.sin t * Real.cos (t / 2) : ℝ) : ℂ))
      ((Real.cos y * Real.cos (y / 2) -
        (1 / 2 : ℝ) * Real.sin y * Real.sin (y / 2) : ℝ) : ℂ) y := by
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (y / 2) * (1 / 2 : ℝ)) y :=
      HasDerivAt.comp (h₂ := Real.cos) y (Real.hasDerivAt_cos (y / 2)) hhalf
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.cos (t / 2))
        (Real.cos y * Real.cos (y / 2) - (1 / 2 : ℝ) * Real.sin y * Real.sin (y / 2)) y :=
      ((Real.hasDerivAt_sin y).mul hc).congr_deriv (by ring)
    exact hmul.ofReal_comp
  have hd2 : HasDerivAt (fun t : ℝ ↦ ((Real.sin t * Real.sin (t / 2) : ℝ) : ℂ))
      ((Real.cos y * Real.sin (y / 2) +
        (1 / 2 : ℝ) * Real.sin y * Real.cos (y / 2) : ℝ) : ℂ) y := by
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (y / 2) * (1 / 2 : ℝ)) y :=
      HasDerivAt.comp (h₂ := Real.sin) y (Real.hasDerivAt_sin (y / 2)) hhalf
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.sin (t / 2))
        (Real.cos y * Real.sin (y / 2) + (1 / 2 : ℝ) * Real.sin y * Real.cos (y / 2)) y :=
      ((Real.hasDerivAt_sin y).mul hs).congr_deriv (by ring)
    exact hmul.ofReal_comp
  have hsum := ((hd0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))).add
    (hd1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℂ)))).add
    (hd2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℂ)))
  have hfn : (fun t : ℝ ↦
      (Real.cos t : ℂ) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        ((Real.sin t * Real.cos (t / 2) : ℝ) : ℂ) • EuclideanSpace.single (1 : Fin 3) (1 : ℂ) +
        ((Real.sin t * Real.sin (t / 2) : ℝ) : ℂ) • EuclideanSpace.single (2 : Fin 3) (1 : ℂ)) =
      nullPOVMExState := by
    ext t i; fin_cases i <;> simp
  change HasDerivAt (fun t : ℝ ↦
      (Real.cos t : ℂ) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        ((Real.sin t * Real.cos (t / 2) : ℝ) : ℂ) • EuclideanSpace.single (1 : Fin 3) (1 : ℂ) +
        ((Real.sin t * Real.sin (t / 2) : ℝ) : ℂ) • EuclideanSpace.single (2 : Fin 3) (1 : ℂ))
    _ y at hsum
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  ext i; fin_cases i <;> simp

private lemma continuous_nullPOVMExStateDeriv : Continuous nullPOVMExStateDeriv := by
  have hfn : nullPOVMExStateDeriv = fun t : ℝ ↦
      ((-Real.sin t : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        ((Real.cos t * Real.cos (t / 2) -
          (1 / 2 : ℝ) * Real.sin t * Real.sin (t / 2) : ℝ) : ℂ) •
            EuclideanSpace.single (1 : Fin 3) (1 : ℂ) +
        ((Real.cos t * Real.sin (t / 2) +
          (1 / 2 : ℝ) * Real.sin t * Real.cos (t / 2) : ℝ) : ℂ) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
    ext t i; fin_cases i <;> simp
  rw [hfn]
  fun_prop

private lemma isOperatorPOVM_nullPOVMExPOVM : IsOperatorPOVM nullPOVMExPOVM := by
  rw [isOperatorPOVM_iff]
  refine ⟨fun b ↦ by cases b <;> simp [pureDensity_nonneg, add_nonneg], ?_⟩
  rw [Fintype.sum_bool, nullPOVMExPOVM_true, nullPOVMExPOVM_false]
  ext v i; fin_cases i <;> simp [pureDensity_apply, EuclideanSpace.inner_single_left, mul_comm]

private lemma nullPOVMExState_c0 (y : ℝ) : nullPOVMExState y 0 = (Real.cos y : ℂ) := rfl
private lemma nullPOVMExState_c1 (y : ℝ) :
    nullPOVMExState y 1 = (Real.sin y * Real.cos (y / 2) : ℂ) := rfl
private lemma nullPOVMExState_c2 (y : ℝ) :
    nullPOVMExState y 2 = (Real.sin y * Real.sin (y / 2) : ℂ) := rfl
private lemma nullPOVMExStateDeriv_c0 (y : ℝ) : nullPOVMExStateDeriv y 0 = (-Real.sin y : ℂ) := rfl
private lemma nullPOVMExStateDeriv_c1 (y : ℝ) :
    nullPOVMExStateDeriv y 1 =
      (Real.cos y * Real.cos (y / 2) - (1 / 2 : ℝ) * Real.sin y * Real.sin (y / 2) : ℂ) := rfl
private lemma nullPOVMExStateDeriv_c2 (y : ℝ) :
    nullPOVMExStateDeriv y 2 =
      (Real.cos y * Real.sin (y / 2) + (1 / 2 : ℝ) * Real.sin y * Real.cos (y / 2) : ℂ) := rfl

private lemma inner_nullPOVMExState_deriv (y : ℝ) :
    ⟪nullPOVMExState y, nullPOVMExStateDeriv y⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, nullPOVMExState_c0, nullPOVMExState_c1,
    nullPOVMExState_c2, nullPOVMExStateDeriv_c0, nullPOVMExStateDeriv_c1, nullPOVMExStateDeriv_c2,
    Complex.conj_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_sub]
  congr 1
  linear_combination Real.sin y * Real.cos y * Real.cos_sq_add_sin_sq (y / 2)

private lemma nullPOVMExPOVM_true_inner (u v : EuclideanSpace ℂ (Fin 3)) :
    ⟪u, nullPOVMExPOVM true v⟫_ℂ = star (u 1) * v 1 + star (u 2) * v 2 := by
  rw [nullPOVMExPOVM_true, add_apply, pureDensity_apply, pureDensity_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    inner_add_right, inner_smul_right, inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp [mul_comm]

private lemma postStateQFI_nullPOVMEx_eq_one {y : ℝ} (hsin : Real.sin y ≠ 0) :
    postStateQFI (nullPOVMExState y) (nullPOVMExStateDeriv y) nullPOVMExPOVM true = 1 := by
  have horth : orthDeriv (nullPOVMExState y) (nullPOVMExStateDeriv y) =
      nullPOVMExStateDeriv y := by
    rw [orthDeriv_def, inner_nullPOVMExState_deriv y, zero_smul, sub_zero]
  have htrig : Real.cos (y / 2) ^ 2 + Real.sin (y / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (y / 2)
  have hprob : outcomeProb (nullPOVMExState y) nullPOVMExPOVM true = Real.sin y ^ 2 := by
    rw [outcomeProb_def, nullPOVMExPOVM_true_inner, nullPOVMExState_c1, nullPOVMExState_c2]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
    linear_combination Real.sin y ^ 2 * htrig
  have hnum1 : (⟪orthDeriv (nullPOVMExState y) (nullPOVMExStateDeriv y),
      nullPOVMExPOVM true (orthDeriv (nullPOVMExState y) (nullPOVMExStateDeriv y))⟫_ℂ).re =
      Real.cos y ^ 2 + (1 / 4 : ℝ) * Real.sin y ^ 2 := by
    rw [horth, nullPOVMExPOVM_true_inner, nullPOVMExStateDeriv_c1, nullPOVMExStateDeriv_c2]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.ofReal_re]
    linear_combination (Real.cos y ^ 2 + (1 / 4 : ℝ) * Real.sin y ^ 2) * htrig
  have hcross : ⟪orthDeriv (nullPOVMExState y) (nullPOVMExStateDeriv y),
      nullPOVMExPOVM true (nullPOVMExState y)⟫_ℂ = ((Real.sin y * Real.cos y : ℝ) : ℂ) := by
    rw [horth, nullPOVMExPOVM_true_inner, nullPOVMExState_c1, nullPOVMExState_c2,
      nullPOVMExStateDeriv_c1, nullPOVMExStateDeriv_c2]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub]
    congr 1
    linear_combination Real.sin y * Real.cos y * htrig
  rw [postStateQFI_def, hprob, hnum1, hcross, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsin2 : Real.sin y ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  field_simp
  ring

/-- **Erratum 1 (`LCC-main-v3.tex:156-158, 701-703`)**: Along `nullPOVMExState`, `nullPOVMExPOVM`
is a genuine POVM satisfying all null-POVM hypotheses at `x = 0` (`E_true |ψ_0⟩ = 0` and
`E_true |∂_x^⊥ ψ_0⟩ ≠ 0`), yet `postStateQFI (ψ y) (ψ' y) E true = 1` identically near `0`
(excluding `0`), so `lim_{y → 0} I(σ_{y|true}) = 1` while
`lim_{y → 0} p(true|y) I(σ_{y|true}) = 0`. -/
theorem tendsto_postStateQFI_nullPOVMEx_one :
    IsOperatorPOVM nullPOVMExPOVM ∧
      ‖nullPOVMExState 0‖ = 1 ∧
      HasDerivAt nullPOVMExState (nullPOVMExStateDeriv 0) 0 ∧
      ContinuousAt nullPOVMExStateDeriv 0 ∧
      nullPOVMExPOVM true (nullPOVMExState 0) = 0 ∧
      nullPOVMExPOVM true (orthDeriv (nullPOVMExState 0) (nullPOVMExStateDeriv 0)) ≠ 0 ∧
      Filter.Tendsto
        (fun y ↦ postStateQFI (nullPOVMExState y) (nullPOVMExStateDeriv y) nullPOVMExPOVM true)
        (𝓝[≠] 0) (𝓝 1) ∧
      Filter.Tendsto
        (fun y ↦ outcomeProb (nullPOVMExState y) nullPOVMExPOVM true *
          postStateQFI (nullPOVMExState y) (nullPOVMExStateDeriv y) nullPOVMExPOVM true)
        (𝓝[≠] 0) (𝓝 0) := by
  have hnorm0 : ‖nullPOVMExState 0‖ = 1 := by
    have h0 : nullPOVMExState 0 = EuclideanSpace.single 0 (1 : ℂ) := by
      ext i; fin_cases i <;> simp
    rw [h0]; simp
  have hnull : nullPOVMExPOVM true (nullPOVMExState 0) = 0 := by
    ext i; fin_cases i <;> simp [pureDensity_apply, EuclideanSpace.inner_single_left]
  have hnonzero :
      nullPOVMExPOVM true (orthDeriv (nullPOVMExState 0) (nullPOVMExStateDeriv 0)) ≠ 0 := by
    rw [orthDeriv_def, inner_nullPOVMExState_deriv 0, zero_smul, sub_zero]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h0
    simp [pureDensity_apply, EuclideanSpace.inner_single_left] at h1
  have hev : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝[≠] 0]
      (fun y ↦ postStateQFI (nullPOVMExState y) (nullPOVMExStateDeriv y) nullPOVMExPOVM true) := by
    have hmem : Set.Ioo (-Real.pi) Real.pi ∩ {y : ℝ | y ≠ 0} ∈ 𝓝[≠] (0 : ℝ) :=
      Filter.inter_mem
        (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos))
        self_mem_nhdsWithin
    filter_upwards [hmem] with y ⟨hy_ioo, hy0⟩
    have hsin : Real.sin y ≠ 0 := by
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hy_ioo.1).ne
      · exact False.elim (hy0 rfl)
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt hy_ioo.2).ne'
    exact (postStateQFI_nullPOVMEx_eq_one hsin).symm
  refine ⟨isOperatorPOVM_nullPOVMExPOVM, hnorm0, hasDerivAt_nullPOVMExState 0,
    continuous_nullPOVMExStateDeriv.continuousAt, hnull, hnonzero,
    tendsto_const_nhds.congr' hev,
    tendsto_outcomeProb_mul_postStateQFI_nullPOVM (hasDerivAt_nullPOVMExState 0)
      continuous_nullPOVMExStateDeriv.continuousAt
      (isOperatorPOVM_nullPOVMExPOVM.nonneg true) hnull hnonzero⟩

/-- Direct refutation of the unweighted null-POVM limit claim `lim_{y → x} I(σ_{y|ω}) = 0`
in `LCC-main-v3.tex:156-158` and `LCC-main-v3.tex:701-703`. -/
theorem not_tendsto_postStateQFI_nullPOVMEx_zero :
    ¬ Filter.Tendsto
      (fun y ↦ postStateQFI (nullPOVMExState y) (nullPOVMExStateDeriv y) nullPOVMExPOVM true)
      (𝓝[≠] 0) (𝓝 0) := fun h0 ↦
  zero_ne_one (tendsto_nhds_unique h0 tendsto_postStateQFI_nullPOVMEx_one.2.2.2.2.2.2.1)

end Erratum1NullPOVM

section Erratum2TwoLevelFactor

/-- Literal `2 × 2` matrix printed in Eq. (9) (`eq:E-cm-2-level`, `LCC-main-v3.tex:337-339`),
which omits the factor of `1/2` in the off-diagonal entries `±i(1 - λ) sin(x Δ)`. -/
def printedTwoLevelLCCMatrix (Δ lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(lam : ℂ) * Complex.cos (x * Δ / 2) ^ 2 + Complex.sin (x * Δ / 2) ^ 2,
      Complex.I * (1 - (lam : ℂ)) * Complex.sin (x * Δ)],
    ![-Complex.I * (1 - (lam : ℂ)) * Complex.sin (x * Δ),
      Complex.cos (x * Δ / 2) ^ 2 + (lam : ℂ) * Complex.sin (x * Δ / 2) ^ 2]]

/-- Definitional expansion of `printedTwoLevelLCCMatrix`. -/
theorem printedTwoLevelLCCMatrix_def (Δ lam x : ℝ) :
    printedTwoLevelLCCMatrix Δ lam x =
      ![![(lam : ℂ) * Complex.cos (x * Δ / 2) ^ 2 + Complex.sin (x * Δ / 2) ^ 2,
          Complex.I * (1 - (lam : ℂ)) * Complex.sin (x * Δ)],
        ![-Complex.I * (1 - (lam : ℂ)) * Complex.sin (x * Δ),
          Complex.cos (x * Δ / 2) ^ 2 + (lam : ℂ) * Complex.sin (x * Δ / 2) ^ 2]] := by rfl

/-- Entry evaluation of `printedTwoLevelLCCMatrix`. -/
@[simp]
theorem printedTwoLevelLCCMatrix_apply (Δ lam x : ℝ) (i j : Fin 2) :
    printedTwoLevelLCCMatrix Δ lam x i j =
      ![![(lam : ℂ) * Complex.cos (x * Δ / 2) ^ 2 + Complex.sin (x * Δ / 2) ^ 2,
          Complex.I * (1 - (lam : ℂ)) * Complex.sin (x * Δ)],
        ![-Complex.I * (1 - (lam : ℂ)) * Complex.sin (x * Δ),
          Complex.cos (x * Δ / 2) ^ 2 + (lam : ℂ) * Complex.sin (x * Δ / 2) ^ 2]] i j := by rfl

/-- Binary measurement family formed by the literal printed matrix `printedTwoLevelLCCMatrix`
and its complement. -/
def printedTwoLevelLCCPOVM (Δ lam x : ℝ) : Bool →
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  | true => Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix Δ lam x)
  | false => 1 - Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix Δ lam x)

/-- Definitional expansion of `printedTwoLevelLCCPOVM`. -/
theorem printedTwoLevelLCCPOVM_def (Δ lam x : ℝ) (b : Bool) :
    printedTwoLevelLCCPOVM Δ lam x b =
      if b then Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix Δ lam x)
      else 1 - Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix Δ lam x) := by
  cases b <;> rfl

/-- Evaluation of `printedTwoLevelLCCPOVM` on `true`. -/
@[simp]
theorem printedTwoLevelLCCPOVM_true (Δ lam x : ℝ) :
    printedTwoLevelLCCPOVM Δ lam x true =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix Δ lam x) := by rfl

/-- Evaluation of `printedTwoLevelLCCPOVM` on `false`. -/
@[simp]
theorem printedTwoLevelLCCPOVM_false (Δ lam x : ℝ) :
    printedTwoLevelLCCPOVM Δ lam x false =
      1 - Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix Δ lam x) := by rfl

/-- **Erratum 2 (`LCC-main-v3.tex:337-339`, Eq. (9))**: Without the off-diagonal factor `1/2`,
`printedTwoLevelLCCMatrix 1 (1 / 4) (Real.pi / 2)` has negative expectation `-1/4 < 0` on
`v = (1, i)`, so it is not positive semidefinite, not a valid POVM, and not an efficient LCC. -/
theorem printedTwoLevelLCCMatrix_not_isEfficientLCC :
    ¬ (0 ≤ Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix 1 (1 / 4) (Real.pi / 2))) ∧
      ¬ IsOperatorPOVM (printedTwoLevelLCCPOVM 1 (1 / 4) (Real.pi / 2)) ∧
      ¬ IsEfficientLCC (twoLevelState 1 (Real.pi / 2)) (twoLevelStateDeriv 1 (Real.pi / 2))
        (printedTwoLevelLCCPOVM 1 (1 / 4) (Real.pi / 2)) {true} := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) (printedTwoLevelLCCMatrix 1 (1 / 4) (Real.pi / 2))
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
  have hcos_real : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin_real : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos : Complex.cos (((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) / 2) ^ 2 = (1 / 2 : ℂ) := by
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) / 2 = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos, ← Complex.ofReal_pow, hcos_real]; norm_num
  have hsin_half :
      Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) / 2) ^ 2 = (1 / 2 : ℂ) := by
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) / 2 = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, ← Complex.ofReal_pow, hsin_real]; norm_num
  have hsin : Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hinner : ⟪T v, v⟫_ℂ = ((-1 / 4 : ℝ) : ℂ) := by
    simp only [T, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
      Matrix.toEuclideanCLM_apply_apply, printedTwoLevelLCCMatrix_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, starRingEnd_apply]
    rw [hcos, hsin_half, hsin]
    simp only [star_add, star_mul', star_sub, star_div₀, star_one, star_neg, star_ofNat,
      Complex.star_def, Complex.conj_I, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hnot_nonneg : ¬ (0 ≤ T) := by
    intro hle
    have hre := ((ContinuousLinearMap.isPositive_iff_complex T).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hle) v).2
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re] at hre
    linarith
  have hnot_povm : ¬ IsOperatorPOVM (printedTwoLevelLCCPOVM 1 (1 / 4) (Real.pi / 2)) := fun hp ↦
    hnot_nonneg (hp.nonneg true)
  exact ⟨hnot_nonneg, hnot_povm, fun hlcc ↦ hnot_povm (isEfficientLCC_iff.mp hlcc).1⟩

end Erratum2TwoLevelFactor

section Erratum3WVAScaling

/-- **Erratum 3a (`LCC-main-v3.tex:423`)**: For the rank-1 WVA spin channel at `θ = π / 2` and
`ε = π / 4`, the compression capacity is `(sin²(π/4))⁻¹ = 2`, whereas the compression gain is
`cot²(π/4) = 1 ≠ 2`. -/
theorem wvaSpinPOVM_pi_div_two_gain_ne_inv_sin_sq {σ : ℝ} (hσ : 0 < σ) :
    compressionCapacity (wvaState σ (Real.pi / 2) 0)
        (wvaSpinPOVM (Real.pi / 2) (Real.pi / 4)) {true} =
      (Real.sin (Real.pi / 4) ^ 2)⁻¹ ∧
      compressionGain (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (wvaSpinPOVM (Real.pi / 2) (Real.pi / 4)) {true} = 1 ∧
      compressionGain (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (wvaSpinPOVM (Real.pi / 2) (Real.pi / 4)) {true} ≠
        (Real.sin (Real.pi / 4) ^ 2)⁻¹ := by
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hgain : compressionGain (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
      (wvaSpinPOVM (Real.pi / 2) (Real.pi / 4)) {true} = 1 := by
    rw [compressionGain_wvaSpinPOVM_pi_div_two hσ hsin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, div_self (by positivity), one_pow]
  refine ⟨compressionCapacity_wvaSpinPOVM_pi_div_two hσ (Real.pi / 4), hgain, ?_⟩
  rw [hgain, hsin_sq]; norm_num

/-- **Erratum 3b (`LCC-main-v3.tex:429`)**: For the meter-side LCC `1 ⊗ (Π_{φ₁} + ε Π_{φ₀})`
at `ε = 1 / 2`, the compression gain equals `ε⁻¹ = 2`, not `(ε ^ 2)⁻¹ = 4`. -/
theorem meterLCC_gain_ne_inv_sq {σ : ℝ} (hσ : 0 < σ) :
    compressionGain (wvaState σ 0 0) (wvaStateDeriv σ 0 0) (meterLCC_POVM σ (1 / 2)) {true} = 2 ∧
      compressionGain (wvaState σ 0 0) (wvaStateDeriv σ 0 0) (meterLCC_POVM σ (1 / 2)) {true} ≠
        ((1 / 2 : ℝ) ^ 2)⁻¹ := by
  have hgain : compressionGain (wvaState σ 0 0) (wvaStateDeriv σ 0 0)
      (meterLCC_POVM σ (1 / 2)) {true} = 2 := by
    rw [compressionGain_meterLCC hσ 0 (by norm_num)]; norm_num
  exact ⟨hgain, by rw [hgain]; norm_num⟩

end Erratum3WVAScaling

section Erratum4WeakEntanglementAndSpinKet

/-- **Erratum 4a (`LCC-main-v3.tex:373, 991`)**: On a 2-qubit weak-entanglement instance with
`H_A = σ_z`, `H_B = I`, `φ₀^A = |+⟩` (`⟨φ₀^A | H_A | φ₀^A⟩ = 0`), and `φ₀^B = |0⟩`
(`⟨φ₀^B | H_B | φ₀^B⟩ = 1`), the partial trace `Tr_B(|∂_x^⊥ ψ_0⟩⟨ψ_0|)` equals
`-i (H_A |φ₀^A⟩⟨φ₀^A|) ≠ H_A |φ₀^A⟩⟨φ₀^A|`, refuting both the omitted scalar factor
`-i ⟨φ₀^B | H_B | φ₀^B⟩` at `L373` and the omitted `-i` in Eq. (S82) at `L991`. -/
theorem partialTraceRight_weakEntanglement_cross_ne_without_factor :
    let H_A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]
    let H_B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let φ₀A : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
    let φ₀B : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 ∧
      ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 1 ∧
      (ketBra (orthDeriv (weakEntanglementState H_A H_B φ₀A φ₀B 0)
            (weakEntanglementDeriv H_A H_B φ₀A φ₀B))
          (weakEntanglementState H_A H_B φ₀A φ₀B 0)).partialTraceRight =
        -Complex.I • (H_A * ketBra φ₀A φ₀A) ∧
      (ketBra (orthDeriv (weakEntanglementState H_A H_B φ₀A φ₀B 0)
            (weakEntanglementDeriv H_A H_B φ₀A φ₀B))
          (weakEntanglementState H_A H_B φ₀A φ₀B 0)).partialTraceRight ≠
        H_A * ketBra φ₀A φ₀A := by
  intro H_A H_B φ₀A φ₀B
  have hsq_real : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq_inv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq_real]; norm_num
  have hHA_apply : Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A =
      WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹] := by
    refine PiLp.ext fun i ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply]; fin_cases i <;> simp [H_A, φ₀A]
  have hexpA : ⟪φ₀A, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A φ₀A⟫_ℂ = 0 := by
    rw [hHA_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, RCLike.inner_apply, φ₀A, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hexpB : ⟪φ₀B, Matrix.toEuclideanCLM (𝕜 := ℂ) H_B φ₀B⟫_ℂ = 1 := by
    rw [show H_B = 1 from rfl, map_one, one_apply_eq_self, PiLp.inner_apply, Fin.sum_univ_two]
    simp [φ₀B]
  have hcross := partialTraceRight_weakEntanglement_cross H_A H_B φ₀A φ₀B (Or.inl hexpA)
  rw [hexpB, mul_one] at hcross
  refine ⟨hexpA, hexpB, hcross, ?_⟩
  rw [hcross]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue] at h00
  simp only [H_A, ketBra_apply, φ₀A, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, map_inv₀, Complex.conj_ofReal] at h00
  rw [hsq_inv] at h00
  have hre := congrArg Complex.re h00
  simp at hre

/-- **Erratum 4b (`LCC-main-v3.tex:492`)**: The spin state `|φ_θ⟩` has unit self-overlap
`⟨φ_θ | φ_θ⟩ = 1 ≠ 0`, whereas `⟨φ_θ | φ_{θ - π}⟩ = 0`, confirming that `L492`
(`\ket{\varphi_{1}^{\text{B}}} = \ket{\phi_{\theta-\pi}}`) is an index typo for
`\ket{\varphi_{2}^{\text{B}}} = \ket{\phi_{\theta-\pi}}`. -/
theorem spinKet_self_not_orthogonal (θ : ℝ) :
    ⟪spinKet θ, spinKet θ⟫_ℂ = 1 ∧
      ⟪spinKet θ, spinKet θ⟫_ℂ ≠ 0 ∧
      ⟪spinKet θ, spinKet (θ - Real.pi)⟫_ℂ = 0 := by
  have hself : ⟪spinKet θ, spinKet θ⟫_ℂ = 1 := by
    rw [inner_spinKet, sub_self, zero_div, Real.cos_zero, Complex.ofReal_one]
  have horth : ⟪spinKet θ, spinKet (θ - Real.pi)⟫_ℂ = 0 := by
    have harg : (θ - (θ - Real.pi)) / 2 = Real.pi / 2 := by ring
    rw [inner_spinKet, harg, Real.cos_pi_div_two, Complex.ofReal_zero]
  exact ⟨hself, by rw [hself]; exact one_ne_zero, horth⟩

end Erratum4WeakEntanglementAndSpinKet

end Papers.arxiv_2311_06679
