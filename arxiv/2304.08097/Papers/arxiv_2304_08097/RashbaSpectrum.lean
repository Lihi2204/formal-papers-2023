module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2304_08097.BiorthogonalSystem
public import Papers.arxiv_2304_08097.RashbaHamiltonian
public import Papers.arxiv_2304_08097.TimeReversalClifford
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum of $R_{\pm\gamma}$, Two-Parameter Bi-orthogonal Spinors, and Continuity Law

This module formalizes the first half of Section 5 (lines 364–443) and the Rashba eigenspinor
specialization of Section 6.2.2 Proposition 2 (lines 742–747) of Arindam Chakraborty,
*Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba Hamiltonian : Time
reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry* (`arXiv:2304.08097v1`),
under standard Lean axioms.

## Main declarations

- `momNorm2D`, `rashbaEigenvaluePlus`, `rashbaEigenvalueMinus`, `rashbaSymbolPlus_eigenvalues`,
  `rashbaSymbolPlus_isospectral`: real eigenvalues
  $\lambda_\pm^{\pm\gamma} = E \pm \beta|\mathbf{p}|$,
  Bychkov–Rashba spin-band splitting, and exact spectral equality $\mathrm{Spec}(R_\gamma^+) =
  \mathrm{Spec}(R_{-\gamma}^+) = \mathrm{Spec}(R_0^+) = \mathrm{Spec}(R_\gamma^-)$.
- `varphiPlus`, `varphiMinus`, `varphi_flip_a`, `varphi_flip_b`, `varphi_flip_c`,
  `varphiPlus_diag_pos`, `varphiPlus_diag_neg`, `counterexample_varphi_diag_sign`: the
  two-parameter real angles $\varphi_\pm(\mathbf{p}, \gamma)$ and reflection/half-ray identities
  of Remark 6.
- `unitPhasePlus`, `unitPhaseMinus`, `psiSpinorPlus`, `psiSpinorMinus`, `psiSpinorAdjPlus`,
  `psiSpinorAdjMinus`, `psiWavePlus`, `psiWaveMinus`, `psiWaveAdjPlus`, `psiWaveAdjMinus`,
  `counterexample_psiSpinorPlus_neg_p2`, `rashba_cl3Form_biorthogonal`: global unit-phase
  eigenspinors for all $\mathbf{p} \neq 0$, equivalence with the principal-$\arctan$ spinors on
  $p_2 > 0$, negative-$p_2$ branch-cut counterexample, PDE plane-wave eigenfunction equations, and
  two-parameter bi-orthogonality (including Clifford forms $\mathcal{C}_1, \mathcal{C}_2$ from
  Proposition 2).
- `spinExpectationVec`, `spinExpectationVec_two_eq_zero`, `spinExpectationVec_gamma_varies`:
  Remark 7 planar spin vector ($v_3 = 0$) and $\gamma$-tunable alignment.
- `biorthogonal_rashba_continuity`, `counterexample_standard_continuity_nonHermitian`: Remark 8
  exact bi-orthogonal continuity law and non-Hermitian source-term counterexample for
  $\rho = \psi^\dagger\psi$.
-/

public section

open Matrix Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2304_08097

/-! ### 2D momentum norm, Rashba eigenvalues, and isospectrality -/

/-- Euclidean norm `|p| = √(p₁² + p₂²)` of a 2D momentum vector `p : Fin 2 → ℝ`. -/
noncomputable def momNorm2D (p : Fin 2 → ℝ) : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

lemma momNorm2D_def (p : Fin 2 → ℝ) : momNorm2D p = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [momNorm2D]

lemma momNorm2D_nonneg (p : Fin 2 → ℝ) : 0 ≤ momNorm2D p := Real.sqrt_nonneg _

@[simp]
lemma momNorm2D_sq (p : Fin 2 → ℝ) : momNorm2D p ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp]
lemma momNorm2D_neg (p : Fin 2 → ℝ) : momNorm2D (-p) = momNorm2D p := by
  simp [momNorm2D]

lemma momNorm2D_eq_zero_iff (p : Fin 2 → ℝ) : momNorm2D p = 0 ↔ p = 0 := by
  rw [momNorm2D, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    (rw [Pi.zero_apply]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])

lemma momNorm2D_pos_iff (p : Fin 2 → ℝ) : 0 < momNorm2D p ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (momNorm2D_nonneg p), ne_comm, ne_eq, momNorm2D_eq_zero_iff,
    ← ne_eq]

/-- Upper Rashba energy band `λ_+ = (p₁² + p₂² + β²)/2 + β |p| = E + δ`. -/
noncomputable def rashbaEigenvaluePlus (β : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2 + β ^ 2) / 2 + β * momNorm2D p

lemma rashbaEigenvaluePlus_def (β : ℝ) (p : Fin 2 → ℝ) :
    rashbaEigenvaluePlus β p = (p 0 ^ 2 + p 1 ^ 2 + β ^ 2) / 2 + β * momNorm2D p := by
  rw [rashbaEigenvaluePlus]

/-- Lower Rashba energy band `λ_- = (p₁² + p₂² + β²)/2 - β |p| = E - δ`. -/
noncomputable def rashbaEigenvalueMinus (β : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2 + β ^ 2) / 2 - β * momNorm2D p

lemma rashbaEigenvalueMinus_def (β : ℝ) (p : Fin 2 → ℝ) :
    rashbaEigenvalueMinus β p = (p 0 ^ 2 + p 1 ^ 2 + β ^ 2) / 2 - β * momNorm2D p := by
  rw [rashbaEigenvalueMinus]

/-- Bychkov–Rashba spin-band splitting `λ_+ - λ_- = 2 β |p|`, non-zero iff `β ≠ 0` and `p ≠ 0`. -/
theorem rashba_spin_band_splitting (β : ℝ) (p : Fin 2 → ℝ) :
    rashbaEigenvaluePlus β p - rashbaEigenvalueMinus β p = 2 * β * momNorm2D p ∧
    (rashbaEigenvaluePlus β p ≠ rashbaEigenvalueMinus β p ↔ β ≠ 0 ∧ p ≠ 0) := by
  have hdiff : rashbaEigenvaluePlus β p - rashbaEigenvalueMinus β p = 2 * β * momNorm2D p := by
    simp only [rashbaEigenvaluePlus, rashbaEigenvalueMinus]; ring
  refine ⟨hdiff, ?_⟩
  rw [← sub_ne_zero, hdiff, mul_assoc, mul_ne_zero_iff, and_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    mul_ne_zero_iff]
  simp only [ne_eq, momNorm2D_eq_zero_iff]

/-- Characteristic determinant `(z I₂ - R^+_γ(p)).det = (z - λ_+)(z - λ_-)` for `|γ| < 1`. -/
theorem rashbaSymbolPlus_charDet {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - rashbaSymbolPlus γ β p).det =
      (z - (rashbaEigenvaluePlus β p : ℂ)) * (z - (rashbaEigenvalueMinus β p : ℂ)) := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have hωsq : (omega γ : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by exact_mod_cast omega_sq hγ
  have hp_sq : (momNorm2D p : ℂ) ^ 2 = (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 := by
    exact_mod_cast momNorm2D_sq p
  have hexp := rashbaSymbolPlus_explicit hγ β p
  dsimp only at hexp
  rw [hexp, Matrix.det_fin_two]
  simp [rashbaEigenvaluePlus, rashbaEigenvalueMinus]
  field_simp [hω]
  ring_nf
  simp only [I_sq, hp_sq, hωsq]
  ring

/-- Exact eigenvalue characterization of `R^+_γ(p)` (`|γ| < 1`): its eigenvalues are precisely the
real numbers `rashbaEigenvaluePlus β p` and `rashbaEigenvalueMinus β p`. -/
theorem rashbaSymbolPlus_eigenvalues {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) (z : ℂ) :
    ¬ IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - rashbaSymbolPlus γ β p).det ↔
      z = (rashbaEigenvaluePlus β p : ℂ) ∨ z = (rashbaEigenvalueMinus β p : ℂ) := by
  rw [rashbaSymbolPlus_charDet hγ, isUnit_iff_ne_zero, not_ne_iff, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-- Exact eigenvalue characterization of the partner symbol `R^-_γ(p)` (`|γ| < 1`). -/
theorem rashbaSymbolMinus_eigenvalues {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) (z : ℂ) :
    ¬ IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - rashbaSymbolMinus γ β p).det ↔
      z = (rashbaEigenvaluePlus β p : ℂ) ∨ z = (rashbaEigenvalueMinus β p : ℂ) := by
  rw [rashbaSymbolMinus_def, rashbaSymbolPlus_eigenvalues hγ (-β) p z]
  have h1 : rashbaEigenvaluePlus (-β) p = rashbaEigenvalueMinus β p := by
    simp only [rashbaEigenvaluePlus, rashbaEigenvalueMinus]; ring
  have h2 : rashbaEigenvalueMinus (-β) p = rashbaEigenvaluePlus β p := by
    simp only [rashbaEigenvaluePlus, rashbaEigenvalueMinus]; ring
  rw [h1, h2, or_comm]

/-- Full spectral equality `Spec(R^+_γ) = Spec(R^+_{-γ}) = Spec(R^+_0) = Spec(R^-_γ)`
(`|γ| < 1`). -/
theorem rashbaSymbolPlus_isospectral {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    let spec := fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      {z : ℂ | ¬ IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det}
    spec (rashbaSymbolPlus γ β p) = spec (rashbaSymbolPlus (-γ) β p) ∧
    spec (rashbaSymbolPlus γ β p) = spec (rashbaSymbolPlus 0 β p) ∧
    spec (rashbaSymbolPlus γ β p) = spec (rashbaSymbolMinus γ β p) := by
  have hng : |-γ| < 1 := by simpa using hγ
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;> ext z <;>
    simp only [Set.mem_ofPred, rashbaSymbolPlus_eigenvalues hγ,
      rashbaSymbolPlus_eigenvalues hng, rashbaSymbolPlus_eigenvalues h0,
      rashbaSymbolMinus_eigenvalues hγ]

/-! ### Two-parameter phase angles `φ_±(p, γ)` and Remark 6 -/

/-- Tangent ratio `(ω² p₁ |p| - γ p₂²) / (ω p₂ |p| + γ ω p₁ p₂)` defining `φ_+(p, γ)`. -/
noncomputable def rashbaPhaseRatioPlus (p : Fin 2 → ℝ) (γ : ℝ) : ℝ :=
  (omega γ ^ 2 * p 0 * momNorm2D p - γ * p 1 ^ 2) /
    (omega γ * p 1 * momNorm2D p + γ * omega γ * p 0 * p 1)

lemma rashbaPhaseRatioPlus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    rashbaPhaseRatioPlus p γ =
      (omega γ ^ 2 * p 0 * momNorm2D p - γ * p 1 ^ 2) /
        (omega γ * p 1 * momNorm2D p + γ * omega γ * p 0 * p 1) := by
  rw [rashbaPhaseRatioPlus]

/-- Tangent ratio `(ω² p₁ |p| + γ p₂²) / (ω p₂ |p| - γ ω p₁ p₂)` defining `φ_-(p, γ)`. -/
noncomputable def rashbaPhaseRatioMinus (p : Fin 2 → ℝ) (γ : ℝ) : ℝ :=
  (omega γ ^ 2 * p 0 * momNorm2D p + γ * p 1 ^ 2) /
    (omega γ * p 1 * momNorm2D p - γ * omega γ * p 0 * p 1)

lemma rashbaPhaseRatioMinus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    rashbaPhaseRatioMinus p γ =
      (omega γ ^ 2 * p 0 * momNorm2D p + γ * p 1 ^ 2) /
        (omega γ * p 1 * momNorm2D p - γ * omega γ * p 0 * p 1) := by
  rw [rashbaPhaseRatioMinus]

/-- Real angle parameter `φ_+(p, γ) = arctan(rashbaPhaseRatioPlus p γ) ∈ (-π/2, π/2)`. -/
noncomputable def varphiPlus (p : Fin 2 → ℝ) (γ : ℝ) : ℝ :=
  Real.arctan (rashbaPhaseRatioPlus p γ)

lemma varphiPlus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    varphiPlus p γ = Real.arctan (rashbaPhaseRatioPlus p γ) := by rw [varphiPlus]

/-- Real angle parameter `φ_-(p, γ) = arctan(rashbaPhaseRatioMinus p γ) ∈ (-π/2, π/2)`. -/
noncomputable def varphiMinus (p : Fin 2 → ℝ) (γ : ℝ) : ℝ :=
  Real.arctan (rashbaPhaseRatioMinus p γ)

lemma varphiMinus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    varphiMinus p γ = Real.arctan (rashbaPhaseRatioMinus p γ) := by rw [varphiMinus]

lemma varphiPlus_mem_Ioo (p : Fin 2 → ℝ) (γ : ℝ) :
    varphiPlus p γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

lemma varphiMinus_mem_Ioo (p : Fin 2 → ℝ) (γ : ℝ) :
    varphiMinus p γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

/-- Remark 6: along the positive diagonal ray `p = (t, t)` (`t > 0`), `φ_±` are independent of
the momentum magnitude `t`. -/
theorem varphiPlus_diag_pos {t : ℝ} (ht : 0 < t) (γ : ℝ) :
    varphiPlus ![t, t] γ =
      Real.arctan ((omega γ ^ 2 * Real.sqrt 2 - γ) / (omega γ * (Real.sqrt 2 + γ))) ∧
    varphiMinus ![t, t] γ =
      Real.arctan ((omega γ ^ 2 * Real.sqrt 2 + γ) / (omega γ * (Real.sqrt 2 - γ))) := by
  have hnorm : momNorm2D ![t, t] = Real.sqrt 2 * t := by
    rw [momNorm2D]
    have h1 : (![t, t] : Fin 2 → ℝ) 0 ^ 2 + (![t, t] : Fin 2 → ℝ) 1 ^ 2 = 2 * t ^ 2 := by
      simp; ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq ht.le]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  constructor
  · unfold varphiPlus rashbaPhaseRatioPlus
    congr 1
    rw [hnorm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (omega γ ^ 2 * t * (Real.sqrt 2 * t) - γ * t ^ 2) /
          (omega γ * t * (Real.sqrt 2 * t) + γ * omega γ * t * t)
        = (t ^ 2 * (omega γ ^ 2 * Real.sqrt 2 - γ)) /
          (t ^ 2 * (omega γ * (Real.sqrt 2 + γ))) := by ring
      _ = (omega γ ^ 2 * Real.sqrt 2 - γ) / (omega γ * (Real.sqrt 2 + γ)) :=
          mul_div_mul_left _ _ ht2
  · unfold varphiMinus rashbaPhaseRatioMinus
    congr 1
    rw [hnorm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (omega γ ^ 2 * t * (Real.sqrt 2 * t) + γ * t ^ 2) /
          (omega γ * t * (Real.sqrt 2 * t) - γ * omega γ * t * t)
        = (t ^ 2 * (omega γ ^ 2 * Real.sqrt 2 + γ)) /
          (t ^ 2 * (omega γ * (Real.sqrt 2 - γ))) := by ring
      _ = (omega γ ^ 2 * Real.sqrt 2 + γ) / (omega γ * (Real.sqrt 2 - γ)) :=
          mul_div_mul_left _ _ ht2

/-- Remark 6: along the anti-diagonal ray `p = (t, -t)` (`t > 0`), `φ_±` are likewise independent
of the momentum magnitude `t`. -/
theorem varphiPlus_antidiag_pos {t : ℝ} (ht : 0 < t) (γ : ℝ) :
    varphiPlus ![t, -t] γ =
      Real.arctan (-(omega γ ^ 2 * Real.sqrt 2 - γ) / (omega γ * (Real.sqrt 2 + γ))) ∧
    varphiMinus ![t, -t] γ =
      Real.arctan (-(omega γ ^ 2 * Real.sqrt 2 + γ) / (omega γ * (Real.sqrt 2 - γ))) := by
  have hnorm : momNorm2D ![t, -t] = Real.sqrt 2 * t := by
    rw [momNorm2D]
    have h1 : (![t, -t] : Fin 2 → ℝ) 0 ^ 2 + (![t, -t] : Fin 2 → ℝ) 1 ^ 2 = 2 * t ^ 2 := by
      simp; ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq ht.le]
  have ht2 : (-t ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ht.ne')
  constructor
  · unfold varphiPlus rashbaPhaseRatioPlus
    congr 1
    rw [hnorm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (omega γ ^ 2 * t * (Real.sqrt 2 * t) - γ * (-t) ^ 2) /
          (omega γ * (-t) * (Real.sqrt 2 * t) + γ * omega γ * t * (-t))
        = ((-t ^ 2) * -(omega γ ^ 2 * Real.sqrt 2 - γ)) /
          ((-t ^ 2) * (omega γ * (Real.sqrt 2 + γ))) := by ring
      _ = -(omega γ ^ 2 * Real.sqrt 2 - γ) / (omega γ * (Real.sqrt 2 + γ)) :=
          mul_div_mul_left _ _ ht2
  · unfold varphiMinus rashbaPhaseRatioMinus
    congr 1
    rw [hnorm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (omega γ ^ 2 * t * (Real.sqrt 2 * t) + γ * (-t) ^ 2) /
          (omega γ * (-t) * (Real.sqrt 2 * t) - γ * omega γ * t * (-t))
        = ((-t ^ 2) * -(omega γ ^ 2 * Real.sqrt 2 + γ)) /
          ((-t ^ 2) * (omega γ * (Real.sqrt 2 - γ))) := by ring
      _ = -(omega γ ^ 2 * Real.sqrt 2 + γ) / (omega γ * (Real.sqrt 2 - γ)) :=
          mul_div_mul_left _ _ ht2

/-- Remark 6 (`main.tex`, lines 419–423)(a): `φ_∓(p, γ) = φ_±(-p, γ) = φ_±(p, -γ)`. -/
theorem varphi_flip_a (p : Fin 2 → ℝ) (γ : ℝ) :
    (varphiMinus p γ = varphiPlus (-p) γ ∧ varphiPlus (-p) γ = varphiPlus p (-γ)) ∧
    (varphiPlus p γ = varphiMinus (-p) γ ∧ varphiMinus (-p) γ = varphiMinus p (-γ)) := by
  have hr1 : rashbaPhaseRatioPlus (-p) γ = rashbaPhaseRatioMinus p γ := by
    simp only [rashbaPhaseRatioPlus, rashbaPhaseRatioMinus, Pi.neg_apply, momNorm2D_neg]
    have hnum : omega γ ^ 2 * -p 0 * momNorm2D p - γ * (-p 1) ^ 2 =
        -(omega γ ^ 2 * p 0 * momNorm2D p + γ * p 1 ^ 2) := by ring
    have hden : omega γ * -p 1 * momNorm2D p + γ * omega γ * -p 0 * -p 1 =
        -(omega γ * p 1 * momNorm2D p - γ * omega γ * p 0 * p 1) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  have hr2 : rashbaPhaseRatioPlus p (-γ) = rashbaPhaseRatioMinus p γ := by
    simp only [rashbaPhaseRatioPlus, rashbaPhaseRatioMinus, omega_neg]; ring
  have hr3 : rashbaPhaseRatioMinus (-p) γ = rashbaPhaseRatioPlus p γ := by
    simp only [rashbaPhaseRatioPlus, rashbaPhaseRatioMinus, Pi.neg_apply, momNorm2D_neg]
    have hnum : omega γ ^ 2 * -p 0 * momNorm2D p + γ * (-p 1) ^ 2 =
        -(omega γ ^ 2 * p 0 * momNorm2D p - γ * p 1 ^ 2) := by ring
    have hden : omega γ * -p 1 * momNorm2D p - γ * omega γ * -p 0 * -p 1 =
        -(omega γ * p 1 * momNorm2D p + γ * omega γ * p 0 * p 1) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  have hr4 : rashbaPhaseRatioMinus p (-γ) = rashbaPhaseRatioPlus p γ := by
    simp only [rashbaPhaseRatioPlus, rashbaPhaseRatioMinus, omega_neg]; ring
  exact ⟨⟨by simp [varphiPlus, varphiMinus, hr1], by simp [varphiPlus, hr1, hr2]⟩,
    ⟨by simp [varphiPlus, varphiMinus, hr3], by simp [varphiMinus, hr3, hr4]⟩⟩

/-- Remark 6 (negative-ray counterpart): along the negative diagonal ray `p = (t, t)` (`t < 0`),
`φ_±` are independent of `|t|`, with `φ_+` and `φ_-` swapped relative to `t > 0`. -/
theorem varphiPlus_diag_neg {t : ℝ} (ht : t < 0) (γ : ℝ) :
    varphiPlus ![t, t] γ =
      Real.arctan ((omega γ ^ 2 * Real.sqrt 2 + γ) / (omega γ * (Real.sqrt 2 - γ))) ∧
    varphiMinus ![t, t] γ =
      Real.arctan ((omega γ ^ 2 * Real.sqrt 2 - γ) / (omega γ * (Real.sqrt 2 + γ))) := by
  have hneg : (![t, t] : Fin 2 → ℝ) = -![-t, -t] := by ext i; fin_cases i <;> simp
  have hflip := varphi_flip_a ![-t, -t] γ
  have hpos := varphiPlus_diag_pos (neg_pos.mpr ht) γ
  rw [hneg]
  exact ⟨hflip.1.1.symm.trans hpos.2, hflip.2.1.symm.trans hpos.1⟩

/-- Remark 6 (negative-ray counterpart): along the negative anti-diagonal ray `p = (t, -t)`
(`t < 0`), `φ_±` are independent of `|t|`, with `φ_+` and `φ_-` swapped relative to `t > 0`. -/
theorem varphiPlus_antidiag_neg {t : ℝ} (ht : t < 0) (γ : ℝ) :
    varphiPlus ![t, -t] γ =
      Real.arctan (-(omega γ ^ 2 * Real.sqrt 2 + γ) / (omega γ * (Real.sqrt 2 - γ))) ∧
    varphiMinus ![t, -t] γ =
      Real.arctan (-(omega γ ^ 2 * Real.sqrt 2 - γ) / (omega γ * (Real.sqrt 2 + γ))) := by
  have hneg : (![t, -t] : Fin 2 → ℝ) = -![-t, t] := by ext i; fin_cases i <;> simp
  have hflip := varphi_flip_a ![-t, t] γ
  have hpos := varphiPlus_antidiag_pos (neg_pos.mpr ht) γ
  simp only [neg_neg] at hpos
  rw [hneg]
  exact ⟨hflip.1.1.symm.trans hpos.2, hflip.2.1.symm.trans hpos.1⟩

/-- Counterexample showing that Remark 6 (`p₁ = ±p₂`) requires fixing the half-ray sign `t > 0`
(or `t < 0`): for `γ = 1/2`, `φ_+(-1, -1, 1/2) ≠ φ_+(1, 1, 1/2)`. -/
theorem counterexample_varphi_diag_sign :
    varphiPlus ![-1, -1] (1 / 2) ≠ varphiPlus ![1, 1] (1 / 2) := by
  have hpos := (varphiPlus_diag_pos (by norm_num : (0 : ℝ) < 1) (1 / 2)).1
  have hneg := (varphiPlus_diag_neg (by norm_num : (-1 : ℝ) < 0) (1 / 2)).1
  rw [hpos, hneg]
  have hωpos : 0 < omega (1 / 2) := omega_pos (by norm_num)
  have hωsq : omega (1 / 2) ^ 2 = 3 / 4 := by
    rw [omega_sq (by norm_num)]; norm_num
  have hs2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : (omega (1 / 2) ^ 2 * Real.sqrt 2 - (1 / 2 : ℝ)) /
        (omega (1 / 2) * (Real.sqrt 2 + 1 / 2)) <
      (omega (1 / 2) ^ 2 * Real.sqrt 2 + (1 / 2 : ℝ)) /
        (omega (1 / 2) * (Real.sqrt 2 - 1 / 2)) := by
    have hd1 : 0 < omega (1 / 2) * (Real.sqrt 2 + 1 / 2) := mul_pos hωpos (by linarith)
    have hd2 : 0 < omega (1 / 2) * (Real.sqrt 2 - 1 / 2) := mul_pos hωpos (by linarith)
    rw [div_lt_div_iff₀ hd1 hd2, hωsq]
    nlinarith [hs2, hωpos]
  exact ne_of_gt (Real.arctan_strictMono hlt)

/-- Remark 6 (`main.tex`, lines 419–423)(b): `φ_±(-p, -γ) = φ_±(p, γ)`. -/
theorem varphi_flip_b (p : Fin 2 → ℝ) (γ : ℝ) :
    varphiPlus (-p) (-γ) = varphiPlus p γ ∧ varphiMinus (-p) (-γ) = varphiMinus p γ := by
  obtain ⟨⟨_, h2⟩, ⟨_, h4⟩⟩ := varphi_flip_a p (-γ)
  rw [neg_neg] at h2 h4
  exact ⟨h2, h4⟩

/-- Remark 6 (`main.tex`, lines 419–423)(c): opposite reflection laws across the `X₂` and `X₁` axes,
`φ_±(-p₁, p₂, γ) + φ_∓(p₁, p₂, γ) = 0 = φ_±(p₁, -p₂, γ) + φ_±(p₁, p₂, γ)`. -/
theorem varphi_flip_c (p : Fin 2 → ℝ) (γ : ℝ) :
    varphiPlus ![-p 0, p 1] γ + varphiMinus p γ = 0 ∧
    varphiMinus ![-p 0, p 1] γ + varphiPlus p γ = 0 ∧
    varphiPlus ![p 0, -p 1] γ + varphiPlus p γ = 0 ∧
    varphiMinus ![p 0, -p 1] γ + varphiMinus p γ = 0 := by
  have hn1 : momNorm2D ![-p 0, p 1] = momNorm2D p := by simp [momNorm2D]
  have hn2 : momNorm2D ![p 0, -p 1] = momNorm2D p := by simp [momNorm2D]
  have h1 : rashbaPhaseRatioPlus ![-p 0, p 1] γ = -rashbaPhaseRatioMinus p γ := by
    simp only [rashbaPhaseRatioPlus, rashbaPhaseRatioMinus, hn1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← neg_div]; congr 1 <;> ring
  have h2 : rashbaPhaseRatioMinus ![-p 0, p 1] γ = -rashbaPhaseRatioPlus p γ := by
    simp only [rashbaPhaseRatioPlus, rashbaPhaseRatioMinus, hn1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← neg_div]; congr 1 <;> ring
  have h3 : rashbaPhaseRatioPlus ![p 0, -p 1] γ = -rashbaPhaseRatioPlus p γ := by
    simp only [rashbaPhaseRatioPlus, hn2, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← div_neg]; congr 1 <;> ring
  have h4 : rashbaPhaseRatioMinus ![p 0, -p 1] γ = -rashbaPhaseRatioMinus p γ := by
    simp only [rashbaPhaseRatioMinus, hn2, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← div_neg]; congr 1 <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [varphiPlus, varphiMinus, h1, h2, h3, h4, Real.arctan_neg]

/-! ### Global unit-phase eigenspinors (`p ≠ 0`) and `arctan` eigenspinors (`p₂ > 0`) -/

/-- Exact unit-modulus complex phase `z_+(p, γ) = (ω |p| - i γ p₂) / (p₂ - i ω p₁)` for `R^+_γ`. -/
noncomputable def unitPhasePlus (p : Fin 2 → ℝ) (γ : ℝ) : ℂ :=
  (((omega γ * momNorm2D p : ℝ) : ℂ) - I * ((γ * p 1 : ℝ) : ℂ)) /
    ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ))

lemma unitPhasePlus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    unitPhasePlus p γ =
      (((omega γ * momNorm2D p : ℝ) : ℂ) - I * ((γ * p 1 : ℝ) : ℂ)) /
        ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)) := by rw [unitPhasePlus]

/-- Exact unit-modulus complex phase `z_-(p, γ) = (ω |p| + i γ p₂) / (p₂ - i ω p₁)` for `R^+_γ`. -/
noncomputable def unitPhaseMinus (p : Fin 2 → ℝ) (γ : ℝ) : ℂ :=
  (((omega γ * momNorm2D p : ℝ) : ℂ) + I * ((γ * p 1 : ℝ) : ℂ)) /
    ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ))

lemma unitPhaseMinus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    unitPhaseMinus p γ =
      (((omega γ * momNorm2D p : ℝ) : ℂ) + I * ((γ * p 1 : ℝ) : ℂ)) /
        ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)) := by rw [unitPhaseMinus]

private lemma phaseDenom_pos {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp : p ≠ 0) :
    0 < p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2 := by
  have hωpos : 0 < omega γ ^ 2 := sq_pos_of_pos (omega_pos hγ)
  by_cases hp1 : p 1 = 0
  · have hp0 : p 0 ≠ 0 := fun hp0 ↦ hp (by ext i; fin_cases i <;> assumption)
    have hp0sq : 0 < p 0 ^ 2 := sq_pos_of_ne_zero hp0
    nlinarith
  · have hp1sq : 0 < p 1 ^ 2 := sq_pos_of_ne_zero hp1
    positivity

private lemma phaseDenom_complex_ne_zero {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp : p ≠ 0) :
    ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)) ≠ 0 := by
  intro h0
  have hre : ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)).re = 0 := by rw [h0, zero_re]
  have him : ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)).im = 0 := by rw [h0, zero_im]
  simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    sub_zero, sub_im, mul_im, one_mul, zero_add] at hre him
  have hp0 : p 0 = 0 := (mul_eq_zero.mp (by linarith : omega γ * p 0 = 0)).resolve_left
    (omega_ne_zero hγ)
  exact hp (by ext i; fin_cases i <;> [exact hp0; exact hre])

/-- `unitPhasePlus p γ` has unit modulus `z_+* · z_+ = 1` for all `p ≠ 0` and `|γ| < 1`. -/
theorem conj_mul_unitPhasePlus {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp : p ≠ 0) :
    conj (unitPhasePlus p γ) * unitPhasePlus p γ = 1 := by
  have hden := phaseDenom_complex_ne_zero hγ hp
  have hcden : conj ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)) ≠ 0 := star_ne_zero.mpr hden
  have hωsq : (omega γ : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by exact_mod_cast omega_sq hγ
  have hp_sq : (momNorm2D p : ℂ) ^ 2 = (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 := by
    exact_mod_cast momNorm2D_sq p
  unfold unitPhasePlus
  rw [map_div₀]
  field_simp [hden, hcden]
  simp only [map_sub, map_mul, conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
  ring_nf
  simp only [I_sq, hp_sq, hωsq]
  ring

/-- `unitPhaseMinus p γ` has unit modulus `z_-* · z_- = 1` for all `p ≠ 0` and `|γ| < 1`. -/
theorem conj_mul_unitPhaseMinus {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp : p ≠ 0) :
    conj (unitPhaseMinus p γ) * unitPhaseMinus p γ = 1 := by
  have h := conj_mul_unitPhasePlus (p := p) (γ := -γ) (by simpa using hγ) hp
  have heq : unitPhasePlus p (-γ) = unitPhaseMinus p γ := by
    simp only [unitPhasePlus, unitPhaseMinus, omega_neg, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rwa [heq] at h

/-- On the upper momentum half-plane `p₂ > 0` (`|γ| < 1`),
`exp(i φ_±(p, γ)) = unitPhasePlus/Minus`. -/
theorem exp_varphi_eq_unitPhase {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp1 : 0 < p 1) :
    Complex.exp (I * (varphiPlus p γ : ℂ)) = unitPhasePlus p γ ∧
    Complex.exp (I * (varphiMinus p γ : ℂ)) = unitPhaseMinus p γ := by
  have hp : p ≠ 0 := fun h ↦ by subst h; simp at hp1
  have hd_pos : 0 < p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2 := phaseDenom_pos hγ hp
  have hd_ne : p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2 ≠ 0 := ne_of_gt hd_pos
  have hdC_ne : (p 1 : ℂ) ^ 2 + (omega γ : ℂ) ^ 2 * (p 0 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd_ne
  have hden : (p 1 : ℂ) - I * ((omega γ : ℂ) * (p 0 : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_mul] using phaseDenom_complex_ne_zero hγ hp
  have hω_pos : 0 < omega γ := omega_pos hγ
  have hω_sq := omega_sq hγ
  have hω_4 : omega γ ^ 4 = (1 - γ ^ 2) ^ 2 := by
    linear_combination (omega γ ^ 2 + 1 - γ ^ 2) * hω_sq
  have hp_sq := momNorm2D_sq p
  have haux : ∀ (s : ℝ) (hs : s ^ 2 = 1),
      let a := omega γ * p 1 * momNorm2D p + s * γ * omega γ * p 0 * p 1
      let b := omega γ ^ 2 * p 0 * momNorm2D p - s * γ * p 1 ^ 2
      Complex.exp (I * (Real.arctan (b / a) : ℂ)) =
        (((omega γ * momNorm2D p : ℝ) : ℂ) - (s : ℂ) * I * ((γ * p 1 : ℝ) : ℂ)) /
          ((p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)) := by
    intro s hs a b
    have hfactor : momNorm2D p ^ 2 - (s * γ * p 0) ^ 2 > 0 := by
      have h1 : (s * γ * p 0) ^ 2 ≤ p 0 ^ 2 := by
        have hγ2 : γ ^ 2 < 1 := by nlinarith [abs_lt.mp hγ]
        have hsγ : (s * γ * p 0) ^ 2 = γ ^ 2 * p 0 ^ 2 := by linear_combination γ ^ 2 * p 0 ^ 2 * hs
        rw [hsγ]; nlinarith [sq_nonneg (p 0)]
      have hp1sq : 0 < p 1 ^ 2 := sq_pos_of_pos hp1
      linarith [hp_sq]
    have hsum_pos : 0 < momNorm2D p + s * γ * p 0 := by
      have hnn := momNorm2D_nonneg p
      nlinarith
    have ha_pos : 0 < a := by
      have ha_eq : a = omega γ * p 1 * (momNorm2D p + s * γ * p 0) := by dsimp [a]; ring
      rw [ha_eq]; positivity
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hab_sq : a ^ 2 + b ^ 2 = (p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2) ^ 2 := by
      dsimp only [a, b]
      ring_nf
      simp only [hs, hp_sq, hω_sq, hω_4]
      ring
    have h1r : 1 + (b / a) ^ 2 = ((p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2) / a) ^ 2 := by
      field_simp [ha_ne]
      linarith [hab_sq]
    have hsqrt : Real.sqrt (1 + (b / a) ^ 2) = (p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2) / a := by
      rw [h1r, Real.sqrt_sq (by positivity)]
    have hcos : Real.cos (Real.arctan (b / a)) = a / (p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2) := by
      rw [Real.cos_arctan, hsqrt]; field_simp [ha_ne, hd_ne]
    have hsin : Real.sin (Real.arctan (b / a)) = b / (p 1 ^ 2 + omega γ ^ 2 * p 0 ^ 2) := by
      rw [Real.sin_arctan, hsqrt]; field_simp [ha_ne, hd_ne]
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    dsimp only [a, b]
    push_cast
    rw [div_mul_eq_mul_div, ← add_div, div_eq_div_iff hdC_ne hden]
    ring_nf
    rw [I_sq]
    ring
  refine ⟨?_, ?_⟩
  · simpa [varphiPlus, rashbaPhaseRatioPlus, unitPhasePlus] using haux 1 (by norm_num)
  · have hm := haux (-1) (by norm_num)
    simpa [varphiMinus, rashbaPhaseRatioMinus, unitPhaseMinus, sub_eq_add_neg, mul_assoc] using hm

/-- Global upper eigenspinor `(z_+(p, γ), 1)ᵀ` of `R^+_γ(p)` in `ℂ²`. -/
noncomputable def globalSpinorPlus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![unitPhasePlus p γ, 1]

lemma globalSpinorPlus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    globalSpinorPlus p γ = WithLp.toLp 2 ![unitPhasePlus p γ, 1] := by rw [globalSpinorPlus]

/-- Global lower eigenspinor `(-z_-(p, γ), 1)ᵀ` of `R^+_γ(p)` in `ℂ²`. -/
noncomputable def globalSpinorMinus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-unitPhaseMinus p γ, 1]

lemma globalSpinorMinus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    globalSpinorMinus p γ = WithLp.toLp 2 ![-unitPhaseMinus p γ, 1] := by rw [globalSpinorMinus]

/-- Global upper eigenspinor `(1, z_-(p, γ)*)ᵀ` of `R^+_{-γ}(p)` in `ℂ²`. -/
noncomputable def globalSpinorAdjPlus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, conj (unitPhaseMinus p γ)]

lemma globalSpinorAdjPlus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    globalSpinorAdjPlus p γ = WithLp.toLp 2 ![1, conj (unitPhaseMinus p γ)] := by
  rw [globalSpinorAdjPlus]

/-- Global lower eigenspinor `(-1, z_+(p, γ)*)ᵀ` of `R^+_{-γ}(p)` in `ℂ²`. -/
noncomputable def globalSpinorAdjMinus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-1, conj (unitPhasePlus p γ)]

lemma globalSpinorAdjMinus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    globalSpinorAdjMinus p γ = WithLp.toLp 2 ![-1, conj (unitPhasePlus p γ)] := by
  rw [globalSpinorAdjMinus]

/-- Global eigenvalue equations for `R^+_γ(p)` and `R^+_{-γ}(p)` valid for all `p ≠ 0` and
`|γ| < 1`. -/
theorem globalSpinor_eigen {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp : p ≠ 0) (β : ℝ) :
    applyMat (rashbaSymbolPlus γ β p) (globalSpinorPlus p γ) =
      (rashbaEigenvaluePlus β p : ℂ) • globalSpinorPlus p γ ∧
    applyMat (rashbaSymbolPlus γ β p) (globalSpinorMinus p γ) =
      (rashbaEigenvalueMinus β p : ℂ) • globalSpinorMinus p γ ∧
    applyMat (rashbaSymbolPlus (-γ) β p) (globalSpinorAdjPlus p γ) =
      (rashbaEigenvaluePlus β p : ℂ) • globalSpinorAdjPlus p γ ∧
    applyMat (rashbaSymbolPlus (-γ) β p) (globalSpinorAdjMinus p γ) =
      (rashbaEigenvalueMinus β p : ℂ) • globalSpinorAdjMinus p γ := by
  have hng : |-γ| < 1 := by simpa using hγ
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have hωsq : (omega γ : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by exact_mod_cast omega_sq hγ
  have hp_sq : (momNorm2D p : ℂ) ^ 2 = (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 := by
    exact_mod_cast momNorm2D_sq p
  let D : ℂ := (p 1 : ℂ) - I * ((omega γ * p 0 : ℝ) : ℂ)
  let Dc : ℂ := conj D
  let Np : ℂ := ((omega γ * momNorm2D p : ℝ) : ℂ) - I * ((γ * p 1 : ℝ) : ℂ)
  let Nm : ℂ := ((omega γ * momNorm2D p : ℝ) : ℂ) + I * ((γ * p 1 : ℝ) : ℂ)
  have hden : D ≠ 0 := phaseDenom_complex_ne_zero hγ hp
  have hcden : Dc ≠ 0 := star_ne_zero.mpr hden
  have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (c μ : ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      applyMat M v = μ • v → applyMat M (c • v) = μ • (c • v) := fun M c μ v hv ↦ by
    have h1 : applyMat M (c • v) = c • applyMat M v := by
      ext i; simp [applyMat_apply, Matrix.mulVec_smul]
    rw [h1, hv, smul_comm]
  have hup : unitPhasePlus p γ = Np / D := rfl
  have hum : unitPhaseMinus p γ = Nm / D := rfl
  have hcup : conj (unitPhasePlus p γ) = conj Np / Dc := by rw [hup, map_div₀]
  have hcum : conj (unitPhaseMinus p γ) = conj Nm / Dc := by rw [hum, map_div₀]
  have hgp : globalSpinorPlus p γ = D⁻¹ • WithLp.toLp 2 ![Np, D] := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [globalSpinorPlus, hup, div_eq_inv_mul, inv_mul_cancel₀ hden]
  have hgm : globalSpinorMinus p γ = D⁻¹ • WithLp.toLp 2 ![-Nm, D] := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [globalSpinorMinus, hum, div_eq_inv_mul, inv_mul_cancel₀ hden]
  have hgap : globalSpinorAdjPlus p γ = Dc⁻¹ • WithLp.toLp 2 ![Dc, conj Nm] := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [globalSpinorAdjPlus, hcum, div_eq_inv_mul, inv_mul_cancel₀ hcden]
  have hgam : globalSpinorAdjMinus p γ = Dc⁻¹ • WithLp.toLp 2 ![-Dc, conj Np] := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [globalSpinorAdjMinus, hcup, div_eq_inv_mul, inv_mul_cancel₀ hcden]
  have hexp := rashbaSymbolPlus_explicit hγ β p
  have hexp_ng := rashbaSymbolPlus_explicit hng β p
  dsimp only at hexp hexp_ng
  refine ⟨hgp ▸ hlin _ _ _ _ ?_, hgm ▸ hlin _ _ _ _ ?_,
    hgap ▸ hlin _ _ _ _ ?_, hgam ▸ hlin _ _ _ _ ?_⟩
  · ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [applyMat_apply, hexp]
      simp [Np, D, rashbaEigenvaluePlus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring_nf; simp only [I_sq, hp_sq, hωsq]; ring
    · rw [applyMat_apply, hexp]
      simp [Np, D, rashbaEigenvaluePlus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring
  · ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [applyMat_apply, hexp]
      simp [Nm, D, rashbaEigenvalueMinus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring_nf; simp only [I_sq, hp_sq, hωsq]; ring
    · rw [applyMat_apply, hexp]
      simp [Nm, D, rashbaEigenvalueMinus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring
  · ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [applyMat_apply, hexp_ng]
      simp [Nm, Dc, D, rashbaEigenvaluePlus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring
    · rw [applyMat_apply, hexp_ng]
      simp [Nm, Dc, D, rashbaEigenvaluePlus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring_nf; simp only [I_sq, hp_sq, hωsq]; ring
  · ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [applyMat_apply, hexp_ng]
      simp [Np, Dc, D, rashbaEigenvalueMinus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring
    · rw [applyMat_apply, hexp_ng]
      simp [Np, Dc, D, rashbaEigenvalueMinus, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hω]; ring_nf; simp only [I_sq, hp_sq, hωsq]; ring

/-- Finite-part eigenspinor `(exp(i φ_+), 1)ᵀ` of `R^+_γ` from Section 5 (line 388). -/
noncomputable def psiSpinorPlus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![Complex.exp (I * (varphiPlus p γ : ℂ)), 1]

lemma psiSpinorPlus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    psiSpinorPlus p γ = WithLp.toLp 2 ![Complex.exp (I * (varphiPlus p γ : ℂ)), 1] := by
  rw [psiSpinorPlus]

/-- Finite-part eigenspinor `(-exp(i φ_-), 1)ᵀ` of `R^+_γ` from Section 5 (line 392). -/
noncomputable def psiSpinorMinus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-Complex.exp (I * (varphiMinus p γ : ℂ)), 1]

lemma psiSpinorMinus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    psiSpinorMinus p γ = WithLp.toLp 2 ![-Complex.exp (I * (varphiMinus p γ : ℂ)), 1] := by
  rw [psiSpinorMinus]

/-- Finite-part eigenspinor `(1, exp(-i φ_-))ᵀ` of `R^+_{-γ}` from Section 5 (line 398). -/
noncomputable def psiSpinorAdjPlus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, Complex.exp (-I * (varphiMinus p γ : ℂ))]

lemma psiSpinorAdjPlus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    psiSpinorAdjPlus p γ = WithLp.toLp 2 ![1, Complex.exp (-I * (varphiMinus p γ : ℂ))] := by
  rw [psiSpinorAdjPlus]

/-- Finite-part eigenspinor `(-1, exp(-i φ_+))ᵀ` of `R^+_{-γ}` from Section 5 (line 402). -/
noncomputable def psiSpinorAdjMinus (p : Fin 2 → ℝ) (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-1, Complex.exp (-I * (varphiPlus p γ : ℂ))]

lemma psiSpinorAdjMinus_def (p : Fin 2 → ℝ) (γ : ℝ) :
    psiSpinorAdjMinus p γ = WithLp.toLp 2 ![-1, Complex.exp (-I * (varphiPlus p γ : ℂ))] := by
  rw [psiSpinorAdjMinus]

/-- Full plane-wave spinor eigenfunction `|ψ_+^γ(x)⟩⟩` on `ℝ²` (Section 5, line 387). -/
noncomputable def psiWavePlus (p : Fin 2 → ℝ) (γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
    (Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) • (psiSpinorPlus p γ).ofLp)

lemma psiWavePlus_def (p : Fin 2 → ℝ) (γ : ℝ) (x : Fin 2 → ℝ) :
    psiWavePlus p γ x =
      ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
        (Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) • (psiSpinorPlus p γ).ofLp) := by
  rw [psiWavePlus]

/-- Full plane-wave spinor eigenfunction `|ψ_-^γ(x)⟩⟩` on `ℝ²` (Section 5, line 391). -/
noncomputable def psiWaveMinus (p : Fin 2 → ℝ) (γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
    (Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) • (psiSpinorMinus p γ).ofLp)

lemma psiWaveMinus_def (p : Fin 2 → ℝ) (γ : ℝ) (x : Fin 2 → ℝ) :
    psiWaveMinus p γ x =
      ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
        (Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) • (psiSpinorMinus p γ).ofLp) := by
  rw [psiWaveMinus]

/-- Full plane-wave spinor eigenfunction `|ψ_+^{-γ}(x)⟩⟩` on `ℝ²` (Section 5, line 397). -/
noncomputable def psiWaveAdjPlus (p : Fin 2 → ℝ) (γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
    (Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) • (psiSpinorAdjPlus p γ).ofLp)

/-- Full plane-wave spinor eigenfunction `|ψ_-^{-γ}(x)⟩⟩` on `ℝ²` (Section 5, line 401). -/
noncomputable def psiWaveAdjMinus (p : Fin 2 → ℝ) (γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
    (Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) • (psiSpinorAdjMinus p γ).ofLp)

private lemma psiSpinor_eq_globalSpinor {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp1 : 0 < p 1) :
    psiSpinorPlus p γ = globalSpinorPlus p γ ∧
    psiSpinorMinus p γ = globalSpinorMinus p γ ∧
    psiSpinorAdjPlus p γ = globalSpinorAdjPlus p γ ∧
    psiSpinorAdjMinus p γ = globalSpinorAdjMinus p γ := by
  obtain ⟨h1, h2⟩ := exp_varphi_eq_unitPhase hγ hp1
  have hc1 : Complex.exp (-(I * (varphiPlus p γ : ℂ))) = conj (unitPhasePlus p γ) := by
    rw [← h1, ← Complex.exp_conj]; simp
  have hc2 : Complex.exp (-(I * (varphiMinus p γ : ℂ))) = conj (unitPhaseMinus p γ) := by
    rw [← h2, ← Complex.exp_conj]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [psiSpinorPlus, globalSpinorPlus, h1]
  · ext i; fin_cases i <;> simp [psiSpinorMinus, globalSpinorMinus, h2]
  · ext i; fin_cases i <;> simp [psiSpinorAdjPlus, globalSpinorAdjPlus, hc2]
  · ext i; fin_cases i <;> simp [psiSpinorAdjMinus, globalSpinorAdjMinus, hc1]

/-- Eigenvalue equations for the `arctan`-parametrized spinors `psiSpinor*` on `p₂ > 0`,
`|γ| < 1`. -/
theorem psiSpinor_eigen {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp1 : 0 < p 1) (β : ℝ) :
    applyMat (rashbaSymbolPlus γ β p) (psiSpinorPlus p γ) =
      (rashbaEigenvaluePlus β p : ℂ) • psiSpinorPlus p γ ∧
    applyMat (rashbaSymbolPlus γ β p) (psiSpinorMinus p γ) =
      (rashbaEigenvalueMinus β p : ℂ) • psiSpinorMinus p γ ∧
    applyMat (rashbaSymbolPlus (-γ) β p) (psiSpinorAdjPlus p γ) =
      (rashbaEigenvaluePlus β p : ℂ) • psiSpinorAdjPlus p γ ∧
    applyMat (rashbaSymbolPlus (-γ) β p) (psiSpinorAdjMinus p γ) =
      (rashbaEigenvalueMinus β p : ℂ) • psiSpinorAdjMinus p γ := by
  have hp : p ≠ 0 := fun h ↦ by subst h; simp at hp1
  obtain ⟨e1, e2, e3, e4⟩ := psiSpinor_eq_globalSpinor hγ hp1
  rw [e1, e2, e3, e4]
  exact globalSpinor_eigen hγ hp β

/-- PDE eigenvalue equations for the coordinate plane-wave eigenspinors `psiWave*` under
`rashba2DPlus` on `p₂ > 0`, `|γ| < 1`. -/
theorem psiWave_eigen {p : Fin 2 → ℝ} {γ : ℝ} (hγ : |γ| < 1) (hp1 : 0 < p 1) (β : ℝ)
    (x : Fin 2 → ℝ) :
    rashba2DPlus γ β (psiWavePlus p γ) x =
      (rashbaEigenvaluePlus β p : ℂ) • psiWavePlus p γ x ∧
    rashba2DPlus γ β (psiWaveMinus p γ) x =
      (rashbaEigenvalueMinus β p : ℂ) • psiWaveMinus p γ x ∧
    rashba2DPlus (-γ) β (psiWaveAdjPlus p γ) x =
      (rashbaEigenvaluePlus β p : ℂ) • psiWaveAdjPlus p γ x ∧
    rashba2DPlus (-γ) β (psiWaveAdjMinus p γ) x =
      (rashbaEigenvalueMinus β p : ℂ) • psiWaveAdjMinus p γ x := by
  obtain ⟨h1, h2, h3, h4⟩ := psiSpinor_eigen hγ hp1 β
  have hpw : ∀ (γ' : ℝ) (u : EuclideanSpace ℂ (Fin 2)),
      rashba2DPlus γ' β (fun y ↦ ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
        (Complex.exp (I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) • u.ofLp)) x =
      ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
        (Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) •
          (applyMat (rashbaSymbolPlus γ' β p) u).ofLp) := fun γ' u ↦ by
    have hrw : (fun y : Fin 2 → ℝ ↦ ((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) •
        (Complex.exp (I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) • u.ofLp)) =
      fun y ↦ Complex.exp (I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) •
        (((1 / (2 * Real.sqrt 2 * Real.pi) : ℝ) : ℂ) • u.ofLp) :=
      funext fun y ↦ smul_comm _ _ _
    rw [hrw, rashba2DPlus_planeWave, Matrix.mulVec_smul, smul_comm]
    ext i; simp [applyMat_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => unfold psiWavePlus
    rw [hpw, h1]; ext i; simp [psiWavePlus]; ring
  · conv_lhs => unfold psiWaveMinus
    rw [hpw, h2]; ext i; simp [psiWaveMinus]; ring
  · conv_lhs => unfold psiWaveAdjPlus
    rw [hpw, h3]; ext i; simp [psiWaveAdjPlus]; ring
  · conv_lhs => unfold psiWaveAdjMinus
    rw [hpw, h4]; ext i; simp [psiWaveAdjMinus]; ring

/-- Counterexample showing that for `p₂ < 0` (`p = (0, -1)`, `γ = 0`, `β = 1`), the literal
principal-`arctan` vector `psiSpinorPlus` fails the `λ_+` eigenvalue equation because principal
`arctan` remains in `(-π/2, π/2)` instead of shifting by `π` (`unitPhasePlus ![0, -1] 0 = -1`). -/
theorem counterexample_psiSpinorPlus_neg_p2 :
    applyMat (rashbaSymbolPlus 0 1 ![0, -1]) (psiSpinorPlus ![0, -1] 0) ≠
      (rashbaEigenvaluePlus 1 ![0, -1] : ℂ) • psiSpinorPlus ![0, -1] 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  have hφ : varphiPlus ![0, -1] 0 = 0 := by
    simp [varphiPlus, rashbaPhaseRatioPlus]
  have hnorm : momNorm2D ![0, -1] = 1 := by simp [momNorm2D]
  simp only [applyMat_apply, rashbaSymbolPlus_zero_gamma, psiSpinorPlus, hφ, rashbaEigenvaluePlus,
    hnorm, mulVec, dotProduct, Fin.sum_univ_two, pauliMat_zero, pauliMat_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.smul_apply] at h0
  norm_num at h0

/-- Two-parameter bi-orthogonality of the Rashba eigenspinors (Section 5, line 414):
`⟨ψ_+^γ | ψ_-^{-γ}⟩ = 0` and `⟨ψ_-^γ | ψ_+^{-γ}⟩ = 0`, and likewise for the global `unitPhase`
spinors (`p ≠ 0`, `|γ| < 1`). -/
theorem psiSpinor_biorthogonal (p : Fin 2 → ℝ) (γ : ℝ) :
    inner ℂ (psiSpinorPlus p γ) (psiSpinorAdjMinus p γ) = 0 ∧
    inner ℂ (psiSpinorMinus p γ) (psiSpinorAdjPlus p γ) = 0 := by
  have hc1 : conj (Complex.exp (I * (varphiPlus p γ : ℂ))) =
      Complex.exp (-I * (varphiPlus p γ : ℂ)) := by rw [← Complex.exp_conj]; simp
  have hc2 : conj (Complex.exp (I * (varphiMinus p γ : ℂ))) =
      Complex.exp (-I * (varphiMinus p γ : ℂ)) := by rw [← Complex.exp_conj]; simp
  constructor
  · rw [inner_euclidean2]; simp [psiSpinorPlus, psiSpinorAdjMinus, hc1]
  · rw [inner_euclidean2]; simp [psiSpinorMinus, psiSpinorAdjPlus, hc2]

theorem globalSpinor_biorthogonal (p : Fin 2 → ℝ) (γ : ℝ) :
    inner ℂ (globalSpinorPlus p γ) (globalSpinorAdjMinus p γ) = 0 ∧
    inner ℂ (globalSpinorMinus p γ) (globalSpinorAdjPlus p γ) = 0 := by
  constructor
  · rw [inner_euclidean2]; simp [globalSpinorPlus, globalSpinorAdjMinus]
  · rw [inner_euclidean2]; simp [globalSpinorMinus, globalSpinorAdjPlus]

/-- Proposition 2 (I & III) specialized to the Rashba bi-orthogonal eigenspinors in `spinorIdeal`:
both Clifford inner-product forms `C₁` and `C₂` have zero trace on `(Ψ_+^γ, Ψ_-^{-γ})` and
`(Ψ_-^γ, Ψ_+^{-γ})`. -/
theorem rashba_cl3Form_biorthogonal (p : Fin 2 → ℝ) (γ : ℝ) :
    let Ψp := spinorIdealEquiv.symm (psiSpinorPlus p γ)
    let Ψm := spinorIdealEquiv.symm (psiSpinorMinus p γ)
    let Ψap := spinorIdealEquiv.symm (psiSpinorAdjPlus p γ)
    let Ψam := spinorIdealEquiv.symm (psiSpinorAdjMinus p γ)
    (cl3FormC1 Ψp.1 Ψam.1).trace = 0 ∧
    (cl3FormC1 Ψm.1 Ψap.1).trace = 0 ∧
    (cl3FormC2 Ψp.1 Ψam.1).trace = 0 ∧
    (cl3FormC2 Ψm.1 Ψap.1).trace = 0 := by
  obtain ⟨h1, h2⟩ := psiSpinor_biorthogonal p γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cl3FormC1_trace, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h1]
  · rw [cl3FormC1_trace, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h2]
  · rw [cl3FormC2_trace_eq_zero_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h1]
  · rw [cl3FormC2_trace_eq_zero_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h2]

/-! ### Remark 7: Planar spin vector and `γ`-tunable alignment -/

/-- Spin polarization vector `v_j = Re ⟨u | σ_j u⟩` (`j = 0, 1, 2`) associated to a spinor `u`. -/
noncomputable def spinExpectationVec (u : EuclideanSpace ℂ (Fin 2)) (j : Fin 3) : ℝ :=
  (inner ℂ u (applyMat (pauliMat j) u)).re

/-- Remark 7: for any balanced-amplitude spinor (`‖u 0‖ = ‖u 1‖`), the third component `v₃`
vanishes identically, so `v` lies in the `X₁X₂`-plane. -/
theorem spinExpectationVec_two_eq_zero {u : EuclideanSpace ℂ (Fin 2)}
    (hbal : ‖u 0‖ = ‖u 1‖) : spinExpectationVec u 2 = 0 := by
  have hnsq : (u.ofLp 0).re * (u.ofLp 0).re + (u.ofLp 0).im * (u.ofLp 0).im =
      (u.ofLp 1).re * (u.ofLp 1).re + (u.ofLp 1).im * (u.ofLp 1).im := by
    rw [← Complex.normSq_apply, ← Complex.normSq_apply,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact congrArg (· ^ 2) hbal
  rw [spinExpectationVec, inner_euclidean2]
  simp [applyMat_apply, pauliMat_two, mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re]
  linarith [hnsq]

/-- Remark 7: all four Rashba eigenspinors have `v₃ = 0` (`X₁X₂`-planar spin vector). -/
theorem psiSpinor_spinExpectationVec_two (p : Fin 2 → ℝ) (γ : ℝ) :
    spinExpectationVec (psiSpinorPlus p γ) 2 = 0 ∧
    spinExpectationVec (psiSpinorMinus p γ) 2 = 0 ∧
    spinExpectationVec (psiSpinorAdjPlus p γ) 2 = 0 ∧
    spinExpectationVec (psiSpinorAdjMinus p γ) 2 = 0 := by
  have hexp : ∀ θ : ℝ, ‖Complex.exp (I * (θ : ℂ))‖ = 1 := fun θ ↦ by
    rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have hexpn : ∀ θ : ℝ, ‖Complex.exp (-(I * (θ : ℂ)))‖ = 1 := fun θ ↦ by
    rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  refine ⟨spinExpectationVec_two_eq_zero ?_, spinExpectationVec_two_eq_zero ?_,
    spinExpectationVec_two_eq_zero ?_, spinExpectationVec_two_eq_zero ?_⟩ <;>
    simp [psiSpinorPlus, psiSpinorMinus, psiSpinorAdjPlus, psiSpinorAdjMinus, hexp, hexpn]

/-- Remark 7: for a fixed momentum ratio (`p = (1, 1)`), varying `γ` changes the planar spin
alignment `spinExpectationVec (psiSpinorPlus ![1, 1] γ)`. -/
theorem spinExpectationVec_gamma_varies :
    spinExpectationVec (psiSpinorPlus ![1, 1] (1 / 2)) 1 ≠
      spinExpectationVec (psiSpinorPlus ![1, 1] 0) 1 := by
  have heval : ∀ γ : ℝ, spinExpectationVec (psiSpinorPlus ![1, 1] γ) 1 =
      -2 * Real.sin (varphiPlus ![1, 1] γ) := fun γ ↦ by
    rw [spinExpectationVec, inner_euclidean2]
    simp [applyMat_apply, pauliMat_one, psiSpinorPlus, mulVec, dotProduct, Fin.sum_univ_two,
      mul_comm I (varphiPlus ![1, 1] γ : ℂ), Complex.exp_ofReal_mul_I_im]
    ring
  rw [heval, heval]
  intro heq
  have hsin : Real.sin (varphiPlus ![1, 1] (1 / 2)) = Real.sin (varphiPlus ![1, 1] 0) := by
    linarith
  have hmem1 := varphiPlus_mem_Ioo ![1, 1] (1 / 2)
  have hmem0 := varphiPlus_mem_Ioo ![1, 1] 0
  have hφeq : varphiPlus ![1, 1] (1 / 2) = varphiPlus ![1, 1] 0 :=
    Real.injOn_sin ⟨hmem1.1.le, hmem1.2.le⟩ ⟨hmem0.1.le, hmem0.2.le⟩ hsin
  have hd1 := (varphiPlus_diag_pos (by norm_num : (0 : ℝ) < 1) (1 / 2)).1
  have hd0 := (varphiPlus_diag_pos (by norm_num : (0 : ℝ) < 1) 0).1
  rw [hd1, hd0, Real.arctan_inj] at hφeq
  have hω0 : omega 0 = 1 := omega_zero
  have hωh : omega (1 / 2) = Real.sqrt 3 / 2 := by
    rw [omega_def]
    have h1 : (1 : ℝ) - (1 / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h1, Real.sqrt_sq (by positivity)]
  have hωh_sq : omega (1 / 2) ^ 2 = 3 / 4 := by rw [omega_sq (by norm_num)]; norm_num
  rw [hω0, hωh_sq, hωh] at hφeq
  have hden0 : (1 : ℝ) * (Real.sqrt 2 + 0) ≠ 0 := by positivity
  have hdenh : Real.sqrt 3 / 2 * (Real.sqrt 2 + 1 / 2) ≠ 0 := by positivity
  field_simp [hden0, hdenh] at hφeq
  have hsq2_lb : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_lb : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [h2, mul_pos (sub_pos.mpr hsq3_lb) (sub_pos.mpr hsq2_lb)]

/-! ### Remark 8: Bi-orthogonal continuity equation and non-Hermitian source counterexample -/

/-- Bi-orthogonal probability density `ρ_bi(x, t) = ⟨ψ̃(x, t) | ψ(x, t)⟩` on `ℝ² × ℝ`. -/
noncomputable def biorthogonalDensity (ψbreve ψ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℂ))
    (x : Fin 2 → ℝ) (t : ℝ) : ℂ :=
  conj (ψbreve x t 0) * ψ x t 0 + conj (ψbreve x t 1) * ψ x t 1

/-- Bi-orthogonal current density `J_bi = (J₁, J₂)` associated to `R^+_γ` and `(R^+_γ)† = R^+_{-γ}`:
`J₁ = (1/(2i))(ψ̃† ∂₁ψ - (∂₁ψ̃)† ψ) - β ψ̃† e₂ ψ`,
`J₂ = (1/(2i))(ψ̃† ∂₂ψ - (∂₂ψ̃)† ψ) + β ψ̃† e₁^γ ψ`. -/
noncomputable def biorthogonalCurrent (γ β : ℝ) (ψbreve ψ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℂ))
    (j : Fin 2) (x : Fin 2 → ℝ) (t : ℝ) : ℂ :=
  let dψ := partialDir2D j (fun y ↦ ψ y t) x
  let dψb := partialDir2D j (fun y ↦ ψbreve y t) x
  let kin := (1 / (2 * I)) *
    ((conj (ψbreve x t 0) * dψ 0 + conj (ψbreve x t 1) * dψ 1) -
      (conj (dψb 0) * ψ x t 0 + conj (dψb 1) * ψ x t 1))
  match j with
  | 0 => kin - (β : ℂ) *
      (conj (ψbreve x t 0) * ((eGamma γ 1 *ᵥ ψ x t) 0) +
        conj (ψbreve x t 1) * ((eGamma γ 1 *ᵥ ψ x t) 1))
  | 1 => kin + (β : ℂ) *
      (conj (ψbreve x t 0) * ((eGamma γ 0 *ᵥ ψ x t) 0) +
        conj (ψbreve x t 1) * ((eGamma γ 0 *ᵥ ψ x t) 1))

private lemma hasDerivAt_conj_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ conj (g s)) (conj g') t := by
  let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  exact conjCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_update2 (x : Fin 2 → ℝ) (j : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ Function.update x j s) (stdBasis2 j) (x j) := by
  rw [hasDerivAt_pi]; intro k
  by_cases hkj : k = j
  · subst hkj
    have hfn : (fun s : ℝ ↦ Function.update x k s k) = fun s ↦ s :=
      funext fun s ↦ Function.update_self k s x
    rw [hfn, stdBasis2_apply]; simp only [ite_true]; exact hasDerivAt_id (x k)
  · have hfn : (fun s : ℝ ↦ Function.update x j s k) = fun _ ↦ x k :=
      funext fun s ↦ Function.update_of_ne hkj s x
    rw [hfn, stdBasis2_apply]; simp only [hkj, ite_false]; exact hasDerivAt_const (x j) (x k)

private lemma fderiv_scalar_update2 {G : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ} (j : Fin 2)
    {d : ℂ} (hd : HasDerivAt (fun s ↦ G (Function.update x j s)) d (x j))
    (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ G x (stdBasis2 j) = d := by
  have h1 : HasFDerivAt G (fderiv ℝ G x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hG.hasFDerivAt
  exact (h1.comp_hasDerivAt (x j) (hasDerivAt_update2 x j)).unique hd

/-- Exact bi-orthogonal local continuity law (repaired Remark 8): if `ψ` solves
`R^+_γ ψ = i ∂_t ψ` and `ψ̃` solves `R^+_{-γ} ψ̃ = i ∂_t ψ̃` (`|γ| < 1`), then
`∂_t ρ_bi + ∂₁ J_{bi, 1} + ∂₂ J_{bi, 2} = 0`. -/
theorem biorthogonal_rashba_continuity {γ : ℝ} (hγ : |γ| < 1) (β : ℝ)
    {ψbreve ψ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℂ)} {x : Fin 2 → ℝ} {t : ℝ}
    (hψ_x : ContDiff ℝ 2 (fun y ↦ ψ y t))
    (hψb_x : ContDiff ℝ 2 (fun y ↦ ψbreve y t))
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ x s) t)
    (hψb_t : DifferentiableAt ℝ (fun s ↦ ψbreve x s) t)
    (hschr : rashba2DPlus γ β (fun y ↦ ψ y t) x = I • deriv (fun s ↦ ψ x s) t)
    (hschr_b : rashba2DPlus (-γ) β (fun y ↦ ψbreve y t) x = I • deriv (fun s ↦ ψbreve x s) t) :
    deriv (fun s ↦ biorthogonalDensity ψbreve ψ x s) t +
      fderiv ℝ (fun y ↦ biorthogonalCurrent γ β ψbreve ψ 0 y t) x (stdBasis2 0) +
      fderiv ℝ (fun y ↦ biorthogonalCurrent γ β ψbreve ψ 1 y t) x (stdBasis2 1) = 0 := by
  have hng : |-γ| < 1 := by simpa using hγ
  have hdt_ψ : deriv (fun s ↦ ψ x s) t = (-I) • rashba2DPlus γ β (fun y ↦ ψ y t) x := by
    have h1 := congrArg ((-I) • ·) hschr
    simpa [smul_smul] using h1.symm
  have hdt_ψb : deriv (fun s ↦ ψbreve x s) t =
      (-I) • rashba2DPlus (-γ) β (fun y ↦ ψbreve y t) x := by
    have h1 := congrArg ((-I) • ·) hschr_b
    simpa [smul_smul] using h1.symm
  have hcomp_t : ∀ (f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℂ))
      (hf : DifferentiableAt ℝ (fun s ↦ f x s) t) (a : Fin 2),
      HasDerivAt (fun s ↦ f x s a) (deriv (fun s ↦ f x s) t a) t := fun f hf a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) a).hasFDerivAt.comp_hasDerivAt t
      hf.hasDerivAt
  have hdt_rho : deriv (fun s ↦ biorthogonalDensity ψbreve ψ x s) t =
      conj (deriv (fun s ↦ ψbreve x s) t 0) * ψ x t 0 +
      conj (ψbreve x t 0) * deriv (fun s ↦ ψ x s) t 0 +
      (conj (deriv (fun s ↦ ψbreve x s) t 1) * ψ x t 1 +
       conj (ψbreve x t 1) * deriv (fun s ↦ ψ x s) t 1) := by
    have hd0 := (hasDerivAt_conj_comp (hcomp_t ψbreve hψb_t 0)).mul (hcomp_t ψ hψ_t 0)
    have hd1 := (hasDerivAt_conj_comp (hcomp_t ψbreve hψb_t 1)).mul (hcomp_t ψ hψ_t 1)
    exact (hd0.add hd1).deriv
  have hd_part : ∀ (g : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (hg : ContDiff ℝ 2 g) (j : Fin 2),
      Differentiable ℝ (partialDir2D j g) := fun g hg j ↦ by
    have hfun : partialDir2D j g =
        (ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis2 j)) ∘ fderiv ℝ g :=
      funext (partialDir2D_def j g)
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis2 j)).contDiff.comp
      (hg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable one_ne_zero
  have h1d : ∀ (g : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (hg : Differentiable ℝ g)
      (j : Fin 2) (a : Fin 2),
      HasDerivAt (fun s ↦ g (Function.update x j s) a) (partialDir2D j g x a) (x j) :=
    fun g hg j a ↦ by
      have h1 : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) := by
        simpa [Function.update_eq_self] using (hg x).hasFDerivAt
      have h2 := h1.comp_hasDerivAt (x j) (hasDerivAt_update2 x j)
      rw [partialDir2D_def]
      exact (ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp_hasDerivAt (x j) h2
  have hcur_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun y ↦ biorthogonalCurrent γ β ψbreve ψ j y t) x := fun j ↦ by
    have hψd := hψ_x.differentiable two_ne_zero
    have hψbd := hψb_x.differentiable two_ne_zero
    have hdψd := hd_part _ hψ_x j
    have hdψbd := hd_part _ hψb_x j
    let cCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    have hc : ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (hf : Differentiable ℝ f) (a : Fin 2),
        DifferentiableAt ℝ (fun y ↦ conj (f y a)) x := fun f hf a ↦
      cCLM.differentiableAt.comp x ((differentiableAt_pi.mp (hf x)) a)
    have hp : ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (hf : Differentiable ℝ f) (a : Fin 2),
        DifferentiableAt ℝ (fun y ↦ f y a) x := fun f hf a ↦ (differentiableAt_pi.mp (hf x)) a
    have hkin : DifferentiableAt ℝ (fun y ↦ (1 / (2 * I)) *
        ((conj (ψbreve y t 0) * partialDir2D j (fun z ↦ ψ z t) y 0 +
          conj (ψbreve y t 1) * partialDir2D j (fun z ↦ ψ z t) y 1) -
         (conj (partialDir2D j (fun z ↦ ψbreve z t) y 0) * ψ y t 0 +
          conj (partialDir2D j (fun z ↦ ψbreve z t) y 1) * ψ y t 1))) x :=
      differentiableAt_const _ |>.mul
        ((((hc _ hψbd 0).mul (hp _ hdψd 0)).add ((hc _ hψbd 1).mul (hp _ hdψd 1))).sub
         (((hc _ hdψbd 0).mul (hp _ hψd 0)).add ((hc _ hdψbd 1).mul (hp _ hψd 1))))
    fin_cases j
    · refine hkin.sub (differentiableAt_const _ |>.mul ?_)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((hc _ hψbd 0).mul (((differentiableAt_const _).mul (hp _ hψd 0)).add
        ((differentiableAt_const _).mul (hp _ hψd 1)))).add
        ((hc _ hψbd 1).mul (((differentiableAt_const _).mul (hp _ hψd 0)).add
          ((differentiableAt_const _).mul (hp _ hψd 1))))
    · refine hkin.add (differentiableAt_const _ |>.mul ?_)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((hc _ hψbd 0).mul (((differentiableAt_const _).mul (hp _ hψd 0)).add
        ((differentiableAt_const _).mul (hp _ hψd 1)))).add
        ((hc _ hψbd 1).mul (((differentiableAt_const _).mul (hp _ hψd 0)).add
          ((differentiableAt_const _).mul (hp _ hψd 1))))
  have hψd := hψ_x.differentiable two_ne_zero
  have hψbd := hψb_x.differentiable two_ne_zero
  have hd_J : ∀ (j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) (sgn : ℂ)
      (hdef : ∀ y, biorthogonalCurrent γ β ψbreve ψ j y t =
        (1 / (2 * I)) *
          ((conj (ψbreve y t 0) * partialDir2D j (fun z ↦ ψ z t) y 0 +
            conj (ψbreve y t 1) * partialDir2D j (fun z ↦ ψ z t) y 1) -
           (conj (partialDir2D j (fun z ↦ ψbreve z t) y 0) * ψ y t 0 +
            conj (partialDir2D j (fun z ↦ ψbreve z t) y 1) * ψ y t 1)) +
        sgn * (β : ℂ) *
          (conj (ψbreve y t 0) * ((M *ᵥ ψ y t) 0) + conj (ψbreve y t 1) * ((M *ᵥ ψ y t) 1))),
      fderiv ℝ (fun y ↦ biorthogonalCurrent γ β ψbreve ψ j y t) x (stdBasis2 j) =
        (1 / (2 * I)) *
          ((conj (ψbreve x t 0) * partialDir2D j (partialDir2D j (fun z ↦ ψ z t)) x 0 +
            conj (ψbreve x t 1) * partialDir2D j (partialDir2D j (fun z ↦ ψ z t)) x 1) -
           (conj (partialDir2D j (partialDir2D j (fun z ↦ ψbreve z t)) x 0) * ψ x t 0 +
            conj (partialDir2D j (partialDir2D j (fun z ↦ ψbreve z t)) x 1) * ψ x t 1)) +
        sgn * (β : ℂ) *
          ((conj (partialDir2D j (fun z ↦ ψbreve z t) x 0) * ((M *ᵥ ψ x t) 0) +
            conj (ψbreve x t 0) * ((M *ᵥ partialDir2D j (fun z ↦ ψ z t) x) 0)) +
           (conj (partialDir2D j (fun z ↦ ψbreve z t) x 1) * ((M *ᵥ ψ x t) 1) +
            conj (ψbreve x t 1) * ((M *ᵥ partialDir2D j (fun z ↦ ψ z t) x) 1))) := by
    intro j M sgn hdef
    refine fderiv_scalar_update2 j ?_ (hcur_diff j)
    have hdψd := hd_part _ hψ_x j
    have hdψbd := hd_part _ hψb_x j
    have hu_ψ0 := h1d _ hψd j 0
    have hu_ψ1 := h1d _ hψd j 1
    have hu_ψb0 := h1d _ hψbd j 0
    have hu_ψb1 := h1d _ hψbd j 1
    have hu_dψ0 := h1d _ hdψd j 0
    have hu_dψ1 := h1d _ hdψd j 1
    have hu_dψb0 := h1d _ hdψbd j 0
    have hu_dψb1 := h1d _ hdψbd j 1
    have hkin_d := (((hasDerivAt_conj_comp hu_ψb0).mul hu_dψ0).add
      ((hasDerivAt_conj_comp hu_ψb1).mul hu_dψ1)).sub
      (((hasDerivAt_conj_comp hu_dψb0).mul hu_ψ0).add
       ((hasDerivAt_conj_comp hu_dψb1).mul hu_ψ1)) |>.const_mul (1 / (2 * I))
    have hM0 : HasDerivAt (fun s ↦ (M *ᵥ ψ (Function.update x j s) t) 0)
        ((M *ᵥ partialDir2D j (fun z ↦ ψ z t) x) 0) (x j) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hu_ψ0.const_mul (M 0 0)).add (hu_ψ1.const_mul (M 0 1))
    have hM1 : HasDerivAt (fun s ↦ (M *ᵥ ψ (Function.update x j s) t) 1)
        ((M *ᵥ partialDir2D j (fun z ↦ ψ z t) x) 1) (x j) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hu_ψ0.const_mul (M 1 0)).add (hu_ψ1.const_mul (M 1 1))
    have hso_d := (((hasDerivAt_conj_comp hu_ψb0).mul hM0).add
      ((hasDerivAt_conj_comp hu_ψb1).mul hM1)).const_mul (sgn * (β : ℂ))
    have htot := hkin_d.add hso_d
    simp only [Function.update_eq_self] at htot
    have hfn : (fun s ↦ biorthogonalCurrent γ β ψbreve ψ j (Function.update x j s) t) = _ :=
      funext fun s ↦ hdef (Function.update x j s)
    rw [hfn]
    convert htot using 1
    ring
  have hJ0 := hd_J 0 (eGamma γ 1) (-1) (fun y ↦ by simp [biorthogonalCurrent]; ring)
  have hJ1 := hd_J 1 (eGamma γ 0) 1 (fun y ↦ by simp [biorthogonalCurrent])
  have hm2 : ∀ (g : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (hg : ContDiff ℝ 2 g) (j : Fin 2),
      momOp2D j (momOp2D j g) x = -partialDir2D j (partialDir2D j g) x := fun g hg j ↦ by
    have hd1 := hd_part g hg j
    have hsmul : momOp2D j g =
        ((-I : ℂ) • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)) ∘ partialDir2D j g :=
      funext (momOp2D_def j g)
    have hf := (((-I : ℂ) • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).hasFDerivAt.comp x
      (hd1 x).hasFDerivAt).fderiv
    rw [momOp2D_def, partialDir2D_def, hsmul, hf]
    ext a
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ← partialDir2D_def]
    ring_nf; rw [I_sq]; ring
  have hdivI : (1 / (2 * I) : ℂ) = -(2⁻¹ : ℂ) * I := by
    field_simp [Complex.I_ne_zero]; ring_nf; rw [I_sq]; ring
  rw [hdt_rho, hdt_ψ, hdt_ψb, hJ0, hJ1]
  simp only [hdivI, rashba2DPlus_def, hm2 _ hψ_x, hm2 _ hψb_x, momOp2D_def,
    e31Gamma_eq_I_smul hγ, e31Gamma_eq_I_smul hng, e23Gamma_eq_I_smul,
    eGamma_zero_eq, eGamma_one_eq, omega_neg, ← Complex.ofReal_inv]
  apply Complex.ext <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

/-- Counterexample to Remark 8 for standard probability density `ρ = ψ† ψ` (`0 < |γ| < 1`, `β ≠ 0`):
for `ψ(x, 0) = (1 + i x₂, 0)ᵀ` evolving under `R^+_γ ψ = i ∂_t ψ`, `∂_t(ψ† ψ)` at `(0, 0)` equals
`-2 β γ ω⁻¹ ≠ 0`. See `counterexample_standard_continuity_div_ne_zero` for the full divergence
check `∇ · ⟨J⟩ = 0` and `∂_t(ψ† ψ) + ∇ · ⟨J⟩ ≠ 0`. -/
theorem counterexample_standard_continuity_nonHermitian {γ β : ℝ}
    (hγ : |γ| < 1) (hγ0 : γ ≠ 0) (hβ : β ≠ 0) :
    let ψ0 : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun x ↦ ![1 + I * (x 1 : ℂ), 0]
    let dt_ψ0 : Fin 2 → ℂ := (-I) • rashba2DPlus γ β ψ0 0
    let dt_rho0 : ℂ := conj (dt_ψ0 0) * ψ0 0 0 + conj (ψ0 0 0) * dt_ψ0 0 +
      (conj (dt_ψ0 1) * ψ0 0 1 + conj (ψ0 0 1) * dt_ψ0 1)
    dt_rho0 = ((-2 * β * γ * (omega γ)⁻¹ : ℝ) : ℂ) ∧ dt_rho0 ≠ 0 := by
  intro ψ0 dt_ψ0 dt_rho0
  have hy : ∀ y : Fin 2 → ℝ, HasFDerivAt ψ0
      (ContinuousLinearMap.pi fun b : Fin 2 ↦
        if b = 0 then
          I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)))
        else 0) y := fun y ↦ by
    rw [hasFDerivAt_pi]
    intro b
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt).const_smul I
      have h2 := (hasFDerivAt_const (1 : ℂ) y).add h1
      rw [zero_add] at h2
      exact h2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (1 : Fin 2) ≠ 0))]
      exact hasFDerivAt_const (0 : ℂ) y
  have hp0 : momOp2D 0 ψ0 = fun _ ↦ 0 := by
    ext y a
    rw [momOp2D_def, partialDir2D_def, (hy y).fderiv]
    fin_cases a <;> simp [stdBasis2_apply]
  have hp1 : momOp2D 1 ψ0 = fun _ ↦ ![1, 0] := by
    ext y a
    rw [momOp2D_def, partialDir2D_def, (hy y).fderiv]
    fin_cases a <;> simp [stdBasis2_apply]
  have hp00 : momOp2D 0 (momOp2D 0 ψ0) 0 = 0 := by rw [hp0]; simp [momOp2D_def, partialDir2D_def]
  have hp11 : momOp2D 1 (momOp2D 1 ψ0) 0 = 0 := by rw [hp1]; simp [momOp2D_def, partialDir2D_def]
  have hval : dt_rho0 = ((-2 * β * γ * (omega γ)⁻¹ : ℝ) : ℂ) := by
    have hdr : dt_rho0 = ((2 * (dt_ψ0 0).re : ℝ) : ℂ) := by
      dsimp only [dt_rho0, ψ0]
      apply Complex.ext
      · simp; ring
      · simp
    rw [hdr]
    congr 1
    dsimp only [dt_ψ0]
    rw [rashba2DPlus_def, hp00, hp11, hp0, hp1, e23Gamma_eq_I_smul, eGamma_zero_eq,
      ← Complex.ofReal_inv]
    simp [ψ0, Matrix.vecHead, sq]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, ne_eq, Complex.ofReal_eq_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ) hγ0)
    (inv_ne_zero (omega_ne_zero hγ))

/-- The single-state current density `⟨ψ | J | ψ⟩` written in Remark 8 (`main.tex`, line 442),
with kinetic term `(1/(2i))(ψ† ∂_j ψ - (∂_j ψ)† ψ)` and spin-orbit term
`β (ω⁻¹ ψ† σ₁ ψ u₂ - ψ† σ₂ ψ u₁)`. -/
noncomputable def standardPrintedCurrent (γ β : ℝ) (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ))
    (j : Fin 2) (x : Fin 2 → ℝ) : ℂ :=
  let dψ := partialDir2D j ψ x
  let kin := (1 / (2 * I)) *
    ((conj (ψ x 0) * dψ 0 + conj (ψ x 1) * dψ 1) -
      (conj (dψ 0) * ψ x 0 + conj (dψ 1) * ψ x 1))
  match j with
  | 0 => kin - (β : ℂ) *
      (conj (ψ x 0) * ((pauliMat 1 *ᵥ ψ x) 0) + conj (ψ x 1) * ((pauliMat 1 *ᵥ ψ x) 1))
  | 1 => kin + (β : ℂ) * ((omega γ : ℂ)⁻¹) *
      (conj (ψ x 0) * ((pauliMat 0 *ᵥ ψ x) 0) + conj (ψ x 1) * ((pauliMat 0 *ᵥ ψ x) 1))

lemma standardPrintedCurrent_def (γ β : ℝ) (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ))
    (j : Fin 2) (x : Fin 2 → ℝ) :
    standardPrintedCurrent γ β ψ j x =
      let dψ := partialDir2D j ψ x
      let kin := (1 / (2 * I)) *
        ((conj (ψ x 0) * dψ 0 + conj (ψ x 1) * dψ 1) -
          (conj (dψ 0) * ψ x 0 + conj (dψ 1) * ψ x 1))
      match j with
      | 0 => kin - (β : ℂ) *
          (conj (ψ x 0) * ((pauliMat 1 *ᵥ ψ x) 0) + conj (ψ x 1) * ((pauliMat 1 *ᵥ ψ x) 1))
      | 1 => kin + (β : ℂ) * ((omega γ : ℂ)⁻¹) *
          (conj (ψ x 0) * ((pauliMat 0 *ᵥ ψ x) 0) + conj (ψ x 1) * ((pauliMat 0 *ᵥ ψ x) 1)) := by
  rfl

/-- Full Remark 8 continuity counterexample (`0 < |γ| < 1`, `β ≠ 0`): for
`ψ₀(x) = (1 + i x₂, 0)ᵀ`, the printed single-state current `standardPrintedCurrent` has zero
divergence identically on `ℝ²`, the single-state evaluation of `biorthogonalCurrent` also has zero
divergence at `x = 0`, and `∂_t(ψ† ψ) + ∇ · ⟨J⟩ = -2 β γ ω⁻¹ ≠ 0` at `x = 0`. -/
theorem counterexample_standard_continuity_div_ne_zero {γ β : ℝ}
    (hγ : |γ| < 1) (hγ0 : γ ≠ 0) (hβ : β ≠ 0) :
    let ψ0 : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun x ↦ ![1 + I * (x 1 : ℂ), 0]
    let dt_ψ0 : Fin 2 → ℂ := (-I) • rashba2DPlus γ β ψ0 0
    let dt_rho0 : ℂ := conj (dt_ψ0 0) * ψ0 0 0 + conj (ψ0 0 0) * dt_ψ0 0 +
      (conj (dt_ψ0 1) * ψ0 0 1 + conj (ψ0 0 1) * dt_ψ0 1)
    let divPrinted := fun x ↦
      fderiv ℝ (fun y ↦ standardPrintedCurrent γ β ψ0 0 y) x (stdBasis2 0) +
      fderiv ℝ (fun y ↦ standardPrintedCurrent γ β ψ0 1 y) x (stdBasis2 1)
    let ψconst : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℂ) := fun y _ ↦ ψ0 y
    let divBi :=
      fderiv ℝ (fun y ↦ biorthogonalCurrent γ β ψconst ψconst 0 y 0) 0 (stdBasis2 0) +
      fderiv ℝ (fun y ↦ biorthogonalCurrent γ β ψconst ψconst 1 y 0) 0 (stdBasis2 1)
    (∀ x, divPrinted x = 0) ∧
      dt_rho0 + divPrinted 0 = ((-2 * β * γ * (omega γ)⁻¹ : ℝ) : ℂ) ∧
      dt_rho0 + divPrinted 0 ≠ 0 ∧
      divBi = 0 ∧
      dt_rho0 + divBi ≠ 0 := by
  intro ψ0 dt_ψ0 dt_rho0 divPrinted ψconst divBi
  obtain ⟨hdt_eq, hdt_ne⟩ := counterexample_standard_continuity_nonHermitian hγ hγ0 hβ
  have hy : ∀ y : Fin 2 → ℝ, HasFDerivAt ψ0
      (ContinuousLinearMap.pi fun b : Fin 2 ↦
        if b = 0 then
          I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)))
        else 0) y := fun y ↦ by
    rw [hasFDerivAt_pi]
    intro b
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt).const_smul I
      have h2 := (hasFDerivAt_const (1 : ℂ) y).add h1
      rw [zero_add] at h2
      exact h2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (1 : Fin 2) ≠ 0))]
      exact hasFDerivAt_const (0 : ℂ) y
  have hp0 : ∀ y, partialDir2D 0 ψ0 y = 0 := fun y ↦ by
    ext a; rw [partialDir2D_def, (hy y).fderiv]; fin_cases a <;> simp [stdBasis2_apply]
  have hp1 : ∀ y, partialDir2D 1 ψ0 y = ![I, 0] := fun y ↦ by
    ext a; rw [partialDir2D_def, (hy y).fderiv]; fin_cases a <;> simp [stdBasis2_apply]
  have hkin0 : ∀ y,
      (1 / (2 * I)) *
        ((conj (ψ0 y 0) * partialDir2D 0 ψ0 y 0 + conj (ψ0 y 1) * partialDir2D 0 ψ0 y 1) -
          (conj (partialDir2D 0 ψ0 y 0) * ψ0 y 0 + conj (partialDir2D 0 ψ0 y 1) * ψ0 y 1)) = 0 :=
    fun y ↦ by simp [hp0 y]
  have hkin1 : ∀ y,
      (1 / (2 * I)) *
        ((conj (ψ0 y 0) * partialDir2D 1 ψ0 y 0 + conj (ψ0 y 1) * partialDir2D 1 ψ0 y 1) -
          (conj (partialDir2D 1 ψ0 y 0) * ψ0 y 0 + conj (partialDir2D 1 ψ0 y 1) * ψ0 y 1)) = 1 :=
    fun y ↦ by
      simp only [hp1 y, ψ0, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero,
        add_zero, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hnum : (1 + -I * (y 1 : ℂ)) * I - -I * (1 + I * (y 1 : ℂ)) = 2 * I := by ring
      rw [hnum, one_div, inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  have hpr0 : (fun y ↦ standardPrintedCurrent γ β ψ0 0 y) = fun _ ↦ 0 := by
    ext y
    dsimp only [standardPrintedCurrent]
    rw [hkin0 y]
    simp [ψ0, pauliMat_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpr1 : (fun y ↦ standardPrintedCurrent γ β ψ0 1 y) = fun _ ↦ 1 := by
    ext y
    dsimp only [standardPrintedCurrent]
    rw [hkin1 y]
    simp [ψ0, pauliMat_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdivPrinted : ∀ x, divPrinted x = 0 := fun x ↦ by
    simp only [divPrinted, hpr0, hpr1, fderiv_const_apply, zero_apply, add_zero]
  have hbi0 : (fun y ↦ biorthogonalCurrent γ β ψconst ψconst 0 y 0) = fun _ ↦ 0 := by
    ext y
    dsimp only [biorthogonalCurrent, ψconst]
    rw [hkin0 y]
    simp [ψ0, eGamma_one_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbi1_eq : (fun y ↦ biorthogonalCurrent γ β ψconst ψconst 1 y 0) =
      fun y ↦ 1 + (-I * (β : ℂ) * (γ : ℂ) * ((omega γ : ℂ)⁻¹)) *
        ((1 : ℂ) + ((y 1 : ℂ) ^ 2)) := by
    ext y
    dsimp only [biorthogonalCurrent, ψconst]
    rw [hkin1 y]
    simp only [ψ0, eGamma_zero_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_zero, add_zero, map_zero, map_add, map_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    linear_combination (I * (β : ℂ) * (omega γ : ℂ)⁻¹ * (γ : ℂ) * (y 1 : ℂ) ^ 2) * I_sq
  have hbi1_deriv : fderiv ℝ (fun y ↦ biorthogonalCurrent γ β ψconst ψconst 1 y 0) 0 (stdBasis2 1) =
      0 := by
    rw [hbi1_eq]
    let c : ℂ := -I * (β : ℂ) * (γ : ℂ) * ((omega γ : ℂ)⁻¹)
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))
    have hp1_fd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1 : ℂ)) p1 0 := p1.hasFDerivAt
    have hsq_fd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1 : ℂ) * (y 1 : ℂ))
        (0 : (Fin 2 → ℝ) →L[ℝ] ℂ) 0 := by
      have hmul : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1 : ℂ) * (y 1 : ℂ))
          ((p1 0) • p1 + (p1 0) • p1) 0 := hp1_fd.mul hp1_fd
      convert hmul using 1
      ext v; simp [p1]
    have h1 := (hasFDerivAt_const (1 : ℂ) (0 : Fin 2 → ℝ)).add hsq_fd
    have h2 := h1.const_mul c
    have hfull_fd := (hasFDerivAt_const (1 : ℂ) (0 : Fin 2 → ℝ)).add h2
    have hfull_fd' : HasFDerivAt
        (fun y : Fin 2 → ℝ ↦ 1 + c * ((1 : ℂ) + (y 1 : ℂ) ^ 2))
        (0 + c • ((0 : (Fin 2 → ℝ) →L[ℝ] ℂ) + 0)) 0 :=
      hfull_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [pow_two])
    rw [hfull_fd'.fderiv]; simp
  have hdivBi : divBi = 0 := by
    simp only [divBi, hbi0, fderiv_const_apply, zero_apply, zero_add, hbi1_deriv]
  refine ⟨hdivPrinted, ?_, ?_, hdivBi, ?_⟩
  · rw [hdivPrinted 0, add_zero]; exact hdt_eq
  · rw [hdivPrinted 0, add_zero]; exact hdt_ne
  · rw [hdivBi, add_zero]; exact hdt_ne

end Papers.arxiv_2304_08097
