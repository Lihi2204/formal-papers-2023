module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08518.Defs
public import Papers.arxiv_2312_08518.ArgAndZak

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Interface Edge Modes and Transfer Matrices

Formalization of Section 1.2 of `arXiv:2312.08518` (Ozdemir & Lin): Bloch reduction of the
periodic 1D spring-mass system, nonemptiness of the common band gap, harmonic reduction of the
glued 1D joint chain, eigenpair and decay-branch analysis of the right and left 1D transfer
matrices, counterexamples to the literal left transfer matrix typo and the `Ω = 0` (`ω = √2`)
shortcut in the source proof, and existence of decaying 1D interface edge modes (`one_d_main_thm`).
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### Periodic 1D Bloch Reduction and Common Band Gap -/

private lemma time_harmonic_second_deriv_1d (c : ℝ) (A : ℂ) :
    let f : ℝ → ℂ := fun t ↦ A * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      ∀ t : ℝ, deriv (deriv f) t = -(c : ℂ) ^ 2 * f t := by
  intro f
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.I * ((c * s : ℝ) : ℂ))
      (Complex.I * (c : ℂ)) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ ((c * s : ℝ) : ℂ)) (c : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul c).ofReal_comp
    exact h0.const_mul Complex.I
  have h1 : ∀ t : ℝ, HasDerivAt f (A * (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) *
      (Complex.I * (c : ℂ)))) t :=
    fun t ↦ ((hlin t).cexp).const_mul A
  have hdf : Differentiable ℝ f := fun t ↦ (h1 t).differentiableAt
  have hderiv1 : deriv f = fun t ↦ (A * (Complex.I * (c : ℂ))) *
      Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) := by
    funext t; rw [(h1 t).deriv]; ring
  have h2 : ∀ t : ℝ, HasDerivAt (deriv f) ((A * (Complex.I * (c : ℂ))) *
      (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) * (Complex.I * (c : ℂ)))) t := by
    intro t; rw [hderiv1]; exact ((hlin t).cexp).const_mul (A * (Complex.I * (c : ℂ)))
  refine ⟨hdf, fun t ↦ (h2 t).differentiableAt, fun t ↦ ?_⟩
  rw [(h2 t).deriv]
  dsimp [f]
  calc
    A * (Complex.I * (c : ℂ)) *
        (Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) * (Complex.I * (c : ℂ))) =
        Complex.I ^ 2 * (c : ℂ) ^ 2 * (A * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) := by
      ring
    _ = -(c : ℂ) ^ 2 * (A * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) := by
      rw [Complex.I_sq]; ring

private lemma star_blochCoeff1D_eq (γ μ : ℝ) :
    star (blochCoeff1D γ μ) =
      -((1 + γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * Complex.exp (-Complex.I * (μ : ℂ)) := by
  rw [blochCoeff1D_def]
  change (starRingEnd ℂ) (-((1 + γ : ℝ) : ℂ) -
      ((1 - γ : ℝ) : ℂ) * Complex.exp (Complex.I * (μ : ℂ))) = _
  simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]

/-- Bloch reduction of the 1D periodic spring-mass ODE system (`paper.tex:112-139`). -/
theorem periodic1D_harmonic_reduction (m k γ ω μ : ℝ) (hm : 0 < m) (hk : 0 < k)
    (ua ub : ℂ) :
    let Ua : ℤ → ℝ → ℂ :=
      fun j t ↦ ua * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t + μ * j))
    let Ub : ℤ → ℝ → ℂ :=
      fun j t ↦ ub * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t + μ * j))
    (∀ j : ℤ, ∀ t : ℝ,
      (m : ℂ) * deriv (deriv (Ua j)) t +
        (springConstant1 k γ : ℂ) * (Ua j t - Ub j t) +
        (springConstant2 k γ : ℂ) * (Ua j t - Ub (j - 1) t) = 0 ∧
      (m : ℂ) * deriv (deriv (Ub j)) t +
        (springConstant2 k γ : ℂ) * (Ub j t - Ua (j + 1) t) +
        (springConstant1 k γ : ℂ) * (Ub j t - Ua j t) = 0) ↔
      blochMatrix1D γ μ *ᵥ cvec2 ua ub = ((ω ^ 2 : ℝ) : ℂ) • cvec2 ua ub := by
  intro Ua Ub
  set c : ℝ := ω * Real.sqrt (k / m)
  have hcsq : (c : ℂ) ^ 2 = (ω ^ 2 : ℝ) * ((k : ℂ) / (m : ℂ)) := by
    have hkm : 0 ≤ k / m := div_nonneg hk.le hm.le
    calc
      (c : ℂ) ^ 2 = ((ω ^ 2 * (Real.sqrt (k / m)) ^ 2 : ℝ) : ℂ) := by push_cast [c]; ring
      _ = ((ω ^ 2 * (k / m) : ℝ) : ℂ) := by rw [Real.sq_sqrt hkm]
      _ = (ω ^ 2 : ℝ) * ((k : ℂ) / (m : ℂ)) := by push_cast; ring
  have hmne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hkne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hmc : (m : ℂ) * -(c : ℂ) ^ 2 = -(k : ℂ) * ((ω ^ 2 : ℝ) : ℂ) := by
    rw [hcsq]; field_simp
  have hUa : ∀ j : ℤ, ∀ t : ℝ,
      deriv (deriv (Ua j)) t = -(c : ℂ) ^ 2 * Ua j t := fun j t ↦ by
    have heq : Ua j = fun s ↦ (ua * Complex.exp (Complex.I * ((μ * j : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((c * s : ℝ) : ℂ)) := by
      funext s; dsimp [Ua, c]
      rw [mul_assoc ua, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [heq]; exact (time_harmonic_second_deriv_1d c _).2.2 t
  have hUb : ∀ j : ℤ, ∀ t : ℝ,
      deriv (deriv (Ub j)) t = -(c : ℂ) ^ 2 * Ub j t := fun j t ↦ by
    have heq : Ub j = fun s ↦ (ub * Complex.exp (Complex.I * ((μ * j : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((c * s : ℝ) : ℂ)) := by
      funext s; dsimp [Ub, c]
      rw [mul_assoc ub, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [heq]; exact (time_harmonic_second_deriv_1d c _).2.2 t
  have hexp_sub : ∀ j : ℤ, ∀ t : ℝ,
      Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ) +
        (μ : ℂ) * ((j - 1 : ℤ) : ℂ))) =
      Complex.exp (-Complex.I * (μ : ℂ)) *
        Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ) +
          (μ : ℂ) * (j : ℂ))) := fun j t ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_add : ∀ j : ℤ, ∀ t : ℝ,
      Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ) +
        (μ : ℂ) * ((j + 1 : ℤ) : ℂ))) =
      Complex.exp (Complex.I * (μ : ℂ)) *
        Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ) +
          (μ : ℂ) * (j : ℂ))) := fun j t ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrow1 : ∀ j : ℤ, ∀ t : ℝ,
      (m : ℂ) * deriv (deriv (Ua j)) t +
        (springConstant1 k γ : ℂ) * (Ua j t - Ub j t) +
        (springConstant2 k γ : ℂ) * (Ua j t - Ub (j - 1) t) =
      (k : ℂ) * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t + μ * j)) *
        ((2 - ((ω ^ 2 : ℝ) : ℂ)) * ua + star (blochCoeff1D γ μ) * ub) := fun j t ↦ by
    rw [hUa j t]
    dsimp only [Ua, Ub]
    rw [hexp_sub j t, springConstant1_def, springConstant2_def, star_blochCoeff1D_eq]
    set E := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ) +
      (μ : ℂ) * (j : ℂ)))
    have hmul : (m : ℂ) * (-(c : ℂ) ^ 2 * (ua * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ua * E) := by ring
    rw [hmul, hmc]
    push_cast
    ring
  have hrow2 : ∀ j : ℤ, ∀ t : ℝ,
      (m : ℂ) * deriv (deriv (Ub j)) t +
        (springConstant2 k γ : ℂ) * (Ub j t - Ua (j + 1) t) +
        (springConstant1 k γ : ℂ) * (Ub j t - Ua j t) =
      (k : ℂ) * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t + μ * j)) *
        (blochCoeff1D γ μ * ua + (2 - ((ω ^ 2 : ℝ) : ℂ)) * ub) := fun j t ↦ by
    rw [hUb j t]
    dsimp only [Ua, Ub]
    rw [hexp_add j t, springConstant1_def, springConstant2_def, blochCoeff1D_def]
    set E := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ) +
      (μ : ℂ) * (j : ℂ)))
    have hmul : (m : ℂ) * (-(c : ℂ) ^ 2 * (ub * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ub * E) := by ring
    rw [hmul, hmc]
    push_cast
    ring
  have hmat :
      blochMatrix1D γ μ *ᵥ cvec2 ua ub = ((ω ^ 2 : ℝ) : ℂ) • cvec2 ua ub ↔
      ((2 - ((ω ^ 2 : ℝ) : ℂ)) * ua + star (blochCoeff1D γ μ) * ub = 0 ∧
       blochCoeff1D γ μ * ua + (2 - ((ω ^ 2 : ℝ) : ℂ)) * ub = 0) := by
    rw [blochMatrix1D_def]
    constructor
    · intro h
      have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h
      have h1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) h
      simp only [mat2_mulVec_zero, mat2_mulVec_one, cvec2_smul, cvec2_zero, cvec2_one] at h0 h1
      exact ⟨by linear_combination h0, by linear_combination h1⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · change (mat2 2 (star (blochCoeff1D γ μ)) (blochCoeff1D γ μ) 2 *ᵥ cvec2 ua ub) 0 =
            (((ω ^ 2 : ℝ) : ℂ) • cvec2 ua ub) 0
        simp only [mat2_mulVec_zero, cvec2_smul, cvec2_zero, cvec2_one]
        linear_combination h0
      · change (mat2 2 (star (blochCoeff1D γ μ)) (blochCoeff1D γ μ) 2 *ᵥ cvec2 ua ub) 1 =
            (((ω ^ 2 : ℝ) : ℂ) • cvec2 ua ub) 1
        simp only [mat2_mulVec_one, cvec2_smul, cvec2_zero, cvec2_one]
        linear_combination h1
  rw [hmat]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 0 0
    rw [hrow1 0 0, mul_eq_zero] at h1
    rw [hrow2 0 0, mul_eq_zero] at h2
    have hpre : (k : ℂ) * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * (0 : ℝ) +
        μ * (0 : ℤ))) ≠ 0 := mul_ne_zero hkne (Complex.exp_ne_zero _)
    exact ⟨h1.resolve_left hpre, h2.resolve_left hpre⟩
  · rintro ⟨h1, h2⟩ j t
    rw [hrow1 j t, hrow2 j t, h1, h2]
    exact ⟨mul_zero _, mul_zero _⟩

/-- `√2` belongs to the open common band gap `commonBandGap1D γL γR` whenever
`γL, γR ∈ (-1, 1) \ {0}`, so both `commonBandGap1D` and `commonBandGap1DClosed` are nonempty. -/
theorem commonBandGap1D_nonempty {γL γR : ℝ}
    (hγL : γL ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) (hγR : γR ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) :
    Real.sqrt 2 ∈ commonBandGap1D γL γR ∧
      (commonBandGap1D γL γR).Nonempty ∧
      (commonBandGap1DClosed γL γR).Nonempty := by
  have hmem : ∀ {γ : ℝ}, γ ∈ Set.Ioo (-1 : ℝ) 1 \ {0} → Real.sqrt 2 ∈ bandGap1D γ := by
    intro γ hγ
    have habs : 0 < |γ| := abs_pos.mpr hγ.2
    have hlt1 : |γ| < 1 := abs_lt.mpr hγ.1
    rw [bandGap1D_def, Set.mem_Ioo]
    exact ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith),
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)⟩
  have hs2R : Real.sqrt 2 ∈ bandGap1D γR := hmem hγR
  have hs2L : Real.sqrt 2 ∈ bandGap1D γL := hmem hγL
  have hs2 : Real.sqrt 2 ∈ commonBandGap1D γL γR := by
    rw [commonBandGap1D_def, Set.mem_inter_iff]
    exact ⟨hs2R, hs2L⟩
  have hs2c : Real.sqrt 2 ∈ commonBandGap1DClosed γL γR := by
    rw [commonBandGap1DClosed_def, bandGap1DClosed_def, bandGap1DClosed_def, Set.mem_inter_iff]
    rw [bandGap1D_def] at hs2R hs2L
    exact ⟨Set.Ioo_subset_Icc_self hs2R, Set.Ioo_subset_Icc_self hs2L⟩
  exact ⟨hs2, ⟨Real.sqrt 2, hs2⟩, ⟨Real.sqrt 2, hs2c⟩⟩

/-! ### Harmonic Reduction of the 1D Joint System -/

/-- Harmonic reduction of `IsJoint1DSolution` for time-harmonic ansatz
`U_{a,j}(t) = u_{a,j} e^{i ω √(k/m) t}`, `U_{b,j}(t) = u_{b,j} e^{i ω √(k/m) t}`
(`paper.tex:304-313, 423-429`). -/
theorem isJoint1DSolution_of_harmonic (m k γL γR ω : ℝ) (hm : 0 < m) (hk : 0 < k)
    (ua ub : ℤ → ℂ) :
    let Ua : ℤ → ℝ → ℂ :=
      fun j t ↦ ua j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
    let Ub : ℤ → ℝ → ℂ :=
      fun j t ↦ ub j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
    IsJoint1DSolution m k γL γR Ua Ub ↔
      (∀ j : ℤ, 2 ≤ j →
        ((2 - ω ^ 2 : ℝ) : ℂ) * ua (-j + 1) -
          ((1 + γL : ℝ) : ℂ) * ub (-j + 1) - ((1 - γL : ℝ) : ℂ) * ub (-j) = 0 ∧
        ((2 - ω ^ 2 : ℝ) : ℂ) * ub (-j) -
          ((1 - γL : ℝ) : ℂ) * ua (-j + 1) - ((1 + γL : ℝ) : ℂ) * ua (-j) = 0) ∧
      (∀ j : ℤ, 2 ≤ j →
        ((2 - ω ^ 2 : ℝ) : ℂ) * ua j -
          ((1 + γR : ℝ) : ℂ) * ub j - ((1 - γR : ℝ) : ℂ) * ub (j - 1) = 0 ∧
        ((2 - ω ^ 2 : ℝ) : ℂ) * ub (j - 1) -
          ((1 - γR : ℝ) : ℂ) * ua j - ((1 + γR : ℝ) : ℂ) * ua (j - 1) = 0) ∧
      (((2 - ω ^ 2 + γR - γL : ℝ) : ℂ) * ua 1 -
          ((1 + γR : ℝ) : ℂ) * ub 1 - ((1 - γL : ℝ) : ℂ) * ub (-1) = 0 ∧
       ((2 - ω ^ 2 : ℝ) : ℂ) * ub (-1) -
          ((1 - γL : ℝ) : ℂ) * ua 1 - ((1 + γL : ℝ) : ℂ) * ua (-1) = 0) := by
  intro Ua Ub
  set c : ℝ := ω * Real.sqrt (k / m)
  have hcsq : (c : ℂ) ^ 2 = (ω ^ 2 : ℝ) * ((k : ℂ) / (m : ℂ)) := by
    have hkm : 0 ≤ k / m := div_nonneg hk.le hm.le
    calc
      (c : ℂ) ^ 2 = ((ω ^ 2 * (Real.sqrt (k / m)) ^ 2 : ℝ) : ℂ) := by push_cast [c]; ring
      _ = ((ω ^ 2 * (k / m) : ℝ) : ℂ) := by rw [Real.sq_sqrt hkm]
      _ = (ω ^ 2 : ℝ) * ((k : ℂ) / (m : ℂ)) := by push_cast; ring
  have hmne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hkne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hmc : (m : ℂ) * -(c : ℂ) ^ 2 = -(k : ℂ) * ((ω ^ 2 : ℝ) : ℂ) := by
    rw [hcsq]; field_simp
  have hUa_diff : ∀ j : ℤ, Differentiable ℝ (Ua j) ∧ Differentiable ℝ (deriv (Ua j)) ∧
      ∀ t : ℝ, deriv (deriv (Ua j)) t = -(c : ℂ) ^ 2 * Ua j t := fun j ↦ by
    have heq : Ua j = fun t ↦ ua j * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) := by
      funext t; dsimp [Ua, c]; push_cast; rfl
    rw [heq]; exact time_harmonic_second_deriv_1d c (ua j)
  have hUb_diff : ∀ j : ℤ, Differentiable ℝ (Ub j) ∧ Differentiable ℝ (deriv (Ub j)) ∧
      ∀ t : ℝ, deriv (deriv (Ub j)) t = -(c : ℂ) ^ 2 * Ub j t := fun j ↦ by
    have heq : Ub j = fun t ↦ ub j * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) := by
      funext t; dsimp [Ub, c]; push_cast; rfl
    rw [heq]; exact time_harmonic_second_deriv_1d c (ub j)
  have hL_fac : ∀ j : ℤ, ∀ t : ℝ,
      let E := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ)))
      ((m : ℂ) * deriv (deriv (Ua (-j + 1))) t +
        (springConstant1 k γL : ℂ) * (Ua (-j + 1) t - Ub (-j + 1) t) +
        (springConstant2 k γL : ℂ) * (Ua (-j + 1) t - Ub (-j) t) =
      (k : ℂ) * E * (((2 - ω ^ 2 : ℝ) : ℂ) * ua (-j + 1) -
        ((1 + γL : ℝ) : ℂ) * ub (-j + 1) - ((1 - γL : ℝ) : ℂ) * ub (-j))) ∧
      ((m : ℂ) * deriv (deriv (Ub (-j))) t +
        (springConstant2 k γL : ℂ) * (Ub (-j) t - Ua (-j + 1) t) +
        (springConstant1 k γL : ℂ) * (Ub (-j) t - Ua (-j) t) =
      (k : ℂ) * E * (((2 - ω ^ 2 : ℝ) : ℂ) * ub (-j) -
        ((1 - γL : ℝ) : ℂ) * ua (-j + 1) - ((1 + γL : ℝ) : ℂ) * ua (-j))) := by
    intro j t E
    rw [(hUa_diff (-j + 1)).2.2 t, (hUb_diff (-j)).2.2 t]
    dsimp only [Ua, Ub]
    rw [springConstant1_def, springConstant2_def]
    have hmul1 : (m : ℂ) * (-(c : ℂ) ^ 2 * (ua (-j + 1) * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ua (-j + 1) * E) := by ring
    have hmul2 : (m : ℂ) * (-(c : ℂ) ^ 2 * (ub (-j) * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ub (-j) * E) := by ring
    rw [hmul1, hmul2, hmc]
    push_cast
    exact ⟨by ring, by ring⟩
  have hR_fac : ∀ j : ℤ, ∀ t : ℝ,
      let E := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ)))
      ((m : ℂ) * deriv (deriv (Ua j)) t +
        (springConstant1 k γR : ℂ) * (Ua j t - Ub j t) +
        (springConstant2 k γR : ℂ) * (Ua j t - Ub (j - 1) t) =
      (k : ℂ) * E * (((2 - ω ^ 2 : ℝ) : ℂ) * ua j -
        ((1 + γR : ℝ) : ℂ) * ub j - ((1 - γR : ℝ) : ℂ) * ub (j - 1))) ∧
      ((m : ℂ) * deriv (deriv (Ub (j - 1))) t +
        (springConstant2 k γR : ℂ) * (Ub (j - 1) t - Ua j t) +
        (springConstant1 k γR : ℂ) * (Ub (j - 1) t - Ua (j - 1) t) =
      (k : ℂ) * E * (((2 - ω ^ 2 : ℝ) : ℂ) * ub (j - 1) -
        ((1 - γR : ℝ) : ℂ) * ua j - ((1 + γR : ℝ) : ℂ) * ua (j - 1))) := by
    intro j t E
    rw [(hUa_diff j).2.2 t, (hUb_diff (j - 1)).2.2 t]
    dsimp only [Ua, Ub]
    rw [springConstant1_def, springConstant2_def]
    have hmul1 : (m : ℂ) * (-(c : ℂ) ^ 2 * (ua j * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ua j * E) := by ring
    have hmul2 : (m : ℂ) * (-(c : ℂ) ^ 2 * (ub (j - 1) * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ub (j - 1) * E) := by ring
    rw [hmul1, hmul2, hmc]
    push_cast
    exact ⟨by ring, by ring⟩
  have hI_fac : ∀ t : ℝ,
      let E := Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (t : ℂ)))
      ((m : ℂ) * deriv (deriv (Ua 1)) t +
        (springConstant1 k γR : ℂ) * (Ua 1 t - Ub 1 t) +
        (springConstant2 k γL : ℂ) * (Ua 1 t - Ub (-1) t) =
      (k : ℂ) * E * (((2 - ω ^ 2 + γR - γL : ℝ) : ℂ) * ua 1 -
        ((1 + γR : ℝ) : ℂ) * ub 1 - ((1 - γL : ℝ) : ℂ) * ub (-1))) ∧
      ((m : ℂ) * deriv (deriv (Ub (-1))) t +
        (springConstant2 k γL : ℂ) * (Ub (-1) t - Ua 1 t) +
        (springConstant1 k γL : ℂ) * (Ub (-1) t - Ua (-1) t) =
      (k : ℂ) * E * (((2 - ω ^ 2 : ℝ) : ℂ) * ub (-1) -
        ((1 - γL : ℝ) : ℂ) * ua 1 - ((1 + γL : ℝ) : ℂ) * ua (-1))) := by
    intro t E
    rw [(hUa_diff 1).2.2 t, (hUb_diff (-1)).2.2 t]
    dsimp only [Ua, Ub]
    simp only [springConstant1_def, springConstant2_def]
    have hmul1 : (m : ℂ) * (-(c : ℂ) ^ 2 * (ua 1 * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ua 1 * E) := by ring
    have hmul2 : (m : ℂ) * (-(c : ℂ) ^ 2 * (ub (-1) * E)) =
        ((m : ℂ) * -(c : ℂ) ^ 2) * (ub (-1) * E) := by ring
    rw [hmul1, hmul2, hmc]
    push_cast
    exact ⟨by ring, by ring⟩
  have hE0 : (k : ℂ) * Complex.exp (Complex.I * ((ω : ℂ) * (Real.sqrt (k / m) : ℂ) * (0 : ℝ))) ≠
      0 := mul_ne_zero hkne (Complex.exp_ne_zero _)
  rw [isJoint1DSolution_def]
  constructor
  · rintro ⟨_, hL, hR, hI⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hL j hj 0
      rw [(hL_fac j 0).1, mul_eq_zero] at h1
      rw [(hL_fac j 0).2, mul_eq_zero] at h2
      exact ⟨h1.resolve_left hE0, h2.resolve_left hE0⟩
    · obtain ⟨h1, h2⟩ := hR j hj 0
      rw [(hR_fac j 0).1, mul_eq_zero] at h1
      rw [(hR_fac j 0).2, mul_eq_zero] at h2
      exact ⟨h1.resolve_left hE0, h2.resolve_left hE0⟩
    · obtain ⟨h1, h2⟩ := hI 0
      rw [(hI_fac 0).1, mul_eq_zero] at h1
      rw [(hI_fac 0).2, mul_eq_zero] at h2
      exact ⟨h1.resolve_left hE0, h2.resolve_left hE0⟩
  · rintro ⟨hL, hR, hI⟩
    refine ⟨fun j _ ↦ ⟨(hUa_diff j).1, (hUa_diff j).2.1, (hUb_diff j).1, (hUb_diff j).2.1⟩,
      fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun t ↦ ?_⟩
    · rw [(hL_fac j t).1, (hL_fac j t).2, (hL j hj).1, (hL j hj).2]
      exact ⟨mul_zero _, mul_zero _⟩
    · rw [(hR_fac j t).1, (hR_fac j t).2, (hR j hj).1, (hR j hj).2]
      exact ⟨mul_zero _, mul_zero _⟩
    · rw [(hI_fac t).1, (hI_fac t).2, hI.1, hI.2]
      exact ⟨mul_zero _, mul_zero _⟩

/-! ### 1D Transfer Matrices, Eigenpairs, and Decay Branches -/

private lemma transfer_disc_sq_1d (γ ω : ℝ)
    (hdisc : 0 ≤ ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γ ^ 2)) :
    (Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γ ^ 2))) ^ 2 =
      ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γ ^ 2) :=
  Real.sq_sqrt hdisc

/-- Right-half 1D transfer matrix properties: `det T_R = 1`, `B T_R = A`, equivalence with the
right-bulk recurrence, and exact eigenpair equations for `λ_{±,R}` (`paper.tex:314-356`). -/
theorem transferMatrix1DR_eigen (γR ω : ℝ) (hγR : |γR| < 1)
    (hdisc : 0 ≤ ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2)) :
    let om : ℂ := 2 - ω ^ 2
    let gR : ℂ := γR
    let A : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 (1 - gR) (-(1 + gR)) om
    let B : Matrix (Fin 2) (Fin 2) ℂ := mat2 om (-(1 + gR)) (1 - gR) 0
    (transferMatrix1DR γR ω).det = 1 ∧
    B * transferMatrix1DR γR ω = A ∧
    (∀ uPrev uCurr : Fin 2 → ℂ,
      (om * uCurr 0 - (1 + gR) * uCurr 1 - (1 - gR) * uPrev 1 = 0 ∧
       om * uPrev 1 - (1 - gR) * uCurr 0 - (1 + gR) * uPrev 0 = 0) ↔
      transferMatrix1DR γR ω *ᵥ uPrev = uCurr) ∧
    transferMatrix1DR γR ω *ᵥ transferVec1DR γR ω =
      (transferEig1DRPlus γR ω : ℂ) • transferVec1DR γR ω ∧
    let eMinus := cvec2 (2 - ω ^ 2 : ℝ) (1 + γR + (1 - γR) * transferEig1DRMinus γR ω : ℝ)
    transferMatrix1DR γR ω *ᵥ eMinus = (transferEig1DRMinus γR ω : ℂ) • eMinus := by
  intro om gR A B
  have hlt := abs_lt.mp hγR
  have h1mc : 1 - (γR : ℂ) ≠ 0 := by exact_mod_cast (show (1 - γR : ℝ) ≠ 0 by linarith)
  have h1pc : 1 + (γR : ℂ) ≠ 0 := by exact_mod_cast (show (1 + γR : ℝ) ≠ 0 by linarith)
  have h1m2c : 1 - (γR : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - γR ^ 2 : ℝ) ≠ 0 by nlinarith)
  have hfac : (1 - (γR : ℂ) ^ 2) = (1 - (γR : ℂ)) * (1 + (γR : ℂ)) := by ring
  have hdet : (transferMatrix1DR γR ω).det = 1 := by
    rw [transferMatrix1DR_def, mat2_det, hfac]
    field_simp [h1mc, h1pc]
    ring
  have hBA : B * transferMatrix1DR γR ω = A := by
    rw [transferMatrix1DR_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, B, om, gR, mat2_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;>
      (try rw [hfac]) <;> field_simp [h1mc] <;> ring
  have hrec : ∀ uPrev uCurr : Fin 2 → ℂ,
      (om * uCurr 0 - (1 + gR) * uCurr 1 - (1 - gR) * uPrev 1 = 0 ∧
       om * uPrev 1 - (1 - gR) * uCurr 0 - (1 + gR) * uPrev 0 = 0) ↔
      transferMatrix1DR γR ω *ᵥ uPrev = uCurr := by
    intro uPrev uCurr
    dsimp only [om, gR]
    rw [transferMatrix1DR_def]
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, mat2_mulVec_zero]
        rw [← sub_eq_zero]
        field_simp [h1mc]
        linear_combination h2
      · simp only [Fin.mk_one, Fin.isValue, mat2_mulVec_one]
        rw [← sub_eq_zero, hfac]
        field_simp [h1mc, h1pc]
        linear_combination (2 - (ω : ℂ) ^ 2) * h2 + (1 - (γR : ℂ)) * h1
    · intro h
      have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h
      have h1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) h
      simp only [mat2_mulVec_zero, mat2_mulVec_one] at h0 h1
      have hrow1 : (1 - (γR : ℂ)) * uCurr 0 =
          -(1 + (γR : ℂ)) * uPrev 0 + (2 - (ω : ℂ) ^ 2) * uPrev 1 := by
        rw [← h0]; field_simp [h1mc]
      have hrow2 : (1 - (γR : ℂ) ^ 2) * uCurr 1 =
          -(2 - (ω : ℂ) ^ 2) * (1 + (γR : ℂ)) * uPrev 0 +
            ((2 - (ω : ℂ) ^ 2) ^ 2 - (1 - (γR : ℂ)) ^ 2) * uPrev 1 := by
        rw [← h1, hfac]; field_simp [h1mc, h1pc]
      refine ⟨?_, ?_⟩
      · have hmul : (1 - (γR : ℂ) ^ 2) * ((2 - (ω : ℂ) ^ 2) * uCurr 0 -
            (1 + (γR : ℂ)) * uCurr 1 - (1 - (γR : ℂ)) * uPrev 1) = 0 := by
          linear_combination (2 - (ω : ℂ) ^ 2) * (1 + (γR : ℂ)) * hrow1 - (1 + (γR : ℂ)) * hrow2
        exact (mul_eq_zero.mp hmul).resolve_left h1m2c
      · linear_combination -hrow1
  have heig : ∀ σ : ℝ,
      σ ^ 2 = ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2) →
      let lam : ℝ := ((2 - ω ^ 2) ^ 2 - (1 - γR) ^ 2 - (1 + γR) ^ 2 + σ) / (2 * (1 - γR ^ 2))
      let ev := cvec2 (2 - ω ^ 2 : ℝ) (1 + γR + (1 - γR) * lam : ℝ)
      transferMatrix1DR γR ω *ᵥ ev = (lam : ℂ) • ev := by
    intro σ hσ lam ev
    have h1m2r : 1 - γR ^ 2 ≠ 0 := by nlinarith
    have hquad : (1 - γR ^ 2) * lam ^ 2 -
        ((2 - ω ^ 2) ^ 2 - (1 - γR) ^ 2 - (1 + γR) ^ 2) * lam + (1 - γR ^ 2) = 0 := by
      set B := (2 - ω ^ 2) ^ 2 - (1 - γR) ^ 2 - (1 + γR) ^ 2
      have hlam_eq : 2 * (1 - γR ^ 2) * lam = B + σ := by
        dsimp [lam, B]; exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h1m2r)
      have hBsig : B ^ 2 - σ ^ 2 = 4 * (1 - γR ^ 2) ^ 2 := by rw [hσ]; dsimp [B]; ring
      have hmul : 4 * (1 - γR ^ 2) * ((1 - γR ^ 2) * lam ^ 2 - B * lam + (1 - γR ^ 2)) =
          (2 * (1 - γR ^ 2) * lam - B) ^ 2 - B ^ 2 + 4 * (1 - γR ^ 2) ^ 2 := by ring
      rw [hlam_eq] at hmul
      have hzero : 4 * (1 - γR ^ 2) * ((1 - γR ^ 2) * lam ^ 2 - B * lam + (1 - γR ^ 2)) = 0 := by
        linear_combination hmul - hBsig
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) h1m2r)
    have hquadc : (1 - (γR : ℂ) ^ 2) * (lam : ℂ) ^ 2 -
        ((2 - (ω : ℂ) ^ 2) ^ 2 - (1 - (γR : ℂ)) ^ 2 - (1 + (γR : ℂ)) ^ 2) * (lam : ℂ) +
        (1 - (γR : ℂ) ^ 2) = 0 := by exact_mod_cast hquad
    rw [transferMatrix1DR_def]; ext i; fin_cases i
    · dsimp [ev]; push_cast; simp only [mat2_mulVec_zero, cvec2_zero, cvec2_one]
      field_simp [h1mc]; ring
    · dsimp [ev]; push_cast; simp only [mat2_mulVec_one, cvec2_zero, cvec2_one]
      rw [hfac]; field_simp [h1mc, h1pc]; rw [← hfac]; linear_combination -(1 - (γR : ℂ)) * hquadc
  set s := Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2))
  have hssq : s ^ 2 = ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2) :=
    transfer_disc_sq_1d γR ω hdisc
  have hnsq : (-s) ^ 2 = ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2) := by
    rw [neg_sq]; exact hssq
  refine ⟨hdet, hBA, hrec, ?_, ?_⟩
  · simpa [transferVec1DR_def, transferEig1DRPlus_def, s] using heig s hssq
  · simpa [transferEig1DRMinus_def, sub_eq_add_neg, s] using heig (-s) hnsq

/-- Left-half 1D transfer matrix properties: `det T_L = 1`, equivalence with the left-bulk
recurrence `T_L u_{-j+1} = u_{-j}`, and eigenpair equation for `λ_{+,L}` (`paper.tex:357-378`). -/
theorem transferMatrix1DL_eigen (γL ω : ℝ) (hγL : |γL| < 1)
    (hdisc : 0 ≤ ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γL ^ 2)) :
    let om : ℂ := 2 - ω ^ 2
    let gL : ℂ := γL
    (transferMatrix1DL γL ω).det = 1 ∧
    (∀ uNext uCurr : Fin 2 → ℂ,
      (om * uNext 0 - (1 + gL) * uNext 1 - (1 - gL) * uCurr 1 = 0 ∧
       om * uCurr 1 - (1 - gL) * uNext 0 - (1 + gL) * uCurr 0 = 0) ↔
      transferMatrix1DL γL ω *ᵥ uNext = uCurr) ∧
    transferMatrix1DL γL ω *ᵥ transferVec1DL γL ω =
      (transferEig1DLPlus γL ω : ℂ) • transferVec1DL γL ω := by
  intro om gL
  have hlt := abs_lt.mp hγL
  have h1mc : 1 - (γL : ℂ) ≠ 0 := by exact_mod_cast (show (1 - γL : ℝ) ≠ 0 by linarith)
  have h1pc : 1 + (γL : ℂ) ≠ 0 := by exact_mod_cast (show (1 + γL : ℝ) ≠ 0 by linarith)
  have h1m2c : 1 - (γL : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show (1 - γL ^ 2 : ℝ) ≠ 0 by nlinarith)
  have hfac : (1 - (γL : ℂ) ^ 2) = (1 - (γL : ℂ)) * (1 + (γL : ℂ)) := by ring
  have hdet : (transferMatrix1DL γL ω).det = 1 := by
    rw [transferMatrix1DL_def, mat2_det, hfac]; field_simp [h1mc, h1pc]; ring
  have hrec : ∀ uNext uCurr : Fin 2 → ℂ,
      (om * uNext 0 - (1 + gL) * uNext 1 - (1 - gL) * uCurr 1 = 0 ∧
       om * uCurr 1 - (1 - gL) * uNext 0 - (1 + gL) * uCurr 0 = 0) ↔
      transferMatrix1DL γL ω *ᵥ uNext = uCurr := by
    intro uNext uCurr; dsimp only [om, gL]; rw [transferMatrix1DL_def]; constructor
    · rintro ⟨h1, h2⟩; ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, mat2_mulVec_zero]
        rw [← sub_eq_zero, hfac]; field_simp [h1mc, h1pc]
        linear_combination (2 - (ω : ℂ) ^ 2) * h1 + (1 - (γL : ℂ)) * h2
      · simp only [Fin.mk_one, Fin.isValue, mat2_mulVec_one]
        rw [← sub_eq_zero]; field_simp [h1mc]; linear_combination h1
    · intro h
      have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h
      have h1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) h
      simp only [mat2_mulVec_zero, mat2_mulVec_one] at h0 h1
      have hrow1 : (1 - (γL : ℂ)) * uCurr 1 =
          (2 - (ω : ℂ) ^ 2) * uNext 0 - (1 + (γL : ℂ)) * uNext 1 := by
        rw [← h1]; field_simp [h1mc]; ring
      have hrow2 : (1 - (γL : ℂ) ^ 2) * uCurr 0 =
          ((2 - (ω : ℂ) ^ 2) ^ 2 - (1 - (γL : ℂ)) ^ 2) * uNext 0 -
            (2 - (ω : ℂ) ^ 2) * (1 + (γL : ℂ)) * uNext 1 := by
        rw [← h0, hfac]; field_simp [h1mc, h1pc]; ring
      refine ⟨?_, ?_⟩
      · linear_combination -hrow1
      · have hmul : (1 - (γL : ℂ) ^ 2) * ((2 - (ω : ℂ) ^ 2) * uCurr 1 -
            (1 - (γL : ℂ)) * uNext 0 - (1 + (γL : ℂ)) * uCurr 0) = 0 := by
          linear_combination (2 - (ω : ℂ) ^ 2) * (1 + (γL : ℂ)) * hrow1 - (1 + (γL : ℂ)) * hrow2
        exact (mul_eq_zero.mp hmul).resolve_left h1m2c
  refine ⟨hdet, hrec, ?_⟩
  set s := Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γL ^ 2))
  have hssq : s ^ 2 = ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γL ^ 2) :=
    transfer_disc_sq_1d γL ω hdisc
  set lam : ℝ := ((2 - ω ^ 2) ^ 2 - (1 - γL) ^ 2 - (1 + γL) ^ 2 + s) / (2 * (1 - γL ^ 2))
  have hlam : transferEig1DLPlus γL ω = lam := by
    rw [transferEig1DLPlus_def, transferEig1DRPlus_def]
  have h1m2r : 1 - γL ^ 2 ≠ 0 := by nlinarith
  have hquad : (1 - γL ^ 2) * lam ^ 2 -
      ((2 - ω ^ 2) ^ 2 - (1 - γL) ^ 2 - (1 + γL) ^ 2) * lam + (1 - γL ^ 2) = 0 := by
    set B := (2 - ω ^ 2) ^ 2 - (1 - γL) ^ 2 - (1 + γL) ^ 2
    have hlam_eq : 2 * (1 - γL ^ 2) * lam = B + s := by
      dsimp [lam, B]; exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h1m2r)
    have hBs : B ^ 2 - s ^ 2 = 4 * (1 - γL ^ 2) ^ 2 := by rw [hssq]; dsimp [B]; ring
    have hmul : 4 * (1 - γL ^ 2) * ((1 - γL ^ 2) * lam ^ 2 - B * lam + (1 - γL ^ 2)) =
        (2 * (1 - γL ^ 2) * lam - B) ^ 2 - B ^ 2 + 4 * (1 - γL ^ 2) ^ 2 := by ring
    rw [hlam_eq] at hmul
    have hzero : 4 * (1 - γL ^ 2) * ((1 - γL ^ 2) * lam ^ 2 - B * lam + (1 - γL ^ 2)) = 0 := by
      linear_combination hmul - hBs
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) h1m2r)
  have hquadc : (1 - (γL : ℂ) ^ 2) * (lam : ℂ) ^ 2 -
      ((2 - (ω : ℂ) ^ 2) ^ 2 - (1 - (γL : ℂ)) ^ 2 - (1 + (γL : ℂ)) ^ 2) * (lam : ℂ) +
      (1 - (γL : ℂ) ^ 2) = 0 := by exact_mod_cast hquad
  rw [transferVec1DL_def, hlam, transferMatrix1DL_def]; ext i; fin_cases i
  · push_cast; simp only [mat2_mulVec_zero, cvec2_smul, cvec2_zero, cvec2_one]
    rw [hfac]; field_simp [h1mc, h1pc]; rw [← hfac]; linear_combination -(1 - (γL : ℂ)) * hquadc
  · push_cast; simp only [mat2_mulVec_one, cvec2_smul, cvec2_zero, cvec2_one]
    field_simp [h1mc]; ring

/-- Counterexample refuting the literal left transfer matrix `paperTransferMatrix1DL` printed at
`paper.tex:365` (`+(1 + γ_L)/(1 - γ_L)` sign typo): its determinant is `-1 ≠ 1` at
`γL = 1/2, ω = √2`, and it fails `T_L u_{-j+1} = u_{-j}` on an explicit left-bulk solution. -/
theorem paperTransferMatrix1DL_counterexample :
    (paperTransferMatrix1DL (1 / 2) (Real.sqrt 2)).det = -1 ∧
    (paperTransferMatrix1DL (1 / 2) (Real.sqrt 2)).det ≠ 1 ∧
    let γL : ℝ := 1 / 2
    let ω : ℝ := Real.sqrt 2
    let om : ℂ := 2 - ω ^ 2
    let gL : ℂ := γL
    let uNext : Fin 2 → ℂ := cvec2 0 1
    let uCurr : Fin 2 → ℂ := cvec2 0 (-3)
    (om * uNext 0 - (1 + gL) * uNext 1 - (1 - gL) * uCurr 1 = 0 ∧
     om * uCurr 1 - (1 - gL) * uNext 0 - (1 + gL) * uCurr 0 = 0) ∧
    paperTransferMatrix1DL γL ω *ᵥ uNext ≠ uCurr := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have hdet : (paperTransferMatrix1DL (1 / 2) (Real.sqrt 2)).det = -1 := by
    rw [paperTransferMatrix1DL_def, mat2_det]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hs2]
    norm_num
  refine ⟨hdet, by rw [hdet]; norm_num, ?_⟩
  dsimp only
  have h1 : (2 - ((Real.sqrt 2 : ℝ) : ℂ) ^ 2) * cvec2 0 1 0 -
      (1 + ((1 / 2 : ℝ) : ℂ)) * cvec2 0 1 1 -
      (1 - ((1 / 2 : ℝ) : ℂ)) * cvec2 0 (-3) 1 = 0 := by
    simp [hs2]; norm_num
  have h2 : (2 - ((Real.sqrt 2 : ℝ) : ℂ) ^ 2) * cvec2 0 (-3) 1 -
      (1 - ((1 / 2 : ℝ) : ℂ)) * cvec2 0 1 0 -
      (1 + ((1 / 2 : ℝ) : ℂ)) * cvec2 0 (-3) 0 = 0 := by
    simp [hs2]
  refine ⟨⟨h1, h2⟩, ?_⟩
  intro hmv
  have hv1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) hmv
  rw [paperTransferMatrix1DL_def] at hv1
  simp only [mat2_mulVec_one, cvec2_zero, cvec2_one, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, hs2] at hv1
  norm_num at hv1

/-- In the open band gap `ω ∈ bandGap1D γ` with `γ ∈ (-1, 1) \ {0}`, the transfer discriminant is
strictly positive and `λ_{-,R} < -1 < λ_{+,R} < 0` (`paper.tex:381-406`). -/
theorem transferEig1DRPlus_mem_Ioo {γ ω : ℝ}
    (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) (hω : ω ∈ bandGap1D γ) :
    0 < ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γ ^ 2) ∧
    transferEig1DRMinus γ ω < -1 ∧
    transferEig1DRPlus γ ω ∈ Set.Ioo (-1 : ℝ) 0 ∧
    |transferEig1DRPlus γ ω| < 1 := by
  have habs0 : 0 < |γ| := abs_pos.mpr hγ.2
  have habs1 : |γ| < 1 := abs_lt.mpr hγ.1
  rw [bandGap1D_def, Set.mem_Ioo] at hω
  have hlo : 2 * (1 - |γ|) < ω ^ 2 := by
    simpa [Real.sq_sqrt (show 0 ≤ 2 * (1 - |γ|) by linarith)] using Real.lt_sq_of_sqrt_lt hω.1
  have hhi : ω ^ 2 < 2 * (1 + |γ|) := by
    calc ω ^ 2 < (Real.sqrt (2 * (1 + |γ|))) ^ 2 := by
          nlinarith [hω.2, Real.sqrt_nonneg (2 * (1 + |γ|)),
            lt_of_le_of_lt (Real.sqrt_nonneg _) hω.1]
      _ = 2 * (1 + |γ|) := Real.sq_sqrt (by linarith)
  have hω2_pos : 0 < ω ^ 2 := by linarith
  have hω2_lt4 : ω ^ 2 < 4 := by linarith
  have hgap_sq : (2 - ω ^ 2) ^ 2 < 4 * γ ^ 2 := by
    have hdiff :
        4 * γ ^ 2 - (2 - ω ^ 2) ^ 2 = (2 * |γ| - (2 - ω ^ 2)) * (2 * |γ| + (2 - ω ^ 2)) := by
      rw [← sq_abs γ]; ring
    linarith [mul_pos (by linarith : 0 < 2 * |γ| - (2 - ω ^ 2))
      (by linarith : 0 < 2 * |γ| + (2 - ω ^ 2))]
  have hdisc : 0 < ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γ ^ 2) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hω2_pos (by linarith)) (by linarith)
  set D : ℝ := ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γ ^ 2)
  set s := Real.sqrt D
  set B : ℝ := (2 - ω ^ 2) ^ 2 - (1 - γ) ^ 2 - (1 + γ) ^ 2
  set C : ℝ := 2 * (1 - γ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have h1mg2 : 0 < 1 - γ ^ 2 := by
    rw [show (1 - γ ^ 2 : ℝ) = (1 - γ) * (1 + γ) by ring]
    exact mul_pos (by linarith [hγ.1.2]) (by linarith [hγ.1.1])
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hB_lt : B < -C := by
    have hBeq : B = (2 - ω ^ 2) ^ 2 - 2 - 2 * γ ^ 2 := by dsimp [B]; ring
    have hCeq : -C = -2 + 2 * γ ^ 2 := by dsimp [C]; ring
    linarith
  have hs_gt : -B - C < s := by
    have hdiff : D - (-B - C) ^ 2 = 4 * (1 - γ ^ 2) * (4 * γ ^ 2 - (2 - ω ^ 2) ^ 2) := by
      dsimp [D, B, C]; ring
    have h4 : 0 < 4 * (1 - γ ^ 2) := by linarith
    have hpos : 0 < D - (-B - C) ^ 2 := by
      rw [hdiff]
      exact mul_pos h4 (sub_pos.mpr hgap_sq)
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hs_lt : s < -B := by
    have hnegB : 0 < -B := by linarith
    have hdiff : (-B) ^ 2 - D = 4 * (1 - γ ^ 2) ^ 2 := by dsimp [D, B]; ring
    have hpos : 0 < (-B) ^ 2 - D := by nlinarith [sq_pos_of_pos h1mg2]
    exact (Real.sqrt_lt' hnegB).mpr (by linarith)
  have hminus : transferEig1DRMinus γ ω < -1 := by
    rw [transferEig1DRMinus_def]
    change (B - s) / C < -1
    rw [div_lt_iff₀ hC_pos]
    nlinarith
  have hplus_gt : -1 < transferEig1DRPlus γ ω := by
    rw [transferEig1DRPlus_def]
    change -1 < (B + s) / C
    rw [lt_div_iff₀ hC_pos]
    nlinarith
  have hplus_lt : transferEig1DRPlus γ ω < 0 := by
    rw [transferEig1DRPlus_def]
    change (B + s) / C < 0
    exact div_neg_of_neg_of_pos (by linarith) hC_pos
  exact ⟨hdisc, hminus, ⟨hplus_gt, hplus_lt⟩, abs_lt.mpr ⟨hplus_gt, by linarith⟩⟩

/-- Left transfer eigenvalue `λ_{+,L}` lies in `(-1, 0)` for `γ ∈ (-1, 1) \ {0}` and
`ω ∈ bandGap1D γ` (`paper.tex:397-411`). -/
theorem transferEig1DLPlus_mem_Ioo {γ ω : ℝ}
    (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) (hω : ω ∈ bandGap1D γ) :
    0 < ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γ ^ 2) ∧
    transferEig1DLMinus γ ω < -1 ∧
    transferEig1DLPlus γ ω ∈ Set.Ioo (-1 : ℝ) 0 ∧
    |transferEig1DLPlus γ ω| < 1 := by
  simpa [transferEig1DLPlus_def, transferEig1DLMinus_def] using
    transferEig1DRPlus_mem_Ioo hγ hω

/-- Counterexample refuting the `Ω = 0` (`ω = √2`) shortcut in the source proof
(`paper.tex:467-475`) when `γL > 0 > γR` (`|γL|, |γR| < 1`): although `Ω = 0` solves
`(γL + |γL|)(γR + |γR|) = 0` and `√2 ∈ commonBandGap1D γL γR`, `transferVec1DR γR √2 = 0` and the
decaying `ω = √2` ansatz (`u₁ = c₁ [1, 0]^T`, `u_{-1} = c₂ [1, 0]^T`) forces `c₁ = 0 ∧ c₂ = 0`
in the interface equation. -/
theorem omega_eq_sqrt2_pos_neg_counterexample {γL γR : ℝ}
    (hγL0 : 0 < γL) (hγL1 : γL < 1) (hγR0 : γR < 0) (hγR1 : -1 < γR) :
    let ω : ℝ := Real.sqrt 2
    let Ω : ℝ := 2 - ω ^ 2
    (Ω ^ 2 - 4 * γL - Real.sqrt ((4 - Ω ^ 2) * (4 * γL ^ 2 - Ω ^ 2))) *
      (Ω ^ 2 + 2 * (γR - γL) * Ω - 4 * γR -
        Real.sqrt ((4 - Ω ^ 2) * (4 * γR ^ 2 - Ω ^ 2))) = 4 * (1 - γL) ^ 2 * Ω ^ 2 ∧
    ω ∈ commonBandGap1D γL γR ∧
    transferVec1DR γR ω = 0 ∧
    (let lamR := -(1 + γR) / (1 - γR)
     let lamL := -(1 - γL) / (1 + γL)
     transferMatrix1DR γR ω *ᵥ cvec2 1 0 = (lamR : ℂ) • cvec2 1 0 ∧
     transferMatrix1DL γL ω *ᵥ cvec2 1 0 = (lamL : ℂ) • cvec2 1 0 ∧
     |lamR| < 1 ∧ |lamL| < 1) ∧
    (∀ c₁ c₂ : ℂ,
      let u1 := c₁ • cvec2 1 0
      let um1 := c₂ • cvec2 1 0
      (((2 - ω ^ 2 + γR - γL : ℝ) : ℂ) * u1 0 -
          ((1 + γR : ℝ) : ℂ) * u1 1 - ((1 - γL : ℝ) : ℂ) * um1 1 = 0 ∧
       ((2 - ω ^ 2 : ℝ) : ℂ) * um1 1 -
          ((1 - γL : ℝ) : ℂ) * u1 0 - ((1 + γL : ℝ) : ℂ) * um1 0 = 0) →
      c₁ = 0 ∧ c₂ = 0) := by
  intro ω Ω
  have hωsq : ω ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hΩ : Ω = 0 := by dsimp [Ω]; linarith
  have hgap : ω ∈ commonBandGap1D γL γR :=
    (commonBandGap1D_nonempty ⟨⟨by linarith, hγL1⟩, hγL0.ne'⟩
      ⟨⟨hγR1, by linarith⟩, hγR0.ne⟩).1
  have hdiscR :
      Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2)) = -4 * γR := by
    rw [hωsq]
    have hval : 2 * (2 - 4) * ((2 - 2) ^ 2 - 4 * γR ^ 2) = (-4 * γR) ^ 2 := by ring
    rw [hval, Real.sqrt_sq (by linarith)]
  have hlamR_plus : transferEig1DRPlus γR ω = -(1 + γR) / (1 - γR) := by
    rw [transferEig1DRPlus_def, hdiscR, hωsq]
    have h1m2 : 1 - γR ^ 2 ≠ 0 := by nlinarith
    have h1m : 1 - γR ≠ 0 := by linarith
    field_simp
    ring
  have hvecR : transferVec1DR γR ω = 0 := by
    rw [transferVec1DR_def, hlamR_plus, hωsq]
    have h1m : 1 - γR ≠ 0 := by linarith
    have hzero : 1 + γR + (1 - γR) * (-(1 + γR) / (1 - γR)) = 0 := by
      field_simp; ring
    rw [sub_self, hzero]
    ext i; fin_cases i <;> simp
  have h1pL : ((1 + γL : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 + γL ≠ 0 by linarith)
  have h1pL' : 1 + (γL : ℂ) ≠ 0 := by simpa using h1pL
  have h1mL2 : 1 - (γL : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 1 - γL ^ 2 ≠ 0 by nlinarith)
  have hωc : ((ω : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hωsq
  refine ⟨?_, hgap, hvecR, ?_, ?_⟩
  · rw [hΩ]
    have hsL : Real.sqrt ((4 - 0 ^ 2) * (4 * γL ^ 2 - 0 ^ 2)) = 4 * γL := by
      have hv : (4 - (0 : ℝ) ^ 2) * (4 * γL ^ 2 - 0 ^ 2) = (4 * γL) ^ 2 := by ring
      rw [hv, Real.sqrt_sq (by linarith)]
    have hsR : Real.sqrt ((4 - 0 ^ 2) * (4 * γR ^ 2 - 0 ^ 2)) = -4 * γR := by
      have hv : (4 - (0 : ℝ) ^ 2) * (4 * γR ^ 2 - 0 ^ 2) = (-4 * γR) ^ 2 := by ring
      rw [hv, Real.sqrt_sq (by linarith)]
    rw [hsL, hsR]
    ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [transferMatrix1DR_def]
      ext i; fin_cases i <;>
        simp [mat2_mulVec_zero, mat2_mulVec_one, cvec2_zero, cvec2_one, hωc]
    · rw [transferMatrix1DL_def]
      ext i; fin_cases i
      · simp [hωc]
        field_simp [h1pL', h1mL2]
        ring
      · simp [mat2_mulVec_one, cvec2_zero, cvec2_one, hωc]
    · rw [abs_lt]
      have hden : 0 < 1 - γR := by linarith
      exact ⟨by rw [lt_div_iff₀ hden]; linarith, by rw [div_lt_one hden]; linarith⟩
    · rw [abs_lt]
      have hden : 0 < 1 + γL := by linarith
      exact ⟨by rw [lt_div_iff₀ hden]; linarith, by rw [div_lt_one hden]; linarith⟩
  · intro c₁ c₂ u1 um1 ⟨hi1, hi2⟩
    dsimp [u1, um1] at hi1 hi2
    simp only [cvec2_zero, cvec2_one, hωsq, sub_self, zero_add] at hi1 hi2
    have hc1 : c₁ = 0 := by
      have hmul : (((γR - γL : ℝ) : ℂ)) * c₁ = 0 := by linear_combination hi1
      have hne : ((γR - γL : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show γR - γL ≠ 0 by linarith)
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have hc2 : c₂ = 0 := by
      rw [hc1] at hi2
      have hmul : ((1 + γL : ℝ) : ℂ) * c₂ = 0 := by linear_combination -hi2
      exact (mul_eq_zero.mp hmul).resolve_left h1pL
    exact ⟨hc1, hc2⟩

/-! ### Existence of 1D Topological Edge Modes -/

private lemma geom_decay_tendsto_zero (A : ℂ) (r : ℝ) (hr : |r| < 1) (t : ℝ) (c : ℝ) :
    Filter.Tendsto
      (fun j : ℕ ↦ ‖A * ((r ^ (j - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))‖)
      Filter.atTop (nhds 0) := by
  have hexp : ‖Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))‖ = 1 := by
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (c * t)
  have hnorm : ∀ j : ℕ,
      ‖A * ((r ^ (j - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))‖ =
        ‖A‖ * |r| ^ (j - 1) := by
    intro j
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, hexp, mul_one]
  simp_rw [hnorm]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ‖A‖ * |r| ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by simpa using hr)).const_mul ‖A‖
  simpa [Nat.add_sub_cancel] using hpow

private lemma omega_mem_commonBandGap1D_of_Omega {γL γR Ω : ℝ}
    (hγL : γL ∈ Set.Ioo (-1 : ℝ) 1) (hγR : γR ∈ Set.Ioo (-1 : ℝ) 1)
    (hΩ : |Ω| < 2 * min |γL| |γR|) :
    let ω : ℝ := Real.sqrt (2 - Ω)
    0 < ω ∧ ω ∈ commonBandGap1D γL γR := by
  intro ω
  have hmin1 : min |γL| |γR| < 1 := lt_of_le_of_lt (min_le_left _ _) (abs_lt.mpr hγL)
  have hlt := abs_lt.mp hΩ
  have h2mΩ : 0 < 2 - Ω := by linarith
  have hωpos : 0 < ω := Real.sqrt_pos.mpr h2mΩ
  have hωsq : ω ^ 2 = 2 - Ω := Real.sq_sqrt h2mΩ.le
  have hmem : ∀ {γ : ℝ}, γ ∈ Set.Ioo (-1 : ℝ) 1 → |Ω| < 2 * |γ| → ω ∈ bandGap1D γ := by
    intro γ hγ hΩγ
    have hltγ := abs_lt.mp hΩγ
    have h1mg : 0 ≤ 2 * (1 - |γ|) := by linarith [abs_lt.mpr hγ]
    rw [bandGap1D_def, Set.mem_Ioo]
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq hωpos.le, hωsq]
      exact Real.sqrt_lt_sqrt h1mg (by linarith)
    · rw [← Real.sqrt_sq hωpos.le, hωsq]
      exact Real.sqrt_lt_sqrt h2mΩ.le (by linarith)
  refine ⟨hωpos, ?_⟩
  rw [commonBandGap1D_def, Set.mem_inter_iff]
  exact ⟨hmem hγR (lt_of_lt_of_le hΩ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))),
    hmem hγL (lt_of_lt_of_le hΩ (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))⟩

private lemma sqrt_upper_bound_pos_neg (γR x₀ : ℝ) (hγR0 : γR < 0) (hγR1 : -1 < γR) :
    Real.sqrt ((4 - x₀ ^ 2) * (4 * γR ^ 2 - x₀ ^ 2)) ≤ -4 * γR + (1 / (-γR)) * x₀ ^ 2 := by
  have hnegR : 0 < -γR := by linarith
  have hinv : 0 < 1 / (-γR) := one_div_pos.mpr hnegR
  have htarget_nonneg : 0 ≤ -4 * γR + (1 / (-γR)) * x₀ ^ 2 := by
    have h1 : 0 ≤ (1 / (-γR)) * x₀ ^ 2 := mul_nonneg hinv.le (sq_nonneg x₀)
    linarith
  rw [← Real.sqrt_sq htarget_nonneg]
  apply Real.sqrt_le_sqrt
  have h1mR2 : 0 ≤ 1 - γR ^ 2 := by
    rw [show (1 - γR ^ 2 : ℝ) = (1 - γR) * (1 + γR) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  have hsq_eq : (-4 * γR + (1 / (-γR)) * x₀ ^ 2) ^ 2 - (4 - x₀ ^ 2) * (4 * γR ^ 2 - x₀ ^ 2) =
      (12 + 4 * γR ^ 2) * x₀ ^ 2 + ((1 - γR ^ 2) / (-γR) ^ 2) * x₀ ^ 4 := by
    have hnegR_ne : -γR ≠ 0 := hnegR.ne'
    have hγR_ne : γR ≠ 0 := hγR0.ne
    field_simp [hnegR_ne, hγR_ne]
    ring
  have hnonneg : 0 ≤ (12 + 4 * γR ^ 2) * x₀ ^ 2 + ((1 - γR ^ 2) / (-γR) ^ 2) * x₀ ^ 4 := by
    positivity
  linarith

private lemma sqrt_lower_bound_pos_neg (γR x₀ : ℝ)
    (hγR0 : γR < 0) (hγR1 : -1 < γR) (hx0 : x₀ ^ 2 ≤ 4 * γR ^ 2) :
    -4 * γR - (1 / (-γR)) * x₀ ^ 2 ≤ Real.sqrt ((4 - x₀ ^ 2) * (4 * γR ^ 2 - x₀ ^ 2)) := by
  have hnegR : 0 < -γR := by linarith
  have hnegR_ne : -γR ≠ 0 := hnegR.ne'
  have hγR_ne : γR ≠ 0 := hγR0.ne
  have hdiv : (1 / (-γR)) * x₀ ^ 2 ≤ (1 / (-γR)) * (4 * γR ^ 2) :=
    mul_le_mul_of_nonneg_left hx0 (one_div_nonneg.mpr hnegR.le)
  have h4eq : (1 / (-γR)) * (4 * γR ^ 2) = -4 * γR := by
    field_simp [hnegR_ne, hγR_ne]
  have hlhs_nonneg : 0 ≤ -4 * γR - (1 / (-γR)) * x₀ ^ 2 := by linarith
  rw [← Real.sqrt_sq hlhs_nonneg]
  apply Real.sqrt_le_sqrt
  have h1mR2 : 0 ≤ 1 - γR ^ 2 := by
    rw [show (1 - γR ^ 2 : ℝ) = (1 - γR) * (1 + γR) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  have h4m : 0 ≤ 4 * γR ^ 2 - x₀ ^ 2 := sub_nonneg.mpr hx0
  have hdiff_eq : (4 - x₀ ^ 2) * (4 * γR ^ 2 - x₀ ^ 2) - (-4 * γR - (1 / (-γR)) * x₀ ^ 2) ^ 2 =
      ((1 - γR ^ 2) / (-γR) ^ 2) * x₀ ^ 2 * (4 * γR ^ 2 - x₀ ^ 2) := by
    field_simp [hnegR_ne, hγR_ne]
    ring
  have hnonneg : 0 ≤ ((1 - γR ^ 2) / (-γR) ^ 2) * x₀ ^ 2 * (4 * γR ^ 2 - x₀ ^ 2) := by
    positivity
  linarith

private lemma exists_Omega_pos_neg {γL γR : ℝ}
    (hγL0 : 0 < γL) (hγL1 : γL < 1) (hγR0 : γR < 0) (hγR1 : -1 < γR) :
    ∃ Ω : ℝ, 0 < Ω ∧ Ω < 2 * min γL (-γR) ∧
      (Ω ^ 2 - 4 * γL - Real.sqrt ((4 - Ω ^ 2) * (4 * γL ^ 2 - Ω ^ 2))) *
        (Ω ^ 2 + 2 * (γR - γL) * Ω - 4 * γR -
          Real.sqrt ((4 - Ω ^ 2) * (4 * γR ^ 2 - Ω ^ 2))) = 4 * (1 - γL) ^ 2 * Ω ^ 2 := by
  set b : ℝ := 2 * min γL (-γR)
  have hb0 : 0 < b := mul_pos (by norm_num) (lt_min hγL0 (by linarith))
  have hbL : b ≤ 2 * γL := by dsimp [b]; linarith [min_le_left γL (-γR)]
  have hbR : b ≤ -2 * γR := by dsimp [b]; linarith [min_le_right γL (-γR)]
  have hb2 : b < 2 := by linarith
  let FL : ℝ → ℝ := fun x ↦ x ^ 2 - 4 * γL - Real.sqrt ((4 - x ^ 2) * (4 * γL ^ 2 - x ^ 2))
  let FR : ℝ → ℝ :=
    fun x ↦ x ^ 2 + 2 * (γR - γL) * x - 4 * γR - Real.sqrt ((4 - x ^ 2) * (4 * γR ^ 2 - x ^ 2))
  let g : ℝ → ℝ := fun x ↦ FL x * FR x - 4 * (1 - γL) ^ 2 * x ^ 2
  have hg_cont : Continuous g := by
    have hFL : Continuous FL := by fun_prop
    have hFR : Continuous FR := by fun_prop
    fun_prop
  have hgb_neg : g b < 0 := by
    by_cases hcmp : γL ≤ -γR
    · have hb_eq : b = 2 * γL := by dsimp [b]; rw [min_eq_left hcmp]
      set S : ℝ := Real.sqrt ((4 - (2 * γL) ^ 2) * (4 * γR ^ 2 - (2 * γL) ^ 2))
      have hFLb : FL b = -4 * γL * (1 - γL) := by
        dsimp [FL]; rw [hb_eq]
        have hzero : (4 - (2 * γL) ^ 2) * (4 * γL ^ 2 - (2 * γL) ^ 2) = 0 := by ring
        rw [hzero, Real.sqrt_zero]; ring
      have hFRb : FR b = -4 * γR * (1 - γL) - S := by
        dsimp [FR, S]; rw [hb_eq]; ring
      have hS_lt : S < 4 * (1 - γL) * (γL - γR) := by
        have hrhs : 0 < 4 * (1 - γL) * (γL - γR) :=
          mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
        have hdiff : (4 * (1 - γL) * (γL - γR)) ^ 2 -
            (4 - (2 * γL) ^ 2) * (4 * γR ^ 2 - (2 * γL) ^ 2) =
            32 * γL * (1 - γL) * (γL - γR) * (1 + γR) := by ring
        have hpos_diff : 0 < 32 * γL * (1 - γL) * (γL - γR) * (1 + γR) :=
          mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
        exact (Real.sqrt_lt' hrhs).mpr (by linarith)
      have hgb_eq : g b = 4 * γL * (1 - γL) * (S - 4 * (1 - γL) * (γL - γR)) := by
        dsimp [g]; rw [hFLb, hFRb, hb_eq]; ring
      rw [hgb_eq]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    · push Not at hcmp
      have hb_eq : b = -2 * γR := by dsimp [b]; rw [min_eq_right hcmp.le]; ring
      have hFRb : FR b = 4 * γR * (γL - 1) := by
        dsimp [FR]; rw [hb_eq]
        have hzero : (4 - (-2 * γR) ^ 2) * (4 * γR ^ 2 - (-2 * γR) ^ 2) = 0 := by ring
        rw [hzero, Real.sqrt_zero]; ring
      have hFRb_pos : 0 < FR b := by
        rw [hFRb]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hFLb_neg : FL b < 0 := by
        have hs_nn : 0 ≤ Real.sqrt ((4 - b ^ 2) * (4 * γL ^ 2 - b ^ 2)) := Real.sqrt_nonneg _
        have hb_ltL : b < 2 * γL := by linarith
        have hb_sq : b ^ 2 < 4 * γL := by
          calc
            b ^ 2 = b * b := sq b
            _ < 2 * (2 * γL) := mul_lt_mul'' hb2 hb_ltL hb0.le (by positivity)
            _ = 4 * γL := by ring
        change b ^ 2 - 4 * γL - Real.sqrt ((4 - b ^ 2) * (4 * γL ^ 2 - b ^ 2)) < 0
        linarith
      have hprod_neg : FL b * FR b < 0 := mul_neg_of_neg_of_pos hFLb_neg hFRb_pos
      have hquad_pos : 0 < 4 * (1 - γL) ^ 2 * b ^ 2 := by positivity
      dsimp [g]; linarith
  have hx0_exists : ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < b ∧ 0 < g x₀ := by
    set c : ℝ := 4 * γL * (γL - γR)
    have hc_pos : 0 < c := by dsimp [c]; exact mul_pos (by linarith) (by linarith)
    set K : ℝ := 1 + 1 / (-γR)
    have hK_pos : 0 < K := by
      have hinv : 0 < 1 / (-γR) := one_div_pos.mpr (by linarith)
      dsimp [K]; linarith
    set M : ℝ := 4 * γL * K + 4 * (1 - γL) ^ 2
    have hM_pos : 0 < M := by dsimp [M]; positivity
    set x₀ : ℝ := min (b / 2) (min (γL / 2) (min ((γL - γR) / K) (c / (2 * M))))
    have hx0_pos : 0 < x₀ :=
      lt_min (by linarith)
        (lt_min (by linarith) (lt_min (div_pos (by linarith) hK_pos) (by positivity)))
    have hx0_lt_b : x₀ < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hx0_le_L2 : x₀ ≤ γL / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hx0_le_K : x₀ ≤ (γL - γR) / K :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hx0_le_M : x₀ ≤ c / (2 * M) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hFL_bound : FL x₀ ≤ -4 * γL := by
      have hx2_le_L : x₀ ^ 2 ≤ γL := by
        have h1 : x₀ < 1 := by linarith
        have h2 : x₀ ^ 2 ≤ x₀ := by rw [sq]; exact mul_le_of_le_one_right hx0_pos.le h1.le
        linarith
      have hsqrt_lb : 2 * γL ≤ Real.sqrt ((4 - x₀ ^ 2) * (4 * γL ^ 2 - x₀ ^ 2)) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * γL)]
        apply Real.sqrt_le_sqrt
        have hx0_sq : x₀ ^ 2 ≤ γL ^ 2 / 4 := by nlinarith [hx0_pos, hx0_le_L2]
        have h4L2 : 4 + 4 * γL ^ 2 ≤ 8 := by nlinarith
        have hmul_le : (4 + 4 * γL ^ 2) * x₀ ^ 2 ≤ 2 * γL ^ 2 := by
          calc
            (4 + 4 * γL ^ 2) * x₀ ^ 2 ≤ 8 * (γL ^ 2 / 4) :=
              mul_le_mul h4L2 hx0_sq (sq_nonneg x₀) (by norm_num)
            _ = 2 * γL ^ 2 := by ring
        have hid : (4 - x₀ ^ 2) * (4 * γL ^ 2 - x₀ ^ 2) =
            (2 * γL) ^ 2 + (12 * γL ^ 2 - (4 + 4 * γL ^ 2) * x₀ ^ 2 + x₀ ^ 4) := by ring
        have hx4 : 0 ≤ x₀ ^ 4 := by positivity
        rw [hid]
        linarith [sq_nonneg γL]
      change x₀ ^ 2 - 4 * γL - Real.sqrt ((4 - x₀ ^ 2) * (4 * γL ^ 2 - x₀ ^ 2)) ≤ -4 * γL
      linarith
    have hx0_sqR : x₀ ^ 2 ≤ 4 * γR ^ 2 := by nlinarith
    have hsqrtR := sqrt_lower_bound_pos_neg γR x₀ hγR0 hγR1 hx0_sqR
    have hFR_bound : FR x₀ ≤ (K * x₀ - 2 * (γL - γR)) * x₀ := by
      have h1 : x₀ ^ 2 + 2 * (γR - γL) * x₀ - 4 * γR -
          Real.sqrt ((4 - x₀ ^ 2) * (4 * γR ^ 2 - x₀ ^ 2)) ≤
          x₀ ^ 2 + 2 * (γR - γL) * x₀ - 4 * γR - (-4 * γR - (1 / (-γR)) * x₀ ^ 2) :=
        sub_le_sub_left hsqrtR _
      have h2 : x₀ ^ 2 + 2 * (γR - γL) * x₀ - 4 * γR - (-4 * γR - (1 / (-γR)) * x₀ ^ 2) =
          (K * x₀ - 2 * (γL - γR)) * x₀ := by
        dsimp [K]
        simp only [one_div, inv_neg]
        ring
      change x₀ ^ 2 + 2 * (γR - γL) * x₀ - 4 * γR -
        Real.sqrt ((4 - x₀ ^ 2) * (4 * γR ^ 2 - x₀ ^ 2)) ≤ (K * x₀ - 2 * (γL - γR)) * x₀
      linarith
    have hKx_le : K * x₀ ≤ γL - γR := (le_div_iff₀' hK_pos).mp hx0_le_K
    have hFR_rhs_nonpos : (K * x₀ - 2 * (γL - γR)) * x₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0_pos.le
    have hprod_lb : 4 * γL * (2 * (γL - γR) - K * x₀) * x₀ ≤ FL x₀ * FR x₀ := by
      have h1 : (-4 * γL) * ((K * x₀ - 2 * (γL - γR)) * x₀) ≤ FL x₀ * FR x₀ :=
        mul_le_mul_of_nonpos_of_nonpos hFL_bound hFR_bound (by linarith) hFR_rhs_nonpos
      have h2 : (-4 * γL) * ((K * x₀ - 2 * (γL - γR)) * x₀) =
          4 * γL * (2 * (γL - γR) - K * x₀) * x₀ := by ring
      linarith
    have hg_lb : (2 * c - M * x₀) * x₀ ≤ g x₀ := by
      have h1 : 4 * γL * (2 * (γL - γR) - K * x₀) * x₀ - 4 * (1 - γL) ^ 2 * x₀ ^ 2 =
          (2 * c - M * x₀) * x₀ := by dsimp [c, M]; ring
      dsimp [g]; linarith
    have hMx_le : M * x₀ ≤ c := by
      have h2M : (0 : ℝ) < 2 * M := by positivity
      have h1 : (2 * M) * x₀ ≤ c := (le_div_iff₀' h2M).mp hx0_le_M
      linarith
    exact ⟨x₀, hx0_pos, hx0_lt_b, by linarith [mul_pos (by linarith : 0 < 2 * c - M * x₀) hx0_pos]⟩
  obtain ⟨x₀, hx0_pos, hx0_lt_b, hgx0_pos⟩ := hx0_exists
  obtain ⟨Ω, hΩ_mem, hgΩ⟩ :=
    intermediate_value_Ioo' hx0_lt_b.le hg_cont.continuousOn ⟨hgb_neg, hgx0_pos⟩
  refine ⟨Ω, lt_trans hx0_pos hΩ_mem.1, hΩ_mem.2, sub_eq_zero.mp hgΩ⟩

private lemma edgeMode_of_eig {m k γL γR ω : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγL : γL ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) (hγR : γR ∈ Set.Ioo (-1 : ℝ) 1 \ {0})
    (hω : ω ∈ commonBandGap1D γL γR) (c₁ c₂ : ℂ)
    (hiface :
      let u1 := c₁ • transferVec1DR γR ω
      let um1 := c₂ • transferVec1DL γL ω
      (((2 - ω ^ 2 + γR - γL : ℝ) : ℂ) * u1 0 -
          ((1 + γR : ℝ) : ℂ) * u1 1 - ((1 - γL : ℝ) : ℂ) * um1 1 = 0 ∧
       ((2 - ω ^ 2 : ℝ) : ℂ) * um1 1 -
          ((1 - γL : ℝ) : ℂ) * u1 0 - ((1 + γL : ℝ) : ℂ) * um1 0 = 0))
    (hnontriv : c₁ • transferVec1DR γR ω ≠ 0 ∨ c₂ • transferVec1DL γL ω ≠ 0) :
    let Ua : ℤ → ℝ → ℂ := fun j t ↦
      (if 0 < j then c₁ * (transferVec1DR γR ω 0) * ((transferEig1DRPlus γR ω ^ (j.natAbs -
        1) : ℝ) : ℂ)
       else if j < 0 then c₂ * (transferVec1DL γL ω 0) * ((transferEig1DLPlus γL ω ^ (j.natAbs -
         1) : ℝ) : ℂ)
       else 0) * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
    let Ub : ℤ → ℝ → ℂ := fun j t ↦
      (if 0 < j then c₁ * (transferVec1DR γR ω 1) * ((transferEig1DRPlus γR ω ^ (j.natAbs -
        1) : ℝ) : ℂ)
       else if j < 0 then c₂ * (transferVec1DL γL ω 1) * ((transferEig1DLPlus γL ω ^ (j.natAbs -
         1) : ℝ) : ℂ)
       else 0) * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
    IsEdgeMode1D m k γL γR Ua Ub := by
  intro Ua Ub
  rw [commonBandGap1D_def, Set.mem_inter_iff] at hω
  obtain ⟨hdiscR, _, _, hlamR_abs⟩ := transferEig1DRPlus_mem_Ioo hγR hω.1
  obtain ⟨hdiscL, _, _, hlamL_abs⟩ := transferEig1DLPlus_mem_Ioo hγL hω.2
  obtain ⟨_, _, hrecR, heigR, _⟩ := transferMatrix1DR_eigen γR ω (abs_lt.mpr hγR.1) hdiscR.le
  obtain ⟨_, hrecL, heigL⟩ := transferMatrix1DL_eigen γL ω (abs_lt.mpr hγL.1) hdiscL.le
  set lamR := transferEig1DRPlus γR ω
  set lamL := transferEig1DLPlus γL ω
  set eR := transferVec1DR γR ω
  set eL := transferVec1DL γL ω
  let ua : ℤ → ℂ := fun j ↦
    if 0 < j then c₁ * eR 0 * ((lamR ^ (j.natAbs - 1) : ℝ) : ℂ)
    else if j < 0 then c₂ * eL 0 * ((lamL ^ (j.natAbs - 1) : ℝ) : ℂ)
    else 0
  let ub : ℤ → ℂ := fun j ↦
    if 0 < j then c₁ * eR 1 * ((lamR ^ (j.natAbs - 1) : ℝ) : ℂ)
    else if j < 0 then c₂ * eL 1 * ((lamL ^ (j.natAbs - 1) : ℝ) : ℂ)
    else 0
  have hsol : IsJoint1DSolution m k γL γR Ua Ub := by
    refine (isJoint1DSolution_of_harmonic m k γL γR ω hm hk ua ub).mpr ?_
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · have hn1 : -j + 1 < 0 := by omega
      have hn2 : -j < 0 := by omega
      have hnot1 : ¬(0 < -j + 1) := by omega
      have hnot2 : ¬(0 < -j) := by omega
      have habs : (-j).natAbs - 1 = ((-j + 1).natAbs - 1) + 1 := by omega
      set p : ℕ := (-j + 1).natAbs - 1
      have hvec_prev : cvec2 (ua (-j + 1)) (ub (-j + 1)) =
          (c₂ * ((lamL ^ p : ℝ) : ℂ)) • eL := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, cvec2_zero, Pi.smul_apply, smul_eq_mul,
            ua, hnot1, ↓reduceIte, hn1, p]; ring
        · simp only [Fin.mk_one, Fin.isValue, cvec2_one, Pi.smul_apply, smul_eq_mul,
            ub, hnot1, ↓reduceIte, hn1, p]; ring
      have hvec_curr : cvec2 (ua (-j)) (ub (-j)) =
          (c₂ * ((lamL ^ (p + 1) : ℝ) : ℂ)) • eL := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, cvec2_zero, Pi.smul_apply, smul_eq_mul,
            ua, hnot2, ↓reduceIte, hn2, habs, p]; ring
        · simp only [Fin.mk_one, Fin.isValue, cvec2_one, Pi.smul_apply, smul_eq_mul,
            ub, hnot2, ↓reduceIte, hn2, habs, p]; ring
      have hstep : transferMatrix1DL γL ω *ᵥ cvec2 (ua (-j + 1)) (ub (-j + 1)) =
          cvec2 (ua (-j)) (ub (-j)) := by
        rw [hvec_prev, hvec_curr, Matrix.mulVec_smul, heigL, smul_smul]
        congr 1; push_cast [pow_succ]; ring
      have hiff := (hrecL (cvec2 (ua (-j + 1)) (ub (-j + 1))) (cvec2 (ua (-j)) (ub (-j)))).mpr
        hstep
      simp only [cvec2_zero, cvec2_one] at hiff; push_cast; exact hiff
    · have hp1 : 0 < j - 1 := by omega
      have hp2 : 0 < j := by omega
      have habs : j.natAbs - 1 = ((j - 1).natAbs - 1) + 1 := by omega
      set p : ℕ := (j - 1).natAbs - 1
      have hvec_prev : cvec2 (ua (j - 1)) (ub (j - 1)) =
          (c₁ * ((lamR ^ p : ℝ) : ℂ)) • eR := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, cvec2_zero, Pi.smul_apply, smul_eq_mul,
            ua, hp1, ↓reduceIte, p]; ring
        · simp only [Fin.mk_one, Fin.isValue, cvec2_one, Pi.smul_apply, smul_eq_mul,
            ub, hp1, ↓reduceIte, p]; ring
      have hvec_curr : cvec2 (ua j) (ub j) =
          (c₁ * ((lamR ^ (p + 1) : ℝ) : ℂ)) • eR := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, cvec2_zero, Pi.smul_apply, smul_eq_mul,
            ua, hp2, ↓reduceIte, habs, p]; ring
        · simp only [Fin.mk_one, Fin.isValue, cvec2_one, Pi.smul_apply, smul_eq_mul,
            ub, hp2, ↓reduceIte, habs, p]; ring
      have hstep : transferMatrix1DR γR ω *ᵥ cvec2 (ua (j - 1)) (ub (j - 1)) =
          cvec2 (ua j) (ub j) := by
        rw [hvec_prev, hvec_curr, Matrix.mulVec_smul, heigR, smul_smul]
        congr 1; push_cast [pow_succ]; ring
      have hiff := (hrecR (cvec2 (ua (j - 1)) (ub (j - 1))) (cvec2 (ua j) (ub j))).mpr hstep
      simp only [cvec2_zero, cvec2_one] at hiff; push_cast; exact hiff
    · have h1p : (0 : ℤ) < 1 := by omega
      have hm1n : (-1 : ℤ) < 0 := by omega
      have hm1not : ¬((0 : ℤ) < -1) := by omega
      simpa [ua, ub, h1p, hm1n, hm1not] using hiface
  have hnt : ∃ j : ℤ, j ≠ 0 ∧ ∃ t : ℝ, Ua j t ≠ 0 ∨ Ub j t ≠ 0 := by
    have h1p : (0 : ℤ) < 1 := by omega
    have hm1n : (-1 : ℤ) < 0 := by omega
    have hm1not : ¬((0 : ℤ) < -1) := by omega
    rcases hnontriv with hR | hL
    · refine ⟨1, by omega, 0, ?_⟩
      have hcomp : (c₁ • eR) 0 ≠ 0 ∨ (c₁ • eR) 1 ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hR
        ext i; fin_cases i <;> simp [hcon.1, hcon.2]
      rcases hcomp with h0 | h1
      · left
        have hval : Ua 1 0 = (c₁ • eR) 0 *
            Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * (0 : ℝ) : ℝ) : ℂ)) := by
          simp only [Ua, h1p, ↓reduceIte, Int.natAbs_one, Nat.sub_self, pow_zero,
            Complex.ofReal_one, mul_one, Pi.smul_apply, smul_eq_mul, eR]
          push_cast; rfl
        rw [hval]
        exact mul_ne_zero h0 (Complex.exp_ne_zero _)
      · right
        have hval : Ub 1 0 = (c₁ • eR) 1 *
            Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * (0 : ℝ) : ℝ) : ℂ)) := by
          simp only [Ub, h1p, ↓reduceIte, Int.natAbs_one, Nat.sub_self, pow_zero,
            Complex.ofReal_one, mul_one, Pi.smul_apply, smul_eq_mul, eR]
          push_cast; rfl
        rw [hval]
        exact mul_ne_zero h1 (Complex.exp_ne_zero _)
    · refine ⟨-1, by omega, 0, ?_⟩
      have hcomp : (c₂ • eL) 0 ≠ 0 ∨ (c₂ • eL) 1 ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hL
        ext i; fin_cases i <;> simp [hcon.1, hcon.2]
      rcases hcomp with h0 | h1
      · left
        have hval : Ua (-1) 0 = (c₂ • eL) 0 *
            Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * (0 : ℝ) : ℝ) : ℂ)) := by
          simp only [Ua, hm1not, ↓reduceIte, hm1n, Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one,
            Nat.sub_self, pow_zero, Complex.ofReal_one, mul_one, Pi.smul_apply, smul_eq_mul, eL]
          push_cast; rfl
        rw [hval]
        exact mul_ne_zero h0 (Complex.exp_ne_zero _)
      · right
        have hval : Ub (-1) 0 = (c₂ • eL) 1 *
            Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * (0 : ℝ) : ℝ) : ℂ)) := by
          simp only [Ub, hm1not, ↓reduceIte, hm1n, Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one,
            Nat.sub_self, pow_zero, Complex.ofReal_one, mul_one, Pi.smul_apply, smul_eq_mul, eL]
          push_cast; rfl
        rw [hval]
        exact mul_ne_zero h1 (Complex.exp_ne_zero _)
  rw [isEdgeMode1D_def]
  refine ⟨hsol, hnt, fun t ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hcongr : ∀ᶠ j : ℕ in Filter.atTop,
        ‖Ua j t‖ = ‖(c₁ * eR 0) * ((lamR ^ (j - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t : ℝ) : ℂ))‖ := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun j hj ↦ ?_⟩
      have hjz : (0 : ℤ) < (j : ℤ) := by omega
      dsimp [Ua]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjz))]
      simp [eR, lamR, mul_assoc]
    exact (geom_decay_tendsto_zero (c₁ * eR 0) lamR hlamR_abs t (ω * Real.sqrt (k / m))).congr'
      (Filter.EventuallyEq.symm hcongr)
  · have hcongr : ∀ᶠ j : ℕ in Filter.atTop,
        ‖Ub j t‖ = ‖(c₁ * eR 1) * ((lamR ^ (j - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t : ℝ) : ℂ))‖ := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun j hj ↦ ?_⟩
      have hjz : (0 : ℤ) < (j : ℤ) := by omega
      dsimp [Ub]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjz))]
      simp [eR, lamR, mul_assoc]
    exact (geom_decay_tendsto_zero (c₁ * eR 1) lamR hlamR_abs t (ω * Real.sqrt (k / m))).congr'
      (Filter.EventuallyEq.symm hcongr)
  · have hcongr : ∀ᶠ j : ℕ in Filter.atTop,
        ‖Ua (-(j : ℤ)) t‖ = ‖(c₂ * eL 0) * ((lamL ^ (j - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t : ℝ) : ℂ))‖ := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun j hj ↦ ?_⟩
      have hjneg : -(j : ℤ) < 0 := by omega
      have hjnot : ¬((0 : ℤ) < -(j : ℤ)) := by omega
      dsimp [Ua]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjnot h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjneg))]
      simp [Int.natAbs_neg, eL, lamL, mul_assoc]
    exact (geom_decay_tendsto_zero (c₂ * eL 0) lamL hlamL_abs t (ω * Real.sqrt (k / m))).congr'
      (Filter.EventuallyEq.symm hcongr)
  · have hcongr : ∀ᶠ j : ℕ in Filter.atTop,
        ‖Ub (-(j : ℤ)) t‖ = ‖(c₂ * eL 1) * ((lamL ^ (j - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t : ℝ) : ℂ))‖ := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun j hj ↦ ?_⟩
      have hjneg : -(j : ℤ) < 0 := by omega
      have hjnot : ¬((0 : ℤ) < -(j : ℤ)) := by omega
      dsimp [Ub]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjnot h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjneg))]
      simp [Int.natAbs_neg, eL, lamL, mul_assoc]
    exact (geom_decay_tendsto_zero (c₂ * eL 1) lamL hlamL_abs t (ω * Real.sqrt (k / m))).congr'
      (Filter.EventuallyEq.symm hcongr)

/-- Existence of 1D topological interface edge modes when `γL * γR < 0` (`paper.tex:294-300`,
Theorem `one_d_main_thm`): the two half-chains have distinct Zak phases (`0` vs `π`) and admit a
nontrivial decaying time-harmonic solution at a frequency `ω ∈ commonBandGap1D γL γR` (`ω = √2`
for `γL < 0 < γR`, and a non-`√2` frequency `ω = √(2 - Ω)` obtained via the intermediate value
theorem for `γL > 0 > γR`). -/
theorem one_d_main_thm (m k γL γR : ℝ)
    (hm : 0 < m) (hk : 0 < k)
    (hγL : γL ∈ Set.Ioo (-1 : ℝ) 1) (hγR : γR ∈ Set.Ioo (-1 : ℝ) 1)
    (hsign : γL * γR < 0) :
    zakPhase (blochEigvec1DPlus γL) ≠ zakPhase (blochEigvec1DPlus γR) ∧
    ∃ ω : ℝ, 0 < ω ∧ ω ∈ commonBandGap1D γL γR ∧
      ∃ ua ub : ℤ → ℂ,
        let Ua : ℤ → ℝ → ℂ := fun j t ↦ ua j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
        let Ub : ℤ → ℝ → ℂ := fun j t ↦ ub j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
        IsEdgeMode1D m k γL γR Ua Ub := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases mul_neg_iff.mp hsign with ⟨hγL_pos, hγR_neg⟩ | ⟨hγL_neg, hγR_pos⟩
  · refine ⟨?_, ?_⟩
    · rw [(zakPhase_pos_eq_zero hγL_pos).1, (zakPhase_neg_eq_pi hγR_neg).1]; exact hpi.symm
    · obtain ⟨Ω, hΩ0, hΩb, hΩeq⟩ := exists_Omega_pos_neg hγL_pos hγL.2 hγR_neg hγR.1
      set ω : ℝ := Real.sqrt (2 - Ω)
      have habs_lt : |Ω| < 2 * min |γL| |γR| := by
        rw [abs_of_pos hΩ0, abs_of_pos hγL_pos, abs_of_neg hγR_neg]; exact hΩb
      obtain ⟨hωpos, hgap⟩ := omega_mem_commonBandGap1D_of_Omega hγL hγR habs_lt
      have h2mΩ : 0 < 2 - Ω := by
        have hbL : Ω < 2 * γL := lt_of_lt_of_le hΩb (by linarith [min_le_left γL (-γR)])
        linarith [hγL.2]
      have hωsq : ω ^ 2 = 2 - Ω := Real.sq_sqrt h2mΩ.le
      have hΩ_eq : 2 - ω ^ 2 = Ω := by linarith
      set lamR := transferEig1DRPlus γR ω
      set lamL := transferEig1DLPlus γL ω
      have hsL : Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γL ^ 2)) =
          Real.sqrt ((4 - Ω ^ 2) * (4 * γL ^ 2 - Ω ^ 2)) := by congr 1; rw [hωsq]; ring
      have hsR : Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2)) =
          Real.sqrt ((4 - Ω ^ 2) * (4 * γR ^ 2 - Ω ^ 2)) := by congr 1; rw [hωsq]; ring
      have hFL_id : Ω ^ 2 - (1 + γL) ^ 2 - (1 - γL ^ 2) * lamL =
          (Ω ^ 2 - 4 * γL - Real.sqrt ((4 - Ω ^ 2) * (4 * γL ^ 2 - Ω ^ 2))) / 2 := by
        dsimp [lamL]; rw [transferEig1DLPlus_def, transferEig1DRPlus_def, hsL, hωsq]
        have h1mL : 1 - γL ^ 2 ≠ 0 := by
          rw [show (1 - γL ^ 2 : ℝ) = (1 - γL) * (1 + γL) by ring]
          exact mul_ne_zero (by linarith [hγL.2]) (by linarith [hγL.1])
        field_simp; ring
      have hFR_id : Ω ^ 2 + (γR - γL) * Ω - (1 + γR) ^ 2 - (1 - γR ^ 2) * lamR =
          (Ω ^ 2 + 2 * (γR - γL) * Ω - 4 * γR -
            Real.sqrt ((4 - Ω ^ 2) * (4 * γR ^ 2 - Ω ^ 2))) / 2 := by
        dsimp [lamR]; rw [transferEig1DRPlus_def, hsR, hωsq]
        have h1mR : 1 - γR ^ 2 ≠ 0 := by
          rw [show (1 - γR ^ 2 : ℝ) = (1 - γR) * (1 + γR) by ring]
          exact mul_ne_zero (by linarith [hγR.2]) (by linarith [hγR.1])
        field_simp; ring
      have hprod_alg :
          (Ω ^ 2 - (1 + γL) ^ 2 - (1 - γL ^ 2) * lamL) *
            (Ω ^ 2 + (γR - γL) * Ω - (1 + γR) ^ 2 - (1 - γR ^ 2) * lamR) =
          (1 - γL) ^ 2 * Ω ^ 2 := by rw [hFL_id, hFR_id]; linarith
      set c₁r : ℝ := Ω ^ 2 - (1 + γL) ^ 2 - (1 - γL ^ 2) * lamL
      set c₂r : ℝ := (1 - γL) * Ω
      have h1mL_ne : 1 - γL ≠ 0 := by linarith [hγL.2]
      have hc₂r_ne : c₂r ≠ 0 := mul_ne_zero h1mL_ne hΩ0.ne'
      have hsys1 :
          (Ω ^ 2 + (γR - γL) * Ω - (1 + γR) ^ 2 - (1 - γR ^ 2) * lamR) * c₁r =
          (1 - γL) * Ω * c₂r := by
        have hrhs : (1 - γL) * Ω * c₂r = (1 - γL) ^ 2 * Ω ^ 2 := by dsimp [c₂r]; ring
        rw [hrhs, mul_comm]; exact hprod_alg
      have hsys2 :
          (Ω ^ 2 - (1 + γL) ^ 2 - (1 - γL ^ 2) * lamL) * c₂r =
          (1 - γL) * Ω * c₁r := by
        dsimp [c₁r, c₂r]
        ring
      have hiface :
          let u1 := (c₁r : ℂ) • transferVec1DR γR ω
          let um1 := (c₂r : ℂ) • transferVec1DL γL ω
          (((2 - ω ^ 2 + γR - γL : ℝ) : ℂ) * u1 0 -
              ((1 + γR : ℝ) : ℂ) * u1 1 - ((1 - γL : ℝ) : ℂ) * um1 1 = 0 ∧
           ((2 - ω ^ 2 : ℝ) : ℂ) * um1 1 -
              ((1 - γL : ℝ) : ℂ) * u1 0 - ((1 + γL : ℝ) : ℂ) * um1 0 = 0) := by
        simp only [transferVec1DR_def, transferVec1DL_def, cvec2_smul, cvec2_zero, cvec2_one]
        change
          (((2 - ω ^ 2 + γR - γL : ℝ) : ℂ) * ((c₁r : ℂ) * ((2 - ω ^ 2 : ℝ) : ℂ)) -
            ((1 + γR : ℝ) : ℂ) * ((c₁r : ℂ) * ((1 + γR + (1 - γR) * lamR : ℝ) : ℂ)) -
            ((1 - γL : ℝ) : ℂ) * ((c₂r : ℂ) * ((2 - ω ^ 2 : ℝ) : ℂ)) = 0 ∧
           ((2 - ω ^ 2 : ℝ) : ℂ) * ((c₂r : ℂ) * ((2 - ω ^ 2 : ℝ) : ℂ)) -
            ((1 - γL : ℝ) : ℂ) * ((c₁r : ℂ) * ((2 - ω ^ 2 : ℝ) : ℂ)) -
            ((1 + γL : ℝ) : ℂ) * ((c₂r : ℂ) * ((1 + γL + (1 - γL) * lamL : ℝ) : ℂ)) = 0)
        rw [hΩ_eq]
        push_cast
        constructor
        · have hid :
              (Ω + γR - γL) * (c₁r * Ω) - (1 + γR) * (c₁r * (1 + γR + (1 - γR) * lamR)) -
                (1 - γL) * (c₂r * Ω) =
              (Ω ^ 2 + (γR - γL) * Ω - (1 + γR) ^ 2 - (1 - γR ^ 2) * lamR) * c₁r -
                (1 - γL) * Ω * c₂r := by
            ring
          have hr : (Ω + γR - γL) * (c₁r * Ω) - (1 + γR) * (c₁r * (1 + γR + (1 - γR) * lamR)) -
              (1 - γL) * (c₂r * Ω) = 0 := by
            rw [hid, hsys1, sub_self]
          exact_mod_cast hr
        · have hid :
              Ω * (c₂r * Ω) - (1 - γL) * (c₁r * Ω) -
                (1 + γL) * (c₂r * (1 + γL + (1 - γL) * lamL)) =
              Ω * ((Ω ^ 2 - (1 + γL) ^ 2 - (1 - γL ^ 2) * lamL) * c₂r -
                (1 - γL) * Ω * c₁r) := by
            ring
          have hr : Ω * (c₂r * Ω) - (1 - γL) * (c₁r * Ω) -
              (1 + γL) * (c₂r * (1 + γL + (1 - γL) * lamL)) = 0 := by
            rw [hid, hsys2, sub_self, mul_zero]
          exact_mod_cast hr
      have hnontriv : (c₁r : ℂ) • transferVec1DR γR ω ≠ 0 ∨
          (c₂r : ℂ) • transferVec1DL γL ω ≠ 0 := by
        right
        intro hzero
        have h1 := congrArg (fun v : Fin 2 → ℂ ↦ v 1) hzero
        simp only [transferVec1DL_def, cvec2_smul, cvec2_one, Pi.zero_apply] at h1
        rw [hΩ_eq] at h1
        have hprod0 : c₂r * Ω = 0 := by exact_mod_cast h1
        rcases mul_eq_zero.mp hprod0 with hc2 | hΩz
        · exact hc₂r_ne hc2
        · exact hΩ0.ne' hΩz
      have hγL_mem : γL ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := ⟨hγL, hγL_pos.ne'⟩
      have hγR_mem : γR ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := ⟨hγR, hγR_neg.ne⟩
      refine ⟨ω, hωpos, hgap, _, _,
        edgeMode_of_eig hm hk hγL_mem hγR_mem hgap (c₁r : ℂ) (c₂r : ℂ) hiface hnontriv⟩
  · refine ⟨?_, ?_⟩
    · rw [(zakPhase_neg_eq_pi hγL_neg).1, (zakPhase_pos_eq_zero hγR_pos).1]
      exact hpi
    · have hγL_mem : γL ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := ⟨hγL, hγL_neg.ne⟩
      have hγR_mem : γR ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := ⟨hγR, hγR_pos.ne'⟩
      obtain ⟨hgap, _, _⟩ := commonBandGap1D_nonempty hγL_mem hγR_mem
      set ω : ℝ := Real.sqrt 2
      have hgap_inter : ω ∈ bandGap1D γR ∧ ω ∈ bandGap1D γL := by
        simpa [commonBandGap1D_def] using hgap
      have hωpos : 0 < ω := Real.sqrt_pos.mpr (by norm_num)
      have hωsq : ω ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hdiscR : Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2)) = 4 * γR := by
        rw [hωsq]
        have hv : 2 * (2 - 4) * ((2 - 2) ^ 2 - 4 * γR ^ 2) = (4 * γR) ^ 2 := by ring
        rw [hv, Real.sqrt_sq (by linarith)]
      have hdiscL : Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γL ^ 2)) = -4 * γL := by
        rw [hωsq]
        have hv : 2 * (2 - 4) * ((2 - 2) ^ 2 - 4 * γL ^ 2) = (-4 * γL) ^ 2 := by ring
        rw [hv, Real.sqrt_sq (by linarith)]
      have hlamR_eq : transferEig1DRPlus γR ω = -(1 - γR) / (1 + γR) := by
        rw [transferEig1DRPlus_def, hdiscR, hωsq]
        have h1m2 : 1 - γR ^ 2 ≠ 0 := by
          rw [show (1 - γR ^ 2 : ℝ) = (1 - γR) * (1 + γR) by ring]
          exact mul_ne_zero (by linarith [hγR.2]) (by linarith [hγR.1])
        have h1p : 1 + γR ≠ 0 := by linarith [hγR.1]
        field_simp
        ring
      have hlamL_eq : transferEig1DLPlus γL ω = -(1 + γL) / (1 - γL) := by
        rw [transferEig1DLPlus_def, transferEig1DRPlus_def, hdiscL, hωsq]
        have h1m2 : 1 - γL ^ 2 ≠ 0 := by
          rw [show (1 - γL ^ 2 : ℝ) = (1 - γL) * (1 + γL) by ring]
          exact mul_ne_zero (by linarith [hγL.2]) (by linarith [hγL.1])
        have h1m : 1 - γL ≠ 0 := by linarith [hγL.2]
        field_simp
        ring
      have hlamR_abs : |transferEig1DRPlus γR ω| < 1 :=
        (transferEig1DRPlus_mem_Ioo hγR_mem hgap_inter.1).2.2.2
      have hlamL_abs : |transferEig1DLPlus γL ω| < 1 :=
        (transferEig1DLPlus_mem_Ioo hγL_mem hgap_inter.2).2.2.2
      set c₁ : ℂ := ((1 - γL : ℝ) : ℂ)
      set c₂ : ℂ := ((-(1 + γR) : ℝ) : ℂ)
      let ua : ℤ → ℂ := fun _ ↦ 0
      let ub : ℤ → ℂ := fun j ↦
        if 0 < j then c₁ * ((transferEig1DRPlus γR ω ^ (j.natAbs - 1) : ℝ) : ℂ)
        else if j < 0 then c₂ * ((transferEig1DLPlus γL ω ^ (j.natAbs - 1) : ℝ) : ℂ)
        else 0
      let Ua : ℤ → ℝ → ℂ := fun j t ↦ ua j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
      let Ub : ℤ → ℝ → ℂ := fun j t ↦ ub j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
      have hsol : IsJoint1DSolution m k γL γR Ua Ub := by
        refine (isJoint1DSolution_of_harmonic m k γL γR ω hm hk ua ub).mpr ?_
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
        · have hn1 : -j + 1 < 0 := by omega
          have hn2 : -j < 0 := by omega
          have hnot1 : ¬(0 < -j + 1) := by omega
          have hnot2 : ¬(0 < -j) := by omega
          have habs : (-j).natAbs - 1 = ((-j + 1).natAbs - 1) + 1 := by omega
          simp only [ua, ub, hnot1, ↓reduceIte, hn1, hnot2, hn2, habs, hωsq, sub_self,
            Complex.ofReal_zero, zero_mul, mul_zero]
          refine ⟨?_, ?_⟩
          · have h1mL : 1 - (γL : ℂ) ≠ 0 := by
              exact_mod_cast (show 1 - γL ≠ 0 by linarith [hγL.2])
            have hlamLc : ((transferEig1DLPlus γL ω : ℝ) : ℂ) =
                -(1 + (γL : ℂ)) / (1 - (γL : ℂ)) := by
              rw [hlamL_eq]; push_cast; rfl
            rw [pow_succ]
            push_cast
            rw [hlamLc]
            field_simp [h1mL]
            ring
          · simp
        · have hp1 : 0 < j - 1 := by omega
          have hp2 : 0 < j := by omega
          have habs : j.natAbs - 1 = ((j - 1).natAbs - 1) + 1 := by omega
          simp only [ua, ub, hp2, ↓reduceIte, hp1, habs, hωsq, sub_self,
            Complex.ofReal_zero, zero_mul, mul_zero]
          refine ⟨?_, ?_⟩
          · have h1pR : 1 + (γR : ℂ) ≠ 0 := by
              exact_mod_cast (show 1 + γR ≠ 0 by linarith [hγR.1])
            have hlamRc : ((transferEig1DRPlus γR ω : ℝ) : ℂ) =
                -(1 - (γR : ℂ)) / (1 + (γR : ℂ)) := by
              rw [hlamR_eq]; push_cast; rfl
            rw [pow_succ]
            push_cast
            rw [hlamRc]
            field_simp [h1pR]
            ring
          · simp
        · have h1p : (0 : ℤ) < 1 := by omega
          have hm1n : (-1 : ℤ) < 0 := by omega
          have hm1not : ¬((0 : ℤ) < -1) := by omega
          simp only [ua, ub, h1p, ↓reduceIte, hm1not, hm1n, hωsq, sub_self, zero_add,
            Complex.ofReal_zero, zero_mul, mul_zero]
          refine ⟨?_, ?_⟩
          · dsimp [c₁, c₂]
            push_cast
            ring
          · simp
      have hnt : ∃ j : ℤ, j ≠ 0 ∧ ∃ t : ℝ, Ua j t ≠ 0 ∨ Ub j t ≠ 0 := by
        refine ⟨1, by omega, 0, Or.inr ?_⟩
        have hc1_ne : c₁ ≠ 0 := by dsimp [c₁]; exact_mod_cast (show 1 - γL ≠ 0 by linarith [hγL.2])
        have hub1 : ub 1 = c₁ := by simp [ub]
        dsimp [Ub]; rw [hub1]; exact mul_ne_zero hc1_ne (Complex.exp_ne_zero _)
      have hed : IsEdgeMode1D m k γL γR Ua Ub := by
        rw [isEdgeMode1D_def]
        refine ⟨hsol, hnt, fun t ↦ ⟨?_, ?_, ?_, ?_⟩⟩
        · simp [Ua, ua]
        · have hcongr : ∀ᶠ j : ℕ in Filter.atTop,
              ‖Ub j t‖ = ‖c₁ * ((transferEig1DRPlus γR ω ^ (j - 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t : ℝ) : ℂ))‖ := by
            rw [Filter.eventually_atTop]; refine ⟨1, fun j hj ↦ ?_⟩
            have hjz : (0 : ℤ) < (j : ℤ) := by omega
            dsimp [Ub, ub]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjz))]; simp
          exact (geom_decay_tendsto_zero c₁ (transferEig1DRPlus γR ω) hlamR_abs t
            (ω * Real.sqrt (k / m))).congr' (Filter.EventuallyEq.symm hcongr)
        · simp [Ua, ua]
        · have hcongr : ∀ᶠ j : ℕ in Filter.atTop,
              ‖Ub (-(j : ℤ)) t‖ = ‖c₂ * ((transferEig1DLPlus γL ω ^ (j - 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((ω * Real.sqrt (k / m) * t : ℝ) : ℂ))‖ := by
            rw [Filter.eventually_atTop]; refine ⟨1, fun j hj ↦ ?_⟩
            have hjneg : -(j : ℤ) < 0 := by omega
            have hjnot : ¬((0 : ℤ) < -(j : ℤ)) := by omega
            dsimp [Ub, ub]
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjnot h)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjneg))]
            simp [Int.natAbs_neg]
          exact (geom_decay_tendsto_zero c₂ (transferEig1DLPlus γL ω) hlamL_abs t
            (ω * Real.sqrt (k / m))).congr' (Filter.EventuallyEq.symm hcongr)
      exact ⟨ω, hωpos, hgap, ua, ub, hed⟩

/-- Existence of 1D topological interface edge modes in the closed common band gap
`commonBandGap1DClosed γL γR` (`paper.tex:294-300`). -/
theorem one_d_main_thm_closed (m k γL γR : ℝ)
    (hm : 0 < m) (hk : 0 < k)
    (hγL : γL ∈ Set.Ioo (-1 : ℝ) 1) (hγR : γR ∈ Set.Ioo (-1 : ℝ) 1)
    (hsign : γL * γR < 0) :
    zakPhase (blochEigvec1DPlus γL) ≠ zakPhase (blochEigvec1DPlus γR) ∧
    ∃ ω : ℝ, 0 < ω ∧ ω ∈ commonBandGap1DClosed γL γR ∧
      ∃ ua ub : ℤ → ℂ,
        let Ua : ℤ → ℝ → ℂ := fun j t ↦ ua j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
        let Ub : ℤ → ℝ → ℂ := fun j t ↦ ub j * Complex.exp (Complex.I * (ω * Real.sqrt (k / m) * t))
        IsEdgeMode1D m k γL γR Ua Ub := by
  obtain ⟨hzak, ω, hωpos, hgap, ua, ub, hed⟩ := one_d_main_thm m k γL γR hm hk hγL hγR hsign
  rw [commonBandGap1D_def, Set.mem_inter_iff, bandGap1D_def, bandGap1D_def] at hgap
  have hgapc : ω ∈ commonBandGap1DClosed γL γR := by
    rw [commonBandGap1DClosed_def, Set.mem_inter_iff, bandGap1DClosed_def, bandGap1DClosed_def]
    exact ⟨Set.Ioo_subset_Icc_self hgap.1, Set.Ioo_subset_Icc_self hgap.2⟩
  exact ⟨hzak, ω, hωpos, hgapc, ua, ub, hed⟩

end Papers.arxiv_2312_08518
