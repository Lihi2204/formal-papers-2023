module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.PairwiseConvexHulls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Comparison with the Chen–Atamtürk–Oren Semidefinite Relaxation (`(ECSDP2)`)

This module formalizes Section 3.1 of the paper, comparing `(ECSDP1)` against `(ECSDP2)` of Chen,
Atamtürk, and Oren for continuous phase intervals in `(-π / 2, π / 2)` (standard Lean axioms).

## Main declarations (`Papers.arxiv_2305_09934.*`)

- `chenHalfAngle`, `chenHalfAngle_def`, `chenHalfAngle_zero`, `chenHalfAngle_tan`, `chenPi3`,
  `chenPi3_def`, `chenPi4`, `chenPi4_def`, `chenPi3_tan_eq`, `chenPi4_tan_eq`, `jcSet`, `jcSet_def`,
  `mem_jcSet_iff`, `mem_jcSet_iff_mem_jSet`, `chenLowerIneq`, `chenLowerIneq_def`,
  `chenLowerIneq_iff`, `chenUpperIneq`, `chenUpperIneq_def`, `chenUpperIneq_iff`, `jcRelaxedSet`,
  `jcRelaxedSet_def`, `mem_jcRelaxedSet_iff`, `jcHullDesc`, `jcHullDesc_def`, `mem_jcHullDesc_iff`,
  `chenLowerIneq_of_mem_jcSet`, `chenUpperIneq_of_mem_jcSet`, `convexHull_jcSet_eq`.
- `IsCQP4Feasible`, `isCQP4Feasible_def`, `isCQP4Feasible_iff`, `isCQP4Feasible_iff_isCQPFeasible`,
  `cqp4FeasibleSet`, `cqp4FeasibleSet_def`, `mem_cqp4FeasibleSet_iff`, `cqp4ObjValues`,
  `cqp4ObjValues_def`, `mem_cqp4ObjValues_iff`, `IsECSDP2Feasible`, `isECSDP2Feasible_def`,
  `isECSDP2Feasible_iff`, `ecsdp2FeasibleSet`, `ecsdp2FeasibleSet_def`,
  `mem_ecsdp2FeasibleSet_iff`, `ecsdp2ObjValues`, `ecsdp2ObjValues_def`, `mem_ecsdp2ObjValues_iff`,
  `isECSDP2Feasible_of_isCQP4Feasible`, `cqp4ObjValues_subset_ecsdp2ObjValues`,
  `isECSDP2Feasible_iff_exists_isECSDP1Feasible`, `ecsdp1ObjValues_eq_ecsdp2ObjValues`,
  `sInf_ecsdp1ObjValues_eq_sInf_ecsdp2ObjValues`, `chenComparison_nonempty_witness`.

## Source correspondence

Section 3.1 of `CSDR.tex` (`arXiv:2305.09934v1`, 394–521):
`\label{CQP4}` (398–405), `\label{eq3}` (418–423), `\label{eq4}` (428–429), `\label{thmchen}`
(453–458), `\label{SDPChen}` (461–470), `\label{thm6}` (Theorem 5, 473–518).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Half-angle coefficients and convex hull of `jcSet` -/

section ChenConvexHull

/-- Half-angle algebraic helper `f(t) = (√(1 + t²) - 1) / t` for `t ≠ 0`, and `0` at `t = 0`. -/
noncomputable def chenHalfAngle (t : ℝ) : ℝ :=
  if t = 0 then 0 else (Real.sqrt (1 + t ^ 2) - 1) / t

/-- Definitional equality for `chenHalfAngle`. -/
lemma chenHalfAngle_def (t : ℝ) :
    chenHalfAngle t = if t = 0 then 0 else (Real.sqrt (1 + t ^ 2) - 1) / t := by rfl

/-- Evaluation of `chenHalfAngle` at `0`. -/
@[simp] lemma chenHalfAngle_zero : chenHalfAngle 0 = 0 := by simp [chenHalfAngle_def]

/-- For `θ ∈ (-π / 2, π / 2)`, `chenHalfAngle (Real.tan θ) = Real.tan (θ / 2)`. -/
theorem chenHalfAngle_tan {θ : ℝ} (h1 : -Real.pi / 2 < θ) (h2 : θ < Real.pi / 2) :
    chenHalfAngle (Real.tan θ) = Real.tan (θ / 2) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hhc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsqrt : Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
    have hsq : 1 + Real.tan θ ^ 2 = (Real.cos θ)⁻¹ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos.ne'),
        Real.cos_sq_add_sin_sq θ, inv_pow, one_div]
    rw [hsq, Real.sqrt_sq (inv_pos.mpr hcos).le]
  by_cases hθ0 : θ = 0
  · subst hθ0; simp [chenHalfAngle_def]
  · have hsin_ne : Real.sin θ ≠ 0 := fun hs ↦ by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      have hk0 : k = 0 := by
        by_contra hne; rcases Int.lt_or_gt_of_ne hne with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith [Real.pi_pos]
      rw [hk0, Int.cast_zero, zero_mul] at hk; exact hθ0 hk.symm
    have htan_ne : Real.tan θ ≠ 0 :=
      by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin_ne hcos.ne'
    have hsd : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      calc Real.sin θ = Real.sin (θ / 2 + θ / 2) := by ring_nf
        _ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by rw [Real.sin_add]; ring
    have hcd : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq (θ / 2)
      calc Real.cos θ = Real.cos (θ / 2 + θ / 2) := by ring_nf
        _ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by rw [Real.cos_add]; ring
        _ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by linarith
    have hsh : Real.sin (θ / 2) ≠ 0 := fun hs ↦ by
      rw [hs, mul_zero, zero_mul] at hsd; exact hsin_ne hsd
    rw [chenHalfAngle_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (htan_ne h)),
      hsqrt, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    calc ((Real.cos θ)⁻¹ - 1) / (Real.sin θ / Real.cos θ)
        = (1 - Real.cos θ) / Real.sin θ := by field_simp [hcos.ne', hsin_ne]
      _ = (2 * Real.sin (θ / 2) ^ 2) / (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by
          rw [hcd, hsd]; ring_nf
      _ = Real.sin (θ / 2) / Real.cos (θ / 2) := by field_simp [hsh, hhc.ne']

/-- Coefficient `π³_{ij}` in the Chen–Atamtürk–Oren linear cuts. -/
noncomputable def chenPi3 (li ui lj uj Lij Uij : ℝ) : ℝ :=
  (li + ui) * (lj + uj) *
    ((1 - chenHalfAngle Lij * chenHalfAngle Uij) / (1 + chenHalfAngle Lij * chenHalfAngle Uij))

/-- Definitional equality for `chenPi3`. -/
lemma chenPi3_def (li ui lj uj Lij Uij : ℝ) : chenPi3 li ui lj uj Lij Uij = (li + ui) * (lj + uj) *
    ((1 - chenHalfAngle Lij * chenHalfAngle Uij) /
      (1 + chenHalfAngle Lij * chenHalfAngle Uij)) := by rfl

/-- Coefficient `π⁴_{ij}` in the Chen–Atamtürk–Oren linear cuts. -/
noncomputable def chenPi4 (li ui lj uj Lij Uij : ℝ) : ℝ :=
  (li + ui) * (lj + uj) *
    ((chenHalfAngle Lij + chenHalfAngle Uij) / (1 + chenHalfAngle Lij * chenHalfAngle Uij))

/-- Definitional equality for `chenPi4`. -/
lemma chenPi4_def (li ui lj uj Lij Uij : ℝ) : chenPi4 li ui lj uj Lij Uij = (li + ui) * (lj + uj) *
    ((chenHalfAngle Lij + chenHalfAngle Uij) /
      (1 + chenHalfAngle Lij * chenHalfAngle Uij)) := by rfl

private lemma half_cos_pos_of_Ioo {θ₁ θ₂ : ℝ} (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂)
    (h2 : θ₂ < Real.pi / 2) :
    0 < Real.cos (θ₁ / 2) ∧ 0 < Real.cos (θ₂ / 2) ∧ 0 < Real.cos (θ₂ / 2 - θ₁ / 2) :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
   Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
   Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

private lemma tan_half_denom_ne_zero {θ₁ θ₂ : ℝ} (hc1 : 0 < Real.cos (θ₁ / 2))
    (hc2 : 0 < Real.cos (θ₂ / 2)) (hchw : 0 < Real.cos (θ₂ / 2 - θ₁ / 2)) :
    1 + Real.sin (θ₁ / 2) / Real.cos (θ₁ / 2) * (Real.sin (θ₂ / 2) / Real.cos (θ₂ / 2)) ≠ 0 := by
  have hid : 1 + Real.sin (θ₁ / 2) / Real.cos (θ₁ / 2) * (Real.sin (θ₂ / 2) / Real.cos (θ₂ / 2)) =
      (Real.cos (θ₂ / 2) * Real.cos (θ₁ / 2) + Real.sin (θ₂ / 2) * Real.sin (θ₁ / 2)) /
        (Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2)) := by field_simp [hc1.ne', hc2.ne']
  rw [Real.cos_sub] at hchw; rw [hid]; exact div_ne_zero hchw.ne' (mul_pos hc1 hc2).ne'

/-- Trigonometric identity identifying `chenPi3` at `(Real.tan θ₁, Real.tan θ₂)` with the
interval midpoint cosine divided by `intervalCosHalfWidth θ₁ θ₂`. -/
theorem chenPi3_tan_eq {li ui lj uj θ₁ θ₂ : ℝ}
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) =
      (li + ui) * (lj + uj) * (intervalCosMid θ₁ θ₂ / intervalCosHalfWidth θ₁ θ₂) := by
  rw [chenPi3_def, chenHalfAngle_tan h1 (by linarith), chenHalfAngle_tan (by linarith) h2]
  obtain ⟨hc1, hc2, hchw⟩ := half_cos_pos_of_Ioo h1 h12 h2
  have hden := tan_half_denom_ne_zero hc1 hc2 hchw
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, intervalCosMid_def,
    intervalCosHalfWidth_def, show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring,
    show (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 by ring, Real.cos_add, Real.cos_sub]
  rw [Real.cos_sub] at hchw; congr 1; field_simp [hc1.ne', hc2.ne', hchw.ne', hden]

/-- Trigonometric identity identifying `chenPi4` at `(Real.tan θ₁, Real.tan θ₂)` with the
interval midpoint sine divided by `intervalCosHalfWidth θ₁ θ₂`. -/
theorem chenPi4_tan_eq {li ui lj uj θ₁ θ₂ : ℝ}
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) =
      (li + ui) * (lj + uj) * (intervalSinMid θ₁ θ₂ / intervalCosHalfWidth θ₁ θ₂) := by
  rw [chenPi4_def, chenHalfAngle_tan h1 (by linarith), chenHalfAngle_tan (by linarith) h2]
  obtain ⟨hc1, hc2, hchw⟩ := half_cos_pos_of_Ioo h1 h12 h2
  have hden := tan_half_denom_ne_zero hc1 hc2 hchw
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, intervalSinMid_def,
    intervalCosHalfWidth_def, show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring,
    show (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 by ring, Real.sin_add, Real.cos_sub]
  rw [Real.cos_sub] at hchw; congr 1; field_simp [hc1.ne', hc2.ne', hchw.ne', hden]

/-- Real 4-tuple representation `mathcal{J}_C` from Chen–Atamtürk–Oren. -/
def jcSet (li ui lj uj θ₁ θ₂ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
    Real.tan θ₁ * q.2.2.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ Real.tan θ₂ * q.2.2.1 ∧
    q.1 * q.2.1 = q.2.2.1 ^ 2 + q.2.2.2 ^ 2}

/-- Definitional equality for `jcSet`. -/
lemma jcSet_def (li ui lj uj θ₁ θ₂ : ℝ) : jcSet li ui lj uj θ₁ θ₂ =
    {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
      Real.tan θ₁ * q.2.2.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ Real.tan θ₂ * q.2.2.1 ∧
      q.1 * q.2.1 = q.2.2.1 ^ 2 + q.2.2.2 ^ 2} := by rfl

/-- Membership characterization for `jcSet`. -/
@[simp, grind =] lemma mem_jcSet_iff {li ui lj uj θ₁ θ₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ} :
    q ∈ jcSet li ui lj uj θ₁ θ₂ ↔ li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧
      q.2.1 ≤ uj ^ 2 ∧ Real.tan θ₁ * q.2.2.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ Real.tan θ₂ * q.2.2.1 ∧
      q.1 * q.2.1 = q.2.2.1 ^ 2 + q.2.2.2 ^ 2 := by rfl

private lemma wedge_iff_phaseMem_Icc {θ₁ θ₂ wij tij : ℝ}
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    Real.tan θ₁ * wij ≤ tij ∧ tij ≤ Real.tan θ₂ * wij ↔
      phaseMem ((wij : ℂ) + (tij : ℂ) * Complex.I) (Set.Icc θ₁ θ₂) := by
  let z : ℂ := (wij : ℂ) + (tij : ℂ) * Complex.I
  have hz_re : z.re = wij := by simp [z]
  have hz_im : z.im = tij := by simp [z]
  have htan_lt := Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h12
  constructor
  · rintro ⟨hw1, hw2⟩
    have hwij0 : 0 ≤ wij := nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr htan_lt)
    rcases hwij0.eq_or_lt with hwij_eq | hwij_pos
    · have htij0 : tij = 0 :=
        le_antisymm (by simpa [← hwij_eq] using hw2) (by simpa [← hwij_eq] using hw1)
      have hz0 : z = 0 := by simp [z, ← hwij_eq, htij0]
      change phaseMem z (Set.Icc θ₁ θ₂); rw [hz0]; exact phaseMem_zero _
    · have hz_ne : z ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp only [hz_re, Complex.zero_re] at this; linarith
      change phaseMem z (Set.Icc θ₁ θ₂); rw [phaseMem_of_ne_zero hz_ne, argMem_iff]; refine ⟨0, ?_⟩
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hz_re ▸ hwij_pos)))
      have htan_bounds : Real.tan θ₁ ≤ Real.tan z.arg ∧ Real.tan z.arg ≤ Real.tan θ₂ := by
        rw [Complex.tan_arg, hz_im, hz_re]
        exact ⟨(le_div_iff₀ hwij_pos).mpr (by linarith), (div_le_iff₀ hwij_pos).mpr hw2⟩
      rw [← Real.arctan_tan (by linarith) (by linarith : θ₁ < Real.pi / 2),
        ← Real.arctan_tan (by linarith) h2, ← Real.arctan_tan (by linarith) harg.2]
      exact ⟨Real.arctan_mono htan_bounds.1, Real.arctan_mono htan_bounds.2⟩
  · intro hph; by_cases hz0 : z = 0
    · have hwij0 : wij = 0 := by simpa [hz_re] using congrArg Complex.re hz0
      have htij0 : tij = 0 := by simpa [hz_im] using congrArg Complex.im hz0
      simp [hwij0, htij0]
    · obtain ⟨θ, hθ, hz_eq⟩ :=
        (phaseMem_iff_exists_polar (⟨θ₁, le_rfl, h12.le⟩ : (Set.Icc θ₁ θ₂).Nonempty)).mp hph
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hwij_eq : wij = ‖z‖ * Real.cos θ := by
        simpa [hz_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hz_eq
      have htij_eq : tij = ‖z‖ * Real.sin θ := by
        simpa [hz_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hz_eq
      have hwij_pos : 0 < wij := hwij_eq ▸ mul_pos hnorm_pos hcos_pos
      have hdiv : tij / wij = Real.tan θ := by
        rw [htij_eq, hwij_eq, Real.tan_eq_sin_div_cos]; field_simp [hnorm_pos.ne', hcos_pos.ne']
      have htan_le1 := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1
      have htan_le2 := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ hθ.2
      rw [← hdiv] at htan_le1 htan_le2
      exact ⟨(le_div_iff₀ hwij_pos).mp htan_le1, (div_le_iff₀ hwij_pos).mp htan_le2⟩

private lemma norm_sq_ofReal_add_ofReal_mul_I (wij tij : ℝ) :
    ‖(wij : ℂ) + (tij : ℂ) * Complex.I‖ ^ 2 = wij ^ 2 + tij ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

/-- Equivalence between `jcSet li ui lj uj θ₁ θ₂` and `jSet li ui lj uj (Set.Icc θ₁ θ₂)` when
`-π/2 < θ₁ < θ₂ < π/2`. -/
theorem mem_jcSet_iff_mem_jSet {li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ}
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    (wii, wjj, wij, tij) ∈ jcSet li ui lj uj θ₁ θ₂ ↔
      (wii, wjj, (wij : ℂ) + (tij : ℂ) * Complex.I) ∈ jSet li ui lj uj (Set.Icc θ₁ θ₂) := by
  rw [mem_jcSet_iff, mem_jSet_iff]; dsimp only
  rw [norm_sq_ofReal_add_ofReal_mul_I, ← wedge_iff_phaseMem_Icc h1 h12 h2]; tauto

/-- Lower Chen–Atamtürk–Oren linear valid inequality on `(wii, wjj, wij, tij)`. -/
noncomputable def chenLowerIneq (li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ) : Prop :=
  (lj ^ 2 + lj * uj) * wii + (li ^ 2 + li * ui) * wjj + li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤
    chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * wij +
      chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * tij

/-- Definitional equality for `chenLowerIneq`. -/
lemma chenLowerIneq_def (li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ) :
    chenLowerIneq li ui lj uj θ₁ θ₂ wii wjj wij tij = ((lj ^ 2 + lj * uj) * wii +
      (li ^ 2 + li * ui) * wjj + li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤
        chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * wij +
          chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * tij) := by rfl

/-- Characterization of `chenLowerIneq`. -/
@[simp, grind =] lemma chenLowerIneq_iff {li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ} :
    chenLowerIneq li ui lj uj θ₁ θ₂ wii wjj wij tij ↔ (lj ^ 2 + lj * uj) * wii +
      (li ^ 2 + li * ui) * wjj + li * lj * ui * uj - li ^ 2 * lj ^ 2 ≤
        chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * wij +
          chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * tij := by rw [chenLowerIneq_def]

/-- Upper Chen–Atamtürk–Oren linear valid inequality on `(wii, wjj, wij, tij)`. -/
noncomputable def chenUpperIneq (li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ) : Prop :=
  (uj ^ 2 + lj * uj) * wii + (ui ^ 2 + li * ui) * wjj + li * lj * ui * uj - ui ^ 2 * uj ^ 2 ≤
    chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * wij +
      chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * tij

/-- Definitional equality for `chenUpperIneq`. -/
lemma chenUpperIneq_def (li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ) :
    chenUpperIneq li ui lj uj θ₁ θ₂ wii wjj wij tij = ((uj ^ 2 + lj * uj) * wii +
      (ui ^ 2 + li * ui) * wjj + li * lj * ui * uj - ui ^ 2 * uj ^ 2 ≤
        chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * wij +
          chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * tij) := by rfl

/-- Characterization of `chenUpperIneq`. -/
@[simp, grind =] lemma chenUpperIneq_iff {li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ} :
    chenUpperIneq li ui lj uj θ₁ θ₂ wii wjj wij tij ↔ (uj ^ 2 + lj * uj) * wii +
      (ui ^ 2 + li * ui) * wjj + li * lj * ui * uj - ui ^ 2 * uj ^ 2 ≤
        chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * wij +
          chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * tij := by rw [chenUpperIneq_def]

/-- Second-order cone relaxation of `jcSet li ui lj uj θ₁ θ₂`. -/
noncomputable def jcRelaxedSet (li ui lj uj θ₁ θ₂ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
    Real.tan θ₁ * q.2.2.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ Real.tan θ₂ * q.2.2.1 ∧
    q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ≤ q.1 * q.2.1}

/-- Definitional equality for `jcRelaxedSet`. -/
lemma jcRelaxedSet_def (li ui lj uj θ₁ θ₂ : ℝ) : jcRelaxedSet li ui lj uj θ₁ θ₂ =
    {q | li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ uj ^ 2 ∧
      Real.tan θ₁ * q.2.2.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ Real.tan θ₂ * q.2.2.1 ∧
      q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ≤ q.1 * q.2.1} := by rfl

/-- Membership characterization for `jcRelaxedSet`. -/
@[simp, grind =] lemma mem_jcRelaxedSet_iff {li ui lj uj θ₁ θ₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ} :
    q ∈ jcRelaxedSet li ui lj uj θ₁ θ₂ ↔ li ^ 2 ≤ q.1 ∧ q.1 ≤ ui ^ 2 ∧ lj ^ 2 ≤ q.2.1 ∧
      q.2.1 ≤ uj ^ 2 ∧ Real.tan θ₁ * q.2.2.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ Real.tan θ₂ * q.2.2.1 ∧
      q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ≤ q.1 * q.2.1 := by rfl

/-- Convex-hull description of `jcSet` combining `jcRelaxedSet` with `chenLowerIneq` and
`chenUpperIneq`. -/
noncomputable def jcHullDesc (li ui lj uj θ₁ θ₂ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q ∈ jcRelaxedSet li ui lj uj θ₁ θ₂ |
    chenLowerIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      chenUpperIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- Definitional equality for `jcHullDesc`. -/
lemma jcHullDesc_def (li ui lj uj θ₁ θ₂ : ℝ) : jcHullDesc li ui lj uj θ₁ θ₂ =
    {q ∈ jcRelaxedSet li ui lj uj θ₁ θ₂ |
      chenLowerIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        chenUpperIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2} := by rfl

/-- Membership characterization for `jcHullDesc`. -/
@[simp, grind =] lemma mem_jcHullDesc_iff {li ui lj uj θ₁ θ₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ} :
    q ∈ jcHullDesc li ui lj uj θ₁ θ₂ ↔ q ∈ jcRelaxedSet li ui lj uj θ₁ θ₂ ∧
      chenLowerIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      chenUpperIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 := by rfl

private lemma chenPi3_add_chenPi4_eq {li ui lj uj θ₁ θ₂ wij tij : ℝ}
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    chenPi3 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * wij +
        chenPi4 li ui lj uj (Real.tan θ₁) (Real.tan θ₂) * tij = (li + ui) * (lj + uj) *
      ((intervalCosMid θ₁ θ₂ * wij + intervalSinMid θ₁ θ₂ * tij) /
        intervalCosHalfWidth θ₁ θ₂) := by
  rw [chenPi3_tan_eq h1 h12 h2, chenPi4_tan_eq h1 h12 h2]; ring

private def jcProjLinearEquiv : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℂ) where
  toFun q := (q.1, q.2.1, (q.2.2.1 : ℂ) + (q.2.2.2 : ℂ) * Complex.I)
  invFun p := (p.1, p.2.1, p.2.2.re, p.2.2.im)
  map_add' _ _ := by refine Prod.ext rfl (Prod.ext rfl ?_); apply Complex.ext <;> simp
  map_smul' _ _ := by refine Prod.ext rfl (Prod.ext rfl ?_); apply Complex.ext <;> simp
  left_inv _ := by refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (by simp)))
  right_inv _ := by refine Prod.ext rfl (Prod.ext rfl ?_); apply Complex.ext <;> simp

private lemma jcProjLinearEquiv_image_jcSet {li ui lj uj θ₁ θ₂ : ℝ}
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    jcProjLinearEquiv '' jcSet li ui lj uj θ₁ θ₂ = jSet li ui lj uj (Set.Icc θ₁ θ₂) := by
  ext ⟨wii, wjj, z⟩; constructor
  · rintro ⟨⟨a, b, c, d⟩, hq, heq⟩; rw [← heq]; exact (mem_jcSet_iff_mem_jSet h1 h12 h2).mp hq
  · intro hz; refine ⟨(wii, wjj, z.re, z.im), ?_, ?_⟩
    · rw [mem_jcSet_iff_mem_jSet h1 h12 h2]; simpa [Complex.re_add_im] using hz
    · change (wii, wjj, (z.re : ℂ) + (z.im : ℂ) * Complex.I) = (wii, wjj, z)
      rw [Complex.re_add_im]

private lemma norm_le_proj_of_wedge {θ₁ θ₂ wij tij : ℝ}
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2)
    (hw1 : Real.tan θ₁ * wij ≤ tij) (hw2 : tij ≤ Real.tan θ₂ * wij) :
    ‖(wij : ℂ) + (tij : ℂ) * Complex.I‖ ≤
      (intervalCosMid θ₁ θ₂ * wij + intervalSinMid θ₁ θ₂ * tij) /
        intervalCosHalfWidth θ₁ θ₂ := by
  let z : ℂ := (wij : ℂ) + (tij : ℂ) * Complex.I
  have hchw : 0 < intervalCosHalfWidth θ₁ θ₂ := by
    rw [intervalCosHalfWidth_def]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hph := (wedge_iff_phaseMem_Icc h1 h12 h2).mp ⟨hw1, hw2⟩
  have hmem_g : z ∈ gSet (Set.Icc θ₁ θ₂) ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with hz0 | hz_pos
    · have hz_eq : z = 0 := norm_eq_zero.mp hz0.symm
      change z ∈ gSet (Set.Icc θ₁ θ₂) ‖z‖; rw [hz_eq, norm_zero, gSet_zero]; exact rfl
    · rw [mem_gSet_of_pos hz_pos]
      exact ⟨rfl, (phaseMem_of_ne_zero (norm_pos_iff.mp hz_pos)).mp hph⟩
  have hmem_hull : z ∈ gHullIntervalDesc θ₁ θ₂ ‖z‖ := by
    rw [← convexHull_gSet_Icc h12.le (by linarith) (norm_nonneg z)]
    exact subset_convexHull ℝ _ hmem_g
  rw [mem_gHullIntervalDesc_iff] at hmem_hull
  have hre : z.re = wij := by simp [z]
  have him : z.im = tij := by simp [z]
  rw [hre, him] at hmem_hull; exact (le_div_iff₀ hchw).mpr (by linarith [hmem_hull.1])

private lemma mem_jcHullDesc_iff_exists_rij {li ui lj uj θ₁ θ₂ wii wjj wij tij : ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    (wii, wjj, wij, tij) ∈ jcHullDesc li ui lj uj θ₁ θ₂ ↔
      ∃ rij : ℝ, (wii, wjj, rij) ∈ convexHull ℝ (hSet li ui lj uj) ∧
        (wij : ℂ) + (tij : ℂ) * Complex.I ∈ convexHull ℝ (gSet (Set.Icc θ₁ θ₂) rij) := by
  have hchw : 0 < intervalCosHalfWidth θ₁ θ₂ := by
    rw [intervalCosHalfWidth_def]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hre : ((wij : ℂ) + (tij : ℂ) * Complex.I).re = wij := by simp
  have him : ((wij : ℂ) + (tij : ℂ) * Complex.I).im = tij := by simp
  rw [convexHull_hSet_eq hli hui hlj huj]; constructor
  · rintro ⟨hrel, hlow, hup⟩
    rw [mem_jcRelaxedSet_iff] at hrel; rcases hrel with ⟨h1b, h2b, h3b, h4b, hw1, hw2, hsq⟩
    rw [chenLowerIneq_iff, chenPi3_add_chenPi4_eq h1 h12 h2] at hlow
    rw [chenUpperIneq_iff, chenPi3_add_chenPi4_eq h1 h12 h2] at hup
    let P := (intervalCosMid θ₁ θ₂ * wij + intervalSinMid θ₁ θ₂ * tij) /
      intervalCosHalfWidth θ₁ θ₂
    let rij := min (Real.sqrt (wii * wjj)) P
    have hz_norm : ‖(wij : ℂ) + (tij : ℂ) * Complex.I‖ ≤ rij := le_min
      (Real.le_sqrt_of_sq_le ((norm_sq_ofReal_add_ofReal_mul_I wij tij).symm ▸ hsq))
      (norm_le_proj_of_wedge h1 h12 h2 hw1 hw2)
    have hrij_nonneg : 0 ≤ rij := (norm_nonneg _).trans hz_norm
    have hrij_sq : rij ^ 2 ≤ wii * wjj := calc
      rij ^ 2 ≤ (Real.sqrt (wii * wjj)) ^ 2 :=
        (sq_le_sq₀ hrij_nonneg (Real.sqrt_nonneg _)).mpr (min_le_left _ _)
      _ = wii * wjj :=
        Real.sq_sqrt (mul_nonneg ((sq_nonneg li).trans h1b) ((sq_nonneg lj).trans h3b))
    have hsqrt_mem : (wii, wjj, Real.sqrt (wii * wjj)) ∈ hSet li ui lj uj :=
      mem_hSet_iff.mpr ⟨h1b, h2b, h3b, h4b, Real.sqrt_nonneg _,
        Real.sq_sqrt (mul_nonneg ((sq_nonneg li).trans h1b) ((sq_nonneg lj).trans h3b))⟩
    have hm_low : mccormickLowerIneq li ui lj uj wii wjj rij := by
      by_cases hP : P ≤ Real.sqrt (wii * wjj)
      · rw [mccormickLowerIneq_iff, show rij = P from min_eq_right hP]; exact hlow
      · rw [show rij = Real.sqrt (wii * wjj) from min_eq_left (not_le.mp hP).le]
        exact mccormickLowerIneq_of_mem_hSet hli hui hlj huj hsqrt_mem
    have hm_up : mccormickUpperIneq li ui lj uj wii wjj rij := by
      by_cases hP : P ≤ Real.sqrt (wii * wjj)
      · rw [mccormickUpperIneq_iff, show rij = P from min_eq_right hP]; exact hup
      · rw [show rij = Real.sqrt (wii * wjj) from min_eq_left (not_le.mp hP).le]
        exact mccormickUpperIneq_of_mem_hSet hli hui hlj huj hsqrt_mem
    refine ⟨rij, mem_hHullDesc_iff.mpr ⟨h1b, h2b, h3b, h4b, hrij_sq, hm_low, hm_up⟩, ?_⟩
    rw [convexHull_gSet_Icc h12.le (by linarith) hrij_nonneg, mem_gHullIntervalDesc_iff, hre, him]
    exact ⟨((le_div_iff₀ hchw).mp (min_le_right _ _)).trans_eq' (mul_comm _ _), hz_norm⟩
  · rintro ⟨rij, hH, hG⟩
    have hrij_nonneg := nonneg_of_mem_hHullDesc hli hui hlj huj hH
    rw [mem_hHullDesc_iff, mccormickLowerIneq_iff, mccormickUpperIneq_iff] at hH
    rcases hH with ⟨h1b, h2b, h3b, h4b, hrij_sq, hm_low, hm_up⟩
    have hG' := hG
    rw [convexHull_gSet_Icc h12.le (by linarith) hrij_nonneg, mem_gHullIntervalDesc_iff,
      hre, him] at hG'
    rcases hG' with ⟨hg_lin, hg_norm⟩
    have hsq_le : wij ^ 2 + tij ^ 2 ≤ wii * wjj := by
      have hns := norm_sq_ofReal_add_ofReal_mul_I wij tij
      have h1_sq := (sq_le_sq₀ (norm_nonneg _) hrij_nonneg).mpr hg_norm; linarith
    have h_wedge : Real.tan θ₁ * wij ≤ tij ∧ tij ≤ Real.tan θ₂ * wij := by
      have hconv_wedge :
          Convex ℝ {z : ℂ | Real.tan θ₁ * z.re ≤ z.im ∧ z.im ≤ Real.tan θ₂ * z.re} := by
        intro x hx y hy a b ha hb _
        simp only [Set.mem_ofPred_eq, Complex.real_smul, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero] at hx hy ⊢
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hsub : gSet (Set.Icc θ₁ θ₂) rij ⊆
          {z : ℂ | Real.tan θ₁ * z.re ≤ z.im ∧ z.im ≤ Real.tan θ₂ * z.re} := by
        intro z hz; have hph : phaseMem z (Set.Icc θ₁ θ₂) := by
          rcases hrij_nonneg.eq_or_lt with rfl | hrpos
          · rw [gSet_zero, Set.mem_singleton_iff] at hz; rw [hz]; exact phaseMem_zero _
          · rw [mem_gSet_of_pos hrpos] at hz; exact (phaseMem_def z _).mpr (Or.inr hz.2)
        exact (wedge_iff_phaseMem_Icc h1 h12 h2).mpr ((Complex.re_add_im z).symm ▸ hph)
      simpa [hre, him] using convexHull_min hsub hconv_wedge hG
    let P := (intervalCosMid θ₁ θ₂ * wij + intervalSinMid θ₁ θ₂ * tij) /
      intervalCosHalfWidth θ₁ θ₂
    have hmul_le : (li + ui) * (lj + uj) * rij ≤ (li + ui) * (lj + uj) * P :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hchw).mpr (by linarith [hg_lin]))
        (mul_nonneg (by linarith) (by linarith))
    refine ⟨mem_jcRelaxedSet_iff.mpr ⟨h1b, h2b, h3b, h4b, h_wedge.1, h_wedge.2, hsq_le⟩, ?_, ?_⟩
    · rw [chenLowerIneq_iff, chenPi3_add_chenPi4_eq h1 h12 h2]; exact hm_low.trans hmul_le
    · rw [chenUpperIneq_iff, chenPi3_add_chenPi4_eq h1 h12 h2]; exact hm_up.trans hmul_le

private lemma mem_jcHullDesc_of_mem_jcSet {li ui lj uj θ₁ θ₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2)
    (hq : q ∈ jcSet li ui lj uj θ₁ θ₂) : q ∈ jcHullDesc li ui lj uj θ₁ θ₂ := by
  have hmem_j : (q.1, q.2.1, (q.2.2.1 : ℂ) + (q.2.2.2 : ℂ) * Complex.I) ∈
      convexHull ℝ (jSet li ui lj uj (Set.Icc θ₁ θ₂)) :=
    subset_convexHull ℝ _ ((mem_jcSet_iff_mem_jSet h1 h12 h2).mp hq)
  rw [convexHull_jSet_eq] at hmem_j
  exact (mem_jcHullDesc_iff_exists_rij hli hui hlj huj h1 h12 h2).mpr hmem_j

/-- Validity of `chenLowerIneq` on `jcSet` under nonnegative modulus bounds and phase bounds
`-π/2 < θ₁ < θ₂ < π/2`. -/
theorem chenLowerIneq_of_mem_jcSet {li ui lj uj θ₁ θ₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2)
    (hq : q ∈ jcSet li ui lj uj θ₁ θ₂) :
    chenLowerIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (mem_jcHullDesc_of_mem_jcSet hli hui hlj huj h1 h12 h2 hq).2.1

/-- Validity of `chenUpperIneq` on `jcSet` under nonnegative modulus bounds and phase bounds
`-π/2 < θ₁ < θ₂ < π/2`. -/
theorem chenUpperIneq_of_mem_jcSet {li ui lj uj θ₁ θ₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2)
    (hq : q ∈ jcSet li ui lj uj θ₁ θ₂) :
    chenUpperIneq li ui lj uj θ₁ θ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (mem_jcHullDesc_of_mem_jcSet hli hui hlj huj h1 h12 h2 hq).2.2

/-- Exact convex hull characterization of `jcSet` when `0 ≤ li ≤ ui`, `0 ≤ lj ≤ uj`, and
`-π/2 < θ₁ < θ₂ < π/2`. -/
theorem convexHull_jcSet_eq {li ui lj uj θ₁ θ₂ : ℝ}
    (hli : 0 ≤ li) (hui : li ≤ ui) (hlj : 0 ≤ lj) (huj : lj ≤ uj)
    (h1 : -Real.pi / 2 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < Real.pi / 2) :
    convexHull ℝ (jcSet li ui lj uj θ₁ θ₂) = jcHullDesc li ui lj uj θ₁ θ₂ := by
  ext ⟨wii, wjj, wij, tij⟩
  have himg_iff : (wii, wjj, wij, tij) ∈ convexHull ℝ (jcSet li ui lj uj θ₁ θ₂) ↔
      jcProjLinearEquiv (wii, wjj, wij, tij) ∈
        jcProjLinearEquiv '' convexHull ℝ (jcSet li ui lj uj θ₁ θ₂) :=
    jcProjLinearEquiv.injective.mem_set_image.symm
  have hlin_img : jcProjLinearEquiv '' convexHull ℝ (jcSet li ui lj uj θ₁ θ₂) =
      convexHull ℝ (jSet li ui lj uj (Set.Icc θ₁ θ₂)) := by
    change jcProjLinearEquiv.toLinearMap '' convexHull ℝ (jcSet li ui lj uj θ₁ θ₂) = _
    rw [LinearMap.image_convexHull, LinearEquiv.coe_toLinearMap,
      jcProjLinearEquiv_image_jcSet h1 h12 h2]
  rw [himg_iff, hlin_img, convexHull_jSet_eq]
  exact (mem_jcHullDesc_iff_exists_rij hli hui hlj huj h1 h12 h2).symm

end ChenConvexHull

/-! ### Interval formulation `(CQP4)` and equivalence of `(ECSDP1)` and `(ECSDP2)` -/

section ChenRelaxationEquiv

/-- Feasibility predicate for the continuous phase-interval problem `(CQP4)`. -/
def IsCQP4Feasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ)
    (x : Fin n → ℂ) : Prop :=
  (∀ k, quadForm (Q k) x ≤ b k) ∧ (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧
    (∀ p ∈ E, phaseMem (x p.1 * star (x p.2)) (Set.Icc (θ₁ p.1 p.2) (θ₂ p.1 p.2)))

/-- Definitional equality for `IsCQP4Feasible`. -/
lemma isCQP4Feasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) (x : Fin n → ℂ) :
    IsCQP4Feasible Q b l u E θ₁ θ₂ x = ((∀ k, quadForm (Q k) x ≤ b k) ∧
      (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧
      (∀ p ∈ E, phaseMem (x p.1 * star (x p.2)) (Set.Icc (θ₁ p.1 p.2) (θ₂ p.1 p.2)))) := by rfl

/-- Characterization of `IsCQP4Feasible`. -/
@[simp, grind =] lemma isCQP4Feasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    {x : Fin n → ℂ} : IsCQP4Feasible Q b l u E θ₁ θ₂ x ↔ (∀ k, quadForm (Q k) x ≤ b k) ∧
      (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧ (∀ p ∈ E, phaseMem (x p.1 * star (x p.2))
        (Set.Icc (θ₁ p.1 p.2) (θ₂ p.1 p.2))) := by rw [isCQP4Feasible_def]

/-- `(CQP4)` is the specialization of `(CQP)` with phase sets `Set.Icc (θ₁ i j) (θ₂ i j)`. -/
theorem isCQP4Feasible_iff_isCQPFeasible {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    {x : Fin n → ℂ} : IsCQP4Feasible Q b l u E θ₁ θ₂ x ↔
      IsCQPFeasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) x := by
  rw [isCQP4Feasible_iff, isCQPFeasible_iff]

/-- Feasible set of `(CQP4)`. -/
def cqp4FeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) : Set (Fin n → ℂ) :=
  {x | IsCQP4Feasible Q b l u E θ₁ θ₂ x}

/-- Definitional equality for `cqp4FeasibleSet`. -/
lemma cqp4FeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    cqp4FeasibleSet Q b l u E θ₁ θ₂ = {x | IsCQP4Feasible Q b l u E θ₁ θ₂ x} := by rfl

/-- Membership characterization for `cqp4FeasibleSet`. -/
@[simp, grind =] lemma mem_cqp4FeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    {x : Fin n → ℂ} : x ∈ cqp4FeasibleSet Q b l u E θ₁ θ₂ ↔ IsCQP4Feasible Q b l u E θ₁ θ₂ x := by
  rw [cqp4FeasibleSet_def, Set.mem_ofPred_eq]

/-- Set of objective values of `(CQP4)` with objective matrix `Q₀`. -/
noncomputable def cqp4ObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) : Set ℝ :=
  quadForm Q₀ '' cqp4FeasibleSet Q b l u E θ₁ θ₂

/-- Definitional equality for `cqp4ObjValues`. -/
lemma cqp4ObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    cqp4ObjValues Q₀ Q b l u E θ₁ θ₂ = quadForm Q₀ '' cqp4FeasibleSet Q b l u E θ₁ θ₂ := by rfl

/-- Membership characterization for `cqp4ObjValues`. -/
@[simp, grind =] lemma mem_cqp4ObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ} {v : ℝ} :
    v ∈ cqp4ObjValues Q₀ Q b l u E θ₁ θ₂ ↔
      ∃ x ∈ cqp4FeasibleSet Q b l u E θ₁ θ₂, quadForm Q₀ x = v := by rw [cqp4ObjValues_def]; rfl

/-- Feasibility predicate for the Chen–Atamtürk–Oren semidefinite relaxation `(ECSDP2)`. -/
def IsECSDP2Feasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧ (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    (∀ p ∈ E, chenLowerIneq (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2)
      (X p.1 p.1).re (X p.2 p.2).re (X p.1 p.2).re (X p.1 p.2).im ∧
      chenUpperIneq (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2)
      (X p.1 p.1).re (X p.2 p.2).re (X p.1 p.2).re (X p.1 p.2).im) ∧
    (∀ p ∈ E, Real.tan (θ₁ p.1 p.2) * (X p.1 p.2).re ≤ (X p.1 p.2).im ∧
      (X p.1 p.2).im ≤ Real.tan (θ₂ p.1 p.2) * (X p.1 p.2).re) ∧ X.PosSemidef

/-- Definitional equality for `IsECSDP2Feasible`. -/
lemma isECSDP2Feasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    IsECSDP2Feasible Q b l u E θ₁ θ₂ X = ((∀ k, frobInner (Q k) X ≤ b k) ∧
      (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
      (∀ p ∈ E, chenLowerIneq (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2)
        (X p.1 p.1).re (X p.2 p.2).re (X p.1 p.2).re (X p.1 p.2).im ∧
        chenUpperIneq (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2)
        (X p.1 p.1).re (X p.2 p.2).re (X p.1 p.2).re (X p.1 p.2).im) ∧
      (∀ p ∈ E, Real.tan (θ₁ p.1 p.2) * (X p.1 p.2).re ≤ (X p.1 p.2).im ∧
        (X p.1 p.2).im ≤ Real.tan (θ₂ p.1 p.2) * (X p.1 p.2).re) ∧ X.PosSemidef) := by rfl

/-- Characterization of `IsECSDP2Feasible`. -/
@[simp, grind =] lemma isECSDP2Feasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    IsECSDP2Feasible Q b l u E θ₁ θ₂ X ↔ (∀ k, frobInner (Q k) X ≤ b k) ∧
      (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
      (∀ p ∈ E, chenLowerIneq (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2)
        (X p.1 p.1).re (X p.2 p.2).re (X p.1 p.2).re (X p.1 p.2).im ∧
        chenUpperIneq (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2)
        (X p.1 p.1).re (X p.2 p.2).re (X p.1 p.2).re (X p.1 p.2).im) ∧
      (∀ p ∈ E, Real.tan (θ₁ p.1 p.2) * (X p.1 p.2).re ≤ (X p.1 p.2).im ∧
        (X p.1 p.2).im ≤ Real.tan (θ₂ p.1 p.2) * (X p.1 p.2).re) ∧ X.PosSemidef := by
  rw [isECSDP2Feasible_def]

/-- Feasible set of `(ECSDP2)`. -/
def ecsdp2FeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ) := {X | IsECSDP2Feasible Q b l u E θ₁ θ₂ X}

/-- Definitional equality for `ecsdp2FeasibleSet`. -/
lemma ecsdp2FeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    ecsdp2FeasibleSet Q b l u E θ₁ θ₂ = {X | IsECSDP2Feasible Q b l u E θ₁ θ₂ X} := by rfl

/-- Membership characterization for `ecsdp2FeasibleSet`. -/
@[simp, grind =] lemma mem_ecsdp2FeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ ecsdp2FeasibleSet Q b l u E θ₁ θ₂ ↔ IsECSDP2Feasible Q b l u E θ₁ θ₂ X := by
  rw [ecsdp2FeasibleSet_def, Set.mem_ofPred_eq]

/-- Set of objective values of `(ECSDP2)` with objective matrix `Q₀`. -/
noncomputable def ecsdp2ObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) : Set ℝ :=
  frobInner Q₀ '' ecsdp2FeasibleSet Q b l u E θ₁ θ₂

/-- Definitional equality for `ecsdp2ObjValues`. -/
lemma ecsdp2ObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    ecsdp2ObjValues Q₀ Q b l u E θ₁ θ₂ = frobInner Q₀ '' ecsdp2FeasibleSet Q b l u E θ₁ θ₂ := by
  rfl

/-- Membership characterization for `ecsdp2ObjValues`. -/
@[simp, grind =] lemma mem_ecsdp2ObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ} {v : ℝ} :
    v ∈ ecsdp2ObjValues Q₀ Q b l u E θ₁ θ₂ ↔
      ∃ X ∈ ecsdp2FeasibleSet Q b l u E θ₁ θ₂, frobInner Q₀ X = v := by
  rw [ecsdp2ObjValues_def]; rfl

/-- Every feasible vector `x` of `(CQP4)` lifts to a feasible matrix `x xᴴ` for `(ECSDP2)`
whenever `Q k` are Hermitian, `0 ≤ l i ≤ u i`, and `-π / 2 < θ₁ p.1 p.2 < θ₂ p.1 p.2 < π / 2`
for all `p ∈ E`. -/
theorem isECSDP2Feasible_of_isCQP4Feasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ} {x : Fin n → ℂ}
    (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hθ : ∀ p ∈ E, -Real.pi / 2 < θ₁ p.1 p.2 ∧ θ₁ p.1 p.2 < θ₂ p.1 p.2 ∧
      θ₂ p.1 p.2 < Real.pi / 2)
    (hx : IsCQP4Feasible Q b l u E θ₁ θ₂ x) :
    IsECSDP2Feasible Q b l u E θ₁ θ₂ (Matrix.vecMulVec x (star x)) := by
  rw [isCQP4Feasible_iff] at hx; let X := Matrix.vecMulVec x (star x)
  have hdiag : ∀ i, l i ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ u i ^ 2 := fun i ↦ by
    rw [re_vecMulVec_star_diag]
    exact ⟨(sq_le_sq₀ (hl i).1 (norm_nonneg _)).mpr (hx.2.1 i).1,
      (sq_le_sq₀ (norm_nonneg _) ((hl i).1.trans (hl i).2)).mpr (hx.2.1 i).2⟩
  have hjc : ∀ p ∈ E, ((X p.1 p.1).re, (X p.2 p.2).re, (X p.1 p.2).re, (X p.1 p.2).im) ∈
      jcSet (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2) := by
    intro p hp; obtain ⟨h1, h12, h2⟩ := hθ p hp
    have hx_eq : ((X p.1 p.2).re : ℂ) + ((X p.1 p.2).im : ℂ) * Complex.I =
        x p.1 * star (x p.2) := by rw [Complex.re_add_im]; simp [X, Matrix.vecMulVec_apply]
    have hwedge := (wedge_iff_phaseMem_Icc h1 h12 h2).mpr (hx_eq ▸ hx.2.2 p hp)
    have hprod : (X p.1 p.1).re * (X p.2 p.2).re = (X p.1 p.2).re ^ 2 + (X p.1 p.2).im ^ 2 := by
      rw [re_vecMulVec_star_diag, re_vecMulVec_star_diag,
        ← norm_sq_ofReal_add_ofReal_mul_I (X p.1 p.2).re (X p.1 p.2).im, Complex.re_add_im]
      simp [X, Matrix.vecMulVec_apply, mul_pow]
    exact mem_jcSet_iff.mpr ⟨(hdiag p.1).1, (hdiag p.1).2, (hdiag p.2).1, (hdiag p.2).2,
      hwedge.1, hwedge.2, hprod⟩
  refine isECSDP2Feasible_iff.mpr ⟨fun k ↦ ?_, hdiag, fun p hp ↦ ?_, fun p hp ↦ ?_,
    posSemidef_vecMulVec_star x⟩
  · rw [frobInner_vecMulVec_star (hQ k) x]; exact hx.1 k
  · obtain ⟨h1, h12, h2⟩ := hθ p hp
    exact ⟨chenLowerIneq_of_mem_jcSet (hl p.1).1 (hl p.1).2 (hl p.2).1 (hl p.2).2
        h1 h12 h2 (hjc p hp),
      chenUpperIneq_of_mem_jcSet (hl p.1).1 (hl p.1).2 (hl p.2).1 (hl p.2).2
        h1 h12 h2 (hjc p hp)⟩
  · exact ⟨(hjc p hp).2.2.2.2.1, (hjc p hp).2.2.2.2.2.1⟩

/-- Under Hermitian objective and constraint matrices and the `(ECSDP2)` interval hypotheses, the
objective values of `(CQP4)` are contained in those of `(ECSDP2)`. -/
theorem cqp4ObjValues_subset_ecsdp2ObjValues {n m : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    (hQ₀ : Q₀.IsHermitian) (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hθ : ∀ p ∈ E, -Real.pi / 2 < θ₁ p.1 p.2 ∧ θ₁ p.1 p.2 < θ₂ p.1 p.2 ∧
      θ₂ p.1 p.2 < Real.pi / 2) :
    cqp4ObjValues Q₀ Q b l u E θ₁ θ₂ ⊆ ecsdp2ObjValues Q₀ Q b l u E θ₁ θ₂ := by
  rintro v ⟨x, hx, rfl⟩; rw [mem_cqp4FeasibleSet_iff] at hx
  exact ⟨Matrix.vecMulVec x (star x),
    mem_ecsdp2FeasibleSet_iff.mpr (isECSDP2Feasible_of_isCQP4Feasible hQ hl hθ hx),
    frobInner_vecMulVec_star hQ₀ x⟩

/-- Equivalence between feasibility of `X` for `(ECSDP2)` and existence of `R` making `(X, R)`
feasible for `(ECSDP1)` with continuous interval angle sets `Set.Icc (θ₁ i j) (θ₂ i j)`, under
`0 ≤ l i ≤ u i`, edge orientation `p.1 < p.2` on `E`, and
`-π/2 < θ₁ p.1 p.2 < θ₂ p.1 p.2 < π/2`. -/
theorem isECSDP2Feasible_iff_exists_isECSDP1Feasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (hE : ∀ p ∈ E, p.1 < p.2)
    (hθ : ∀ p ∈ E, -Real.pi / 2 < θ₁ p.1 p.2 ∧ θ₁ p.1 p.2 < θ₂ p.1 p.2 ∧
      θ₂ p.1 p.2 < Real.pi / 2) :
    IsECSDP2Feasible Q b l u E θ₁ θ₂ X ↔
      ∃ R : Matrix (Fin n) (Fin n) ℝ,
        IsECSDP1Feasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) X R := by
  classical
  constructor
  · intro hX; rw [isECSDP2Feasible_iff] at hX; rcases hX with ⟨hquad, hdiag, hcuts, hwedge, hpsd⟩
    have hR_pair : ∀ p ∈ E, ∃ r : ℝ,
        ((X p.1 p.1).re, (X p.2 p.2).re, r) ∈ convexHull ℝ (hSet (l p.1) (u p.1) (l p.2) (u p.2)) ∧
          X p.1 p.2 ∈ convexHull ℝ (gSet (Set.Icc (θ₁ p.1 p.2) (θ₂ p.1 p.2)) r) := by
      intro p hp; obtain ⟨h1, h12, h2⟩ := hθ p hp
      have hsq : (X p.1 p.2).re ^ 2 + (X p.1 p.2).im ^ 2 ≤ (X p.1 p.1).re * (X p.2 p.2).re := by
        have hminor := norm_sq_apply_le_re_diag_mul_of_posSemidef hpsd p.1 p.2
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hminor; exact hminor
      have hdesc : ((X p.1 p.1).re, (X p.2 p.2).re, (X p.1 p.2).re, (X p.1 p.2).im) ∈
          jcHullDesc (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2) := by
        rw [mem_jcHullDesc_iff, mem_jcRelaxedSet_iff]
        exact ⟨⟨(hdiag p.1).1, (hdiag p.1).2, (hdiag p.2).1, (hdiag p.2).2,
          (hwedge p hp).1, (hwedge p hp).2, hsq⟩, (hcuts p hp).1, (hcuts p hp).2⟩
      obtain ⟨r, hrH, hrG⟩ := (mem_jcHullDesc_iff_exists_rij (hl p.1).1 (hl p.1).2
        (hl p.2).1 (hl p.2).2 h1 h12 h2).mp hdesc
      exact ⟨r, hrH, by simpa [Complex.re_add_im] using hrG⟩
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if i = j then (X i i).re
      else if hmem : (i, j) ∈ E then Classical.choose (hR_pair (i, j) hmem) else 0
    refine ⟨R, isECSDP1Feasible_iff.mpr ⟨hquad, ?_, ?_, ?_, hpsd⟩⟩
    · intro i; simp [R, (hdiag i).1, (hdiag i).2]
    · intro p hp
      have hRij : R p.1 p.2 = Classical.choose (hR_pair p hp) := by simp [R, (hE p hp).ne, hp]
      rw [hRij]; exact (Classical.choose_spec (hR_pair p hp)).2
    · intro p hp
      have hR1 : R p.1 p.1 = (X p.1 p.1).re := by simp [R]
      have hR2 : R p.2 p.2 = (X p.2 p.2).re := by simp [R]
      have hRij : R p.1 p.2 = Classical.choose (hR_pair p hp) := by simp [R, (hE p hp).ne, hp]
      rw [hR1, hR2, hRij]; exact (Classical.choose_spec (hR_pair p hp)).1
  · rintro ⟨R, hXR⟩
    have hdesc_mem : ∀ p ∈ E,
        ((X p.1 p.1).re, (X p.2 p.2).re, (X p.1 p.2).re, (X p.1 p.2).im) ∈
          jcHullDesc (l p.1) (u p.1) (l p.2) (u p.2) (θ₁ p.1 p.2) (θ₂ p.1 p.2) := by
      intro p hp; obtain ⟨h1, h12, h2⟩ := hθ p hp
      have hjp := mem_convexHull_jSet_of_isECSDP1Feasible hXR hp; rw [convexHull_jSet_eq] at hjp
      exact (mem_jcHullDesc_iff_exists_rij (hl p.1).1 (hl p.1).2 (hl p.2).1 (hl p.2).2
        h1 h12 h2).mpr (by simpa [Complex.re_add_im] using hjp)
    rw [isECSDP1Feasible_iff] at hXR; rcases hXR with ⟨hquad, hdiag, _, _, hpsd⟩
    rw [isECSDP2Feasible_iff]
    refine ⟨hquad, fun i ↦ ?_, fun p hp ↦ (hdesc_mem p hp).2, fun p hp ↦ ?_, hpsd⟩
    · obtain ⟨hli, heq, hui⟩ := hdiag i; exact ⟨heq ▸ hli, hui⟩
    · have hd := (mem_jcHullDesc_iff.mp (hdesc_mem p hp)).1
      rw [mem_jcRelaxedSet_iff] at hd; exact ⟨hd.2.2.2.2.1, hd.2.2.2.2.2.1⟩

/-- Equality of objective-value sets between `(ECSDP1)` and `(ECSDP2)` for interval phase sets
in `(-π/2, π/2)`. -/
theorem ecsdp1ObjValues_eq_ecsdp2ObjValues {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (hE : ∀ p ∈ E, p.1 < p.2)
    (hθ : ∀ p ∈ E, -Real.pi / 2 < θ₁ p.1 p.2 ∧ θ₁ p.1 p.2 < θ₂ p.1 p.2 ∧
      θ₂ p.1 p.2 < Real.pi / 2) :
    ecsdp1ObjValues Q₀ Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) =
      ecsdp2ObjValues Q₀ Q b l u E θ₁ θ₂ := by
  ext v; rw [mem_ecsdp1ObjValues_iff, mem_ecsdp2ObjValues_iff]; constructor
  · rintro ⟨⟨X, R⟩, hXR, rfl⟩
    exact ⟨X, mem_ecsdp2FeasibleSet_iff.mpr ((isECSDP2Feasible_iff_exists_isECSDP1Feasible
      hl hE hθ).mpr ⟨R, mem_ecsdp1FeasibleSet_iff.mp hXR⟩), rfl⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨R, hXR⟩ := (isECSDP2Feasible_iff_exists_isECSDP1Feasible hl hE hθ).mp
      (mem_ecsdp2FeasibleSet_iff.mp hX)
    exact ⟨(X, R), mem_ecsdp1FeasibleSet_iff.mpr hXR, rfl⟩

/-- Equality of optimal values (`sInf`) between `(ECSDP1)` and `(ECSDP2)` for interval phase sets
in `(-π/2, π/2)`. -/
theorem sInf_ecsdp1ObjValues_eq_sInf_ecsdp2ObjValues {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (hE : ∀ p ∈ E, p.1 < p.2)
    (hθ : ∀ p ∈ E, -Real.pi / 2 < θ₁ p.1 p.2 ∧ θ₁ p.1 p.2 < θ₂ p.1 p.2 ∧
      θ₂ p.1 p.2 < Real.pi / 2) :
    sInf (ecsdp1ObjValues Q₀ Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j))) =
      sInf (ecsdp2ObjValues Q₀ Q b l u E θ₁ θ₂) := by
  rw [ecsdp1ObjValues_eq_ecsdp2ObjValues Q₀ hl hE hθ]

end ChenRelaxationEquiv

/-! ### Non-degenerate `n = 3` joint-satisfiability witness -/

section NonVacuityWitness

private noncomputable def witnessComplexVec3 : Fin 3 → ℂ :=
  ![(1 : ℂ), (1 : ℂ) + (1 / 2 : ℂ) * Complex.I, (2 : ℂ) + (1 / 2 : ℂ) * Complex.I]

private lemma witnessPhase_pairs :
    phaseMem (witnessComplexVec3 0 * star (witnessComplexVec3 1))
        (Set.Icc (-Real.pi / 4) (Real.pi / 4)) ∧
      phaseMem (witnessComplexVec3 1 * star (witnessComplexVec3 2))
        (Set.Icc (-Real.pi / 4) (Real.pi / 4)) := by
  have htan1 : Real.tan (-Real.pi / 4) = -1 := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.tan_neg, Real.tan_pi_div_four]
  have h01 : witnessComplexVec3 0 * star (witnessComplexVec3 1) =
      ((1 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [witnessComplexVec3]; norm_num
  have h12 : witnessComplexVec3 1 * star (witnessComplexVec3 2) =
      ((9 / 4 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [witnessComplexVec3] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h01, ← wedge_iff_phaseMem_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), htan1, Real.tan_pi_div_four]; norm_num
  · rw [h12, ← wedge_iff_phaseMem_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), htan1, Real.tan_pi_div_four]; norm_num

/-- Non-degenerate `n = 3` joint-satisfiability witness for Section 3.1: there exist non-diagonal
complex Hermitian matrices, nontrivial bounds `0 ≤ l i < u i`, non-empty edge set `E` with
`p.1 < p.2`, interval angles in `(-π/2, π/2)`, and a rank-one non-diagonal complex PSD matrix `X`
simultaneously satisfying all hypotheses of `isECSDP2Feasible_iff_exists_isECSDP1Feasible` and
being feasible for `(CQP4)`, `(ECSDP2)`, and `(ECSDP1)`. -/
theorem chenComparison_nonempty_witness :
    let l : Fin 3 → ℝ := ![1 / 2, 1, 1]
    let u : Fin 3 → ℝ := ![2, 2, 3]
    let E : Set (Fin 3 × Fin 3) := {(0, 1), (1, 2)}
    let θ₁ : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ -Real.pi / 4
    let θ₂ : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ Real.pi / 4
    let Q₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      if i = j then 2 else if (i.val + 1 = j.val) then Complex.I else
      if (j.val + 1 = i.val) then -Complex.I else 0
    let Q : Fin 1 → Matrix (Fin 3) (Fin 3) ℂ := ![1]
    let b : Fin 1 → ℝ := ![10]
    let X : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.vecMulVec (![(1 : ℂ), 1 + (1 / 2) * Complex.I, 2 + (1 / 2) * Complex.I])
        (star ![(1 : ℂ), 1 + (1 / 2) * Complex.I, 2 + (1 / 2) * Complex.I])
    (∀ i, 0 ≤ l i ∧ l i ≤ u i) ∧ (∀ p ∈ E, p.1 < p.2) ∧
      (∀ p ∈ E, -Real.pi / 2 < θ₁ p.1 p.2 ∧ θ₁ p.1 p.2 < θ₂ p.1 p.2 ∧
        θ₂ p.1 p.2 < Real.pi / 2) ∧ IsECSDP2Feasible Q b l u E θ₁ θ₂ X ∧
      (∃ R : Matrix (Fin 3) (Fin 3) ℝ,
        IsECSDP1Feasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) X R) ∧
      X 0 1 ≠ 0 ∧ (X 0 1).im ≠ 0 ∧ Q₀.IsHermitian := by
  intro l u E θ₁ θ₂ Q₀ Q b X
  have hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hE : ∀ p ∈ E, p.1 < p.2 := by rintro p (rfl | rfl) <;> decide
  have hθ : ∀ p ∈ E, -Real.pi / 2 < θ₁ p.1 p.2 ∧ θ₁ p.1 p.2 < θ₂ p.1 p.2 ∧
      θ₂ p.1 p.2 < Real.pi / 2 := fun p _ ↦
    ⟨by change -Real.pi / 2 < -Real.pi / 4; linarith [Real.pi_pos],
      by change -Real.pi / 4 < Real.pi / 4; linarith [Real.pi_pos],
      by change Real.pi / 4 < Real.pi / 2; linarith [Real.pi_pos]⟩
  have hns0 : ‖witnessComplexVec3 0‖ ^ 2 = 1 := by simp [witnessComplexVec3]
  have hns1 : ‖witnessComplexVec3 1‖ ^ 2 = 5 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [witnessComplexVec3]; norm_num
  have hns2 : ‖witnessComplexVec3 2‖ ^ 2 = 17 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [witnessComplexVec3]; norm_num
  have hcqp4 : IsCQP4Feasible Q b l u E θ₁ θ₂ witnessComplexVec3 := by
    rw [isCQP4Feasible_iff]; refine ⟨fun k ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases k; change quadForm (Q 0) witnessComplexVec3 ≤ b 0; rw [quadForm_def]
      have hm (j : Fin 3) : ((starRingEnd ℂ) (witnessComplexVec3 j) * witnessComplexVec3 j).re =
          ‖witnessComplexVec3 j‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hdot : (star witnessComplexVec3 ⬝ᵥ (Q 0 *ᵥ witnessComplexVec3)).re =
          ‖witnessComplexVec3 0‖ ^ 2 + ‖witnessComplexVec3 1‖ ^ 2 +
            ‖witnessComplexVec3 2‖ ^ 2 := by
        simp only [Q, Matrix.cons_val_zero, Matrix.one_mulVec, dotProduct, Pi.star_apply,
          Fin.sum_univ_three, Complex.add_re, Complex.star_def, hm 0, hm 1, hm 2]
      rw [hdot, hns0, hns1, hns2]; norm_num [b]
    · fin_cases i
      · change l 0 ≤ ‖witnessComplexVec3 0‖ ∧ ‖witnessComplexVec3 0‖ ≤ u 0
        rw [show ‖witnessComplexVec3 0‖ = 1 by nlinarith [norm_nonneg (witnessComplexVec3 0)]]
        norm_num [l, u]
      · exact ⟨by simpa [l] using (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith),
          by simpa [u] using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)⟩
      · exact ⟨by simpa [l] using (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith),
          by simpa [u] using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)⟩
    · rintro p (rfl | rfl); exacts [witnessPhase_pairs.1, witnessPhase_pairs.2]
  have hQ : ∀ k, (Q k).IsHermitian := fun k ↦ by fin_cases k; exact Matrix.isHermitian_one
  let R₀ := Matrix.vecMulVec (fun i ↦ ‖witnessComplexVec3 i‖) (fun i ↦ ‖witnessComplexVec3 i‖)
  have hX_eq : X = Matrix.vecMulVec witnessComplexVec3 (star witnessComplexVec3) := rfl
  have hECSDP1 : IsECSDP1Feasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) X R₀ := by
    rw [hX_eq]
    exact isECSDP1Feasible_of_isCQP3Feasible (isCQP3Feasible_of_isCQPFeasible hQ
      (fun i ↦ (hl i).1) (isCQP4Feasible_iff_isCQPFeasible.mp hcqp4))
  have hECSDP2 : IsECSDP2Feasible Q b l u E θ₁ θ₂ X := by
    rw [hX_eq]; exact isECSDP2Feasible_of_isCQP4Feasible hQ hl hθ hcqp4
  have hX01_eq : X 0 1 = (1 : ℂ) + (-1 / 2 : ℂ) * Complex.I := by
    rw [hX_eq, Matrix.vecMulVec_apply, Pi.star_apply]; apply Complex.ext
    · simp [witnessComplexVec3]
    · simp [witnessComplexVec3]; ring
  have hX01_ne : X 0 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; rw [hX01_eq] at this; simp at this
  have hQ0 : Q₀.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q₀]
  exact ⟨hl, hE, hθ, hECSDP2, ⟨R₀, hECSDP1⟩, hX01_ne, by rw [hX01_eq]; simp, hQ0⟩

end NonVacuityWitness

end Papers.arxiv_2305_09934
