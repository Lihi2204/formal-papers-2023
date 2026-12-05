module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06836.SpinHalfAlternating

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Non-Hermiticity Criterion for Spin-1/2 State Distinguishability

This module formalizes the second half of Subsection 3.4 of Shun Umekawa, Jaeha Lee, and
Naomichi Hatano, *Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities
for finite-state quantum systems* (`arXiv:2309.06836v1`), under standard Lean axioms.

## Main declarations

- **Distributional injectivity and diagonal QJSD distinguishability (Lemma 3.2)**:
  `qjsd_eq_iff`, `qjpd_eq_iff_trace_mul_eq`, `qjpd_rhoZPlus`, `qjpd_rhoZMinus`,
  `isStateDistinguishable_qjpd_iff_qjsd_diag_ne`,
  `isStateDistinguishable_qjpd_iff_rhoZPlus_ne_rhoZMinus`.
- **`SU(2)` matrix identities (Lemma 3.3)**: `su2_diag_and_offDiag`,
  `su2_star_offDiag_eq_neg`, `su2_diag_eq_iff_im_eq_zero`.
- **Sign-flip parity (Lemma 3.4) and non-Hermiticity criterion (Proposition 3.4)**:
  `HasSpinHalfParity`, `hasSpinHalfParity_iff`, `hasSpinHalfParity_iff_entries`,
  `hasSpinHalfParity_mul`, `hasSpinHalfParity_unitaryExp_spinHalf_zero`,
  `hasSpinHalfParity_unitaryExp_spinHalf_one`, `hasSpinHalfParity_spinHalfHashedOpT1`–`T4`,
  `hasSpinHalfParity_kirkwoodDiracHashedOp2`, `hasSpinHalfParity_wignerHashedOp2`,
  `isStateDistinguishable_qjpd_iff_not_isHermitianQJSD`,
  `isStateDistinguishable_qjpd_iff_exists_not_isRealDist`, and `T1`–`T4` corollaries.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`),
Subsection 3.4 (`\label{Other Quasi-Classicalizations}`, lines 867–1039):
- Diagonal QJSD state-distinguishability criterion (`\label{z+とz-を区別できればいい}`,
  lines 872–899).
- `SU(2)` diagonal reality and off-diagonal conjugation (`\label{ユニタリ行列の性質}`, lines 900–970).
- Sign-flip parity and non-Hermiticity criterion (`\label{hahshed operator の変換性}`,
  lines 867–871 and 971–1039).

## Formalization notes

- Proposition 3.4 (`isStateDistinguishable_qjpd_iff_not_isHermitianQJSD` and
  `isStateDistinguishable_qjpd_iff_exists_not_isRealDist`) makes Subsection 3.4's standing
  assumptions explicit: `Continuous H`, `∀ p, H p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ`,
  `HasStandardMarginals2 (spinHalf 0) (spinHalf 1) H`, and `HasSpinHalfParity H`.
- The `T2`–`T4` parity and distinguishability corollaries apply to the repaired `(s, J₁)` /
  `(t, J₂)` exponent pairings from Subsection 3.4 Equations (75)–(77) (`spinHalfHashedOpT2`–`T4`).
- Lemma 3.3 (`su2_diag_eq_iff_im_eq_zero`) avoids the minor proof-prose slip `μ = ν` (for `μ = λ`)
  at lines 955 and 960.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder FourierTransform InnerProductSpace Matrix SchwartzMap Topology

/-! ### 1. Distributional Injectivity and Lemma 3.2 (lines 872–899) -/

private lemma fourierInv_lp_eq_iff_ae {n : ℕ}
    (u v : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    𝓕⁻ ((u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) =
      𝓕⁻ ((v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) ↔
      (u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] (v : EuclideanSpace ℝ (Fin n) → ℂ) := by
  constructor
  · intro h
    have hinj : (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      have hf := congrArg 𝓕 h
      simpa [FourierTransform.fourier_fourierInv_eq] using hf
    have hclm :
        MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ u =
          MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ v := by
      simpa only [MeasureTheory.Lp.toTemperedDistributionCLM_apply] using hinj
    have hsub :
        MeasureTheory.Lp.toTemperedDistributionCLM ℂ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (u - v) = 0 := by
      rw [map_sub, hclm, sub_self]
    have hker := LinearMap.mem_ker.mpr hsub
    rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
    rw [sub_eq_zero.mp hker]
  · intro hae
    rw [MeasureTheory.Lp.ext_iff.mpr hae]

/-- Two QJSD entries of an admissible hashed operator coincide if and only if the corresponding
entries of `H` agree pointwise everywhere. -/
theorem qjsd_eq_iff {n : ℕ} {m : Type*}
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (i j k l : m) :
    qjsd H i j = qjsd H k l ↔ ∀ p : EuclideanSpace ℝ (Fin n), H p i j = H p k l := by
  rw [qjsd_apply_of_admissible hH i j, qjsd_apply_of_admissible hH k l, fourierInv_lp_eq_iff_ae]
  have hcont := (isAdmissibleHashedOp_iff.mp hH).1
  have hcontL : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) i j := by
    have : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) := by fun_prop
    exact (continuous_apply j).comp ((continuous_apply i).comp this)
  have hcontR : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) k l := by
    have : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) := by fun_prop
    exact (continuous_apply l).comp ((continuous_apply k).comp this)
  constructor
  · intro hae p
    have hae' : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) i j) =ᵐ[volume]
        fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) k l :=
      (hH.memLp_rescaled i j).coeFn_toLp.symm.trans (hae.trans (hH.memLp_rescaled k l).coeFn_toLp)
    have hpt := (Continuous.ae_eq_iff_eq (μ := volume) hcontL hcontR).mp hae'
    have hval := congrFun hpt ((2 * Real.pi)⁻¹ • p)
    have hscale : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • p) = p := by
      rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
    rwa [hscale] at hval
  · intro hpt
    filter_upwards [(hH.memLp_rescaled i j).coeFn_toLp,
      (hH.memLp_rescaled k l).coeFn_toLp] with ξ h1 h2
    rw [h1, h2, hpt]

private lemma lp_coeFn_sum_ae {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (∑ a ∈ s, g a : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ =
        ∑ a ∈ s, g a ξ := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))] with ξ hξ
      rw [Finset.sum_empty, Finset.sum_empty, hξ]; rfl
  | cons a s _ ih =>
      filter_upwards [Lp.coeFn_add (g a) (∑ b ∈ s, g b), ih] with ξ hadd hih
      rw [Finset.sum_cons, Finset.sum_cons, hadd, Pi.add_apply, hih]

private lemma fourierInv_dist_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∑ a ∈ s, 𝓕⁻ (g a)) = 𝓕⁻ (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => ext φ; simp
  | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih]
      ext φ; simp [TemperedDistribution.fourierInv_apply]

/-- Two quasi-joint-probability distributions of an admissible hashed operator coincide if and
only if their characteristic expectations `Tr[H(p) ρ]` agree at every `p`. -/
theorem qjpd_eq_iff_trace_mul_eq {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ ρ' : Matrix m m ℂ) :
    qjpd H ρ = qjpd H ρ' ↔
      ∀ p : EuclideanSpace ℝ (Fin n), (H p * ρ).trace = (H p * ρ').trace := by
  let L := MeasureTheory.Lp.toTemperedDistributionCLM ℂ
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
  let f : m → m → Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n))) := fun i j ↦
    (hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j
  let u : Matrix m m ℂ → Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n))) := fun σ ↦
    ∑ i : m, ∑ j : m, σ j i • f i j
  have hfinv_smul (c : ℂ) (w : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
      c • 𝓕⁻ w = 𝓕⁻ (c • w) := by
    ext φ; simp [TemperedDistribution.fourierInv_apply]
  have hqjpd_eq (σ : Matrix m m ℂ) : qjpd H σ = 𝓕⁻ ((u σ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := by
    rw [qjpd_def, qjpdOfQJSD_def]
    have h1 : (∑ i : m, ∑ j : m, σ j i • qjsd H i j) =
        ∑ i : m, 𝓕⁻ (L (∑ j : m, σ j i • f i j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 : (∑ j : m, σ j i • qjsd H i j) = ∑ j : m, 𝓕⁻ (L (σ j i • f i j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [qjsd_apply_of_admissible hH i j, map_smul, ← hfinv_smul]; rfl
      rw [h2, fourierInv_dist_sum, ← map_sum]
    rw [h1, fourierInv_dist_sum, ← map_sum]
    rfl
  have hu_ae (σ : Matrix m m ℂ) :
      (u σ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        fun ξ ↦ (H ((2 * Real.pi) • ξ) * σ).trace := by
    have houter := lp_coeFn_sum_ae Finset.univ fun i : m ↦ ∑ j : m, σ j i • f i j
    have hinner : ∀ i : m, ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        (∑ j : m, σ j i • f i j : Lp ℂ ⊤ _) ξ =
          ∑ j : m, σ j i * H ((2 * Real.pi) • ξ) i j := fun i ↦ by
      have hs := lp_coeFn_sum_ae Finset.univ fun j : m ↦ σ j i • f i j
      have ht : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ∀ j : m, (σ j i • f i j : Lp ℂ ⊤ _) ξ = σ j i * H ((2 * Real.pi) • ξ) i j :=
        eventually_all.mpr fun j ↦ by
          filter_upwards [Lp.coeFn_smul (σ j i) (f i j),
            (hH.memLp_rescaled i j).coeFn_toLp] with ξ hsm hto
          rw [hsm, Pi.smul_apply, smul_eq_mul, hto]
      filter_upwards [hs, ht] with ξ hξ₁ hξ₂
      rw [hξ₁]
      exact Finset.sum_congr rfl fun j _ ↦ hξ₂ j
    filter_upwards [houter, eventually_all.mpr hinner] with ξ hξ₁ hξ₂
    change (∑ i : m, ∑ j : m, σ j i • f i j : Lp ℂ ⊤ _) ξ = _
    rw [hξ₁, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hξ₂ i]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hqjpd_eq ρ, hqjpd_eq ρ', fourierInv_lp_eq_iff_ae]
  have hcont := (isAdmissibleHashedOp_iff.mp hH).1
  have hcont_tr (σ : Matrix m m ℂ) :
      Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ (H ((2 * Real.pi) • ξ) * σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  constructor
  · intro hae p
    have hae' := (hu_ae ρ).symm.trans (hae.trans (hu_ae ρ'))
    have hpt := (Continuous.ae_eq_iff_eq (μ := volume) (hcont_tr ρ) (hcont_tr ρ')).mp hae'
    have hval := congrFun hpt ((2 * Real.pi)⁻¹ • p)
    have hscale : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • p) = p := by
      rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
    rwa [hscale] at hval
  · intro hpt
    filter_upwards [hu_ae ρ, hu_ae ρ'] with ξ h1 h2
    rw [h1, h2, hpt]

/-- For the spin-up reference state `rhoZPlus = |z+⟩⟨z+|`, `qjpd H rhoZPlus = qjsd H 0 0`. -/
@[simp]
theorem qjpd_rhoZPlus {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin 2) (Fin 2) ℂ) :
    qjpd H rhoZPlus = qjsd H 0 0 := by
  rw [qjpd_def, qjpdOfQJSD_def, rhoZPlus_eq]
  simp [Fin.sum_univ_two, zero_smul]

/-- For the spin-down reference state `rhoZMinus = |z-⟩⟨z-|`, `qjpd H rhoZMinus = qjsd H 1 1`. -/
@[simp]
theorem qjpd_rhoZMinus {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin 2) (Fin 2) ℂ) :
    qjpd H rhoZMinus = qjsd H 1 1 := by
  rw [qjpd_def, qjpdOfQJSD_def, rhoZMinus_eq]
  simp [Fin.sum_univ_two, zero_smul]

/-- An admissible hashed operator `H` with standard `(J₁, J₂)` marginals distinguishes all
two-state density matrices via `qjpd H` if and only if its diagonal QJSD components differ
(`qjsd H 0 0 ≠ qjsd H 1 1`). -/
theorem isStateDistinguishable_qjpd_iff_qjsd_diag_ne
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : IsAdmissibleHashedOp H)
    (hMarg : HasStandardMarginals2 (spinHalf 0) (spinHalf 1) H) :
    IsStateDistinguishable (qjpd H) ↔ qjsd H 0 0 ≠ qjsd H 1 1 := by
  rw [isStateDistinguishable_iff]
  constructor
  · intro hDist hEq
    have hZ : qjpd H rhoZPlus = qjpd H rhoZMinus := by
      rw [qjpd_rhoZPlus, qjpd_rhoZMinus, hEq]
    exact rhoZPlus_ne_rhoZMinus (hDist isDensityMatrix_rhoZPlus isDensityMatrix_rhoZMinus hZ)
  · intro hNe ρ ρ' hρ hρ' hEq
    have htr := (qjpd_eq_iff_trace_mul_eq hH ρ ρ').mp hEq
    have hexp0 : unitaryExp (spinHalf 0) Real.pi = (-2 * Complex.I) • spinHalf 0 := by
      rw [unitaryExp_spinHalf_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, spinHalf_def,
        pauliMat_entries.1]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have hexp1 : unitaryExp (spinHalf 1) Real.pi = (-2 * Complex.I) • spinHalf 1 := by
      rw [unitaryExp_spinHalf_one, Real.cos_pi_div_two, Real.sin_pi_div_two, spinHalf_def,
        pauliMat_entries.2.1]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · linear_combination -Complex.I_sq
      · linear_combination Complex.I_sq
    have hne2I : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hb0 : blochVec ρ 0 = blochVec ρ' 0 := by
      have h0 := htr (phaseVec2 Real.pi 0)
      rw [hMarg.left Real.pi, hexp0, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h0
      rw [blochVec_apply, blochVec_apply]
      exact congrArg Complex.re (mul_left_cancel₀ hne2I h0)
    have hb1 : blochVec ρ 1 = blochVec ρ' 1 := by
      have h1 := htr (phaseVec2 0 Real.pi)
      rw [hMarg.right Real.pi, hexp1, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h1
      rw [blochVec_apply, blochVec_apply]
      exact congrArg Complex.re (mul_left_cancel₀ hne2I h1)
    rw [eq_iff_blochVec_eq hρ hρ']
    have hdiff : ρ - ρ' = ((blochVec ρ 2 - blochVec ρ' 2 : ℝ) : ℂ) • pauliMat 2 := by
      conv_lhs =>
        rw [eq_half_one_add_pauli_blochVec hρ.isHermitian (Matrix.isDensityMatrix_iff.mp hρ).2,
          eq_half_one_add_pauli_blochVec hρ'.isHermitian (Matrix.isDensityMatrix_iff.mp hρ').2]
      calc (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli (blochVec ρ)) -
            (((1 / 2 : ℝ) : ℂ) • 1 + TauCeti.pauli (blochVec ρ'))
          = TauCeti.pauli (blochVec ρ) - TauCeti.pauli (blochVec ρ') := by abel
        _ = ((blochVec ρ 2 - blochVec ρ' 2 : ℝ) : ℂ) • pauliMat 2 := by
          rw [pauliMat_entries.2.2]
          ext i j; fin_cases i <;> fin_cases j
          · simp [TauCeti.pauli_apply, Complex.ofReal_sub]
          · simp [TauCeti.pauli_apply, hb0, hb1, -blochVec_apply]
          · simp [TauCeti.pauli_apply, hb0, hb1, -blochVec_apply]
          · simp [TauCeti.pauli_apply, Complex.ofReal_sub]; ring
    have hb2 : blochVec ρ 2 = blochVec ρ' 2 := by
      by_contra hne2
      have hne_c : ((blochVec ρ 2 - blochVec ρ' 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hne2
      have hdiag : ∀ p : EuclideanSpace ℝ (Fin 2), H p 0 0 = H p 1 1 := fun p ↦ by
        have hp : (H p * (ρ - ρ')).trace = 0 := by
          rw [Matrix.mul_sub, Matrix.trace_sub, htr p, sub_self]
        rw [hdiff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliMat_entries.2.2,
          Matrix.trace] at hp
        simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, mul_neg, add_zero,
          zero_add] at hp
        have hp' : ((blochVec ρ 2 - blochVec ρ' 2 : ℝ) : ℂ) * (H p 0 0 - H p 1 1) =
            ((blochVec ρ 2 - blochVec ρ' 2 : ℝ) : ℂ) * 0 := by
          linear_combination hp
        exact sub_eq_zero.mp (mul_left_cancel₀ hne_c hp')
      exact hNe ((qjsd_eq_iff hH 0 0 1 1).mpr hdiag)
    ext k; fin_cases k
    · exact hb0
    · exact hb1
    · exact hb2

/-- Equivalent `|z±⟩` formulation: an admissible hashed operator `H` with standard `(J₁, J₂)`
marginals distinguishes all two-state density matrices if and only if it distinguishes `rhoZPlus`
from `rhoZMinus`. -/
theorem isStateDistinguishable_qjpd_iff_rhoZPlus_ne_rhoZMinus
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : IsAdmissibleHashedOp H)
    (hMarg : HasStandardMarginals2 (spinHalf 0) (spinHalf 1) H) :
    IsStateDistinguishable (qjpd H) ↔ qjpd H rhoZPlus ≠ qjpd H rhoZMinus := by
  rw [qjpd_rhoZPlus, qjpd_rhoZMinus]
  exact isStateDistinguishable_qjpd_iff_qjsd_diag_ne hH hMarg

/-! ### 2. `SU(2)` Matrix Structure and Lemma 3.3 (lines 900–970) -/

/-- Canonical `SU(2)` entry relations: every `U ∈ SU(2)` satisfies `U 1 1 = star (U 0 0)` and
`U 1 0 = -star (U 0 1)`. -/
theorem su2_diag_and_offDiag {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U 1 1 = star (U 0 0) ∧ U 1 0 = -star (U 0 1) := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp hU with ⟨hunit, hdet⟩
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hunit
  rw [Matrix.det_fin_two] at hdet
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![U 1 1, -U 0 1], ![-U 1 0, U 0 0]]
  have hAU : A * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · dsimp [A]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte]
      linear_combination hdet
    · dsimp [A]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · dsimp [A]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · dsimp [A]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte]
      linear_combination hdet
  have hAeq : A = Uᴴ := by
    calc A = A * (U * Uᴴ) := by rw [hUUh, Matrix.mul_one]
      _ = (A * U) * Uᴴ := (Matrix.mul_assoc A U Uᴴ).symm
      _ = Uᴴ := by rw [hAU, Matrix.one_mul]
  have h00 := congrFun (congrFun hAeq 0) 0
  have h10 := congrFun (congrFun hAeq 1) 0
  simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.conjTranspose_apply] at h00 h10
  exact ⟨h00, by linear_combination -h10⟩

/-- Off-diagonal conjugation identity `star (U 1 0) = -U 0 1` for every `U ∈ SU(2)`. -/
theorem su2_star_offDiag_eq_neg {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    star (U 1 0) = -U 0 1 := by
  rw [(su2_diag_and_offDiag hU).2, star_neg, star_star]

/-- For `U ∈ SU(2)`, equality of the diagonal entries `U 0 0 = U 1 1` holds if and only if both
diagonal entries have zero imaginary part (`(U 0 0).im = 0 ∧ (U 1 1).im = 0`). -/
theorem su2_diag_eq_iff_im_eq_zero {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U 0 0 = U 1 1 ↔ (U 0 0).im = 0 ∧ (U 1 1).im = 0 := by
  have hdiag := (su2_diag_and_offDiag hU).1
  constructor
  · intro heq
    have him0 : (U 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hdiag.symm.trans heq.symm)
    exact ⟨him0, heq ▸ him0⟩
  · rintro ⟨him0, _⟩
    exact (hdiag.trans (Complex.conj_eq_iff_im.mpr him0)).symm

/-! ### 3. Sign-Flip Parity (Lemma 3.4) and Proposition 3.4 (lines 867–871 & 971–1039) -/

/-- Sign-flip parity `H (-p) = σ₃ H(p) σ₃` of a planar two-state hashed operator under `p ↦ -p`,
keeping diagonal entries invariant and negating off-diagonal entries. -/
def HasSpinHalfParity (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ p : EuclideanSpace ℝ (Fin 2), H (-p) = pauliMat 2 * H p * pauliMat 2

@[simp]
theorem hasSpinHalfParity_iff {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} :
    HasSpinHalfParity H ↔
      ∀ p : EuclideanSpace ℝ (Fin 2), H (-p) = pauliMat 2 * H p * pauliMat 2 := by
  rfl

/-- Entrywise characterization of `HasSpinHalfParity`: diagonal entries are even and off-diagonal
entries are odd under `p ↦ -p`. -/
theorem hasSpinHalfParity_iff_entries
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} :
    HasSpinHalfParity H ↔
      ∀ p : EuclideanSpace ℝ (Fin 2),
        H (-p) 0 0 = H p 0 0 ∧ H (-p) 1 1 = H p 1 1 ∧
          H (-p) 0 1 = -H p 0 1 ∧ H (-p) 1 0 = -H p 1 0 := by
  rw [hasSpinHalfParity_iff]
  have hp2 := pauliMat_entries.2.2
  constructor
  · intro h p
    have hp := h p
    have hmul (i j : Fin 2) :
        (pauliMat 2 * H p * pauliMat 2) i j =
          ∑ b : Fin 2, (∑ a : Fin 2, pauliMat 2 i a * H p a b) * pauliMat 2 b j := by
      simp [Matrix.mul_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h00 := congrFun (congrFun hp 0) 0; rw [hmul, hp2] at h00
      simpa [Fin.sum_univ_two] using h00
    · have h11 := congrFun (congrFun hp 1) 1; rw [hmul, hp2] at h11
      simpa [Fin.sum_univ_two] using h11
    · have h01 := congrFun (congrFun hp 0) 1; rw [hmul, hp2] at h01
      simpa [Fin.sum_univ_two] using h01
    · have h10 := congrFun (congrFun hp 1) 0; rw [hmul, hp2] at h10
      simpa [Fin.sum_univ_two] using h10
  · intro h p
    rcases h p with ⟨h00, h11, h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two, hp2]
        simp [h00, h11, h01, h10]

private lemma pauliMat_two_mul_self : pauliMat 2 * pauliMat 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_entries.2.2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hasSpinHalfParity_const_one :
    HasSpinHalfParity (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [hasSpinHalfParity_iff]
  exact fun _ ↦ by rw [Matrix.mul_one, pauliMat_two_mul_self]

/-- Pointwise matrix multiplication preserves `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_mul
    {A B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : HasSpinHalfParity A) (hB : HasSpinHalfParity B) :
    HasSpinHalfParity (fun p ↦ A p * B p) := by
  rw [hasSpinHalfParity_iff] at hA hB ⊢
  intro p; rw [hA p, hB p]
  calc (pauliMat 2 * A p * pauliMat 2) * (pauliMat 2 * B p * pauliMat 2)
      = pauliMat 2 * A p * (pauliMat 2 * pauliMat 2) * B p * pauliMat 2 := by
          simp only [Matrix.mul_assoc]
    _ = pauliMat 2 * (A p * B p) * pauliMat 2 := by
          rw [pauliMat_two_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- `p ↦ unitaryExp (spinHalf 0) (a * p.ofLp 0)` satisfies `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_unitaryExp_spinHalf_zero (a : ℝ) :
    HasSpinHalfParity (fun p ↦ unitaryExp (spinHalf 0) (a * p.ofLp 0)) := by
  rw [hasSpinHalfParity_iff_entries]
  intro p
  have hneg : a * (-p).ofLp 0 / 2 = -(a * p.ofLp 0 / 2) := by
    change a * (-p.ofLp 0) / 2 = _; ring
  dsimp only
  simp only [unitaryExp_spinHalf_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hneg, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, rfl, by push_cast; ring, by push_cast; ring⟩

/-- `p ↦ unitaryExp (spinHalf 1) (b * p.ofLp 1)` satisfies `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_unitaryExp_spinHalf_one (b : ℝ) :
    HasSpinHalfParity (fun p ↦ unitaryExp (spinHalf 1) (b * p.ofLp 1)) := by
  rw [hasSpinHalfParity_iff_entries]
  intro p
  have hneg : b * (-p).ofLp 1 / 2 = -(b * p.ofLp 1 / 2) := by
    change b * (-p.ofLp 1) / 2 = _; ring
  dsimp only
  simp only [unitaryExp_spinHalf_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hneg, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, rfl, by push_cast; ring, by push_cast; ring⟩

private lemma hasSpinHalfParity_list_ofFn_prod :
    ∀ {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, HasSpinHalfParity (f k)) →
      HasSpinHalfParity (fun p ↦ (List.ofFn fun k : Fin n ↦ f k p).prod)
  | 0, _, _ => by simpa using hasSpinHalfParity_const_one
  | _ + 1, f, hf => by
      have hcons := hasSpinHalfParity_mul (hf 0)
        (hasSpinHalfParity_list_ofFn_prod (fun k ↦ f k.succ) fun k ↦ hf k.succ)
      rw [hasSpinHalfParity_iff] at hcons ⊢
      intro p
      simpa [List.ofFn_succ, List.prod_cons] using hcons p

/-- `spinHalfHashedOpT1 n a b` satisfies `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_spinHalfHashedOpT1 (n : ℕ) (a b : Fin n → ℝ) :
    HasSpinHalfParity (spinHalfHashedOpT1 n a b) := by
  have h := hasSpinHalfParity_list_ofFn_prod
    (fun k p ↦ unitaryExp (spinHalf 0) (a k * p.ofLp 0) * unitaryExp (spinHalf 1) (b k * p.ofLp 1))
    fun k ↦ hasSpinHalfParity_mul (hasSpinHalfParity_unitaryExp_spinHalf_zero (a k))
      (hasSpinHalfParity_unitaryExp_spinHalf_one (b k))
  rw [hasSpinHalfParity_iff] at h ⊢
  intro p; simpa [spinHalfHashedOpT1_apply] using h p

/-- `spinHalfHashedOpT2 n a b` satisfies `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_spinHalfHashedOpT2 (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    HasSpinHalfParity (spinHalfHashedOpT2 n a b) := by
  have h := hasSpinHalfParity_mul (hasSpinHalfParity_spinHalfHashedOpT1 n (fun k ↦ a k.castSucc) b)
    (hasSpinHalfParity_unitaryExp_spinHalf_zero (a (Fin.last n)))
  rw [hasSpinHalfParity_iff] at h ⊢
  intro p; simpa [spinHalfHashedOpT2_apply] using h p

/-- `spinHalfHashedOpT3 n a b` satisfies `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_spinHalfHashedOpT3 (n : ℕ) (a b : Fin n → ℝ) :
    HasSpinHalfParity (spinHalfHashedOpT3 n a b) := by
  have h := hasSpinHalfParity_list_ofFn_prod
    (fun k p ↦ unitaryExp (spinHalf 1) (b k * p.ofLp 1) * unitaryExp (spinHalf 0) (a k * p.ofLp 0))
    fun k ↦ hasSpinHalfParity_mul (hasSpinHalfParity_unitaryExp_spinHalf_one (b k))
      (hasSpinHalfParity_unitaryExp_spinHalf_zero (a k))
  rw [hasSpinHalfParity_iff] at h ⊢
  intro p; simpa [spinHalfHashedOpT3_apply] using h p

/-- `spinHalfHashedOpT4 n a b` satisfies `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_spinHalfHashedOpT4 (n : ℕ) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ) :
    HasSpinHalfParity (spinHalfHashedOpT4 n a b) := by
  have h := hasSpinHalfParity_mul (hasSpinHalfParity_spinHalfHashedOpT3 n a (fun k ↦ b k.castSucc))
    (hasSpinHalfParity_unitaryExp_spinHalf_one (b (Fin.last n)))
  rw [hasSpinHalfParity_iff] at h ⊢
  intro p; simpa [spinHalfHashedOpT4_apply] using h p

/-- The spin-1/2 Kirkwood-Dirac hashed operator satisfies `HasSpinHalfParity`. -/
theorem hasSpinHalfParity_kirkwoodDiracHashedOp2 :
    HasSpinHalfParity (kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1)) := by
  have h := hasSpinHalfParity_mul (hasSpinHalfParity_unitaryExp_spinHalf_zero 1)
    (hasSpinHalfParity_unitaryExp_spinHalf_one 1)
  rw [hasSpinHalfParity_iff] at h ⊢
  intro p
  simpa [kirkwoodDiracHashedOp2_apply] using h p

/-- The spin-1/2 Wigner hashed operator `wignerHashedOp2 (spinHalf 0) (spinHalf 1)` satisfies
`HasSpinHalfParity`. -/
theorem hasSpinHalfParity_wignerHashedOp2 :
    HasSpinHalfParity (wignerHashedOp2 (spinHalf 0) (spinHalf 1)) := by
  rw [hasSpinHalfParity_iff]
  intro p
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨pauliMat 2, pauliMat 2, pauliMat_two_mul_self, pauliMat_two_mul_self⟩
  have hconj :
      (-Complex.I) • (((-p).ofLp 0 : ℂ) • spinHalf 0 + ((-p).ofLp 1 : ℂ) • spinHalf 1) =
        (u : Matrix (Fin 2) (Fin 2) ℂ) *
          ((-Complex.I) • ((p.ofLp 0 : ℂ) • spinHalf 0 + (p.ofLp 1 : ℂ) • spinHalf 1)) *
          (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hp0 : (-p).ofLp 0 = -p.ofLp 0 := rfl
    have hp1 : (-p).ofLp 1 = -p.ofLp 1 := rfl
    rw [hp0, hp1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, spinHalf_def, pauliMat_entries.1, pauliMat_entries.2.1, pauliMat_entries.2.2,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [wignerHashedOp2_apply, wignerHashedOp2_apply, hconj]
  open scoped Matrix.Norms.Operator in exact NormedSpace.exp_units_conj u _

/-- Non-Hermiticity criterion for spin-1/2 state distinguishability: for any continuous `SU(2)`
hashed operator `H` with standard `(J₁, J₂)` marginals and sign-flip parity `HasSpinHalfParity H`,
the quasi-joint-probability mapping `qjpd H` distinguishes all two-state density matrices if and
only if its QJSD `qjsd H` is non-Hermitian. -/
theorem isStateDistinguishable_qjpd_iff_not_isHermitianQJSD
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hCont : Continuous H)
    (hSU : ∀ p, H p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hMarg : HasStandardMarginals2 (spinHalf 0) (spinHalf 1) H)
    (hPar : HasSpinHalfParity H) :
    IsStateDistinguishable (qjpd H) ↔ ¬ IsHermitianQJSD (qjsd H) := by
  have hAdm : IsAdmissibleHashedOp H :=
    isAdmissibleHashedOp_of_unitary hCont fun p ↦ (Matrix.mem_specialUnitaryGroup_iff.mp (hSU p)).1
  rw [isStateDistinguishable_qjpd_iff_qjsd_diag_ne hAdm hMarg, not_iff_not,
    qjsd_eq_iff hAdm 0 0 1 1, isHermitianQJSD_qjsd_iff_conjTranspose_neg hAdm]
  refine forall_congr' fun p ↦ ?_
  rcases (hasSpinHalfParity_iff_entries.mp hPar) p with ⟨hpar00, hpar11, hpar01, hpar10⟩
  have hsu_off := su2_star_offDiag_eq_neg (hSU p)
  have hsu_off' : H p 1 0 = -star (H p 0 1) := (su2_diag_and_offDiag (hSU p)).2
  rw [su2_diag_eq_iff_im_eq_zero (hSU p)]
  constructor
  · rintro ⟨him00, him11⟩
    have hc00 : star (H p 0 0) = H p 0 0 := Complex.conj_eq_iff_im.mpr him00
    have hc11 : star (H p 1 1) = H p 1 1 := Complex.conj_eq_iff_im.mpr him11
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.conjTranspose_apply, hpar00, hc00]
    · simp [Matrix.conjTranspose_apply, hpar10, hsu_off]
    · simp [Matrix.conjTranspose_apply, hpar01, hsu_off']
    · simp [Matrix.conjTranspose_apply, hpar11, hc11]
  · intro hmat
    have hm00 : H p 0 0 = star (H (-p) 0 0) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hmat 0) 0
    have hm11 : H p 1 1 = star (H (-p) 1 1) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hmat 1) 1
    rw [hpar00] at hm00
    rw [hpar11] at hm11
    exact ⟨Complex.conj_eq_iff_im.mp hm00.symm, Complex.conj_eq_iff_im.mp hm11.symm⟩

/-- Complex-valuedness necessity for spin-1/2 state distinguishability: under the hypotheses of
`isStateDistinguishable_qjpd_iff_not_isHermitianQJSD`, `qjpd H` distinguishes all states if and
only if there exists a density matrix `ρ` whose quasi-joint-probability distribution `qjpd H ρ`
is not real-valued. -/
theorem isStateDistinguishable_qjpd_iff_exists_not_isRealDist
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hCont : Continuous H)
    (hSU : ∀ p, H p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hMarg : HasStandardMarginals2 (spinHalf 0) (spinHalf 1) H)
    (hPar : HasSpinHalfParity H) :
    IsStateDistinguishable (qjpd H) ↔
      ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix ∧ ¬ IsRealDist (qjpd H ρ) := by
  rw [isStateDistinguishable_qjpd_iff_not_isHermitianQJSD hCont hSU hMarg hPar,
    ← qjpd_isRealDist_forall_iff_isHermitianQJSD (qjsd H)]
  push Not
  simp_rw [qjpd_def]

/-- State-distinguishability vs. QJSD non-Hermiticity for `spinHalfHashedOpT1`. -/
theorem isStateDistinguishable_qjpd_spinHalfHashedOpT1_iff
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    IsStateDistinguishable (qjpd (spinHalfHashedOpT1 n a b)) ↔
      ¬ IsHermitianQJSD (qjsd (spinHalfHashedOpT1 n a b)) :=
  isStateDistinguishable_qjpd_iff_not_isHermitianQJSD
    (continuous_spinHalfHashedOpT1 n a b)
    (spinHalfHashedOpT1_mem_specialUnitaryGroup n a b)
    (hasStandardMarginals2_spinHalfHashedOpT1 ha hb)
    (hasSpinHalfParity_spinHalfHashedOpT1 n a b)

/-- State-distinguishability vs. QJSD non-Hermiticity for `spinHalfHashedOpT2`. -/
theorem isStateDistinguishable_qjpd_spinHalfHashedOpT2_iff
    {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (ha : ∑ k : Fin (n + 1), a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    IsStateDistinguishable (qjpd (spinHalfHashedOpT2 n a b)) ↔
      ¬ IsHermitianQJSD (qjsd (spinHalfHashedOpT2 n a b)) :=
  isStateDistinguishable_qjpd_iff_not_isHermitianQJSD
    (continuous_spinHalfHashedOpT2 n a b)
    (spinHalfHashedOpT2_mem_specialUnitaryGroup n a b)
    (hasStandardMarginals2_spinHalfHashedOpT2 ha hb)
    (hasSpinHalfParity_spinHalfHashedOpT2 n a b)

/-- State-distinguishability vs. QJSD non-Hermiticity for `spinHalfHashedOpT3`. -/
theorem isStateDistinguishable_qjpd_spinHalfHashedOpT3_iff
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    IsStateDistinguishable (qjpd (spinHalfHashedOpT3 n a b)) ↔
      ¬ IsHermitianQJSD (qjsd (spinHalfHashedOpT3 n a b)) :=
  isStateDistinguishable_qjpd_iff_not_isHermitianQJSD
    (continuous_spinHalfHashedOpT3 n a b)
    (spinHalfHashedOpT3_mem_specialUnitaryGroup n a b)
    (hasStandardMarginals2_spinHalfHashedOpT3 ha hb)
    (hasSpinHalfParity_spinHalfHashedOpT3 n a b)

/-- State-distinguishability vs. QJSD non-Hermiticity for `spinHalfHashedOpT4`. -/
theorem isStateDistinguishable_qjpd_spinHalfHashedOpT4_iff
    {n : ℕ} {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin (n + 1), b k = 1) :
    IsStateDistinguishable (qjpd (spinHalfHashedOpT4 n a b)) ↔
      ¬ IsHermitianQJSD (qjsd (spinHalfHashedOpT4 n a b)) :=
  isStateDistinguishable_qjpd_iff_not_isHermitianQJSD
    (continuous_spinHalfHashedOpT4 n a b)
    (spinHalfHashedOpT4_mem_specialUnitaryGroup n a b)
    (hasStandardMarginals2_spinHalfHashedOpT4 ha hb)
    (hasSpinHalfParity_spinHalfHashedOpT4 n a b)

end Papers.arxiv_2309_06836
