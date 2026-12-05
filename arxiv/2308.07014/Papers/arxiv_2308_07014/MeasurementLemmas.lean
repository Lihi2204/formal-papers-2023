module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.DecodingAndDoped

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace Distance, Gentle Measurement, and Pauli Measurement Lemmas (`arXiv:2308.07014`, Section 2)

This module proves the operational trace-distance characterization (Eq. 3) and Lemmas 4, 5, and 6
from Section 2 of Chia–Lai–Lin (`arXiv:2308.07014`):

## Main results

* `Papers.arxiv_2308_07014.traceDistance_eq_sSup_posSemidef`: operational POVM characterization
  of trace distance (Eq. `eq:trace_distance`, `main.tex:346`).
* `Papers.arxiv_2308_07014.traceDistance_pureState`: exact pure-state trace distance
  $D(|\psi\rangle, |\phi\rangle) = \sqrt{1 - |\langle\psi|\phi\rangle|^2}$.
* `Papers.arxiv_2308_07014.stateGroupDist_eq_sqrt_one_sub_proj`:
  $D(|\psi\rangle, \mathcal{S}) = \sqrt{1 - \|P_{C(\mathcal{S})} |\psi\rangle\|^2}$.
* `Papers.arxiv_2308_07014.lemma_gentle_measurement`: **Lemma 4** (`lemma:gm`, `main.tex:364-368`,
  Gentle Measurement Lemma for pure states).
* `Papers.arxiv_2308_07014.lemma_comm`: **Lemma 5** (`lemma:comm`, `main.tex:371-389`,
  high-probability Pauli observables must commute).
* `Papers.arxiv_2308_07014.lemma_dev`: **Lemma 6** (`lemma:dev`, `main.tex:393-411`,
  probability of passing all stabilizer generators is strictly less than $1 - \epsilon^2$ when
  $D(|\psi\rangle, \mathcal{S}) > \epsilon$).
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding
open scoped Matrix MatrixOrder ComplexOrder

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-! ### 1. Trace-pairing and Eq. (3) -/

/-- Matrix expectation identity:
$\mathrm{tr}(A |\psi\rangle\langle\psi|) = \langle\psi, A\psi\rangle$. -/
theorem trace_mul_pureState {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * Cslib.Quantum.pureState ψ).trace =
      inner ℂ ψ (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) := by
  rw [Matrix.trace, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.pureState_apply, RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem re_trace_mul_pureState_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (ψ : EuclideanSpace ℂ ι) :
    0 ≤ (M * Cslib.Quantum.pureState ψ).trace.re := by
  have htr : (M * Cslib.Quantum.pureState ψ).trace = star ψ.ofLp ⬝ᵥ M *ᵥ ψ.ofLp := by
    rw [trace_mul_pureState, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, Pi.star_apply, Complex.star_def]
    ring
  rw [htr]
  exact (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg ψ.ofLp)).1

theorem trace_mul_pureState_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (H * Cslib.Quantum.pureState ψ).trace.im = 0 := by
  have hstar : star (H * Cslib.Quantum.pureState ψ).trace =
      (H * Cslib.Quantum.pureState ψ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq,
      (Cslib.Quantum.posSemidef_pureState ψ).isHermitian.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For any measurement effect $0 \preceq P \preceq I$ and density matrices $\rho, \sigma$,
$|\mathrm{Re}\,\mathrm{tr}(P(\rho - \sigma))| \le D(\rho, \sigma)$. -/
theorem abs_re_trace_effect_sub_le_traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P ρ σ : Matrix ι ι ℂ} (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    |(P * (ρ - σ)).trace.re| ≤ Cslib.Quantum.traceDistance ρ σ := by
  let M : Cslib.Quantum.POVM Bool ι :=
    { effect := fun b ↦ if b then 1 - P else P
      posSemidef := fun b ↦ by cases b <;> simpa using ‹_›
      sum_effect := by
        rw [Fintype.sum_bool]
        simp }
  have h := M.abs_sum_densityProb_sub_le_traceDistance {false} hρ hσ
  simp only [Finset.sum_singleton, Cslib.Quantum.POVM.densityProb, M, Bool.false_eq_true,
    ↓reduceIte] at h
  rwa [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub] at h

/-- **Eq. (3)** (`\label{eq:trace_distance}`, `main.tex:346`):
$D(\rho, \sigma) = \max_{0 \preceq P \preceq I} \mathrm{Re}\,\mathrm{tr}(P (\rho - \sigma))$
for any two density matrices $\rho, \sigma$. -/
theorem traceDistance_eq_sSup_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    Cslib.Quantum.traceDistance ρ σ =
      sSup {r : ℝ | ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
        r = (P * (ρ - σ)).trace.re} := by
  let hΔ : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  let Ph := (Cslib.Quantum.helstromPOVM hΔ).effect false
  have hPh0 : Ph.PosSemidef := (Cslib.Quantum.helstromPOVM hΔ).posSemidef false
  have hPh1 : (1 - Ph).PosSemidef := by
    have hsum := (Cslib.Quantum.helstromPOVM hΔ).sum_effect
    rw [Fintype.sum_bool] at hsum
    have heq : 1 - Ph = (Cslib.Quantum.helstromPOVM hΔ).effect true := by
      rw [← hsum]; simp [Ph]
    rw [heq]
    exact (Cslib.Quantum.helstromPOVM hΔ).posSemidef true
  have htr : ρ.trace.re = σ.trace.re := by rw [hρ.trace_eq_one, hσ.trace_eq_one]
  have hval : (Ph * (ρ - σ)).trace.re = Cslib.Quantum.traceDistance ρ σ := by
    have h := Cslib.Quantum.helstromPOVM_densityProb_sub_false hΔ htr
    simp only [Cslib.Quantum.POVM.densityProb] at h
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub] at h
    exact h
  have hmem : Cslib.Quantum.traceDistance ρ σ ∈
      {r : ℝ | ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
        r = (P * (ρ - σ)).trace.re} := ⟨Ph, hPh0, hPh1, hval.symm⟩
  have hbdd : BddAbove {r : ℝ | ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      r = (P * (ρ - σ)).trace.re} := by
    refine ⟨Cslib.Quantum.traceDistance ρ σ, ?_⟩
    rintro r ⟨P, hP0, hP1, rfl⟩
    exact (le_abs_self _).trans (abs_re_trace_effect_sub_le_traceDistance hP0 hP1 hρ hσ)
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro r ⟨P, hP0, hP1, rfl⟩
  exact (le_abs_self _).trans (abs_re_trace_effect_sub_le_traceDistance hP0 hP1 hρ hσ)

/-! ### 2. Exact pure-state trace distance and state-to-group distance -/

private lemma pureState_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    (1 - Cslib.Quantum.pureState v).PosSemidef := by
  have hH : (1 - Cslib.Quantum.pureState v).IsHermitian :=
    Matrix.isHermitian_one.sub (Cslib.Quantum.posSemidef_pureState v).isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ (1 - Cslib.Quantum.pureState v) *ᵥ x =
      ((‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : star x ⬝ᵥ x = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    have h2 : star x ⬝ᵥ Cslib.Quantum.pureState v *ᵥ x = ((‖inner ℂ v w‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : (Cslib.Quantum.pureState v *ᵥ x) = fun i ↦ v.ofLp i * inner ℂ v w := by
        ext i
        rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
        simp only [Cslib.Quantum.pureState_apply, RCLike.inner_apply, Complex.star_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hmul, dotProduct]
      have hsum : (∑ i : ι, star x i * (v.ofLp i * inner ℂ v w)) =
          star (inner ℂ v w) * inner ℂ v w := by
        calc (∑ i : ι, star x i * (v.ofLp i * inner ℂ v w))
            = (∑ i : ι, star (x i) * v.ofLp i) * inner ℂ v w := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [mul_assoc]
          _ = star (inner ℂ v w) * inner ℂ v w := by
                congr 1
                rw [PiLp.inner_apply, star_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [w, RCLike.inner_apply, mul_comm]
      rw [hsum, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, Complex.ofReal_sub]
  rw [hquad, Complex.le_def]
  have hcs : ‖inner ℂ v w‖ ≤ ‖w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) v w
    rwa [hv, one_mul] at this
  have hsq : ‖inner ℂ v w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ v w), norm_nonneg w]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sub_nonneg.mpr hsq, trivial⟩

private lemma traceNorm_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    (Cslib.Quantum.pureState v).traceNorm = 1 := by
  have hP := Cslib.Quantum.posSemidef_pureState v
  have hH := hP.isHermitian
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hP.eigenvalues_nonneg
  have habs : (∑ i : ι, |hH.eigenvalues i|) = ∑ i : ι, hH.eigenvalues i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnn i)
  rw [habs]
  have htr_diag : (Cslib.Quantum.pureState v).trace =
      ∑ i : ι, (hH.eigenvalues i : ℂ) := by
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
    have hspec := hH.spectral_theorem
    change (Cslib.Quantum.pureState v) =
      U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ at hspec
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  have htr1 : (Cslib.Quantum.pureState v).trace = 1 :=
    (Cslib.Quantum.isDensityMatrix_pureState hv).trace_eq_one
  have hre := congrArg Complex.re (htr_diag.symm.trans htr1)
  simpa using hre

/-- Pure-state trace distance formula:
$D(|\psi\rangle\langle\psi|, |\phi\rangle\langle\phi|) = \sqrt{1 - |\langle\psi|\phi\rangle|^2}$. -/
theorem traceDistance_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  let α : ℂ := inner ℂ ψ φ
  have hα_le : ‖α‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) ψ φ
    rwa [hψ, hφ, mul_one] at this
  have hsub_nn : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  let s : ℝ := Real.sqrt (1 - ‖α‖ ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - ‖α‖ ^ 2 := Real.sq_sqrt hsub_nn
  have hres_sq : ‖φ - α • ψ‖ ^ 2 = s ^ 2 := by
    have h1 : ‖φ - α • ψ‖ ^ 2 = ‖φ‖ ^ 2 - 2 * (inner ℂ φ (α • ψ)).re + ‖α • ψ‖ ^ 2 := by
      simpa using norm_sub_sq (𝕜 := ℂ) φ (α • ψ)
    have h2 : (inner ℂ φ (α • ψ)).re = ‖α‖ ^ 2 := by
      rw [inner_smul_right, ← inner_conj_symm φ ψ]
      change (α * starRingEnd ℂ α).re = ‖α‖ ^ 2
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1, h2, hφ, norm_smul, hψ, mul_one, hs_sq]
    ring
  by_cases hs0 : s = 0
  · have hα1 : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
    have hdiff0 : ‖φ - α • ψ‖ ^ 2 = 0 := by rw [hres_sq, hs0, zero_pow (by norm_num)]
    have hφeq : φ = α • ψ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
    conv_lhs => rw [hφeq]
    rw [Cslib.Quantum.pureState_smul_of_norm_eq_one α hα1 ψ, Cslib.Quantum.traceDistance_self]
    exact hs0.symm
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hnorm_res : ‖φ - α • ψ‖ = s := by nlinarith [norm_nonneg (φ - α • ψ), hs_nn, hres_sq]
    let u : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • (φ - α • ψ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_nn), hnorm_res,
        inv_mul_cancel₀ hs0]
    have hψu : inner ℂ ψ u = 0 := by
      rw [show u = ((s⁻¹ : ℝ) : ℂ) • (φ - α • ψ) from rfl, inner_smul_right, inner_sub_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
      simp [α]
    have hφ_decomp : φ = α • ψ + (s : ℂ) • u := by
      simp only [u, smul_smul]
      have hmul : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one]
      rw [hmul, one_smul, add_sub_cancel]
    -- Explicit orthonormal eigenbasis `v₊, v₋` of `|ψ⟩⟨ψ| - |φ⟩⟨φ|` with eigenvalues `+s, -s`.
    have hs_le1 : s ≤ 1 := by nlinarith [hs_sq, norm_nonneg α]
    let c : ℝ := Real.sqrt ((1 + s) / 2)
    let d : ℝ := Real.sqrt ((1 - s) / 2)
    have hc_sq : c ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have hd_sq : d ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
    have h2cd : 2 * c * d = ‖α‖ := by
      have hnn : 0 ≤ 2 * c * d := by positivity
      have hsq : (2 * c * d) ^ 2 = ‖α‖ ^ 2 := by
        calc (2 * c * d) ^ 2 = 4 * c ^ 2 * d ^ 2 := by ring
          _ = 4 * ((1 + s) / 2) * ((1 - s) / 2) := by rw [hc_sq, hd_sq]
          _ = 1 - s ^ 2 := by ring
          _ = ‖α‖ ^ 2 := by linarith [hs_sq]
      nlinarith [norm_nonneg α]
    let ω : ℂ := if α = 0 then 1 else -(starRingEnd ℂ α) / (‖α‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      dsimp only [ω]
      split_ifs with hα0
      · simp
      · have hne : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα0
        rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg α), div_self hne]
    have hω_mul : ω * (‖α‖ : ℂ) = -starRingEnd ℂ α := by
      dsimp only [ω]
      split_ifs with hα0
      · simp [hα0]
      · have hne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα0)
        exact div_mul_cancel₀ _ hne
    have hω_star_mul : starRingEnd ℂ ω * (‖α‖ : ℂ) = -α := by
      have h := congrArg (starRingEnd ℂ) hω_mul
      simpa using h
    let vp : EuclideanSpace ℂ ι := (c : ℂ) • ψ + (ω * (d : ℂ)) • u
    let vm : EuclideanSpace ℂ ι := (d : ℂ) • ψ + (-ω * (c : ℂ)) • u
    have hnorm_comb : ∀ (a b : ℂ), ‖a • ψ + b • u‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      intro a b
      have h1 : ‖a • ψ + b • u‖ ^ 2 = ‖a • ψ‖ ^ 2 + 2 * (inner ℂ (a • ψ) (b • u)).re +
          ‖b • u‖ ^ 2 := by
        simpa using norm_add_sq (𝕜 := ℂ) (a • ψ) (b • u)
      have hre : (inner ℂ (a • ψ) (b • u)).re = 0 := by
        rw [inner_smul_left, inner_smul_right, hψu, mul_zero, mul_zero, Complex.zero_re]
      rw [h1, hre, norm_smul, norm_smul, hψ, hu_norm, mul_one, mul_one]
      ring
    have hvp_norm : ‖vp‖ = 1 := by
      have hsq : ‖vp‖ ^ 2 = 1 := by
        rw [hnorm_comb, Complex.norm_real, norm_mul, hω_norm, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hc_sq, hd_sq]
        ring
      nlinarith [norm_nonneg vp]
    have hvm_norm : ‖vm‖ = 1 := by
      have hsq : ‖vm‖ ^ 2 = 1 := by
        rw [hnorm_comb, Complex.norm_real, norm_mul, norm_neg, hω_norm, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hc_sq, hd_sq]
        ring
      nlinarith [norm_nonneg vm]
    have hdecomp_mat :
        Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ =
          (s : ℂ) • Cslib.Quantum.pureState vp - (s : ℂ) • Cslib.Quantum.pureState vm := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Cslib.Quantum.pureState_apply,
        smul_eq_mul, hφ_decomp, vp, vm, PiLp.add_apply, PiLp.smul_apply,
        map_add, map_mul, Complex.conj_ofReal, Complex.star_def, map_neg]
      have hα_conj : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hω_conj : ω * starRingEnd ℂ ω = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one]
      have hcd_c : ((2 : ℂ) * (c : ℂ) * (d : ℂ)) = (‖α‖ : ℂ) := by exact_mod_cast h2cd
      have hcd_sq : ((c : ℂ) ^ 2 - (d : ℂ) ^ 2) = (s : ℂ) := by
        have h : c ^ 2 - d ^ 2 = s := by linarith [hc_sq, hd_sq]
        exact_mod_cast h
      have hs_sq_c : (s : ℂ) ^ 2 = 1 - (‖α‖ : ℂ) ^ 2 := by exact_mod_cast hs_sq
      have h1 : (s : ℂ) * ((c : ℂ) ^ 2 - (d : ℂ) ^ 2) = 1 - α * starRingEnd ℂ α := by
        rw [hcd_sq, ← sq, hs_sq_c, hα_conj]; norm_cast
      have h2 : (s : ℂ) * (2 * (c : ℂ) * (d : ℂ) * starRingEnd ℂ ω) = -(s : ℂ) * α := by
        have : 2 * (c : ℂ) * (d : ℂ) * starRingEnd ℂ ω = starRingEnd ℂ ω * (‖α‖ : ℂ) := by
          rw [hcd_c, mul_comm]
        rw [this, hω_star_mul]; ring
      have h3 : (s : ℂ) * (2 * (c : ℂ) * (d : ℂ) * ω) = -(s : ℂ) * starRingEnd ℂ α := by
        have : 2 * (c : ℂ) * (d : ℂ) * ω = ω * (‖α‖ : ℂ) := by
          rw [hcd_c, mul_comm]
        rw [this, hω_mul]; ring
      have h4 : (s : ℂ) * (ω * starRingEnd ℂ ω * ((d : ℂ) ^ 2 - (c : ℂ) ^ 2)) = -((s : ℂ) ^ 2) := by
        rw [hω_conj, one_mul]
        have : (d : ℂ) ^ 2 - (c : ℂ) ^ 2 = -(s : ℂ) := by linear_combination -hcd_sq
        rw [this]; ring
      linear_combination
        -(ψ.ofLp i * starRingEnd ℂ (ψ.ofLp j) * h1) -
        (ψ.ofLp i * starRingEnd ℂ (u.ofLp j) * h2) -
        (u.ofLp i * starRingEnd ℂ (ψ.ofLp j) * h3) -
        (u.ofLp i * starRingEnd ℂ (u.ofLp j) * h4)
    -- Upper bound: `D(|ψ⟩, |φ⟩) ≤ s` via triangle inequality on `s |vp⟩⟨vp| - s |vm⟩⟨vm|`.
    have hub : Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
        (Cslib.Quantum.pureState φ) ≤ s := by
      rw [Cslib.Quantum.traceDistance, hdecomp_mat, sub_eq_add_neg]
      have htri := Matrix.traceNorm_add_le
        ((s : ℂ) • Cslib.Quantum.pureState vp) (-((s : ℂ) • Cslib.Quantum.pureState vm))
      rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul, Matrix.traceNorm_smul,
        traceNorm_pureState vp hvp_norm, traceNorm_pureState vm hvm_norm, Complex.norm_real,
        Real.norm_of_nonneg hs_nn, mul_one] at htri
      linarith
    -- Lower bound: `s ≤ D(|ψ⟩, |φ⟩)` via effect `P = |vp⟩⟨vp|`.
    have hlb : s ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
        (Cslib.Quantum.pureState φ) := by
      have hvpvm : inner ℂ vp vm = 0 := by
        have huψ : inner ℂ u ψ = 0 := by rw [← inner_conj_symm, hψu, map_zero]
        have hω_conj : starRingEnd ℂ ω * ω = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow,
            Complex.ofReal_one]
        simp only [vp, vm, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          hψu, huψ, inner_self_eq_norm_sq_to_K, hψ, hu_norm, Complex.conj_ofReal,
          mul_zero, zero_add]
        calc (d : ℂ) * ((c : ℂ) * (1 : ℂ) ^ 2 + 0) +
              (-ω * (c : ℂ)) * (starRingEnd ℂ (ω * (d : ℂ)) * (1 : ℂ) ^ 2)
            = (c : ℂ) * (d : ℂ) - (starRingEnd ℂ ω * ω) * ((c : ℂ) * (d : ℂ)) := by
                simp only [map_mul, Complex.conj_ofReal]; ring
          _ = 0 := by rw [hω_conj]; ring
      have heval : (Cslib.Quantum.pureState vp *
          (Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ)).trace.re = s := by
        rw [hdecomp_mat, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          Cslib.Quantum.pureState_mul_self_of_norm_eq_one vp hvp_norm]
        have hmul0 : Cslib.Quantum.pureState vp * Cslib.Quantum.pureState vm = 0 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.zero_apply]
          have hsum : (∑ k : ι, Cslib.Quantum.pureState vp i k * Cslib.Quantum.pureState vm k j) =
              vp.ofLp i * inner ℂ vp vm * star (vm.ofLp j) := by
            rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Cslib.Quantum.pureState_apply, RCLike.inner_apply, Complex.star_def]
            ring
          rw [hsum, hvpvm, mul_zero, zero_mul]
        rw [hmul0, smul_zero, sub_zero, Matrix.trace_smul,
          (Cslib.Quantum.isDensityMatrix_pureState hvp_norm).trace_eq_one]
        simp
      calc s = (Cslib.Quantum.pureState vp *
              (Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ)).trace.re := heval.symm
        _ ≤ |(Cslib.Quantum.pureState vp *
              (Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ)).trace.re| := le_abs_self _
        _ ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
              (Cslib.Quantum.pureState φ) :=
            abs_re_trace_effect_sub_le_traceDistance
              (Cslib.Quantum.posSemidef_pureState vp) (pureState_le_one vp hvp_norm)
              (Cslib.Quantum.isDensityMatrix_pureState hψ)
              (Cslib.Quantum.isDensityMatrix_pureState hφ)
    exact le_antisymm hub hlb

/-- Distance from a unit state `ψ` to a stabilizer group `S` equals
$\sqrt{1 - \|P_{C(S)} \psi\|^2}$ (`main.tex:342, 405`). -/
theorem stateGroupDist_eq_sqrt_one_sub_proj {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (S : StabilizerCode (Fin n)) :
    stateGroupDist ψ S = Real.sqrt (1 - ‖S.codeSubspace.starProjection ψ‖ ^ 2) := by
  have _ : S.codeSubspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let p : QubitHilbert (Fin n) := S.codeSubspace.starProjection ψ
  have hp_mem : p ∈ S.codeSubspace := S.codeSubspace.starProjection_apply_mem ψ
  -- `S.codeSubspace` is nontrivial (`finrank = 2^(n - r) ≥ 1`), so it contains a unit vector.
  have hex_unit : ∃ φ₀ : QubitHilbert (Fin n), ‖φ₀‖ = 1 ∧ φ₀ ∈ S.codeSubspace := by
    have hpos : 0 < Module.finrank ℂ S.codeSubspace := by
      rw [S.finrank_codeSubspace]; positivity
    have _ : Nontrivial S.codeSubspace := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : S.codeSubspace)
    have hvne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, S.codeSubspace.smul_mem _ hv⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
  have hinner_eq : ∀ φ ∈ S.codeSubspace, inner ℂ ψ φ = inner ℂ p φ := by
    intro φ hφ
    have horth : inner ℂ (ψ - p) φ = 0 := by
      have hmem : ψ - p ∈ S.codeSubspaceᗮ := Submodule.sub_starProjection_mem_orthogonal ψ
      exact inner_eq_zero_symm.mp (hmem φ hφ)
    rw [inner_sub_left] at horth
    exact sub_eq_zero.mp horth
  have hmem_val : Real.sqrt (1 - ‖p‖ ^ 2) ∈
      {d : ℝ | ∃ φ : QubitHilbert (Fin n), ‖φ‖ = 1 ∧ φ ∈ S.codeSubspace ∧
        d = Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState φ)} := by
    by_cases hp0 : p = 0
    · obtain ⟨φ₀, hφ₀_norm, hφ₀_mem⟩ := hex_unit
      refine ⟨φ₀, hφ₀_norm, hφ₀_mem, ?_⟩
      rw [traceDistance_pureState hψ hφ₀_norm, hinner_eq φ₀ hφ₀_mem, hp0]
      simp
    · let φ₀ : QubitHilbert (Fin n) := ((‖p‖⁻¹ : ℝ) : ℂ) • p
      have hφ₀_norm : ‖φ₀‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
      have hφ₀_mem : φ₀ ∈ S.codeSubspace := S.codeSubspace.smul_mem _ hp_mem
      refine ⟨φ₀, hφ₀_norm, hφ₀_mem, ?_⟩
      rw [traceDistance_pureState hψ hφ₀_norm, hinner_eq φ₀ hφ₀_mem]
      have hov : ‖inner ℂ p φ₀‖ = ‖p‖ := by
        simp only [φ₀, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)), norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg p)]
        field_simp [norm_ne_zero_iff.mpr hp0]
      rw [hov]
  have hlb_all : ∀ d ∈ {d : ℝ | ∃ φ : QubitHilbert (Fin n), ‖φ‖ = 1 ∧ φ ∈ S.codeSubspace ∧
      d = Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
        (Cslib.Quantum.pureState φ)}, Real.sqrt (1 - ‖p‖ ^ 2) ≤ d := by
    rintro d ⟨φ, hφ_norm, hφ_mem, rfl⟩
    rw [traceDistance_pureState hψ hφ_norm, hinner_eq φ hφ_mem]
    refine Real.sqrt_le_sqrt ?_
    have hcs : ‖inner ℂ p φ‖ ≤ ‖p‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) p φ
      rwa [hφ_norm, mul_one] at this
    nlinarith [norm_nonneg (inner ℂ p φ), norm_nonneg p]
  rw [stateGroupDist_eq]
  exact le_antisymm (csInf_le ⟨Real.sqrt (1 - ‖p‖ ^ 2), hlb_all⟩ hmem_val)
    (le_csInf ⟨_, hmem_val⟩ hlb_all)

/-! ### 3. Gentle Measurement Lemma (`Lemma 4`) -/

private lemma posSemidef_sqrt_sub_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    (CFC.sqrt M - M).PosSemidef := by
  let S := CFC.sqrt M
  have hS0 : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hSsq : S * S = M := CFC.sqrt_mul_sqrt_self M hM0.nonneg
  have hSH : S.IsHermitian := hS0.isHermitian
  have heig_ge : ∀ i, 0 ≤ hSH.eigenvalues i := hS0.eigenvalues_nonneg
  have heig_le : ∀ i, hSH.eigenvalues i ≤ 1 := by
    intro i
    let v : ι → ℂ := hSH.eigenvectorBasis i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h := hSH.eigenvectorBasis.orthonormal.1 i
      have hsq : ∑ j : ι, ‖(hSH.eigenvectorBasis i).ofLp j‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, h, one_pow]
      rw [dotProduct]
      calc ∑ j : ι, star (v j) * v j
          = ∑ j : ι, ((‖(hSH.eigenvectorBasis i).ofLp j‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [v, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = 1 := by rw [← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    have hSv : S *ᵥ v = (hSH.eigenvalues i : ℂ) • v := hSH.mulVec_eigenvectorBasis i
    have hMv : M *ᵥ v = ((hSH.eigenvalues i : ℂ) ^ 2) • v := by
      rw [← hSsq, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_smul, hSv, smul_smul, sq]
    have hq : star v ⬝ᵥ (1 - M) *ᵥ v = ((1 - (hSH.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv, dotProduct_sub, dotProduct_smul, hv_norm,
        smul_eq_mul, mul_one]
      norm_cast
    have hnn := (Complex.le_def.mp (hM1.dotProduct_mulVec_nonneg v)).1
    rw [hq, Complex.ofReal_re, Complex.zero_re] at hnn
    nlinarith [heig_ge i]
  -- Write `S - M = U * diag(λ_i - λ_i^2) * Uᴴ` in the eigenbasis of `S`.
  let U : Matrix ι ι ℂ := hSH.eigenvectorUnitary
  have hU_spec : S = U * Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues) * Uᴴ :=
    hSH.spectral_theorem
  have hU_unit : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hSH.eigenvectorUnitary.2
  have hdiff_spec :
      S - M = U * Matrix.diagonal (fun i ↦ ((hSH.eigenvalues i - hSH.eigenvalues i ^ 2 : ℝ) : ℂ)) *
        Uᴴ := by
    have hM_spec :
        M = U * Matrix.diagonal (fun i ↦ ((hSH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [← hSsq]
      conv_lhs => rw [hU_spec]
      calc (U * Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues) * Uᴴ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues) * Uᴴ)
          = U * Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues) * (Uᴴ * U) *
              Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues) *
              Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues)) * Uᴴ := by
              rw [hU_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ ((hSH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp [sq]
    conv_lhs => rw [hU_spec, hM_spec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff_spec]
  have hdiag : (Matrix.diagonal fun i : ι ↦
      ((hSH.eigenvalues i - hSH.eigenvalues i ^ 2 : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by nlinarith [heig_ge i, heig_le i], trivial⟩
  simpa only [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U

/-- **Lemma 4 (strong pure-state form)** (`\label{lemma:gm}`, `main.tex:364-368`):
For a unit state `ψ` and effect `0 ⪯ M ⪯ I` with positive acceptance probability
$q = \mathrm{Re}\,\mathrm{tr}(M |\psi\rangle\langle\psi|) \ge 1 - \epsilon$,
$D(|\psi\rangle\langle\psi|, \frac{\sqrt{M}|\psi\rangle\langle\psi|\sqrt{M}}{q}) \le \sqrt{\epsilon}
\le 2\sqrt{\epsilon}$. -/
theorem lemma_gentle_measurement_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {ε : ℝ}
    (hq_pos : 0 < (M * Cslib.Quantum.pureState ψ).trace.re)
    (hq_ge : 1 - ε ≤ (M * Cslib.Quantum.pureState ψ).trace.re) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (postMeasureState M ψ) ≤
      2 * Real.sqrt ε := by
  let S := CFC.sqrt M
  have hS0 : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hSH : S.IsHermitian := hS0.isHermitian
  have hSsq : S * S = M := CFC.sqrt_mul_sqrt_self M hM0.nonneg
  let q : ℝ := (M * Cslib.Quantum.pureState ψ).trace.re
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (S *ᵥ ψ.ofLp)
  have hw_sq : ‖w‖ ^ 2 = q := by
    have hinner : inner ℂ w w = (M * Cslib.Quantum.pureState ψ).trace := by
      rw [trace_mul_pureState, ← hSsq, PiLp.inner_apply, PiLp.inner_apply]
      simp only [w, RCLike.inner_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, map_sum,
        map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hSij : starRingEnd ℂ (S i j) = S j i := by
        have := congrFun (congrFun hSH.eq j) i
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      rw [hSij]; ring
    have hre := congrArg Complex.re hinner
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre
    exact hre
  let ψ' : EuclideanSpace ℂ ι := (((Real.sqrt q)⁻¹ : ℝ) : ℂ) • w
  have hψ'_norm : ‖ψ'‖ = 1 := by
    have hsq : ‖ψ'‖ ^ 2 = 1 := by
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg q)), mul_pow, inv_pow,
        Real.sq_sqrt hq_pos.le, hw_sq, inv_mul_cancel₀ hq_pos.ne']
    nlinarith [norm_nonneg ψ']
  have hpost_eq : postMeasureState M ψ = Cslib.Quantum.pureState ψ' := by
    rw [postMeasureState_eq]
    ext i j
    simp only [Matrix.smul_apply, Cslib.Quantum.pureState_apply, ψ', w, PiLp.smul_apply,
      smul_eq_mul, map_mul, Complex.star_def, Complex.conj_ofReal]
    have hmat : (S * Cslib.Quantum.pureState ψ * S) i j =
        (S *ᵥ ψ.ofLp) i * starRingEnd ℂ ((S *ᵥ ψ.ofLp) j) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum, map_sum, map_mul, Complex.star_def]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hSj : S b j = starRingEnd ℂ (S j b) := by
        have := congrFun (congrFun hSH.eq b) j
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
      rw [hSj]; ring
    rw [hmat]
    have hq_inv : ((q : ℂ)⁻¹) = (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hq_pos.le, Complex.ofReal_inv]
    change (q : ℂ)⁻¹ * ((S *ᵥ ψ.ofLp) i * starRingEnd ℂ ((S *ᵥ ψ.ofLp) j)) = _
    rw [hq_inv]; ring
  have hS_ge_M : q ≤ (S * Cslib.Quantum.pureState ψ).trace.re := by
    have hnn := re_trace_mul_pureState_nonneg_of_posSemidef (posSemidef_sqrt_sub_self hM0 hM1) ψ
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
    linarith
  have hoverlap : Real.sqrt q ≤ ‖inner ℂ ψ ψ'‖ := by
    have hre_inner :
        (inner ℂ ψ ψ').re = (Real.sqrt q)⁻¹ * (S * Cslib.Quantum.pureState ψ).trace.re := by
      simp only [ψ', inner_smul_right]
      rw [← trace_mul_pureState S ψ]
      simp [Complex.mul_re]
    have hge : Real.sqrt q ≤ (inner ℂ ψ ψ').re := by
      rw [hre_inner]
      calc Real.sqrt q = (Real.sqrt q)⁻¹ * q := by
            rw [inv_mul_eq_div, eq_div_iff (Real.sqrt_ne_zero'.mpr hq_pos),
              Real.mul_self_sqrt hq_pos.le]
        _ ≤ (Real.sqrt q)⁻¹ * (S * Cslib.Quantum.pureState ψ).trace.re :=
            mul_le_mul_of_nonneg_left hS_ge_M (inv_nonneg.mpr (Real.sqrt_nonneg q))
    exact hge.trans (Complex.re_le_norm _)
  rw [hpost_eq, traceDistance_pureState hψ hψ'_norm]
  have hsq_le : 1 - ‖inner ℂ ψ ψ'‖ ^ 2 ≤ ε := by
    have h1 : q ≤ ‖inner ℂ ψ ψ'‖ ^ 2 := by
      calc q = (Real.sqrt q) ^ 2 := (Real.sq_sqrt hq_pos.le).symm
        _ ≤ ‖inner ℂ ψ ψ'‖ ^ 2 := by nlinarith [Real.sqrt_nonneg q, norm_nonneg (inner ℂ ψ ψ')]
    linarith
  calc Real.sqrt (1 - ‖inner ℂ ψ ψ'‖ ^ 2) ≤ Real.sqrt ε := Real.sqrt_le_sqrt hsq_le
    _ ≤ 2 * Real.sqrt ε := by linarith [Real.sqrt_nonneg ε]

/-- **Lemma 4** (`\label{lemma:gm}`, `main.tex:364-368`, Gentle Measurement Lemma):
For a unit state `ψ`, effect $0 \preceq M \preceq I$, and $0 \le \epsilon < 1$ with
$\mathrm{Re}\,\mathrm{tr}(M |\psi\rangle\langle\psi|) \ge 1 - \epsilon$, the post-measurement
state $\psi' = \sqrt{M}|\psi\rangle\langle\psi|\sqrt{M} / \mathrm{tr}(M|\psi\rangle\langle\psi|)$
satisfies $D(|\psi\rangle\langle\psi|, \psi') \le 2\sqrt{\epsilon}$. -/
theorem lemma_gentle_measurement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε1 : ε < 1)
    (hq : 1 - ε ≤ (M * Cslib.Quantum.pureState ψ).trace.re) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (postMeasureState M ψ) ≤
      2 * Real.sqrt ε :=
  lemma_gentle_measurement_of_pos hM0 hM1 hψ (by linarith) hq

/-! ### 4. Pauli projectors and Lemma 5 -/

theorem pauliOp_sq_eq_one_or_negOne {n : ℕ} (g : PauliOp (Fin n)) :
    g * g = 1 ∨ g * g = PauliOp.negOne := by
  have hx : (g * g).xVec = 0 := by ext q; simp [zmod2_add_self]
  have hz : (g * g).zVec = 0 := by ext q; simp [zmod2_add_self]
  have hph : (g * g).phase = 0 ∨ (g * g).phase = 2 := by
    simp only [PauliOp.phase_mul]
    have hdec : ∀ (a : ZMod 4) (b : ZMod 2),
        a + a + 2 * (b.val : ZMod 4) = 0 ∨ a + a + 2 * (b.val : ZMod 4) = 2 := by decide
    exact hdec g.phase (∑ q : Fin n, g.zVec q * g.xVec q)
  rcases hph with h0 | h2
  · left; ext q
    · simpa using h0
    · simpa using congrFun hx q
    · simpa using congrFun hz q
  · right; ext q
    · simpa using h2
    · simpa using congrFun hx q
    · simpa using congrFun hz q

theorem pauliOp_toMatrix_conjTranspose_of_sq_one {n : ℕ} {g : PauliOp (Fin n)}
    (hsq : g * g = 1) : g.toMatrixᴴ = g.toMatrix := by
  have hunit : g.toMatrixᴴ * g.toMatrix = 1 := PauliOp.toMatrix_conjTranspose_mul_self g
  have hgg : g.toMatrix * g.toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hsq, PauliOp.toMatrix_one]
  calc g.toMatrixᴴ = g.toMatrixᴴ * 1 := (Matrix.mul_one _).symm
    _ = g.toMatrixᴴ * (g.toMatrix * g.toMatrix) := by rw [hgg]
    _ = (g.toMatrixᴴ * g.toMatrix) * g.toMatrix := (Matrix.mul_assoc _ _ _).symm
    _ = g.toMatrix := by rw [hunit, Matrix.one_mul]

theorem pauliOp_toMatrix_conjTranspose_of_sq_negOne {n : ℕ} {g : PauliOp (Fin n)}
    (hsq : g * g = PauliOp.negOne) : g.toMatrixᴴ = -g.toMatrix := by
  have hunit : g.toMatrixᴴ * g.toMatrix = 1 := PauliOp.toMatrix_conjTranspose_mul_self g
  have hgg : g.toMatrix * g.toMatrix = -1 := by
    rw [← PauliOp.toMatrix_mul, hsq, PauliOp.toMatrix_negOne]
  calc g.toMatrixᴴ = -(g.toMatrixᴴ * (-1)) := by simp
    _ = -(g.toMatrixᴴ * (g.toMatrix * g.toMatrix)) := by rw [hgg]
    _ = -((g.toMatrixᴴ * g.toMatrix) * g.toMatrix) := by rw [Matrix.mul_assoc]
    _ = -g.toMatrix := by rw [hunit, Matrix.one_mul]

theorem pauliProj_isHermitian {n : ℕ} {g : PauliOp (Fin n)} (hsq : g * g = 1) :
    (pauliProj g).IsHermitian := by
  rw [pauliProj_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, pauliOp_toMatrix_conjTranspose_of_sq_one hsq]
  simp

theorem pauliProj_mul_self {n : ℕ} {g : PauliOp (Fin n)} (hsq : g * g = 1) :
    pauliProj g * pauliProj g = pauliProj g := by
  have hgg : g.toMatrix * g.toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hsq, PauliOp.toMatrix_one]
  rw [pauliProj_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hgg]
  ext i j; simp; ring

theorem pauliProj_posSemidef {n : ℕ} {g : PauliOp (Fin n)} (hsq : g * g = 1) :
    (pauliProj g).PosSemidef := by
  have hH := pauliProj_isHermitian hsq
  have hidem := pauliProj_mul_self hsq
  have heq : pauliProj g = (pauliProj g)ᴴ * pauliProj g := by rw [hH.eq, hidem]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (pauliProj g)

theorem one_sub_pauliProj_posSemidef {n : ℕ} {g : PauliOp (Fin n)} (hsq : g * g = 1) :
    (1 - pauliProj g).PosSemidef := by
  have heq : 1 - pauliProj g = pauliProj (PauliOp.negOne * g) := by
    rw [pauliProj_eq, pauliProj_eq, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.neg_mul, Matrix.one_mul, smul_eq_mul]
    ring
  rw [heq]
  refine pauliProj_posSemidef ?_
  have hcomm : PauliOp.negOne * g = g * PauliOp.negOne := by
    ext q
    · simp [add_comm]
    · simp
    · simp
  calc PauliOp.negOne * g * (PauliOp.negOne * g)
      = (PauliOp.negOne * PauliOp.negOne) * (g * g) := by
          rw [mul_assoc, ← mul_assoc g, ← hcomm]
          simp only [mul_assoc]
    _ = 1 := by
          have hneg : (PauliOp.negOne (ι := Fin n)) * PauliOp.negOne = 1 := by
            ext q
            · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
                Pi.zero_apply, PauliOp.xVec_negOne, mul_zero, Finset.sum_const_zero,
                ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one]
              decide
            · simp
            · simp
          rw [hneg, hsq, one_mul]

private lemma pauli_sq_eq_one_of_re_trace_gt_half {n : ℕ} {ψ : QubitHilbert (Fin n)}
    (hψ : ‖ψ‖ = 1) {g : PauliOp (Fin n)}
    (hgt : (1 / 2 : ℝ) < (pauliProj g * Cslib.Quantum.pureState ψ).trace.re) :
    g * g = 1 := by
  rcases pauliOp_sq_eq_one_or_negOne g with hsq | hsq
  · exact hsq
  · exfalso
    have hskew : g.toMatrixᴴ = -g.toMatrix := pauliOp_toMatrix_conjTranspose_of_sq_negOne hsq
    have htr_re0 : (g.toMatrix * Cslib.Quantum.pureState ψ).trace.re = 0 := by
      have hstar : star (g.toMatrix * Cslib.Quantum.pureState ψ).trace =
          -(g.toMatrix * Cslib.Quantum.pureState ψ).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hskew,
          (Cslib.Quantum.posSemidef_pureState ψ).isHermitian.eq, Matrix.mul_neg, Matrix.trace_neg,
          Matrix.trace_mul_comm]
      have hre := congrArg Complex.re hstar
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    have hval : (pauliProj g * Cslib.Quantum.pureState ψ).trace.re = 1 / 2 := by
      rw [pauliProj_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_add, (Cslib.Quantum.isDensityMatrix_pureState hψ).trace_eq_one]
      simp [Complex.mul_re, htr_re0]
    linarith

private lemma pauli_anticommute_of_not_commute {n : ℕ} {g h : PauliOp (Fin n)}
    (hnc : ¬ Commute g h) : g * h = PauliOp.negOne * (h * g) := by
  have hne : PauliOp.symplecticInner g.symplecticVec h.symplecticVec ≠ 0 := by
    intro h0; exact hnc ((PauliOp.commute_iff_symplecticInner_eq_zero g h).mpr h0)
  have h1 : PauliOp.symplecticInner g.symplecticVec h.symplecticVec = 1 :=
    (zmod2_cases _).resolve_left hne
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
      mul_zero, add_zero]
    have hsum : (∑ j : Fin n, g.zVec j * h.xVec j) + (∑ j : Fin n, h.zVec j * g.xVec j) = 1 := by
      rw [← Finset.sum_add_distrib, ← h1, PauliOp.symplecticInner_def]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [PauliOp.symplecticVec_apply]; ring
    have hstep : ∀ a b : ZMod 2, a + b = 1 →
        2 * (a.val : ZMod 4) = 2 + 2 * (b.val : ZMod 4) := by decide
    have h2 := hstep (∑ j : Fin n, g.zVec j * h.xVec j) (∑ j : Fin n, h.zVec j * g.xVec j) hsum
    rw [h2]; ring
  · simp [add_comm]
  · simp [add_comm]

/-- **Lemma 5** (`\label{lemma:comm}`, `main.tex:371-389`):
For any $n$-qubit unit state $\psi$ and Pauli operators $g, h \in \mathcal{G}_n$, if
$\mathrm{Re}\,\mathrm{tr}(\frac{I + g}{2}|\psi\rangle\langle\psi|) \ge 0.99$ and
$\mathrm{Re}\,\mathrm{tr}(\frac{I + h}{2}|\psi\rangle\langle\psi|) \ge 0.99$, then $g$ and $h$
commute (and in fact are Hermitian: $g^2 = h^2 = I$). -/
theorem lemma_comm {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    {g h : PauliOp (Fin n)}
    (hg : (99 / 100 : ℝ) ≤ (pauliProj g * Cslib.Quantum.pureState ψ).trace.re)
    (hh : (99 / 100 : ℝ) ≤ (pauliProj h * Cslib.Quantum.pureState ψ).trace.re) :
    Commute g h := by
  have hgsq : g * g = 1 := pauli_sq_eq_one_of_re_trace_gt_half hψ (by linarith)
  have hhsq : h * h = 1 := pauli_sq_eq_one_of_re_trace_gt_half hψ (by linarith)
  let Pg := pauliProj g
  let Ph := pauliProj h
  have hPg0 : Pg.PosSemidef := pauliProj_posSemidef hgsq
  have hPg1 : (1 - Pg).PosSemidef := one_sub_pauliProj_posSemidef hgsq
  have hPh0 : Ph.PosSemidef := pauliProj_posSemidef hhsq
  have hPh1 : (1 - Ph).PosSemidef := one_sub_pauliProj_posSemidef hhsq
  let τ := postMeasureState Ph ψ
  have hgm : Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) τ ≤ 2 * Real.sqrt (1 / 100) :=
    lemma_gentle_measurement hPh0 hPh1 hψ (by norm_num) (by linarith)
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hgm
  -- `τ` is a density matrix because `Ph` is an orthogonal projection (`CFC.sqrt Ph = Ph`).
  have hsqrtPh : CFC.sqrt Ph = Ph := by
    have := CFC.sqrt_mul_self Ph hPh0.nonneg
    rwa [pauliProj_mul_self hhsq] at this
  have hq_pos : 0 < (Ph * Cslib.Quantum.pureState ψ).trace.re := by linarith
  have hτ_dm : Cslib.Quantum.IsDensityMatrix τ := by
    refine ⟨?_, ?_⟩
    · dsimp only [τ]
      rw [postMeasureState_eq, hsqrtPh]
      have hpos : (0 : ℂ) ≤ (((Ph * Cslib.Quantum.pureState ψ).trace.re : ℝ) : ℂ)⁻¹ := by
        rw [Complex.le_def]; exact ⟨by simpa using inv_nonneg.mpr hq_pos.le, by simp⟩
      have hconj : (Ph * Cslib.Quantum.pureState ψ * Ph).PosSemidef := by
        have hPhH : Phᴴ = Ph := pauliProj_isHermitian hhsq
        have htmp := (Cslib.Quantum.posSemidef_pureState ψ).mul_mul_conjTranspose_same Ph
        rwa [hPhH] at htmp
      exact hconj.smul hpos
    · dsimp only [τ]
      rw [postMeasureState_eq, hsqrtPh, Matrix.trace_smul]
      have htr_prod : (Ph * Cslib.Quantum.pureState ψ * Ph).trace =
          (Ph * Cslib.Quantum.pureState ψ).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauliProj_mul_self hhsq]
      rw [htr_prod]
      have him : (Ph * Cslib.Quantum.pureState ψ).trace.im = 0 :=
        trace_mul_pureState_im_eq_zero_of_isHermitian (pauliProj_isHermitian hhsq) ψ
      have htr_eq : (Ph * Cslib.Quantum.pureState ψ).trace =
          ((Ph * Cslib.Quantum.pureState ψ).trace.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [smul_eq_mul]
      conv_lhs => arg 2; rw [htr_eq]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hq_pos.ne')
  have hdiff := abs_re_trace_effect_sub_le_traceDistance hPg0 hPg1
    (Cslib.Quantum.isDensityMatrix_pureState hψ) hτ_dm
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hdiff
  have hPg_τ_ge : (79 / 100 : ℝ) ≤ (Pg * τ).trace.re := by
    have := (abs_le.mp hdiff).2
    linarith
  by_contra hnc
  have hanti : g * h = PauliOp.negOne * (h * g) := pauli_anticommute_of_not_commute hnc
  have hmat_anti : g.toMatrix * h.toMatrix = -(h.toMatrix * g.toMatrix) := by
    have := congrArg PauliOp.toMatrix hanti
    simpa [PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne] using this
  have hzero_prod : Ph * g.toMatrix * Ph = 0 := by
    have hhh : h.toMatrix * h.toMatrix = 1 := by
      rw [← PauliOp.toMatrix_mul, hhsq, PauliOp.toMatrix_one]
    simp only [Ph, pauliProj_eq]
    calc (2⁻¹ : ℂ) • (1 + h.toMatrix) * g.toMatrix * ((2⁻¹ : ℂ) • (1 + h.toMatrix))
        = (4⁻¹ : ℂ) • ((1 + h.toMatrix) * (g.toMatrix * (1 + h.toMatrix))) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            congr 1; norm_num
      _ = (4⁻¹ : ℂ) • ((1 + h.toMatrix) * ((1 - h.toMatrix) * g.toMatrix)) := by
            congr 2
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hmat_anti,
              sub_eq_add_neg]
      _ = (4⁻¹ : ℂ) • (((1 + h.toMatrix) * (1 - h.toMatrix)) * g.toMatrix) := by
            rw [Matrix.mul_assoc]
      _ = 0 := by
            have h1 : (1 + h.toMatrix) * (1 - h.toMatrix) = 0 := by
              rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
                Matrix.mul_one, hhh]
              abel
            rw [h1, Matrix.zero_mul, smul_zero]
  have htr_gτ : (g.toMatrix * τ).trace = 0 := by
    dsimp only [τ]
    rw [postMeasureState_eq, hsqrtPh, Matrix.mul_smul, Matrix.trace_smul]
    have : (g.toMatrix * (Ph * Cslib.Quantum.pureState ψ * Ph)).trace = 0 := by
      calc (g.toMatrix * (Ph * Cslib.Quantum.pureState ψ * Ph)).trace
          = ((g.toMatrix * Ph) * (Cslib.Quantum.pureState ψ * Ph)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((Cslib.Quantum.pureState ψ * Ph) * (g.toMatrix * Ph)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Cslib.Quantum.pureState ψ * (Ph * g.toMatrix * Ph)).trace := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero_prod, Matrix.mul_zero, Matrix.trace_zero]
    rw [this, smul_zero]
  have hPg_τ_eq : (Pg * τ).trace.re = 1 / 2 := by
    dsimp only [Pg]
    rw [pauliProj_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_add, hτ_dm.trace_eq_one, htr_gτ, add_zero]
    simp
  linarith

/-! ### 5. Stabilizer code projector and Lemma 6 -/

/-- Product of Pauli projectors $\prod_{i=0}^{r-1} \frac{I + g_i}{2}$ for a tuple of generators
`g : Fin r → PauliOp (Fin n)` (`main.tex:397`). -/
noncomputable def stabilizerGeneratorsProj {n r : ℕ} (g : Fin r → PauliOp (Fin n)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (List.ofFn fun i : Fin r ↦ pauliProj (g i)).prod

theorem stabilizerGeneratorsProj_zero {n : ℕ} (g : Fin 0 → PauliOp (Fin n)) :
    stabilizerGeneratorsProj g = 1 := by
  simp [stabilizerGeneratorsProj]

theorem stabilizerGeneratorsProj_succ {n r : ℕ} (g : Fin (r + 1) → PauliOp (Fin n)) :
    stabilizerGeneratorsProj g = pauliProj (g 0) * stabilizerGeneratorsProj (fun i ↦ g i.succ) := by
  simp [stabilizerGeneratorsProj, List.ofFn_succ]

/-- For `r` commuting generators `g : Fin r → PauliOp (Fin n)` with `g_i^2 = I`,
$\prod_{i=0}^{r-1} \frac{I + g_i}{2} = \frac{1}{2^r} \sum_{c \in \mathbb{F}_2^r} \prod_i g_i^{c_i}$.
-/
theorem stabilizerGeneratorsProj_eq_avg_bits {n r : ℕ} (g : Fin r → PauliOp (Fin n)) :
    stabilizerGeneratorsProj g =
      (((2 : ℂ) ^ r)⁻¹) •
        ∑ c : Fin r → ZMod 2,
          ((List.ofFn fun i : Fin r ↦
            if c i = 0 then (1 : PauliOp (Fin n)) else g i).prod).toMatrix := by
  induction r with
  | zero =>
      simp [stabilizerGeneratorsProj_zero]
  | succ r ih =>
      rw [stabilizerGeneratorsProj_succ, ih (fun i ↦ g i.succ), pauliProj_eq]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_sum]
      have hcoeff : (2⁻¹ : ℂ) * ((2 : ℂ) ^ r)⁻¹ = ((2 : ℂ) ^ (r + 1))⁻¹ := by
        rw [pow_succ', mul_inv]
      rw [hcoeff]
      congr 1
      -- Split the sum over `c : Fin (r + 1) → ZMod 2` by `c 0 ∈ {0, 1}`.
      let e : (Fin (r + 1) → ZMod 2) ≃ ZMod 2 × (Fin r → ZMod 2) :=
        { toFun := fun c ↦ (c 0, fun i ↦ c i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun c ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨a, b⟩ ↦ by ext <;> rfl }
      have hrhs :
          (∑ c : Fin (r + 1) → ZMod 2,
              ((List.ofFn fun i : Fin (r + 1) ↦
                if c i = 0 then (1 : PauliOp (Fin n)) else g i).prod).toMatrix) =
            ∑ p : ZMod 2 × (Fin r → ZMod 2),
              ((if p.1 = 0 then (1 : PauliOp (Fin n)) else g 0) *
                (List.ofFn fun i : Fin r ↦ if p.2 i = 0 then 1 else g i.succ).prod).toMatrix := by
        refine Fintype.sum_equiv e _ _ fun c ↦ ?_
        simp only [e, Equiv.coe_fn_mk, List.ofFn_succ, List.prod_cons]
      rw [hrhs, Fintype.sum_prod_type]
      have hsum2 : ∀ f : ZMod 2 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
          (∑ a : ZMod 2, f a) = f 0 + f 1 := by
        intro f
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
      rw [hsum2]
      simp only [↓reduceIte, one_mul, show (1 : ZMod 2) ≠ 0 by decide, PauliOp.toMatrix_mul]

/-- For any stabilizer code `S` with independent generators `g : Fin (stabilizerRank S) → PauliOp`,
$\prod_{i} \frac{I + g_i}{2} = \frac{1}{|S|} \sum_{P \in S} P$. -/
theorem stabilizerGeneratorsProj_eq_avg_group {n r : ℕ} (S : StabilizerCode (Fin n))
    [Fintype S.stabilizer]
    (hr : stabilizerRank S = r) (g : Fin r → PauliOp (Fin n))
    (hg_mem : ∀ i, g i ∈ S.stabilizer)
    (hg_ind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec)) :
    stabilizerGeneratorsProj g =
      (((2 : ℂ) ^ r)⁻¹) • ∑ P : S.stabilizer, (P.1).toMatrix := by
  rw [stabilizerGeneratorsProj_eq_avg_bits]
  congr 1
  -- The map `c ↦ ∏_i g_i^{c_i}` is a bijection `(Fin r → ZMod 2) ≃ S.stabilizer`.
  let f : (Fin r → ZMod 2) → PauliOp (Fin n) := fun c ↦
    (List.ofFn fun i : Fin r ↦ if c i = 0 then 1 else g i).prod
  have hf_mem : ∀ c, f c ∈ S.stabilizer := by
    intro c
    have haux : ∀ {m : ℕ} (h : Fin m → PauliOp (Fin n)) (a : Fin m → ZMod 2),
        (∀ i, h i ∈ S.stabilizer) →
        (List.ofFn fun i ↦ if a i = 0 then 1 else h i).prod ∈ S.stabilizer := by
      intro m
      induction m with
      | zero => intro _ _ _; exact S.stabilizer.one_mem
      | succ m ihm =>
          intro h a hh
          rw [List.ofFn_succ, List.prod_cons]
          refine S.stabilizer.mul_mem ?_
            (ihm (fun i ↦ h i.succ) (fun i ↦ a i.succ) (fun i ↦ hh i.succ))
          split_ifs
          · exact S.stabilizer.one_mem
          · exact hh 0
    exact haux g c hg_mem
  have hf_symp : ∀ c, (f c).symplecticVec = ∑ i : Fin r, c i • (g i).symplecticVec := by
    intro c
    have haux : ∀ {m : ℕ} (h : Fin m → PauliOp (Fin n)) (a : Fin m → ZMod 2),
        (List.ofFn fun i ↦ if a i = 0 then 1 else h i).prod.symplecticVec =
          ∑ i : Fin m, a i • (h i).symplecticVec := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ m ihm =>
          intro h a
          rw [List.ofFn_succ, List.prod_cons, PauliOp.symplecticVec_mul,
            ihm (fun i ↦ h i.succ) (fun i ↦ a i.succ), Fin.sum_univ_succ]
          rcases zmod2_cases (a 0) with h0 | h0 <;> simp [h0]
    exact haux g c
  let φ : (Fin r → ZMod 2) → S.stabilizer := fun c ↦ ⟨f c, hf_mem c⟩
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ h
    have hsymp : (f c₁).symplecticVec = (f c₂).symplecticVec :=
      congrArg (fun x : S.stabilizer ↦ x.1.symplecticVec) h
    rw [hf_symp, hf_symp] at hsymp
    have hzero : ∑ i : Fin r, (c₁ i - c₂ i) • (g i).symplecticVec = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsymp, sub_self]
    have hdiff := Fintype.linearIndependent_iff.mp hg_ind (fun i ↦ c₁ i - c₂ i) hzero
    ext i; exact sub_eq_zero.mp (hdiff i)
  have hcard : Fintype.card (Fin r → ZMod 2) = Fintype.card S.stabilizer := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      natCard_stabilizer_eq_two_pow_rank, hr]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  exact Fintype.sum_bijective φ hφ_bij _ _ fun _ ↦ rfl

/-- Applying $\frac{1}{|S|} \sum_{P \in S} P$ to any state $\psi$ yields the orthogonal projection
$P_{C(S)} \psi$ onto the code subspace `S.codeSubspace`. -/
theorem stabilizerGeneratorsProj_mulVec_eq_starProjection {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) (g : Fin r → PauliOp (Fin n))
    (hg_mem : ∀ i, g i ∈ S.stabilizer)
    (hg_ind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec))
    (ψ : QubitHilbert (Fin n)) :
    WithLp.toLp 2 (stabilizerGeneratorsProj g *ᵥ ψ.ofLp) = S.codeSubspace.starProjection ψ := by
  classical
  let _ : S.codeSubspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let v : QubitHilbert (Fin n) := WithLp.toLp 2 (stabilizerGeneratorsProj g *ᵥ ψ.ofLp)
  have hv_eq : v = (((2 : ℂ) ^ r)⁻¹) • ∑ P : S.stabilizer, P.1.toLin ψ := by
    ext x
    rw [show v.ofLp = stabilizerGeneratorsProj g *ᵥ ψ.ofLp from rfl,
      stabilizerGeneratorsProj_eq_avg_group S hr g hg_mem hg_ind,
      Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    have hsum : (∑ P : S.stabilizer, P.1.toLin ψ).ofLp x =
        ∑ P : S.stabilizer, (P.1.toLin ψ).ofLp x := by
      have : ∀ (s : Finset S.stabilizer), (∑ P ∈ s, P.1.toLin ψ).ofLp x =
          ∑ P ∈ s, (P.1.toLin ψ).ofLp x := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      exact this Finset.univ
    rw [hsum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [PauliOp.toLin_def]; rfl
  have hv_mem : v ∈ S.codeSubspace := by
    rw [StabilizerCode.mem_codeSubspace_iff]
    intro Q hQ
    rw [hv_eq, map_smul, map_sum]
    congr 1
    let e : S.stabilizer ≃ S.stabilizer :=
      { toFun := fun P ↦ ⟨Q * P.1, S.stabilizer.mul_mem hQ P.2⟩
        invFun := fun P ↦ ⟨Q⁻¹ * P.1, S.stabilizer.mul_mem (S.stabilizer.inv_mem hQ) P.2⟩
        left_inv := fun P ↦ Subtype.ext (by simp)
        right_inv := fun P ↦ Subtype.ext (by simp) }
    calc ∑ P : S.stabilizer, Q.toLin (P.1.toLin ψ)
        = ∑ P : S.stabilizer, (Q * P.1).toLin ψ := by
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [PauliOp.toLin_mul, LinearMap.comp_apply]
      _ = ∑ P : S.stabilizer, P.1.toLin ψ :=
            Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hv_orth : ψ - v ∈ S.codeSubspaceᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hinner : inner ℂ u v = inner ℂ u ψ := by
      rw [hv_eq, inner_smul_right, inner_sum]
      have hterm : ∀ P : S.stabilizer, inner ℂ u (P.1.toLin ψ) = inner ℂ u ψ := by
        intro P
        have hPsq : P.1 * P.1 = 1 := S.mul_self_eq_one P.2
        have hPH : P.1.toMatrixᴴ = P.1.toMatrix := pauliOp_toMatrix_conjTranspose_of_sq_one hPsq
        have huP : P.1.toLin u = u := StabilizerCode.mem_codeSubspace_iff.mp hu P.1 P.2
        have hadj : inner ℂ u (P.1.toLin ψ) = inner ℂ (P.1.toLin u) ψ := by
          simp only [PiLp.inner_apply, PauliOp.toLin_def, RCLike.inner_apply]
          change (∑ i : Fin n → ZMod 2, (P.1.toMatrix *ᵥ ψ.ofLp) i * star (u.ofLp i)) =
            ∑ i : Fin n → ZMod 2, ψ.ofLp i * star ((P.1.toMatrix *ᵥ u.ofLp) i)
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, star_sum, star_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hPij : P.1.toMatrix j i = star (P.1.toMatrix i j) := by
            have := congrFun (congrFun hPH j) i
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hPij]; ring
        rw [hadj, huP]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ]
      have hcard : (Fintype.card S.stabilizer : ℂ) = (2 : ℂ) ^ r := by
        have h := natCard_stabilizer_eq_two_pow_rank S
        rw [Nat.card_eq_fintype_card, hr] at h
        exact_mod_cast h
      rw [nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [inner_sub_right, hinner, sub_self]
  have hproj_orth : S.codeSubspace.starProjection (ψ - v) = 0 := by
    let p' := S.codeSubspace.starProjection (ψ - v)
    have hp'_mem : p' ∈ S.codeSubspace := S.codeSubspace.starProjection_apply_mem (ψ - v)
    have h1 : inner ℂ p' (ψ - v) = 0 := hv_orth p' hp'_mem
    have h2 : inner ℂ p' ((ψ - v) - p') = 0 :=
      Submodule.sub_starProjection_mem_orthogonal (ψ - v) p' hp'_mem
    have h3 : inner ℂ p' p' = 0 := by
      rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
      exact h2
    exact inner_self_eq_zero.mp h3
  symm
  calc S.codeSubspace.starProjection ψ
      = S.codeSubspace.starProjection (v + (ψ - v)) := by rw [add_sub_cancel]
    _ = S.codeSubspace.starProjection v + S.codeSubspace.starProjection (ψ - v) := map_add _ _ _
    _ = v + 0 := by rw [Submodule.starProjection_eq_self_iff.mpr hv_mem, hproj_orth]
    _ = v := add_zero v

/-- Exact identity for the passing probability of measuring independent generators of `S`:
$\mathrm{Re}\,\mathrm{tr}\!\left(\prod_i \frac{I + g_i}{2} |\psi\rangle\langle\psi|\right)
= \|P_{C(S)} |\psi\rangle\|^2 = 1 - D(|\psi\rangle, S)^2$. -/
theorem re_trace_stabilizerGeneratorsProj {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) (g : Fin r → PauliOp (Fin n))
    (hg_mem : ∀ i, g i ∈ S.stabilizer)
    (hg_ind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec))
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    (stabilizerGeneratorsProj g * Cslib.Quantum.pureState ψ).trace.re =
      1 - stateGroupDist ψ S ^ 2 := by
  let _ : S.codeSubspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [trace_mul_pureState, stabilizerGeneratorsProj_mulVec_eq_starProjection S hr g hg_mem hg_ind ψ]
  have hre : (inner ℂ ψ (S.codeSubspace.starProjection ψ)).re =
      ‖S.codeSubspace.starProjection ψ‖ ^ 2 := by
    have horth : inner ℂ (ψ - S.codeSubspace.starProjection ψ)
        (S.codeSubspace.starProjection ψ) = 0 :=
      inner_eq_zero_symm.mp
        (Submodule.sub_starProjection_mem_orthogonal ψ _
          (S.codeSubspace.starProjection_apply_mem ψ))
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [horth, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, stateGroupDist_eq_sqrt_one_sub_proj hψ S]
  have hle : ‖S.codeSubspace.starProjection ψ‖ ≤ 1 :=
    (S.codeSubspace.norm_starProjection_apply_le ψ).trans_eq hψ
  have hsub_nn : 0 ≤ 1 - ‖S.codeSubspace.starProjection ψ‖ ^ 2 := by
    nlinarith [norm_nonneg (S.codeSubspace.starProjection ψ)]
  rw [Real.sq_sqrt hsub_nn]
  ring

/-- **Lemma 6** (`\label{lemma:dev}`, `main.tex:393-411`):
If `S` is a stabilizer group of rank `r` with independent generators `g : Fin r → PauliOp (Fin n)`
and `ψ` (`‖ψ‖ = 1`) satisfies $D(|\psi\rangle, S) > \epsilon$ ($\epsilon \ge 0$), then the
probability of measuring `+1` on all `r` generators satisfies
$\mathrm{Re}\,\mathrm{tr}\!\left(\prod_{i=0}^{r-1}\frac{I + g_i}{2}
|\psi\rangle\langle\psi|\right) < 1 - \epsilon^2$. -/
theorem lemma_dev {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) (g : Fin r → PauliOp (Fin n))
    (hg_mem : ∀ i, g i ∈ S.stabilizer)
    (hg_ind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec))
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ε < stateGroupDist ψ S) :
    (stabilizerGeneratorsProj g * Cslib.Quantum.pureState ψ).trace.re < 1 - ε ^ 2 := by
  rw [re_trace_stabilizerGeneratorsProj S hr g hg_mem hg_ind hψ]
  have hsq : ε ^ 2 < stateGroupDist ψ S ^ 2 := by nlinarith
  linarith

/-- Non-strict variant of **Lemma 6**:
if $\epsilon \le D(|\psi\rangle, S)$ ($\epsilon \ge 0$), the passing probability is
at most $1 - \epsilon^2$. -/
theorem lemma_dev_le {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) (g : Fin r → PauliOp (Fin n))
    (hg_mem : ∀ i, g i ∈ S.stabilizer)
    (hg_ind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec))
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ε ≤ stateGroupDist ψ S) :
    (stabilizerGeneratorsProj g * Cslib.Quantum.pureState ψ).trace.re ≤ 1 - ε ^ 2 := by
  rw [re_trace_stabilizerGeneratorsProj S hr g hg_mem hg_ind hψ]
  have hsq : ε ^ 2 ≤ stateGroupDist ψ S ^ 2 := by nlinarith
  linarith

end

end Papers.arxiv_2308_07014
