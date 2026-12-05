module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Yunfei Peng, Xianxin Song,
   Yuan Fang, Ling Qiu, Liang Liu, Derrick Wing Kwan Ng, Jie Xu, "Fundamental CRB-Rate Tradeoff
   in Multi-Antenna ISAC Systems with Information Multicasting and Multi-Target Sensing",
   arXiv:2307.11337 (v1), https://arxiv.org/abs/2307.11337. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11337.ScenarioIDuality

import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.Optimization.Conic.HermitianSemidefinite
import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Instances.Matrix

/-!
# Optimal Transmit Covariance for Scenario I Multicast ISAC

Formalization of Section III (`\label{thm:1}` Proposition 1 and Remark 2) and Appendix A
(`arXiv:2307.11337v1`, `MulticastISACDraftarxiv.tex`) of Ren et al., *Fundamental CRB-Rate
Tradeoff in Multi-Antenna ISAC Systems with Information Multicasting and Multi-Target Sensing*,
under standard Lean axioms.

## Main declarations

- `HasSlaterP11`, `hasSlaterP11_iff`, `hasSlaterP11_of_lt_multicastCapacity`: Slater strict
  feasibility condition and its derivation from interior multicast rates `R̄ < C₀`.
- `exists_primalOptimal_p11`: compactness-based primal attainment on `{Sx | Sx.PosDef}`.
- `exists_primalDualOptimal_of_slater`, `strongDuality_p11_of_slater`: primal-dual attainment and
  Slater strong duality.
- `proposition1_of_primalDualOptimal`, `proposition1_of_slater`,
  `proposition1_of_lt_multicastCapacity`: full-rank positive-definite optimal dual channel matrix
  `A(λ^{opt}, μ^{opt}) ≻ 0`, `0 < λ^{opt}`, and unique semi-closed-form optimal covariance
  `S_x^{opt} = U^{opt} diag((α_i^{opt})^{-1/2}) (U^{opt})ᴴ`.
- `remark2_subspace_decomposition`: orthogonal split of `S_x^{opt}` across `ker H` (dedicated
  sensing) and `range H` (ISAC communication).
- `scenarioI_slater_proposition1_witness_fin_two`: concrete non-diagonal `Fin 2` witness.

## Source correspondence

- `MulticastISACDraftarxiv.tex` (`arXiv:2307.11337v1`):
  - Section III (`MulticastISACDraftarxiv.tex:1102–1106`): `HasSlaterP11`,
    `hasSlaterP11_of_lt_multicastCapacity`, `exists_primalOptimal_p11`,
    `exists_primalDualOptimal_of_slater`, `strongDuality_p11_of_slater`.
  - Section III, Proposition 1 Eq. `(27)` (`\label{thm:1}`) and Appendix A
    (`MulticastISACDraftarxiv.tex:1965–1971`): `proposition1_of_primalDualOptimal`,
    `proposition1_of_slater`, `proposition1_of_lt_multicastCapacity`.
  - Section III, Remark 2 Eq. `(28)`–`(30)`: `remark2_subspace_decomposition`.

## Formalization notes

None for the statements proved in this module (strict positive definiteness `S_x ≻ 0` and interior
multicast rate `R̄ < C₀` ensuring Slater feasibility are stated explicitly; in Eq. `(30)`, the
paper's minor notation typo `U` for `U^{opt}` is resolved consistently via `Uopt`).
-/

public section

noncomputable section

open Complex Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2307_11337

section Helpers

variable {Nt : Type*} [Fintype Nt] [DecidableEq Nt]

private lemma unitary_h_mul' (U : unitaryGroup Nt ℂ) :
    (U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).1

private lemma unitary_mul_h' (U : unitaryGroup Nt ℂ) :
    (U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).2

private lemma spectral_evd' {A : Matrix Nt Nt ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix Nt Nt ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix Nt Nt ℂ)ᴴ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem

private lemma posDef_unitary_conj' (U : unitaryGroup Nt ℂ)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    ((U : Matrix Nt Nt ℂ)ᴴ * Sx * (U : Matrix Nt Nt ℂ)).PosDef := by
  simpa only [star_eq_conjTranspose] using
    (Unitary.isUnit_coe (U := U)).posDef_star_left_conjugate_iff.mpr hSx

private lemma invTraceC_eq_sum_eigenvalues' {B₀ : Matrix Nt Nt ℂ} (hB : B₀.PosDef) :
    invTraceC B₀ = ∑ j : Nt, (hB.isHermitian.eigenvalues j)⁻¹ := by
  let U : unitaryGroup Nt ℂ := hB.isHermitian.eigenvectorUnitary
  have hdiag : (U : Matrix Nt Nt ℂ)ᴴ * B₀ * (U : Matrix Nt Nt ℂ) =
      Matrix.diagonal fun j ↦ (hB.isHermitian.eigenvalues j : ℂ) := by
    conv_lhs => rw [spectral_evd' hB.isHermitian]
    simp only [U, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix Nt Nt ℂ)ᴴ (U : Matrix Nt Nt ℂ),
      unitary_h_mul' U, Matrix.one_mul, Matrix.mul_one]
  rw [← invTraceC_conj_unitary U B₀, hdiag, invTraceC_diagonal hB.eigenvalues_pos]

private lemma invTraceC_nonneg_of_posDef' {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosDef) :
    0 ≤ invTraceC Sx := by
  rw [invTraceC_def]; exact (RCLike.nonneg_iff.mp hSx.inv.posSemidef.trace_nonneg).1

private lemma unitary_conj_eq_diagonal' {A : Matrix Nt Nt ℂ} {U : unitaryGroup Nt ℂ}
    {α : Nt → ℝ}
    (hEVD : A = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
      (U : Matrix Nt Nt ℂ)ᴴ) :
    (U : Matrix Nt Nt ℂ)ᴴ * A * (U : Matrix Nt Nt ℂ) = Matrix.diagonal fun i ↦ (α i : ℂ) := by
  rw [hEVD]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix Nt Nt ℂ)ᴴ (U : Matrix Nt Nt ℂ),
    unitary_h_mul' U, Matrix.one_mul, Matrix.mul_one]

private lemma sqrt_two_inv_sq_complex' :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [inv_pow, h2]; norm_num

private noncomputable def fin2Hadamard' : unitaryGroup (Fin 2) ℂ := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  refine ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then r else -r) else r, ?_⟩
  rw [mem_unitaryGroup_iff']; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, r, Complex.conj_ofReal]
  · ring_nf; rw [sqrt_two_inv_sq_complex']; norm_num
  · ring_nf; rw [sqrt_two_inv_sq_complex']; norm_num

private lemma fin2Hadamard_conj_diag' (d₀ d₁ : ℝ) :
    (fin2Hadamard' : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (d₀ : ℂ) else (d₁ : ℂ)) *
      (fin2Hadamard' : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (((d₀ + d₁) / 2 : ℝ) : ℂ) else (((d₀ - d₁) / 2 : ℝ) : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fin2Hadamard', Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Complex.conj_ofReal] <;>
    ring_nf <;> rw [sqrt_two_inv_sq_complex'] <;> ring

end Helpers

/-! ### Section 6: Slater Strong Duality, Proposition 1, and Remark 2 -/

section Proposition1AndRemark2

variable {Nt K : Type*} [Fintype Nt]

/-- Slater strict feasibility condition for trace-inverse minimization under power budget `P` and
SNR threshold `Γ`: existence of `S₀ ≻ 0` with `tr(S₀) < P` and `h_k^H S₀ h_k > Γ` for all `k`. -/
def HasSlaterP11 (h : K → Nt → ℂ) (P Γ : ℝ) : Prop :=
  ∃ S₀ : Matrix Nt Nt ℂ, S₀.PosDef ∧ S₀.trace.re < P ∧ ∀ k : K, Γ < chanQuad h S₀ k

lemma hasSlaterP11_def (h : K → Nt → ℂ) (P Γ : ℝ) :
    HasSlaterP11 h P Γ =
      ∃ S₀ : Matrix Nt Nt ℂ, S₀.PosDef ∧ S₀.trace.re < P ∧ ∀ k : K, Γ < chanQuad h S₀ k := by
  rfl

@[simp, grind =]
theorem hasSlaterP11_iff {h : K → Nt → ℂ} {P Γ : ℝ} :
    HasSlaterP11 h P Γ ↔
      ∃ S₀ : Matrix Nt Nt ℂ, S₀.PosDef ∧ S₀.trace.re < P ∧ ∀ k : K, Γ < chanQuad h S₀ k :=
  (Iff.rfl)

/-- Strict interiority of the multicast rate threshold `Rbar < multicastCapacity h σSq P` under
positive noise variance `σSq > 0` and power budget `P > 0` implies
`HasSlaterP11 h P (rateToSNRThreshold σSq Rbar)`. -/
theorem hasSlaterP11_of_lt_multicastCapacity [Nonempty Nt]
    [Finite K] [Nonempty K] {h : K → Nt → ℂ} {σSq P Rbar : ℝ}
    (hσ : 0 < σSq) (hP : 0 < P) (hR : Rbar < multicastCapacity h σSq P) :
    HasSlaterP11 h P (rateToSNRThreshold σSq Rbar) := by
  classical
  let Γ := rateToSNRThreshold σSq Rbar
  have h0_mem : (0 : Matrix Nt Nt ℂ) ∈ powBudgetSet Nt P :=
    mem_powBudgetSet_iff.mpr ⟨Matrix.PosSemidef.zero, by simp [hP.le]⟩
  rw [multicastCapacity_def] at hR
  obtain ⟨_, ⟨S₁, hS₁_mem, rfl⟩, hR_lt⟩ :=
    (lt_csSup_iff (bddAbove_multicastRate_powBudgetSet h hσ P) ⟨_, ⟨0, h0_mem, rfl⟩⟩).mp hR
  obtain ⟨hS₁_psd, hS₁_tr⟩ := mem_powBudgetSet_iff.mp hS₁_mem
  have hS₁_strict : ∀ k : K, Γ < chanQuad h S₁ k := fun k ↦ by
    have hk_lt : Rbar < userRate h σSq S₁ k :=
      hR_lt.trans_le (by
        rw [multicastRate_def]
        exact csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨k, rfl⟩)
    have hsnr : 0 < 1 + multicastSNR h σSq S₁ k := by
      linarith [multicastSNR_nonneg h hσ hS₁_psd k]
    rw [userRate_def, Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hsnr,
      multicastSNR_def] at hk_lt
    have hdiv : 2 ^ Rbar - 1 < chanQuad h S₁ k / σSq := by linarith
    have hmul := (lt_div_iff₀ hσ).mp hdiv
    dsimp only [Γ]; rw [rateToSNRThreshold_def]; linarith
  let S_iso : Matrix Nt Nt ℂ := isotropicCov Nt (P / 2)
  have hiso_pd : S_iso.PosDef := isotropicCov_posDef (half_pos hP)
  have hiso_tr : S_iso.trace.re = P / 2 := isotropicCov_trace_re (P / 2)
  by_cases hΓ : Γ < 0
  · exact ⟨S_iso, hiso_pd, by linarith,
      fun k ↦ hΓ.trans_le (chanQuad_nonneg h hiso_pd.posSemidef k)⟩
  · push Not at hΓ
    let _ : Fintype K := Fintype.ofFinite K
    let f : K → ℝ := fun k ↦ (chanQuad h S₁ k - Γ) / chanQuad h S₁ k
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    have hcq_pos : ∀ k : K, 0 < chanQuad h S₁ k := fun k ↦ hΓ.trans_lt (hS₁_strict k)
    have hf_pos : 0 < f k₀ :=
      div_pos (sub_pos.mpr (hS₁_strict k₀)) (hcq_pos k₀)
    have hf_le_one : f k₀ ≤ 1 :=
      (div_le_iff₀ (hcq_pos k₀)).mpr (by linarith)
    let t : ℝ := f k₀ / 2
    have ht_pos : 0 < t := half_pos hf_pos
    have ht_lt_one : t < 1 := by dsimp only [t]; linarith
    have h1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt_one.le
    let S₀ : Matrix Nt Nt ℂ := (1 - t) • S₁ + t • S_iso
    have hS₀_pd : S₀.PosDef :=
      Matrix.PosDef.posSemidef_add (hS₁_psd.smul h1mt_nn) (hiso_pd.smul ht_pos)
    have hS₀_tr : S₀.trace.re < P := by
      simp only [S₀, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
        Complex.real_smul, Complex.re_ofReal_mul, hiso_tr]
      have hmul_le : (1 - t) * S₁.trace.re ≤ (1 - t) * P :=
        mul_le_mul_of_nonneg_left hS₁_tr h1mt_nn
      nlinarith
    refine ⟨S₀, hS₀_pd, hS₀_tr, fun k ↦ ?_⟩
    have hfk : t < f k := (half_lt_self hf_pos).trans_le (hk₀ k (Finset.mem_univ k))
    have hmul_lt : t * chanQuad h S₁ k < chanQuad h S₁ k - Γ :=
      (lt_div_iff₀ (hcq_pos k)).mp hfk
    have hiso_nn : 0 ≤ t * chanQuad h S_iso k :=
      mul_nonneg ht_pos.le (chanQuad_nonneg h hiso_pd.posSemidef k)
    rw [show chanQuad h S₀ k = (1 - t) * chanQuad h S₁ k + t * chanQuad h S_iso k from
      chanQuad_add_smul h S₁ S_iso (1 - t) t k]
    linarith

private lemma posSemidef_sub_smul_one_of_invTraceC_le [DecidableEq Nt] [Nonempty Nt]
    {S : Matrix Nt Nt ℂ} (hS : S.PosDef) {M : ℝ} (hM : invTraceC S ≤ M) :
    0 < M ∧ (S - (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ)).PosSemidef := by
  have hM_pos : 0 < M :=
    (invTraceC_eq_sum_eigenvalues' hS ▸ Finset.sum_pos
      (fun i _ ↦ inv_pos.mpr (hS.eigenvalues_pos i)) Finset.univ_nonempty).trans_le hM
  refine ⟨hM_pos, ?_⟩
  let U : unitaryGroup Nt ℂ := hS.isHermitian.eigenvectorUnitary
  let lam := hS.isHermitian.eigenvalues
  have hdiagM : Matrix.diagonal (fun _ : Nt ↦ (M⁻¹ : ℂ)) =
      (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hsub_evd : S - (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i - M⁻¹ : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by
    conv_lhs => rw [spectral_evd' hS.isHermitian,
      show (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) =
        (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun _ ↦ (M⁻¹ : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ by
        rw [hdiagM, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_mul_h' U]]
    change (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ -
        (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun _ ↦ (M⁻¹ : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ = _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j <;> simp [hij, Complex.ofReal_inv]
  rw [hsub_evd]
  refine (Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U
    (fun i ↦ lam i - M⁻¹)).mpr fun i ↦ ?_
  have hle : (lam i)⁻¹ ≤ M :=
    (Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hS.eigenvalues_pos j).le)
      (Finset.mem_univ i)).trans ((invTraceC_eq_sum_eigenvalues' hS).symm.trans_le hM)
  exact sub_nonneg.mpr ((inv_le_comm₀ (hS.eigenvalues_pos i) hM_pos).mp hle)

private lemma norm_le_trace_re_of_posDef {X : Matrix.HermFrobenius Nt} (hX : X.toMatrix.PosDef) :
    ‖X‖ ≤ X.toMatrix.trace.re := by
  classical
  let U : unitaryGroup Nt ℂ := hX.isHermitian.eigenvectorUnitary
  let lam := hX.isHermitian.eigenvalues
  have hsq : X.toMatrix * X.toMatrix =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by
    conv_lhs => rw [spectral_evd' hX.isHermitian]
    calc ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ) *
          ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ)
        = (U : Matrix Nt Nt ℂ) *
            (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
              ((U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ)) *
              Matrix.diagonal (fun i ↦ (lam i : ℂ))) * (U : Matrix Nt Nt ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ := by
            rw [unitary_h_mul' U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [sq]
  have hnorm_sq : ‖X‖ ^ 2 = ∑ i : Nt, lam i ^ 2 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_re_trace_sq, hsq, Matrix.trace_mul_cycle,
      unitary_h_mul' U, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have htr : X.toMatrix.trace.re = ∑ i : Nt, lam i := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ (hX.eigenvalues_pos i).le
  have hsum_mul : ∑ i : Nt, lam i * (∑ j : Nt, lam j) = (∑ i : Nt, lam i) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  have hsq_le : ∑ i : Nt, lam i ^ 2 ≤ (∑ i : Nt, lam i) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)) (hlam_nn i)).trans_eq
      hsum_mul
  have htr_nn : 0 ≤ X.toMatrix.trace.re := htr ▸ Finset.sum_nonneg fun i _ ↦ hlam_nn i
  rw [← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_sq htr_nn]
  exact Real.sqrt_le_sqrt (by rw [hnorm_sq, htr]; exact hsq_le)

/-- Existence of a globally optimal positive-definite covariance minimizing `invTraceC` on
`crbMinRefFeasible` whenever `Nt` is nonempty and the feasible set is nonempty. -/
theorem exists_primalOptimal_p11 [DecidableEq Nt] [Nonempty Nt] {h : K → Nt → ℂ} {P Γ : ℝ}
    (hne : (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}).Nonempty) :
    ∃ SxOpt ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef},
      IsMinOn invTraceC (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) SxOpt := by
  obtain ⟨S₀, hS₀⟩ := hne
  obtain ⟨hS₀_pd, hS₀_pow, hS₀_rate⟩ := mem_crbMinRefFeasible_iff.mp hS₀
  rw [mem_powBudgetSet_iff] at hS₀_pow
  let M : ℝ := invTraceC S₀
  have hM_le_self : invTraceC S₀ ≤ M := le_rfl
  obtain ⟨hM_pos, hS₀_lo⟩ := posSemidef_sub_smul_one_of_invTraceC_le hS₀_pd hM_le_self
  let MInvH : Matrix.HermFrobenius Nt :=
    (M⁻¹ : ℝ) • Matrix.HermFrobenius.ofIsHermitian (1 : Matrix Nt Nt ℂ) Matrix.isHermitian_one
  have hMInvH_mat : MInvH.toMatrix = (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) := by
    ext i j; simp [MInvH, Complex.real_smul]
  let C_base : Set (Matrix.HermFrobenius Nt) :=
    {X | X - MInvH ∈ ProperCone.hermPsdCone Nt ∧ X.toMatrix.trace.re ≤ P ∧
      ∀ k : K, Γ ≤ chanQuad h X.toMatrix k}
  have hC_posDef : ∀ X ∈ C_base, X.toMatrix.PosDef := fun X hX ↦ by
    have hpsd : (X.toMatrix - (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ)).PosSemidef := by
      simpa only [ProperCone.mem_hermPsdCone_iff, map_sub, hMInvH_mat] using hX.1
    have hone : ((M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ)).PosDef := by
      rw [show (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) = M⁻¹ • (1 : Matrix Nt Nt ℂ) by
        ext i j; simp [Complex.real_smul]]
      exact Matrix.PosDef.one.smul (inv_pos.mpr hM_pos)
    have hsum := Matrix.PosDef.posSemidef_add hpsd hone; rwa [sub_add_cancel] at hsum
  have hC_closed : IsClosed C_base := by
    have h1 : IsClosed {X : Matrix.HermFrobenius Nt | X - MInvH ∈ ProperCone.hermPsdCone Nt} :=
      (ProperCone.hermPsdCone Nt).isClosed.preimage (continuous_id.sub continuous_const)
    have h2 : IsClosed {X : Matrix.HermFrobenius Nt | X.toMatrix.trace.re ≤ P} :=
      isClosed_le (Complex.continuous_re.comp
        (Matrix.HermFrobenius.continuous_toMatrix.matrix_trace)) continuous_const
    have h3 : IsClosed {X : Matrix.HermFrobenius Nt | ∀ k : K, Γ ≤ chanQuad h X.toMatrix k} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le continuous_const ?_
      simp_rw [chanQuad_def]
      exact Complex.continuous_re.comp
        (continuous_const.dotProduct
          (Matrix.HermFrobenius.continuous_toMatrix.matrix_mulVec continuous_const))
    exact h1.inter (h2.inter h3)
  have hC_compact : IsCompact C_base :=
    (isCompact_closedBall (0 : Matrix.HermFrobenius Nt) P).of_isClosed_subset hC_closed
      fun X hX ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_trace_re_of_posDef (hC_posDef X hX)).trans hX.2.1
  let X₀ : Matrix.HermFrobenius Nt := Matrix.HermFrobenius.ofIsHermitian S₀ hS₀_pd.isHermitian
  have hX₀_mem : X₀ ∈ C_base := by
    refine ⟨?_, ?_, ?_⟩
    · rw [ProperCone.mem_hermPsdCone_iff, map_sub, hMInvH_mat]
      simpa only [X₀, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hS₀_lo
    · simpa only [X₀, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hS₀_pow.2
    · intro k; simpa only [X₀, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hS₀_rate k
  have hcont : ContinuousOn (fun X : Matrix.HermFrobenius Nt ↦ invTraceC X.toMatrix) C_base :=
    fun X hX ↦ by
      have hdet : X.toMatrix.det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hC_posDef X hX).isUnit)
      simp_rw [invTraceC_def]
      exact ((Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.comp
        (ContinuousAt.matrix_inv Matrix.HermFrobenius.continuous_toMatrix.continuousAt
          hdet)).continuousWithinAt
  obtain ⟨Xopt, hXopt_mem, hXopt_min⟩ := hC_compact.exists_isMinOn ⟨X₀, hX₀_mem⟩ hcont
  refine ⟨Xopt.toMatrix, mem_crbMinRefFeasible_iff.mpr
    ⟨hC_posDef Xopt hXopt_mem, mem_powBudgetSet_iff.mpr ⟨(hC_posDef Xopt hXopt_mem).posSemidef,
      hXopt_mem.2.1⟩, hXopt_mem.2.2⟩, fun S hS ↦ ?_⟩
  change invTraceC Xopt.toMatrix ≤ invTraceC S
  by_cases hMle : invTraceC S ≤ M
  · obtain ⟨hSpd, hSpow, hSrate⟩ := mem_crbMinRefFeasible_iff.mp hS
    rw [mem_powBudgetSet_iff] at hSpow
    let XS : Matrix.HermFrobenius Nt := Matrix.HermFrobenius.ofIsHermitian S hSpd.isHermitian
    have hXS_mem : XS ∈ C_base := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ProperCone.mem_hermPsdCone_iff, map_sub, hMInvH_mat]
        simpa only [XS, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using
          (posSemidef_sub_smul_one_of_invTraceC_le hSpd hMle).2
      · simpa only [XS, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hSpow.2
      · intro k; simpa only [XS, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hSrate k
    have hle_XS : invTraceC Xopt.toMatrix ≤ invTraceC XS.toMatrix := hXopt_min hXS_mem
    simpa only [XS, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hle_XS
  · push Not at hMle
    have hle₀_X : invTraceC Xopt.toMatrix ≤ invTraceC X₀.toMatrix := hXopt_min hX₀_mem
    have hle₀ : invTraceC Xopt.toMatrix ≤ M := by
      simpa only [X₀, Matrix.HermFrobenius.toMatrix_ofIsHermitian, M] using hle₀_X
    exact hle₀.trans hMle.le

/-- Under `HasSlaterP11` and nonempty `Nt`, there exists an optimal primal-dual pair attaining
`invTraceC` and `p11Dual` with zero duality gap. -/
theorem exists_primalDualOptimal_of_slater [DecidableEq Nt] [Fintype K] [Nonempty Nt]
    {h : K → Nt → ℂ} {P Γ : ℝ} (hsl : HasSlaterP11 h P Γ) :
    ∃ (SxOpt : Matrix Nt Nt ℂ) (lamOpt : ℝ) (μOpt : K → ℝ),
      SxOpt ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef} ∧
      IsMinOn invTraceC (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) SxOpt ∧
      (lamOpt, μOpt) ∈ dualFeasibleSet h ∧
      IsMaxOn (fun p ↦ p11Dual h P Γ p.1 p.2) (dualFeasibleSet h) (lamOpt, μOpt) ∧
      p11Dual h P Γ lamOpt μOpt = invTraceC SxOpt := by
  obtain ⟨S₀, hS₀_pd, hS₀_tr, hS₀_rate⟩ := hsl
  obtain ⟨SxOpt, hSx_feas, hSx_min⟩ := exists_primalOptimal_p11
    ⟨S₀, mem_crbMinRefFeasible_iff.mpr
      ⟨hS₀_pd, mem_powBudgetSet_iff.mpr ⟨hS₀_pd.posSemidef, hS₀_tr.le⟩,
        fun k ↦ (hS₀_rate k).le⟩⟩
  obtain ⟨hSx_pd, hSx_pow, hSx_rate⟩ := mem_crbMinRefFeasible_iff.mp hSx_feas
  let C : Set (Matrix.HermFrobenius Nt) := {X | X.toMatrix.PosDef}
  let f₀ : Matrix.HermFrobenius Nt → ℝ := fun X ↦ invTraceC X.toMatrix
  let g : Option K → Matrix.HermFrobenius Nt → ℝ := fun i X ↦
    match i with | none => X.toMatrix.trace.re - P | some k => Γ - chanQuad h X.toMatrix k
  have hC_conv : Convex ℝ C := fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ by
    change (a • X₁ + b • X₂).toMatrix.PosDef; rw [map_add, map_smul, map_smul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using (show X₂.toMatrix.PosDef from hX₂)
    · exact ((show X₁.toMatrix.PosDef from hX₁).smul ha_pos).add_posSemidef
        ((show X₂.toMatrix.PosDef from hX₂).posSemidef.smul hb)
  have hf₀_conv : ConvexOn ℝ C f₀ := ⟨hC_conv, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ by
    change invTraceC (a • X₁ + b • X₂).toMatrix ≤
      a • invTraceC X₁.toMatrix + b • invTraceC X₂.toMatrix
    rw [map_add, map_smul, map_smul]; exact convexOn_invTraceC.2 hX₁ hX₂ ha hb hab⟩
  have hg_conv : ∀ i : Option K, ConvexOn ℝ C (g i) := fun i ↦
    ⟨hC_conv, fun X₁ _ X₂ _ a b _ _ hab ↦ by
      cases i with
      | none =>
        simp only [g, map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
          Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul]
        calc a * X₁.toMatrix.trace.re + b * X₂.toMatrix.trace.re - P
            = a * X₁.toMatrix.trace.re + b * X₂.toMatrix.trace.re - (a + b) * P := by
                rw [hab, one_mul]
          _ ≤ a * (X₁.toMatrix.trace.re - P) + b * (X₂.toMatrix.trace.re - P) := by linarith
      | some k =>
        simp only [g, map_add, map_smul, chanQuad_add_smul, smul_eq_mul]
        calc Γ - (a * chanQuad h X₁.toMatrix k + b * chanQuad h X₂.toMatrix k)
            = (a + b) * Γ - (a * chanQuad h X₁.toMatrix k + b * chanQuad h X₂.toMatrix k) := by
                rw [hab, one_mul]
          _ ≤ a * (Γ - chanQuad h X₁.toMatrix k) + b * (Γ - chanQuad h X₂.toMatrix k) := by
                linarith⟩
  have hsl_tau : TauCeti.HasSlaterCondition C g := TauCeti.hasSlaterCondition_iff.mpr
    ⟨Matrix.HermFrobenius.ofIsHermitian S₀ hS₀_pd.isHermitian, hS₀_pd, fun i ↦ by
      cases i with
      | none => simpa [g] using sub_neg.mpr hS₀_tr
      | some k => simpa [g] using sub_neg.mpr (hS₀_rate k)⟩
  let Xopt : Matrix.HermFrobenius Nt :=
    Matrix.HermFrobenius.ofIsHermitian SxOpt hSx_pd.isHermitian
  have hX_feas_tau : Xopt ∈ TauCeti.ineqFeasibleSet C g :=
    TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨hSx_pd, fun i ↦ by
      cases i with
      | none => simpa [g, Xopt] using sub_nonpos.mpr (mem_powBudgetSet_iff.mp hSx_pow).2
      | some k => simpa [g, Xopt] using sub_nonpos.mpr (hSx_rate k)⟩
  have hX_min_tau : IsMinOn f₀ (TauCeti.ineqFeasibleSet C g) Xopt := fun X hX ↦ by
    obtain ⟨hX_pd, hX_ineq⟩ := TauCeti.mem_ineqFeasibleSet_iff.mp hX
    exact hSx_min (mem_crbMinRefFeasible_iff.mpr ⟨hX_pd,
      mem_powBudgetSet_iff.mpr ⟨hX_pd.posSemidef, by
        have h0 := hX_ineq none; dsimp [g] at h0; linarith⟩,
      fun k ↦ by have hk := hX_ineq (some k); dsimp [g] at hk; linarith⟩)
  obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    hC_conv hf₀_conv hg_conv hsl_tau hX_feas_tau hX_min_tau
  obtain ⟨_, hlam_nn, hcompl, hmin_lag⟩ :=
    TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad
  let lamOpt : ℝ := lamBar none; let μOpt : K → ℝ := fun k ↦ lamBar (some k)
  have hXopt_lag : TauCeti.ineqLagrangian f₀ g Xopt lamBar = invTraceC SxOpt := by
    rw [TauCeti.ineqLagrangian_def]
    simp only [f₀, Xopt, Matrix.HermFrobenius.toMatrix_ofIsHermitian, hcompl,
      Finset.sum_const_zero, add_zero]
  have hlb : ∀ S : Matrix Nt Nt ℂ, S.PosDef →
      invTraceC SxOpt ≤ p11Lagrangian h P Γ S lamOpt μOpt := fun S hS ↦ by
    have hle := hmin_lag (Matrix.HermFrobenius.ofIsHermitian S hS.isHermitian) hS
    rw [hXopt_lag, TauCeti.ineqLagrangian_def] at hle
    simp only [f₀, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Fintype.sum_option, g] at hle
    rw [p11Lagrangian_eq]
    linarith
  have hd_mem : (lamOpt, μOpt) ∈ dualFeasibleSet h :=
    mem_dualFeasibleSet_iff.mpr ⟨hlam_nn none, fun k ↦ hlam_nn (some k),
      dualChannelMat_posSemidef_of_bddBelow h P Γ lamOpt μOpt
        ⟨invTraceC SxOpt, by rintro _ ⟨S, hS, rfl⟩; exact hlb S hS⟩⟩
  have hstrong : p11Dual h P Γ lamOpt μOpt = invTraceC SxOpt := by
    refine le_antisymm (p11Dual_le_invTraceC hSx_feas hd_mem) ?_
    rw [p11Dual_def]
    exact le_csInf ⟨_, ⟨SxOpt, hSx_pd, rfl⟩⟩ (by rintro _ ⟨S, hS, rfl⟩; exact hlb S hS)
  refine ⟨SxOpt, lamOpt, μOpt, hSx_feas, hSx_min, hd_mem, fun p hp ↦ ?_, hstrong⟩
  change p11Dual h P Γ p.1 p.2 ≤ p11Dual h P Γ lamOpt μOpt
  rw [hstrong]; exact p11Dual_le_invTraceC hSx_feas hp

/-- Strong duality under `HasSlaterP11`:
`inf_{S ≻ 0, S ∈ F} tr(S⁻¹) = sup_{(λ, μ) ∈ D} g(λ, μ)`. -/
theorem strongDuality_p11_of_slater [DecidableEq Nt] [Fintype K] [Nonempty Nt]
    {h : K → Nt → ℂ} {P Γ : ℝ} (hsl : HasSlaterP11 h P Γ) :
    sInf (invTraceC '' crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) =
      sSup ((fun p : ℝ × (K → ℝ) ↦ p11Dual h P Γ p.1 p.2) '' dualFeasibleSet h) := by
  obtain ⟨SxOpt, lamOpt, μOpt, hfeas, hmin, hd, hmax, heq⟩ :=
    exists_primalDualOptimal_of_slater hsl
  have hp_lb : BddBelow (invTraceC '' crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact invTraceC_nonneg_of_posDef' (mem_crbMinRefFeasible_iff.mp hS).1
  have hp : sInf (invTraceC '' crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) =
      invTraceC SxOpt :=
    le_antisymm
      (csInf_le hp_lb ⟨SxOpt, hfeas, rfl⟩)
      (le_csInf ⟨invTraceC SxOpt, ⟨SxOpt, hfeas, rfl⟩⟩ (by rintro _ ⟨S, hS, rfl⟩; exact hmin hS))
  have hdu_ub :
      BddAbove ((fun p : ℝ × (K → ℝ) ↦ p11Dual h P Γ p.1 p.2) '' dualFeasibleSet h) := by
    refine ⟨invTraceC SxOpt, ?_⟩
    rintro _ ⟨p, hp', rfl⟩
    exact p11Dual_le_invTraceC hfeas hp'
  have hdu : sSup ((fun p : ℝ × (K → ℝ) ↦ p11Dual h P Γ p.1 p.2) '' dualFeasibleSet h) =
      p11Dual h P Γ lamOpt μOpt :=
    le_antisymm
      (csSup_le ⟨p11Dual h P Γ lamOpt μOpt, ⟨(lamOpt, μOpt), hd, rfl⟩⟩
        (by rintro _ ⟨p, hp', rfl⟩; exact hmax hp'))
      (le_csSup hdu_ub ⟨(lamOpt, μOpt), hd, rfl⟩)
  rw [hp, hdu, heq]

private lemma eigenvalues_apply_equivOfCardEq' [DecidableEq Nt] {A : Matrix Nt Nt ℂ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card Nt)) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Nt)) i) =
      hA.eigenvalues₀ i := by
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

private lemma rank_eq_card_non_zero_eigenvalues₀' [DecidableEq Nt] {A : Matrix Nt Nt ℂ}
    (hA : A.IsHermitian) :
    A.rank = Fintype.card {i : Fin (Fintype.card Nt) // hA.eigenvalues₀ i ≠ 0} := by
  classical
  rw [hA.rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Nt))).symm.subtypeEquiv
      fun _ ↦ by rw [← eigenvalues_apply_equivOfCardEq' hA, Equiv.apply_symm_apply])

private lemma eigenvalues₀_nonneg_of_posSemidef' [DecidableEq Nt] {A : Matrix Nt Nt ℂ}
    (hA : A.PosSemidef) (i : Fin (Fintype.card Nt)) :
    0 ≤ hA.isHermitian.eigenvalues₀ i := by
  simpa only [eigenvalues_apply_equivOfCardEq' hA.isHermitian] using
    hA.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Nt)) i)

/-- For any feasible primal-dual pair with zero duality gap (`p11Dual = invTraceC`),
`A(lamOpt, μOpt)` is positive definite of full rank `card Nt`, `0 < lamOpt`, every eigenvalue is
positive, and `SxOpt = U diag(α_i^{-1/2}) Uᴴ` for every unitary diagonalization of `A`. -/
theorem proposition1_of_primalDualOptimal [DecidableEq Nt] [Fintype K] [Nonempty Nt]
    {h : K → Nt → ℂ} {P Γ : ℝ} {SxOpt : Matrix Nt Nt ℂ} {lamOpt : ℝ} {μOpt : K → ℝ}
    (hfeas : SxOpt ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef})
    (hd : (lamOpt, μOpt) ∈ dualFeasibleSet h)
    (heq : p11Dual h P Γ lamOpt μOpt = invTraceC SxOpt) :
    (dualChannelMat h lamOpt μOpt).PosDef ∧
      (dualChannelMat h lamOpt μOpt).rank = Fintype.card Nt ∧
      0 < lamOpt ∧
      (∀ i : Fin (Fintype.card Nt),
        0 < (dualChannelMat_isHermitian h lamOpt μOpt).eigenvalues₀ i) ∧
      ∀ (U : unitaryGroup Nt ℂ) (α : Nt → ℝ),
        dualChannelMat h lamOpt μOpt =
          (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ →
        (∀ i, 0 < α i) ∧
          SxOpt = (U : Matrix Nt Nt ℂ) *
            Matrix.diagonal (fun i ↦ ((Real.sqrt (α i))⁻¹ : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ := by
  obtain ⟨hlam_nn, hμ_nn, hA_psd⟩ := mem_dualFeasibleSet_iff.mp hd
  have hSx_pd := (mem_crbMinRefFeasible_iff.mp hfeas).1
  have hlag_eq : p11Lagrangian h P Γ SxOpt lamOpt μOpt = p11Dual h P Γ lamOpt μOpt := by
    have h1 := p11Lagrangian_le_invTraceC hfeas hlam_nn hμ_nn
    have h2 : p11Dual h P Γ lamOpt μOpt ≤ p11Lagrangian h P Γ SxOpt lamOpt μOpt := by
      rw [p11Dual_def]
      exact csInf_le (bddBelow_p11Lagrangian_of_posSemidef h P Γ lamOpt μOpt hA_psd)
        ⟨SxOpt, hSx_pd, rfl⟩
    linarith
  have hA_pd : (dualChannelMat h lamOpt μOpt).PosDef := by
    by_contra hnot
    linarith [not_attained_p11Dual_of_not_posDef h P Γ lamOpt μOpt hA_psd hnot SxOpt hSx_pd]
  have hrank : (dualChannelMat h lamOpt μOpt).rank = Fintype.card Nt := by
    rw [hA_pd.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    exact Finset.card_filter_eq_iff.mpr fun i _ ↦ (hA_pd.eigenvalues_pos i).ne'
  have hlam_pos : 0 < lamOpt := by
    have hlamI_pd : ((lamOpt : ℂ) • (1 : Matrix Nt Nt ℂ)).PosDef := by
      rw [show (lamOpt : ℂ) • (1 : Matrix Nt Nt ℂ) =
          dualChannelMat h lamOpt μOpt + weightedChannelMat h μOpt by
        rw [dualChannelMat_def, weightedChannelMat_def]; abel]
      exact hA_pd.add_posSemidef (weightedChannelMat_posSemidef h hμ_nn)
    obtain ⟨i₀⟩ := ‹Nonempty Nt›
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      RCLike.re_eq_complex_re, Complex.ofReal_re] using
      (RCLike.pos_iff.mp (hlamI_pd.diag_pos (i := i₀))).1
  have heigs₀_pos : ∀ i : Fin (Fintype.card Nt),
      0 < (dualChannelMat_isHermitian h lamOpt μOpt).eigenvalues₀ i := fun i ↦ by
    have hval := hA_pd.eigenvalues_pos
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Nt)) i)
    rwa [eigenvalues_apply_equivOfCardEq' (dualChannelMat_isHermitian h lamOpt μOpt) i] at hval
  refine ⟨hA_pd, hrank, hlam_pos, heigs₀_pos, fun U α hEVD ↦ ?_⟩
  have hα_pos : ∀ i, 0 < α i := fun i ↦ by
    have hD_pd : (Matrix.diagonal fun j : Nt ↦ (α j : ℂ)).PosDef := by
      rw [← unitary_conj_eq_diagonal' hEVD]; exact posDef_unitary_conj' U hA_pd
    exact ((RCLike.pos_iff (K := ℂ)).mp (Matrix.posDef_diagonal_iff.mp hD_pd i)).1
  exact ⟨hα_pos, (p11Lagrangian_eq_p11Dual_iff h P Γ lamOpt μOpt hα_pos hEVD hSx_pd).mp hlag_eq⟩

/-- Under `HasSlaterP11`, for any dual maximizer `(lamOpt, μOpt) ∈ dualFeasibleSet h`,
`A(lamOpt, μOpt)` is positive definite of full rank `card Nt`, `0 < lamOpt`, and for every
unitary diagonalization `A = U diag(α) Uᴴ`, `p11MinimizerMat U α` is the unique positive-definite
primal minimizer of `invTraceC`. -/
theorem proposition1_of_slater [DecidableEq Nt] [Fintype K] [Nonempty Nt]
    {h : K → Nt → ℂ} {P Γ : ℝ} (hsl : HasSlaterP11 h P Γ) {lamOpt : ℝ} {μOpt : K → ℝ}
    (hd : (lamOpt, μOpt) ∈ dualFeasibleSet h)
    (hdual_max : IsMaxOn (fun p ↦ p11Dual h P Γ p.1 p.2) (dualFeasibleSet h) (lamOpt, μOpt)) :
    (dualChannelMat h lamOpt μOpt).PosDef ∧
      (dualChannelMat h lamOpt μOpt).rank = Fintype.card Nt ∧
      0 < lamOpt ∧
      (∀ i : Fin (Fintype.card Nt),
        0 < (dualChannelMat_isHermitian h lamOpt μOpt).eigenvalues₀ i) ∧
      ∀ (U : unitaryGroup Nt ℂ) (α : Nt → ℝ),
        dualChannelMat h lamOpt μOpt =
          (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ →
        (∀ i, 0 < α i) ∧
          p11MinimizerMat U α ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef} ∧
          IsMinOn invTraceC (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef})
            (p11MinimizerMat U α) ∧
          ∀ Sx : Matrix Nt Nt ℂ,
            (Sx ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef} ∧
              IsMinOn invTraceC (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) Sx) ↔
            Sx = p11MinimizerMat U α := by
  obtain ⟨S₁, lam₁, μ₁, hS₁_feas, hS₁_min, hd₁, -, hstrong₁⟩ :=
    exists_primalDualOptimal_of_slater hsl
  have hdu_ge : p11Dual h P Γ lam₁ μ₁ ≤ p11Dual h P Γ lamOpt μOpt := hdual_max hd₁
  have hdu_le : p11Dual h P Γ lamOpt μOpt ≤ invTraceC S₁ := p11Dual_le_invTraceC hS₁_feas hd
  have heq₁ : p11Dual h P Γ lamOpt μOpt = invTraceC S₁ := by linarith
  obtain ⟨hA_pd, hrank, hlam_pos, heigs₀_pos, hprop₁⟩ :=
    proposition1_of_primalDualOptimal hS₁_feas hd heq₁
  refine ⟨hA_pd, hrank, hlam_pos, heigs₀_pos, fun U α hEVD ↦ ?_⟩
  have hmin_eq : (U : Matrix Nt Nt ℂ) *
      Matrix.diagonal (fun i ↦ ((Real.sqrt (α i))⁻¹ : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ =
      p11MinimizerMat U α := by
    rw [p11MinimizerMat_def]; congr 2; ext i j; simp [Complex.ofReal_inv]
  obtain ⟨hα_pos, hS₁_eq⟩ := hprop₁ U α hEVD
  have hS₁_minMat : S₁ = p11MinimizerMat U α := hS₁_eq.trans hmin_eq
  have hfeas_min : p11MinimizerMat U α ∈
      crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef} := hS₁_minMat ▸ hS₁_feas
  have hopt_min : IsMinOn invTraceC
      (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) (p11MinimizerMat U α) :=
    hS₁_minMat ▸ hS₁_min
  refine ⟨hα_pos, hfeas_min, hopt_min, fun Sx ↦ ⟨fun ⟨hSx_feas, hSx_min⟩ ↦ ?_,
    fun hSx_eq ↦ hSx_eq ▸ ⟨hfeas_min, hopt_min⟩⟩⟩
  have hval_eq : invTraceC Sx = invTraceC S₁ := le_antisymm (hSx_min hS₁_feas) (hS₁_min hSx_feas)
  have heq_Sx : p11Dual h P Γ lamOpt μOpt = invTraceC Sx := heq₁.trans hval_eq.symm
  exact ((proposition1_of_primalDualOptimal hSx_feas hd heq_Sx).2.2.2.2 U α hEVD).2.trans hmin_eq

/-- Under `0 < σSq`, `0 < P`, and interior rate threshold `Rbar < multicastCapacity h σSq P`,
any dual maximizer `(lamOpt, μOpt)` yields a positive-definite full-rank dual channel matrix
`A(lamOpt, μOpt)`, `0 < lamOpt`, and unique semi-closed-form primal optimal covariance
`p11MinimizerMat U α` for both the SNR-threshold and rate-constrained CRB problems. -/
theorem proposition1_of_lt_multicastCapacity [DecidableEq Nt] [Fintype K] [Nonempty Nt]
    [Nonempty K] {h : K → Nt → ℂ} {σSq P Rbar : ℝ}
    (hσ : 0 < σSq) (hP : 0 < P) (hR : Rbar < multicastCapacity h σSq P)
    {lamOpt : ℝ} {μOpt : K → ℝ} (hd : (lamOpt, μOpt) ∈ dualFeasibleSet h)
    (hdual_max : IsMaxOn
      (fun p ↦ p11Dual h P (rateToSNRThreshold σSq Rbar) p.1 p.2)
      (dualFeasibleSet h) (lamOpt, μOpt)) :
    let Γ := rateToSNRThreshold σSq Rbar
    (dualChannelMat h lamOpt μOpt).PosDef ∧
      (dualChannelMat h lamOpt μOpt).rank = Fintype.card Nt ∧
      0 < lamOpt ∧
      (∀ i : Fin (Fintype.card Nt),
        0 < (dualChannelMat_isHermitian h lamOpt μOpt).eigenvalues₀ i) ∧
      ∀ (U : unitaryGroup Nt ℂ) (α : Nt → ℝ),
        dualChannelMat h lamOpt μOpt =
          (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ →
        (∀ i, 0 < α i) ∧
          p11MinimizerMat U α ∈ crbMinFeasible h σSq P Rbar {S : Matrix Nt Nt ℂ | S.PosDef} ∧
          IsMinOn invTraceC (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef})
            (p11MinimizerMat U α) ∧
          (∀ Sx : Matrix Nt Nt ℂ,
            (Sx ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef} ∧
              IsMinOn invTraceC (crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef}) Sx) ↔
            Sx = p11MinimizerMat U α) ∧
          ∀ (Nr : ℕ) (σrSq : ℝ) (L : ℕ), 0 < (Nr : ℝ) * σrSq / (L : ℝ) →
            IsMinOn (scenarioICRB Nr σrSq L)
              (crbMinFeasible h σSq P Rbar {S : Matrix Nt Nt ℂ | S.PosDef})
              (p11MinimizerMat U α) ∧
            ∀ Sx : Matrix Nt Nt ℂ,
              (Sx ∈ crbMinFeasible h σSq P Rbar {S : Matrix Nt Nt ℂ | S.PosDef} ∧
                IsMinOn (scenarioICRB Nr σrSq L)
                  (crbMinFeasible h σSq P Rbar {S : Matrix Nt Nt ℂ | S.PosDef}) Sx) ↔
              Sx = p11MinimizerMat U α := by
  dsimp only
  have hsl := hasSlaterP11_of_lt_multicastCapacity hσ hP hR
  obtain ⟨hA_pd, hrank, hlam_pos, heigs₀_pos, hprop⟩ :=
    proposition1_of_slater hsl hd hdual_max
  refine ⟨hA_pd, hrank, hlam_pos, heigs₀_pos, fun U α hEVD ↦ ?_⟩
  obtain ⟨hα_pos, hfeas_ref, hmin_ref, huniq_ref⟩ := hprop U α hEVD
  have hfeas_p1 : p11MinimizerMat U α ∈
      crbMinFeasible h σSq P Rbar {S : Matrix Nt Nt ℂ | S.PosDef} :=
    (isFeasibleP1_iff_isFeasibleP11 h hσ P Rbar (p11MinimizerMat U α)).mpr hfeas_ref
  refine ⟨hα_pos, hfeas_p1, hmin_ref, huniq_ref, fun Nr σrSq L hcoeff ↦
    ⟨(isMinOn_P1_iff_isMinOn_P11 h hσ P Rbar Nr σrSq L hcoeff (p11MinimizerMat U α)).mpr
      hmin_ref,
    fun Sx ↦ ?_⟩⟩
  rw [isFeasibleP1_iff_isFeasibleP11 h hσ P Rbar Sx,
    isMinOn_P1_iff_isMinOn_P11 h hσ P Rbar Nr σrSq L hcoeff Sx]
  exact huniq_ref Sx

/-- Orthogonal sensing-communication subspace decomposition: at any feasible primal-dual pair with
zero duality gap, `H = ∑ k, μ_k^{opt} h_k h_k^H` of rank `Ncom` admits an orthonormal basis split
`[U_sen, U_com]` of `ker H` and `range H`, decomposing `SxOpt` into equal-power dedicated sensing
`(λ^{opt})^{-1/2} U_sen U_sen^H` and communication-subspace transmission
`U_com diag((λ^{opt} - δ_j)^{-1/2}) U_com^H` with higher power on stronger combined channel
modes. -/
theorem remark2_subspace_decomposition [DecidableEq Nt] [Fintype K] [Nonempty Nt]
    {h : K → Nt → ℂ} {P Γ : ℝ} {SxOpt : Matrix Nt Nt ℂ} {lamOpt : ℝ} {μOpt : K → ℝ}
    (hfeas : SxOpt ∈ crbMinRefFeasible h P Γ {S : Matrix Nt Nt ℂ | S.PosDef})
    (hd : (lamOpt, μOpt) ∈ dualFeasibleSet h)
    (heq : p11Dual h P Γ lamOpt μOpt = invTraceC SxOpt) :
    let H := weightedChannelMat h μOpt
    let Ncom := H.rank
    let Nsen := Fintype.card Nt - Ncom
    Ncom ≤ Fintype.card Nt ∧ 0 < lamOpt ∧
      ∃ (Usen : Matrix Nt (Fin Nsen) ℂ) (Ucom : Matrix Nt (Fin Ncom) ℂ) (δ : Fin Ncom → ℝ),
        Usenᴴ * Usen = 1 ∧ Ucomᴴ * Ucom = 1 ∧ Usenᴴ * Ucom = 0 ∧
        Usen * Usenᴴ + Ucom * Ucomᴴ = 1 ∧
        Antitone δ ∧ (∀ j, 0 < δ j ∧ δ j < lamOpt) ∧
        H * Usen = 0 ∧
        H = Ucom * Matrix.diagonal (fun j ↦ (δ j : ℂ)) * Ucomᴴ ∧
        (∀ x : Nt → ℂ, H *ᵥ x = 0 ↔ ∃ c : Fin Nsen → ℂ, x = Usen *ᵥ c) ∧
        (∀ x : Nt → ℂ, (∃ y, H *ᵥ y = x) ↔ ∃ c : Fin Ncom → ℂ, x = Ucom *ᵥ c) ∧
        SxOpt = ((Real.sqrt lamOpt)⁻¹ : ℂ) • (Usen * Usenᴴ) +
          Ucom * Matrix.diagonal (fun j ↦ ((Real.sqrt (lamOpt - δ j))⁻¹ : ℂ)) * Ucomᴴ ∧
        (∀ j : Fin Ncom, (Real.sqrt lamOpt)⁻¹ < (Real.sqrt (lamOpt - δ j))⁻¹) ∧
        (∀ i j : Fin Ncom, δ i ≤ δ j →
          (Real.sqrt (lamOpt - δ i))⁻¹ ≤ (Real.sqrt (lamOpt - δ j))⁻¹) := by
  dsimp only
  obtain ⟨-, -, hlam_pos, -, hprop⟩ := proposition1_of_primalDualOptimal hfeas hd heq
  obtain ⟨-, hμ_nn, -⟩ := mem_dualFeasibleSet_iff.mp hd
  let H := weightedChannelMat h μOpt
  have hH_psd : H.PosSemidef := weightedChannelMat_posSemidef h hμ_nn
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  let Ncom := H.rank
  let Nsen := Fintype.card Nt - Ncom
  have hNcom_le : Ncom ≤ Fintype.card Nt :=
    (hH_herm.rank_eq_card_non_zero_eigs).trans_le (Fintype.card_subtype_le _)
  let σ₀ : Fin Nsen ⊕ Fin Ncom ≃ Fin (Fintype.card Nt) :=
    (Equiv.sumComm (Fin Nsen) (Fin Ncom)).trans
      (finSumFinEquiv.trans (finCongr (by rw [add_comm, Nat.sub_add_cancel hNcom_le])))
  let eCard : Fin (Fintype.card Nt) ≃ Nt :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Nt))
  let e_full : Fin Nsen ⊕ Fin Ncom ≃ Nt := σ₀.trans eCard
  let U₀ : Matrix Nt Nt ℂ := hH_herm.eigenvectorUnitary
  let U_sum : Matrix Nt (Fin Nsen ⊕ Fin Ncom) ℂ := U₀.submatrix id e_full
  let Usen : Matrix Nt (Fin Nsen) ℂ := U_sum.submatrix id Sum.inl
  let Ucom : Matrix Nt (Fin Ncom) ℂ := U_sum.submatrix id Sum.inr
  have hUsum_l : U_sumᴴ * U_sum = 1 := by
    ext p q
    have h0 := congrFun (congrFun (unitary_h_mul' hH_herm.eigenvectorUnitary) (e_full p))
      (e_full q)
    simpa only [U_sum, U₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, e_full.apply_eq_iff_eq] using h0
  have hUsum_r : U_sum * U_sumᴴ = 1 := by
    ext i j
    have h0 := congrFun (congrFun (unitary_mul_h' hH_herm.eigenvectorUnitary) i) j
    simp only [U_sum, U₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq] at h0 ⊢
    rwa [← e_full.sum_comp (fun x ↦
      (hH_herm.eigenvectorUnitary : Matrix Nt Nt ℂ) i x *
        star ((hH_herm.eigenvectorUnitary : Matrix Nt Nt ℂ) j x))] at h0
  have hUsen_orth : Usenᴴ * Usen = 1 := by
    ext j₁ j₂
    simpa only [Usen, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Sum.inl.injEq] using
      congrFun (congrFun hUsum_l (Sum.inl j₁)) (Sum.inl j₂)
  have hUcom_orth : Ucomᴴ * Ucom = 1 := by
    ext j₁ j₂
    simpa only [Ucom, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Sum.inr.injEq] using
      congrFun (congrFun hUsum_l (Sum.inr j₁)) (Sum.inr j₂)
  have hUsen_Ucom_orth : Usenᴴ * Ucom = 0 := by
    ext j₁ j₂
    simpa only [Usen, Ucom, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, Matrix.zero_apply, reduceCtorEq, ite_false] using
      congrFun (congrFun hUsum_l (Sum.inl j₁)) (Sum.inr j₂)
  have hproj_sum : Usen * Usenᴴ + Ucom * Ucomᴴ = 1 := by
    ext i j
    have h0 := congrFun (congrFun hUsum_r i) j
    simpa only [Usen, Ucom, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type] using h0
  have heig₀_zero_of_ge : ∀ i : Fin (Fintype.card Nt), Ncom ≤ i.val →
      hH_herm.eigenvalues₀ i = 0 := fun i hi ↦ by
    classical
    by_contra hne
    have hpos : 0 < hH_herm.eigenvalues₀ i :=
      lt_of_le_of_ne (eigenvalues₀_nonneg_of_posSemidef' hH_psd i) (Ne.symm hne)
    let f : Fin (i.val + 1) → {k : Fin (Fintype.card Nt) // hH_herm.eigenvalues₀ k ≠ 0} :=
      fun m ↦ ⟨⟨m.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ m.isLt) i.isLt⟩,
        (hpos.trans_le (hH_herm.eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ m.isLt)))).ne'⟩
    have hf : Function.Injective f := fun m₁ m₂ hm ↦
      Fin.ext (congrArg (fun x ↦ x.1.val) hm)
    have hcard : i.val + 1 ≤ Ncom := by
      dsimp only [Ncom]
      rw [rank_eq_card_non_zero_eigenvalues₀' hH_herm]
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    omega
  let δ : Fin Ncom → ℝ := fun j ↦
    hH_herm.eigenvalues₀ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hNcom_le⟩
  have hδ_pos : ∀ j : Fin Ncom, 0 < δ j := fun j ↦ by
    classical
    by_contra! hle
    have h0 : hH_herm.eigenvalues₀ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hNcom_le⟩ = 0 :=
      le_antisymm hle (eigenvalues₀_nonneg_of_posSemidef' hH_psd _)
    let m : ℕ := j.val
    let f : {k : Fin (Fintype.card Nt) // hH_herm.eigenvalues₀ k ≠ 0} → Fin m :=
      fun k ↦ ⟨k.1.val, lt_of_not_ge fun hk ↦ k.2 (by
        have hle_eig := hH_herm.eigenvalues₀_antitone
          (a := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hNcom_le⟩) (b := k.1) (Fin.mk_le_mk.mpr hk)
        exact le_antisymm (hle_eig.trans_eq h0)
          (eigenvalues₀_nonneg_of_posSemidef' hH_psd k.1))⟩
    have hf : Function.Injective f := fun k₁ k₂ hk ↦
      Subtype.ext (Fin.ext (congrArg (fun x : Fin m ↦ x.val) hk))
    have hcard : Fintype.card {k : Fin (Fintype.card Nt) // hH_herm.eigenvalues₀ k ≠ 0} ≤ m := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    have hrank_le : Ncom ≤ m := (rank_eq_card_non_zero_eigenvalues₀' hH_herm).trans_le hcard
    exact Nat.lt_irrefl _ (j.isLt.trans_le hrank_le)
  have hH_sum : H = U_sum * Matrix.diagonal (Sum.elim (fun _ : Fin Nsen ↦ (0 : ℂ))
      (fun j : Fin Ncom ↦ (δ j : ℂ))) * U_sumᴴ := by
    conv_lhs => rw [spectral_evd' hH_herm]
    ext i k
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← e_full.sum_comp (fun x ↦
      (hH_herm.eigenvectorUnitary : Matrix Nt Nt ℂ) i x * (hH_herm.eigenvalues x : ℂ) *
        star ((hH_herm.eigenvectorUnitary : Matrix Nt Nt ℂ) k x))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    cases p with
    | inl j =>
      have hz : hH_herm.eigenvalues (e_full (Sum.inl j)) = 0 := by
        simp only [e_full, Equiv.trans_apply, eCard]
        rw [eigenvalues_apply_equivOfCardEq' hH_herm]
        exact heig₀_zero_of_ge _ (by simp [σ₀, finSumFinEquiv])
      simp [U_sum, U₀, hz]
    | inr j =>
      have hv : hH_herm.eigenvalues (e_full (Sum.inr j)) = δ j := by
        simp only [e_full, Equiv.trans_apply, eCard]
        rw [eigenvalues_apply_equivOfCardEq' hH_herm]
        rfl
      simp [U_sum, U₀, hv]
  have hH_Ucom : H = Ucom * Matrix.diagonal (fun j ↦ (δ j : ℂ)) * Ucomᴴ := by
    rw [hH_sum]; ext i k
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type, Ucom]
  have hH_Usen : H * Usen = 0 := by
    have hUcom_Usen : Ucomᴴ * Usen = 0 := by
      have hc := congrArg Matrix.conjTranspose hUsen_Ucom_orth
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] using hc
    rw [hH_Ucom, Matrix.mul_assoc, hUcom_Usen, Matrix.mul_zero]
  let U_perm : Matrix Nt Nt ℂ := U_sum.submatrix id e_full.symm
  have hU_perm_mem : U_perm ∈ unitaryGroup Nt ℂ := by
    rw [mem_unitaryGroup_iff']; ext i j
    have h0 := congrFun (congrFun hUsum_l (e_full.symm i)) (e_full.symm j)
    simpa only [U_perm, star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, e_full.symm.apply_eq_iff_eq] using h0
  let Uopt : unitaryGroup Nt ℂ := ⟨U_perm, hU_perm_mem⟩
  let α_full : Nt → ℝ := fun k ↦
    Sum.elim (fun _ ↦ lamOpt) (fun j ↦ lamOpt - δ j) (e_full.symm k)
  have hA_evd : dualChannelMat h lamOpt μOpt =
      (Uopt : Matrix Nt Nt ℂ) * Matrix.diagonal (fun k ↦ (α_full k : ℂ)) *
        (Uopt : Matrix Nt Nt ℂ)ᴴ := by
    rw [dualChannelMat_def, ← weightedChannelMat_def]
    change (lamOpt : ℂ) • (1 : Matrix Nt Nt ℂ) - H = _
    conv_lhs => rw [← hUsum_r, hH_sum]
    ext i k
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← e_full.sum_comp (fun x ↦
      (Uopt : Matrix Nt Nt ℂ) i x * (α_full x : ℂ) * star ((Uopt : Matrix Nt Nt ℂ) k x))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    cases p with
    | inl j => simp [Uopt, U_perm, α_full, e_full.symm_apply_apply]; ring
    | inr j => simp [Uopt, U_perm, α_full, e_full.symm_apply_apply]; ring
  obtain ⟨hα_pos, hSx_evd⟩ := hprop Uopt α_full hA_evd
  have hδ_lt : ∀ j : Fin Ncom, δ j < lamOpt := fun j ↦ by
    have hp := hα_pos (e_full (Sum.inr j))
    simp only [α_full, e_full.symm_apply_apply, Sum.elim_inr, sub_pos] at hp
    exact hp
  have hSx_eq : SxOpt = ((Real.sqrt lamOpt)⁻¹ : ℂ) • (Usen * Usenᴴ) +
      Ucom * Matrix.diagonal (fun j ↦ ((Real.sqrt (lamOpt - δ j))⁻¹ : ℂ)) * Ucomᴴ := by
    rw [hSx_evd]; ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← e_full.sum_comp (fun x ↦
      (Uopt : Matrix Nt Nt ℂ) i x * ((Real.sqrt (α_full x) : ℂ))⁻¹ *
        star ((Uopt : Matrix Nt Nt ℂ) k x))]
    simp only [Fintype.sum_sum_type, Finset.mul_sum, Uopt, U_perm, α_full,
      Matrix.submatrix_apply, id_eq, e_full.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Usen, Ucom]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hker : ∀ x : Nt → ℂ, H *ᵥ x = 0 ↔ ∃ c : Fin Nsen → ℂ, x = Usen *ᵥ c := fun x ↦
    ⟨fun hx ↦ ⟨Usenᴴ *ᵥ x, by
      have hx_split : x = Usen *ᵥ (Usenᴴ *ᵥ x) + Ucom *ᵥ (Ucomᴴ *ᵥ x) := by
        simpa only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec] using
          (congrArg (· *ᵥ x) hproj_sum).symm
      have hdiag_zero : Matrix.diagonal (fun j ↦ (δ j : ℂ)) *ᵥ (Ucomᴴ *ᵥ x) = 0 := by
        have h1 : Ucom *ᵥ (Matrix.diagonal (fun j ↦ (δ j : ℂ)) *ᵥ (Ucomᴴ *ᵥ x)) = 0 := by
          have h2 : H *ᵥ x =
              Ucom *ᵥ (Matrix.diagonal (fun j ↦ (δ j : ℂ)) *ᵥ (Ucomᴴ *ᵥ x)) := by
            rw [hH_Ucom, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rwa [hx, eq_comm] at h2
        have h3 := congrArg (Ucomᴴ *ᵥ ·) h1
        rwa [Matrix.mulVec_mulVec, hUcom_orth, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
      have hUcom_x0 : Ucomᴴ *ᵥ x = 0 := by
        ext j; have hj := congrFun hdiag_zero j
        simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left (Complex.ofReal_ne_zero.mpr (hδ_pos j).ne')
      rwa [hUcom_x0, Matrix.mulVec_zero, add_zero] at hx_split⟩,
    fun ⟨c, hc⟩ ↦ by rw [hc, Matrix.mulVec_mulVec, hH_Usen, Matrix.zero_mulVec]⟩
  have hrange : ∀ x : Nt → ℂ, (∃ y, H *ᵥ y = x) ↔ ∃ c : Fin Ncom → ℂ, x = Ucom *ᵥ c := fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ ⟨Matrix.diagonal (fun j ↦ (δ j : ℂ)) *ᵥ (Ucomᴴ *ᵥ y), by
      rw [← hy, hH_Ucom, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]⟩,
    fun ⟨c, hc⟩ ↦ ⟨Ucom *ᵥ (Matrix.diagonal (fun j ↦ ((δ j)⁻¹ : ℂ)) *ᵥ c), by
      have hD_inv : Matrix.diagonal (fun j : Fin Ncom ↦ (δ j : ℂ)) *
          Matrix.diagonal (fun j : Fin Ncom ↦ ((δ j)⁻¹ : ℂ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext j; exact_mod_cast mul_inv_cancel₀ (hδ_pos j).ne'
      calc H *ᵥ (Ucom *ᵥ (Matrix.diagonal (fun j ↦ ((δ j)⁻¹ : ℂ)) *ᵥ c))
          = (Ucom * Matrix.diagonal (fun j ↦ (δ j : ℂ)) * (Ucomᴴ * Ucom) *
              Matrix.diagonal (fun j ↦ ((δ j)⁻¹ : ℂ))) *ᵥ c := by
              rw [hH_Ucom]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Ucom * (Matrix.diagonal (fun j ↦ (δ j : ℂ)) *
              Matrix.diagonal (fun j ↦ ((δ j)⁻¹ : ℂ)))) *ᵥ c := by
              rw [hUcom_orth, Matrix.mul_one, Matrix.mul_assoc]
        _ = x := by rw [hD_inv, Matrix.mul_one, hc]⟩⟩
  refine ⟨hNcom_le, hlam_pos, Usen, Ucom, δ, hUsen_orth, hUcom_orth, hUsen_Ucom_orth, hproj_sum,
    fun _ _ hj ↦ hH_herm.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj),
    fun j ↦ ⟨hδ_pos j, hδ_lt j⟩, hH_Usen, hH_Ucom, hker, hrange, hSx_eq,
    fun j ↦ inv_strictAnti₀ (Real.sqrt_pos.mpr (sub_pos.mpr (hδ_lt j)))
      (Real.sqrt_lt_sqrt (sub_pos.mpr (hδ_lt j)).le (sub_lt_self lamOpt (hδ_pos j))),
    fun i j hij ↦ inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr (hδ_lt j)))
      (Real.sqrt_le_sqrt (by linarith))⟩

end Proposition1AndRemark2

/-! ### Section 7: Concrete Non-Vacuity Witness (`Fin 2`) -/

section Witness

/-- Concrete non-diagonal `Fin 2` witness with interior rate threshold `Rbar < multicastCapacity`,
Slater strict feasibility, zero duality gap (`4 / 3`), dual optimality, positive-definite full-rank
dual channel matrix, unique primal minimizer `p11MinimizerMat`, and rank-1 weighted communication
channel. -/
theorem scenarioI_slater_proposition1_witness_fin_two :
    ∃ (h : Fin 1 → Fin 2 → ℂ) (σSq P Rbar Γ : ℝ) (SxOpt : Matrix (Fin 2) (Fin 2) ℂ)
      (lamOpt : ℝ) (μOpt : Fin 1 → ℝ),
      0 < σSq ∧ 0 < P ∧ Γ = rateToSNRThreshold σSq Rbar ∧
      Rbar < multicastCapacity h σSq P ∧
      HasSlaterP11 h P Γ ∧
      SxOpt ∈ crbMinRefFeasible h P Γ {S : Matrix (Fin 2) (Fin 2) ℂ | S.PosDef} ∧
      IsMinOn invTraceC
        (crbMinRefFeasible h P Γ {S : Matrix (Fin 2) (Fin 2) ℂ | S.PosDef}) SxOpt ∧
      (lamOpt, μOpt) ∈ dualFeasibleSet h ∧
      IsMaxOn (fun p ↦ p11Dual h P Γ p.1 p.2) (dualFeasibleSet h) (lamOpt, μOpt) ∧
      (dualChannelMat h lamOpt μOpt).PosDef ∧
      (dualChannelMat h lamOpt μOpt).rank = 2 ∧
      0 < lamOpt ∧
      p11Dual h P Γ lamOpt μOpt = invTraceC SxOpt ∧
      invTraceC SxOpt = 4 / 3 ∧
      SxOpt 0 1 ≠ 0 ∧
      (weightedChannelMat h μOpt).rank = 1 := by
  let h : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ (1 : ℂ)
  let σSq : ℝ := 2; let P : ℝ := 4; let Rbar : ℝ := 2; let Γ : ℝ := 6
  let SxOpt : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (2 : ℂ) else 1
  let lamOpt : ℝ := 1; let μOpt : Fin 1 → ℝ := fun _ ↦ 4 / 9
  let U : unitaryGroup (Fin 2) ℂ := fin2Hadamard'
  have hσ_pos : 0 < σSq := by norm_num [σSq]
  have hP_pos : 0 < P := by norm_num [P]
  have hΓ_eq : Γ = rateToSNRThreshold σSq Rbar := by
    rw [rateToSNRThreshold_def]; norm_num [Γ, σSq, Rbar]
  have hR_lt : Rbar < multicastCapacity h σSq P := by
    let S_beam : Matrix (Fin 2) (Fin 2) ℂ :=
      (2 : ℝ) • Matrix.vecMulVec (fun _ ↦ (1 : ℂ)) (star (fun _ ↦ (1 : ℂ)))
    have hSbeam_psd : S_beam.PosSemidef :=
      (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0 : ℝ) ≤ 2)
    have hSbeam_mem : S_beam ∈ powBudgetSet (Fin 2) P :=
      mem_powBudgetSet_iff.mpr ⟨hSbeam_psd, by
        simp [S_beam, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          Complex.real_smul, P]
        norm_num⟩
    have hsnr_beam : multicastSNR h σSq S_beam 0 = 4 := by
      simp [multicastSNR_def, chanQuad_def, h, S_beam, dotProduct, Matrix.mulVec,
        Matrix.vecMulVec_apply, Complex.real_smul, σSq]
      norm_num
    have hlt_u : Rbar < userRate h σSq S_beam 0 := by
      rw [userRate_def, hsnr_beam,
        Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      norm_num [Rbar]
    have hle_m : userRate h σSq S_beam 0 ≤ multicastRate h σSq S_beam :=
      (le_multicastRate_iff h σSq S_beam _).mpr fun k ↦ by fin_cases k; exact le_rfl
    have hle_c : multicastRate h σSq S_beam ≤ multicastCapacity h σSq P := by
      rw [multicastCapacity_def]
      exact le_csSup (bddAbove_multicastRate_powBudgetSet h hσ_pos P) ⟨S_beam, hSbeam_mem, rfl⟩
    exact hlt_u.trans_le (hle_m.trans hle_c)
  have hsl : HasSlaterP11 h P Γ :=
    hΓ_eq ▸ hasSlaterP11_of_lt_multicastCapacity hσ_pos hP_pos hR_lt
  have hSx_pd : SxOpt.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [SxOpt, Matrix.conjTranspose_apply])
      fun x hx ↦ ?_
    rw [show star x ⬝ᵥ SxOpt *ᵥ x = ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) by
      simp only [SxOpt, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_norm_sq, Complex.ofReal_add,
        ← Complex.mul_conj, map_add, ite_true, Fin.zero_ne_one, Fin.zero_ne_one.symm,
        ite_false]; ring,
      Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    have hx_or : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
    rcases hx_or with hx0 | hx1 <;> positivity
  have hSx_feas : SxOpt ∈ crbMinRefFeasible h P Γ {S : Matrix (Fin 2) (Fin 2) ℂ | S.PosDef} :=
    mem_crbMinRefFeasible_iff.mpr ⟨hSx_pd, mem_powBudgetSet_iff.mpr ⟨hSx_pd.posSemidef, by
      simp [SxOpt, Matrix.trace, Matrix.diag_apply, P]; norm_num⟩,
      fun k ↦ by
        simp [chanQuad_def, h, SxOpt, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Γ]; norm_num⟩
  let α : Fin 2 → ℝ := ![1 / 9, 1]
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hEVD : dualChannelMat h lamOpt μOpt =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    have h1 := fin2Hadamard_conj_diag' (1 / 9) 1
    have h2 : Matrix.diagonal (fun i : Fin 2 ↦ (α i : ℂ)) =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((1 / 9 : ℝ) : ℂ) else ((1 : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [α]
    change dualChannelMat h lamOpt μOpt =
      (fin2Hadamard' : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
        (fin2Hadamard' : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
    rw [h2, h1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [dualChannelMat_def, h, μOpt, lamOpt, Matrix.vecMulVec_apply] <;> norm_num
  have hd_mem : (lamOpt, μOpt) ∈ dualFeasibleSet h :=
    mem_dualFeasibleSet_iff.mpr ⟨by norm_num [lamOpt], fun _ ↦ by norm_num [μOpt],
      hEVD ▸ (Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U α).mpr
        (fun i ↦ (hα i).le)⟩
  have hdual_val : p11Dual h P Γ lamOpt μOpt = 4 / 3 := by
    rw [p11Dual_eq_of_unitary_evd h P Γ lamOpt μOpt (fun i ↦ (hα i).le) hEVD]
    have hsqrt9 : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, P, Γ, lamOpt, μOpt, α,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsqrt9, Real.sqrt_one]
    norm_num
  have hSx_inv_eq : invTraceC SxOpt = 4 / 3 := by
    have hSinv : SxOpt⁻¹ = Matrix.of fun i j : Fin 2 ↦
        if i = j then ((2 / 3 : ℝ) : ℂ) else ((-1 / 3 : ℝ) : ℂ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [SxOpt, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [invTraceC_def, hSinv, Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply]; norm_num
  have heq : p11Dual h P Γ lamOpt μOpt = invTraceC SxOpt := hdual_val.trans hSx_inv_eq.symm
  have hdual_max : IsMaxOn (fun p ↦ p11Dual h P Γ p.1 p.2) (dualFeasibleSet h) (lamOpt, μOpt) :=
    fun p hp ↦ (p11Dual_le_invTraceC hSx_feas hp).trans_eq heq.symm
  obtain ⟨hA_pd, hA_rank, hlam_pos, -, -⟩ :=
    proposition1_of_lt_multicastCapacity hσ_pos hP_pos hR_lt hd_mem (hΓ_eq ▸ hdual_max)
  have hH_rank : (weightedChannelMat h μOpt).rank = 1 := by
    let dH : Fin 2 → ℂ := fun i ↦ if i = 0 then ((8 / 9 : ℝ) : ℂ) else 0
    have hH_evd : weightedChannelMat h μOpt =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal dH *
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      change weightedChannelMat h μOpt =
        (fin2Hadamard' : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((8 / 9 : ℝ) : ℂ) else ((0 : ℝ) : ℂ)) *
          (fin2Hadamard' : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
      rw [fin2Hadamard_conj_diag' (8 / 9) 0]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [weightedChannelMat_def, h, μOpt, Matrix.vecMulVec_apply] <;> norm_num
    rw [hH_evd]
    have hU_det : IsUnit (U : Matrix (Fin 2) (Fin 2) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := U))
    have hUh_det : IsUnit (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ⟨⟨(U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, U, unitary_h_mul' U, unitary_mul_h' U⟩, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUh_det,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU_det,
      Matrix.rank_diagonal]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ dH i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp [dH]
    rw [Fintype.card_subtype, hfilt, Finset.card_singleton]
  exact ⟨h, σSq, P, Rbar, Γ, SxOpt, lamOpt, μOpt, hσ_pos, hP_pos, hΓ_eq, hR_lt, hsl, hSx_feas,
    fun S hS ↦ by
      change invTraceC SxOpt ≤ invTraceC S
      rw [← heq]; exact p11Dual_le_invTraceC hS hd_mem,
    hd_mem, hdual_max, hA_pd, hA_rank, hlam_pos, heq, hSx_inv_eq, by simp [SxOpt], hH_rank⟩

end Witness

end Papers.arxiv_2307_11337
