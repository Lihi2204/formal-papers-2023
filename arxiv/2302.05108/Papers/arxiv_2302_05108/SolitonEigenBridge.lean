module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.ReductionHilbertBridge
public import Papers.arxiv_2302_05108.SolitonSpectral

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Zero-Velocity Eigenmode and Hardy Projection for `N`-Solitons (Remark 4.5)

Formalizes Remark 4.5 (`preprintR.tex:779–785`) of Matsuno (`arXiv:2302.05108v1`):

- Zero velocity and zero eigenvalue for the first soliton: `v_1 = 0`, `\lambda_1 = 0`.
- Exact identity `\phi_1 = c (\tilde f - \tilde f^*) / \tilde f` with explicit normalization
  `c = -e^{{\rm i}\chi} / \sqrt{2\rho}`.
- Equivalence of `{\rm i}\phi_{1,x} + u P_+(u^*\phi_1) = 0` with the bilinear equation `(4.8b)`.
- Unconditional evaluation of the Hardy projection `P_+(u^* \phi_1)` and unconditional verification
  of `{\rm i}\phi_{1,x} + u P_+(u^*\phi_1) = 0` for both `matsunoHilbertPV` and `hilbertTransform`.
-/

namespace Papers.arxiv_2302_05108

open Complex Filter MeasureTheory Topology Matrix Finset Polynomial

public section

noncomputable section

/-- In Remark 4.5, the first soliton velocity vanishes (`v_1 = 0`). -/
theorem solitonParams_v_zero {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) : S.v 0 = 0 :=
  hS.v_zero

/-- In Remark 4.5, the associated eigenvalue vanishes (`\lambda_1 = -v_1 / 2 = 0`). -/
theorem solitonParams_lambda_zero {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) : -(S.v 0 : ℂ) / 2 = 0 := by
  simp [hS.v_zero]

/-- Remark 4.5 (`preprintR.tex:781`): `\phi_1 = c (\tilde f - \tilde f^*) / \tilde f` with
explicit normalization `c = -e^{{\rm i}\chi} / \sqrt{2\rho}`. -/
theorem nSolitonEigenPhi_zero_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    nSolitonEigenPhi S x t 0 =
      (-(Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ))) *
        ((solitonTauF S (x : ℂ) (t : ℂ) - star (solitonTauF S (x : ℂ) (t : ℂ))) /
          solitonTauF S (x : ℂ) (t : ℂ)) := by
  set F := solitonMatrixF S (x : ℂ) (t : ℂ)
  have hstar_mat : Fᵀ.map (starRingEnd ℂ) =
      F.updateRow 0 (F 0 + -(2 * Complex.I * (S.ρ : ℂ)) • Pi.single 0 1) := by
    ext j k
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.updateRow_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, F, solitonMatrixF_apply, solitonXi_apply]
    by_cases hj : j = 0
    · subst hj
      by_cases hk : k = 0
      · subst hk; simp; ring
      · have hne : (0 : Fin N) ≠ k := fun h ↦ hk h.symm
        simp only [hk, hne, ↓reduceIte, mul_zero, add_zero, map_div₀, map_neg, map_mul,
          Complex.conj_ofNat, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_neg]
        push_cast; rw [show (S.v k : ℂ) - S.v 0 = -(S.v 0 - S.v k) by ring, div_neg]; ring
    · simp only [hj, ↓reduceIte]
      by_cases hkj : k = j
      · subst hkj; simp [hj]
      · have hjk : j ≠ k := fun h ↦ hkj h.symm
        simp only [hkj, hjk, ↓reduceIte, map_div₀, map_neg, map_mul, Complex.conj_ofNat,
          Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_neg]
        push_cast; rw [show (S.v k : ℂ) - S.v j = -(S.v j - S.v k) by ring, div_neg]; ring
  have hstar_det : star (solitonTauF S (x : ℂ) (t : ℂ)) =
      solitonTauF S (x : ℂ) (t : ℂ) - (2 * Complex.I * (S.ρ : ℂ)) * F.adjugate 0 0 := by
    rw [solitonTauF_def, Complex.star_def, RingHom.map_det, ← Matrix.det_transpose]
    change (Fᵀ.map (starRingEnd ℂ)).det = F.det - (2 * Complex.I * (S.ρ : ℂ)) * F.adjugate 0 0
    rw [hstar_mat, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
      ← Matrix.adjugate_apply F 0 0]; ring
  have hρ : (S.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.rho_pos.ne'
  have hsq : (Real.sqrt (2 * S.ρ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hS.rho_pos])).ne'
  have hsq2 : (Real.sqrt (2 * S.ρ) : ℂ) ^ 2 = 2 * (S.ρ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith [hS.rho_pos])
  have hdiff_star : solitonTauF S (x : ℂ) (t : ℂ) - star (solitonTauF S (x : ℂ) (t : ℂ)) =
      2 * Complex.I * (S.ρ : ℂ) * F.adjugate 0 0 := by
    rw [hstar_det]; ring
  rw [nSolitonEigenPhi_apply, solitonG0_apply, hdiff_star]
  change -Complex.I * (Real.sqrt (2 * S.ρ) : ℂ) * Complex.exp (Complex.I * (S.χ : ℂ)) *
      F.adjugate 0 0 / solitonTauF S (x : ℂ) (t : ℂ) =
    -(Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ)) *
      (2 * Complex.I * (S.ρ : ℂ) * F.adjugate 0 0 / solitonTauF S (x : ℂ) (t : ℂ))
  rw [show 2 * Complex.I * (S.ρ : ℂ) = Complex.I * (Real.sqrt (2 * S.ρ) : ℂ) ^ 2 by
    rw [hsq2]; ring]
  field_simp [hsq]

/-- Remark 4.5 (`preprintR.tex:782–785`): substituting `\phi_1 = c(\tilde f - \tilde f^*)/\tilde f`
and `u^*` from `(4.7a)` into `{\rm i}\phi_{1,x} + u P_+(u^*\phi_1) = 0` reduces it to the
bilinear equation `(4.8b)`. -/
theorem remark4_5_phi1_eq_iff_bilinear {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (Pplus : (ℝ → ℂ) → ℝ → ℂ) {c : ℂ} (hc : c ≠ 0) (x t : ℝ)
    (hP : Pplus (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) *
        (c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ)))) x =
      -c * (star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ))) :
    Complex.I * deriv (fun y : ℝ ↦
        c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ))) x +
      nSolitonSol S (x : ℂ) (t : ℂ) * Pplus (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) *
        (c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ)))) x = 0 ↔
      Complex.I * hirotaDx (star (solitonTauF S (x : ℂ) (t : ℂ))) (solitonTauF S (x : ℂ) (t : ℂ))
          (deriv (fun y : ℝ ↦ star (solitonTauF S (y : ℂ) (t : ℂ))) x)
          (deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x) =
        -star (solitonTauG S (x : ℂ) (t : ℂ)) * solitonTauG S (x : ℂ) (t : ℂ) := by
  let f : ℝ → ℂ := fun y ↦ solitonTauF S (y : ℂ) (t : ℂ)
  let fs : ℝ → ℂ := fun y ↦ star (solitonTauF S (y : ℂ) (t : ℂ))
  have hf_ne : f x ≠ 0 := solitonTauF_ne_zero hS x t
  have hdf : HasDerivAt f (deriv f x) x :=
    (hasDerivAt_solitonTauF_x hS x t).differentiableAt.hasDerivAt
  have hdfs : HasDerivAt fs (deriv fs x) x := hdf.star.differentiableAt.hasDerivAt
  have hphi_eq : (fun y : ℝ ↦ c * ((f y - fs y) / f y)) = fun y ↦ c * (1 - fs y / f y) := by
    ext y; have hfy : f y ≠ 0 := solitonTauF_ne_zero hS y t; field_simp [hfy]
  have hphi_deriv : deriv (fun y : ℝ ↦ c * ((f y - fs y) / f y)) x =
      -c * (deriv fs x * f x - fs x * deriv f x) / f x ^ 2 := by
    rw [hphi_eq]
    have hd := (((hasDerivAt_const x (1 : ℂ)).fun_sub (hdfs.fun_div hdf hf_ne)).const_mul c).deriv
    rw [hd]; ring
  have hLHS :
      Complex.I * deriv (fun y : ℝ ↦
          c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
            solitonTauF S (y : ℂ) (t : ℂ))) x +
        nSolitonSol S (x : ℂ) (t : ℂ) * Pplus (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) *
          (c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
            solitonTauF S (y : ℂ) (t : ℂ)))) x =
      -(c / f x ^ 2) *
        (Complex.I * hirotaDx (fs x) (f x) (deriv fs x) (deriv f x) +
          star (solitonTauG S (x : ℂ) (t : ℂ)) * solitonTauG S (x : ℂ) (t : ℂ)) := by
    change Complex.I * deriv (fun y : ℝ ↦ c * ((f y - fs y) / f y)) x + _ = _
    rw [hphi_deriv, hP, nSolitonSol_def, hirotaDx_def]
    change Complex.I * (-c * (deriv fs x * f x - fs x * deriv f x) / f x ^ 2) +
        (solitonTauG S (x : ℂ) (t : ℂ) / f x) *
          (-c * (star (solitonTauG S (x : ℂ) (t : ℂ)) / f x)) = _
    field_simp [hf_ne]; ring
  rw [hLHS, mul_eq_zero]
  have hc_ne : -(c / f x ^ 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc (pow_ne_zero 2 hf_ne))
  dsimp only [f, fs] at hc_ne ⊢
  simp only [hc_ne, false_or, add_eq_zero_iff_eq_neg, neg_mul]

/-- Remark 4.5 (`preprintR.tex:782–785`): `\phi_1 = c(\tilde f - \tilde f^*) / \tilde f`
satisfies `{\rm i}\phi_{1,x} + u P_+(u^*\phi_1) = 0` for any `P_+` matching the Hardy projection
on `u^* \phi_1`. -/
theorem remark4_5_phi1_solves {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (Pplus : (ℝ → ℂ) → ℝ → ℂ) (c : ℂ) (x t : ℝ)
    (hP : Pplus (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) *
        (c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ)))) x =
      -c * (star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ))) :
    Complex.I * deriv (fun y : ℝ ↦
        c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ))) x +
      nSolitonSol S (x : ℂ) (t : ℂ) * Pplus (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) *
        (c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ)))) x = 0 := by
  by_cases hc : c = 0
  · subst hc; rw [hP]; simp
  · exact (remark4_5_phi1_eq_iff_bilinear hS Pplus hc x t hP).mpr
      (soliton_hirota_bilinear_eq2 hS x t)

/-- Remark 4.5 (`preprintR.tex:782–785`) for `nSolitonEigenPhi S · t 0` under a `P_+` hypothesis.
-/
theorem remark4_5_eigenPhi_zero_solves {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (Pplus : (ℝ → ℂ) → ℝ → ℂ) (x t : ℝ)
    (hP : Pplus (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) * nSolitonEigenPhi S y t 0) x =
      (Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ)) *
        (star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ))) :
    Complex.I * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t 0) x +
      nSolitonSol S (x : ℂ) (t : ℂ) *
        Pplus (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) * nSolitonEigenPhi S y t 0) x =
      0 := by
  let c : ℂ := -(Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ))
  have hfn_pt : ∀ y : ℝ, nSolitonEigenPhi S y t 0 =
      c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
        solitonTauF S (y : ℂ) (t : ℂ)) := fun y ↦ nSolitonEigenPhi_zero_eq hS y t
  simp_rw [hfn_pt] at hP ⊢
  rw [show (Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ)) = -c by
    dsimp only [c]; ring] at hP
  exact remark4_5_phi1_solves hS Pplus c x t hP

private lemma isOpen_solitonTauF_ne_zero' {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    IsOpen {z : ℂ | solitonTauF S z (t : ℂ) ≠ 0} := by
  have hF_cont : Continuous (fun z : ℂ ↦ solitonTauF S z (t : ℂ)) := by
    rw [show (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) = fun w ↦ (solitonTauPoly S t).eval w from
      funext fun w ↦ (eval_solitonTauPoly S t w).symm]
    exact (solitonTauPoly S t).continuous
  exact isOpen_ne.preimage hF_cont

private def solitonMatrixGPoly {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ[X] :=
  (solitonMatrixFPoly S t).updateRow 0 (fun _ ↦ 1)

private def solitonTauGPoly {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) : ℂ[X] :=
  Polynomial.C (solitonG0 S) * (solitonMatrixGPoly S t).det

private lemma eval_solitonTauGPoly {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) (z : ℂ) :
    (solitonTauGPoly S t).eval z = solitonTauG S z (t : ℂ) := by
  rw [solitonTauGPoly, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
    RingHom.map_det, solitonTauG_def, solitonMatrixG_def]
  congr 2; ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
    solitonMatrixGPoly, Matrix.updateRow_apply, solitonMatrixFPoly_apply, solitonMatrixF_apply,
    solitonXi_apply]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_zero, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    · simp [hjk]

private lemma natDegree_solitonTauGPoly_lt {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    (solitonTauGPoly S t).natDegree < N := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdet_lt : ((solitonMatrixGPoly S t).det).natDegree < N := by
    rw [Matrix.det_apply]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_)
      (Nat.sub_lt hN_pos zero_lt_one)
    let i₀ : Fin N := σ.symm 0
    have hi₀ : σ i₀ = 0 := Equiv.apply_symm_apply σ 0
    have hentry_deg (i : Fin N) : (solitonMatrixGPoly S t (σ i) i).natDegree ≤ 1 := by
      simp only [solitonMatrixGPoly, Matrix.updateRow_apply, solitonMatrixFPoly_apply]
      by_cases hσ : σ i = 0
      · simp [hσ]
      · simp only [hσ, ↓reduceIte]
        by_cases hik : σ i = i
        · simp only [hik, ↓reduceIte, add_zero]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; norm_num))
        · simp [hik]
    have hdeg0 : (solitonMatrixGPoly S t (σ i₀) i₀).natDegree = 0 := by
      simp [solitonMatrixGPoly, Matrix.updateRow_apply, hi₀]
    have hsum_le : ∑ i : Fin N, (solitonMatrixGPoly S t (σ i) i).natDegree ≤ N - 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hdeg0, zero_add]
      calc ∑ i ∈ Finset.univ.erase i₀, (solitonMatrixGPoly S t (σ i) i).natDegree
          ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum fun i _ ↦ hentry_deg i
        _ = (Finset.univ.erase i₀).card := by simp
        _ = N - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    exact (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_prod_le Finset.univ _).trans hsum_le)
  exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hdet_lt

private lemma exists_norm_poly_div_solitonTauF_le {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) (p : ℂ[X]) (hp : p.natDegree < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im →
      ‖p.eval z / solitonTauF S z (t : ℂ)‖ ≤ C ∧
      ‖z‖ * ‖p.eval z / solitonTauF S z (t : ℂ)‖ ≤ C := by
  obtain ⟨r, hr, hfac⟩ := exists_solitonTauF_roots hS t
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun m ↦ -(r m).im
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun m _ ↦ neg_pos.mpr (hr m)
  let R₀ : ℝ := 2 * (1 + ∑ m : Fin N, ‖r m‖)
  have hR₀_ge : 2 ≤ R₀ := by
    have : 0 ≤ ∑ m : Fin N, ‖r m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let A_p : ℝ := ∑ k ∈ Finset.range N, ‖p.coeff k‖
  have hA_nonneg : 0 ≤ A_p := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hp_eval_bd (z : ℂ) (hz1 : 1 ≤ ‖z‖) : ‖z‖ * ‖p.eval z‖ ≤ A_p * ‖z‖ ^ N := by
    have hsum_eq : p.eval z = ∑ k ∈ Finset.range N, p.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hp)) fun k hk hkn ↦ ?_
      have hk_gt : p.natDegree < k := by
        rw [Finset.mem_range] at hk hkn
        omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt]
    rw [hsum_eq]
    calc ‖z‖ * ‖∑ k ∈ Finset.range N, p.coeff k * z ^ k‖
        ≤ ‖z‖ * ∑ k ∈ Finset.range N, ‖p.coeff k‖ * ‖z‖ ^ k := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (norm_nonneg z)
          exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow]
      _ = ∑ k ∈ Finset.range N, ‖p.coeff k‖ * ‖z‖ ^ (k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      _ ≤ ∑ k ∈ Finset.range N, ‖p.coeff k‖ * ‖z‖ ^ N := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_right₀ hz1 (Finset.mem_range.mp hk)
      _ = A_p * ‖z‖ ^ N := by rw [← Finset.sum_mul]
  let B_cp : ℝ := ∑ k ∈ Finset.range N, ‖p.coeff k‖ * R₀ ^ k
  have hp_cp_bd (z : ℂ) (hz : ‖z‖ ≤ R₀) : ‖p.eval z‖ ≤ B_cp := by
    have hsum_eq : p.eval z = ∑ k ∈ Finset.range N, p.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hp)) fun k hk hkn ↦ ?_
      have hk_gt : p.natDegree < k := by rw [Finset.mem_range] at hk hkn; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt]
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_nonneg _)
  let C : ℝ := max (2 ^ N * A_p) (max (B_cp / δ ^ N) (R₀ * B_cp / δ ^ N))
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun z hz ↦ ?_⟩
  have hden_ge_δ : δ ^ N ≤ ‖solitonTauF S z (t : ℂ)‖ := by
    rw [hfac z, norm_prod]
    calc δ ^ N = ∏ _m : Fin N, δ := by simp
      _ ≤ ∏ m : Fin N, ‖z - r m‖ := Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) fun m _ ↦
          (Finset.inf'_le _ (Finset.mem_univ m)).trans
            (le_trans (by rw [Complex.sub_im]; exact le_trans (by linarith) (le_abs_self _))
              (Complex.abs_im_le_norm _))
  by_cases hz_big : R₀ ≤ ‖z‖
  · have hz1 : 1 ≤ ‖z‖ := by linarith
    have hden_big : (‖z‖ / 2) ^ N ≤ ‖solitonTauF S z (t : ℂ)‖ := by
      rw [hfac z, norm_prod]
      calc (‖z‖ / 2) ^ N = ∏ _m : Fin N, (‖z‖ / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ m : Fin N, ‖z - r m‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m _ ↦ by
              have hrm : ‖r m‖ ≤ R₀ / 2 := by
                have hle : ‖r m‖ ≤ ∑ l : Fin N, ‖r l‖ :=
                  Finset.single_le_sum (fun l _ ↦ norm_nonneg (r l)) (Finset.mem_univ m)
                dsimp only [R₀]; linarith
              have htri := norm_sub_norm_le z (r m)
              linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hden_pos : 0 < (‖z‖ / 2) ^ N := by positivity
    have h1 : ‖z‖ * ‖p.eval z / solitonTauF S z (t : ℂ)‖ ≤ 2 ^ N * A_p := by
      rw [norm_div, mul_div_assoc']
      calc ‖z‖ * ‖p.eval z‖ / ‖solitonTauF S z (t : ℂ)‖
          ≤ (A_p * ‖z‖ ^ N) / (‖z‖ / 2) ^ N :=
            div_le_div₀ (by positivity) (hp_eval_bd z hz1) hden_pos hden_big
        _ = 2 ^ N * A_p := by rw [div_pow]; field_simp [hz_pos.ne']
    have h0 : ‖p.eval z / solitonTauF S z (t : ℂ)‖ ≤ 2 ^ N * A_p := by
      calc ‖p.eval z / solitonTauF S z (t : ℂ)‖
          ≤ ‖z‖ * ‖p.eval z / solitonTauF S z (t : ℂ)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hz1
        _ ≤ 2 ^ N * A_p := h1
    exact ⟨h0.trans (le_max_left _ _), h1.trans (le_max_left _ _)⟩
  · push Not at hz_big
    have h0 : ‖p.eval z / solitonTauF S z (t : ℂ)‖ ≤ B_cp / δ ^ N := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) (hp_cp_bd z hz_big.le) (pow_pos hδ_pos N) hden_ge_δ
    have h1 : ‖z‖ * ‖p.eval z / solitonTauF S z (t : ℂ)‖ ≤ R₀ * B_cp / δ ^ N := by
      rw [show R₀ * B_cp / δ ^ N = R₀ * (B_cp / δ ^ N) by ring]
      exact mul_le_mul hz_big.le h0 (norm_nonneg _) (by positivity)
    exact ⟨h0.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h1.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma hasMatsunoHilbertPVAt_nSoliton {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x
      (Complex.I * nSolitonSol S (x : ℂ) (t : ℂ)) := by
  let g : ℂ → ℂ := fun z ↦ nSolitonSol S z (t : ℂ)
  obtain ⟨C, _, hC⟩ := exists_norm_poly_div_solitonTauF_le hS t (solitonTauGPoly S t)
    (natDegree_solitonTauGPoly_lt S t)
  have hg_eq (z : ℂ) : g z = (solitonTauGPoly S t).eval z / solitonTauF S z (t : ℂ) := by
    simp [g, eval_solitonTauGPoly]
  have hG_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (solitonTauGPoly S t).eval z) Set.univ :=
    (solitonTauGPoly S t).differentiable.differentiableOn
  have hF_diff : DifferentiableOn ℂ (fun z : ℂ ↦ solitonTauF S z (t : ℂ)) Set.univ := fun z _ ↦ by
    rw [show (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) = fun w ↦ (solitonTauPoly S t).eval w from
      funext fun w ↦ (eval_solitonTauPoly S t w).symm]
    exact (solitonTauPoly S t).differentiable z |>.differentiableWithinAt
  have hg_diff_on : DifferentiableOn ℂ g {z : ℂ | solitonTauF S z (t : ℂ) ≠ 0} :=
    ((hG_diff.mono (Set.subset_univ _)).div (hF_diff.mono (Set.subset_univ _)) fun _ hz ↦ hz).congr
      fun z _ ↦ hg_eq z
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im} :=
    hg_diff_on.continuousOn.mono fun z hz ↦ solitonTauF_ne_zero_of_im_nonneg hS hz t
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} :=
    hg_diff_on.mono fun z hz ↦ solitonTauF_ne_zero_of_im_nonneg hS (le_of_lt hz) t
  have hg_at : DifferentiableAt ℂ g (x : ℂ) :=
    hg_diff_on.differentiableAt ((isOpen_solitonTauF_ne_zero' S t).mem_nhds
      (solitonTauF_ne_zero_of_im_nonneg hS (by simp) t))
  exact hasMatsunoHilbertPVAt_of_decay_upperHalfPlane hg_cont hg_diff hg_at
    ⟨C, fun z hz ↦ by simpa only [hg_eq] using (hC z hz).2⟩

private lemma hasMatsunoHilbertPVAt_nSoliton_conj_over_tauF {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasMatsunoHilbertPVAt
      (fun y : ℝ ↦ star (solitonTauG S (y : ℂ) (t : ℂ)) / solitonTauF S (y : ℂ) (t : ℂ)) x
      (Complex.I * (star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ))) := by
  let p : ℂ[X] := (solitonTauGPoly S t).map (starRingEnd ℂ)
  have hp_deg : p.natDegree < N :=
    (Polynomial.natDegree_map_le).trans_lt (natDegree_solitonTauGPoly_lt S t)
  obtain ⟨C, _, hC⟩ := exists_norm_poly_div_solitonTauF_le hS t p hp_deg
  let g : ℂ → ℂ := fun z ↦ p.eval z / solitonTauF S z (t : ℂ)
  have hp_real (y : ℝ) : p.eval (y : ℂ) = star (solitonTauG S (y : ℂ) (t : ℂ)) := by
    rw [← eval_solitonTauGPoly S t (y : ℂ), Complex.star_def, Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hp_diff : DifferentiableOn ℂ (fun z : ℂ ↦ p.eval z) Set.univ :=
    p.differentiable.differentiableOn
  have hF_diff : DifferentiableOn ℂ (fun z : ℂ ↦ solitonTauF S z (t : ℂ)) Set.univ := fun z _ ↦ by
    rw [show (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) = fun w ↦ (solitonTauPoly S t).eval w from
      funext fun w ↦ (eval_solitonTauPoly S t w).symm]
    exact (solitonTauPoly S t).differentiable z |>.differentiableWithinAt
  have hg_diff_on : DifferentiableOn ℂ g {z : ℂ | solitonTauF S z (t : ℂ) ≠ 0} :=
    (hp_diff.mono (Set.subset_univ _)).div (hF_diff.mono (Set.subset_univ _)) fun _ hz ↦ hz
  have hres := hasMatsunoHilbertPVAt_of_decay_upperHalfPlane
    (hg_diff_on.continuousOn.mono fun z hz ↦ solitonTauF_ne_zero_of_im_nonneg hS hz t)
    (hg_diff_on.mono fun z hz ↦ solitonTauF_ne_zero_of_im_nonneg hS (le_of_lt hz) t)
    (hg_diff_on.differentiableAt ((isOpen_solitonTauF_ne_zero' S t).mem_nhds
      (solitonTauF_ne_zero_of_im_nonneg hS (by simp) t)))
    ⟨C, fun z hz ↦ (hC z hz).2⟩ (x := x)
  have hfn : (fun y : ℝ ↦ g (y : ℂ)) =
      fun y : ℝ ↦ star (solitonTauG S (y : ℂ) (t : ℂ)) / solitonTauF S (y : ℂ) (t : ℂ) :=
    funext fun y ↦ by dsimp only [g]; rw [hp_real y]
  have hx_eq : g (x : ℂ) =
      star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ) := by
    dsimp only [g]; rw [hp_real x]
  rwa [hfn, hx_eq] at hres

private lemma hasMatsunoHilbertPVAt_nSoliton_conj_mul_phi1 {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (c : ℂ) (x t : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) *
        (c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ)))) x
      (c * (-Complex.I * star (nSolitonSol S (x : ℂ) (t : ℂ)) -
        Complex.I * (star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ)))) := by
  have hu_cont : Continuous (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) := by
    have hnum : Continuous (fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ)) := by
      rw [show (fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ)) =
          fun y : ℝ ↦ (solitonTauGPoly S t).eval (y : ℂ) from
        funext fun y ↦ (eval_solitonTauGPoly S t (y : ℂ)).symm]
      exact (solitonTauGPoly S t).continuous.comp Complex.continuous_ofReal
    have hden : Continuous (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) := by
      rw [show (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) =
          fun y : ℝ ↦ (solitonTauPoly S t).eval (y : ℂ) from
        funext fun y ↦ (eval_solitonTauPoly S t (y : ℂ)).symm]
      exact (solitonTauPoly S t).continuous.comp Complex.continuous_ofReal
    rw [show (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) =
        fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ) / solitonTauF S (y : ℂ) (t : ℂ) from
      funext fun y ↦ nSolitonSol_def S _ _]
    exact hnum.div hden fun y ↦ solitonTauF_ne_zero hS y t
  have hgs_cont :
      Continuous (fun y : ℝ ↦ star (solitonTauG S (y : ℂ) (t : ℂ)) /
        solitonTauF S (y : ℂ) (t : ℂ)) := by
    have hnum : Continuous (fun y : ℝ ↦ star (solitonTauG S (y : ℂ) (t : ℂ))) := by
      have heq : ∀ y : ℝ, solitonTauG S (y : ℂ) (t : ℂ) = (solitonTauGPoly S t).eval (y : ℂ) :=
        fun y ↦ (eval_solitonTauGPoly S t (y : ℂ)).symm
      simp_rw [heq]
      exact ((solitonTauGPoly S t).continuous.comp Complex.continuous_ofReal).star
    have hden : Continuous (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) := by
      rw [show (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) =
          fun y : ℝ ↦ (solitonTauPoly S t).eval (y : ℂ) from
        funext fun y ↦ (eval_solitonTauPoly S t (y : ℂ)).symm]
      exact (solitonTauPoly S t).continuous.comp Complex.continuous_ofReal
    exact hnum.div hden fun y ↦ solitonTauF_ne_zero hS y t
  have hstar := hasMatsunoHilbertPVAt_star hu_cont (hasMatsunoHilbertPVAt_nSoliton hS x t)
  have hstar_val : star (Complex.I * nSolitonSol S (x : ℂ) (t : ℂ)) =
      -Complex.I * star (nSolitonSol S (x : ℂ) (t : ℂ)) := by
    rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def, mul_comm]
  rw [hstar_val] at hstar
  have huc : Continuous (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ))) := hu_cont.star
  have hsub := hasMatsunoHilbertPVAt_sub huc hgs_cont hstar
    (hasMatsunoHilbertPVAt_nSoliton_conj_over_tauF hS x t)
  have hmul := hasMatsunoHilbertPVAt_const_mul c hsub
  have hfn :
      (fun y : ℝ ↦ c * (star (nSolitonSol S (y : ℂ) (t : ℂ)) -
        star (solitonTauG S (y : ℂ) (t : ℂ)) / solitonTauF S (y : ℂ) (t : ℂ))) =
      fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) *
        (c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
          solitonTauF S (y : ℂ) (t : ℂ))) := by
    ext y
    have hf_ne := solitonTauF_ne_zero hS y t
    have hfs_ne := star_ne_zero.mpr hf_ne
    rw [nSolitonSol_def, star_div₀]
    field_simp [hf_ne, hfs_ne]
  rwa [hfn] at hmul

/-- Unconditional Hardy projection evaluation for `u^* \phi_1` under `matsunoHilbertPV`:
`P_+(u^* \phi_1) = (e^{{\rm i}\chi} / \sqrt{2\rho}) (\tilde g^* / \tilde f)`. -/
theorem hardyProjPlus_matsunoHilbertPV_nSoliton_conj_mul_eigenPhi_zero {N : ℕ} [NeZero N]
    {S : SolitonParams N} (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    hardyProjPlus matsunoHilbertPV
        (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) * nSolitonEigenPhi S y t 0) x =
      (Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ)) *
        (star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ)) := by
  let c : ℂ := -(Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ))
  have hfn_pt (y : ℝ) : nSolitonEigenPhi S y t 0 =
      c * ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
        solitonTauF S (y : ℂ) (t : ℂ)) :=
    nSolitonEigenPhi_zero_eq hS y t
  have hH := (hasMatsunoHilbertPVAt_nSoliton_conj_mul_phi1 hS c x t).eq
  rw [hardyProjPlus_apply]
  simp_rw [hfn_pt]
  rw [hH, nSolitonSol_def, star_div₀]
  have hf_ne := solitonTauF_ne_zero hS x t
  have hfs_ne := star_ne_zero.mpr hf_ne
  dsimp only [c]
  field_simp [hf_ne, hfs_ne]
  ring_nf; rw [Complex.I_sq]; ring

/-- Unconditional Hardy projection evaluation for `u^* \phi_1` under `hilbertTransform`:
`P_+(u^* \phi_1) = (e^{{\rm i}\chi} / \sqrt{2\rho}) (\tilde g^* / \tilde f)`. -/
theorem hardyProjPlus_hilbertTransform_nSoliton_conj_mul_eigenPhi_zero {N : ℕ} [NeZero N]
    {S : SolitonParams N} (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    hardyProjPlus hilbertTransform
        (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) * nSolitonEigenPhi S y t 0) x =
      (Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ)) *
        (star (solitonTauG S (x : ℂ) (t : ℂ)) / solitonTauF S (x : ℂ) (t : ℂ)) := by
  let φ₁ : ℝ → ℂ := fun y ↦ nSolitonEigenPhi S y t 0
  let F_fn : ℝ → ℂ := fun y ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) * φ₁ y
  have hF_diff : DifferentiableAt ℝ F_fn x := by
    have hnum : DifferentiableAt ℝ (fun y : ℝ ↦ star (solitonTauG S (y : ℂ) (t : ℂ))) x := by
      have hg : Differentiable ℝ (fun y : ℝ ↦ (solitonTauGPoly S t).eval (y : ℂ)) :=
        fun y ↦
          ((solitonTauGPoly S t).differentiable (y : ℂ)).hasDerivAt.comp_ofReal.differentiableAt
      have heq : ∀ y : ℝ, solitonTauG S (y : ℂ) (t : ℂ) = (solitonTauGPoly S t).eval (y : ℂ) :=
        fun y ↦ (eval_solitonTauGPoly S t (y : ℂ)).symm
      simp_rw [heq]; exact (hg x).hasDerivAt.star.differentiableAt
    have hden : DifferentiableAt ℝ (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x :=
      (hasDerivAt_solitonTauF_x hS x t).differentiableAt
    have hu_star : DifferentiableAt ℝ (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ))) x := by
      have heq : (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ))) =
          fun y : ℝ ↦ star (solitonTauG S (y : ℂ) (t : ℂ)) / star (solitonTauF S (y : ℂ) (t : ℂ)) :=
        funext fun y ↦ by rw [nSolitonSol_def, star_div₀]
      rw [heq]
      exact hnum.div (hden.hasDerivAt.star.differentiableAt)
        (star_ne_zero.mpr (solitonTauF_ne_zero hS x t))
    have hphi_at : DifferentiableAt ℝ φ₁ x := by
      have heq : φ₁ = fun y : ℝ ↦
          (-(Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ))) *
            ((solitonTauF S (y : ℂ) (t : ℂ) - star (solitonTauF S (y : ℂ) (t : ℂ))) /
              solitonTauF S (y : ℂ) (t : ℂ)) :=
        funext fun y ↦ nSolitonEigenPhi_zero_eq hS y t
      rw [heq]
      exact ((hden.sub (hden.hasDerivAt.star.differentiableAt)).div hden
        (solitonTauF_ne_zero hS x t)).const_mul _
    exact hu_star.mul hphi_at
  have hF_cont : Continuous F_fn := by
    have hden_cont : Continuous (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) := by
      rw [show (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) =
          fun y : ℝ ↦ (solitonTauPoly S t).eval (y : ℂ) from
        funext fun y ↦ (eval_solitonTauPoly S t (y : ℂ)).symm]
      exact (solitonTauPoly S t).continuous.comp Complex.continuous_ofReal
    have hnum_cont : Continuous (fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ)) := by
      rw [show (fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ)) =
          fun y : ℝ ↦ (solitonTauGPoly S t).eval (y : ℂ) from
        funext fun y ↦ (eval_solitonTauGPoly S t (y : ℂ)).symm]
      exact (solitonTauGPoly S t).continuous.comp Complex.continuous_ofReal
    have hfn : F_fn = fun y : ℝ ↦
        (-(Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ))) *
          (star (solitonTauG S (y : ℂ) (t : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
            star (solitonTauG S (y : ℂ) (t : ℂ)) / solitonTauF S (y : ℂ) (t : ℂ)) := by
      ext y
      have hf_ne := solitonTauF_ne_zero hS y t
      have hfs_ne := star_ne_zero.mpr hf_ne
      dsimp only [F_fn, φ₁]
      rw [nSolitonEigenPhi_zero_eq hS y t, nSolitonSol_def, star_div₀]
      field_simp [hf_ne, hfs_ne]
    rw [hfn]
    exact continuous_const.mul
      ((hnum_cont.div hden_cont fun y ↦ solitonTauF_ne_zero hS y t).star.sub
        (hnum_cont.star.div hden_cont fun y ↦ solitonTauF_ne_zero hS y t))
  have hint_on : IntegrableOn (fun y : ℝ ↦ F_fn y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|} := by
    let p : ℂ[X] := (solitonTauGPoly S t).map (starRingEnd ℂ)
    have hp_deg : p.natDegree < N :=
      (Polynomial.natDegree_map_le).trans_lt (natDegree_solitonTauGPoly_lt S t)
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_poly_div_solitonTauF_le hS t (solitonTauGPoly S t)
      (natDegree_solitonTauGPoly_lt S t)
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_poly_div_solitonTauF_le hS t p hp_deg
    let c₀ : ℂ := -(Complex.exp (Complex.I * (S.χ : ℂ)) / (Real.sqrt (2 * S.ρ) : ℂ))
    let C : ℝ := 2 * ‖c₀‖ * (C₁ + C₂)
    have hp_real (y : ℝ) : p.eval (y : ℂ) = star (solitonTauG S (y : ℂ) (t : ℂ)) := by
      rw [← eval_solitonTauGPoly S t (y : ℂ), Complex.star_def, Polynomial.eval_map,
        Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    refine integrableOn_div_sub_of_decay (C := C) (by positivity) hF_cont (fun y ↦ ?_) x
    have hF_eq : F_fn y = c₀ *
        (star ((solitonTauGPoly S t).eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
          p.eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) := by
      have hf_ne := solitonTauF_ne_zero hS y t
      have hfs_ne := star_ne_zero.mpr hf_ne
      dsimp only [F_fn, φ₁, c₀]
      rw [nSolitonEigenPhi_zero_eq hS y t, nSolitonSol_def, eval_solitonTauGPoly, hp_real y,
        star_div₀]
      field_simp [hf_ne, hfs_ne]
    have hbd_sub :
        ‖star ((solitonTauGPoly S t).eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
          p.eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)‖ ≤ C₁ + C₂ ∧
        |y| * ‖star ((solitonTauGPoly S t).eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
          p.eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)‖ ≤ C₁ + C₂ := by
      have hb1 := hC₁ (y : ℂ) (by simp)
      have hb2 := hC₂ (y : ℂ) (by simp)
      simp only [Complex.norm_real, Real.norm_eq_abs] at hb1 hb2
      constructor
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_star]; linarith [hb1.1, hb2.1]
      · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg y)).trans ?_
        rw [norm_star, mul_add]; linarith [hb1.2, hb2.2]
    rw [hF_eq, norm_mul, add_mul, one_mul]
    calc ‖c₀‖ * ‖star ((solitonTauGPoly S t).eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
            p.eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)‖ +
          |y| * (‖c₀‖ * ‖star ((solitonTauGPoly S t).eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
            p.eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)‖)
        = ‖c₀‖ * (‖star ((solitonTauGPoly S t).eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
            p.eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)‖ +
            |y| * ‖star ((solitonTauGPoly S t).eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)) -
              p.eval (y : ℂ) / solitonTauF S (y : ℂ) (t : ℂ)‖) := by ring
      _ ≤ ‖c₀‖ * (2 * (C₁ + C₂)) := by gcongr; linarith [hbd_sub.1, hbd_sub.2]
      _ = C := by dsimp only [C]; ring
  have hPV : hilbertTransform F_fn x = matsunoHilbertPV F_fn x :=
    (matsunoHilbertPV_eq_hilbertTransform_of_differentiableAt_of_integrableOn
      hF_cont hF_diff hint_on).symm
  dsimp only [F_fn, φ₁] at hPV
  have hM := hardyProjPlus_matsunoHilbertPV_nSoliton_conj_mul_eigenPhi_zero hS x t
  rw [hardyProjPlus_apply] at hM ⊢
  rwa [hPV]

/-- Unconditional Remark 4.5 (`preprintR.tex:782–785`) for `matsunoHilbertPV`:
`{\rm i} \phi_{1,x} + u P_+(u^* \phi_1) = 0`. -/
theorem remark4_5_eigenPhi_zero_solves_matsuno {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    Complex.I * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t 0) x +
      nSolitonSol S (x : ℂ) (t : ℂ) *
        hardyProjPlus matsunoHilbertPV
          (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) * nSolitonEigenPhi S y t 0) x = 0 :=
  remark4_5_eigenPhi_zero_solves hS (hardyProjPlus matsunoHilbertPV) x t
    (hardyProjPlus_matsunoHilbertPV_nSoliton_conj_mul_eigenPhi_zero hS x t)

/-- Unconditional Remark 4.5 (`preprintR.tex:782–785`) for `hilbertTransform`:
`{\rm i} \phi_{1,x} + u P_+(u^* \phi_1) = 0`. -/
theorem remark4_5_eigenPhi_zero_solves_hilbertTransform {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    Complex.I * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t 0) x +
      nSolitonSol S (x : ℂ) (t : ℂ) *
        hardyProjPlus hilbertTransform
          (fun y : ℝ ↦ star (nSolitonSol S (y : ℂ) (t : ℂ)) * nSolitonEigenPhi S y t 0) x = 0 :=
  remark4_5_eigenPhi_zero_solves hS (hardyProjPlus hilbertTransform) x t
    (hardyProjPlus_hilbertTransform_nSoliton_conj_mul_eigenPhi_zero hS x t)

end

end

end Papers.arxiv_2302_05108
