module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v2), https://arxiv.org/abs/2302.05108v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.Integrability
public import Papers.arxiv_2302_05108.MultiphaseSpectral

/-!
# N-Phase Eigenvalue Problem and Hilbert Bridge (Section 2.5 & Appendix D)

Formalizes Proposition 2.4 and Appendix D (`(2.32)`–`(2.35)`, `(D.1)`–`(D.19)`) together with
the algebraic/differential bridge for Theorem 2.1 of Matsuno (`arXiv:2302.05108v2`).

## Main declarations

- `Papers.arxiv_2302_05108.nPhaseEigenPhi`, `nPhaseEigenPsiPlus`,
  `nPhaseEigenPhi_linear_system`, `nPhaseEigenPsiPlus_linear_system`,
  `sum_nPhaseEigenPhi_eq`, `sum_nPhaseEigenPsiPlus_eq`: exact eigenfunctions `(2.32)`,
  `(D.2)`, `(D.18)`.
- `Papers.arxiv_2302_05108.prop2_4_eq_2_33`, `prop2_4_eq_2_34`,
  `prop2_4_eq_2_35_of_hilbert`: eigenvalue PDEs `(2.33)`–`(2.35)` with `\lambda_j = -q_j`.
- `Papers.arxiv_2302_05108.nPhaseSol_solves_fNNLS_of_hilbert`: Hilbert bridge for
  Theorem 2.1 (`u = g / f` solves `(1.1a)`).

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v2`):
  Section 2.5 (Proposition 2.4, `(2.32)`–`(2.35)`), Appendix D (`(D.1)`–`(D.19)`), and
  Theorem 2.1 / Proposition 2.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Filter Topology

public section

noncomputable section

/-! ### Section 2.5 & Appendix D: Exact eigenvalue problem (Proposition 2.4, `(2.32)`–`(2.35)`) -/

/-- Eigenfunction `\phi_j(x, t) = g_0 F_{1j} / |F|` `(2.32a)` solving
`\sum_{k=1}^N f_{jk} \phi_k = g_0 \delta_{j1}`. -/
def nPhaseEigenPhi {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (j : Fin N) : ℂ :=
  g0Coeff P * (matrixF P x t).adjugate j 0 / tauF P x t

theorem nPhaseEigenPhi_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (j : Fin N) :
    nPhaseEigenPhi P x t j = g0Coeff P * (matrixF P x t).adjugate j 0 / tauF P x t := by
  unfold nPhaseEigenPhi; rfl

/-- Eigenfunction `\psi_j^+(x, t) = -\sum_{l=1}^N F_{lj} / |F|` `(2.32b)` solving
`\sum_{k=1}^N f_{jk} \psi_k^+ = -1`. -/
def nPhaseEigenPsiPlus {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (j : Fin N) : ℂ :=
  -(∑ l : Fin N, (matrixF P x t).adjugate j l) / tauF P x t

theorem nPhaseEigenPsiPlus_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (j : Fin N) :
    nPhaseEigenPsiPlus P x t j = -(∑ l : Fin N, (matrixF P x t).adjugate j l) / tauF P x t := by
  unfold nPhaseEigenPsiPlus; rfl

/-- Linear algebraic system `(2.32a)`: `\sum_{k=1}^N f_{jk} \phi_k = g_0 \delta_{j1}`. -/
theorem nPhaseEigenPhi_linear_system {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, matrixF P x t j k * nPhaseEigenPhi P x t k =
      if j = 0 then g0Coeff P else 0 := by
  have hf_ne : tauF P x t ≠ 0 := tauF_ne_zero hP x t
  simp only [nPhaseEigenPhi_def]
  have hsum :
      (∑ k : Fin N, matrixF P x t j k *
        (g0Coeff P * (matrixF P x t).adjugate k 0 / tauF P x t)) =
      (g0Coeff P / tauF P x t) *
        ∑ k : Fin N, matrixF P x t j k * (matrixF P x t).adjugate k 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, sum_mul_adjugate_apply (matrixF P x t) j 0, ← tauF_def]
  split_ifs <;> simp [hf_ne]

/-- Linear algebraic system `(2.32b)`: `\sum_{k=1}^N f_{jk} \psi_k^+ = -1`. -/
theorem nPhaseEigenPsiPlus_linear_system {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, matrixF P x t j k * nPhaseEigenPsiPlus P x t k = -1 := by
  have hf_ne : tauF P x t ≠ 0 := tauF_ne_zero hP x t
  simp only [nPhaseEigenPsiPlus_def]
  have hsum :
      (∑ k : Fin N, matrixF P x t j k *
        (-(∑ l : Fin N, (matrixF P x t).adjugate k l) / tauF P x t)) =
      (-(1 / tauF P x t)) *
        ∑ l : Fin N, ∑ k : Fin N, matrixF P x t j k * (matrixF P x t).adjugate k l := by
    calc
      (∑ k : Fin N, matrixF P x t j k *
          (-(∑ l : Fin N, (matrixF P x t).adjugate k l) / tauF P x t))
        = ∑ k : Fin N, (-(1 / tauF P x t)) *
            ∑ l : Fin N, matrixF P x t j k * (matrixF P x t).adjugate k l := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (-(1 / tauF P x t)) *
            ∑ l : Fin N, ∑ k : Fin N, matrixF P x t j k * (matrixF P x t).adjugate k l := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hsum]
  have hlap :
      (∑ l : Fin N, ∑ k : Fin N, matrixF P x t j k * (matrixF P x t).adjugate k l) =
        (matrixF P x t).det := by
    simp_rw [sum_mul_adjugate_apply (matrixF P x t) j]
    simp
  rw [hlap, ← tauF_def]
  field_simp [hf_ne]

/-- Sum relation `(D.2)`: `\sum_{j=1}^N \phi_j = g_0 |G| / |F| = u`. -/
theorem sum_nPhaseEigenPhi_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    ∑ j : Fin N, nPhaseEigenPhi P x t j = nPhaseSol P x t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [nPhaseEigenPhi_def, nPhaseSol_def, tauG_def, matrixG_def]
  have hdetG :
      ((matrixF P x t).updateRow 0 (fun _ ↦ (1 : ℂ))).det =
        ∑ j : Fin (m + 1), (matrixF P x t).adjugate j 0 := by
    rw [det_updateRow_zero_eq_neg_det_borderedMatrix, det_borderedMatrix]
    simp [Pi.single_apply, mul_comm]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← hdetG]

/-- Sum relation `(D.18)`: `\sum_{k=1}^N \psi_k^+ = |F({\bf 1}; {\bf 1})| / |F|`. -/
theorem sum_nPhaseEigenPsiPlus_eq {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) :
    ∑ k : Fin N, nPhaseEigenPsiPlus P x t k =
      (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det / tauF P x t := by
  simp only [nPhaseEigenPsiPlus_def, ← Finset.sum_div, det_borderedMatrix]
  rw [Finset.sum_comm]
  simp [Finset.sum_neg_distrib]

private lemma contDiff_matrixF_x {N : ℕ} [NeZero N] (P : NPhaseParams N) (t : ℝ) (j k : Fin N) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ matrixF P x t j k) := by
  simp only [matrixF_def, Matrix.of_apply]
  refine ContDiff.add ?_ contDiff_const
  split_ifs
  · simp only [zetaEntry_def, phaseTheta_def]
    refine ContDiff.div_const ?_ _
    refine Complex.contDiff_exp.comp ?_
    have hr : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y : ℂ)) := Complex.ofRealCLM.contDiff
    exact ContDiff.add (ContDiff.mul contDiff_const
      (ContDiff.mul contDiff_const ((hr.sub contDiff_const).sub contDiff_const))) contDiff_const
  · exact contDiff_const

private lemma contDiff_matrixF_t {N : ℕ} [NeZero N] (P : NPhaseParams N) (x : ℝ) (j k : Fin N) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ matrixF P x t j k) := by
  simp only [matrixF_def, Matrix.of_apply]
  refine ContDiff.add ?_ contDiff_const
  split_ifs
  · simp only [zetaEntry_def, phaseTheta_def]
    refine ContDiff.div_const ?_ _
    refine Complex.contDiff_exp.comp ?_
    have hr : ContDiff ℝ ⊤ (fun s : ℝ ↦ (s : ℂ)) := Complex.ofRealCLM.contDiff
    exact ContDiff.add (ContDiff.mul contDiff_const
      (ContDiff.mul contDiff_const
        ((contDiff_const.sub (ContDiff.mul contDiff_const hr)).sub contDiff_const)))
      contDiff_const
  · exact contDiff_const

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have hfun : (fun x : ℝ ↦ ∏ i ∈ insert a s, f i x) = fun x : ℝ ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_det_of_entries {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ j k : Fin n, ContDiff ℝ ⊤ (fun s ↦ M s j k)) :
    ContDiff ℝ ⊤ (fun s ↦ (M s).det) := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ ?_
  exact contDiff_finset_prod Finset.univ (fun i s ↦ M s (σ i) i) fun i _ ↦ hM (σ i) i

private lemma contDiff_adjugate_x {N : ℕ} [NeZero N] (P : NPhaseParams N) (t : ℝ) (j k : Fin N) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ (matrixF P x t).adjugate j k) := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries _ fun r c ↦ ?_
  by_cases hr : r = k
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]; exact contDiff_matrixF_x P t r c

private lemma contDiff_adjugate_t {N : ℕ} [NeZero N] (P : NPhaseParams N) (x : ℝ) (j k : Fin N) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (matrixF P x t).adjugate j k) := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries _ fun r c ↦ ?_
  by_cases hr : r = k
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]; exact contDiff_matrixF_t P x r c

private lemma contDiff_tauF_x {N : ℕ} [NeZero N] (P : NPhaseParams N) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ tauF P x t) := by
  simp only [tauF_def]
  exact contDiff_det_of_entries _ fun r c ↦ contDiff_matrixF_x P t r c

private lemma contDiff_tauF_t {N : ℕ} [NeZero N] (P : NPhaseParams N) (x : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ tauF P x t) := by
  simp only [tauF_def]
  exact contDiff_det_of_entries _ fun r c ↦ contDiff_matrixF_t P x r c

private lemma contDiff_nPhaseEigenPhi_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ nPhaseEigenPhi P x t j) := by
  have hfn : (fun x : ℝ ↦ nPhaseEigenPhi P x t j) =
      fun x : ℝ ↦ (g0Coeff P * (matrixF P x t).adjugate j 0) * (tauF P x t)⁻¹ := by
    ext x; simp [nPhaseEigenPhi_def, div_eq_mul_inv]
  rw [hfn]
  exact ((contDiff_adjugate_x P t j 0).const_smul (g0Coeff P)).mul
    ((contDiff_tauF_x P t).inv fun x ↦ tauF_ne_zero hP x t)

private lemma contDiff_nPhaseEigenPhi_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nPhaseEigenPhi P x t j) := by
  have hfn : (fun t : ℝ ↦ nPhaseEigenPhi P x t j) =
      fun t : ℝ ↦ (g0Coeff P * (matrixF P x t).adjugate j 0) * (tauF P x t)⁻¹ := by
    ext t; simp [nPhaseEigenPhi_def, div_eq_mul_inv]
  rw [hfn]
  exact ((contDiff_adjugate_t P x j 0).const_smul (g0Coeff P)).mul
    ((contDiff_tauF_t P x).inv fun t ↦ tauF_ne_zero hP x t)

private lemma contDiff_nPhaseEigenPsiPlus_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ nPhaseEigenPsiPlus P x t j) := by
  have hfn : (fun x : ℝ ↦ nPhaseEigenPsiPlus P x t j) =
      fun x : ℝ ↦ -(∑ l : Fin N, (matrixF P x t).adjugate j l) * (tauF P x t)⁻¹ := by
    ext x; simp [nPhaseEigenPsiPlus_def, div_eq_mul_inv]
  rw [hfn]
  exact (ContDiff.sum fun l _ ↦ contDiff_adjugate_x P t j l).neg.mul
    ((contDiff_tauF_x P t).inv fun x ↦ tauF_ne_zero hP x t)

private lemma contDiff_nPhaseEigenPsiPlus_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nPhaseEigenPsiPlus P x t j) := by
  have hfn : (fun t : ℝ ↦ nPhaseEigenPsiPlus P x t j) =
      fun t : ℝ ↦ -(∑ l : Fin N, (matrixF P x t).adjugate j l) * (tauF P x t)⁻¹ := by
    ext t; simp [nPhaseEigenPsiPlus_def, div_eq_mul_inv]
  rw [hfn]
  exact (ContDiff.sum fun l _ ↦ contDiff_adjugate_t P x j l).neg.mul
    ((contDiff_tauF_t P x).inv fun t ↦ tauF_ne_zero hP x t)

private lemma contDiff_nPhaseSol_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ nPhaseSol P x t) := by
  have h : (fun x : ℝ ↦ nPhaseSol P x t) = fun x : ℝ ↦ ∑ j : Fin N, nPhaseEigenPhi P x t j :=
    funext fun x ↦ (sum_nPhaseEigenPhi_eq hP x t).symm
  rw [h]
  exact ContDiff.sum fun j _ ↦ contDiff_nPhaseEigenPhi_x hP t j

private lemma mulVec_eq_zero_of_matrixF {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (v : Fin N → ℂ)
    (hv : ∀ j : Fin N, ∑ k : Fin N, matrixF P x t j k * v k = 0) (k : Fin N) :
    v k = 0 := by
  have hf_ne : (matrixF P x t).det ≠ 0 := by
    rw [← tauF_def]
    exact tauF_ne_zero hP x t
  have hsum :
      ∑ j : Fin N, (matrixF P x t).adjugate k j *
        (∑ l : Fin N, matrixF P x t j l * v l) = 0 := by
    simp [hv]
  have hswap :
      (∑ j : Fin N, (matrixF P x t).adjugate k j *
        (∑ l : Fin N, matrixF P x t j l * v l)) =
      ∑ l : Fin N, (∑ j : Fin N, (matrixF P x t).adjugate k j * matrixF P x t j l) * v l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap] at hsum
  simp_rw [sum_adjugate_mul_apply (matrixF P x t) k] at hsum
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hf_ne

private lemma sum_matrixF_mul_deriv_phi_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x =
      -Complex.I * ∑ k : Fin N,
          ((P.q k : ℝ) : ℂ) * matrixF P x t j k * nPhaseEigenPhi P x t k -
        Complex.I * nPhaseSol P x t := by
  have hd :
      HasDerivAt (fun y : ℝ ↦ ∑ k : Fin N, matrixF P y t j k * nPhaseEigenPhi P y t k)
        (∑ k : Fin N,
          ((-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I) *
            nPhaseEigenPhi P x t k +
          matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x)) x :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrixF_x hP j k x t).mul
        ((contDiff_nPhaseEigenPhi_x hP t k).differentiable (by decide) x).hasDerivAt
  have hconst :
      (fun y : ℝ ↦ ∑ k : Fin N, matrixF P y t j k * nPhaseEigenPhi P y t k) =
        fun _ : ℝ ↦ if j = 0 then g0Coeff P else 0 :=
    funext fun y ↦ nPhaseEigenPhi_linear_system hP y t j
  have hzero := (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hconst.symm)).unique
    (hasDerivAt_const x _)
  have hlin := nPhaseEigenPhi_linear_system hP x t j
  have hsum_phi := sum_nPhaseEigenPhi_eq hP x t
  have hp0 : ((P.p j : ℝ) : ℂ) * (if j = 0 then g0Coeff P else 0) = 0 := by
    by_cases hj : j = 0
    · subst hj; simp [hP.p_zero]
    · simp [hj]
  have hsplit :
      (∑ k : Fin N,
        ((-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I) *
          nPhaseEigenPhi P x t k +
        matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x)) =
      -Complex.I * ((P.p j : ℝ) : ℂ) *
          (∑ k : Fin N, matrixF P x t j k * nPhaseEigenPhi P x t k) +
        Complex.I * ∑ k : Fin N,
          ((P.q k : ℝ) : ℂ) * matrixF P x t j k * nPhaseEigenPhi P x t k +
        Complex.I * ∑ k : Fin N, nPhaseEigenPhi P x t k +
        ∑ k : Fin N, matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsplit, hlin, mul_assoc (-Complex.I), hp0, mul_zero, zero_add, hsum_phi] at hzero
  linear_combination hzero

/-- First eigenvalue PDE `(2.33)` of Proposition 2.4:
`{\rm i}\phi_{j,x} + \lambda_j \phi_j + u\psi_j^+ = 0` with `\lambda_j = -q_j`. -/
theorem prop2_4_eq_2_33 {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    linearEq13 (-(P.q j : ℂ)) (nPhaseSol P x t) (nPhaseEigenPsiPlus P x t j)
      (nPhaseEigenPhi P x t j) (deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t j) x) = 0 := by
  refine mulVec_eq_zero_of_matrixF hP x t
    (fun k ↦ linearEq13 (-(P.q k : ℂ)) (nPhaseSol P x t) (nPhaseEigenPsiPlus P x t k)
      (nPhaseEigenPhi P x t k) (deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x)) (fun i ↦ ?_) j
  simp only [linearEq13_apply, mul_add, Finset.sum_add_distrib]
  have h1 :
      (∑ k : Fin N, matrixF P x t i k *
        (Complex.I * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x)) =
      Complex.I * ∑ k : Fin N,
        matrixF P x t i k * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      (∑ k : Fin N, matrixF P x t i k * (-(P.q k : ℂ) * nPhaseEigenPhi P x t k)) =
      -∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k * nPhaseEigenPhi P x t k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 :
      (∑ k : Fin N, matrixF P x t i k * (nPhaseSol P x t * nPhaseEigenPsiPlus P x t k)) =
      nPhaseSol P x t * ∑ k : Fin N, matrixF P x t i k * nPhaseEigenPsiPlus P x t k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, h3, sum_matrixF_mul_deriv_phi_x hP x t i, nPhaseEigenPsiPlus_linear_system hP x t i]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (-(∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k * nPhaseEigenPhi P x t k) -
      nPhaseSol P x t) * hI2

private lemma deriv_nPhaseEigenPhi_x_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (k : Fin N) :
    deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x =
      Complex.I * (-((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P x t k +
        nPhaseSol P x t * nPhaseEigenPsiPlus P x t k) := by
  have h := prop2_4_eq_2_33 hP x t k
  simp only [linearEq13_apply] at h
  have hmul :
      Complex.I * (Complex.I * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x +
        -(P.q k : ℂ) * nPhaseEigenPhi P x t k +
        nPhaseSol P x t * nPhaseEigenPsiPlus P x t k) = 0 := by
    rw [h, mul_zero]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -hmul + deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x * hI2

private lemma deriv_nPhaseEigenPhi_xx_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (k : Fin N) :
    deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPhi P z t k) y) x =
      -((P.q k : ℝ) : ℂ) ^ 2 * nPhaseEigenPhi P x t k +
        Complex.I * nPhaseSol P x t * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x +
        (Complex.I * deriv (fun y : ℝ ↦ nPhaseSol P y t) x +
          ((P.q k : ℝ) : ℂ) * nPhaseSol P x t) * nPhaseEigenPsiPlus P x t k := by
  have hfn :
      (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPhi P z t k) y) =
        fun y : ℝ ↦ Complex.I * (-((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P y t k +
          nPhaseSol P y t * nPhaseEigenPsiPlus P y t k) :=
    funext fun y ↦ deriv_nPhaseEigenPhi_x_eq hP y t k
  rw [hfn]
  have hd_phi := ((contDiff_nPhaseEigenPhi_x hP t k).differentiable (by decide) x).hasDerivAt
  have hd_u := ((contDiff_nPhaseSol_x hP t).differentiable (by decide) x).hasDerivAt
  have hd_psi := ((contDiff_nPhaseEigenPsiPlus_x hP t k).differentiable (by decide) x).hasDerivAt
  have hd := (((hd_phi.const_mul (-((P.q k : ℝ) : ℂ))).add (hd_u.mul hd_psi)).const_mul
    Complex.I)
  have hdd :
      deriv (fun y : ℝ ↦ Complex.I * (-((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P y t k +
        nPhaseSol P y t * nPhaseEigenPsiPlus P y t k)) x =
      Complex.I * (-((P.q k : ℝ) : ℂ) * deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x +
        (deriv (fun y : ℝ ↦ nPhaseSol P y t) x * nPhaseEigenPsiPlus P x t k +
          nPhaseSol P x t * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x)) := by
    simpa only [Pi.add_apply, Pi.mul_apply] using hd.deriv
  rw [hdd, deriv_nPhaseEigenPhi_x_eq hP x t k]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma sum_matrixF_mul_deriv_phi_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t =
      Complex.I * ∑ k : Fin N,
          ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k * nPhaseEigenPhi P x t k +
        Complex.I * ((P.p j : ℝ) : ℂ) * nPhaseSol P x t +
        Complex.I * ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P x t k := by
  have hd :
      HasDerivAt (fun s : ℝ ↦ ∑ k : Fin N, matrixF P x s j k * nPhaseEigenPhi P x s k)
        (∑ k : Fin N,
          ((Complex.I * ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k -
              Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) * nPhaseEigenPhi P x t k +
            matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrixF_t hP j k x t).mul
        ((contDiff_nPhaseEigenPhi_t hP x k).differentiable (by decide) t).hasDerivAt
  have hconst :
      (fun s : ℝ ↦ ∑ k : Fin N, matrixF P x s j k * nPhaseEigenPhi P x s k) =
        fun _ : ℝ ↦ if j = 0 then g0Coeff P else 0 :=
    funext fun s ↦ nPhaseEigenPhi_linear_system hP x s j
  have hzero := (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hconst.symm)).unique
    (hasDerivAt_const t _)
  have hlin := nPhaseEigenPhi_linear_system hP x t j
  have hsum_phi := sum_nPhaseEigenPhi_eq hP x t
  have hp0 : ((P.p j ^ 2 : ℝ) : ℂ) * (if j = 0 then g0Coeff P else 0) = 0 := by
    by_cases hj : j = 0
    · subst hj; simp [hP.p_zero]
    · simp [hj]
  have hsplit :
      (∑ k : Fin N,
        ((Complex.I * ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k -
            Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) * nPhaseEigenPhi P x t k +
          matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t)) =
      Complex.I * ((P.p j ^ 2 : ℝ) : ℂ) *
          (∑ k : Fin N, matrixF P x t j k * nPhaseEigenPhi P x t k) -
        Complex.I * ∑ k : Fin N,
          ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k * nPhaseEigenPhi P x t k -
        Complex.I * ((P.p j : ℝ) : ℂ) * ∑ k : Fin N, nPhaseEigenPhi P x t k -
        Complex.I * ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P x t k +
        ∑ k : Fin N, matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsplit, hlin, mul_assoc Complex.I, hp0, mul_zero, zero_sub, hsum_phi] at hzero
  linear_combination hzero

private lemma sum_matrixF_mul_deriv_psi_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x =
      -Complex.I * ((P.p j : ℝ) : ℂ) -
        Complex.I * ∑ k : Fin N,
          ((P.q k : ℝ) : ℂ) * matrixF P x t j k * nPhaseEigenPsiPlus P x t k -
        Complex.I * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k := by
  have hd :
      HasDerivAt (fun y : ℝ ↦ ∑ k : Fin N, matrixF P y t j k * nPhaseEigenPsiPlus P y t k)
        (∑ k : Fin N,
          ((-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I) *
            nPhaseEigenPsiPlus P x t k +
          matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x)) x :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrixF_x hP j k x t).mul
        ((contDiff_nPhaseEigenPsiPlus_x hP t k).differentiable (by decide) x).hasDerivAt
  have hconst :
      (fun y : ℝ ↦ ∑ k : Fin N, matrixF P y t j k * nPhaseEigenPsiPlus P y t k) =
        fun _ : ℝ ↦ (-1 : ℂ) :=
    funext fun y ↦ nPhaseEigenPsiPlus_linear_system hP y t j
  have hzero := (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hconst.symm)).unique
    (hasDerivAt_const x (-1 : ℂ))
  have hlin := nPhaseEigenPsiPlus_linear_system hP x t j
  have hsplit :
      (∑ k : Fin N,
        ((-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I) *
          nPhaseEigenPsiPlus P x t k +
        matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x)) =
      -Complex.I * ((P.p j : ℝ) : ℂ) *
          (∑ k : Fin N, matrixF P x t j k * nPhaseEigenPsiPlus P x t k) +
        Complex.I *
          ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t j k * nPhaseEigenPsiPlus P x t k +
        Complex.I * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k +
        ∑ k : Fin N, matrixF P x t j k * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsplit, hlin] at hzero
  linear_combination hzero

/-- Second eigenvalue PDE `(2.34)` of Proposition 2.4:
`{\rm i}\phi_{j,t} - 2{\rm i}\lambda_j \phi_{j,x} + \phi_{j,xx} - 2{\rm i}u_x \psi_j^+ = 0`
with `\lambda_j = -q_j`. -/
theorem prop2_4_eq_2_34 {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    linearEq15 (-(P.q j : ℂ)) 0 (deriv (fun y : ℝ ↦ nPhaseSol P y t) x)
      (nPhaseEigenPsiPlus P x t j) (nPhaseEigenPhi P x t j)
      (deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPhi P z t j) y) x)
      (deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s j) t) = 0 := by
  have hu_deriv :
      deriv (fun y : ℝ ↦ nPhaseSol P y t) x =
        ∑ k : Fin N, deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x := by
    have hfn : (fun y : ℝ ↦ nPhaseSol P y t) = fun y : ℝ ↦ ∑ k : Fin N, nPhaseEigenPhi P y t k :=
      funext fun y ↦ (sum_nPhaseEigenPhi_eq hP y t).symm
    have hd :
        HasDerivAt (fun y : ℝ ↦ ∑ k : Fin N, nPhaseEigenPhi P y t k)
          (∑ k : Fin N, deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x) x :=
      HasDerivAt.fun_sum fun k _ ↦
        ((contDiff_nPhaseEigenPhi_x hP t k).differentiable (by decide) x).hasDerivAt
    rw [hfn, hd.deriv]
  refine mulVec_eq_zero_of_matrixF hP x t
    (fun k ↦ linearEq15 (-(P.q k : ℂ)) 0 (deriv (fun y : ℝ ↦ nPhaseSol P y t) x)
      (nPhaseEigenPsiPlus P x t k) (nPhaseEigenPhi P x t k)
      (deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPhi P z t k) y) x)
      (deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t)) (fun i ↦ ?_) j
  have hterm (k : Fin N) :
      linearEq15 (-(P.q k : ℂ)) 0 (deriv (fun y : ℝ ↦ nPhaseSol P y t) x)
        (nPhaseEigenPsiPlus P x t k) (nPhaseEigenPhi P x t k)
        (deriv (fun y : ℝ ↦ nPhaseEigenPhi P y t k) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPhi P z t k) y) x)
        (deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t) =
      Complex.I * deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t +
        ((P.q k ^ 2 : ℝ) : ℂ) * nPhaseEigenPhi P x t k +
        Complex.I * nPhaseSol P x t * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x -
        (Complex.I * deriv (fun y : ℝ ↦ nPhaseSol P y t) x +
          ((P.q k : ℝ) : ℂ) * nPhaseSol P x t) * nPhaseEigenPsiPlus P x t k := by
    simp only [linearEq15_apply, deriv_nPhaseEigenPhi_x_eq hP x t k,
      deriv_nPhaseEigenPhi_xx_eq hP x t k]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination
      (2 * ((P.q k : ℝ) : ℂ) * (-((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P x t k +
        nPhaseSol P x t * nPhaseEigenPsiPlus P x t k)) * hI2
  simp_rw [hterm]
  have hsum_expand :
      (∑ k : Fin N, matrixF P x t i k *
        (Complex.I * deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t +
          ((P.q k ^ 2 : ℝ) : ℂ) * nPhaseEigenPhi P x t k +
          Complex.I * nPhaseSol P x t * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x -
          (Complex.I * deriv (fun y : ℝ ↦ nPhaseSol P y t) x +
            ((P.q k : ℝ) : ℂ) * nPhaseSol P x t) * nPhaseEigenPsiPlus P x t k)) =
      Complex.I * (∑ k : Fin N, matrixF P x t i k * deriv (fun s : ℝ ↦ nPhaseEigenPhi P x s k) t) +
        (∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t i k * nPhaseEigenPhi P x t k) +
        Complex.I * nPhaseSol P x t *
          (∑ k : Fin N, matrixF P x t i k * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) -
        Complex.I * deriv (fun y : ℝ ↦ nPhaseSol P y t) x *
          (∑ k : Fin N, matrixF P x t i k * nPhaseEigenPsiPlus P x t k) -
        nPhaseSol P x t *
          (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k *
            nPhaseEigenPsiPlus P x t k) := by
    simp only [mul_add, mul_sub, add_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_expand, sum_matrixF_mul_deriv_phi_t hP x t i, sum_matrixF_mul_deriv_psi_x hP x t i,
    nPhaseEigenPsiPlus_linear_system hP x t i, hu_deriv]
  simp_rw [deriv_nPhaseEigenPhi_x_eq hP x t]
  have hux_clean :
      (∑ k : Fin N, Complex.I * (-((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P x t k +
        nPhaseSol P x t * nPhaseEigenPsiPlus P x t k)) =
      -Complex.I * ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPhi P x t k +
        Complex.I * nPhaseSol P x t * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  rw [hux_clean]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    ((∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t i k * nPhaseEigenPhi P x t k) -
      nPhaseSol P x t * (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k *
        nPhaseEigenPsiPlus P x t k)) * hI2

private lemma sum_matrixF_mul_deriv_psi_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s k) t =
      Complex.I * ((P.p j ^ 2 : ℝ) : ℂ) +
        Complex.I * ∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k *
          nPhaseEigenPsiPlus P x t k +
        Complex.I * ((P.p j : ℝ) : ℂ) * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k +
        Complex.I * ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPsiPlus P x t k := by
  have hd :
      HasDerivAt (fun s : ℝ ↦ ∑ k : Fin N, matrixF P x s j k * nPhaseEigenPsiPlus P x s k)
        (∑ k : Fin N,
          ((Complex.I * ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k -
              Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) * nPhaseEigenPsiPlus P x t k +
            matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s k) t)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrixF_t hP j k x t).mul
        ((contDiff_nPhaseEigenPsiPlus_t hP x k).differentiable (by decide) t).hasDerivAt
  have hconst :
      (fun s : ℝ ↦ ∑ k : Fin N, matrixF P x s j k * nPhaseEigenPsiPlus P x s k) =
        fun _ : ℝ ↦ (-1 : ℂ) :=
    funext fun s ↦ nPhaseEigenPsiPlus_linear_system hP x s j
  have hzero := (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hconst.symm)).unique
    (hasDerivAt_const t (-1 : ℂ))
  have hlin := nPhaseEigenPsiPlus_linear_system hP x t j
  have hsplit :
      (∑ k : Fin N,
        ((Complex.I * ((P.p j ^ 2 - P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k -
            Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) * nPhaseEigenPsiPlus P x t k +
          matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s k) t)) =
      Complex.I * ((P.p j ^ 2 : ℝ) : ℂ) *
          (∑ k : Fin N, matrixF P x t j k * nPhaseEigenPsiPlus P x t k) -
        Complex.I * ∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t j k *
          nPhaseEigenPsiPlus P x t k -
        Complex.I * ((P.p j : ℝ) : ℂ) * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k -
        Complex.I * ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPsiPlus P x t k +
        ∑ k : Fin N, matrixF P x t j k * deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s k) t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsplit, hlin] at hzero
  linear_combination hzero

private lemma sum_matrixF_mul_deriv_psi_xx {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, matrixF P x t j k *
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y) x =
      ∑ k : Fin N, (((P.p j - P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t j k -
          ((P.p j - P.q k : ℝ) : ℂ)) * nPhaseEigenPsiPlus P x t k -
        2 * Complex.I * ∑ k : Fin N, (-((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + 1) *
          deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x := by
  have hd_fx (k : Fin N) :
      HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ matrixF P z t j k) y)
        (-((P.p j - P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t j k + ((P.p j - P.q k : ℝ) : ℂ)) x := by
    have hfn :
        (fun y : ℝ ↦ deriv (fun z : ℝ ↦ matrixF P z t j k) y) =
          fun y : ℝ ↦ -Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P y t j k + Complex.I :=
      funext fun y ↦ (hasDerivAt_matrixF_x hP j k y t).deriv
    rw [hfn]
    have hd1 := ((hasDerivAt_matrixF_x hP j k x t).const_mul
      (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ))).add_const Complex.I
    convert hd1 using 1
    push_cast
    linear_combination
      (((P.p j : ℂ) - P.q k) - ((P.p j : ℂ) - P.q k) ^ 2 * matrixF P x t j k) * Complex.I_sq
  have hd_term (k : Fin N) :
      HasDerivAt
        (fun y : ℝ ↦
          deriv (fun z : ℝ ↦ matrixF P z t j k) y * nPhaseEigenPsiPlus P y t k +
          matrixF P y t j k * deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y)
        ((-((P.p j - P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t j k + ((P.p j - P.q k : ℝ) : ℂ)) *
            nPhaseEigenPsiPlus P x t k +
          2 * (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I) *
            deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x +
          matrixF P x t j k *
            deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y) x) x := by
    have hpsi1 := ((contDiff_nPhaseEigenPsiPlus_x hP t k).differentiable (by decide) x).hasDerivAt
    have hpsi2 :
        HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y)
          (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y) x) x := by
      have hcd : ContDiff ℝ ⊤ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y) :=
        (contDiff_nPhaseEigenPsiPlus_x hP t k).deriv'
      exact (hcd.differentiable (by decide) x).hasDerivAt
    have hprod1 := (hd_fx k).mul hpsi1
    have hprod2 := (hasDerivAt_matrixF_x hP j k x t).mul hpsi2
    convert hprod1.add hprod2 using 1
    rw [(hasDerivAt_matrixF_x hP j k x t).deriv]
    ring
  have hfn_zero :
      (fun y : ℝ ↦ ∑ k : Fin N,
        (deriv (fun z : ℝ ↦ matrixF P z t j k) y * nPhaseEigenPsiPlus P y t k +
          matrixF P y t j k * deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y)) =
      fun _ : ℝ ↦ (0 : ℂ) := by
    ext y
    have hd_y :
        HasDerivAt (fun z : ℝ ↦ ∑ k : Fin N, matrixF P z t j k * nPhaseEigenPsiPlus P z t k)
          (∑ k : Fin N,
            (deriv (fun z : ℝ ↦ matrixF P z t j k) y * nPhaseEigenPsiPlus P y t k +
              matrixF P y t j k * deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y)) y :=
      HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_matrixF_x hP j k y t).differentiableAt.hasDerivAt.mul
          ((contDiff_nPhaseEigenPsiPlus_x hP t k).differentiable (by decide) y).hasDerivAt
    have hconst :
        (fun z : ℝ ↦ ∑ k : Fin N, matrixF P z t j k * nPhaseEigenPsiPlus P z t k) =
          fun _ : ℝ ↦ (-1 : ℂ) :=
      funext fun z ↦ nPhaseEigenPsiPlus_linear_system hP z t j
    exact (hd_y.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hconst.symm)).unique
      (hasDerivAt_const y (-1 : ℂ))
  have hsum_zero :=
    ((HasDerivAt.fun_sum fun k _ ↦ hd_term k).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hfn_zero.symm)).unique (hasDerivAt_const x (0 : ℂ))
  simp only [Finset.sum_add_distrib] at hsum_zero
  have hrearr :
      (∑ k : Fin N,
        (-((P.p j - P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t j k + ((P.p j - P.q k : ℝ) : ℂ)) *
          nPhaseEigenPsiPlus P x t k) +
      (∑ k : Fin N,
        2 * (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I) *
          deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) =
      -(∑ k : Fin N, (((P.p j - P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t j k -
          ((P.p j - P.q k : ℝ) : ℂ)) * nPhaseEigenPsiPlus P x t k) +
        2 * Complex.I * ∑ k : Fin N, (-((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + 1) *
          deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrearr] at hsum_zero
  linear_combination hsum_zero

private lemma sum_deriv_nPhaseEigenPsiPlus_x_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    ∑ k : Fin N, deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x =
      Complex.I * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x := by
  have hfn :
      (fun y : ℝ ↦ ∑ k : Fin N, nPhaseEigenPsiPlus P y t k) =
        fun y : ℝ ↦ Complex.I * (deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) -
          (muTotal P : ℂ) := by
    ext y
    rw [sum_nPhaseEigenPsiPlus_eq]
    have hfx : deriv (fun z : ℝ ↦ tauF P z t) y =
        -Complex.I * (muTotal P : ℂ) * tauF P y t -
          Complex.I * (borderedMatrix (matrixF P y t) (fun _ ↦ 1) (fun _ ↦ 1)).det :=
      (hasDerivAt_tauF_x hP y t).deriv
    have hf_ne : tauF P y t ≠ 0 := tauF_ne_zero hP y t
    rw [hfx]
    field_simp [hf_ne]
    simp [Complex.I_sq]
  have hd_lhs :
      HasDerivAt (fun y : ℝ ↦ ∑ k : Fin N, nPhaseEigenPsiPlus P y t k)
        (∑ k : Fin N, deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) x :=
    HasDerivAt.fun_sum fun k _ ↦
      ((contDiff_nPhaseEigenPsiPlus_x hP t k).differentiable (by decide) x).hasDerivAt
  have hd_rhs :
      HasDerivAt
        (fun y : ℝ ↦ Complex.I * (deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) -
          (muTotal P : ℂ))
        (Complex.I * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x) x := by
    have hcd_f : ContDiff ℝ ⊤ (fun y : ℝ ↦ tauF P y t) := contDiff_tauF_x P t
    have hcd_fx : ContDiff ℝ ⊤ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) := hcd_f.deriv'
    have hcd_q : ContDiff ℝ ⊤ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y * (tauF P y t)⁻¹) :=
      hcd_fx.mul (hcd_f.inv fun y ↦ tauF_ne_zero hP y t)
    have hcd_q' : ContDiff ℝ ⊤ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) := by
      simpa [div_eq_mul_inv] using hcd_q
    exact (((hcd_q'.differentiable (by decide) x).hasDerivAt).const_mul Complex.I).sub_const _
  exact (hd_lhs.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfn.symm)).unique hd_rhs

/-- Third eigenvalue PDE `(2.35)` of Proposition 2.4 (`(D.13)`–`(D.19)`):
`{\rm i}\psi^+_{j,t} - 2{\rm i}\lambda_j \psi^+_{j,x} + \psi^+_{j,xx}`
`- {\rm i}[(1 - {\rm i}H)(|u|^2)_x]\psi_j^+ = 0` with `\lambda_j = -q_j`, given the analyticity
identity `(D.19)` for `(1 - {\rm i}H)(|u|^2)_x`. -/
theorem prop2_4_eq_2_35_of_hilbert {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {hPlus : ℂ} {x t : ℝ}
    (hhPlus : hPlus =
      2 * Complex.I * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x)
    (j : Fin N) :
    linearEq16Plus (-(P.q j : ℂ)) 0 hPlus (nPhaseEigenPsiPlus P x t j)
      (deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t j) y) x)
      (deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s j) t) = 0 := by
  refine mulVec_eq_zero_of_matrixF hP x t
    (fun k ↦ linearEq16Plus (-(P.q k : ℂ)) 0 hPlus (nPhaseEigenPsiPlus P x t k)
      (deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y) x)
      (deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s k) t)) (fun i ↦ ?_) j
  simp only [linearEq16Plus_apply, mul_zero, sub_zero]
  have hsplit :
      (∑ k : Fin N, matrixF P x t i k *
        (Complex.I * deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s k) t -
          2 * Complex.I * -(P.q k : ℂ) * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x +
          deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y) x -
          Complex.I * hPlus * nPhaseEigenPsiPlus P x t k)) =
      Complex.I *
          (∑ k : Fin N, matrixF P x t i k * deriv (fun s : ℝ ↦ nPhaseEigenPsiPlus P x s k) t) +
        2 * Complex.I * (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k *
          deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) +
        (∑ k : Fin N, matrixF P x t i k *
          deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseEigenPsiPlus P z t k) y) x) -
        Complex.I * hPlus * (∑ k : Fin N, matrixF P x t i k * nPhaseEigenPsiPlus P x t k) := by
    simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, sum_matrixF_mul_deriv_psi_t hP x t i, sum_matrixF_mul_deriv_psi_xx hP x t i,
    nPhaseEigenPsiPlus_linear_system hP x t i]
  have h12 := sum_matrixF_mul_deriv_psi_x hP x t i
  have hsum_psi_x := sum_deriv_nPhaseEigenPsiPlus_x_eq hP x t
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h_alg :
      Complex.I *
          (Complex.I * ((P.p i ^ 2 : ℝ) : ℂ) +
            Complex.I * ∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t i k *
              nPhaseEigenPsiPlus P x t k +
            Complex.I * ((P.p i : ℝ) : ℂ) * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k +
            Complex.I * ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPsiPlus P x t k) +
        2 * Complex.I * (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k *
          deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) +
        (∑ k : Fin N, (((P.p i - P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t i k -
            ((P.p i - P.q k : ℝ) : ℂ)) * nPhaseEigenPsiPlus P x t k -
          2 * Complex.I * ∑ k : Fin N, (-((P.p i - P.q k : ℝ) : ℂ) * matrixF P x t i k + 1) *
            deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) -
        Complex.I * hPlus * (-1) =
      -2 * Complex.I * ∑ k : Fin N, deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x +
        Complex.I * hPlus := by
    have hq_quad :
        (∑ k : Fin N, (((P.p i - P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t i k -
            ((P.p i - P.q k : ℝ) : ℂ)) * nPhaseEigenPsiPlus P x t k) =
        ((P.p i : ℝ) : ℂ) ^ 2 * (∑ k : Fin N, matrixF P x t i k * nPhaseEigenPsiPlus P x t k) -
          2 * ((P.p i : ℝ) : ℂ) *
            (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k * nPhaseEigenPsiPlus P x t k) +
          (∑ k : Fin N, ((P.q k ^ 2 : ℝ) : ℂ) * matrixF P x t i k * nPhaseEigenPsiPlus P x t k) -
          ((P.p i : ℝ) : ℂ) * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k +
          ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPsiPlus P x t k := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have hq_lin :
        (∑ k : Fin N, (-((P.p i - P.q k : ℝ) : ℂ) * matrixF P x t i k + 1) *
          deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) =
        -((P.p i : ℝ) : ℂ) *
            (∑ k : Fin N, matrixF P x t i k * deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) +
          (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k *
            deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x) +
          ∑ k : Fin N, deriv (fun y : ℝ ↦ nPhaseEigenPsiPlus P y t k) x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hq_quad, hq_lin, nPhaseEigenPsiPlus_linear_system hP x t i, h12]
    push_cast
    linear_combination
      (-((P.p i : ℝ) : ℂ) ^ 2 +
        (∑ k : Fin N, ((P.q k : ℝ) : ℂ) ^ 2 * matrixF P x t i k * nPhaseEigenPsiPlus P x t k) +
        (∑ k : Fin N, ((P.q k : ℝ) : ℂ) * nPhaseEigenPsiPlus P x t k) -
        ((P.p i : ℝ) : ℂ) * ∑ k : Fin N, nPhaseEigenPsiPlus P x t k -
        2 * ((P.p i : ℝ) : ℂ) *
          ∑ k : Fin N, ((P.q k : ℝ) : ℂ) * matrixF P x t i k * nPhaseEigenPsiPlus P x t k) * hI2
  rw [h_alg, hsum_psi_x, hhPlus]
  ring

/-- Algebraic and differential bridge for Theorem 2.1: if `H` satisfies the analyticity Hilbert
transform identity `(1 - {\rm i}H)(|u|^2)_x = 2{\rm i}(f_x / f)_x` from Proposition 2.1, then
`u = g / f` solves the focusing nonlocal NLS equation `(1.1a)` at `(x, t)`. -/
theorem nPhaseSol_solves_fNNLS_of_hilbert {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {H : (ℝ → ℂ) → (ℝ → ℂ)} {x t : ℝ}
    (hH :
      deriv (fun y : ℝ ↦ (Complex.normSq (nPhaseSol P y t) : ℂ)) x -
        Complex.I *
          H (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (nPhaseSol P z t) : ℂ)) y) x =
      2 * Complex.I * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x) :
    fnnlsResidual H (fun y s : ℝ ↦ nPhaseSol P y s) x t = 0 := by
  have hcd_f : ContDiff ℝ ⊤ (fun y : ℝ ↦ tauF P y t) := contDiff_tauF_x P t
  have hcd_fx : ContDiff ℝ ⊤ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) := hcd_f.deriv'
  have hcd_g : ContDiff ℝ ⊤ (fun y : ℝ ↦ tauG P y t) := by
    simp only [tauG_def, matrixG_def]
    refine contDiff_const.mul (contDiff_det_of_entries _ fun r c ↦ ?_)
    by_cases hr : r = 0
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simp only [Matrix.updateRow_ne hr]; exact contDiff_matrixF_x P t r c
  have hcd_gx : ContDiff ℝ ⊤ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauG P z t) y) := hcd_g.deriv'
  have hf_ne : tauF P x t ≠ 0 := tauF_ne_zero hP x t
  have hut :
      deriv (fun s : ℝ ↦ nPhaseSol P x s) t =
        (deriv (fun s : ℝ ↦ tauG P x s) t * tauF P x t -
          tauG P x t * deriv (fun s : ℝ ↦ tauF P x s) t) / tauF P x t ^ 2 := by
    have hd_g : HasDerivAt (fun s : ℝ ↦ tauG P x s) (deriv (fun s : ℝ ↦ tauG P x s) t) t := by
      have hfn : (fun s : ℝ ↦ tauG P x s) = fun s : ℝ ↦ g0Coeff P * (matrixG P x s).det :=
        funext fun s ↦ tauG_def P x s
      rw [hfn]
      exact ((hasDerivAt_det_matrixG_t hP x t).const_mul (g0Coeff P)).differentiableAt.hasDerivAt
    have hd_f : HasDerivAt (fun s : ℝ ↦ tauF P x s) (deriv (fun s : ℝ ↦ tauF P x s) t) t :=
      (hasDerivAt_tauF_t hP x t).differentiableAt.hasDerivAt
    have hfn : (fun s : ℝ ↦ nPhaseSol P x s) = fun s : ℝ ↦ tauG P x s / tauF P x s :=
      funext fun s ↦ nPhaseSol_def P x s
    rw [hfn, (hd_g.fun_div hd_f hf_ne).deriv]
  have hux_fn :
      (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseSol P z t) y) =
        fun y : ℝ ↦
          (deriv (fun z : ℝ ↦ tauG P z t) y * tauF P y t -
            tauG P y t * deriv (fun z : ℝ ↦ tauF P z t) y) / tauF P y t ^ 2 := by
    ext y
    have hd_g := ((hcd_g.differentiable (by decide) y).hasDerivAt)
    have hd_f := ((hcd_f.differentiable (by decide) y).hasDerivAt)
    have hfn : (fun z : ℝ ↦ nPhaseSol P z t) = fun z : ℝ ↦ tauG P z t / tauF P z t :=
      funext fun z ↦ nPhaseSol_def P z t
    rw [hfn, (hd_g.fun_div hd_f (tauF_ne_zero hP y t)).deriv]
  have huxx :
      deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nPhaseSol P z t) y) x =
        ((deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauG P z t) y) x * tauF P x t -
            tauG P x t * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) x) *
            tauF P x t -
          2 * (deriv (fun z : ℝ ↦ tauG P z t) x * tauF P x t -
            tauG P x t * deriv (fun z : ℝ ↦ tauF P z t) x) *
            deriv (fun z : ℝ ↦ tauF P z t) x) / tauF P x t ^ 3 := by
    rw [hux_fn]
    have hg1 := (hcd_g.differentiable (by decide) x).hasDerivAt
    have hg2 := (hcd_gx.differentiable (by decide) x).hasDerivAt
    have hf1 := (hcd_f.differentiable (by decide) x).hasDerivAt
    have hf2 := (hcd_fx.differentiable (by decide) x).hasDerivAt
    have hnum := (hg2.mul hf1).sub (hg1.mul hf2)
    have hden := hf1.pow 2
    have hpow_ne : tauF P x t ^ 2 ≠ 0 := pow_ne_zero 2 hf_ne
    have hdiv :
        deriv (fun y : ℝ ↦ (deriv (fun z : ℝ ↦ tauG P z t) y * tauF P y t -
          tauG P y t * deriv (fun z : ℝ ↦ tauF P z t) y) / tauF P y t ^ 2) x =
        ((deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauG P z t) y) x * tauF P x t +
            deriv (fun z : ℝ ↦ tauG P z t) x * deriv (fun y : ℝ ↦ tauF P y t) x -
            (deriv (fun y : ℝ ↦ tauG P y t) x * deriv (fun z : ℝ ↦ tauF P z t) x +
              tauG P x t * deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) x)) *
            tauF P x t ^ 2 -
          (deriv (fun z : ℝ ↦ tauG P z t) x * tauF P x t -
            tauG P x t * deriv (fun z : ℝ ↦ tauF P z t) x) *
            (2 * tauF P x t * deriv (fun y : ℝ ↦ tauF P y t) x)) /
          (tauF P x t ^ 2) ^ 2 := by
      have hd := (hnum.fun_div hden hpow_ne).deriv
      simpa only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, mul_one] using hd
    rw [hdiv]
    field_simp [hf_ne, hpow_ne]
    ring
  have hfxx :
      deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y / tauF P y t) x =
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) x * tauF P x t -
          deriv (fun z : ℝ ↦ tauF P z t) x ^ 2) / tauF P x t ^ 2 := by
    have hf1 := (hcd_f.differentiable (by decide) x).hasDerivAt
    have hf2 := (hcd_fx.differentiable (by decide) x).hasDerivAt
    rw [(hf2.fun_div hf1 hf_ne).deriv]
    ring
  have h26 := hirota_tauG_tauF_eq_zero hP x t
  rw [hirotaDt_def, hirotaDxx_def] at h26
  simp only [fnnlsResidual_apply]
  rw [hut, huxx, hH, hfxx, nPhaseSol_def]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpow3_ne : tauF P x t ^ 3 ≠ 0 := pow_ne_zero 3 hf_ne
  field_simp [hf_ne, hpow3_ne]
  linear_combination tauF P x t * h26 +
    (2 * tauG P x t * (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) x * tauF P x t -
      deriv (fun z : ℝ ↦ tauF P z t) x ^ 2)) * hI2

end

end

end Papers.arxiv_2302_05108
