module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Event
import Papers.arxiv_2302_09652.MatrixAnalysis
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Matrix Chernoff Bound (Theorem `thm:mcb`, `main.tex:571`)

This module proves the Matrix Chernoff Bound (Tropp 2012 / Harvey 2012, cited as Theorem `thm:mcb`
in `arXiv:2302.09652`) completely unconditionally under standard Lean axioms, building on the
matrix analysis primitives in `MatrixAnalysis.lean`.

## Main results

* `Papers.arxiv_2302_09652.thm_mcb_lower`: lower spectral tail bound
  `Pr[¬ ((1 - ε) • Z ⪯ Y)] ≤ |V| * exp (-ε² / (2 * S))`.
* `Papers.arxiv_2302_09652.thm_mcb_upper`: upper spectral tail bound
  `Pr[¬ (Y ⪯ (1 + ε) • Z)] ≤ |V| * exp (-ε² / (3 * S))`.
* `Papers.arxiv_2302_09652.thm_mcb_two_sided`: two-sided spectral approximation tail bound
  `Pr[¬ ((1 - ε) • Z ⪯ Y ∧ Y ⪯ (1 + ε) • Z)] ≤ 2 * |V| * exp (-ε² / (3 * S))`.
-/

public section

namespace Papers.arxiv_2302_09652

open Matrix NormedSpace BigOperators
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### 1. Tropp's Master Tail Bound & Unit-Expectation Matrix Chernoff -/

section TroppMasterBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pmf_exists_pos_toReal {α : Type*} (p : PMF α) :
    ∃ a : α, 0 < (p a).toReal := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  refine ⟨a, ENNReal.toReal_pos ha (p.apply_ne_top a)⟩

private theorem master_laplace_bound :
    ∀ (m : ℕ) {α : Fin m → Type*} [∀ i, Fintype (α i)]
      (p : ∀ i, PMF (α i)) (H : Matrix ι ι ℂ) (_ : H.IsHermitian)
      (X : ∀ i, α i → Matrix ι ι ℂ) (_ : ∀ i a, (X i a).IsHermitian),
      ∑ ω : ∀ i, α i,
          (Cslib.Probability.PMF.pi p ω).toReal *
            (exp (H + ∑ i, X i (ω i))).trace.re ≤
        (exp (H + ∑ i, cfc Real.log (∑ a : α i, (p i a).toReal • exp (X i a)))).trace.re
  | 0, _, _, p, H, _, _, _ => by
      simp [Cslib.Probability.PMF.pi_apply]
  | m + 1, α, _, p, H, hH, X, hX => by
      let p' : ∀ i : Fin m, PMF (α i.succ) := fun i ↦ p i.succ
      let X' : ∀ i : Fin m, α i.succ → Matrix ι ι ℂ := fun i ↦ X i.succ
      let A0 : Matrix ι ι ℂ := ∑ a : α 0, (p 0 a).toReal • exp (X 0 a)
      have hA0 : A0.PosDef :=
        posDef_sum_smul (fun a ↦ (p 0 a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
          (pmf_exists_pos_toReal (p 0)) (fun a ↦ exp (X 0 a)) (fun a ↦ (hX 0 a).posDef_exp)
      let e : (∀ i : Fin (m + 1), α i) ≃ α 0 × (∀ i : Fin m, α i.succ) :=
        { toFun := fun ω ↦ (ω 0, fun i ↦ ω i.succ)
          invFun := fun q ↦ Fin.cons q.1 q.2
          left_inv := fun ω ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨a, ω'⟩ ↦ by ext <;> rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      have hsplit : ∀ (ω' : ∀ i : Fin m, α i.succ),
          ∑ a : α 0,
              (Cslib.Probability.PMF.pi p (e.symm (a, ω'))).toReal *
                (exp (H + ∑ i : Fin (m + 1), X i (e.symm (a, ω') i))).trace.re ≤
            (Cslib.Probability.PMF.pi p' ω').toReal *
              (exp ((H + cfc Real.log A0) + ∑ i : Fin m, X' i (ω' i))).trace.re := by
        intro ω'
        have hprob : ∀ a : α 0,
            (Cslib.Probability.PMF.pi p (e.symm (a, ω'))).toReal =
              (Cslib.Probability.PMF.pi p' ω').toReal * (p 0 a).toReal := by
          intro a
          simp only [e, Equiv.coe_fn_symm_mk, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ,
            Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul, mul_comm, p']
        have hsum_X : ∀ a : α 0,
            H + ∑ i : Fin (m + 1), X i (e.symm (a, ω') i) =
              (H + ∑ i : Fin m, X' i (ω' i)) + cfc Real.log (exp (X 0 a)) := by
          intro a
          simp only [e, Equiv.coe_fn_symm_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            (hX 0 a).cfc_log_exp, X']
          abel
        simp_rw [hprob, mul_assoc, ← Finset.mul_sum, hsum_X]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hH' : (H + ∑ i : Fin m, X' i (ω' i)).IsHermitian := by
          refine hH.add ?_
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (hX i.succ (ω' i)).eq
        have hlieb := lieb_concavity_sum (fun a ↦ (p 0 a).toReal)
          (fun _ ↦ ENNReal.toReal_nonneg) (pmf_exists_pos_toReal (p 0))
          (H + ∑ i : Fin m, X' i (ω' i)) hH' (fun a ↦ exp (X 0 a)) (fun a ↦ (hX 0 a).posDef_exp)
        have hcomm : (H + ∑ i : Fin m, X' i (ω' i)) + cfc Real.log A0 =
            (H + cfc Real.log A0) + ∑ i : Fin m, X' i (ω' i) := by abel
        rwa [hcomm] at hlieb
      have hstep1 : ∑ ω' : ∀ i : Fin m, α i.succ, ∑ a : α 0,
            (Cslib.Probability.PMF.pi p (e.symm (a, ω'))).toReal *
              (exp (H + ∑ i : Fin (m + 1), X i (e.symm (a, ω') i))).trace.re ≤
          ∑ ω' : ∀ i : Fin m, α i.succ,
            (Cslib.Probability.PMF.pi p' ω').toReal *
              (exp ((H + cfc Real.log A0) + ∑ i : Fin m, X' i (ω' i))).trace.re :=
        Finset.sum_le_sum fun ω' _ ↦ hsplit ω'
      have hH0 : (H + cfc Real.log A0).IsHermitian := hH.add IsSelfAdjoint.cfc
      have ih := master_laplace_bound m p' (H + cfc Real.log A0) hH0 X' (fun i a ↦ hX i.succ a)
      have hfin : (H + cfc Real.log A0) +
          ∑ i : Fin m, cfc Real.log (∑ a : α i.succ, (p' i a).toReal • exp (X' i a)) =
          H + ∑ i : Fin (m + 1), cfc Real.log (∑ a : α i, (p i a).toReal • exp (X i a)) := by
        rw [Fin.sum_univ_succ]
        simp only [A0, p', X']
        abel
      rw [hfin] at ih
      exact hstep1.trans ih

private lemma exp_le_trace_re_exp_of_not_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {θ t : ℝ} (hθ : 0 < θ) (hnot : ¬ (M ≤ (t : ℂ) • (1 : Matrix ι ι ℂ))) :
    Real.exp (θ * t) ≤ (exp ((θ : ℂ) • M)).trace.re := by
  have hex : ∃ i : ι, t < hM.eigenvalues i := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have ht1 : ((t : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    refine ⟨ht1.sub hM, fun x ↦ ?_⟩
    let U : Matrix ι ι ℂ := hM.eigenvectorUnitary
    have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    have hmat : (t : ℂ) • (1 : Matrix ι ι ℂ) - M =
        U * Matrix.diagonal (fun i ↦ ((t - hM.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (t : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ ↦ (t : ℂ)) * Uᴴ := by
        rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
      conv_lhs => rw [spectral_eq_mul hM, h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      congr 2; ext i; simp [Complex.ofReal_sub]
    rw [hmat, quad_conj_diag]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr (hall i))) (star_mul_self_nonneg _)
  obtain ⟨i₀, hi₀⟩ := hex
  have hθM : ((θ : ℂ) • M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  have htr : (exp ((θ : ℂ) • M)).trace.re = ∑ i : ι, Real.exp (θ * hM.eigenvalues i) := by
    have heq : (θ : ℂ) • M = cfc (fun x : ℝ ↦ θ * x) M := by
      rw [cfc_eq_mul hM (fun x : ℝ ↦ θ * x)]
      conv_lhs => rw [spectral_eq_mul hM]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_complex]
      congr 2; ext i; simp [Complex.ofReal_mul]
    have hexp : exp ((θ : ℂ) • M) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) M := by
      rw [exp_eq_cfc_exp hθM, heq, ← cfc_comp' Real.exp (fun x : ℝ ↦ θ * x) M
        ((M.finite_real_spectrum.image _).continuousOn _)
        (M.finite_real_spectrum.continuousOn _) hM.isSelfAdjoint]
    rw [hexp, cfc_eq_mul hM (fun x : ℝ ↦ Real.exp (θ * x))]
    have hunit : (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
    rw [Matrix.trace_mul_cycle, hunit, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re]
  rw [htr]
  have hterm : Real.exp (θ * t) ≤ Real.exp (θ * hM.eigenvalues i₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi₀.le hθ.le)
  have hle : Real.exp (θ * hM.eigenvalues i₀) ≤ ∑ i : ι, Real.exp (θ * hM.eigenvalues i) :=
    Finset.single_le_sum (f := fun i ↦ Real.exp (θ * hM.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  exact hterm.trans hle

private lemma exp_le_trace_re_exp_of_not_ge {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {θ t : ℝ} (hθ : θ < 0) (hnot : ¬ ((t : ℂ) • (1 : Matrix ι ι ℂ) ≤ M)) :
    Real.exp (θ * t) ≤ (exp ((θ : ℂ) • M)).trace.re := by
  have hneg_not : ¬ (-M ≤ ((-t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    intro hle
    apply hnot
    rw [Matrix.le_iff] at hle ⊢
    have heq : M - (t : ℂ) • (1 : Matrix ι ι ℂ) =
        ((-t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (-M) := by
      simp [sub_eq_add_neg, add_comm]
    rwa [heq]
  have h := exp_le_trace_re_exp_of_not_le hM.neg (θ := -θ) (t := -t) (by linarith) hneg_not
  have h1 : (-θ) * (-t) = θ * t := by ring
  have h2 : ((-θ : ℝ) : ℂ) • (-M) = (θ : ℂ) • M := by
    simp [Complex.ofReal_neg, neg_smul, smul_neg]
  rwa [h1, h2] at h

private theorem tropp_mgf_bound {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → Matrix ι ι ℂ)
    {S θ : ℝ} (hS : 0 < S)
    (hX_psd : ∀ i a, (X i a).PosSemidef)
    (hX_ub : ∀ i a, X i a ≤ (S : ℂ) • (1 : Matrix ι ι ℂ))
    (hmean : ∑ i, ∑ a : α i, (p i a).toReal • X i a = 1) :
    ∑ ω : ∀ i, α i,
        (Cslib.Probability.PMF.pi p ω).toReal *
          (exp ((θ : ℂ) • (∑ i, X i (ω i)))).trace.re ≤
      (Fintype.card ι : ℝ) * Real.exp ((Real.exp (θ * S) - 1) / S) := by
  set c : ℝ := (Real.exp (θ * S) - 1) / S
  have hX_herm : ∀ i a, ((θ : ℂ) • X i a).IsHermitian := fun i a ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (hX_psd i a).isHermitian.eq]
  have hmaster := master_laplace_bound m p 0 Matrix.isHermitian_zero
    (fun i a ↦ (θ : ℂ) • X i a) hX_herm
  simp only [zero_add] at hmaster
  have hsmul_sum : ∀ ω : ∀ i, α i,
      (θ : ℂ) • ∑ i, X i (ω i) = ∑ i, (θ : ℂ) • X i (ω i) := fun _ ↦ Finset.smul_sum
  simp_rw [hsmul_sum]
  refine hmaster.trans ?_
  have hterm_le : ∀ i : Fin m,
      cfc Real.log (∑ a : α i, (p i a).toReal • exp ((θ : ℂ) • X i a)) ≤
        c • (∑ a : α i, (p i a).toReal • X i a) := by
    intro i
    let Eexp : Matrix ι ι ℂ := ∑ a : α i, (p i a).toReal • exp ((θ : ℂ) • X i a)
    let EX : Matrix ι ι ℂ := ∑ a : α i, (p i a).toReal • X i a
    have hEexp_pd : Eexp.PosDef :=
      posDef_sum_smul (fun a ↦ (p i a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        (pmf_exists_pos_toReal (p i)) (fun a ↦ exp ((θ : ℂ) • X i a))
        (fun a ↦ (hX_herm i a).posDef_exp)
    have hexp_le : ∀ a : α i,
        exp ((θ : ℂ) • X i a) ≤ (1 : Matrix ι ι ℂ) + (c : ℂ) • X i a := by
      intro a
      have hH := (hX_psd i a).isHermitian
      have heig_bounds : ∀ j : ι, 0 ≤ hH.eigenvalues j ∧ hH.eigenvalues j ≤ S := by
        intro j
        refine ⟨(hX_psd i a).eigenvalues_nonneg j, ?_⟩
        have hpsdS := Matrix.le_iff.mp (hX_ub i a)
        let v := (hH.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp
        have hv_norm : star v ⬝ᵥ v = 1 := by
          have h1 := hH.eigenvectorBasis.orthonormal.1 j
          have hsq : ‖(hH.eigenvectorBasis j : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by rw [h1, one_pow]
          have hre := norm_sq_euclidean_eq_re_dot (hH.eigenvectorBasis j)
          rw [hsq] at hre
          have him : (star v ⬝ᵥ v).im = 0 := by
            simp only [dotProduct, Pi.star_apply, Complex.im_sum]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
          exact Complex.ext hre.symm him
        have hmul : X i a *ᵥ v = (hH.eigenvalues j : ℂ) • v := by
          simpa [v] using hH.mulVec_eigenvectorBasis j
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsdS).2 v
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul,
          dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_sub] at hq
        have hre := (Complex.nonneg_iff.mp hq).1
        rw [Complex.ofReal_re] at hre
        linarith
      have h1 : exp ((θ : ℂ) • X i a) = cfc (fun t : ℝ ↦ Real.exp (θ * t)) (X i a) := by
        have hsmul : (θ : ℂ) • X i a = cfc (fun t : ℝ ↦ θ * t) (X i a) := by
          rw [cfc_eq_mul hH (fun t : ℝ ↦ θ * t)]
          conv_lhs => rw [spectral_eq_mul hH]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_complex]
          congr 2; ext j; simp [Complex.ofReal_mul]
        rw [exp_eq_cfc_exp (hX_herm i a), hsmul,
          ← cfc_comp' Real.exp (fun t : ℝ ↦ θ * t) (X i a)
            (((X i a).finite_real_spectrum.image _).continuousOn _)
            ((X i a).finite_real_spectrum.continuousOn _) hH.isSelfAdjoint]
      have h2 : (1 : Matrix ι ι ℂ) + (c : ℂ) • X i a = cfc (fun t : ℝ ↦ 1 + c * t) (X i a) := by
        rw [cfc_eq_mul hH (fun t : ℝ ↦ 1 + c * t)]
        let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
        have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
        have hI : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
        conv_lhs => rw [spectral_eq_mul hH, hI]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_complex, ← Matrix.add_mul,
          ← Matrix.mul_add, Matrix.diagonal_add]
        congr 2; ext j; simp [Complex.ofReal_add, Complex.ofReal_mul]
      rw [h1, h2]
      exact cfc_le_cfc_of_eigenvalues hH fun j ↦
        exp_mul_le_linear_on_Icc hS (heig_bounds j).1 (heig_bounds j).2
    have hEexp_le : Eexp ≤ (1 : Matrix ι ι ℂ) + c • EX := by
      have hsum_p : ∑ a : α i, (p i a).toReal = 1 := by
        have htsum := (p i).tsum_coe
        rw [tsum_fintype] at htsum
        rw [← ENNReal.toReal_sum (fun a _ ↦ (p i).apply_ne_top a), htsum, ENNReal.toReal_one]
      have h1 : (1 : Matrix ι ι ℂ) + c • EX =
          ∑ a : α i, (p i a).toReal • ((1 : Matrix ι ι ℂ) + (c : ℂ) • X i a) := by
        simp only [EX, Finset.smul_sum, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
          hsum_p, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ext r s; simp [Complex.real_smul]; ring
      rw [h1, Matrix.le_iff]
      have hdiff : (∑ a : α i, (p i a).toReal • ((1 : Matrix ι ι ℂ) + (c : ℂ) • X i a)) - Eexp =
          ∑ a : α i, (p i a).toReal •
            (((1 : Matrix ι ι ℂ) + (c : ℂ) • X i a) - exp ((θ : ℂ) • X i a)) := by
        simp only [Eexp, ← Finset.sum_sub_distrib, smul_sub]
      rw [hdiff]
      exact posSemidef_sum Finset.univ _ fun a _ ↦
        (Matrix.le_iff.mp (hexp_le a)).smul ENNReal.toReal_nonneg
    have hlin_pd : ((1 : Matrix ι ι ℂ) + c • EX).PosDef := by
      have h := hEexp_pd.add_posSemidef (Matrix.le_iff.mp hEexp_le)
      rwa [add_sub_cancel] at h
    have hlog1 := cfc_log_mono hEexp_pd hlin_pd hEexp_le
    have hEX_herm : EX.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.conjTranspose_smul, star_trivial, (hX_psd i a).isHermitian.eq]
    have hlog2 : cfc Real.log ((1 : Matrix ι ι ℂ) + c • EX) ≤ c • EX := by
      have hlin_eq : (1 : Matrix ι ι ℂ) + c • EX = cfc (fun t : ℝ ↦ 1 + c * t) EX := by
        rw [cfc_eq_mul hEX_herm (fun t : ℝ ↦ 1 + c * t)]
        let U : Matrix ι ι ℂ := hEX_herm.eigenvectorUnitary
        have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hEX_herm.eigenvectorUnitary.2
        have hI : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
        conv_lhs => rw [spectral_eq_mul hEX_herm, hI]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_complex, ← Matrix.add_mul,
          ← Matrix.mul_add, Matrix.diagonal_add]
        congr 2; ext j; simp [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      have hcEX_eq : c • EX = cfc (fun t : ℝ ↦ c * t) EX := by
        rw [cfc_eq_mul hEX_herm (fun t : ℝ ↦ c * t)]
        conv_lhs => rw [spectral_eq_mul hEX_herm]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_complex]
        congr 2; ext j; simp [Complex.real_smul, Complex.ofReal_mul]
      have hpos_eig : ∀ j : ι, 0 < 1 + c * hEX_herm.eigenvalues j := by
        intro j
        let v := (hEX_herm.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp
        have hv_ne : v ≠ 0 := by
          intro h0
          have h1 := hEX_herm.eigenvectorBasis.orthonormal.1 j
          have h2 : (hEX_herm.eigenvectorBasis j : EuclideanSpace ℂ ι) = 0 := by
            ext k; exact congrFun h0 k
          rw [h2, norm_zero] at h1; norm_num at h1
        have hv_norm : star v ⬝ᵥ v = 1 := by
          have h1 := hEX_herm.eigenvectorBasis.orthonormal.1 j
          have hsq : ‖(hEX_herm.eigenvectorBasis j : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
            rw [h1, one_pow]
          have hre := norm_sq_euclidean_eq_re_dot (hEX_herm.eigenvectorBasis j)
          rw [hsq] at hre
          have him : (star v ⬝ᵥ v).im = 0 := by
            simp only [dotProduct, Pi.star_apply, Complex.im_sum]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
          exact Complex.ext hre.symm him
        have hmul : EX *ᵥ v = (hEX_herm.eigenvalues j : ℂ) • v := by
          simpa [v] using hEX_herm.mulVec_eigenvectorBasis j
        have hq := hlin_pd.re_dotProduct_pos hv_ne
        have hval : star v ⬝ᵥ ((1 : Matrix ι ι ℂ) + c • EX) *ᵥ v =
            ((1 + c * hEX_herm.eigenvalues j : ℝ) : ℂ) := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmul,
            dotProduct_add, dotProduct_smul, dotProduct_smul, hv_norm]
          simp [Complex.real_smul]
        rw [hval] at hq
        simpa [RCLike.re] using hq
      rw [hlin_eq, ← cfc_comp' Real.log (fun t : ℝ ↦ 1 + c * t) EX
        ((EX.finite_real_spectrum.image _).continuousOn _)
        (EX.finite_real_spectrum.continuousOn _) hEX_herm.isSelfAdjoint, hcEX_eq]
      refine cfc_le_cfc_of_eigenvalues hEX_herm fun j ↦ ?_
      have hlog := Real.log_le_sub_one_of_pos (hpos_eig j)
      simpa only [Function.comp_def] using
        (by linarith : Real.log (1 + c * hEX_herm.eigenvalues j) ≤ c * hEX_herm.eigenvalues j)
    exact hlog1.trans hlog2
  have hsum_le :
      ∑ i : Fin m, cfc Real.log (∑ a : α i, (p i a).toReal • exp ((θ : ℂ) • X i a)) ≤
        c • (1 : Matrix ι ι ℂ) := by
    calc ∑ i : Fin m, cfc Real.log (∑ a : α i, (p i a).toReal • exp ((θ : ℂ) • X i a))
        ≤ ∑ i : Fin m, c • (∑ a : α i, (p i a).toReal • X i a) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = c • ∑ i : Fin m, ∑ a : α i, (p i a).toReal • X i a := by rw [Finset.smul_sum]
      _ = c • (1 : Matrix ι ι ℂ) := by rw [hmean]
  have hsum_herm :
      (∑ i : Fin m,
        cfc Real.log (∑ a : α i, (p i a).toReal • exp ((θ : ℂ) • X i a))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Matrix.IsHermitian.eq IsSelfAdjoint.cfc
  have hc1_herm : (c • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have htr_le := trace_re_exp_mono hsum_herm hc1_herm hsum_le
  have hexp_c1 : (exp (c • (1 : Matrix ι ι ℂ))).trace.re =
      (Fintype.card ι : ℝ) * Real.exp c := by
    have h1 : exp (c • (1 : Matrix ι ι ℂ)) = (Real.exp c : ℂ) • (1 : Matrix ι ι ℂ) := by
      have hc1 : c • (1 : Matrix ι ι ℂ) = ((c : ℂ) • (1 : Matrix ι ι ℂ)) := by
        ext r s; simp [Complex.real_smul]
      rw [hc1]
      have hH1 : ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by rw [← hc1]; exact hc1_herm
      rw [exp_eq_cfc_exp hH1, cfc_eq_mul hH1 Real.exp]
      have hU1 : (hH1.eigenvectorUnitary : Matrix ι ι ℂ) *
          (hH1.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hH1.eigenvectorUnitary.2
      have heig : ∀ j, hH1.eigenvalues j = c := by
        intro j
        let v := (hH1.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp
        have hv_ne : v ≠ 0 := by
          intro h0
          have h1 := hH1.eigenvectorBasis.orthonormal.1 j
          have h2 : (hH1.eigenvectorBasis j : EuclideanSpace ℂ ι) = 0 := by
            ext k; exact congrFun h0 k
          rw [h2, norm_zero] at h1; norm_num at h1
        have hmul := hH1.mulVec_eigenvectorBasis j
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
        have hk_eq : (c : ℂ) * v k = (hH1.eigenvalues j : ℂ) * v k := congrFun hmul k
        have hceq : (c : ℂ) = (hH1.eigenvalues j : ℂ) := mul_right_cancel₀ hk hk_eq
        exact (Complex.ofReal_injective hceq).symm
      have hdiag : Matrix.diagonal (fun j ↦ (Real.exp (hH1.eigenvalues j) : ℂ)) =
          (Real.exp c : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, heig a,
            smul_eq_mul, mul_one]
        · simp [hab]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    rw [h1, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
    ring
  linarith

end TroppMasterBound

/-! ### 2. Real Matrix Chernoff Bound (Theorem `thm:mcb`, `main.tex:571`) -/

section RealMatrixChernoff

variable {V : Type*} [Fintype V]

private lemma loewnerLe_iff_posSemidef {α : Type*} [Finite α] {A B : Matrix α α ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LoewnerLe A B ↔ (B - A).PosSemidef := by
  have : Fintype α := Fintype.ofFinite α
  constructor
  · intro h
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB.sub hA, fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [h.quad_le x]
  · intro h
    refine loewnerLe_of_quad_le hA hB fun x ↦ ?_
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq
    linarith

private lemma posSemidef_map_ofReal_iff {α : Type*} [Finite α] {A : Matrix α α ℝ} :
    (A.map (Complex.ofReal : ℝ → ℂ)).PosSemidef ↔ A.PosSemidef := by
  classical
  have : Fintype α := Fintype.ofFinite α
  constructor
  · intro hC
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : A.IsHermitian := by
      ext i j
      have h := congrFun (congrFun hC.isHermitian.eq i) j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal] at h
      exact Complex.ofReal_injective h
    refine ⟨hH, fun x ↦ ?_⟩
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (fun i ↦ (x i : ℂ))
    have hre := (Complex.nonneg_iff.mp hq).1
    have heq : (star (fun i ↦ (x i : ℂ)) ⬝ᵥ
        (A.map (Complex.ofReal : ℝ → ℂ)) *ᵥ (fun i ↦ (x i : ℂ))).re =
        star x ⬝ᵥ A *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal, Complex.re_sum, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rwa [← heq]
  · intro hR
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (A.map (Complex.ofReal : ℝ → ℂ)).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]
      congr 1
      have h := congrFun (congrFun hR.isHermitian.eq i) j
      simpa using h
    refine ⟨hH, fun z ↦ ?_⟩
    let x : α → ℝ := fun i ↦ (z i).re
    let y : α → ℝ := fun i ↦ (z i).im
    have hsym : ∀ i j, A i j = A j i := fun i j ↦ by
      have h := congrFun (congrFun hR.isHermitian.eq j) i
      simpa using h
    have hquad : star z ⬝ᵥ (A.map (Complex.ofReal : ℝ → ℂ)) *ᵥ z =
        ((star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y : ℝ) : ℂ) := by
      have him_zero : ∑ i, ∑ j, A i j * (x i * y j - y i * x j) = 0 := by
        have hneg : ∑ i, ∑ j, A i j * (x i * y j - y i * x j) =
            -(∑ i, ∑ j, A i j * (x i * y j - y i * x j)) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsym j i]; ring
        linarith
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
          Complex.star_def, Complex.re_sum, Complex.ofReal_re, star_trivial]
        simp_rw [Finset.mul_sum, Complex.re_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, x, y]
        ring
      · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
          Complex.star_def, Complex.im_sum, Complex.ofReal_im]
        simp_rw [Finset.mul_sum, Complex.im_sum]
        have hterm : ∀ i j, ((starRingEnd ℂ) (z i) * ((A i j : ℂ) * z j)).im =
            A i j * (x i * y j - y i * x j) := fun i j ↦ by
          simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im, x, y]
          ring
        simp_rw [hterm]
        exact him_zero
    rw [hquad]
    have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 x
    have hy := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 y
    exact Complex.zero_le_real.mpr (add_nonneg hx hy)

private lemma real_spectral_eq_mul [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix V V ℝ) *
      Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Function.comp_def] using h

private lemma quad_conj_transpose {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (M : Matrix β β ℝ) (y : α → ℝ) :
    y ⬝ᵥ (A * M * Aᵀ) *ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ M *ᵥ (Aᵀ *ᵥ y) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

private lemma mulVec_eq_zero_of_dotProduct_eq_zero {M : Matrix V V ℝ}
    (hM : M.PosSemidef) {z : V → ℝ} (hz : z ⬝ᵥ M *ᵥ z = 0) : M *ᵥ z = 0 := by
  classical
  let U : Matrix V V ℝ := hM.isHermitian.eigenvectorUnitary
  have hM_spec : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᵀ :=
    real_spectral_eq_mul hM.isHermitian
  have hq : ∀ i, hM.isHermitian.eigenvalues i * (Uᵀ *ᵥ z) i ^ 2 = 0 := by
    have hsum : ∑ i, hM.isHermitian.eigenvalues i * (Uᵀ *ᵥ z) i ^ 2 = 0 := by
      rw [hM_spec, quad_conj_transpose] at hz
      simpa only [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm, mul_comm] using hz
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hM.eigenvalues_nonneg j) (sq_nonneg _)).mp hsum i (Finset.mem_univ i)
  rw [hM_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdz : Matrix.diagonal hM.isHermitian.eigenvalues *ᵥ (Uᵀ *ᵥ z) = 0 := by
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp (hq i) with h | h
    · rw [h, zero_mul]
    · rw [sq_eq_zero_iff.mp h, mul_zero]
  rw [hdz, Matrix.mulVec_zero]

private lemma loewner_compress_equiv [DecidableEq V] {Z : Matrix V V ℝ} (hZ : Z.PosSemidef) :
    let ι := {i : V // 0 < hZ.isHermitian.eigenvalues i}
    ∃ W : Matrix ι V ℝ,
      W * Z * Wᵀ = 1 ∧
      (∀ {Y : Matrix V V ℝ}, Y.IsHermitian →
        (∀ x : V → ℝ, x ⬝ᵥ Z *ᵥ x = 0 → Y *ᵥ x = 0) →
        ∀ a : ℝ,
          (LoewnerLe (a • Z) Y ↔ LoewnerLe (a • (1 : Matrix ι ι ℝ)) (W * Y * Wᵀ)) ∧
          (LoewnerLe Y (a • Z) ↔ LoewnerLe (W * Y * Wᵀ) (a • (1 : Matrix ι ι ℝ)))) := by
  classical
  let ι := {i : V // 0 < hZ.isHermitian.eigenvalues i}
  let U : Matrix V V ℝ := hZ.isHermitian.eigenvectorUnitary
  have hU1 : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hZ.isHermitian.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hU2 : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hZ.isHermitian.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hZ_spec : Z = U * Matrix.diagonal hZ.isHermitian.eigenvalues * Uᵀ :=
    real_spectral_eq_mul hZ.isHermitian
  let W : Matrix ι V ℝ :=
    Matrix.of fun i v ↦ (Real.sqrt (hZ.isHermitian.eigenvalues i.1))⁻¹ * U v i.1
  have hWU : ∀ (i : ι) (j : V), (W * U) i j =
      if i.1 = j then (Real.sqrt (hZ.isHermitian.eigenvalues i.1))⁻¹ else 0 := by
    intro i j
    simp only [Matrix.mul_apply, W, Matrix.of_apply]
    have horth : ∑ v : V, U v i.1 * U v j = if i.1 = j then 1 else 0 := by
      have h := congrFun (congrFun hU2 i.1) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, horth]
    split_ifs <;> ring
  have hWZWT : W * Z * Wᵀ = 1 := by
    have h1 : W * Z * Wᵀ = (W * U) * Matrix.diagonal hZ.isHermitian.eigenvalues * (W * U)ᵀ := by
      conv_lhs => rw [hZ_spec]
      simp only [Matrix.mul_assoc, Matrix.transpose_mul]
    rw [h1]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, hWU]
    by_cases hij : i = j
    · subst hij
      have hpos := i.2
      simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single i.1]
      · simp only [↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
        calc (Real.sqrt (hZ.isHermitian.eigenvalues i.1))⁻¹ *
              hZ.isHermitian.eigenvalues i.1 * (Real.sqrt (hZ.isHermitian.eigenvalues i.1))⁻¹
            = hZ.isHermitian.eigenvalues i.1 /
                (Real.sqrt (hZ.isHermitian.eigenvalues i.1)) ^ 2 := by
              ring
          _ = hZ.isHermitian.eigenvalues i.1 / hZ.isHermitian.eigenvalues i.1 := by
              rw [Real.sq_sqrt hpos.le]
          _ = 1 := div_self hpos.ne'
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp only [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : j.1 = k
      · subst hkj; simp [hne]
      · simp [hkj]
  have hker_decomp : ∀ x : V → ℝ,
      ∃ (y : ι → ℝ) (z : V → ℝ), x = Wᵀ *ᵥ y + z ∧ z ⬝ᵥ Z *ᵥ z = 0 := by
    intro x
    let c : V → ℝ := Uᵀ *ᵥ x
    let y : ι → ℝ := fun i ↦ Real.sqrt (hZ.isHermitian.eigenvalues i.1) * c i.1
    let z : V → ℝ := x - Wᵀ *ᵥ y
    refine ⟨y, z, by dsimp only [z]; abel, ?_⟩
    have hWty : Wᵀ *ᵥ y = U *ᵥ (fun k ↦ if 0 < hZ.isHermitian.eigenvalues k then c k else 0) := by
      ext v
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W, Matrix.of_apply, y]
      have h1 : ∑ i : ι, (Real.sqrt (hZ.isHermitian.eigenvalues i.1))⁻¹ * U v i.1 *
          (Real.sqrt (hZ.isHermitian.eigenvalues i.1) * c i.1) =
          ∑ i : ι, U v i.1 * c i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq : Real.sqrt (hZ.isHermitian.eigenvalues i.1) ≠ 0 :=
          (Real.sqrt_pos.mpr i.2).ne'
        field_simp [hsq]
      rw [h1]
      have hsub := Finset.sum_subtype (p := fun k : V ↦ 0 < hZ.isHermitian.eigenvalues k)
        (F := Subtype.fintype _)
        (Finset.univ.filter fun k : V ↦ 0 < hZ.isHermitian.eigenvalues k)
        (fun k ↦ by simp) (fun k ↦ U v k * c k)
      rw [← hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hUz : Uᵀ *ᵥ z = fun k ↦ if 0 < hZ.isHermitian.eigenvalues k then 0 else c k := by
      have hx_eq : x = U *ᵥ c := by
        simp only [c, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
      have hz_eq : z = U *ᵥ (fun k ↦ if 0 < hZ.isHermitian.eigenvalues k then 0 else c k) := by
        dsimp only [z]
        rw [hWty, hx_eq, ← Matrix.mulVec_sub]
        congr 1; ext k; by_cases hk : 0 < hZ.isHermitian.eigenvalues k <;> simp [hk]
      rw [hz_eq, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    conv_lhs => rw [hZ_spec]
    rw [quad_conj_transpose, hUz]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hpos : 0 < hZ.isHermitian.eigenvalues k
    · simp [hpos]
    · have h0 : hZ.isHermitian.eigenvalues k = 0 :=
        le_antisymm (not_lt.mp hpos) (hZ.eigenvalues_nonneg k)
      simp [h0]
  have hZ_ker : ∀ z : V → ℝ, z ⬝ᵥ Z *ᵥ z = 0 → Z *ᵥ z = 0 := fun z hz ↦
    mulVec_eq_zero_of_dotProduct_eq_zero hZ hz
  refine ⟨W, hWZWT, fun {Y} hY_herm hYker a ↦ ?_⟩
  have hconj : ∀ {M : Matrix V V ℝ}, (∀ z, z ⬝ᵥ Z *ᵥ z = 0 → M *ᵥ z = 0) →
      M.IsHermitian → (M.PosSemidef ↔ (W * M * Wᵀ).PosSemidef) := by
    intro M hMker hMherm
    have hM_sym : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMherm.eq
    have hWMW_herm : (W * M * Wᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hM_sym, Matrix.mul_assoc]
    constructor
    · intro hM
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hWMW_herm, fun y ↦ ?_⟩
      simp only [star_trivial]
      rw [quad_conj_transpose]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Wᵀ *ᵥ y)
    · intro hWMW
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hMherm, fun x ↦ ?_⟩
      obtain ⟨y, z, rfl, hz⟩ := hker_decomp x
      have hMz : M *ᵥ z = 0 := hMker z hz
      have hzM : z ⬝ᵥ M *ᵥ (Wᵀ *ᵥ y) = 0 := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym, dotProduct_comm,
          hMz, dotProduct_zero]
      have hq : star (Wᵀ *ᵥ y + z) ⬝ᵥ M *ᵥ (Wᵀ *ᵥ y + z) = star y ⬝ᵥ (W * M * Wᵀ) *ᵥ y := by
        simp only [star_trivial, Matrix.mulVec_add, hMz, add_zero, add_dotProduct, hzM, add_zero]
        exact (quad_conj_transpose W M y).symm
      rw [hq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hWMW).2 y
  have haZ_herm : (a • Z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hZ.isHermitian.eq]
  have hWYW_herm : (W * Y * Wᵀ).IsHermitian := by
    have hY_sym : Yᵀ = Y := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hY_herm.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hY_sym, Matrix.mul_assoc]
  have ha1_herm : (a • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have h1 : LoewnerLe (a • Z) Y ↔ LoewnerLe (a • (1 : Matrix ι ι ℝ)) (W * Y * Wᵀ) := by
    have hmat : W * (Y - a • Z) * Wᵀ = W * Y * Wᵀ - a • (1 : Matrix ι ι ℝ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWZWT]
    have hker : ∀ z, z ⬝ᵥ Z *ᵥ z = 0 → (Y - a • Z) *ᵥ z = 0 := fun z hz ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hYker z hz, hZ_ker z hz, smul_zero, sub_zero]
    rw [loewnerLe_iff_posSemidef haZ_herm hY_herm,
      loewnerLe_iff_posSemidef ha1_herm hWYW_herm, ← hmat]
    exact hconj hker (hY_herm.sub haZ_herm)
  have h2 : LoewnerLe Y (a • Z) ↔ LoewnerLe (W * Y * Wᵀ) (a • (1 : Matrix ι ι ℝ)) := by
    have hmat : W * (a • Z - Y) * Wᵀ = a • (1 : Matrix ι ι ℝ) - W * Y * Wᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWZWT]
    have hker : ∀ z, z ⬝ᵥ Z *ᵥ z = 0 → (a • Z - Y) *ᵥ z = 0 := fun z hz ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hYker z hz, hZ_ker z hz, smul_zero, sub_zero]
    rw [loewnerLe_iff_posSemidef hY_herm haZ_herm,
      loewnerLe_iff_posSemidef hWYW_herm ha1_herm, ← hmat]
    exact hconj hker (haZ_herm.sub hY_herm)
  exact ⟨h1, h2⟩

private lemma ker_le_of_loewner_smul {Y Z : Matrix V V ℝ} {S : ℝ}
    (hY : Y.PosSemidef) (hYZ : LoewnerLe Y (S • Z)) :
    ∀ x : V → ℝ, x ⬝ᵥ Z *ᵥ x = 0 → Y *ᵥ x = 0 := by
  intro x hx
  have h1 : 0 ≤ x ⬝ᵥ Y *ᵥ x := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 x
  have h2 := hYZ.quad_le x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hx, mul_zero] at h2
  have h0 : x ⬝ᵥ Y *ᵥ x = 0 := le_antisymm h2 h1
  exact mulVec_eq_zero_of_dotProduct_eq_zero hY h0

/-- **Theorem `thm:mcb` (Upper Tail, `main.tex:571`)**: Let `Y_1, …, Y_m` be independent
finite-support real symmetric positive semidefinite random `V × V` matrices with `Y_i ⪯ S • Z` and
`∑_i E[Y_i] = Z`. Then for every `ε ∈ (0, 1]` and `S > 0`,
`Pr[¬ (∑_i Y_i ⪯ (1 + ε) • Z)] ≤ |V| * exp (-ε² / (3 * S))`. -/
theorem thm_mcb_upper {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Y : ∀ i, α i → Matrix V V ℝ) (Z : Matrix V V ℝ)
    {S ε : ℝ} (hS : 0 < S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hZ : Z.PosSemidef)
    (hY_psd : ∀ i a, (Y i a).PosSemidef)
    (hY_ub : ∀ i a, LoewnerLe (Y i a) (S • Z))
    (hmean : ∑ i : Fin m, ∑ a : α i, (p i a).toReal • Y i a = Z) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ¬ LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z)}).toReal ≤
      (Fintype.card V : ℝ) * Real.exp (-ε ^ 2 / (3 * S)) := by
  classical
  let ι := {i : V // 0 < hZ.isHermitian.eigenvalues i}
  obtain ⟨W, hWZWT, hcomp⟩ := loewner_compress_equiv hZ
  let X : ∀ i : Fin m, α i → Matrix ι ι ℂ :=
    fun i a ↦ (W * Y i a * Wᵀ).map (Complex.ofReal : ℝ → ℂ)
  have hker_i : ∀ i a (x : V → ℝ), x ⬝ᵥ Z *ᵥ x = 0 → Y i a *ᵥ x = 0 := fun i a ↦
    ker_le_of_loewner_smul (hY_psd i a) (hY_ub i a)
  have hWY_herm : ∀ i a, (W * Y i a * Wᵀ).IsHermitian := fun i a ↦ by
    have hsym : (Y i a)ᵀ = Y i a := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hY_psd i a).isHermitian.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  have hX_psd : ∀ i a, (X i a).PosSemidef := by
    intro i a
    rw [posSemidef_map_ofReal_iff]
    have h0 := (hcomp (hY_psd i a).isHermitian (hker_i i a) 0).1.mp
      ((loewnerLe_iff_posSemidef (by simp) (hY_psd i a).isHermitian).mpr
        (by simpa using hY_psd i a))
    have h0' := (loewnerLe_iff_posSemidef (by simp) (hWY_herm i a)).mp h0
    simpa using h0'
  have hX_ub : ∀ i a, X i a ≤ (S : ℂ) • (1 : Matrix ι ι ℂ) := by
    intro i a
    have hS1 : (S • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    have hR := (loewnerLe_iff_posSemidef (hWY_herm i a) hS1).mp
      ((hcomp (hY_psd i a).isHermitian (hker_i i a) S).2.mp (hY_ub i a))
    rw [Matrix.le_iff]
    have hmap : ((S • (1 : Matrix ι ι ℝ) - W * Y i a * Wᵀ).map (Complex.ofReal : ℝ → ℂ)) =
        (S : ℂ) • (1 : Matrix ι ι ℂ) - X i a := by
      ext r c; by_cases h : r = c <;> simp [X, h]
    rw [← hmap, posSemidef_map_ofReal_iff]
    exact hR
  have hX_mean : ∑ i : Fin m, ∑ a : α i, (p i a).toReal • X i a = 1 := by
    have hR : ∑ i : Fin m, ∑ a : α i, (p i a).toReal • (W * Y i a * Wᵀ) = 1 := by
      calc ∑ i : Fin m, ∑ a : α i, (p i a).toReal • (W * Y i a * Wᵀ)
          = W * (∑ i : Fin m, ∑ a : α i, (p i a).toReal • Y i a) * Wᵀ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = W * Z * Wᵀ := by rw [hmean]
        _ = 1 := hWZWT
    ext r c
    have hrc := congrFun (congrFun hR r) c
    have hlhs : (∑ i : Fin m, ∑ a : α i, (p i a).toReal • X i a) r c =
        (((∑ i : Fin m, ∑ a : α i, (p i a).toReal • (W * Y i a * Wᵀ)) r c : ℝ) : ℂ) := by
      simp only [X, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hlhs, hrc]
    by_cases h : r = c <;> simp [Matrix.one_apply, h]
  set θ : ℝ := Real.log (1 + ε) / S
  have hθ_pos : 0 < θ := div_pos (Real.log_pos (by linarith)) hS
  have hmgf := tropp_mgf_bound p X hS hX_psd hX_ub hX_mean (θ := θ)
  have hprob_markov :
      Real.exp (θ * (1 + ε)) *
        ((Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | ¬ LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z)}).toReal ≤
        ∑ ω : ∀ i, α i,
          (Cslib.Probability.PMF.pi p ω).toReal *
            (exp ((θ : ℂ) • (∑ i, X i (ω i)))).trace.re := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have htr_nn : 0 ≤ (exp ((θ : ℂ) • (∑ i, X i (ω i)))).trace.re := by
      have hH : ((θ : ℂ) • (∑ i, X i (ω i))).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hX_psd i (ω i)).isHermitian.eq
      rw [trace_re_eq_sum_eigenvalues hH.posDef_exp.isHermitian]
      exact Finset.sum_nonneg fun i _ ↦ (hH.posDef_exp.eigenvalues_pos i).le
    split_ifs with hbad
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hsum_herm : (∑ i, Y i (ω i)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hY_psd i (ω i)).isHermitian.eq
      have hsum_ker : ∀ x : V → ℝ, x ⬝ᵥ Z *ᵥ x = 0 → (∑ i, Y i (ω i)) *ᵥ x = 0 := fun x hx ↦ by
        rw [Matrix.sum_mulVec]
        exact Finset.sum_eq_zero fun i _ ↦ hker_i i (ω i) x hx
      have hnot_R : ¬ LoewnerLe (W * (∑ i, Y i (ω i)) * Wᵀ) ((1 + ε) • (1 : Matrix ι ι ℝ)) :=
        fun h ↦ hbad ((hcomp hsum_herm hsum_ker (1 + ε)).2.mpr h)
      have hnot_C : ¬ (∑ i, X i (ω i) ≤ ((1 + ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
        intro hC
        apply hnot_R
        have hWsum_herm : (W * (∑ i, Y i (ω i)) * Wᵀ).IsHermitian := by
          have hsumW : W * (∑ i, Y i (ω i)) * Wᵀ = ∑ i, W * Y i (ω i) * Wᵀ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul]
          rw [hsumW, Matrix.IsHermitian, Matrix.conjTranspose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (hWY_herm i (ω i)).eq
        have he1 : ((1 + ε) • (1 : Matrix ι ι ℝ)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
        rw [loewnerLe_iff_posSemidef hWsum_herm he1, ← posSemidef_map_ofReal_iff]
        have hmap : (((1 + ε) • (1 : Matrix ι ι ℝ) - W * (∑ i, Y i (ω i)) * Wᵀ).map
            (Complex.ofReal : ℝ → ℂ)) =
            ((1 + ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ i, X i (ω i) := by
          have hsumW : W * (∑ i, Y i (ω i)) * Wᵀ = ∑ i, W * Y i (ω i) * Wᵀ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul]
          rw [hsumW]
          ext r c; by_cases h : r = c <;> simp [X, h]
        rw [hmap]
        exact Matrix.le_iff.mp hC
      have hXsum_herm : (∑ i, X i (ω i)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hX_psd i (ω i)).isHermitian.eq
      exact exp_le_trace_re_exp_of_not_le hXsum_herm hθ_pos hnot_C
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg htr_nn
  have hcombined := hprob_markov.trans hmgf
  have hcard : (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le (fun i : V ↦ 0 < hZ.isHermitian.eigenvalues i)
  have hexp_eval : Real.exp (θ * S) = 1 + ε := by
    have hmul : θ * S = Real.log (1 + ε) := div_mul_cancel₀ _ hS.ne'
    rw [hmul, Real.exp_log (by linarith)]
  rw [hexp_eval] at hcombined
  have hdiv : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ¬ LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z)}).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp ((ε - (1 + ε) * Real.log (1 + ε)) / S) := by
    have hpos := Real.exp_pos (θ * (1 + ε))
    refine le_of_mul_le_mul_left ?_ hpos
    calc Real.exp (θ * (1 + ε)) * ((Cslib.Probability.PMF.pi p).toOuterMeasure
            {ω | ¬ LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z)}).toReal
        ≤ (Fintype.card ι : ℝ) * Real.exp ((1 + ε - 1) / S) := hcombined
      _ = Real.exp (θ * (1 + ε)) *
            ((Fintype.card ι : ℝ) * Real.exp ((ε - (1 + ε) * Real.log (1 + ε)) / S)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp only [θ]
          field_simp [hS.ne']
          ring
  have hkl := kl_upper_quad_bound hε0.le hε1
  have hexp_le : Real.exp ((ε - (1 + ε) * Real.log (1 + ε)) / S) ≤
      Real.exp (-ε ^ 2 / (3 * S)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnum : ε - (1 + ε) * Real.log (1 + ε) ≤ -ε ^ 2 / 3 := by linarith
    have hdivS := div_le_div_of_nonneg_right hnum hS.le
    calc (ε - (1 + ε) * Real.log (1 + ε)) / S ≤ (-ε ^ 2 / 3) / S := hdivS
      _ = -ε ^ 2 / (3 * S) := by ring
  calc ((Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | ¬ LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z)}).toReal
      ≤ (Fintype.card ι : ℝ) * Real.exp ((ε - (1 + ε) * Real.log (1 + ε)) / S) := hdiv
    _ ≤ (Fintype.card V : ℝ) * Real.exp (-ε ^ 2 / (3 * S)) :=
        mul_le_mul hcard hexp_le (Real.exp_pos _).le (Nat.cast_nonneg _)

/-- **Theorem `thm:mcb` (Lower Tail, `main.tex:571`)**: Let `Y_1, …, Y_m` be independent
finite-support real symmetric positive semidefinite random `V × V` matrices with `Y_i ⪯ S • Z` and
`∑_i E[Y_i] = Z`. Then for every `ε ∈ (0, 1]` and `S > 0`,
`Pr[¬ ((1 - ε) • Z ⪯ ∑_i Y_i)] ≤ |V| * exp (-ε² / (2 * S))`. -/
theorem thm_mcb_lower {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Y : ∀ i, α i → Matrix V V ℝ) (Z : Matrix V V ℝ)
    {S ε : ℝ} (hS : 0 < S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hZ : Z.PosSemidef)
    (hY_psd : ∀ i a, (Y i a).PosSemidef)
    (hY_ub : ∀ i a, LoewnerLe (Y i a) (S • Z))
    (hmean : ∑ i : Fin m, ∑ a : α i, (p i a).toReal • Y i a = Z) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ¬ LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i))}).toReal ≤
      (Fintype.card V : ℝ) * Real.exp (-ε ^ 2 / (2 * S)) := by
  classical
  by_cases hε_eq1 : ε = 1
  · subst hε_eq1
    have hempty : {ω : ∀ i, α i | ¬ LoewnerLe ((1 - (1 : ℝ)) • Z) (∑ i, Y i (ω i))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, sub_self,
        zero_smul]
      have hsum_psd : (∑ i, Y i (ω i)).PosSemidef :=
        posSemidef_sum Finset.univ _ fun i _ ↦ hY_psd i (ω i)
      exact (loewnerLe_iff_posSemidef Matrix.isHermitian_zero hsum_psd.isHermitian).mpr
        (by simpa using hsum_psd)
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  have hε_lt1 : ε < 1 := lt_of_le_of_ne hε1 hε_eq1
  let ι := {i : V // 0 < hZ.isHermitian.eigenvalues i}
  obtain ⟨W, hWZWT, hcomp⟩ := loewner_compress_equiv hZ
  let X : ∀ i : Fin m, α i → Matrix ι ι ℂ :=
    fun i a ↦ (W * Y i a * Wᵀ).map (Complex.ofReal : ℝ → ℂ)
  have hker_i : ∀ i a (x : V → ℝ), x ⬝ᵥ Z *ᵥ x = 0 → Y i a *ᵥ x = 0 := fun i a ↦
    ker_le_of_loewner_smul (hY_psd i a) (hY_ub i a)
  have hWY_herm : ∀ i a, (W * Y i a * Wᵀ).IsHermitian := fun i a ↦ by
    have hsym : (Y i a)ᵀ = Y i a := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hY_psd i a).isHermitian.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  have hX_psd : ∀ i a, (X i a).PosSemidef := by
    intro i a
    rw [posSemidef_map_ofReal_iff]
    have h0 := (hcomp (hY_psd i a).isHermitian (hker_i i a) 0).1.mp
      ((loewnerLe_iff_posSemidef (by simp) (hY_psd i a).isHermitian).mpr
        (by simpa using hY_psd i a))
    have h0' := (loewnerLe_iff_posSemidef (by simp) (hWY_herm i a)).mp h0
    simpa using h0'
  have hX_ub : ∀ i a, X i a ≤ (S : ℂ) • (1 : Matrix ι ι ℂ) := by
    intro i a
    have hS1 : (S • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    have hR := (loewnerLe_iff_posSemidef (hWY_herm i a) hS1).mp
      ((hcomp (hY_psd i a).isHermitian (hker_i i a) S).2.mp (hY_ub i a))
    rw [Matrix.le_iff]
    have hmap : ((S • (1 : Matrix ι ι ℝ) - W * Y i a * Wᵀ).map (Complex.ofReal : ℝ → ℂ)) =
        (S : ℂ) • (1 : Matrix ι ι ℂ) - X i a := by
      ext r c; by_cases h : r = c <;> simp [X, h]
    rw [← hmap, posSemidef_map_ofReal_iff]
    exact hR
  have hX_mean : ∑ i : Fin m, ∑ a : α i, (p i a).toReal • X i a = 1 := by
    have hR : ∑ i : Fin m, ∑ a : α i, (p i a).toReal • (W * Y i a * Wᵀ) = 1 := by
      calc ∑ i : Fin m, ∑ a : α i, (p i a).toReal • (W * Y i a * Wᵀ)
          = W * (∑ i : Fin m, ∑ a : α i, (p i a).toReal • Y i a) * Wᵀ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = W * Z * Wᵀ := by rw [hmean]
        _ = 1 := hWZWT
    ext r c
    have hrc := congrFun (congrFun hR r) c
    have hlhs : (∑ i : Fin m, ∑ a : α i, (p i a).toReal • X i a) r c =
        (((∑ i : Fin m, ∑ a : α i, (p i a).toReal • (W * Y i a * Wᵀ)) r c : ℝ) : ℂ) := by
      simp only [X, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hlhs, hrc]
    by_cases h : r = c <;> simp [Matrix.one_apply, h]
  set θ : ℝ := Real.log (1 - ε) / S
  have hθ_neg : θ < 0 := div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hS
  have hmgf := tropp_mgf_bound p X hS hX_psd hX_ub hX_mean (θ := θ)
  have hprob_markov :
      Real.exp (θ * (1 - ε)) *
        ((Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | ¬ LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i))}).toReal ≤
        ∑ ω : ∀ i, α i,
          (Cslib.Probability.PMF.pi p ω).toReal *
            (exp ((θ : ℂ) • (∑ i, X i (ω i)))).trace.re := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have htr_nn : 0 ≤ (exp ((θ : ℂ) • (∑ i, X i (ω i)))).trace.re := by
      have hH : ((θ : ℂ) • (∑ i, X i (ω i))).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hX_psd i (ω i)).isHermitian.eq
      rw [trace_re_eq_sum_eigenvalues hH.posDef_exp.isHermitian]
      exact Finset.sum_nonneg fun i _ ↦ (hH.posDef_exp.eigenvalues_pos i).le
    split_ifs with hbad
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hsum_herm : (∑ i, Y i (ω i)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hY_psd i (ω i)).isHermitian.eq
      have hsum_ker : ∀ x : V → ℝ, x ⬝ᵥ Z *ᵥ x = 0 → (∑ i, Y i (ω i)) *ᵥ x = 0 := fun x hx ↦ by
        rw [Matrix.sum_mulVec]
        exact Finset.sum_eq_zero fun i _ ↦ hker_i i (ω i) x hx
      have hnot_R : ¬ LoewnerLe ((1 - ε) • (1 : Matrix ι ι ℝ)) (W * (∑ i, Y i (ω i)) * Wᵀ) :=
        fun h ↦ hbad ((hcomp hsum_herm hsum_ker (1 - ε)).1.mpr h)
      have hnot_C : ¬ (((1 - ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ ∑ i, X i (ω i)) := by
        intro hC
        apply hnot_R
        have hWsum_herm : (W * (∑ i, Y i (ω i)) * Wᵀ).IsHermitian := by
          have hsumW : W * (∑ i, Y i (ω i)) * Wᵀ = ∑ i, W * Y i (ω i) * Wᵀ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul]
          rw [hsumW, Matrix.IsHermitian, Matrix.conjTranspose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (hWY_herm i (ω i)).eq
        have he1 : ((1 - ε) • (1 : Matrix ι ι ℝ)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
        rw [loewnerLe_iff_posSemidef he1 hWsum_herm, ← posSemidef_map_ofReal_iff]
        have hmap : ((W * (∑ i, Y i (ω i)) * Wᵀ - (1 - ε) • (1 : Matrix ι ι ℝ)).map
            (Complex.ofReal : ℝ → ℂ)) =
            ∑ i, X i (ω i) - ((1 - ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          have hsumW : W * (∑ i, Y i (ω i)) * Wᵀ = ∑ i, W * Y i (ω i) * Wᵀ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul]
          rw [hsumW]
          ext r c; by_cases h : r = c <;> simp [X, h]
        rw [hmap]
        exact Matrix.le_iff.mp hC
      have hXsum_herm : (∑ i, X i (ω i)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hX_psd i (ω i)).isHermitian.eq
      exact exp_le_trace_re_exp_of_not_ge hXsum_herm hθ_neg hnot_C
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg htr_nn
  have hcombined := hprob_markov.trans hmgf
  have hcard : (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le (fun i : V ↦ 0 < hZ.isHermitian.eigenvalues i)
  have hexp_eval : Real.exp (θ * S) = 1 - ε := by
    have hmul : θ * S = Real.log (1 - ε) := div_mul_cancel₀ _ hS.ne'
    rw [hmul, Real.exp_log (by linarith)]
  rw [hexp_eval] at hcombined
  have hdiv : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ¬ LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i))}).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp ((-ε - (1 - ε) * Real.log (1 - ε)) / S) := by
    have hpos := Real.exp_pos (θ * (1 - ε))
    refine le_of_mul_le_mul_left ?_ hpos
    calc Real.exp (θ * (1 - ε)) * ((Cslib.Probability.PMF.pi p).toOuterMeasure
            {ω | ¬ LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i))}).toReal
        ≤ (Fintype.card ι : ℝ) * Real.exp ((1 - ε - 1) / S) := hcombined
      _ = Real.exp (θ * (1 - ε)) *
            ((Fintype.card ι : ℝ) * Real.exp ((-ε - (1 - ε) * Real.log (1 - ε)) / S)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp only [θ]
          field_simp [hS.ne']
          ring
  have hkl := kl_lower_quad_bound hε0.le hε_lt1
  have hexp_le : Real.exp ((-ε - (1 - ε) * Real.log (1 - ε)) / S) ≤
      Real.exp (-ε ^ 2 / (2 * S)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnum : -ε - (1 - ε) * Real.log (1 - ε) ≤ -ε ^ 2 / 2 := by linarith
    have hdivS := div_le_div_of_nonneg_right hnum hS.le
    calc (-ε - (1 - ε) * Real.log (1 - ε)) / S ≤ (-ε ^ 2 / 2) / S := hdivS
      _ = -ε ^ 2 / (2 * S) := by ring
  calc ((Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | ¬ LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i))}).toReal
      ≤ (Fintype.card ι : ℝ) * Real.exp ((-ε - (1 - ε) * Real.log (1 - ε)) / S) := hdiv
    _ ≤ (Fintype.card V : ℝ) * Real.exp (-ε ^ 2 / (2 * S)) :=
        mul_le_mul hcard hexp_le (Real.exp_pos _).le (Nat.cast_nonneg _)

/-- **Theorem `thm:mcb` (Two-Sided Spectral Approximation Bound, `main.tex:571`)**:
With failure probability at most `2 * |V| * exp (-ε² / (3 * S))`, the independent sum
`Y = ∑_i Y_i` satisfies both `(1 - ε) • Z ⪯ Y` and `Y ⪯ (1 + ε) • Z`. -/
theorem thm_mcb_two_sided {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Y : ∀ i, α i → Matrix V V ℝ) (Z : Matrix V V ℝ)
    {S ε : ℝ} (hS : 0 < S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hZ : Z.PosSemidef)
    (hY_psd : ∀ i a, (Y i a).PosSemidef)
    (hY_ub : ∀ i a, LoewnerLe (Y i a) (S • Z))
    (hmean : ∑ i : Fin m, ∑ a : α i, (p i a).toReal • Y i a = Z) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ¬ (LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i)) ∧
          LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z))}).toReal ≤
      2 * (Fintype.card V : ℝ) * Real.exp (-ε ^ 2 / (3 * S)) := by
  let μ := (Cslib.Probability.PMF.pi p).toOuterMeasure
  let A : Set (∀ i, α i) := {ω | ¬ LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i))}
  let B : Set (∀ i, α i) := {ω | ¬ LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z)}
  have hunion : (μ {ω | ¬ (LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i)) ∧
      LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z))}).toReal ≤
      (μ A).toReal + (μ B).toReal := by
    classical
    dsimp only [μ]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    dsimp only [A, B, Set.mem_ofPred_eq]
    by_cases h1 : LoewnerLe ((1 - ε) • Z) (∑ i, Y i (ω i)) <;>
      by_cases h2 : LoewnerLe (∑ i, Y i (ω i)) ((1 + ε) • Z) <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        ↓reduceIte, zero_add, add_zero, le_refl, le_add_iff_nonneg_left];
      exact ENNReal.toReal_nonneg
  have hlo := thm_mcb_lower p Y Z hS hε0 hε1 hZ hY_psd hY_ub hmean
  have hhi := thm_mcb_upper p Y Z hS hε0 hε1 hZ hY_psd hY_ub hmean
  have hexp_cmp : Real.exp (-ε ^ 2 / (2 * S)) ≤ Real.exp (-ε ^ 2 / (3 * S)) := by
    refine Real.exp_le_exp.mpr ?_
    have h23 : 2 * S ≤ 3 * S := by linarith
    have h2pos : 0 < 2 * S := by positivity
    have hdiv : ε ^ 2 / (3 * S) ≤ ε ^ 2 / (2 * S) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) h2pos h23
    rw [neg_div, neg_div]
    linarith
  have hlo' : (μ A).toReal ≤ (Fintype.card V : ℝ) * Real.exp (-ε ^ 2 / (3 * S)) :=
    hlo.trans (mul_le_mul_of_nonneg_left hexp_cmp (Nat.cast_nonneg _))
  linarith

end RealMatrixChernoff

end Papers.arxiv_2302_09652
