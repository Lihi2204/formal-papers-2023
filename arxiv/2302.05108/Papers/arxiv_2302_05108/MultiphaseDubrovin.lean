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

public import Papers.arxiv_2302_05108.MultiphaseSpectral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Squared-Modulus Identity `(2.5)` and Dubrovin Representation (Section 2.4)

Formalizes the squared-modulus identity `(2.5)` for the `N`-phase solution `u = g / f` and
Proposition 2.3 (the Dubrovin-type representation `(2.23)`–`(2.25)`, `(2.26)`–`(2.31)`) of
Matsuno (`arXiv:2302.05108v1`).

## Main declarations

- `Papers.arxiv_2302_05108.nPhaseSol_normSq_eq`: squared-modulus identity `(2.5)`.
- `Papers.arxiv_2302_05108.dubrovinAuxPhi`, `dubrovinAuxPhi_linear_system`: auxiliary
  functions `\Phi_j` solving `(2.26)`.
- `Papers.arxiv_2302_05108.IsDubrovinRoots`, `exists_isDubrovinRoots`: Dubrovin roots
  `\mu_1, \dots, \mu_N` `(2.28)`.
- `Papers.arxiv_2302_05108.prop2_3_auxPhi_eq`, `prop2_3_algebraic_eq`,
  `prop2_3_algebraic_cleared_eq`, `prop2_3_normSq_eq`, `prop2_3_pde_eq`: Proposition 2.3
  (`(2.23)`–`(2.25)`, `(2.31)`).

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Theorem 2.1 (`(2.5)`) and Section 2.4 (Proposition 2.3, `(2.23)`–`(2.31)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Polynomial Filter Topology

public section

noncomputable section

/-! ### Squared-modulus identity `(2.5)` (Remark 2.1 / Theorem 2.1) -/

/-- Squared-modulus identity `(2.5)` for the `N`-phase solution `u = g / f`:
`|u|^2 = -\mu - {\rm i}\,\partial_x \ln(f^*/f) = -\mu - {\rm i}(f^*_x / f^* - f_x / f)`. -/
theorem nPhaseSol_normSq_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    (Complex.normSq (nPhaseSol P x t) : ℂ) =
      -(muTotal P : ℂ) -
        Complex.I * (deriv (fun y : ℝ ↦ star (tauF P y t)) x / star (tauF P x t) -
          deriv (fun y : ℝ ↦ tauF P y t) x / tauF P x t) := by
  have h27 := hirota_star_tauF_tauF_eq hP x t
  rw [hirotaDx_def] at h27
  have hf_ne : tauF P x t ≠ 0 := tauF_ne_zero hP x t
  have hfs_ne : star (tauF P x t) ≠ 0 := star_ne_zero.mpr hf_ne
  have hnorm :
      (Complex.normSq (nPhaseSol P x t) : ℂ) =
        (star (tauG P x t) * tauG P x t) / (star (tauF P x t) * tauF P x t) := by
    rw [nPhaseSol_def, mul_comm, Complex.star_def, Complex.normSq_eq_conj_mul_self,
      map_div₀, ← Complex.star_def, div_mul_div_comm]
    ring
  rw [hnorm]
  field_simp [hf_ne, hfs_ne]
  linear_combination h27

/-! ### Section 2.4: Dubrovin-type representation (Proposition 2.3, `(2.23)`–`(2.31)`) -/

/-- Auxiliary functions `\Phi_j(x, t) = -{\rm i} \sum_{k=1}^N F_{kj} / |F|` `(2.26)` solving
`{\rm i} \sum_{k=1}^N f_{jk} \Phi_k = 1`. -/
def dubrovinAuxPhi {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (j : Fin N) : ℂ :=
  -Complex.I * (∑ k : Fin N, (matrixF P x t).adjugate j k) / tauF P x t

theorem dubrovinAuxPhi_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (j : Fin N) :
    dubrovinAuxPhi P x t j =
      -Complex.I * (∑ k : Fin N, (matrixF P x t).adjugate j k) / tauF P x t := by
  unfold dubrovinAuxPhi; rfl

/-- Linear algebraic system `{\rm i} \sum_{k=1}^N f_{jk} \Phi_k = 1` `(2.26)` satisfied by
`dubrovinAuxPhi`. -/
theorem dubrovinAuxPhi_linear_system {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) (j : Fin N) :
    Complex.I * ∑ k : Fin N, matrixF P x t j k * dubrovinAuxPhi P x t k = 1 := by
  have hf_ne : tauF P x t ≠ 0 := tauF_ne_zero hP x t
  simp only [dubrovinAuxPhi_def]
  have hsum :
      (∑ k : Fin N, matrixF P x t j k *
        (-Complex.I * (∑ l : Fin N, (matrixF P x t).adjugate k l) / tauF P x t)) =
      (-Complex.I / tauF P x t) *
        ∑ l : Fin N, ∑ k : Fin N, matrixF P x t j k * (matrixF P x t).adjugate k l := by
    calc
      (∑ k : Fin N, matrixF P x t j k *
          (-Complex.I * (∑ l : Fin N, (matrixF P x t).adjugate k l) / tauF P x t))
        = ∑ k : Fin N, (-Complex.I / tauF P x t) *
            ∑ l : Fin N, matrixF P x t j k * (matrixF P x t).adjugate k l := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (-Complex.I / tauF P x t) *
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
  simp [Complex.I_sq]

/-- Sum identity `(2.27)` expressing `|u|^2` in terms of `dubrovinAuxPhi`:
`|u|^2 = \sum_{j=1}^N (p_j - q_j) - {\rm i}\sum_{j=1}^N (\Phi_j - \Phi_j^*)`. -/
theorem nPhaseSol_normSq_eq_dubrovinAuxPhi {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    (Complex.normSq (nPhaseSol P x t) : ℂ) =
      (muTotal P : ℂ) -
        Complex.I * ∑ j : Fin N, (dubrovinAuxPhi P x t j - star (dubrovinAuxPhi P x t j)) := by
  have hf_ne : tauF P x t ≠ 0 := tauF_ne_zero hP x t
  have hfs_ne : star (tauF P x t) ≠ 0 := star_ne_zero.mpr hf_ne
  have hsum_phi :
      Complex.I * ∑ j : Fin N, dubrovinAuxPhi P x t j =
        (muTotal P : ℂ) - Complex.I * (deriv (fun y : ℝ ↦ tauF P y t) x / tauF P x t) := by
    have hfx : deriv (fun y : ℝ ↦ tauF P y t) x =
        -Complex.I * (muTotal P : ℂ) * tauF P x t -
          Complex.I * (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det :=
      (hasDerivAt_tauF_x hP x t).deriv
    have hbord :=
      det_borderedMatrix (matrixF P x t) (fun _ : Fin N ↦ (1 : ℂ)) (fun _ : Fin N ↦ (1 : ℂ))
    simp only [dubrovinAuxPhi_def]
    rw [hfx, hbord]
    have hsum_adj :
        (∑ j : Fin N, -Complex.I * (∑ k : Fin N, (matrixF P x t).adjugate j k) / tauF P x t) =
        (-Complex.I / tauF P x t) *
          ∑ j : Fin N, ∑ k : Fin N, (matrixF P x t).adjugate k j * 1 * 1 := by
      calc
        (∑ j : Fin N, -Complex.I * (∑ k : Fin N, (matrixF P x t).adjugate j k) / tauF P x t)
          = (-Complex.I / tauF P x t) *
              ∑ j : Fin N, ∑ k : Fin N, (matrixF P x t).adjugate j k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (-Complex.I / tauF P x t) *
              ∑ j : Fin N, ∑ k : Fin N, (matrixF P x t).adjugate k j * 1 * 1 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_adj]
    field_simp [hf_ne]
    simp [Complex.I_sq]
  have hsum_star :
      Complex.I * ∑ j : Fin N, star (dubrovinAuxPhi P x t j) =
        -(muTotal P : ℂ) -
          Complex.I * (deriv (fun y : ℝ ↦ star (tauF P y t)) x / star (tauF P x t)) := by
    have hconj := congr_arg star hsum_phi
    have hderiv_star :
        star (deriv (fun y : ℝ ↦ tauF P y t) x) = deriv (fun y : ℝ ↦ star (tauF P y t)) x := by
      have h1 := (hasDerivAt_tauF_x hP x t).star
      rw [← (hasDerivAt_tauF_x hP x t).deriv] at h1
      exact h1.deriv.symm
    rw [Complex.star_def, map_mul, map_sum, map_sub, Complex.conj_ofReal, map_mul,
      Complex.conj_I, map_div₀, ← Complex.star_def, hderiv_star] at hconj
    linear_combination -hconj
  rw [nPhaseSol_normSq_eq hP x t]
  simp only [Finset.sum_sub_distrib, mul_sub]
  rw [hsum_phi, hsum_star]
  ring

/-- Polynomial factorization condition `(2.28a)`=`(2.28b)` defining the Dubrovin variables
`\mu_1, \dots, \mu_N` at `(x, t)`:
`\prod_{j=1}^N (\lambda - q_j) - {\rm i}\sum_{j=1}^N \Phi_j \prod_{l \ne j} (\lambda - q_l)
  = \prod_{j=1}^N (\lambda - {\rm i}\mu_j)`. -/
def IsDubrovinRoots {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (μ : Fin N → ℂ) : Prop :=
  (∏ j : Fin N, (X - C ((P.q j : ℝ) : ℂ))) -
    C Complex.I * ∑ j : Fin N,
      C (dubrovinAuxPhi P x t j) * ∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ)) =
  ∏ j : Fin N, (X - C (Complex.I * μ j))

theorem IsDubrovinRoots_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) (μ : Fin N → ℂ) :
    IsDubrovinRoots P x t μ ↔
      (∏ j : Fin N, (X - C ((P.q j : ℝ) : ℂ))) -
        C Complex.I * ∑ j : Fin N,
          C (dubrovinAuxPhi P x t j) *
            ∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ)) =
      ∏ j : Fin N, (X - C (Complex.I * μ j)) :=
  Iff.rfl

/-- Equation `(2.31)` of Proposition 2.3:
`\Phi_j = {\rm i} \prod_{k=1}^N (q_j - {\rm i}\mu_k) / \prod_{l \ne j} (q_j - q_l)`. -/
theorem prop2_3_auxPhi_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsDubrovinRoots P x t μ) (j : Fin N) :
    dubrovinAuxPhi P x t j =
      Complex.I * (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k)) /
        (∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) := by
  have heval := congr_arg (Polynomial.eval (P.q j : ℂ)) hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_finsetSum] at heval
  have hzero1 : (∏ i : Fin N, ((P.q j : ℂ) - (P.q i : ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have hsum :
      (∑ i : Fin N, dubrovinAuxPhi P x t i *
        ∏ l ∈ Finset.univ.erase i, ((P.q j : ℂ) - (P.q l : ℂ))) =
      dubrovinAuxPhi P x t j * ∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ)) := by
    rw [Finset.sum_eq_single j]
    · intro i _ hij
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hzero1, hsum, zero_sub] at heval
  have hden_ne : (∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦
      Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr (hP.q_injective.ne (Finset.ne_of_mem_erase hl).symm))
  push_cast at hden_ne ⊢
  field_simp [hden_ne]
  calc
    dubrovinAuxPhi P x t j * ∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ))
      = -(Complex.I ^ 2) * (dubrovinAuxPhi P x t j *
          ∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ))) := by
          simp [Complex.I_sq]
    _ = Complex.I * -(Complex.I * (dubrovinAuxPhi P x t j *
          ∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ)))) := by ring
    _ = Complex.I * ∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k) := by rw [heval]

/-- Algebraic system `(2.24)` of Proposition 2.3:
`\frac{\prod_{l \ne j}(q_j - q_l)}{\prod_{k=1}^N (p_j - q_k)}
  \frac{\prod_{k=1}^N (p_j - {\rm i}\mu_k)}{\prod_{k=1}^N (q_j - {\rm i}\mu_k)} = -\zeta_j`. -/
theorem prop2_3_algebraic_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsDubrovinRoots P x t μ) (j : Fin N)
    (hμ_q : ∀ k : Fin N, (P.q j : ℂ) - Complex.I * μ k ≠ 0) :
    ((∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) /
        (∏ k : Fin N, ((P.p j - P.q k : ℝ) : ℂ))) *
      ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k)) /
        (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k))) =
      -zetaEntry P j x t := by
  have heval := congr_arg (Polynomial.eval (P.p j : ℂ)) hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_finsetSum] at heval
  have hG_pj :
      (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) -
        Complex.I * ∑ i : Fin N, dubrovinAuxPhi P x t i *
          ∏ l ∈ Finset.univ.erase i, ((P.p j : ℂ) - (P.q l : ℂ)) =
      Complex.I * zetaEntry P j x t * dubrovinAuxPhi P x t j *
        ∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ)) := by
    have hlin := dubrovinAuxPhi_linear_system hP x t j
    have hsplit :
        (∑ k : Fin N, matrixF P x t j k * dubrovinAuxPhi P x t k) =
          zetaEntry P j x t * dubrovinAuxPhi P x t j +
            ∑ k : Fin N, dubrovinAuxPhi P x t k / ((P.p j - P.q k : ℝ) : ℂ) := by
      simp_rw [matrixF_def, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp [ite_mul]
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, mul_add] at hlin
    have hprod_sum :
        (∑ i : Fin N, dubrovinAuxPhi P x t i *
          ∏ l ∈ Finset.univ.erase i, ((P.p j : ℂ) - (P.q l : ℂ))) =
        (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
          ∑ i : Fin N, dubrovinAuxPhi P x t i / ((P.p j - P.q i : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htot :=
        (Finset.mul_prod_erase Finset.univ (fun l ↦ (P.p j : ℂ) - (P.q l : ℂ))
          (Finset.mem_univ i)).symm
      have hpqi : ((P.p j - P.q i : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j i)
      push_cast at hpqi ⊢
      rw [htot]
      field_simp [hpqi]
    rw [hprod_sum]
    have hstep :
        (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
          (1 - Complex.I * ∑ i : Fin N, dubrovinAuxPhi P x t i / ((P.p j - P.q i : ℝ) : ℂ)) =
        (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
          (Complex.I * zetaEntry P j x t * dubrovinAuxPhi P x t j) := by
      congr 1
      linear_combination -hlin
    linear_combination hstep
  rw [hG_pj] at heval
  rw [prop2_3_auxPhi_eq hP hμ j] at heval
  push_cast at heval
  have hden_q_ne : (∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦
      Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr (hP.q_injective.ne (Finset.ne_of_mem_erase hl).symm))
  have hden_pq_ne : (∏ k : Fin N, ((P.p j - P.q k : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j k)
  have hmul_eq :
      (∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) *
        (∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k)) =
      -zetaEntry P j x t * (∏ k : Fin N, ((P.p j - P.q k : ℝ) : ℂ)) *
        (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k)) := by
    push_cast at hden_q_ne hden_pq_ne ⊢
    calc
      (∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ))) *
          ∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k)
        = (∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ))) *
            (Complex.I * zetaEntry P j x t *
              (Complex.I * (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k)) /
                (∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ)))) *
              ∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) := by rw [← heval]
      _ = -zetaEntry P j x t * (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
            ∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k) := by
          field_simp [hden_q_ne]
          ring_nf
          simp only [Complex.I_sq]
          ring
  have hnum0 : (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ_q k
  push_cast at hden_q_ne hden_pq_ne hmul_eq ⊢
  field_simp [hden_pq_ne, hnum0]
  linear_combination hmul_eq

private lemma complex_poly_roots_card_eq_natDegree :
    ∀ (n : ℕ) (P : ℂ[X]), P.natDegree = n → P.roots.card = n
  | 0, P, hP => by have hle := Polynomial.card_roots' P; omega
  | n + 1, P, hP => by
    have hdeg_pos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hP), hP]
      exact Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨w₀, hw₀⟩ := Complex.exists_root hdeg_pos
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hw₀
    have hP0 : (X - C w₀) * Q ≠ 0 := by intro h0; simp [h0] at hP
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w₀) (right_ne_zero_of_mul hP0),
      Polynomial.natDegree_X_sub_C] at hP
    rw [Polynomial.roots_mul hP0, Polynomial.roots_X_sub_C, Multiset.card_add,
      Multiset.card_singleton, complex_poly_roots_card_eq_natDegree n Q (by omega)]
    omega

/-- Existence of Dubrovin variables `\mu_1, \dots, \mu_N` `(2.28)` for real `(x, t)`:
the monic degree-`N` polynomial in `(2.28a)` splits completely over `\mathbb{C}`. -/
theorem exists_isDubrovinRoots {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) :
    ∃ μ : Fin N → ℂ, IsDubrovinRoots P x t μ := by
  let Q₀ : ℂ[X] := ∏ j : Fin N, (X - C ((P.q j : ℝ) : ℂ))
  let Q₁ : ℂ[X] :=
    C Complex.I * ∑ j : Fin N,
      C (dubrovinAuxPhi P x t j) * ∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ))
  let Q : ℂ[X] := Q₀ - Q₁
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hQ₀_monic : Q₀.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hQ₀_deg : Q₀.natDegree = N := by
    dsimp only [Q₀]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hdeg_C_mul (a : ℂ) (p : ℂ[X]) : (C a * p).degree ≤ p.degree :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add _))
  have hQ₁_deg : Q₁.degree < Q₀.degree := by
    rw [Polynomial.degree_eq_natDegree hQ₀_monic.ne_zero, hQ₀_deg]
    dsimp only [Q₁]
    refine lt_of_le_of_lt (hdeg_C_mul _ _) ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by simp)).mpr fun j _ ↦ ?_
    refine (hdeg_C_mul _ _).trans_lt ?_
    have hm : (∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    exact Nat.cast_lt.mpr (Nat.sub_lt hN_pos zero_lt_one)
  have hQ_monic : Q.Monic := by
    dsimp only [Q]
    rw [sub_eq_add_neg]
    exact hQ₀_monic.add_of_left (by simpa using hQ₁_deg)
  have hQ_deg : Q.natDegree = N := by
    dsimp only [Q]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hQ₁_deg),
      hQ₀_deg]
  have hcard : Q.roots.card = N := complex_poly_roots_card_eq_natDegree N Q hQ_deg
  let e : Fin N ≃ Fin Q.roots.card := finCongr hcard.symm
  let μ : Fin N → ℂ := fun j ↦ -Complex.I * Q.roots.toList[e j]
  refine ⟨μ, ?_⟩
  have hprod_eq :
      (Multiset.map (fun a ↦ X - C a) Q.roots).prod =
        ∏ j : Fin N, (X - C (Complex.I * μ j)) := by
    have hlist : Q.roots = ↑Q.roots.toList := (Multiset.coe_toList Q.roots).symm
    conv_lhs => rw [hlist, Multiset.map_coe, Multiset.prod_coe]
    have hofFn :
        List.map (fun a ↦ X - C a) Q.roots.toList =
          List.ofFn fun i : Fin Q.roots.toList.length ↦ X - C Q.roots.toList[i] := by
      refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have hlen : Q.roots.toList.length = Q.roots.card := Multiset.length_toList _
    rw [hofFn, List.prod_ofFn, ← (e.trans (finCongr hlen.symm)).prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [μ]
    have hI : Complex.I * (-Complex.I * Q.roots.toList[e j]) = Q.roots.toList[e j] := by
      calc
        Complex.I * (-Complex.I * Q.roots.toList[e j])
          = -(Complex.I ^ 2) * Q.roots.toList[e j] := by ring
        _ = Q.roots.toList[e j] := by simp [Complex.I_sq]
    rw [hI]; rfl
  have hQ_fac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hQ_deg.symm)
  rw [hQ_monic, map_one, one_mul, hprod_eq] at hQ_fac
  exact hQ_fac.symm

/-- Cleared-denominator algebraic system `(2.24)` without nonvanishing side conditions on `\mu`:
`\prod_{l \ne j}(q_j - q_l) \prod_{k=1}^N (p_j - {\rm i}\mu_k)
  = -\zeta_j \prod_{k=1}^N (p_j - q_k) \prod_{k=1}^N (q_j - {\rm i}\mu_k)`. -/
theorem prop2_3_algebraic_cleared_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsDubrovinRoots P x t μ) (j : Fin N) :
    (∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) *
        (∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k)) =
      -zetaEntry P j x t * (∏ k : Fin N, ((P.p j - P.q k : ℝ) : ℂ)) *
        (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k)) := by
  have heval := congr_arg (Polynomial.eval (P.p j : ℂ)) hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_finsetSum] at heval
  have hG_pj :
      (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) -
        Complex.I * ∑ i : Fin N, dubrovinAuxPhi P x t i *
          ∏ l ∈ Finset.univ.erase i, ((P.p j : ℂ) - (P.q l : ℂ)) =
      Complex.I * zetaEntry P j x t * dubrovinAuxPhi P x t j *
        ∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ)) := by
    have hlin := dubrovinAuxPhi_linear_system hP x t j
    have hsplit :
        (∑ k : Fin N, matrixF P x t j k * dubrovinAuxPhi P x t k) =
          zetaEntry P j x t * dubrovinAuxPhi P x t j +
            ∑ k : Fin N, dubrovinAuxPhi P x t k / ((P.p j - P.q k : ℝ) : ℂ) := by
      simp_rw [matrixF_def, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp [ite_mul]
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, mul_add] at hlin
    have hprod_sum :
        (∑ i : Fin N, dubrovinAuxPhi P x t i *
          ∏ l ∈ Finset.univ.erase i, ((P.p j : ℂ) - (P.q l : ℂ))) =
        (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
          ∑ i : Fin N, dubrovinAuxPhi P x t i / ((P.p j - P.q i : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htot :=
        (Finset.mul_prod_erase Finset.univ (fun l ↦ (P.p j : ℂ) - (P.q l : ℂ))
          (Finset.mem_univ i)).symm
      have hpqi : ((P.p j - P.q i : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j i)
      push_cast at hpqi ⊢
      rw [htot]
      field_simp [hpqi]
    rw [hprod_sum]
    have hstep :
        (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
          (1 - Complex.I * ∑ i : Fin N, dubrovinAuxPhi P x t i / ((P.p j - P.q i : ℝ) : ℂ)) =
        (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
          (Complex.I * zetaEntry P j x t * dubrovinAuxPhi P x t j) := by
      congr 1
      linear_combination -hlin
    linear_combination hstep
  rw [hG_pj, prop2_3_auxPhi_eq hP hμ j] at heval
  push_cast at heval
  have hden_q_ne : (∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦
      Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr (hP.q_injective.ne (Finset.ne_of_mem_erase hl).symm))
  push_cast at hden_q_ne ⊢
  calc
    (∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ))) *
        ∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k)
      = (∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ))) *
          (Complex.I * zetaEntry P j x t *
            (Complex.I * (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k)) /
              (∏ l ∈ Finset.univ.erase j, ((P.q j : ℂ) - (P.q l : ℂ)))) *
            ∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) := by rw [← heval]
    _ = -zetaEntry P j x t * (∏ i : Fin N, ((P.p j : ℂ) - (P.q i : ℂ))) *
          ∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k) := by
        field_simp [hden_q_ne]
        ring_nf
        simp only [Complex.I_sq]
        ring

/-- Squared-modulus formula `(2.23)` of Proposition 2.3:
`|u|^2 = \sum_{j=1}^N (p_j + q_j) - {\rm i}\sum_{j=1}^N (\mu_j - \mu_j^*)`. -/
theorem prop2_3_normSq_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsDubrovinRoots P x t μ) :
    (Complex.normSq (nPhaseSol P x t) : ℂ) =
      (∑ j : Fin N, ((P.p j + P.q j : ℝ) : ℂ)) -
        Complex.I * ∑ j : Fin N, (μ j - star (μ j)) := by
  have hcoeff := congr_arg (fun Q : ℂ[X] ↦ Q.coeff (N - 1)) hμ
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hprod_aux : ∀ (s : Finset (Fin N)) (a : Fin N → ℂ),
      (∏ j ∈ s, (X - C (a j))).coeff (s.card - 1) =
        if s.card = 0 then 1 else -∑ j ∈ s, a j := by
    intro s a
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
      by_cases hs : s.card = 0
      · have hs_eq : s = ∅ := Finset.card_eq_zero.mp hs
        subst hs_eq
        simp
      · have hcard : s.card + 1 - 1 = (s.card - 1) + 1 := by omega
        rw [hcard, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, ih, ite_eq_right_iff.mpr fun h ↦ absurd h hs,
          Finset.sum_insert hx]
        have hmonic : (∏ j ∈ s, (X - C (a j))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
        have hdeg : (∏ j ∈ s, (X - C (a j))).natDegree = s.card := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
          simp
        have htop : (∏ j ∈ s, (X - C (a j))).coeff (s.card - 1 + 1) = 1 := by
          have hc : s.card - 1 + 1 = s.card := by omega
          rw [hc, ← hdeg, hmonic.coeff_natDegree]
        rw [htop]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        ring
  have hprod_coeff (a : Fin N → ℂ) :
      (∏ j : Fin N, (X - C (a j))).coeff (N - 1) = -∑ j : Fin N, a j := by
    have h := hprod_aux Finset.univ a
    simp only [Finset.card_univ, Fintype.card_fin, Nat.ne_of_gt hN_pos, ↓reduceIte] at h
    exact h
  have hsub_term (j : Fin N) :
      (C (dubrovinAuxPhi P x t j) * ∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ))).coeff
        (N - 1) = dubrovinAuxPhi P x t j := by
    have hmonic : (∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
    have hdeg :
        (∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ))).natDegree = N - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    rw [Polynomial.coeff_C_mul, ← hdeg, hmonic.coeff_natDegree, mul_one]
  have hsum_coeff :
      (∑ j : Fin N,
          C (dubrovinAuxPhi P x t j) *
            ∏ l ∈ Finset.univ.erase j, (X - C ((P.q l : ℝ) : ℂ))).coeff (N - 1) =
        ∑ j : Fin N, dubrovinAuxPhi P x t j := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply]
    exact hsub_term j
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hprod_coeff, hsum_coeff] at hcoeff
  have hsum_phi :
      (∑ j : Fin N, dubrovinAuxPhi P x t j) =
        ∑ j : Fin N, (μ j + Complex.I * (P.q j : ℂ)) := by
    have h1 :
        Complex.I * ∑ j : Fin N, dubrovinAuxPhi P x t j =
          Complex.I * ∑ j : Fin N, μ j - ∑ j : Fin N, (P.q j : ℂ) := by
      have hsum_mu : Complex.I * ∑ j : Fin N, μ j = ∑ j : Fin N, Complex.I * μ j :=
        Finset.mul_sum _ _ _
      linear_combination -hcoeff - hsum_mu
    apply mul_left_cancel₀ Complex.I_ne_zero
    have hI2 :
        Complex.I * (Complex.I * ∑ j : Fin N, (P.q j : ℂ)) = -∑ j : Fin N, (P.q j : ℂ) := by
      calc
        Complex.I * (Complex.I * ∑ j : Fin N, (P.q j : ℂ))
          = Complex.I ^ 2 * ∑ j : Fin N, (P.q j : ℂ) := by ring
        _ = -∑ j : Fin N, (P.q j : ℂ) := by simp [Complex.I_sq]
    rw [Finset.sum_add_distrib, mul_add, h1, ← Finset.mul_sum, hI2]
    ring
  have hsum_phi_star :
      (∑ j : Fin N, star (dubrovinAuxPhi P x t j)) =
        ∑ j : Fin N, (star (μ j) - Complex.I * (P.q j : ℂ)) := by
    have hconj := congr_arg star hsum_phi
    rw [Complex.star_def, map_sum, map_sum] at hconj
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def] at hconj
    convert hconj using 2 with j _
    ring
  rw [nPhaseSol_normSq_eq_dubrovinAuxPhi hP x t, muTotal_def]
  simp only [Finset.sum_sub_distrib, hsum_phi, hsum_phi_star, Finset.sum_add_distrib]
  push_cast
  simp only [Finset.sum_add_distrib, mul_add, mul_sub]
  have hI_sum :
      Complex.I * ∑ j : Fin N, Complex.I * (P.q j : ℂ) = -∑ j : Fin N, (P.q j : ℂ) := by
    calc
      Complex.I * ∑ j : Fin N, Complex.I * (P.q j : ℂ)
        = Complex.I ^ 2 * ∑ j : Fin N, (P.q j : ℂ) := by
          rw [← Finset.mul_sum]; ring
      _ = -∑ j : Fin N, (P.q j : ℂ) := by simp [Complex.I_sq]
  linear_combination -2 * hI_sum

private lemma hasDerivAt_finset_prod_of_ne_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) (hne : ∀ i ∈ s, f i x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ∏ i ∈ s, f i t)
      ((∏ i ∈ s, f i x) * ∑ i ∈ s, f' i / f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hf_s := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    have hna := hne a (Finset.mem_insert_self a s)
    have hmul := hfa.mul hf_s
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    convert hmul using 1
    field_simp [hna]

/-- Nonlinear PDE system `(2.25)` of Proposition 2.3 obtained by differentiating `(2.24)` with
respect to `x` and `t`:
`\sum_{k=1}^N \frac{\mu_{k,x}}{(p_j - {\rm i}\mu_k)(q_j - {\rm i}\mu_k)} = -1` and
`\sum_{k=1}^N \frac{\mu_{k,t}}{(p_j - {\rm i}\mu_k)(q_j - {\rm i}\mu_k)} = p_j + q_j`. -/
theorem prop2_3_pde_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {μ : Fin N → ℝ → ℝ → ℂ} {x t : ℝ}
    (hμx : ∀ k : Fin N, DifferentiableAt ℝ (fun y : ℝ ↦ μ k y t) x)
    (hμt : ∀ k : Fin N, DifferentiableAt ℝ (fun s : ℝ ↦ μ k x s) t)
    (h_alg_x : ∀ᶠ y in nhds x, ∀ j : Fin N,
      ((∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) /
          (∏ k : Fin N, ((P.p j - P.q k : ℝ) : ℂ))) *
        ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k y t)) /
          (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k y t))) =
        -zetaEntry P j y t)
    (h_alg_t : ∀ᶠ s in nhds t, ∀ j : Fin N,
      ((∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) /
          (∏ k : Fin N, ((P.p j - P.q k : ℝ) : ℂ))) *
        ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k x s)) /
          (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k x s))) =
        -zetaEntry P j x s)
    (hμ_p : ∀ j k : Fin N, (P.p j : ℂ) - Complex.I * μ k x t ≠ 0)
    (hμ_q : ∀ j k : Fin N, (P.q j : ℂ) - Complex.I * μ k x t ≠ 0)
    (j : Fin N) :
    (∑ k : Fin N, deriv (fun y : ℝ ↦ μ k y t) x /
        (((P.p j : ℂ) - Complex.I * μ k x t) * ((P.q j : ℂ) - Complex.I * μ k x t))) = -1 ∧
    (∑ k : Fin N, deriv (fun s : ℝ ↦ μ k x s) t /
        (((P.p j : ℂ) - Complex.I * μ k x t) * ((P.q j : ℂ) - Complex.I * μ k x t))) =
      ((P.p j + P.q j : ℝ) : ℂ) := by
  let C_j : ℂ :=
    (∏ l ∈ Finset.univ.erase j, ((P.q j - P.q l : ℝ) : ℂ)) /
      (∏ k : Fin N, ((P.p j - P.q k : ℝ) : ℂ))
  have hζ_ne : zetaEntry P j x t ≠ 0 := by
    rw [zetaEntry_def]
    exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j j))
  have h_prod_deriv {ν : Fin N → ℝ → ℂ} {s₀ : ℝ}
      (hν : ∀ k : Fin N, DifferentiableAt ℝ (ν k) s₀)
      (hν_p : ∀ k : Fin N, (P.p j : ℂ) - Complex.I * ν k s₀ ≠ 0)
      (hν_q : ∀ k : Fin N, (P.q j : ℂ) - Complex.I * ν k s₀ ≠ 0) :
      HasDerivAt
        (fun s : ℝ ↦
          C_j * ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * ν k s)) /
            (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * ν k s))))
        ((C_j * ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * ν k s₀)) /
            (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * ν k s₀)))) *
          (Complex.I * ((P.p j - P.q j : ℝ) : ℂ) *
            ∑ k : Fin N, deriv (ν k) s₀ /
              (((P.p j : ℂ) - Complex.I * ν k s₀) * ((P.q j : ℂ) - Complex.I * ν k s₀)))) s₀ := by
    have hP_fn :
        HasDerivAt (fun s : ℝ ↦ ∏ k : Fin N, ((P.p j : ℂ) - Complex.I * ν k s))
          ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * ν k s₀)) *
            ∑ k : Fin N,
              (-Complex.I * deriv (ν k) s₀) / ((P.p j : ℂ) - Complex.I * ν k s₀)) s₀ :=
      hasDerivAt_finset_prod_of_ne_zero Finset.univ
        (fun k s ↦ (P.p j : ℂ) - Complex.I * ν k s)
        (fun k ↦ -Complex.I * deriv (ν k) s₀) s₀
        (fun k _ ↦ by
          simpa using ((hν k).hasDerivAt.const_mul Complex.I).const_sub (P.p j : ℂ))
        (fun k _ ↦ hν_p k)
    have hQ_fn :
        HasDerivAt (fun s : ℝ ↦ ∏ k : Fin N, ((P.q j : ℂ) - Complex.I * ν k s))
          ((∏ k : Fin N, ((P.q j : ℂ) - Complex.I * ν k s₀)) *
            ∑ k : Fin N,
              (-Complex.I * deriv (ν k) s₀) / ((P.q j : ℂ) - Complex.I * ν k s₀)) s₀ :=
      hasDerivAt_finset_prod_of_ne_zero Finset.univ
        (fun k s ↦ (P.q j : ℂ) - Complex.I * ν k s)
        (fun k ↦ -Complex.I * deriv (ν k) s₀) s₀
        (fun k _ ↦ by
          simpa using ((hν k).hasDerivAt.const_mul Complex.I).const_sub (P.q j : ℂ))
        (fun k _ ↦ hν_q k)
    have hQ0 : (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * ν k s₀)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hν_q k
    have hdiv := (hP_fn.div hQ_fn hQ0).const_mul C_j
    convert hdiv using 1
    have hdiff_sum :
        (∑ k : Fin N, (-Complex.I * deriv (ν k) s₀) / ((P.p j : ℂ) - Complex.I * ν k s₀)) -
        (∑ k : Fin N, (-Complex.I * deriv (ν k) s₀) / ((P.q j : ℂ) - Complex.I * ν k s₀)) =
        Complex.I * ((P.p j - P.q j : ℝ) : ℂ) *
          ∑ k : Fin N, deriv (ν k) s₀ /
            (((P.p j : ℂ) - Complex.I * ν k s₀) * ((P.q j : ℂ) - Complex.I * ν k s₀)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 := hν_p k
      have h2 := hν_q k
      push_cast
      field_simp [h1, h2]
      ring
    rw [← hdiff_sum]
    field_simp [hQ0]
  have hpq_ne : ((P.p j - P.q j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j j)
  have hfactor_ne : -zetaEntry P j x t * (Complex.I * ((P.p j - P.q j : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hζ_ne) (mul_ne_zero Complex.I_ne_zero hpq_ne)
  constructor
  · -- Spatial derivative `(2.25a)`
    have hd1 := h_prod_deriv (ν := fun k y ↦ μ k y t) (s₀ := x) hμx (hμ_p j) (hμ_q j)
    have hd2 : HasDerivAt (fun y : ℝ ↦ -zetaEntry P j y t)
        (-(-Complex.I * ((P.p j - P.q j : ℝ) : ℂ) * zetaEntry P j x t)) x :=
      (hasDerivAt_zetaEntry_x P j x t).neg
    have heq_nhds :
        (fun y : ℝ ↦ C_j * ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k y t)) /
          (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k y t)))) =ᶠ[nhds x]
        (fun y : ℝ ↦ -zetaEntry P j y t) :=
      h_alg_x.mono fun y hy ↦ hy j
    have heq0 :
        C_j * ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k x t)) /
          (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k x t))) = -zetaEntry P j x t :=
      heq_nhds.self_of_nhds
    have hderiv_eq := (hd2.congr_of_eventuallyEq heq_nhds).unique hd1
    rw [heq0] at hderiv_eq
    apply mul_left_cancel₀ hfactor_ne
    calc
      (-zetaEntry P j x t * (Complex.I * ((P.p j - P.q j : ℝ) : ℂ))) *
          ∑ k : Fin N, deriv (fun y : ℝ ↦ μ k y t) x /
            (((P.p j : ℂ) - Complex.I * μ k x t) * ((P.q j : ℂ) - Complex.I * μ k x t))
        = -zetaEntry P j x t * (Complex.I * ((P.p j - P.q j : ℝ) : ℂ) *
            ∑ k : Fin N, deriv (fun y : ℝ ↦ μ k y t) x /
              (((P.p j : ℂ) - Complex.I * μ k x t) *
                ((P.q j : ℂ) - Complex.I * μ k x t))) := by ring
      _ = -(-Complex.I * ((P.p j - P.q j : ℝ) : ℂ) * zetaEntry P j x t) := hderiv_eq.symm
      _ = (-zetaEntry P j x t * (Complex.I * ((P.p j - P.q j : ℝ) : ℂ))) * (-1) := by ring
  · -- Temporal derivative `(2.25b)`
    have hd1 := h_prod_deriv (ν := fun k s ↦ μ k x s) (s₀ := t) hμt (hμ_p j) (hμ_q j)
    have hd2 : HasDerivAt (fun s : ℝ ↦ -zetaEntry P j x s)
        (-(Complex.I * ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ) * zetaEntry P j x t)) t :=
      (hasDerivAt_zetaEntry_t P j x t).neg
    have heq_nhds :
        (fun s : ℝ ↦ C_j * ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k x s)) /
          (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k x s)))) =ᶠ[nhds t]
        (fun s : ℝ ↦ -zetaEntry P j x s) :=
      h_alg_t.mono fun s hs ↦ hs j
    have heq0 :
        C_j * ((∏ k : Fin N, ((P.p j : ℂ) - Complex.I * μ k x t)) /
          (∏ k : Fin N, ((P.q j : ℂ) - Complex.I * μ k x t))) = -zetaEntry P j x t :=
      heq_nhds.self_of_nhds
    have hderiv_eq := (hd2.congr_of_eventuallyEq heq_nhds).unique hd1
    rw [heq0] at hderiv_eq
    apply mul_left_cancel₀ hfactor_ne
    calc
      (-zetaEntry P j x t * (Complex.I * ((P.p j - P.q j : ℝ) : ℂ))) *
          ∑ k : Fin N, deriv (fun s : ℝ ↦ μ k x s) t /
            (((P.p j : ℂ) - Complex.I * μ k x t) * ((P.q j : ℂ) - Complex.I * μ k x t))
        = -zetaEntry P j x t * (Complex.I * ((P.p j - P.q j : ℝ) : ℂ) *
            ∑ k : Fin N, deriv (fun s : ℝ ↦ μ k x s) t /
              (((P.p j : ℂ) - Complex.I * μ k x t) *
                ((P.q j : ℂ) - Complex.I * μ k x t))) := by ring
      _ = -(Complex.I * ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ) * zetaEntry P j x t) := hderiv_eq.symm
      _ = (-zetaEntry P j x t * (Complex.I * ((P.p j - P.q j : ℝ) : ℂ))) *
            ((P.p j + P.q j : ℝ) : ℂ) := by push_cast; ring

end

end

end Papers.arxiv_2302_05108
