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

public import Papers.arxiv_2302_05108.Multiphase
public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analyticity of the Tau-Function `f(z, t)` in `Im z ≥ 0` (Proposition 2.2)

Formalizes Section 2.3 (Proposition 2.2, `(2.17)`–`(2.22)`) of Matsuno (`arXiv:2302.05108v2`):
analytic continuation of the `N × N` matrix `F(z, t)` to complex `z` and nonvanishing of the
tau-function `f(z, t) = |F(z, t)|` in the closed upper half-plane `{\rm Im}\,z \ge 0` under the
admissibility conditions `(2.4)`.

## Main declarations

- `Papers.arxiv_2302_05108.phaseThetaComplex`, `zetaEntryComplex`, `matrixFComplex`,
  `tauFComplex`: complex-`z` analytic continuation of the tau-function `(2.2a)`.
- `Papers.arxiv_2302_05108.tauFComplex_ne_zero_of_im_nonneg`, `tauF_ne_zero`: Proposition 2.2
  (`|F(z, t)| \ne 0` for `{\rm Im}\,z \ge 0` and on `ℝ`).

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v2`):
  Section 2.3 (Proposition 2.2, `(2.17)`–`(2.22)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Polynomial

public section

noncomputable section

/-! ### Section 2.3: Analytic continuation and Proposition 2.2 (`(2.17)`–`(2.22)`) -/

/-- Complex-`z` continuation of the phase variable `\theta_j(z, t)` `(2.3b)`. -/
def phaseThetaComplex {N : ℕ} (P : NPhaseParams N) (j : Fin N) (z : ℂ) (t : ℝ) : ℂ :=
  ((P.p j - P.q j : ℝ) : ℂ) * (z - ((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ) - (P.x0 j : ℂ))

theorem phaseThetaComplex_def {N : ℕ} (P : NPhaseParams N) (j : Fin N) (z : ℂ) (t : ℝ) :
    phaseThetaComplex P j z t =
      ((P.p j - P.q j : ℝ) : ℂ) * (z - ((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ) - (P.x0 j : ℂ)) := by
  unfold phaseThetaComplex; rfl

theorem phaseThetaComplex_ofReal {N : ℕ} (P : NPhaseParams N) (j : Fin N) (x t : ℝ) :
    phaseThetaComplex P j (x : ℂ) t = phaseTheta P j x t := by
  rw [phaseThetaComplex_def, phaseTheta_def]

/-- Complex-`z` continuation of `\zeta_j(z, t)` `(2.3b)`. -/
def zetaEntryComplex {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * phaseThetaComplex P j z t + (deltaParam P j : ℂ)) /
    ((P.p j - P.q j : ℝ) : ℂ)

theorem zetaEntryComplex_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) (z : ℂ) (t : ℝ) :
    zetaEntryComplex P j z t =
      Complex.exp (-Complex.I * phaseThetaComplex P j z t + (deltaParam P j : ℂ)) /
        ((P.p j - P.q j : ℝ) : ℂ) := by
  unfold zetaEntryComplex; rfl

theorem zetaEntryComplex_ofReal {N : ℕ} [NeZero N] (P : NPhaseParams N) (j : Fin N) (x t : ℝ) :
    zetaEntryComplex P j (x : ℂ) t = zetaEntry P j x t := by
  rw [zetaEntryComplex_def, zetaEntry_def, phaseThetaComplex_ofReal]

/-- Complex-`z` continuation of the matrix `F(z, t)` `(2.2a)`. -/
def matrixFComplex {N : ℕ} [NeZero N] (P : NPhaseParams N) (z : ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    (if j = k then zetaEntryComplex P j z t else 0) + 1 / ((P.p j - P.q k : ℝ) : ℂ)

theorem matrixFComplex_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (z : ℂ) (t : ℝ) :
    matrixFComplex P z t =
      Matrix.of fun j k ↦
        (if j = k then zetaEntryComplex P j z t else 0) + 1 / ((P.p j - P.q k : ℝ) : ℂ) := by
  unfold matrixFComplex; rfl

theorem matrixFComplex_ofReal {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) :
    matrixFComplex P (x : ℂ) t = matrixF P x t := by
  ext j k
  rw [matrixFComplex_def, matrixF_def]
  simp only [Matrix.of_apply, zetaEntryComplex_ofReal]

/-- Complex-`z` continuation of the tau-function `f(z, t) = |F(z, t)|` `(2.1)`. -/
def tauFComplex {N : ℕ} [NeZero N] (P : NPhaseParams N) (z : ℂ) (t : ℝ) : ℂ :=
  (matrixFComplex P z t).det

theorem tauFComplex_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (z : ℂ) (t : ℝ) :
    tauFComplex P z t = (matrixFComplex P z t).det := by
  unfold tauFComplex; rfl

theorem tauFComplex_ofReal {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℝ) :
    tauFComplex P (x : ℂ) t = tauF P x t := by
  rw [tauFComplex_def, tauF_def, matrixFComplex_ofReal]

private theorem zetaEntryComplex_ne_zero {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j : Fin N) (z : ℂ) (t : ℝ) :
    zetaEntryComplex P j z t ≠ 0 := by
  rw [zetaEntryComplex_def]
  exact div_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j j))

private theorem normSq_zetaEntryComplex_inv {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j : Fin N) (z : ℂ) (t : ℝ) :
    (zetaEntryComplex P j z t)⁻¹ * star (zetaEntryComplex P j z t)⁻¹ =
      ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
        Complex.exp (-2 * ((P.p j - P.q j : ℝ) : ℂ) * (z.im : ℂ) -
          (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) +
          2 * (P.ρ : ℂ) * (P.q 0 : ℂ) * (if j = 0 then 1 else 0)) := by
  rw [zetaEntryComplex_def, inv_div]
  have hmul :
      (Complex.exp (-(Complex.I * phaseThetaComplex P j z t) + (deltaParam P j : ℂ)))⁻¹ *
        star (Complex.exp (-(Complex.I * phaseThetaComplex P j z t) + (deltaParam P j : ℂ)))⁻¹ =
      Complex.exp (-2 * (((P.p j - P.q j) * z.im + deltaParam P j : ℝ) : ℂ)) := by
    rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · rw [phaseThetaComplex_def]
      simp; ring
    · simp [Complex.add_im, Complex.conj_im]
  have hdiv' :
      ((P.p j - P.q j : ℝ) : ℂ) /
        Complex.exp (-Complex.I * phaseThetaComplex P j z t + (deltaParam P j : ℂ)) *
      star (((P.p j - P.q j : ℝ) : ℂ) /
        Complex.exp (-Complex.I * phaseThetaComplex P j z t + (deltaParam P j : ℂ))) =
      ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
        Complex.exp (-2 * (((P.p j - P.q j) * z.im + deltaParam P j : ℝ) : ℂ)) := by
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def,
      show -Complex.I * phaseThetaComplex P j z t + (deltaParam P j : ℂ) =
        -(Complex.I * phaseThetaComplex P j z t) + (deltaParam P j : ℂ) by ring]
    calc
      ((P.p j - P.q j : ℝ) : ℂ) / Complex.exp _ *
          (((P.p j - P.q j : ℝ) : ℂ) / star (Complex.exp _))
        = ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
            ((Complex.exp _)⁻¹ * star (Complex.exp _)⁻¹) := by
          simp_rw [div_eq_mul_inv, star_inv₀]
          ring
      _ = _ := by
          rw [hmul]
  rw [hdiv']
  congr 2
  rw [deltaParam_def, phiParam_def]
  have hp0 : (P.p 0 : ℂ) = 0 := by exact_mod_cast hP.p_zero
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, mul_one]
    push_cast
    ring
  · simp only [hj, ↓reduceIte, mul_zero]
    push_cast
    ring

/-- Algebraic residue-sum identity `(2.19a)` / `(2.22)` via Lagrange interpolation on
`{p_1, ..., p_M, q_1, ..., q_M}`. -/
private theorem residue_sum_eq_zero {M : ℕ} (hM : 0 < M) (p q : Fin M → ℂ)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq : ∀ j k, p j ≠ q k) (r α : Fin M → ℂ)
    (hlin : ∀ j, r j = -α j * ∑ k, r k / (p j - q k)) :
    ∑ j : Fin M, (p j - q j) *
      ((∑ k, r k / (p j - q k)) * (∑ k, star (r k) / (p j - q k)) *
        (∏ k ∈ Finset.univ.erase j, (p j - q k) / (p j - p k)) -
        (r j * star (r j)) / (p j - q j) ^ 2 *
          ∏ k ∈ Finset.univ.erase j, (q j - q k) / (q j - p k)) = 0 := by
  let v : Fin M ⊕ Fin M → ℂ := Sum.elim p q
  have hv_inj : Function.Injective v := by
    intro a b hab
    rcases a with j | j <;> rcases b with k | k
    · exact congr_arg Sum.inl (hp_inj hab)
    · exact absurd hab (hpq j k)
    · exact absurd hab.symm (hpq k j)
    · exact congr_arg Sum.inr (hq_inj hab)
  have hs_nonempty : (Finset.univ : Finset (Fin M ⊕ Fin M)).Nonempty := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM)
    exact ⟨Sum.inl 0, Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Fin M ⊕ Fin M)).card = 2 * M := by
    simp [two_mul]
  let d : ℕ := 2 * M - 1
  have hd_eq : d = (Finset.univ : Finset (Fin M ⊕ Fin M)).card - 1 := by simp [d, hcard]
  let P₁ : ℂ[X] := ∑ k : Fin M, C (r k) * ∏ l ∈ Finset.univ.erase k, (X - C (q l))
  let P₂ : ℂ[X] := ∑ k : Fin M, C (star (r k)) * ∏ l ∈ Finset.univ.erase k, (X - C (q l))
  let Npoly : ℂ[X] := P₁ * P₂
  have hP₁_deg : P₁.natDegree ≤ M - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k _ ↦ ?_)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hP₂_deg : P₂.natDegree ≤ M - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k _ ↦ ?_)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hN_deg : Npoly.natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
    omega
  let F₁ : ℂ[X] := X ^ d
  let F₂ : ℂ[X] := X ^ d + Npoly
  have hF₁_monic : F₁.Monic := Polynomial.monic_X_pow d
  have hF₁_deg : F₁.natDegree = (Finset.univ : Finset (Fin M ⊕ Fin M)).card - 1 := by
    simp [F₁, hd_eq]
  have hN_lt_F₁ : Npoly.natDegree < F₁.natDegree := by simpa [F₁] using hN_deg
  have hF₂_monic : F₂.Monic := hF₁_monic.add_of_left (Polynomial.degree_lt_degree hN_lt_F₁)
  have hF₂_deg : F₂.natDegree = (Finset.univ : Finset (Fin M ⊕ Fin M)).card - 1 := by
    dsimp only [F₂]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hN_lt_F₁]
    exact hF₁_deg
  have hlag1 := Lagrange.sum_eval_div_prod_sub_eq_one hs_nonempty hv_inj.injOn hF₁_monic hF₁_deg
  have hlag2 := Lagrange.sum_eval_div_prod_sub_eq_one hs_nonempty hv_inj.injOn hF₂_monic hF₂_deg
  have hN_sum :
      ∑ i : Fin M ⊕ Fin M,
        Npoly.eval (v i) / (∏ w ∈ Finset.univ.erase i, (v i - v w)) = 0 := by
    have hdiff :
        (∑ i : Fin M ⊕ Fin M,
          F₂.eval (v i) / (∏ w ∈ Finset.univ.erase i, (v i - v w))) -
        (∑ i : Fin M ⊕ Fin M,
          F₁.eval (v i) / (∏ w ∈ Finset.univ.erase i, (v i - v w))) = 0 := by
      rw [hlag2, hlag1, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 2 with i _
    simp [F₁, F₂, add_div]
  rw [Fintype.sum_sum_type] at hN_sum
  have hden_inl (j : Fin M) :
      (∏ w ∈ Finset.univ.erase (Sum.inl j), (v (Sum.inl j) - v w)) =
        (p j - q j) * (∏ k ∈ Finset.univ.erase j, (p j - p k)) *
          (∏ k ∈ Finset.univ.erase j, (p j - q k)) := by
    have herase :
        (Finset.univ.erase (Sum.inl j) : Finset (Fin M ⊕ Fin M)) =
          (Finset.univ.erase j).image Sum.inl ∪ Finset.univ.image Sum.inr := by
      ext w; rcases w with k | k <;> simp [eq_comm]
    rw [herase, Finset.prod_union, Finset.prod_image, Finset.prod_image]
    · simp only [v, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ p j - q k) (Finset.mem_univ j)]
      ring
    · intro a _ b _ h; exact Sum.inr.inj h
    · intro a _ b _ h; exact Sum.inl.inj h
    · rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨b, _, h⟩
      cases h
  have hden_inr (j : Fin M) :
      (∏ w ∈ Finset.univ.erase (Sum.inr j), (v (Sum.inr j) - v w)) =
        -(p j - q j) * (∏ k ∈ Finset.univ.erase j, (q j - p k)) *
          (∏ k ∈ Finset.univ.erase j, (q j - q k)) := by
    have herase :
        (Finset.univ.erase (Sum.inr j) : Finset (Fin M ⊕ Fin M)) =
          Finset.univ.image Sum.inl ∪ (Finset.univ.erase j).image Sum.inr := by
      ext w; rcases w with k | k <;> simp [eq_comm]
    rw [herase, Finset.prod_union, Finset.prod_image, Finset.prod_image]
    · simp only [v, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ q j - p k) (Finset.mem_univ j)]
      ring
    · intro a _ b _ h; exact Sum.inr.inj h
    · intro a _ b _ h; exact Sum.inl.inj h
    · rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨b, _, h⟩
      cases h
  have hnum_inl (j : Fin M) :
      Npoly.eval (v (Sum.inl j)) =
        (∏ l : Fin M, (p j - q l)) ^ 2 *
          ((∑ k, r k / (p j - q k)) * (∑ k, star (r k) / (p j - q k))) := by
    have heval (c : Fin M → ℂ) :
        (∑ k : Fin M, C (c k) * ∏ l ∈ Finset.univ.erase k, (X - C (q l))).eval (p j) =
          (∏ l : Fin M, (p j - q l)) * ∑ k : Fin M, c k / (p j - q k) := by
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have htot := (Finset.mul_prod_erase Finset.univ (fun l ↦ p j - q l) (Finset.mem_univ k)).symm
      have hpqk : p j - q k ≠ 0 := sub_ne_zero.mpr (hpq j k)
      rw [htot]
      field_simp [hpqk]
    dsimp only [Npoly, P₁, P₂, v, Sum.elim_inl]
    rw [Polynomial.eval_mul, heval r, heval (fun k ↦ star (r k))]
    ring
  have hnum_inr (j : Fin M) :
      Npoly.eval (v (Sum.inr j)) =
        (r j * star (r j)) * (∏ l ∈ Finset.univ.erase j, (q j - q l)) ^ 2 := by
    have heval (c : Fin M → ℂ) :
        (∑ k : Fin M, C (c k) * ∏ l ∈ Finset.univ.erase k, (X - C (q l))).eval (q j) =
          c j * ∏ l ∈ Finset.univ.erase j, (q j - q l) := by
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single j]
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
      · intro k _ hkj
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
        rw [Finset.prod_eq_zero hmem (sub_self (q j)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    dsimp only [Npoly, P₁, P₂, v, Sum.elim_inr]
    rw [Polynomial.eval_mul, heval r, heval (fun k ↦ star (r k))]
    ring
  rw [← Finset.sum_add_distrib] at hN_sum
  convert hN_sum using 2 with j _
  rw [hnum_inl j, hden_inl j, hnum_inr j, hden_inr j]
  have htot := (Finset.mul_prod_erase Finset.univ (fun l ↦ p j - q l) (Finset.mem_univ j)).symm
  have hpqj : p j - q j ≠ 0 := sub_ne_zero.mpr (hpq j j)
  have hpp_ne : (∏ k ∈ Finset.univ.erase j, (p j - p k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hk).symm)
  have hpq_ne : (∏ k ∈ Finset.univ.erase j, (p j - q k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hpq j k)
  have hqp_ne : (∏ k ∈ Finset.univ.erase j, (q j - p k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hpq k j).symm
  have hqq_ne : (∏ k ∈ Finset.univ.erase j, (q j - q k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr (hq_inj.ne (Finset.ne_of_mem_erase hk).symm)
  rw [htot, Finset.prod_div_distrib, Finset.prod_div_distrib]
  field_simp [hpqj, hpp_ne, hpq_ne, hqp_ne, hqq_ne]
  ring

private theorem prod_p_sub_q_div_p_sub_p_pos {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j : Fin N) :
    0 < ∏ k ∈ Finset.univ.erase j, (P.p j - P.q k) / (P.p j - P.p k) := by
  refine Finset.prod_pos fun k hk ↦ ?_
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · have h1 : P.p k < P.p j := by
      by_cases hk0 : k = 0
      · subst hk0; rw [hP.p_zero]; exact hP.p_pos (ne_of_gt hlt)
      · exact lt_trans (hP.p_lt_q hk0 hlt) (hP.q_lt_p j)
    have h2 : P.q k < P.p j := lt_trans (hP.q_lt_p k) h1
    exact div_pos (sub_pos.mpr h2) (sub_pos.mpr h1)
  · have h1 : P.p j < P.q k := by
      by_cases hj0 : j = 0
      · subst hj0; rw [hP.p_zero]; exact hP.q_pos (ne_of_gt hgt)
      · exact hP.p_lt_q hj0 hgt
    have h2 : P.p j < P.p k := lt_trans h1 (hP.q_lt_p k)
    exact div_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)

/-- Proposition 2.2: under the admissibility conditions `(2.4)`, the matrix `F(z, t)` is
nondegenerate (`|F(z, t)| \ne 0`) for every `z \in \mathbb{C}` with `{\rm Im}\,z \ge 0` and
every `t \in \mathbb{R}`. -/
theorem tauFComplex_ne_zero_of_im_nonneg {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    tauFComplex P z t ≠ 0 := by
  rw [tauFComplex_def]
  intro hdet0
  obtain ⟨r, hr_ne, hr_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let α : Fin N → ℂ := fun j ↦ (zetaEntryComplex P j z t)⁻¹
  have hα_ne (j : Fin N) : α j ≠ 0 := inv_ne_zero (zetaEntryComplex_ne_zero hP j z t)
  have hlin (j : Fin N) : r j = -α j * ∑ k : Fin N, r k / ((P.p j - P.q k : ℝ) : ℂ) := by
    have hrow := congr_fun hr_mul j
    simp only [Matrix.mulVec, dotProduct, matrixFComplex_def, Matrix.of_apply, Pi.zero_apply]
      at hrow
    have hsplit :
        (∑ k : Fin N,
          ((if j = k then zetaEntryComplex P j z t else 0) +
            1 / ((P.p j - P.q k : ℝ) : ℂ)) * r k) =
        zetaEntryComplex P j z t * r j +
          ∑ k : Fin N, r k / ((P.p j - P.q k : ℝ) : ℂ) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp [ite_mul]
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit] at hrow
    have hζ_ne := zetaEntryComplex_ne_zero hP j z t
    calc
      r j = (zetaEntryComplex P j z t)⁻¹ * (zetaEntryComplex P j z t * r j) := by
            field_simp [hζ_ne]
      _ = -α j * ∑ k : Fin N, r k / ((P.p j - P.q k : ℝ) : ℂ) := by
            dsimp only [α]
            linear_combination (zetaEntryComplex P j z t)⁻¹ * hrow
  have hres := residue_sum_eq_zero (Nat.pos_of_ne_zero (NeZero.ne N))
    (fun j ↦ (P.p j : ℂ)) (fun j ↦ (P.q j : ℂ))
    (Complex.ofReal_injective.comp hP.p_injective)
    (Complex.ofReal_injective.comp hP.q_injective)
    (fun j k ↦ Complex.ofReal_injective.ne (sub_ne_zero.mp (hP.p_sub_q_ne_zero j k)))
    r α (fun j ↦ by simpa [Complex.ofReal_sub] using hlin j)
  -- Rewrite each term `(2.19a)` -> `(2.19b)` as a non-negative real quantity
  have hterm_re (j : Fin N) :
      let c_j : ℝ :=
        (P.p j - P.q j) * (Complex.normSq (r j) / Complex.normSq (α j)) *
          (∏ k ∈ Finset.univ.erase j, (P.p j - P.q k) / (P.p j - P.p k)) *
          (1 - Real.exp (-2 * (P.p j - P.q j) * z.im +
            2 * P.ρ * P.q 0 * (if j = 0 then 1 else 0)))
      ((P.p j - P.q j : ℝ) : ℂ) *
        ((∑ k, r k / ((P.p j - P.q k : ℝ) : ℂ)) *
          (∑ k, star (r k) / ((P.p j - P.q k : ℝ) : ℂ)) *
          (∏ k ∈ Finset.univ.erase j,
            ((P.p j - P.q k : ℝ) : ℂ) / ((P.p j - P.p k : ℝ) : ℂ)) -
          (r j * star (r j)) / ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
            ∏ k ∈ Finset.univ.erase j,
              ((P.q j - P.q k : ℝ) : ℂ) / ((P.q j - P.p k : ℝ) : ℂ)) = (c_j : ℂ) := by
    intro c_j
    have hsum_r :
        (∑ k, r k / ((P.p j - P.q k : ℝ) : ℂ)) = -r j / α j := by
      have h := hlin j
      have hα := hα_ne j
      calc
        (∑ k, r k / ((P.p j - P.q k : ℝ) : ℂ))
          = (-α j * ∑ k, r k / ((P.p j - P.q k : ℝ) : ℂ)) / (-α j) := by
              field_simp [hα]
        _ = r j / (-α j) := by rw [← h]
        _ = -r j / α j := by ring
    have hsum_star :
        (∑ k, star (r k) / ((P.p j - P.q k : ℝ) : ℂ)) = -star (r j) / star (α j) := by
      have h := congr_arg star hsum_r
      simp only [map_sum, map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal] at h
      exact h
    have hα_sq :
        α j * star (α j) =
          ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
            Complex.exp (-2 * ((P.p j - P.q j : ℝ) : ℂ) * (z.im : ℂ) -
              (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) +
              2 * (P.ρ : ℂ) * (P.q 0 : ℂ) * (if j = 0 then 1 else 0)) :=
      normSq_zetaEntryComplex_inv hP j z t
    have hprod_A :
        (∏ k ∈ Finset.univ.erase j,
          ((P.q j - P.q k : ℝ) : ℂ) / ((P.q j - P.p k : ℝ) : ℂ)) =
        (∏ k ∈ Finset.univ.erase j,
          ((P.p j - P.q k : ℝ) : ℂ) / ((P.p j - P.p k : ℝ) : ℂ)) *
          Complex.exp (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_exp, Real.exp_sum, Complex.ofReal_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [exp_phaseShiftA hP j k, phaseShiftExp_def]
      simp only [hne, ↓reduceIte]
      have h1 : ((P.p j - P.p k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.p_injective.ne hne))
      have h2 : ((P.p j - P.q k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.p_sub_q_ne_zero j k
      have h3 : ((P.q j - P.p k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (neg_ne_zero.mp (by rw [neg_sub]; exact hP.p_sub_q_ne_zero k j))
      push_cast at h1 h2 h3 ⊢
      field_simp [h1, h2, h3]
    have hr_norm : r j * star (r j) = (Complex.normSq (r j) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    have hα_norm : α j * star (α j) = (Complex.normSq (α j) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    have hα_norm_ne : (Complex.normSq (α j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt Complex.normSq_eq_zero.mp (hα_ne j))
    have hpq_ne : ((P.p j - P.q j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.p_sub_q_ne_zero j j
    rw [hsum_r, hsum_star, hprod_A]
    have hstep :
        (-r j / α j) * (-star (r j) / star (α j)) =
          (r j * star (r j)) / (α j * star (α j)) := by ring
    rw [hstep, hr_norm, hα_norm]
    have hα_norm_eq :
        (Complex.normSq (α j) : ℂ) =
          ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
            Complex.exp (-2 * ((P.p j - P.q j : ℝ) : ℂ) * (z.im : ℂ) -
              (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) +
              2 * (P.ρ : ℂ) * (P.q 0 : ℂ) * (if j = 0 then 1 else 0)) :=
      hα_norm.symm.trans hα_sq
    dsimp only [c_j]
    have hif_cast : ((if j = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) = if j = 0 then 1 else 0 := by
      split_ifs <;> simp
    push_cast at hpq_ne hα_norm_eq ⊢
    rw [hif_cast, hα_norm_eq]
    have hexp_split :
        Complex.exp (-2 * ((P.p j : ℂ) - (P.q j : ℂ)) * (z.im : ℂ) -
          (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) +
          2 * (P.ρ : ℂ) * (P.q 0 : ℂ) * (if j = 0 then 1 else 0)) =
        Complex.exp (-2 * ((P.p j : ℂ) - (P.q j : ℂ)) * (z.im : ℂ) +
          2 * (P.ρ : ℂ) * (P.q 0 : ℂ) * (if j = 0 then 1 else 0)) *
          (Complex.exp (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    have hexp_ne1 :
        Complex.exp (-2 * ((P.p j : ℂ) - (P.q j : ℂ)) * (z.im : ℂ) +
          2 * (P.ρ : ℂ) * (P.q 0 : ℂ) * (if j = 0 then 1 else 0)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hexp_ne2 :
        Complex.exp (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [hexp_split]
    field_simp [hpq_ne, hexp_ne1, hexp_ne2]
  let c : Fin N → ℝ := fun j ↦
    (P.p j - P.q j) * (Complex.normSq (r j) / Complex.normSq (α j)) *
      (∏ k ∈ Finset.univ.erase j, (P.p j - P.q k) / (P.p j - P.p k)) *
      (1 - Real.exp (-2 * (P.p j - P.q j) * z.im +
        2 * P.ρ * P.q 0 * (if j = 0 then 1 else 0)))
  have hsum_c : ∑ j : Fin N, c j = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← hres]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq := (hterm_re j).symm
    dsimp only [c] at hj_eq ⊢
    push_cast at hj_eq ⊢
    exact hj_eq
  have hc_nonneg (j : Fin N) : 0 ≤ c j := by
    dsimp only [c]
    refine mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hP.p_sub_q_pos j))
      (div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
      (le_of_lt (prod_p_sub_q_div_p_sub_p_pos hP j))) ?_
    rw [sub_nonneg, Real.exp_le_one_iff]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, mul_one]
      have h1 : 0 < P.p 0 - P.q 0 := hP.p_sub_q_pos 0
      have h2 : P.q 0 < 0 := hP.q_zero_neg
      have h3 : 0 < P.ρ := hP.rho_pos
      nlinarith
    · simp only [hj, ↓reduceIte, mul_zero, add_zero]
      have h1 : 0 < P.p j - P.q j := hP.p_sub_q_pos j
      nlinarith
  have hc_zero (j : Fin N) : c j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc_nonneg j).mp hsum_c j (Finset.mem_univ j)
  -- In particular, `r 0 = 0` always
  have hr0 : r 0 = 0 := by
    have h0 := hc_zero 0
    dsimp only [c] at h0
    simp only [↓reduceIte, mul_one] at h0
    have h1 : P.p 0 - P.q 0 ≠ 0 := ne_of_gt (hP.p_sub_q_pos 0)
    have h2 : (∏ k ∈ Finset.univ.erase (0 : Fin N), (P.p 0 - P.q k) / (P.p 0 - P.p k)) ≠ 0 :=
      ne_of_gt (prod_p_sub_q_div_p_sub_p_pos hP 0)
    have h3 : 1 - Real.exp (-2 * (P.p 0 - P.q 0) * z.im + 2 * P.ρ * P.q 0) ≠ 0 := by
      apply ne_of_gt
      rw [sub_pos, Real.exp_lt_one_iff]
      have hpq0 : 0 < P.p 0 - P.q 0 := hP.p_sub_q_pos 0
      have hq0 : P.q 0 < 0 := hP.q_zero_neg
      have hrho : 0 < P.ρ := hP.rho_pos
      nlinarith
    have hprod_ne :
        (P.p 0 - P.q 0) *
          (∏ k ∈ Finset.univ.erase (0 : Fin N), (P.p 0 - P.q k) / (P.p 0 - P.p k)) *
          (1 - Real.exp (-2 * (P.p 0 - P.q 0) * z.im + 2 * P.ρ * P.q 0)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 h2) h3
    have hdiv0 : Complex.normSq (r 0) / Complex.normSq (α 0) = 0 := by
      apply mul_right_cancel₀ hprod_ne
      rw [zero_mul]
      linear_combination h0
    rcases div_eq_zero_iff.mp hdiv0 with hnr | hnα
    · exact Complex.normSq_eq_zero.mp hnr
    · exact absurd (Complex.normSq_eq_zero.mp hnα) (hα_ne 0)
  by_cases hzim : 0 < z.im
  · -- Case 1: `Im z > 0`
    apply hr_ne
    ext j
    by_cases hj : j = 0
    · subst hj; exact hr0
    · have hj_c := hc_zero j
      dsimp only [c] at hj_c
      simp only [hj, ↓reduceIte, mul_zero, add_zero] at hj_c
      have h1 : P.p j - P.q j ≠ 0 := ne_of_gt (hP.p_sub_q_pos j)
      have h2 : (∏ k ∈ Finset.univ.erase j, (P.p j - P.q k) / (P.p j - P.p k)) ≠ 0 :=
        ne_of_gt (prod_p_sub_q_div_p_sub_p_pos hP j)
      have h3 : 1 - Real.exp (-2 * (P.p j - P.q j) * z.im) ≠ 0 := by
        apply ne_of_gt
        rw [sub_pos, Real.exp_lt_one_iff]
        have hpqj : 0 < P.p j - P.q j := hP.p_sub_q_pos j
        nlinarith
      have hprod_ne :
          (P.p j - P.q j) *
            (∏ k ∈ Finset.univ.erase j, (P.p j - P.q k) / (P.p j - P.p k)) *
            (1 - Real.exp (-2 * (P.p j - P.q j) * z.im)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h1 h2) h3
      have hdiv0 : Complex.normSq (r j) / Complex.normSq (α j) = 0 := by
        apply mul_right_cancel₀ hprod_ne
        rw [zero_mul]
        linear_combination hj_c
      rcases div_eq_zero_iff.mp hdiv0 with hnr | hnα
      · exact Complex.normSq_eq_zero.mp hnr
      · exact absurd (Complex.normSq_eq_zero.mp hnα) (hα_ne j)
  · -- Case 2: `Im z = 0` (`(2.20)`–`(2.22)`)
    have hzim0 : z.im = 0 := le_antisymm (not_lt.mp hzim) hz
    obtain ⟨m, hN⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    cases m with
    | zero =>
      apply hr_ne
      ext j
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0; exact hr0
    | succ m' =>
      -- `N = m' + 2 ≥ 2`; eliminate `r (Fin.last _)` via `(2.20)`
      have hN_eq : N = m' + 2 := hN
      let idx (a : Fin (m' + 1)) : Fin N := ⟨a.1 + 1, by omega⟩
      let idx' (a : Fin m') : Fin N := ⟨a.1 + 1, by omega⟩
      let lastN : Fin N := ⟨m' + 1, by omega⟩
      have hidx_ne0 (a : Fin (m' + 1)) : idx a ≠ 0 := by
        intro h; exact Nat.succ_ne_zero a.1 (congr_arg Fin.val h)
      have hidx'_ne0 (a : Fin m') : idx' a ≠ 0 := by
        intro h; exact Nat.succ_ne_zero a.1 (congr_arg Fin.val h)
      have hlastN_ne0 : lastN ≠ 0 := by
        intro h; exact Nat.succ_ne_zero m' (congr_arg Fin.val h)
      -- First equation of `(2.20)`: `∑_{k=2}^N r_k / q_k = 0`
      have hsum_q : ∑ a : Fin (m' + 1), r (idx a) / (P.q (idx a) : ℂ) = 0 := by
        have h0 := hlin 0
        rw [hr0] at h0
        have hp0 : (P.p 0 : ℂ) = 0 := by exact_mod_cast hP.p_zero
        have hsum_split :
            (∑ k : Fin N, r k / ((P.p 0 - P.q k : ℝ) : ℂ)) =
              r 0 / ((P.p 0 - P.q 0 : ℝ) : ℂ) +
              ∑ a : Fin (m' + 1), r (idx a) / ((P.p 0 - P.q (idx a) : ℝ) : ℂ) := by
          let e : Fin ((m' + 1) + 1) ≃ Fin N := finCongr (by omega)
          rw [← e.sum_comp, Fin.sum_univ_succ]
          congr 1
        rw [hsum_split, hr0, zero_div, zero_add] at h0
        have hα0 := hα_ne 0
        have hsum0 : (∑ a : Fin (m' + 1), r (idx a) / ((P.p 0 - P.q (idx a) : ℝ) : ℂ)) = 0 := by
          apply mul_left_cancel₀ (neg_ne_zero.mpr hα0)
          rw [mul_zero]; exact h0.symm
        rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
        convert hsum0 using 2 with a _
        push_cast
        rw [hp0]
        ring
      -- Reduced variables `\tilde r_a`, `\tilde α_a` `(2.21b)` for `a : Fin m'`
      let rTilde : Fin m' → ℂ := fun a ↦
        ((P.q (idx' a) - P.q lastN : ℝ) : ℂ) / (P.q (idx' a) : ℂ) * r (idx' a)
      let αTilde : Fin m' → ℂ := fun a ↦
        α (idx' a) * (((P.p (idx' a) : ℂ) * ((P.q (idx' a) - P.q lastN : ℝ) : ℂ)) /
          ((P.q (idx' a) : ℂ) * ((P.p (idx' a) - P.q lastN : ℝ) : ℂ)))
      have hαTilde_ne (a : Fin m') : αTilde a ≠ 0 := by
        dsimp only [αTilde]
        refine mul_ne_zero (hα_ne (idx' a)) (div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_))
        · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos (hidx'_ne0 a)))
        · refine Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.q_injective.ne ?_))
          intro h
          have ha := a.isLt
          have hv := congr_arg Fin.val h
          simp [idx', lastN] at hv
          omega
        · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos (hidx'_ne0 a)))
        · exact Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero (idx' a) lastN)
      -- Reduced linear system `(2.21a)`
      have hlin_tilde (a : Fin m') :
          rTilde a =
            -αTilde a * ∑ b : Fin m', rTilde b / ((P.p (idx' a) - P.q (idx' b) : ℝ) : ℂ) := by
        have hja := hlin (idx' a)
        have hq_last_ne : (P.q lastN : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos hlastN_ne0))
        have hr_last :
            r lastN = -(P.q lastN : ℂ) * ∑ b : Fin m', r (idx' b) / (P.q (idx' b) : ℂ) := by
          rw [Fin.sum_univ_castSucc] at hsum_q
          have hlast_eq : idx (Fin.last m') = lastN := Fin.ext rfl
          have hcast_eq (b : Fin m') : idx b.castSucc = idx' b := Fin.ext rfl
          simp_rw [hlast_eq, hcast_eq] at hsum_q
          field_simp [hq_last_ne] at hsum_q ⊢
          linear_combination hsum_q
        have hsum_N :
            (∑ k : Fin N, r k / ((P.p (idx' a) - P.q k : ℝ) : ℂ)) =
              (∑ b : Fin m', r (idx' b) / ((P.p (idx' a) - P.q (idx' b) : ℝ) : ℂ)) +
              r lastN / ((P.p (idx' a) - P.q lastN : ℝ) : ℂ) := by
          let e : Fin ((m' + 1) + 1) ≃ Fin N := finCongr (by omega)
          rw [← e.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have he0 : e 0 = 0 := Fin.ext rfl
          have he_cast (b : Fin m') : e b.castSucc.succ = idx' b := Fin.ext rfl
          have he_last : e (Fin.last m').succ = lastN := Fin.ext rfl
          rw [he0, he_last, hr0, zero_div, zero_add]
          simp_rw [he_cast]
        rw [hsum_N, hr_last] at hja
        have hpq_a_last : ((P.p (idx' a) - P.q lastN : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero (idx' a) lastN)
        have hq_a_ne : (P.q (idx' a) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos (hidx'_ne0 a)))
        have hp_a_ne : (P.p (idx' a) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos (hidx'_ne0 a)))
        dsimp only [rTilde, αTilde]
        rw [hja]
        have hinner :
            ((∑ b : Fin m', r (idx' b) / ((P.p (idx' a) - P.q (idx' b) : ℝ) : ℂ)) +
              -(P.q lastN : ℂ) * (∑ b : Fin m', r (idx' b) / (P.q (idx' b) : ℂ)) /
                ((P.p (idx' a) - P.q lastN : ℝ) : ℂ)) =
            (((P.p (idx' a) : ℂ) / ((P.p (idx' a) - P.q lastN : ℝ) : ℂ))) *
              ∑ b : Fin m',
                (((P.q (idx' b) - P.q lastN : ℝ) : ℂ) / (P.q (idx' b) : ℂ) * r (idx' b)) /
                  ((P.p (idx' a) - P.q (idx' b) : ℝ) : ℂ) := by
          rw [mul_div_assoc, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hqb_ne : (P.q (idx' b) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos (hidx'_ne0 b)))
          have hpqab_ne : ((P.p (idx' a) - P.q (idx' b) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero (idx' a) (idx' b))
          push_cast at hpq_a_last hqb_ne hpqab_ne ⊢
          field_simp [hpq_a_last, hqb_ne, hpqab_ne]
          ring
        rw [hinner]
        ring
      -- Apply `residue_sum_eq_zero` to the `(m')`-system if `m' > 0`
      have hrTilde_zero (a : Fin m') : rTilde a = 0 := by
        have hm'_pos : 0 < m' := Nat.zero_lt_of_lt a.isLt
        have hlin_tilde_cast :
            ∀ j : Fin m',
              rTilde j = -αTilde j *
                ∑ k : Fin m', rTilde k / ((P.p (idx' j) : ℂ) - (P.q (idx' k) : ℂ)) := by
          intro j
          simpa [Complex.ofReal_sub] using hlin_tilde j
        have hidx'_inj_fin : Function.Injective idx' :=
          fun _ _ h ↦ Fin.ext (Nat.succ.inj (congr_arg Fin.val h))
        have hres' := residue_sum_eq_zero hm'_pos
          (fun b : Fin m' ↦ (P.p (idx' b) : ℂ)) (fun b : Fin m' ↦ (P.q (idx' b) : ℂ))
          (Complex.ofReal_injective.comp (hP.p_injective.comp hidx'_inj_fin))
          (Complex.ofReal_injective.comp (hP.q_injective.comp hidx'_inj_fin))
          (fun b c ↦
            Complex.ofReal_injective.ne (sub_ne_zero.mp (hP.p_sub_q_ne_zero (idx' b) (idx' c))))
          rTilde αTilde hlin_tilde_cast
        -- Every term in `(2.22)` is strictly negative times `|rTilde b|^2`
        have hterm'_re (b : Fin m') :
            let j := idx' b
            let num_b : ℝ :=
              (P.p j + P.q j - P.q 0) * P.p lastN * P.q lastN -
                (P.p lastN + P.q lastN - P.q 0) * P.p j * P.q j
            let den_b : ℝ :=
              P.q j * (P.p lastN - P.p j) * (P.q lastN - P.p j) * (P.q j - P.q 0)
            let d_b : ℝ :=
              -((P.p j - P.q j) ^ 2 * (Complex.normSq (rTilde b) / Complex.normSq (αTilde b)) *
                (num_b / den_b) *
                (∏ c ∈ Finset.univ.erase b,
                  (P.p j - P.q (idx' c)) / (P.p j - P.p (idx' c))))
            ((P.p j - P.q j : ℝ) : ℂ) *
              ((∑ c, rTilde c / ((P.p j - P.q (idx' c) : ℝ) : ℂ)) *
                (∑ c, star (rTilde c) / ((P.p j - P.q (idx' c) : ℝ) : ℂ)) *
                (∏ c ∈ Finset.univ.erase b,
                  ((P.p j - P.q (idx' c) : ℝ) : ℂ) / ((P.p j - P.p (idx' c) : ℝ) : ℂ)) -
                (rTilde b * star (rTilde b)) / ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
                  ∏ c ∈ Finset.univ.erase b,
                    ((P.q j - P.q (idx' c) : ℝ) : ℂ) / ((P.q j - P.p (idx' c) : ℝ) : ℂ)) =
              (d_b : ℂ) := by
          intro j num_b den_b d_b
          have hsum_r' :
              (∑ c, rTilde c / ((P.p j - P.q (idx' c) : ℝ) : ℂ)) = -rTilde b / αTilde b := by
            have h := hlin_tilde b
            have hα := hαTilde_ne b
            calc
              (∑ c, rTilde c / ((P.p j - P.q (idx' c) : ℝ) : ℂ))
                = (-αTilde b * ∑ c, rTilde c / ((P.p j - P.q (idx' c) : ℝ) : ℂ)) / (-αTilde b) := by
                    field_simp [hα]
              _ = rTilde b / (-αTilde b) := by dsimp only [j] at *; rw [← h]
              _ = -rTilde b / αTilde b := by ring
          have hsum_star' :
              (∑ c, star (rTilde c) / ((P.p j - P.q (idx' c) : ℝ) : ℂ)) =
                -star (rTilde b) / star (αTilde b) := by
            have h := congr_arg star hsum_r'
            simp only [map_sum, map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal] at h
            exact h
          have hα_sq' :
              αTilde b * star (αTilde b) =
                ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
                  Complex.exp (-∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) *
                  (((P.p j : ℂ) * ((P.q j - P.q lastN : ℝ) : ℂ)) /
                    ((P.q j : ℂ) * ((P.p j - P.q lastN : ℝ) : ℂ))) ^ 2 := by
            dsimp only [αTilde, j]
            have h1 := normSq_zetaEntryComplex_inv hP (idx' b) z t
            rw [hzim0] at h1
            simp only [hidx'_ne0 b, ↓reduceIte, mul_zero, Complex.ofReal_zero, zero_sub,
              add_zero] at h1
            have hconj_real :
                star (((P.p (idx' b) : ℂ) * ((P.q (idx' b) - P.q lastN : ℝ) : ℂ)) /
                  ((P.q (idx' b) : ℂ) * ((P.p (idx' b) - P.q lastN : ℝ) : ℂ))) =
                (((P.p (idx' b) : ℂ) * ((P.q (idx' b) - P.q lastN : ℝ) : ℂ)) /
                  ((P.q (idx' b) : ℂ) * ((P.p (idx' b) - P.q lastN : ℝ) : ℂ))) := by
              rw [Complex.star_def, map_div₀, map_mul, map_mul, Complex.conj_ofReal,
                Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
            rw [star_mul, hconj_real]
            dsimp only [α] at h1 ⊢
            linear_combination
              (((P.p (idx' b) : ℂ) * ((P.q (idx' b) - P.q lastN : ℝ) : ℂ)) /
                ((P.q (idx' b) : ℂ) * ((P.p (idx' b) - P.q lastN : ℝ) : ℂ))) ^ 2 * h1
          -- Split `∏_{k ≠ j} = (factor at 0) * (factor at lastN) * ∏_{c ≠ b}`
          have herase_j :
              (Finset.univ.erase j : Finset (Fin N)) =
                insert 0 (insert lastN ((Finset.univ.erase b).image idx')) := by
            ext k
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
              Finset.mem_image]
            constructor
            · intro hkj
              by_cases hk0 : k = 0
              · exact Or.inl hk0
              · by_cases hkl : k = lastN
                · exact Or.inr (Or.inl hkl)
                · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
                  have hk_lt : k.1 < m' + 1 :=
                    Nat.lt_of_le_of_ne (by omega) fun h ↦
                      hkl (Fin.ext (by dsimp only [lastN]; exact h))
                  refine Or.inr (Or.inr ⟨⟨k.1 - 1, by omega⟩, ?_, ?_⟩)
                  · intro hb_eq
                    have hbk : b.1 = k.1 - 1 := (congr_arg Fin.val hb_eq).symm
                    apply hkj
                    ext; simp [j, idx']; omega
                  · ext; simp [idx']; omega
            · rintro (rfl | rfl | ⟨c, hcb, rfl⟩)
              · exact (hidx'_ne0 b).symm
              · intro h
                have hb := b.isLt
                have hv := congr_arg Fin.val h
                simp [j, idx', lastN] at hv
                omega
              · intro h; apply hcb; exact hidx'_inj_fin h
          have h0_not_mem : (0 : Fin N) ∉ insert lastN ((Finset.univ.erase b).image idx') := by
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
              and_true, not_or, not_exists, not_and]
            exact ⟨hlastN_ne0.symm, fun c _ h ↦ (hidx'_ne0 c) h⟩
          have hlast_not_mem : lastN ∉ (Finset.univ.erase b).image idx' := by
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists,
              not_and]
            intro c _ h
            have hv := congr_arg Fin.val h
            have hc := c.isLt
            simp [idx', lastN] at hv
            omega
          have hidx'_inj : Set.InjOn idx' (Finset.univ.erase b) := by
            intro c _ d _ h
            exact Fin.ext (Nat.succ.inj (congr_arg Fin.val h))
          have hprod_A' :
              (∏ c ∈ Finset.univ.erase b,
                ((P.q j - P.q (idx' c) : ℝ) : ℂ) / ((P.q j - P.p (idx' c) : ℝ) : ℂ)) *
              (((P.q j - P.q 0 : ℝ) : ℂ) / ((P.q j - P.p 0 : ℝ) : ℂ)) *
              (((P.q j - P.q lastN : ℝ) : ℂ) / ((P.q j - P.p lastN : ℝ) : ℂ)) =
              (∏ c ∈ Finset.univ.erase b,
                ((P.p j - P.q (idx' c) : ℝ) : ℂ) / ((P.p j - P.p (idx' c) : ℝ) : ℂ)) *
              (((P.p j - P.q 0 : ℝ) : ℂ) / ((P.p j - P.p 0 : ℝ) : ℂ)) *
              (((P.p j - P.q lastN : ℝ) : ℂ) / ((P.p j - P.p lastN : ℝ) : ℂ)) *
              Complex.exp (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) := by
            have htotA :
                (∏ k ∈ Finset.univ.erase j,
                  ((P.q j - P.q k : ℝ) : ℂ) / ((P.q j - P.p k : ℝ) : ℂ)) =
                (∏ k ∈ Finset.univ.erase j,
                  ((P.p j - P.q k : ℝ) : ℂ) / ((P.p j - P.p k : ℝ) : ℂ)) *
                  Complex.exp (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) := by
              rw [← Complex.ofReal_sum, ← Complex.ofReal_exp, Real.exp_sum, Complex.ofReal_prod,
                ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun k hk ↦ ?_
              have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
              rw [exp_phaseShiftA hP j k, phaseShiftExp_def]
              simp only [hne, ↓reduceIte]
              have h1 : ((P.p j - P.p k : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.p_injective.ne hne))
              have h2 : ((P.p j - P.q k : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j k)
              have h3 : ((P.q j - P.p k : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr
                  (sub_ne_zero.mpr (sub_ne_zero.mp (hP.p_sub_q_ne_zero k j)).symm)
              push_cast at h1 h2 h3 ⊢
              field_simp [h1, h2, h3]
            rw [herase_j, Finset.prod_insert h0_not_mem, Finset.prod_insert hlast_not_mem,
              Finset.prod_image hidx'_inj, Finset.prod_insert h0_not_mem,
              Finset.prod_insert hlast_not_mem, Finset.prod_image hidx'_inj] at htotA
            rw [← herase_j] at htotA
            linear_combination htotA
          have hr_norm : rTilde b * star (rTilde b) = (Complex.normSq (rTilde b) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.normSq_eq_conj_mul_self]
          have hα_norm : αTilde b * star (αTilde b) = (Complex.normSq (αTilde b) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.normSq_eq_conj_mul_self]
          have hj_ne_last : j ≠ lastN := by
            intro h
            have hv := congr_arg Fin.val h
            have hb := b.isLt
            simp [j, idx', lastN] at hv
            omega
          have hp0 : (P.p 0 : ℂ) = 0 := by exact_mod_cast hP.p_zero
          have hpj_ne : (P.p j : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos (hidx'_ne0 b)))
          have hqj_ne : (P.q j : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos (hidx'_ne0 b)))
          have hpqj_ne : ((P.p j - P.q j : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j j)
          have hqq0_ne : ((P.q j - P.q 0 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.q_injective.ne (hidx'_ne0 b)))
          have hppL_ne : ((P.p lastN - P.p j : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.p_injective.ne hj_ne_last.symm))
          have hqpL_ne : ((P.q lastN - P.p j : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr
              (sub_ne_zero.mpr (sub_ne_zero.mp (hP.p_sub_q_ne_zero j lastN)).symm)
          have hpqL_ne : ((P.p j - P.q lastN : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j lastN)
          have hqqL_ne : ((P.q j - P.q lastN : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.q_injective.ne hj_ne_last))
          have hexp_ne :
              Complex.exp (-∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) ≠ 0 :=
            Complex.exp_ne_zero _
          rw [hsum_r', hsum_star']
          have hstep :
              (-rTilde b / αTilde b) * (-star (rTilde b) / star (αTilde b)) =
                (rTilde b * star (rTilde b)) / (αTilde b * star (αTilde b)) := by ring
          rw [hstep]
          have hsub_term :
              ((rTilde b * star (rTilde b)) / (αTilde b * star (αTilde b))) *
                (∏ c ∈ Finset.univ.erase b,
                  ((P.p j - P.q (idx' c) : ℝ) : ℂ) / ((P.p j - P.p (idx' c) : ℝ) : ℂ)) -
                (rTilde b * star (rTilde b)) / ((P.p j - P.q j : ℝ) : ℂ) ^ 2 *
                  ∏ c ∈ Finset.univ.erase b,
                    ((P.q j - P.q (idx' c) : ℝ) : ℂ) / ((P.q j - P.p (idx' c) : ℝ) : ℂ) =
              ((rTilde b * star (rTilde b)) / (αTilde b * star (αTilde b))) *
                (∏ c ∈ Finset.univ.erase b,
                  ((P.p j - P.q (idx' c) : ℝ) : ℂ) / ((P.p j - P.p (idx' c) : ℝ) : ℂ)) *
                (1 - ((P.p j : ℂ) * ((P.q j - P.q lastN : ℝ) : ℂ) *
                      ((P.p j - P.q 0 : ℝ) : ℂ) * ((P.q j - P.p lastN : ℝ) : ℂ)) /
                    ((P.q j : ℂ) * ((P.p j - P.q lastN : ℝ) : ℂ) *
                      ((P.q j - P.q 0 : ℝ) : ℂ) * ((P.p j - P.p lastN : ℝ) : ℂ))) := by
            have hppjL_ne : ((P.p j - P.p lastN : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.p_injective.ne hj_ne_last))
            have hqjpL_ne : ((P.q j - P.p lastN : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr
                (sub_ne_zero.mpr (sub_ne_zero.mp (hP.p_sub_q_ne_zero lastN j)).symm)
            have hqjp0_ne : ((P.q j - P.p 0 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr
                (sub_ne_zero.mpr (sub_ne_zero.mp (hP.p_sub_q_ne_zero 0 j)).symm)
            have hratio_prod :
                (∏ c ∈ Finset.univ.erase b,
                  ((P.q j - P.q (idx' c) : ℝ) : ℂ) / ((P.q j - P.p (idx' c) : ℝ) : ℂ)) =
                (∏ c ∈ Finset.univ.erase b,
                  ((P.p j - P.q (idx' c) : ℝ) : ℂ) / ((P.p j - P.p (idx' c) : ℝ) : ℂ)) *
                Complex.exp (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) *
                ((((P.p j - P.q 0 : ℝ) : ℂ) / ((P.p j - P.p 0 : ℝ) : ℂ)) *
                  (((P.p j - P.q lastN : ℝ) : ℂ) / ((P.p j - P.p lastN : ℝ) : ℂ))) /
                ((((P.q j - P.q 0 : ℝ) : ℂ) / ((P.q j - P.p 0 : ℝ) : ℂ)) *
                  (((P.q j - P.q lastN : ℝ) : ℂ) / ((P.q j - P.p lastN : ℝ) : ℂ))) := by
              have hpqp0_ne : ((P.p j - P.q 0 : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j 0)
              have hppp0_ne : ((P.p j - P.p 0 : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr
                  (sub_ne_zero.mpr (hP.p_injective.ne (hidx'_ne0 b)))
              field_simp [hqjp0_ne, hqjpL_ne, hqq0_ne, hqqL_ne, hpqp0_ne, hppp0_ne,
                hpqL_ne, hppjL_ne] at hprod_A' ⊢
              linear_combination hprod_A'
            rw [hratio_prod, hα_sq']
            have hexp_cancel :
                Complex.exp (-∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) *
                  Complex.exp (∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ)) = 1 := by
              rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
            have hppp0_ne : ((P.p j - P.p 0 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr
                (sub_ne_zero.mpr (hP.p_injective.ne (hidx'_ne0 b)))
            push_cast
            push_cast at hpqj_ne hqq0_ne hppjL_ne hqjpL_ne hpqL_ne hqqL_ne hppp0_ne hqjp0_ne
            have hq_sq_ne : (P.q j : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqj_ne
            have hp_sq_ne : (P.p j : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpj_ne
            have hpqL_sq_ne : ((P.p j : ℂ) - (P.q lastN : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hpqL_ne
            have hqqL_sq_ne : ((P.q j : ℂ) - (P.q lastN : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hqqL_ne
            have hpqj_sq_ne : ((P.p j : ℂ) - (P.q j : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hpqj_ne
            field_simp [hpj_ne, hqj_ne, hpqj_ne, hqq0_ne, hppjL_ne, hqjpL_ne, hpqL_ne, hqqL_ne,
              hppp0_ne, hqjp0_ne, hq_sq_ne, hp_sq_ne, hpqL_sq_ne, hqqL_sq_ne, hpqj_sq_ne, hexp_ne]
            rw [hp0]
            simp only [mul_assoc]
            rw [mul_left_comm (Complex.exp (-∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ))),
              ← mul_assoc (Complex.exp (-∑ k ∈ Finset.univ.erase j, (phaseShiftA P j k : ℂ))),
              hexp_cancel]
            ring
          rw [hsub_term, hr_norm, hα_norm]
          dsimp only [d_b, num_b, den_b]
          push_cast
          push_cast at hpqj_ne hqq0_ne hpqL_ne hppL_ne hqpL_ne
          have hppjL_ne : ((P.p j : ℂ) - (P.p lastN : ℂ)) ≠ 0 := by
            rw [← Complex.ofReal_sub]
            exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.p_injective.ne hj_ne_last))
          have hden_cast :
              ((P.q j : ℂ) * ((P.p lastN : ℂ) - (P.p j : ℂ)) *
                ((P.q lastN : ℂ) - (P.p j : ℂ)) * ((P.q j : ℂ) - (P.q 0 : ℂ))) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hqj_ne hppL_ne) hqpL_ne) hqq0_ne
          field_simp [hpqj_ne, hqq0_ne, hpqL_ne, hppjL_ne, hden_cast]
          ring
        let d : Fin m' → ℝ := fun b ↦
          let j := idx' b;
          let num_b : ℝ :=
            (P.p j + P.q j - P.q 0) * P.p lastN * P.q lastN -
              (P.p lastN + P.q lastN - P.q 0) * P.p j * P.q j;
          let den_b : ℝ :=
            P.q j * (P.p lastN - P.p j) * (P.q lastN - P.p j) * (P.q j - P.q 0);
          -((P.p j - P.q j) ^ 2 * (Complex.normSq (rTilde b) / Complex.normSq (αTilde b)) *
            (num_b / den_b) *
            (∏ c ∈ Finset.univ.erase b,
              (P.p j - P.q (idx' c)) / (P.p j - P.p (idx' c))))
        have hsum_d : ∑ b : Fin m', (-d b) = 0 := by
          apply Complex.ofReal_injective
          rw [Complex.ofReal_sum, Complex.ofReal_zero, ← neg_eq_zero, ← Finset.sum_neg_distrib]
          convert hres' using 2 with b _
          simp only [Complex.ofReal_neg, neg_neg]
          have h := (hterm'_re b).symm
          simp only [Complex.ofReal_sub] at h
          exact h
        have hp_lt_q : ∀ u v : Fin N, u ≠ 0 → u < v → P.p u < P.q v :=
          fun _ _ hu huv ↦ hP.p_lt_q hu huv
        have hd_pos_coeff (b : Fin m') :
            let j := idx' b;
            let num_b : ℝ :=
              (P.p j + P.q j - P.q 0) * P.p lastN * P.q lastN -
                (P.p lastN + P.q lastN - P.q 0) * P.p j * P.q j;
            let den_b : ℝ :=
              P.q j * (P.p lastN - P.p j) * (P.q lastN - P.p j) * (P.q j - P.q 0);
            0 < (P.p j - P.q j) ^ 2 * (num_b / den_b) *
              (∏ c ∈ Finset.univ.erase b,
                (P.p j - P.q (idx' c)) / (P.p j - P.p (idx' c))) := by
          intro j num_b den_b
          have hj_lt_L : j < lastN := by simp [j, idx', lastN]
          have hpj_pos : 0 < P.p j := hP.p_pos (hidx'_ne0 b)
          have hqj_pos : 0 < P.q j := hP.q_pos (hidx'_ne0 b)
          have hpL_pos : 0 < P.p lastN := hP.p_pos hlastN_ne0
          have hqL_pos : 0 < P.q lastN := hP.q_pos hlastN_ne0
          have hq0_neg : P.q 0 < 0 := hP.q_zero_neg
          have hpj_lt_qL : P.p j < P.q lastN := hp_lt_q j lastN (hidx'_ne0 b) hj_lt_L
          have hqL_lt_pL : P.q lastN < P.p lastN := hP.q_lt_p lastN
          have hpj_lt_pL : P.p j < P.p lastN := lt_trans hpj_lt_qL hqL_lt_pL
          have hqj_lt_qL : P.q j < P.q lastN := lt_trans (hP.q_lt_p j) hpj_lt_qL
          have hnum_pos : 0 < num_b := by
            have h1 : 0 < P.p j * P.q j * P.p lastN * P.q lastN :=
              mul_pos (mul_pos (mul_pos hpj_pos hqj_pos) hpL_pos) hqL_pos
            have h2 : 1 / P.p lastN < 1 / P.p j := one_div_lt_one_div_of_lt hpj_pos hpj_lt_pL
            have h3 : 1 / P.q lastN < 1 / P.q j := one_div_lt_one_div_of_lt hqj_pos hqj_lt_qL
            have h4 : 1 / (P.p lastN * P.q lastN) < 1 / (P.p j * P.q j) :=
              one_div_lt_one_div_of_lt (mul_pos hpj_pos hqj_pos)
                (mul_lt_mul'' hpj_lt_pL hqj_lt_qL (le_of_lt hpj_pos) (le_of_lt hqj_pos))
            have h5 : (-P.q 0) / (P.p lastN * P.q lastN) < (-P.q 0) / (P.p j * P.q j) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_lt_mul_of_pos_left (by simpa [one_div] using h4) (neg_pos.mpr hq0_neg)
            have hid :
                num_b = (P.p j * P.q j * P.p lastN * P.q lastN) *
                  ((1 / P.q j + 1 / P.p j + (-P.q 0) / (P.p j * P.q j)) -
                    (1 / P.q lastN + 1 / P.p lastN + (-P.q 0) / (P.p lastN * P.q lastN))) := by
              dsimp only [num_b]
              field_simp [ne_of_gt hpj_pos, ne_of_gt hqj_pos, ne_of_gt hpL_pos, ne_of_gt hqL_pos]
              ring
            rw [hid]
            exact mul_pos h1 (by linarith)
          have hden_pos : 0 < den_b := by
            dsimp only [den_b]
            exact mul_pos (mul_pos (mul_pos hqj_pos (sub_pos.mpr hpj_lt_pL))
              (sub_pos.mpr hpj_lt_qL)) (sub_pos.mpr (lt_trans hq0_neg hqj_pos))
          have hprod_pos :
              0 < ∏ c ∈ Finset.univ.erase b,
                (P.p j - P.q (idx' c)) / (P.p j - P.p (idx' c)) := by
            refine Finset.prod_pos fun c hc ↦ ?_
            have hcb : c ≠ b := Finset.ne_of_mem_erase hc
            rcases lt_or_gt_of_ne hcb with hlt | hgt
            · have hlt' : idx' c < j := Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hlt)
              have h1 : P.p (idx' c) < P.p j :=
                lt_trans (hp_lt_q (idx' c) j (hidx'_ne0 c) hlt') (hP.q_lt_p j)
              have h2 : P.q (idx' c) < P.p j := lt_trans (hP.q_lt_p (idx' c)) h1
              exact div_pos (sub_pos.mpr h2) (sub_pos.mpr h1)
            · have hgt' : j < idx' c := Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hgt)
              have h1 : P.p j < P.q (idx' c) := hp_lt_q j (idx' c) (hidx'_ne0 b) hgt'
              have h2 : P.p j < P.p (idx' c) := lt_trans h1 (hP.q_lt_p (idx' c))
              exact div_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
          exact mul_pos (mul_pos (sq_pos_of_pos (hP.p_sub_q_pos j)) (div_pos hnum_pos hden_pos))
            hprod_pos
        have hnd_nonneg (b : Fin m') : 0 ≤ -d b := by
          dsimp only [d]
          rw [neg_neg]
          have h1 :
              0 < (P.p (idx' b) - P.q (idx' b)) ^ 2 *
                (((P.p (idx' b) + P.q (idx' b) - P.q 0) * P.p lastN * P.q lastN -
                  (P.p lastN + P.q lastN - P.q 0) * P.p (idx' b) * P.q (idx' b)) /
                (P.q (idx' b) * (P.p lastN - P.p (idx' b)) *
                  (P.q lastN - P.p (idx' b)) * (P.q (idx' b) - P.q 0))) *
                ∏ c ∈ Finset.univ.erase b,
                  (P.p (idx' b) - P.q (idx' c)) / (P.p (idx' b) - P.p (idx' c)) :=
            hd_pos_coeff b
          have h2 : 0 ≤ Complex.normSq (rTilde b) / Complex.normSq (αTilde b) :=
            div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
          calc
            0 ≤ ((P.p (idx' b) - P.q (idx' b)) ^ 2 *
                  (((P.p (idx' b) + P.q (idx' b) - P.q 0) * P.p lastN * P.q lastN -
                    (P.p lastN + P.q lastN - P.q 0) * P.p (idx' b) * P.q (idx' b)) /
                  (P.q (idx' b) * (P.p lastN - P.p (idx' b)) *
                    (P.q lastN - P.p (idx' b)) * (P.q (idx' b) - P.q 0))) *
                  ∏ c ∈ Finset.univ.erase b,
                    (P.p (idx' b) - P.q (idx' c)) / (P.p (idx' b) - P.p (idx' c))) *
                  (Complex.normSq (rTilde b) / Complex.normSq (αTilde b)) :=
                mul_nonneg (le_of_lt h1) h2
            _ = _ := by ring
        have hd_a := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnd_nonneg b).mp hsum_d a
          (Finset.mem_univ a)
        dsimp only [d] at hd_a
        rw [neg_neg] at hd_a
        have hcoeff := ne_of_gt (hd_pos_coeff a)
        have hnr_div : Complex.normSq (rTilde a) / Complex.normSq (αTilde a) = 0 := by
          by_contra hne
          apply hcoeff
          apply mul_right_cancel₀ hne
          rw [zero_mul]
          calc
            _ = (P.p (idx' a) - P.q (idx' a)) ^ 2 *
                  (Complex.normSq (rTilde a) / Complex.normSq (αTilde a)) *
                  (((P.p (idx' a) + P.q (idx' a) - P.q 0) * P.p lastN * P.q lastN -
                    (P.p lastN + P.q lastN - P.q 0) * P.p (idx' a) * P.q (idx' a)) /
                  (P.q (idx' a) * (P.p lastN - P.p (idx' a)) *
                    (P.q lastN - P.p (idx' a)) * (P.q (idx' a) - P.q 0))) *
                  ∏ c ∈ Finset.univ.erase a,
                    (P.p (idx' a) - P.q (idx' c)) / (P.p (idx' a) - P.p (idx' c)) := by ring
            _ = 0 := hd_a
        rcases div_eq_zero_iff.mp hnr_div with hnr | hnα
        · exact Complex.normSq_eq_zero.mp hnr
        · exact absurd (Complex.normSq_eq_zero.mp hnα) (hαTilde_ne a)
      -- Deduce `r (idx' a) = 0` for all `a : Fin m'`, then `r lastN = 0`
      have hr_idx' (a : Fin m') : r (idx' a) = 0 := by
        have h := hrTilde_zero a
        dsimp only [rTilde] at h
        have ha_ne_last : idx' a ≠ lastN := by
          intro h'
          have hv := congr_arg Fin.val h'
          have ha := a.isLt
          simp [idx', lastN] at hv
          omega
        have hnum_ne : ((P.q (idx' a) - P.q lastN : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hP.q_injective.ne ha_ne_last))
        have hden_ne : (P.q (idx' a) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos (hidx'_ne0 a)))
        exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hnum_ne hden_ne)
      have hr_last : r lastN = 0 := by
        have hq_last_ne : (P.q lastN : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos hlastN_ne0))
        rw [Fin.sum_univ_castSucc] at hsum_q
        have hlast_eq : idx (Fin.last m') = lastN := Fin.ext rfl
        have hcast_eq (b : Fin m') : idx b.castSucc = idx' b := Fin.ext rfl
        simp_rw [hlast_eq, hcast_eq, hr_idx', zero_div, Finset.sum_const_zero, zero_add] at hsum_q
        exact (div_eq_zero_iff.mp hsum_q).resolve_right hq_last_ne
      apply hr_ne
      ext j
      by_cases hj0 : j = 0
      · subst hj0; exact hr0
      · by_cases hjl : j = lastN
        · subst hjl; exact hr_last
        · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
          have hj_lt : j.1 < m' + 1 :=
            Nat.lt_of_le_of_ne (by omega) fun h ↦
              hjl (Fin.ext (by dsimp only [lastN]; exact h))
          have hj_eq : j = idx' ⟨j.1 - 1, by omega⟩ := by ext; simp [idx']; omega
          rw [hj_eq]; exact hr_idx' _

/-- Proposition 2.2 on the real axis: `f(x, t) = |F(x, t)| \ne 0` for all `x, t \in \mathbb{R}`
under `(2.4)`. -/
theorem tauF_ne_zero {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    tauF P x t ≠ 0 := by
  rw [← tauFComplex_ofReal]
  exact tauFComplex_ne_zero_of_im_nonneg hP (by simp) t

end

end

end Papers.arxiv_2302_05108
