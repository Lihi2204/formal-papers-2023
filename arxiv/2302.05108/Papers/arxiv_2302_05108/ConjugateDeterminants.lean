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

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.LinearAlgebra.Determinant.CauchyInverse
public import Papers.arxiv_2302_05108.TauFunctions

/-!
# Conjugate Tau-Function Determinants (Lemma 2.2)

Defines the conjugate tau-matrices `\bar F` and `\bar G` `(2.10)` and establishes Lemma 2.2
(`(2.11)`–`(2.12)`) relating `|\bar F|` and `|\bar G|` to `|F|^*` and `|G|^*` via Cauchy matrix
inversion `(C.1)`–`(C.6)`.

## Main declarations

- `Papers.arxiv_2302_05108.conjMatrixF`, `conjMatrixG`: conjugate tau-matrices `(2.10)`.
- `Papers.arxiv_2302_05108.det_conjMatrixF_eq`: determinantal identity `(2.11)` for `|\bar F|`.
- `Papers.arxiv_2302_05108.det_conjMatrixG_eq`: determinantal identity `(2.12)` for `|\bar G|`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v2`):
  Lemma 2.2 (`(2.10)`–`(2.12)`) and Appendix C (`(C.1)`–`(C.6)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex

public section

noncomputable section

/-! ### Conjugate tau-matrices `(2.10)` -/

/-- Conjugate tau-function matrix `\bar F` with entries
`\bar f_{jk} = e^{-2 \phi_j} \zeta_j \delta_{jk} + 1 / (p_j - q_k)` `(2.10)`. -/
@[expose] def conjMatrixF {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    (if j = k then Complex.exp (-2 * (phiParam P j : ℂ)) * zetaEntry P j x t else 0) +
      1 / ((P.p j - P.q k : ℝ) : ℂ)

theorem conjMatrixF_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    conjMatrixF P x t =
      Matrix.of fun j k ↦
        (if j = k then Complex.exp (-2 * (phiParam P j : ℂ)) * zetaEntry P j x t else 0) +
          1 / ((P.p j - P.q k : ℝ) : ℂ) := rfl

/-- Reduced conjugate tau-function matrix `\bar G` indexed by `{2, ..., N}` (`j' = j + 1` in
0-based indexing) with entries `\bar g_{jk} = (q_j / p_j) \zeta_j \delta_{jk} + 1 / (p_j - q_k)`
`(2.10)`. -/
@[expose] def conjMatrixG {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
  Matrix.of fun j k ↦
    let j' : Fin N := ⟨j.1 + 1, by omega⟩
    let k' : Fin N := ⟨k.1 + 1, by omega⟩
    (if j = k then ((P.q j' : ℂ) / (P.p j' : ℂ)) * zetaEntry P j' x t else 0) +
      1 / ((P.p j' - P.q k' : ℝ) : ℂ)

theorem conjMatrixG_def {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    conjMatrixG P x t =
      Matrix.of fun j k ↦
        let j' : Fin N := ⟨j.1 + 1, by omega⟩
        let k' : Fin N := ⟨k.1 + 1, by omega⟩
        (if j = k then ((P.q j' : ℂ) / (P.p j' : ℂ)) * zetaEntry P j' x t else 0) +
          1 / ((P.p j' - P.q k' : ℝ) : ℂ) := rfl

/-! ### Private Cauchy-inverse and exponential helpers for Appendix C -/

private theorem prod_erase_sub_flip {N : ℕ} (a : Fin N → ℂ) (b : ℂ) (k : Fin N) :
    (∏ l ∈ Finset.univ.erase k, (a l - b)) =
      (-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase k, (b - a l) := by
  have heq : (∏ l ∈ Finset.univ.erase k, (a l - b)) =
      ∏ l ∈ Finset.univ.erase k, (-1 : ℂ) * (b - a l) :=
    Finset.prod_congr rfl fun l _ ↦ by ring
  rw [heq, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

private theorem phaseTheta_ofReal {N : ℕ} (P : NPhaseParams N) (j : Fin N) (x t : ℝ) :
    phaseTheta P j x t =
      (((P.p j - P.q j) * (x - (P.p j + P.q j) * t - P.x0 j) : ℝ) : ℂ) := by
  simp only [phaseTheta_def]
  push_cast
  ring

private theorem star_zetaEntry_mul_zetaEntry {N : ℕ} [NeZero N] (P : NPhaseParams N)
    (j : Fin N) (x t : ℝ) :
    star (zetaEntry P j x t) * zetaEntry P j x t =
      Complex.exp (2 * (deltaParam P j : ℂ)) / ((P.p j - P.q j : ℝ) : ℂ) ^ 2 := by
  have hθ : star (phaseTheta P j x t) = phaseTheta P j x t := by
    rw [phaseTheta_ofReal, Complex.star_def, Complex.conj_ofReal]
  have hstar : star (zetaEntry P j x t) =
      Complex.exp (Complex.I * phaseTheta P j x t + (deltaParam P j : ℂ)) /
        ((P.p j - P.q j : ℝ) : ℂ) := by
    rw [Complex.star_def]
    simp only [zetaEntry_def, map_div₀, map_add, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.star_def, hθ, ← Complex.exp_conj]
    ring_nf
  rw [hstar, zetaEntry_def, div_mul_div_comm, ← Complex.exp_add, ← sq]
  congr 2
  ring

private theorem exp_two_delta_sub_phi {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (j : Fin N) :
    Complex.exp (2 * ((deltaParam P j : ℂ) - (phiParam P j : ℂ))) =
      ∏ l ∈ Finset.univ.erase j,
        ((((P.p j - P.p l : ℝ) : ℂ) * ((P.q j - P.q l : ℝ) : ℂ)) /
          (((P.p j - P.q l : ℝ) : ℂ) * ((P.q j - P.p l : ℝ) : ℂ))) := by
  have harg : 2 * ((deltaParam P j : ℂ) - (phiParam P j : ℂ)) =
      ((∑ l ∈ Finset.univ.erase j, phaseShiftA P j l : ℝ) : ℂ) := by
    simp only [deltaParam]
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hne : j ≠ l := (Finset.ne_of_mem_erase hl).symm
  rw [exp_phaseShiftA hP j l, phaseShiftExp_def]
  simp only [hne, ↓reduceIte]
  push_cast
  ring

private theorem sum_invCauchySubMatrix_col {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (k : Fin N) :
    ∑ j : Fin N,
      Matrix.invCauchySubMatrix (fun i : Fin N ↦ (P.p i : ℂ)) (fun i : Fin N ↦ (P.q i : ℂ)) j k =
      (∏ l : Fin N, ((P.p k - P.q l : ℝ) : ℂ)) /
        (∏ l ∈ Finset.univ.erase k, ((P.p k - P.p l : ℝ) : ℂ)) := by
  let pC : Fin N → ℂ := fun i ↦ (P.p i : ℂ)
  let qC : Fin N → ℂ := fun i ↦ (P.q i : ℂ)
  have hq_inj : Function.Injective qC := Complex.ofReal_injective.comp hP.q_injective
  have hlag := Lagrange.sum_prod_sub_div_eq_one (Nat.pos_of_ne_zero (NeZero.ne N)) hq_inj pC k
  have hterm (j : Fin N) :
      Matrix.invCauchySubMatrix pC qC j k =
        ((∏ l : Fin N, ((P.p k - P.q l : ℝ) : ℂ)) /
          (∏ l ∈ Finset.univ.erase k, ((P.p k - P.p l : ℝ) : ℂ))) *
        ((∏ l ∈ Finset.univ.erase k, (qC j - pC l)) /
          (∏ l ∈ Finset.univ.erase j, (qC j - qC l))) := by
    rw [Matrix.invCauchySubMatrix_apply]
    have hne : pC k - qC j ≠ 0 := by
      dsimp only [pC, qC]
      exact_mod_cast hP.p_sub_q_ne_zero k j
    have hprod_split :
        (∏ l : Fin N, (pC l - qC j)) = (pC k - qC j) * ∏ l ∈ Finset.univ.erase k, (pC l - qC j) :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ pC l - qC j) (Finset.mem_univ k)).symm
    have hsign_num :
        (∏ l ∈ Finset.univ.erase k, (pC l - qC j)) =
          (-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase k, (qC j - pC l) :=
      prod_erase_sub_flip pC (qC j) k
    have hsign_den :
        (∏ l ∈ Finset.univ.erase j, (qC l - qC j)) =
          (-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase j, (qC j - qC l) :=
      prod_erase_sub_flip qC (qC j) j
    have hsign_ne : ((-1 : ℂ) ^ (N - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hp_cast : (∏ l : Fin N, (pC k - qC l)) = ∏ l : Fin N, ((P.p k - P.q l : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun l _ ↦ by simp [pC, qC]
    have hpp_cast : (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) =
        ∏ l ∈ Finset.univ.erase k, ((P.p k - P.p l : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun l _ ↦ by simp [pC]
    rw [hprod_split, hsign_num, hsign_den, hp_cast, hpp_cast]
    field_simp [hne, hsign_ne]
  calc
    (∑ j : Fin N, Matrix.invCauchySubMatrix pC qC j k)
      = ∑ j : Fin N,
          ((∏ l : Fin N, ((P.p k - P.q l : ℝ) : ℂ)) /
            (∏ l ∈ Finset.univ.erase k, ((P.p k - P.p l : ℝ) : ℂ))) *
          ((∏ l ∈ Finset.univ.erase k, (qC j - pC l)) /
            (∏ l ∈ Finset.univ.erase j, (qC j - qC l))) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ((∏ l : Fin N, ((P.p k - P.q l : ℝ) : ℂ)) /
          (∏ l ∈ Finset.univ.erase k, ((P.p k - P.p l : ℝ) : ℂ))) *
        ∑ j : Fin N,
          (∏ l ∈ Finset.univ.erase k, (qC j - pC l)) /
            (∏ l ∈ Finset.univ.erase j, (qC j - qC l)) :=
        (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [hlag, mul_one]

private theorem cauchySubMatrix_det_mul_factors {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) :
    (Matrix.cauchySubMatrix (fun i : Fin N ↦ (P.p i : ℂ)) (fun i : Fin N ↦ (P.q i : ℂ))).det *
      (∏ j : Fin N, (((P.p j - P.q j : ℝ) : ℂ) *
        Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) = 1 := by
  let pC : Fin N → ℂ := fun i ↦ (P.p i : ℂ)
  let qC : Fin N → ℂ := fun i ↦ (P.q i : ℂ)
  have hpq_ne : ∀ i j : Fin N, pC i - qC j ≠ 0 := fun i j ↦ by
    dsimp only [pC, qC]
    exact_mod_cast hP.p_sub_q_ne_zero i j
  rw [Matrix.det_cauchySubMatrix hpq_ne]
  have hden_split :
      (∏ i : Fin N, ∏ j : Fin N, (pC i - qC j)) =
        (∏ i : Fin N, (pC i - qC i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (pC i - qC j) * (pC j - qC i)) := by
    have h1 : (∏ i : Fin N, ∏ j : Fin N, (pC i - qC j)) =
        (∏ i : Fin N, (pC i - qC i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, (pC i - qC j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Finset.mul_prod_erase Finset.univ (fun j ↦ pC i - qC j) (Finset.mem_univ i)).symm
    rw [h1]
    congr 1
    have herase : ∀ i : Fin N,
        (∏ j ∈ Finset.univ.erase i, (pC i - qC j)) =
          (∏ j ∈ Finset.Iio i, (pC i - qC j)) * (∏ j ∈ Finset.Ioi i, (pC i - qC j)) := by
      intro i
      have hunion : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
      rw [hunion, Finset.prod_union hdisj]
    simp_rw [herase, Finset.prod_mul_distrib]
    have hswap :
        (∏ i : Fin N, ∏ j ∈ Finset.Iio i, (pC i - qC j)) =
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (pC j - qC i) := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        rcases x₁ with ⟨a₁, b₁⟩
        rcases x₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hy
        exact ⟨⟨y.2, y.1⟩, by simp [hy], rfl⟩
      · intro x _; rfl
    rw [hswap]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ mul_comm _ _
  have hexp_split :
      (∏ j : Fin N, Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ))) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((phaseShiftExp P i j : ℂ))⁻¹ := by
    have hsum :
        (∑ j : Fin N, ((phiParam P j : ℂ) - (deltaParam P j : ℂ))) =
          ((-(1 / 2 : ℝ) * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, phaseShiftA P j k : ℝ) : ℂ) := by
      simp only [deltaParam]
      push_cast
      simp only [sub_add_cancel_left, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    have hdouble :
        (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, phaseShiftA P j k) =
          2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, phaseShiftA P i j := by
      have herase : ∀ j : Fin N,
          (∑ k ∈ Finset.univ.erase j, phaseShiftA P j k) =
            (∑ k ∈ Finset.Iio j, phaseShiftA P j k) + (∑ k ∈ Finset.Ioi j, phaseShiftA P j k) := by
        intro j
        have hunion : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_Ioi]
          exact ne_iff_lt_or_gt
        have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 ↦
            lt_asymm (Finset.mem_Iio.mp hk1) (Finset.mem_Ioi.mp hk2)
        rw [hunion, Finset.sum_union hdisj]
      simp_rw [herase, Finset.sum_add_distrib]
      have hswap :
          (∑ j : Fin N, ∑ k ∈ Finset.Iio j, phaseShiftA P j k) =
            ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, phaseShiftA P i j := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
            true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ h
          rcases x₁ with ⟨a₁, b₁⟩
          rcases x₂ with ⟨a₂, b₂⟩
          simp only [Sigma.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
        · intro y hy
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hy
          exact ⟨⟨y.2, y.1⟩, by simp [hy], rfl⟩
        · intro x _; exact phaseShiftA_symm P x.1 x.2
      rw [hswap, two_mul]
    rw [← Complex.exp_sum, hsum, hdouble]
    have hneg :
        ((-(1 / 2 : ℝ) * (2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, phaseShiftA P i j) : ℝ) : ℂ) =
          -((∑ i : Fin N, ∑ j ∈ Finset.Ioi i, phaseShiftA P i j : ℝ) : ℂ) := by
      push_cast; ring
    rw [hneg, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_sum, Complex.ofReal_prod,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_sum, Complex.ofReal_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [exp_phaseShiftA hP i j]
  have hprod_split :
      (∏ j : Fin N, (((P.p j - P.q j : ℝ) : ℂ) *
        Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) =
      (∏ j : Fin N, (pC j - qC j)) *
        (∏ j : Fin N, Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ))) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by simp [pC, qC]
  rw [hden_split, hprod_split, hexp_split]
  have hp_diag_ne : (∏ j : Fin N, (pC j - qC j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpq_ne j j
  have hpq_pair_ne : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (pC i - qC j) * (pC j - qC i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (hpq_ne i j) (hpq_ne j i)
  have hnum_match :
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (pC j - pC i) * (qC i - qC j)) =
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (pC i - qC j) * (pC j - qC i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (phaseShiftExp P i j : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    rw [phaseShiftExp_def]
    simp only [hij, ↓reduceIte, pC, qC]
    push_cast
    have h1 : ((P.p i : ℂ) - (P.q j : ℂ)) ≠ 0 := hpq_ne i j
    have h2 : ((P.p j : ℂ) - (P.q i : ℂ)) ≠ 0 := hpq_ne j i
    have h3 : ((P.q i : ℂ) - (P.p j : ℂ)) ≠ 0 := by
      intro h; apply h2; linear_combination -h
    field_simp [h1, h2, h3]
    ring
  have hshift_ne : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (phaseShiftExp P i j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.phaseShiftExp_pos i j))
  rw [hnum_match]
  have hinv_eq :
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((phaseShiftExp P i j : ℂ))⁻¹) =
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (phaseShiftExp P i j : ℂ))⁻¹ := by
    simp_rw [Finset.prod_inv_distrib]
  rw [hinv_eq]
  field_simp [hp_diag_ne, hpq_pair_ne, hshift_ne]

/-! ### Lemma 2.2 (`(2.11)`–`(2.12)`) -/

/-- Determinantal identity `(2.11)` for `|\bar F|`:
`|\bar F| = \exp\left[-\sum_{j=1}^N ({\rm i}\theta_j + \phi_j)\right] |F|^*`. -/
theorem det_conjMatrixF_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    (conjMatrixF P x t).det =
      Complex.exp (-∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) *
        star (matrixF P x t).det := by
  let pC : Fin N → ℂ := fun i ↦ (P.p i : ℂ)
  let qC : Fin N → ℂ := fun i ↦ (P.q i : ℂ)
  let C := Matrix.cauchySubMatrix pC qC
  let Cinv := Matrix.invCauchySubMatrix pC qC
  have hp_inj : Function.Injective pC := Complex.ofReal_injective.comp hP.p_injective
  have hq_inj : Function.Injective qC := Complex.ofReal_injective.comp hP.q_injective
  have hpq_ne : ∀ i j : Fin N, pC i - qC j ≠ 0 := fun i j ↦ by
    dsimp only [pC, qC]
    exact_mod_cast hP.p_sub_q_ne_zero i j
  have hCCinv : C * Cinv = 1 :=
    Matrix.cauchySubMatrix_mul_invCauchySubMatrix hp_inj hq_inj hpq_ne
  let r : Fin N → ℂ := fun j ↦
    Complex.exp (-2 * (phiParam P j : ℂ)) * zetaEntry P j x t * (pC j - qC j) *
      (∏ l ∈ Finset.univ.erase j, (pC j - qC l) / (pC j - pC l))
  let c : Fin N → ℂ := fun k ↦
    (pC k - qC k)⁻¹ * (∏ l ∈ Finset.univ.erase k, (pC k - pC l) / (pC k - qC l))
  have hmat :
      Matrix.diagonal r * ((matrixF P x t).map (starRingEnd ℂ) * Cinv) * Matrix.diagonal c =
        (conjMatrixF P x t)ᵀ := by
    ext j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    have hFC : ((matrixF P x t).map (starRingEnd ℂ) * Cinv) j k =
        star (zetaEntry P j x t) * Cinv j k + (if j = k then 1 else 0) := by
      rw [Matrix.mul_apply]
      have hrow : ∀ l : Fin N,
          ((matrixF P x t).map (starRingEnd ℂ)) j l =
            (if j = l then star (zetaEntry P j x t) else 0) + C j l := by
        intro l
        simp only [matrixF_def, C, Matrix.map_apply, Matrix.of_apply, Matrix.cauchySubMatrix_apply,
          pC, qC, one_div]
        by_cases hjl : j = l
        · subst hjl; simp [map_add]
        · simp [hjl]
      simp_rw [hrow, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ l : Fin N, (if j = l then star (zetaEntry P j x t) else 0) * Cinv l k =
          star (zetaEntry P j x t) * Cinv j k := by
        simp [ite_mul]
      have h2 : ∑ l : Fin N, C j l * Cinv l k = if j = k then 1 else 0 := by
        have := congr_fun (congr_fun hCCinv j) k
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      rw [h1, h2]
    rw [hFC, mul_add, add_mul]
    have hdiag : r j * (if j = k then (1 : ℂ) else 0) * c k =
        if j = k then Complex.exp (-2 * (phiParam P j : ℂ)) * zetaEntry P j x t else 0 := by
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, mul_one, r, c]
        have hpj_ne : pC j - qC j ≠ 0 := hpq_ne j j
        have hprod_ne : (∏ l ∈ Finset.univ.erase j, (pC j - qC l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne j l
        have hpp_ne : (∏ l ∈ Finset.univ.erase j, (pC j - pC l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
        rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
        field_simp [hpj_ne, hprod_ne, hpp_ne]
      · simp [hjk]
    have hoff : r j * (star (zetaEntry P j x t) * Cinv j k) * c k = 1 / (pC k - qC j) := by
      simp only [r, c, Cinv, Matrix.invCauchySubMatrix_apply]
      have hzz : zetaEntry P j x t * star (zetaEntry P j x t) =
          Complex.exp (2 * (deltaParam P j : ℂ)) / (pC j - qC j) ^ 2 := by
        rw [mul_comm, star_zetaEntry_mul_zetaEntry]
        simp [pC, qC]
      have hexp_split :
          Complex.exp (-2 * (phiParam P j : ℂ)) * Complex.exp (2 * (deltaParam P j : ℂ)) =
            ∏ l ∈ Finset.univ.erase j,
              ((pC j - pC l) * (qC j - qC l)) / ((pC j - qC l) * (qC j - pC l)) := by
        rw [← Complex.exp_add]
        have heq : -2 * (phiParam P j : ℂ) + 2 * (deltaParam P j : ℂ) =
            2 * ((deltaParam P j : ℂ) - (phiParam P j : ℂ)) := by ring
        rw [heq, exp_two_delta_sub_phi hP j]
        refine Finset.prod_congr rfl fun l _ ↦ by simp [pC, qC]
      have hnum_k :
          (∏ l : Fin N, (pC k - qC l)) =
            (pC k - qC k) * ∏ l ∈ Finset.univ.erase k, (pC k - qC l) :=
        (Finset.mul_prod_erase Finset.univ (fun l ↦ pC k - qC l) (Finset.mem_univ k)).symm
      have hnum_j :
          (∏ l : Fin N, (pC l - qC j)) =
            (pC j - qC j) * ((-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase j, (qC j - pC l)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ pC l - qC j) (Finset.mem_univ j)]
        congr 1
        have heq : (∏ l ∈ Finset.univ.erase j, (pC l - qC j)) =
            ∏ l ∈ Finset.univ.erase j, (-1 : ℂ) * (qC j - pC l) :=
          Finset.prod_congr rfl fun l _ ↦ by ring
        rw [heq, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have hden_j :
          (∏ l ∈ Finset.univ.erase j, (qC l - qC j)) =
            (-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase j, (qC j - qC l) :=
        prod_erase_sub_flip qC (qC j) j
      have h1 : (pC j - qC j) ≠ 0 := hpq_ne j j
      have h2 : (pC k - qC j) ≠ 0 := hpq_ne k j
      have h3 : ((-1 : ℂ) ^ (N - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h4 : (∏ l ∈ Finset.univ.erase j, (pC j - qC l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne j l
      have h5 : (∏ l ∈ Finset.univ.erase j, (qC j - pC l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ by
          intro h; apply hpq_ne l j; linear_combination -h
      have h6 : (∏ l ∈ Finset.univ.erase j, (qC j - qC l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr (hq_inj.ne (Finset.ne_of_mem_erase hl).symm)
      have h7 : (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
      have h8 : (∏ l ∈ Finset.univ.erase j, (pC j - pC l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
      have hrearr :
          r j * (star (zetaEntry P j x t) *
            (((∏ l : Fin N, (pC k - qC l)) * (∏ l : Fin N, (pC l - qC j))) /
              ((pC k - qC j) * (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) *
                (∏ l ∈ Finset.univ.erase j, (qC l - qC j))))) * c k =
          (Complex.exp (-2 * (phiParam P j : ℂ)) * Complex.exp (2 * (deltaParam P j : ℂ))) *
            (pC j - qC j) * ((pC j - qC j) ^ 2)⁻¹ *
            (∏ l ∈ Finset.univ.erase j, (pC j - qC l) / (pC j - pC l)) *
            (((∏ l : Fin N, (pC k - qC l)) * (∏ l : Fin N, (pC l - qC j))) /
              ((pC k - qC j) * (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) *
                (∏ l ∈ Finset.univ.erase j, (qC l - qC j)))) *
            ((pC k - qC k)⁻¹ *
              (∏ l ∈ Finset.univ.erase k, (pC k - pC l) / (pC k - qC l))) := by
        simp only [r, c]
        calc
          _ = (zetaEntry P j x t * star (zetaEntry P j x t)) *
              (Complex.exp (-2 * (phiParam P j : ℂ)) * (pC j - qC j) *
                (∏ l ∈ Finset.univ.erase j, (pC j - qC l) / (pC j - pC l)) *
                (((∏ l : Fin N, (pC k - qC l)) * (∏ l : Fin N, (pC l - qC j))) /
                  ((pC k - qC j) * (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) *
                    (∏ l ∈ Finset.univ.erase j, (qC l - qC j)))) *
                ((pC k - qC k)⁻¹ *
                  (∏ l ∈ Finset.univ.erase k, (pC k - pC l) / (pC k - qC l)))) := by ring
          _ = _ := by rw [hzz, div_eq_mul_inv]; ring
      rw [hrearr, hexp_split, hnum_j, hnum_k, hden_j]
      simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
      field_simp [h1, h2, h3, h4, h5, h6, h7, h8]
      exact div_self (mul_ne_zero (hpq_ne k k) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne k l))
    rw [hoff, hdiag, add_comm, conjMatrixF]
    by_cases hjk : j = k
    · subst hjk; simp [pC, qC]
    · simp [hjk, Ne.symm hjk, pC, qC]
  have hdet_mat := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_transpose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det (starRingEnd ℂ) (matrixF P x t)] at hdet_mat
  have hrc_prod :
      (∏ j : Fin N, r j) * (∏ k : Fin N, c k) =
        Complex.exp (-∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) /
          (∏ j : Fin N, ((pC j - qC j) *
            Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) := by
    rw [← Finset.prod_mul_distrib]
    have hterm (j : Fin N) :
        r j * c j =
          (Complex.exp (-(Complex.I * phaseTheta P j x t + (phiParam P j : ℂ)))) /
            ((pC j - qC j) * Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ))) := by
      simp only [r, c, zetaEntry_def, pC, qC]
      have hpj_ne : ((P.p j : ℂ) - (P.q j : ℂ)) ≠ 0 := hpq_ne j j
      have hprod_ne : (∏ l ∈ Finset.univ.erase j, ((P.p j : ℂ) - (P.q l : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne j l
      have hpp_ne : (∏ l ∈ Finset.univ.erase j, ((P.p j : ℂ) - (P.p l : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hexp :
          Complex.exp (-(2 * (phiParam P j : ℂ))) *
              Complex.exp (-(Complex.I * phaseTheta P j x t) + (deltaParam P j : ℂ)) *
              Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)) =
            Complex.exp (-(Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      have hexp_ne : Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      push_cast
      field_simp [hpj_ne, hprod_ne, hpp_ne, hexp_ne]
      exact hexp
    simp_rw [hterm, Finset.prod_div_distrib, ← Complex.exp_sum, Finset.sum_neg_distrib]
  have hC_det_ne : C.det ≠ 0 := Matrix.det_cauchySubMatrix_ne_zero hpq_ne hp_inj hq_inj
  have hCinv_det : C.det * Cinv.det = 1 := by
    rw [← Matrix.det_mul, hCCinv, Matrix.det_one]
  have hCauchy :
      C.det * (∏ j : Fin N, ((pC j - qC j) *
        Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) = 1 := by
    simpa [C, pC, qC] using cauchySubMatrix_det_mul_factors hP
  have hdet_mat' :
      ((∏ j : Fin N, r j) * (∏ k : Fin N, c k)) *
        (star (matrixF P x t).det * Cinv.det) = (conjMatrixF P x t).det := by
    rw [← Complex.star_def] at hdet_mat
    linear_combination hdet_mat
  rw [hrc_prod] at hdet_mat'
  have hfac_ne : (∏ j : Fin N, ((pC j - qC j) *
      Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hCauchy; exact zero_ne_one hCauchy
  have hdet_C :
      (conjMatrixF P x t).det * C.det =
        Complex.exp (-∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) /
          (∏ j : Fin N, ((pC j - qC j) *
            Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) *
          star (matrixF P x t).det := by
    calc
      (conjMatrixF P x t).det * C.det
        = (Complex.exp (-∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) /
            (∏ j : Fin N, ((pC j - qC j) *
              Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) *
            (star (matrixF P x t).det * Cinv.det)) * C.det := by rw [← hdet_mat']
      _ = Complex.exp (-∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) /
            (∏ j : Fin N, ((pC j - qC j) *
              Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) *
            star (matrixF P x t).det * (C.det * Cinv.det) := by ring
      _ = _ := by rw [hCinv_det, mul_one]
  calc
    (conjMatrixF P x t).det
      = ((conjMatrixF P x t).det * C.det) * C.det⁻¹ := by field_simp [hC_det_ne]
    _ = Complex.exp (-∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) *
          star (matrixF P x t).det *
          (C.det * (∏ j : Fin N, ((pC j - qC j) *
            Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))))⁻¹ := by
        rw [hdet_C]
        field_simp [hC_det_ne, hfac_ne]
    _ = Complex.exp (-∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) *
          star (matrixF P x t).det := by
        rw [hCauchy]; simp

/-- Determinantal identity `(2.12)` for `|\bar G|`:
`|\bar G| = \exp\left[-{\rm i}\sum_{j=2}^N \theta_j - {1\over 2}\sum_{k=2}^N A_{1k}\right] |G|^*`.
-/
theorem det_conjMatrixG_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    (conjMatrixG P x t).det =
      Complex.exp
          (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
            (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) *
        star (matrixG P x t).det := by
  let pC : Fin N → ℂ := fun i ↦ (P.p i : ℂ)
  let qC : Fin N → ℂ := fun i ↦ (P.q i : ℂ)
  let C := Matrix.cauchySubMatrix pC qC
  let Cinv := Matrix.invCauchySubMatrix pC qC
  have hp_inj : Function.Injective pC := Complex.ofReal_injective.comp hP.p_injective
  have hq_inj : Function.Injective qC := Complex.ofReal_injective.comp hP.q_injective
  have hpq_ne : ∀ i j : Fin N, pC i - qC j ≠ 0 := fun i j ↦ by
    dsimp only [pC, qC]
    exact_mod_cast hP.p_sub_q_ne_zero i j
  have hCCinv : C * Cinv = 1 :=
    Matrix.cauchySubMatrix_mul_invCauchySubMatrix hp_inj hq_inj hpq_ne
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (by omega : (N - 1) + 1 = N)
  have he0 : e 0 = 0 := Fin.ext rfl
  have he_succ : ∀ j : Fin (N - 1), e j.succ = ⟨j.1 + 1, by omega⟩ := fun _ ↦ Fin.ext rfl
  let rG : Fin N → ℂ := fun j ↦
    if j = 0 then 1
    else Complex.exp (-2 * (phiParam P j : ℂ)) * zetaEntry P j x t * (pC j - qC j) *
      (∏ l ∈ Finset.univ.erase j, (pC j - qC l) / (pC j - pC l))
  let c : Fin N → ℂ := fun k ↦
    (pC k - qC k)⁻¹ * (∏ l ∈ Finset.univ.erase k, (pC k - pC l) / (pC k - qC l))
  let D0 : Matrix (Fin N) (Fin N) ℂ := (matrixF P x t)ᵀ.updateRow 0 (fun _ ↦ 1)
  have hmatG :
      Matrix.diagonal rG * ((matrixG P x t).map (starRingEnd ℂ) * Cinv) * Matrix.diagonal c =
        D0 := by
    ext j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hj0 : j = 0
    · subst hj0
      have hG0 : ((matrixG P x t).map (starRingEnd ℂ) * Cinv) 0 k = ∑ l : Fin N, Cinv l k := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [matrixG_def]
      have hnum_k :
          (∏ l : Fin N, (pC k - qC l)) =
            (pC k - qC k) * ∏ l ∈ Finset.univ.erase k, (pC k - qC l) :=
        (Finset.mul_prod_erase Finset.univ (fun l ↦ pC k - qC l) (Finset.mem_univ k)).symm
      have hp_k_ne : pC k - qC k ≠ 0 := hpq_ne k k
      have hprod_kq_ne : (∏ l ∈ Finset.univ.erase k, (pC k - qC l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne k l
      have hprod_kp_ne : (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
      rw [hG0]
      have hsum_eq : ∑ l : Fin N, Cinv l k =
          (∏ l : Fin N, (pC k - qC l)) / (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) := by
        simpa [Cinv, pC, qC] using sum_invCauchySubMatrix_col hP k
      rw [hsum_eq, hnum_k]
      simp only [rG, c, ↓reduceIte, one_mul, Finset.prod_div_distrib, D0, Matrix.updateRow_self]
      field_simp [hp_k_ne, hprod_kq_ne, hprod_kp_ne]
    · have hGC : ((matrixG P x t).map (starRingEnd ℂ) * Cinv) j k =
          star (zetaEntry P j x t) * Cinv j k + (if j = k then 1 else 0) := by
        rw [Matrix.mul_apply]
        have hrow : ∀ l : Fin N,
            ((matrixG P x t).map (starRingEnd ℂ)) j l =
              (if j = l then star (zetaEntry P j x t) else 0) + C j l := by
          intro l
          simp only [matrixG_def, matrixF_def, C, Matrix.map_apply,
            Matrix.cauchySubMatrix_apply, pC, qC, one_div]
          by_cases hjl : j = l
          · subst hjl; simp [hj0]
          · simp [hj0, hjl]
        simp_rw [hrow, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ l : Fin N, (if j = l then star (zetaEntry P j x t) else 0) * Cinv l k =
            star (zetaEntry P j x t) * Cinv j k := by simp [ite_mul]
        have h2 : ∑ l : Fin N, C j l * Cinv l k = if j = k then 1 else 0 := by
          have := congr_fun (congr_fun hCCinv j) k
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        rw [h1, h2]
      rw [hGC, mul_add, add_mul]
      have hdiag : rG j * (if j = k then (1 : ℂ) else 0) * c k =
          if j = k then Complex.exp (-2 * (phiParam P j : ℂ)) * zetaEntry P j x t else 0 := by
        by_cases hjk : j = k
        · subst hjk
          simp only [rG, c, hj0, ↓reduceIte, mul_one]
          have hpj_ne : pC j - qC j ≠ 0 := hpq_ne j j
          have hprod_ne : (∏ l ∈ Finset.univ.erase j, (pC j - qC l)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne j l
          have hpp_ne : (∏ l ∈ Finset.univ.erase j, (pC j - pC l)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun l hl ↦
              sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
          rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
          field_simp [hpj_ne, hprod_ne, hpp_ne]
        · simp [hjk]
      have hoff : rG j * (star (zetaEntry P j x t) * Cinv j k) * c k = 1 / (pC k - qC j) := by
        simp only [rG, c, hj0, ↓reduceIte, Cinv, Matrix.invCauchySubMatrix_apply]
        have hzz : zetaEntry P j x t * star (zetaEntry P j x t) =
            Complex.exp (2 * (deltaParam P j : ℂ)) / (pC j - qC j) ^ 2 := by
          rw [mul_comm, star_zetaEntry_mul_zetaEntry]
          simp [pC, qC]
        have hexp_split :
            Complex.exp (-2 * (phiParam P j : ℂ)) * Complex.exp (2 * (deltaParam P j : ℂ)) =
              ∏ l ∈ Finset.univ.erase j,
                ((pC j - pC l) * (qC j - qC l)) / ((pC j - qC l) * (qC j - pC l)) := by
          rw [← Complex.exp_add]
          have heq : -2 * (phiParam P j : ℂ) + 2 * (deltaParam P j : ℂ) =
              2 * ((deltaParam P j : ℂ) - (phiParam P j : ℂ)) := by ring
          rw [heq, exp_two_delta_sub_phi hP j]
          refine Finset.prod_congr rfl fun l _ ↦ by simp [pC, qC]
        have hnum_k :
            (∏ l : Fin N, (pC k - qC l)) =
              (pC k - qC k) * ∏ l ∈ Finset.univ.erase k, (pC k - qC l) :=
          (Finset.mul_prod_erase Finset.univ (fun l ↦ pC k - qC l) (Finset.mem_univ k)).symm
        have hnum_j :
            (∏ l : Fin N, (pC l - qC j)) =
              (pC j - qC j) * ((-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase j, (qC j - pC l)) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ pC l - qC j) (Finset.mem_univ j)]
          congr 1
          have heq : (∏ l ∈ Finset.univ.erase j, (pC l - qC j)) =
              ∏ l ∈ Finset.univ.erase j, (-1 : ℂ) * (qC j - pC l) :=
            Finset.prod_congr rfl fun l _ ↦ by ring
          rw [heq, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have hden_j :
            (∏ l ∈ Finset.univ.erase j, (qC l - qC j)) =
              (-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase j, (qC j - qC l) :=
          prod_erase_sub_flip qC (qC j) j
        have h1 : (pC j - qC j) ≠ 0 := hpq_ne j j
        have h2 : (pC k - qC j) ≠ 0 := hpq_ne k j
        have h3 : ((-1 : ℂ) ^ (N - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h4 : (∏ l ∈ Finset.univ.erase j, (pC j - qC l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne j l
        have h5 : (∏ l ∈ Finset.univ.erase j, (qC j - pC l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ ↦ by
            intro h; apply hpq_ne l j; linear_combination -h
        have h6 : (∏ l ∈ Finset.univ.erase j, (qC j - qC l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (hq_inj.ne (Finset.ne_of_mem_erase hl).symm)
        have h7 : (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
        have h8 : (∏ l ∈ Finset.univ.erase j, (pC j - pC l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl ↦
            sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
        have hrearr :
            (Complex.exp (-2 * (phiParam P j : ℂ)) * zetaEntry P j x t * (pC j - qC j) *
              (∏ l ∈ Finset.univ.erase j, (pC j - qC l) / (pC j - pC l))) *
              (star (zetaEntry P j x t) *
                (((∏ l : Fin N, (pC k - qC l)) * (∏ l : Fin N, (pC l - qC j))) /
                  ((pC k - qC j) * (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) *
                    (∏ l ∈ Finset.univ.erase j, (qC l - qC j))))) *
              ((pC k - qC k)⁻¹ *
                (∏ l ∈ Finset.univ.erase k, (pC k - pC l) / (pC k - qC l))) =
            (Complex.exp (-2 * (phiParam P j : ℂ)) * Complex.exp (2 * (deltaParam P j : ℂ))) *
              (pC j - qC j) * ((pC j - qC j) ^ 2)⁻¹ *
              (∏ l ∈ Finset.univ.erase j, (pC j - qC l) / (pC j - pC l)) *
              (((∏ l : Fin N, (pC k - qC l)) * (∏ l : Fin N, (pC l - qC j))) /
                ((pC k - qC j) * (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) *
                  (∏ l ∈ Finset.univ.erase j, (qC l - qC j)))) *
              ((pC k - qC k)⁻¹ *
                (∏ l ∈ Finset.univ.erase k, (pC k - pC l) / (pC k - qC l))) := by
          calc
            _ = (zetaEntry P j x t * star (zetaEntry P j x t)) *
                (Complex.exp (-2 * (phiParam P j : ℂ)) * (pC j - qC j) *
                  (∏ l ∈ Finset.univ.erase j, (pC j - qC l) / (pC j - pC l)) *
                  (((∏ l : Fin N, (pC k - qC l)) * (∏ l : Fin N, (pC l - qC j))) /
                    ((pC k - qC j) * (∏ l ∈ Finset.univ.erase k, (pC k - pC l)) *
                      (∏ l ∈ Finset.univ.erase j, (qC l - qC j)))) *
                  ((pC k - qC k)⁻¹ *
                    (∏ l ∈ Finset.univ.erase k, (pC k - pC l) / (pC k - qC l)))) := by ring
            _ = _ := by rw [hzz, div_eq_mul_inv]; ring
        rw [hrearr, hexp_split, hnum_j, hnum_k, hden_j]
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
        field_simp [h1, h2, h3, h4, h5, h6, h7, h8]
        exact div_self (mul_ne_zero (hpq_ne k k) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne k l))
      have hphi0 : phiParam P j = 0 := by rw [phiParam_def]; simp [hj0]
      rw [hoff, hdiag, add_comm]
      simp only [D0, Matrix.updateRow_ne hj0, Matrix.transpose_apply, matrixF_def, Matrix.of_apply,
        hphi0, pC, qC]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
  -- Step B: Equation (C.6), relating `D0.det` to `(conjMatrixG P x t).det`
  let L : Matrix (Fin N) (Fin N) ℂ :=
    1 + Matrix.of fun i k : Fin N ↦ if i ≠ 0 ∧ k = 0 then 1 else 0
  let S : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal fun i : Fin N ↦ if i = 0 then 1 else (P.q i : ℂ)
  let D1 : Matrix (Fin N) (Fin N) ℂ := L * (S * D0)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L]
    · simp [L]
    · intro i k hik
      have hik' : i < k := OrderDual.ofDual_lt_ofDual.mp hik
      have hk0 : k ≠ 0 := by intro hk; subst hk; exact Nat.not_lt_zero _ hik'
      simp [L, ne_of_lt hik', hk0]
  have hS_det : S.det = ∏ j : Fin (N - 1), (P.q ⟨j.1 + 1, by omega⟩ : ℂ) := by
    rw [Matrix.det_diagonal, ← e.prod_comp, Fin.prod_univ_succ]
    simp [he0, he_succ]
  have hD1_entry : ∀ i k : Fin N,
      D1 i k = if i = 0 then 1 else (P.q i : ℂ) * matrixF P x t k i + 1 := by
    intro i k
    have hSD : ∀ m : Fin N,
        (S * D0) m k = if m = 0 then 1 else (P.q m : ℂ) * matrixF P x t k m := by
      intro m
      rw [Matrix.diagonal_mul]
      by_cases hm : m = 0
      · subst hm; simp [D0]
      · simp [hm, D0]
    by_cases hi : i = 0
    · subst hi
      simp only [D1]
      change ∑ m : Fin N, L 0 m * (S * D0) m k = 1
      simp only [L, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single 0]
      · simp [hSD]
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · simp only [D1, hi, ↓reduceIte]
      change ∑ m : Fin N, L i m * (S * D0) m k = (P.q i : ℂ) * matrixF P x t k i + 1
      simp only [L, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
        hi, ne_eq, not_false_eq_true, true_and]
      have hsplit : ∑ m : Fin N, ((if i = m then (1 : ℂ) else 0) + (if m = 0 then 1 else 0)) *
          (S * D0) m k =
          (∑ m : Fin N, (if i = m then (1 : ℂ) else 0) * (S * D0) m k) +
            ∑ m : Fin N, (if m = 0 then (1 : ℂ) else 0) * (S * D0) m k := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsplit]
      have h1 : ∑ m : Fin N, (if i = m then (1 : ℂ) else 0) * (S * D0) m k = (S * D0) i k := by
        simp [ite_mul]
      have h2 : ∑ m : Fin N, (if m = 0 then (1 : ℂ) else 0) * (S * D0) m k = (S * D0) 0 k := by
        simp [ite_mul]
      rw [h1, h2, hSD i, hSD 0]
      simp [hi]
  have hD1_det :
      D1.det = (∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) * (conjMatrixG P x t).det := by
    let D1' := Matrix.reindex e.symm e.symm D1
    have hreindex : D1.det = D1'.det := (Matrix.det_reindex_self e.symm D1).symm
    rw [hreindex, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol0_0 : D1' 0 0 = 1 := by simp [D1', he0, hD1_entry]
    have hcol0_succ : ∀ j : Fin (N - 1), D1' j.succ 0 = 0 := by
      intro j
      have hj_ne : (⟨j.1 + 1, by omega⟩ : Fin N) ≠ 0 := by
        intro h; exact Nat.succ_ne_zero j.1 (congr_arg Fin.val h)
      have hq_ne : (P.q ⟨j.1 + 1, by omega⟩ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos hj_ne))
      simp only [D1', Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
      rw [he0, he_succ, hD1_entry]
      simp only [hj_ne, Ne.symm hj_ne, ↓reduceIte, matrixF_def, Matrix.of_apply, hP.p_zero]
      push_cast
      field_simp [hq_ne]
      ring
    simp only [hcol0_0, hcol0_succ, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hsub : D1'.submatrix (Fin.succAbove 0) Fin.succ =
        (conjMatrixG P x t)ᵀ *
          Matrix.diagonal (fun k : Fin (N - 1) ↦ (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) := by
      ext j k
      let j' : Fin N := ⟨j.1 + 1, by omega⟩
      let k' : Fin N := ⟨k.1 + 1, by omega⟩
      have hk_ne : k' ≠ 0 := by intro h; exact Nat.succ_ne_zero k.1 (congr_arg Fin.val h)
      have hp_ne : (P.p k' : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos hk_ne))
      have hpq_jk : (P.p k' : ℂ) - (P.q j' : ℂ) ≠ 0 := by exact_mod_cast hP.p_sub_q_ne_zero k' j'
      have hpq_jj : (P.p j' : ℂ) - (P.q j' : ℂ) ≠ 0 := by exact_mod_cast hP.p_sub_q_ne_zero j' j'
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, D1', Matrix.reindex_apply,
        Equiv.symm_symm, he_succ, hD1_entry, Matrix.mul_diagonal,
        Matrix.transpose_apply, conjMatrixG_def, matrixF_def, Matrix.of_apply]
      change (if j' = 0 then 1
        else (P.q j' : ℂ) * ((if k' = j' then zetaEntry P k' x t else 0) +
          1 / ((P.p k' - P.q j' : ℝ) : ℂ)) + 1) =
        ((if k = j then ((P.q k' : ℂ) / (P.p k' : ℂ)) * zetaEntry P k' x t else 0) +
          1 / ((P.p k' - P.q j' : ℝ) : ℂ)) * (P.p k' : ℂ)
      have hj_ne : j' ≠ 0 := by intro h; exact Nat.succ_ne_zero j.1 (congr_arg Fin.val h)
      have hp_j_ne : (P.p j' : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos hj_ne))
      simp only [hj_ne, ↓reduceIte]
      by_cases hjk : k = j
      · have hjk' : k' = j' := by ext; simp [k', j', hjk]
        simp only [hjk, hjk', ↓reduceIte]
        push_cast
        field_simp [hp_j_ne, hpq_jj]
        ring
      · have hjk' : k' ≠ j' := fun h ↦ hjk (Fin.ext (Nat.succ.inj (congr_arg Fin.val h)))
        simp only [hjk, hjk', ↓reduceIte, zero_add]
        push_cast
        field_simp [hp_ne, hpq_jk]
        ring
    rw [hsub, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, mul_comm]
  -- Step C: Combine determinants of `hmatG` and `D1`
  have hdet_mat := congr_arg Matrix.det hmatG
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det (starRingEnd ℂ) (matrixG P x t)] at hdet_mat
  rw [← Complex.star_def] at hdet_mat
  have hC_det_ne : C.det ≠ 0 := Matrix.det_cauchySubMatrix_ne_zero hpq_ne hp_inj hq_inj
  have hCinv_det : C.det * Cinv.det = 1 := by
    rw [← Matrix.det_mul, hCCinv, Matrix.det_one]
  have hCauchy :
      C.det * (∏ j : Fin N, ((pC j - qC j) *
        Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) = 1 := by
    simpa [C, pC, qC] using cauchySubMatrix_det_mul_factors hP
  have hrc0 :
      rG 0 * c 0 =
        (pC 0 - qC 0)⁻¹ *
          ∏ j : Fin (N - 1), ((P.p ⟨j.1 + 1, by omega⟩ : ℂ) / (P.q ⟨j.1 + 1, by omega⟩ : ℂ)) := by
    simp only [rG, c, ↓reduceIte, one_mul]
    congr 1
    have herase0 :
        (∏ l ∈ Finset.univ.erase (0 : Fin N), (pC 0 - pC l) / (pC 0 - qC l)) =
          ∏ j : Fin (N - 1), (pC 0 - pC (e j.succ)) / (pC 0 - qC (e j.succ)) := by
      let f0 : Fin N → ℂ := fun l ↦ if l = 0 then 1 else (pC 0 - pC l) / (pC 0 - qC l)
      have htot' : (∏ l : Fin N, f0 l) = f0 0 * ∏ j : Fin (N - 1), f0 (e j.succ) := by
        rw [← e.prod_comp, Fin.prod_univ_succ, he0]
      rw [← Finset.mul_prod_erase Finset.univ f0 (Finset.mem_univ (0 : Fin N))] at htot'
      simp only [f0, ↓reduceIte, one_mul] at htot'
      have hl : (∏ l ∈ Finset.univ.erase (0 : Fin N),
            if l = 0 then (1 : ℂ) else (pC 0 - pC l) / (pC 0 - qC l)) =
          ∏ l ∈ Finset.univ.erase (0 : Fin N), (pC 0 - pC l) / (pC 0 - qC l) :=
        Finset.prod_congr rfl fun l hl ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hl)
      have hr : (∏ j : Fin (N - 1),
            if e j.succ = 0 then (1 : ℂ) else (pC 0 - pC (e j.succ)) / (pC 0 - qC (e j.succ))) =
          ∏ j : Fin (N - 1), (pC 0 - pC (e j.succ)) / (pC 0 - qC (e j.succ)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        rw [he_succ] at h
        exact absurd (congr_arg Fin.val h) (Nat.succ_ne_zero j.1)
      rw [hl, hr] at htot'
      exact htot'
    rw [herase0]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_ne : (⟨j.1 + 1, by omega⟩ : Fin N) ≠ 0 := by
      intro h; exact Nat.succ_ne_zero j.1 (congr_arg Fin.val h)
    have hq_ne : (P.q ⟨j.1 + 1, by omega⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos hj_ne))
    have hp0 : (P.p 0 : ℂ) = 0 := by exact_mod_cast hP.p_zero
    simp only [he_succ, pC, qC, hp0]
    field_simp [hq_ne]
    ring
  have hrc_succ (j' : Fin N) (hj_ne : j' ≠ 0) :
      rG j' * c j' =
        Complex.exp (-(Complex.I * phaseTheta P j' x t)) /
          ((pC j' - qC j') * Complex.exp ((phiParam P j' : ℂ) - (deltaParam P j' : ℂ))) := by
    have hphi0 : phiParam P j' = 0 := by rw [phiParam_def]; simp [hj_ne]
    simp only [rG, c, hj_ne, ↓reduceIte, zetaEntry_def, pC, qC, hphi0]
    have hpj_ne : ((P.p j' : ℂ) - (P.q j' : ℂ)) ≠ 0 := hpq_ne j' j'
    have hprod_ne : (∏ l ∈ Finset.univ.erase j', ((P.p j' : ℂ) - (P.q l : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ hpq_ne j' l
    have hpp_ne : (∏ l ∈ Finset.univ.erase j', ((P.p j' : ℂ) - (P.p l : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        sub_ne_zero.mpr (hp_inj.ne (Finset.ne_of_mem_erase hl).symm)
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    have hexp :
        Complex.exp (-(2 * (0 : ℂ))) *
            Complex.exp (-(Complex.I * phaseTheta P j' x t) + (deltaParam P j' : ℂ)) *
            Complex.exp ((0 : ℂ) - (deltaParam P j' : ℂ)) =
          Complex.exp (-(Complex.I * phaseTheta P j' x t)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hexp_ne : Complex.exp ((0 : ℂ) - (deltaParam P j' : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp [hpj_ne, hprod_ne, hpp_ne, hexp_ne]
    exact hexp
  have hrcG_prod :
      (∏ j : Fin N, rG j) * (∏ k : Fin N, c k) =
        (∏ j : Fin (N - 1), ((P.p ⟨j.1 + 1, by omega⟩ : ℂ) / (P.q ⟨j.1 + 1, by omega⟩ : ℂ))) *
          Complex.exp (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
            (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) /
          (∏ i : Fin N, ((pC i - qC i) *
            Complex.exp ((phiParam P i : ℂ) - (deltaParam P i : ℂ)))) := by
    have hrc_succ' (j : Fin (N - 1)) :=
      hrc_succ ⟨j.1 + 1, by omega⟩ (fun h ↦ Nat.succ_ne_zero j.1 (congr_arg Fin.val h))
    have hdiv :
        ∀ f g : Fin (N - 1) → ℂ,
          (∏ x_1 : Fin (N - 1), f x_1 / g x_1) =
            (∏ x_1 : Fin (N - 1), f x_1) / (∏ x_1 : Fin (N - 1), g x_1) :=
      fun _ _ ↦ by simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hnum_exp :
        ∀ f : Fin (N - 1) → ℂ,
          (∏ x_1 : Fin (N - 1), Complex.exp (f x_1)) = Complex.exp (∑ x_1 : Fin (N - 1), f x_1) :=
      fun f ↦ (Complex.exp_sum Finset.univ f).symm
    rw [← Finset.prod_mul_distrib, ← e.prod_comp, Fin.prod_univ_succ, he0]
    simp_rw [he_succ, hrc_succ']
    rw [hrc0,
      hdiv (fun x_1 : Fin (N - 1) ↦
        Complex.exp (-(Complex.I * phaseTheta P ⟨x_1.1 + 1, by omega⟩ x t))),
      hnum_exp]
    have hden_split :
        (∏ i : Fin N, ((pC i - qC i) *
          Complex.exp ((phiParam P i : ℂ) - (deltaParam P i : ℂ)))) =
        ((pC 0 - qC 0) * Complex.exp ((phiParam P 0 : ℂ) - (deltaParam P 0 : ℂ))) *
          ∏ j : Fin (N - 1), ((pC ⟨j.1 + 1, by omega⟩ - qC ⟨j.1 + 1, by omega⟩) *
            Complex.exp ((phiParam P ⟨j.1 + 1, by omega⟩ : ℂ) -
              (deltaParam P ⟨j.1 + 1, by omega⟩ : ℂ))) := by
      rw [← e.prod_comp, Fin.prod_univ_succ, he0]
      rfl
    rw [hden_split]
    have hsum_theta :
        (∑ x_1 : Fin (N - 1), -(Complex.I * phaseTheta P ⟨x_1.1 + 1, by omega⟩ x t)) =
          -Complex.I * ∑ x_1 : Fin (N - 1), phaseTheta P ⟨x_1.1 + 1, by omega⟩ x t := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    have hdelta0 :
        (phiParam P 0 : ℂ) - (deltaParam P 0 : ℂ) =
          -(1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ) := by
      rw [deltaParam_def]
      push_cast
      have herase0 :
          (∑ k ∈ Finset.univ.erase (0 : Fin N), (phaseShiftA P 0 k : ℂ)) =
            ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ) := by
        have htot := (Finset.add_sum_erase Finset.univ
          (fun l : Fin N ↦ (phaseShiftA P 0 l : ℂ)) (Finset.mem_univ (0 : Fin N))).symm
        rw [← e.sum_comp, Fin.sum_univ_succ, he0] at htot
        simp_rw [he_succ] at htot
        exact (add_left_cancel htot).symm
      rw [herase0]
      ring
    have hp0_ne : pC 0 - qC 0 ≠ 0 := hpq_ne 0 0
    have hexp0_ne : Complex.exp ((phiParam P 0 : ℂ) - (deltaParam P 0 : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hprod_ne :
        (∏ j : Fin (N - 1), ((pC ⟨j.1 + 1, by omega⟩ - qC ⟨j.1 + 1, by omega⟩) *
          Complex.exp ((phiParam P ⟨j.1 + 1, by omega⟩ : ℂ) -
            (deltaParam P ⟨j.1 + 1, by omega⟩ : ℂ)))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (hpq_ne _ _) (Complex.exp_ne_zero _)
    rw [Finset.prod_mul_distrib]
    field_simp [hp0_ne, hexp0_ne, hprod_ne]
    rw [mul_assoc (∏ x, _), ← Complex.exp_add, hsum_theta, hdelta0]
    congr 1; ring
  have hD1_eq_D0 :
      (∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) * (conjMatrixG P x t).det =
        (∏ j : Fin (N - 1), (P.q ⟨j.1 + 1, by omega⟩ : ℂ)) * D0.det := by
    rw [← hD1_det]
    simp only [D1, Matrix.det_mul, hL_det, hS_det, one_mul]
  have hdet_mat' :
      ((∏ j : Fin N, rG j) * (∏ k : Fin N, c k)) *
        (star (matrixG P x t).det * Cinv.det) = D0.det := by
    linear_combination hdet_mat
  rw [hrcG_prod] at hdet_mat'
  have hp_prod_ne : (∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    have hk_ne : (⟨k.1 + 1, by omega⟩ : Fin N) ≠ 0 := by
      intro h; exact Nat.succ_ne_zero k.1 (congr_arg Fin.val h)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos hk_ne))
  have hq_prod_ne : (∏ j : Fin (N - 1), (P.q ⟨j.1 + 1, by omega⟩ : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hj_ne : (⟨j.1 + 1, by omega⟩ : Fin N) ≠ 0 := by
      intro h; exact Nat.succ_ne_zero j.1 (congr_arg Fin.val h)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos hj_ne))
  have hfac_ne : (∏ j : Fin N, ((pC j - qC j) *
      Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hCauchy; exact zero_ne_one hCauchy
  have hdet_C :
      (conjMatrixG P x t).det * C.det =
        Complex.exp (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
            (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) /
          (∏ j : Fin N, ((pC j - qC j) *
            Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) *
          star (matrixG P x t).det := by
    have h1 :
        (∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) * ((conjMatrixG P x t).det * C.det) =
          (∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) *
            (Complex.exp (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
                (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) /
              (∏ j : Fin N, ((pC j - qC j) *
                Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) *
              star (matrixG P x t).det) := by
      calc
        (∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) * ((conjMatrixG P x t).det * C.det)
          = ((∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) * (conjMatrixG P x t).det) *
              C.det := by ring
        _ = ((∏ j : Fin (N - 1), (P.q ⟨j.1 + 1, by omega⟩ : ℂ)) * D0.det) * C.det := by
              rw [hD1_eq_D0]
        _ = (∏ j : Fin (N - 1), (P.q ⟨j.1 + 1, by omega⟩ : ℂ)) *
              ((∏ j : Fin (N - 1),
                  ((P.p ⟨j.1 + 1, by omega⟩ : ℂ) / (P.q ⟨j.1 + 1, by omega⟩ : ℂ))) *
                Complex.exp
                    (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
                      (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) /
                (∏ i : Fin N, ((pC i - qC i) *
                  Complex.exp ((phiParam P i : ℂ) - (deltaParam P i : ℂ)))) *
                (star (matrixG P x t).det * Cinv.det)) * C.det := by
              rw [← hdet_mat']
        _ = (∏ k : Fin (N - 1), (P.p ⟨k.1 + 1, by omega⟩ : ℂ)) *
              (Complex.exp (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
                  (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) /
                (∏ j : Fin N, ((pC j - qC j) *
                  Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))) *
                star (matrixG P x t).det) * (C.det * Cinv.det) := by
              rw [Finset.prod_div_distrib]
              field_simp [hp_prod_ne, hq_prod_ne, hfac_ne]
        _ = _ := by rw [hCinv_det, mul_one]
    exact mul_left_cancel₀ hp_prod_ne h1
  calc
    (conjMatrixG P x t).det
      = ((conjMatrixG P x t).det * C.det) * C.det⁻¹ := by field_simp [hC_det_ne]
    _ = Complex.exp (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
            (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) *
          star (matrixG P x t).det *
          (C.det * (∏ j : Fin N, ((pC j - qC j) *
            Complex.exp ((phiParam P j : ℂ) - (deltaParam P j : ℂ)))))⁻¹ := by
        rw [hdet_C]
        field_simp [hC_det_ne, hfac_ne]
    _ = Complex.exp (-Complex.I * (∑ j : Fin (N - 1), phaseTheta P ⟨j.1 + 1, by omega⟩ x t) -
            (1 / 2 : ℂ) * ∑ k : Fin (N - 1), (phaseShiftA P 0 ⟨k.1 + 1, by omega⟩ : ℂ)) *
          star (matrixG P x t).det := by
        rw [hCauchy]; simp

end

end

end Papers.arxiv_2302_05108
