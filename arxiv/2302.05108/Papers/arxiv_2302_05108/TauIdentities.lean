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

public import Papers.arxiv_2302_05108.TauFunctions

/-!
# Second-Order Tau-Function Derivatives (Lemma 2.1)

Completes Lemma 2.1 (`(2.8c)`, `(2.9a)`–`(2.9c)`) by establishing the general spatial derivative
formula for singly bordered determinants `|F(a; b)|`, the second spatial derivative `|F|_{xx}`,
and the `x`-, `t`-, and `xx`-derivatives of `|G|`.

## Main declarations

- `Papers.arxiv_2302_05108.hasDerivAt_det_borderedMatrix_F_x`: spatial derivative of any
  bordered determinant `|F(a; b)|`.
- `Papers.arxiv_2302_05108.hasDerivAt_tauF_xx`: second spatial derivative `(2.8c)`.
- `Papers.arxiv_2302_05108.hasDerivAt_det_matrixG_x`, `hasDerivAt_det_matrixG_t`,
  `hasDerivAt_det_matrixG_xx`: derivatives `(2.9a)`–`(2.9c)` of `|G|`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Lemma 2.1 (`(2.8c)`, `(2.9a)`–`(2.9c)`) and Appendix B (`(B.3)`–`(B.6)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex

public section

noncomputable section

/-! ### Bordered determinant `x`-derivative and `(2.8c)` -/

/-- General spatial derivative formula for a singly bordered determinant `|F(a; b)|` with
constant border vectors `a, b : Fin N → ℂ`:
`∂_x |F(a; b)| = -i μ |F(a; b)| + i |F(a; p ⊙ b)| - i |F(q ⊙ a; b)| - i |F(a, 1; b, 1)|`. -/
theorem hasDerivAt_det_borderedMatrix_F_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (a b : Fin N → ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (borderedMatrix (matrixF P s t) a b).det)
      (-Complex.I * (muTotal P : ℂ) * (borderedMatrix (matrixF P x t) a b).det +
        Complex.I * (borderedMatrix (matrixF P x t) a (fun j ↦ (P.p j : ℂ) * b j)).det -
        Complex.I * (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ) * a k) b).det -
        Complex.I * (doubleBorderedMatrix (matrixF P x t) a (fun _ ↦ 1) b (fun _ ↦ 1)).det) x := by
  let M (s : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := borderedMatrix (matrixF P s t) a b
  let M' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    borderedMatrix
      (Matrix.of fun j k ↦ -Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * matrixF P x t j k + Complex.I)
      (fun _ ↦ 0) (fun _ ↦ 0)
  have hM (u v : Fin (N + 1)) : HasDerivAt (fun s : ℝ ↦ M s u v) (M' u v) x := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) u <;> refine Fin.lastCases ?_ (fun k ↦ ?_) v
    · simpa [M, M'] using hasDerivAt_const x (0 : ℂ)
    · simpa [M, M'] using hasDerivAt_const x (a k)
    · simpa [M, M'] using hasDerivAt_const x (b j)
    · simpa [M, M'] using hasDerivAt_matrixF_x hP j k x t
  have hdet := hasDerivAt_det hM
  convert hdet using 1
  set F := matrixF P x t
  set M₀ := borderedMatrix F a b
  let pExt : Fin (N + 1) → ℂ := Fin.lastCases 0 (fun j ↦ (P.p j : ℂ))
  let qExt : Fin (N + 1) → ℂ := Fin.lastCases 0 (fun k ↦ (P.q k : ℂ))
  have hmu : -Complex.I * (muTotal P : ℂ) * M₀.det =
      ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
        (-Complex.I * (pExt u - qExt v) * M₀ u v) * M₀.adjugate v u := by
    have hp : ∑ u : Fin (N + 1), pExt u * M₀.det =
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1), pExt u * M₀ u v * M₀.adjugate v u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hl := sum_mul_adjugate_apply M₀ u u
      simp only [↓reduceIte] at hl
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hq : ∑ v : Fin (N + 1), qExt v * M₀.det =
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1), qExt v * M₀ u v * M₀.adjugate v u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hl := sum_adjugate_mul_apply M₀ v v
      simp only [↓reduceIte] at hl
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have hmu_eq : (muTotal P : ℂ) = (∑ u : Fin (N + 1), pExt u) - ∑ v : Fin (N + 1), qExt v := by
      unfold muTotal
      push_cast
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp [pExt, qExt, Finset.sum_sub_distrib]
    rw [hmu_eq, mul_sub, sub_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul, hp, hq,
      ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hdbl : -Complex.I * (doubleBorderedMatrix F a (fun _ ↦ 1) b (fun _ ↦ 1)).det =
      ∑ j : Fin N, ∑ k : Fin N, Complex.I * M₀.adjugate k.castSucc j.castSucc := by
    change -Complex.I * (borderedMatrix M₀ (Fin.lastCases 0 (fun _ ↦ 1))
      (Fin.lastCases 0 (fun _ ↦ 1))).det = _
    rw [det_borderedMatrix]
    have hsum :
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
          M₀.adjugate v u * (Fin.lastCases (0 : ℂ) (fun _ ↦ 1) u) *
            (Fin.lastCases (0 : ℂ) (fun _ ↦ 1) v) =
        ∑ j : Fin N, ∑ k : Fin N, M₀.adjugate k.castSucc j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hsum, mul_neg, neg_mul, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hadj_last_row (j : Fin N) :
      M₀.adjugate (Fin.last N) j.castSucc = (borderedMatrix F a (Pi.single j 1)).det := by
    have ht : M₀.adjugate (Fin.last N) j.castSucc = M₀ᵀ.adjugate j.castSucc (Fin.last N) :=
      congr_fun (congr_fun (Matrix.adjugate_transpose M₀) j.castSucc) (Fin.last N)
    rw [ht, Matrix.adjugate_apply, ← Matrix.det_transpose]
    congr 1
    ext u v
    refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀, Pi.single_apply]
    · simp [M₀]
  have hadj_last_col (k : Fin N) :
      M₀.adjugate k.castSucc (Fin.last N) = (borderedMatrix F (Pi.single k 1) b).det := by
    rw [Matrix.adjugate_apply]
    congr 1
    ext u v
    refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀, Pi.single_apply]
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀]
  have hp_col :
      Complex.I * (borderedMatrix F a (fun j ↦ (P.p j : ℂ) * b j)).det =
        ∑ j : Fin N, Complex.I * (P.p j : ℂ) * b j * M₀.adjugate (Fin.last N) j.castSucc := by
    have hlin : ∀ (S : Finset (Fin N)),
        (borderedMatrix F a (∑ j ∈ S, ((P.p j : ℂ) * b j) • Pi.single j 1)).det =
          ∑ j ∈ S, ((P.p j : ℂ) * b j) * (borderedMatrix F a (Pi.single j 1)).det := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_column_eq_zero (Fin.last N) (fun u ↦ by
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> simp)
      | @insert j S hj ih =>
        have hcol_add :
            borderedMatrix F a (∑ i ∈ insert j S, ((P.p i : ℂ) * b i) • Pi.single i 1) =
              (borderedMatrix F a (Pi.single j 1)).updateCol (Fin.last N)
                (((P.p j : ℂ) * b j) •
                  (fun u ↦ borderedMatrix F a (Pi.single j 1) u (Fin.last N)) +
                  (fun u ↦ borderedMatrix F a
                    (∑ i ∈ S, ((P.p i : ℂ) * b i) • Pi.single i 1) u (Fin.last N))) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp [Fin.castSucc_ne_last]
          · simp [Finset.sum_insert hj]
          · simp [Fin.castSucc_ne_last]
        have hcol_base :
            borderedMatrix F a (∑ i ∈ S, ((P.p i : ℂ) * b i) • Pi.single i 1) =
              (borderedMatrix F a (Pi.single j 1)).updateCol (Fin.last N)
                (fun u ↦ borderedMatrix F a
                  (∑ i ∈ S, ((P.p i : ℂ) * b i) • Pi.single i 1) u (Fin.last N)) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp [Fin.castSucc_ne_last]
          · simp
          · simp [Fin.castSucc_ne_last]
        rw [hcol_add, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
          Matrix.updateCol_eq_self, ← hcol_base, ih, Finset.sum_insert hj]
    have hb : (∑ j : Fin N, ((P.p j : ℂ) * b j) • Pi.single j 1) =
        fun j ↦ (P.p j : ℂ) * b j := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [← hb, hlin Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hadj_last_row]
    ring
  have hq_row :
      Complex.I * (borderedMatrix F (fun k ↦ (P.q k : ℂ) * a k) b).det =
        ∑ k : Fin N, Complex.I * (P.q k : ℂ) * a k * M₀.adjugate k.castSucc (Fin.last N) := by
    have hlin : ∀ (S : Finset (Fin N)),
        (borderedMatrix F (∑ k ∈ S, ((P.q k : ℂ) * a k) • Pi.single k 1) b).det =
          ∑ k ∈ S, ((P.q k : ℂ) * a k) * (borderedMatrix F (Pi.single k 1) b).det := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last N) (fun v ↦ by
          refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v <;> simp)
      | @insert k S hk ih =>
        have hrow_add :
            borderedMatrix F (∑ i ∈ insert k S, ((P.q i : ℂ) * a i) • Pi.single i 1) b =
              (borderedMatrix F (Pi.single k 1) b).updateRow (Fin.last N)
                (((P.q k : ℂ) * a k) •
                  (fun v ↦ borderedMatrix F (Pi.single k 1) b (Fin.last N) v) +
                  (fun v ↦ borderedMatrix F
                    (∑ i ∈ S, ((P.q i : ℂ) * a i) • Pi.single i 1) b (Fin.last N) v)) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp [Finset.sum_insert hk]
          · simp [Fin.castSucc_ne_last]
          · simp [Fin.castSucc_ne_last]
        have hrow_base :
            borderedMatrix F (∑ i ∈ S, ((P.q i : ℂ) * a i) • Pi.single i 1) b =
              (borderedMatrix F (Pi.single k 1) b).updateRow (Fin.last N)
                (fun v ↦ borderedMatrix F
                  (∑ i ∈ S, ((P.q i : ℂ) * a i) • Pi.single i 1) b (Fin.last N) v) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp
          · simp [Fin.castSucc_ne_last]
          · simp [Fin.castSucc_ne_last]
        rw [hrow_add, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
          Matrix.updateRow_eq_self, ← hrow_base, ih, Finset.sum_insert hk]
    have ha : (∑ k : Fin N, ((P.q k : ℂ) * a k) • Pi.single k 1) =
        fun k ↦ (P.q k : ℂ) * a k := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [← ha, hlin Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hadj_last_col]
    ring
  have hright :
      ∑ u : Fin (N + 1), ∑ v : Fin (N + 1), M' u v * M₀.adjugate v u =
        (∑ j : Fin N, ∑ k : Fin N,
          (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k + Complex.I) *
            M₀.adjugate k.castSucc j.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    have hbot0 :
        ∑ v : Fin (N + 1), M' (Fin.last N) v * M₀.adjugate v (Fin.last N) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [M']
    rw [hbot0, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hlast0 : M' j.castSucc (Fin.last N) * M₀.adjugate (Fin.last N) j.castSucc = 0 := by
      simp [M']
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hentry : M' j.castSucc k.castSucc =
        -Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k + Complex.I := by
      simp [M', F]
    rw [hentry]
  have hmu_split :
      ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
        (-Complex.I * (pExt u - qExt v) * M₀ u v) * M₀.adjugate v u =
      (∑ j : Fin N, ∑ k : Fin N,
        (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k) * M₀.adjugate k.castSucc j.castSucc) +
      (∑ j : Fin N, (-Complex.I * (P.p j : ℂ) * b j) * M₀.adjugate (Fin.last N) j.castSucc) +
      (∑ k : Fin N, (Complex.I * (P.q k : ℂ) * a k) * M₀.adjugate k.castSucc (Fin.last N)) := by
    rw [Fin.sum_univ_castSucc]
    have hbot :
        ∑ v : Fin (N + 1),
          (-Complex.I * (pExt (Fin.last N) - qExt v) * M₀ (Fin.last N) v) *
            M₀.adjugate v (Fin.last N) =
        ∑ k : Fin N, (Complex.I * (P.q k : ℂ) * a k) * M₀.adjugate k.castSucc (Fin.last N) := by
      rw [Fin.sum_univ_castSucc]
      simp only [pExt, qExt, M₀, Fin.lastCases_last, Fin.lastCases_castSucc,
        borderedMatrix_apply_last_castSucc, borderedMatrix_apply_last_last, mul_zero, zero_mul,
        add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have htop :
        ∑ j : Fin N, ∑ v : Fin (N + 1),
          (-Complex.I * (pExt j.castSucc - qExt v) * M₀ j.castSucc v) *
            M₀.adjugate v j.castSucc =
        (∑ j : Fin N, ∑ k : Fin N,
          (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k) * M₀.adjugate k.castSucc j.castSucc) +
        (∑ j : Fin N, (-Complex.I * (P.p j : ℂ) * b j) * M₀.adjugate (Fin.last N) j.castSucc) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [pExt, qExt, M₀, F, Fin.lastCases_last, Fin.lastCases_castSucc,
        borderedMatrix_apply_castSucc_castSucc, borderedMatrix_apply_castSucc_last]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      · ring
    rw [htop, hbot]
  have hsum_add :
      (∑ j : Fin N, ∑ k : Fin N,
        (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k + Complex.I) *
          M₀.adjugate k.castSucc j.castSucc) =
      (∑ j : Fin N, ∑ k : Fin N,
        (-Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k) * M₀.adjugate k.castSucc j.castSucc) +
      (∑ j : Fin N, ∑ k : Fin N, Complex.I * M₀.adjugate k.castSucc j.castSucc) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [sub_eq_add_neg _ (Complex.I * _), neg_mul_eq_neg_mul]
  rw [hmu, hp_col, hq_row, hdbl, hright, hmu_split, hsum_add]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (∑ k : Fin N, -Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k *
          M₀.adjugate k.castSucc j.castSucc) +
        -Complex.I * (P.p j : ℂ) * b j * M₀.adjugate (Fin.last N) j.castSucc +
        Complex.I * (P.q j : ℂ) * a j * M₀.adjugate j.castSucc (Fin.last N) +
        Complex.I * (P.p j : ℂ) * b j * M₀.adjugate (Fin.last N) j.castSucc -
        Complex.I * (P.q j : ℂ) * a j * M₀.adjugate j.castSucc (Fin.last N) +
        ∑ k : Fin N, Complex.I * M₀.adjugate k.castSucc j.castSucc
      = (∑ k : Fin N, -Complex.I * ((P.p j - P.q k : ℝ) : ℂ) * F j k *
            M₀.adjugate k.castSucc j.castSucc) +
          ∑ k : Fin N, Complex.I * M₀.adjugate k.castSucc j.castSucc := by ring
    _ = _ := by
        rw [← Finset.sum_add_distrib]

private theorem det_doubleBorderedMatrix_swap_cols {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n → ℂ) :
    (doubleBorderedMatrix D a b d c).det = -(doubleBorderedMatrix D a b c d).det := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have hsub : doubleBorderedMatrix D a b d c = (doubleBorderedMatrix D a b c d).submatrix id σ := by
    ext u v
    refine Fin.lastCases ?_ (fun u₁ ↦ Fin.lastCases ?_ (fun u₀ ↦ ?_) u₁) u <;>
      refine Fin.lastCases ?_ (fun v₁ ↦ Fin.lastCases ?_ (fun v₀ ↦ ?_) v₁) v
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last, σ, Equiv.swap_apply_right]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last, σ, Equiv.swap_apply_left]
    · have hne1 : v₀.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last v₀)
      have hne2 : v₀.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_castSucc, σ,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last, σ, Equiv.swap_apply_right]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last, σ, Equiv.swap_apply_left]
    · have hne1 : v₀.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last v₀)
      have hne2 : v₀.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_castSucc,
        borderedMatrix_apply_castSucc_castSucc, σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_castSucc_last, σ,
        Equiv.swap_apply_right]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_castSucc_last, σ,
        Equiv.swap_apply_left]
    · have hne1 : v₀.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last v₀)
      have hne2 : v₀.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [doubleBorderedMatrix_def, borderedMatrix_apply_castSucc_castSucc, σ,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Equiv.Perm.sign_swap (Fin.castSucc_ne_last _)]
  simp

private theorem det_doubleBorderedMatrix_swap_rows {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n → ℂ) :
    (doubleBorderedMatrix D b a c d).det = -(doubleBorderedMatrix D a b c d).det := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have hsub : doubleBorderedMatrix D b a c d = (doubleBorderedMatrix D a b c d).submatrix σ id := by
    ext u v
    refine Fin.lastCases ?_ (fun u₁ ↦ Fin.lastCases ?_ (fun u₀ ↦ ?_) u₁) u <;>
      refine Fin.lastCases ?_ (fun v₁ ↦ Fin.lastCases ?_ (fun v₀ ↦ ?_) v₁) v
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last, σ, Equiv.swap_apply_right]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last,
        borderedMatrix_apply_last_castSucc, σ, Equiv.swap_apply_right]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_castSucc, σ, Equiv.swap_apply_right]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last, σ, Equiv.swap_apply_left]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_last,
        borderedMatrix_apply_last_castSucc, σ, Equiv.swap_apply_left]
    · simp [doubleBorderedMatrix_def, borderedMatrix_apply_last_castSucc, σ, Equiv.swap_apply_left]
    · have hne1 : u₀.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last u₀)
      have hne2 : u₀.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [doubleBorderedMatrix_def, borderedMatrix_apply_castSucc_last, σ,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · have hne1 : u₀.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last u₀)
      have hne2 : u₀.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [doubleBorderedMatrix_def, borderedMatrix_apply_castSucc_last,
        borderedMatrix_apply_castSucc_castSucc, σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · have hne1 : u₀.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        Fin.castSucc_inj.ne.mpr (Fin.castSucc_ne_last u₀)
      have hne2 : u₀.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      simp [doubleBorderedMatrix_def, borderedMatrix_apply_castSucc_castSucc, σ,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap (Fin.castSucc_ne_last _)]
  simp

private theorem det_doubleBorderedMatrix_eq_zero_of_col_eq {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a b c : Fin n → ℂ) :
    (doubleBorderedMatrix D a b c c).det = 0 := by
  have h := det_doubleBorderedMatrix_swap_cols D a b c c
  linear_combination (1 / 2 : ℂ) * h

private theorem det_doubleBorderedMatrix_eq_zero_of_row_eq {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a c d : Fin n → ℂ) :
    (doubleBorderedMatrix D a a c d).det = 0 := by
  have h := det_doubleBorderedMatrix_swap_rows D a a c d
  linear_combination (1 / 2 : ℂ) * h

private theorem det_borderedMatrix_right_zero {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) :
    (borderedMatrix D a (fun _ ↦ 0)).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) fun u ↦ by
    refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> simp

/-- Second spatial derivative `(2.8c)` of `|F(x, t)|`:
`|F|_{xx} = -μ^2 |F| - 2 μ |F(1; 1)| + |F(1; p)| - |F(q; 1)|`. -/
theorem hasDerivAt_tauF_xx {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        -Complex.I * (muTotal P : ℂ) * tauF P s t -
          Complex.I * (borderedMatrix (matrixF P s t) (fun _ ↦ 1) (fun _ ↦ 1)).det)
      (-((muTotal P : ℂ) ^ 2) * tauF P x t -
        2 * (muTotal P : ℂ) * (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det +
        (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun j ↦ (P.p j : ℂ))).det -
        (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)).det) x := by
  have hf := (hasDerivAt_tauF_x hP x t).const_mul (-Complex.I * (muTotal P : ℂ))
  have hb := (hasDerivAt_det_borderedMatrix_F_x hP (fun _ ↦ 1) (fun _ ↦ 1) x t).const_mul Complex.I
  convert hf.sub hb using 1
  rw [det_doubleBorderedMatrix_eq_zero_of_col_eq]
  simp only [mul_one]
  linear_combination -((muTotal P : ℂ) ^ 2 * tauF P x t +
    2 * (muTotal P : ℂ) * (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det -
    (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun j ↦ (P.p j : ℂ))).det +
    (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)).det) * Complex.I_sq

/-! ### Derivatives `(2.9a)`–`(2.9c)` of `|G|` -/

/-- General temporal derivative formula for a singly bordered determinant `|F(a; b)|`:
`∂_t |F(a; b)| = i ∑_j (p_j^2 - q_j^2) |F(a; b)| - i |F(a; p^2 ⊙ b)| + i |F(q^2 ⊙ a; b)|`
`+ i |F(a, 1; b, p)| + i |F(a, q; b, 1)|`. -/
theorem hasDerivAt_det_borderedMatrix_F_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (a b : Fin N → ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (borderedMatrix (matrixF P x s) a b).det)
      (Complex.I * (∑ j : Fin N, (((P.p j : ℂ) ^ 2 - (P.q j : ℂ) ^ 2))) *
          (borderedMatrix (matrixF P x t) a b).det -
        Complex.I * (borderedMatrix (matrixF P x t) a (fun j ↦ (P.p j : ℂ) ^ 2 * b j)).det +
        Complex.I * (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ) ^ 2 * a k) b).det +
        Complex.I * (doubleBorderedMatrix (matrixF P x t) a (fun _ ↦ 1) b
          (fun j ↦ (P.p j : ℂ))).det +
        Complex.I * (doubleBorderedMatrix (matrixF P x t) a (fun k ↦ (P.q k : ℂ)) b
          (fun _ ↦ 1)).det) t := by
  let M (s : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := borderedMatrix (matrixF P x s) a b
  let M' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    borderedMatrix
      (Matrix.of fun j k ↦
        Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * matrixF P x t j k -
          Complex.I * ((P.p j + P.q k : ℝ) : ℂ))
      (fun _ ↦ 0) (fun _ ↦ 0)
  have hM (u v : Fin (N + 1)) : HasDerivAt (fun s : ℝ ↦ M s u v) (M' u v) t := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) u <;> refine Fin.lastCases ?_ (fun k ↦ ?_) v
    · simpa [M, M'] using hasDerivAt_const t (0 : ℂ)
    · simpa [M, M'] using hasDerivAt_const t (a k)
    · simpa [M, M'] using hasDerivAt_const t (b j)
    · simpa [M, M'] using hasDerivAt_matrixF_t hP j k x t
  have hdet := hasDerivAt_det hM
  convert hdet using 1
  set F := matrixF P x t
  set M₀ := borderedMatrix F a b
  let p2Ext : Fin (N + 1) → ℂ := Fin.lastCases 0 (fun j ↦ (P.p j : ℂ) ^ 2)
  let q2Ext : Fin (N + 1) → ℂ := Fin.lastCases 0 (fun k ↦ (P.q k : ℂ) ^ 2)
  have hsum_pq2 :
      Complex.I * (∑ j : Fin N, (((P.p j : ℂ) ^ 2 - (P.q j : ℂ) ^ 2))) * M₀.det =
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
          (Complex.I * (p2Ext u - q2Ext v) * M₀ u v) * M₀.adjugate v u := by
    have hp2 : ∑ u : Fin (N + 1), p2Ext u * M₀.det =
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1), p2Ext u * M₀ u v * M₀.adjugate v u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hl := sum_mul_adjugate_apply M₀ u u
      simp only [↓reduceIte] at hl
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hq2 : ∑ v : Fin (N + 1), q2Ext v * M₀.det =
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1), q2Ext v * M₀ u v * M₀.adjugate v u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hl := sum_adjugate_mul_apply M₀ v v
      simp only [↓reduceIte] at hl
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have heq : (∑ j : Fin N, (((P.p j : ℂ) ^ 2 - (P.q j : ℂ) ^ 2))) =
        (∑ u : Fin (N + 1), p2Ext u) - ∑ v : Fin (N + 1), q2Ext v := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp [p2Ext, q2Ext, Finset.sum_sub_distrib]
    rw [heq, mul_sub, sub_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul, hp2, hq2,
      ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hdbl1 :
      Complex.I * (doubleBorderedMatrix F a (fun _ ↦ 1) b (fun j ↦ (P.p j : ℂ))).det =
        ∑ j : Fin N, ∑ k : Fin N, -Complex.I * (P.p j : ℂ) * M₀.adjugate k.castSucc j.castSucc := by
    change Complex.I * (borderedMatrix M₀ (Fin.lastCases 0 (fun _ ↦ 1))
      (Fin.lastCases 0 (fun j ↦ (P.p j : ℂ)))).det = _
    rw [det_borderedMatrix]
    have hsum :
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
          M₀.adjugate v u * (Fin.lastCases (0 : ℂ) (fun j ↦ (P.p j : ℂ)) u) *
            (Fin.lastCases (0 : ℂ) (fun _ ↦ 1) v) =
        ∑ j : Fin N, ∑ k : Fin N, (P.p j : ℂ) * M₀.adjugate k.castSucc j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero, mul_one]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdbl2 :
      Complex.I * (doubleBorderedMatrix F a (fun k ↦ (P.q k : ℂ)) b (fun _ ↦ 1)).det =
        ∑ j : Fin N, ∑ k : Fin N, -Complex.I * (P.q k : ℂ) * M₀.adjugate k.castSucc j.castSucc := by
    change Complex.I * (borderedMatrix M₀ (Fin.lastCases 0 (fun k ↦ (P.q k : ℂ)))
      (Fin.lastCases 0 (fun _ ↦ 1))).det = _
    rw [det_borderedMatrix]
    have hsum :
        ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
          M₀.adjugate v u * (Fin.lastCases (0 : ℂ) (fun _ ↦ 1) u) *
            (Fin.lastCases (0 : ℂ) (fun k ↦ (P.q k : ℂ)) v) =
        ∑ j : Fin N, ∑ k : Fin N, (P.q k : ℂ) * M₀.adjugate k.castSucc j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero, mul_one]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hadj_last_row (j : Fin N) :
      M₀.adjugate (Fin.last N) j.castSucc = (borderedMatrix F a (Pi.single j 1)).det := by
    have ht : M₀.adjugate (Fin.last N) j.castSucc = M₀ᵀ.adjugate j.castSucc (Fin.last N) :=
      congr_fun (congr_fun (Matrix.adjugate_transpose M₀) j.castSucc) (Fin.last N)
    rw [ht, Matrix.adjugate_apply, ← Matrix.det_transpose]
    congr 1
    ext u v
    refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀, Pi.single_apply]
    · simp [M₀]
  have hadj_last_col (k : Fin N) :
      M₀.adjugate k.castSucc (Fin.last N) = (borderedMatrix F (Pi.single k 1) b).det := by
    rw [Matrix.adjugate_apply]
    congr 1
    ext u v
    refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀, Pi.single_apply]
    · simp [M₀, Fin.castSucc_ne_last]
    · simp [M₀]
  have hp2_col :
      -Complex.I * (borderedMatrix F a (fun j ↦ (P.p j : ℂ) ^ 2 * b j)).det =
        ∑ j : Fin N, -Complex.I * (P.p j : ℂ) ^ 2 * b j * M₀.adjugate (Fin.last N) j.castSucc := by
    have hlin : ∀ (S : Finset (Fin N)),
        (borderedMatrix F a (∑ j ∈ S, ((P.p j : ℂ) ^ 2 * b j) • Pi.single j 1)).det =
          ∑ j ∈ S, ((P.p j : ℂ) ^ 2 * b j) * (borderedMatrix F a (Pi.single j 1)).det := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_column_eq_zero (Fin.last N) fun u ↦ by
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> simp
      | @insert j S hj ih =>
        have hcol_add :
            borderedMatrix F a (∑ i ∈ insert j S, ((P.p i : ℂ) ^ 2 * b i) • Pi.single i 1) =
              (borderedMatrix F a (Pi.single j 1)).updateCol (Fin.last N)
                (((P.p j : ℂ) ^ 2 * b j) •
                  (fun u ↦ borderedMatrix F a (Pi.single j 1) u (Fin.last N)) +
                  (fun u ↦ borderedMatrix F a
                    (∑ i ∈ S, ((P.p i : ℂ) ^ 2 * b i) • Pi.single i 1) u (Fin.last N))) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp [Fin.castSucc_ne_last]
          · simp [Finset.sum_insert hj]
          · simp [Fin.castSucc_ne_last]
        have hcol_base :
            borderedMatrix F a (∑ i ∈ S, ((P.p i : ℂ) ^ 2 * b i) • Pi.single i 1) =
              (borderedMatrix F a (Pi.single j 1)).updateCol (Fin.last N)
                (fun u ↦ borderedMatrix F a
                  (∑ i ∈ S, ((P.p i : ℂ) ^ 2 * b i) • Pi.single i 1) u (Fin.last N)) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp [Fin.castSucc_ne_last]
          · simp
          · simp [Fin.castSucc_ne_last]
        rw [hcol_add, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
          Matrix.updateCol_eq_self, ← hcol_base, ih, Finset.sum_insert hj]
    have hb : (∑ j : Fin N, ((P.p j : ℂ) ^ 2 * b j) • Pi.single j 1) =
        fun j ↦ (P.p j : ℂ) ^ 2 * b j := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [← hb, hlin Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hadj_last_row]
    ring
  have hq2_row :
      Complex.I * (borderedMatrix F (fun k ↦ (P.q k : ℂ) ^ 2 * a k) b).det =
        ∑ k : Fin N, Complex.I * (P.q k : ℂ) ^ 2 * a k * M₀.adjugate k.castSucc (Fin.last N) := by
    have hlin : ∀ (S : Finset (Fin N)),
        (borderedMatrix F (∑ k ∈ S, ((P.q k : ℂ) ^ 2 * a k) • Pi.single k 1) b).det =
          ∑ k ∈ S, ((P.q k : ℂ) ^ 2 * a k) * (borderedMatrix F (Pi.single k 1) b).det := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last N) fun v ↦ by
          refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v <;> simp
      | @insert k S hk ih =>
        have hrow_add :
            borderedMatrix F (∑ i ∈ insert k S, ((P.q i : ℂ) ^ 2 * a i) • Pi.single i 1) b =
              (borderedMatrix F (Pi.single k 1) b).updateRow (Fin.last N)
                (((P.q k : ℂ) ^ 2 * a k) •
                  (fun v ↦ borderedMatrix F (Pi.single k 1) b (Fin.last N) v) +
                  (fun v ↦ borderedMatrix F
                    (∑ i ∈ S, ((P.q i : ℂ) ^ 2 * a i) • Pi.single i 1) b (Fin.last N) v)) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp [Finset.sum_insert hk]
          · simp [Fin.castSucc_ne_last]
          · simp [Fin.castSucc_ne_last]
        have hrow_base :
            borderedMatrix F (∑ i ∈ S, ((P.q i : ℂ) ^ 2 * a i) • Pi.single i 1) b =
              (borderedMatrix F (Pi.single k 1) b).updateRow (Fin.last N)
                (fun v ↦ borderedMatrix F
                  (∑ i ∈ S, ((P.q i : ℂ) ^ 2 * a i) • Pi.single i 1) b (Fin.last N) v) := by
          ext u v
          refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
          · simp
          · simp
          · simp [Fin.castSucc_ne_last]
          · simp [Fin.castSucc_ne_last]
        rw [hrow_add, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
          Matrix.updateRow_eq_self, ← hrow_base, ih, Finset.sum_insert hk]
    have ha : (∑ k : Fin N, ((P.q k : ℂ) ^ 2 * a k) • Pi.single k 1) =
        fun k ↦ (P.q k : ℂ) ^ 2 * a k := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [← ha, hlin Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hadj_last_col]
    ring
  have hright :
      ∑ u : Fin (N + 1), ∑ v : Fin (N + 1), M' u v * M₀.adjugate v u =
        ∑ j : Fin N, ∑ k : Fin N,
          (Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k -
            Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) * M₀.adjugate k.castSucc j.castSucc := by
    rw [Fin.sum_univ_castSucc]
    have hbot0 :
        ∑ v : Fin (N + 1), M' (Fin.last N) v * M₀.adjugate v (Fin.last N) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [M']
    rw [hbot0, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hlast0 : M' j.castSucc (Fin.last N) * M₀.adjugate (Fin.last N) j.castSucc = 0 := by
      simp [M']
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hentry : M' j.castSucc k.castSucc =
        Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k -
          Complex.I * ((P.p j + P.q k : ℝ) : ℂ) := by
      simp [M', F]
    rw [hentry]
  have hsplit :
      ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
        (Complex.I * (p2Ext u - q2Ext v) * M₀ u v) * M₀.adjugate v u =
      (∑ j : Fin N, ∑ k : Fin N,
        (Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k) *
          M₀.adjugate k.castSucc j.castSucc) +
      (∑ j : Fin N, (Complex.I * (P.p j : ℂ) ^ 2 * b j) * M₀.adjugate (Fin.last N) j.castSucc) +
      (∑ k : Fin N,
        (-Complex.I * (P.q k : ℂ) ^ 2 * a k) * M₀.adjugate k.castSucc (Fin.last N)) := by
    rw [Fin.sum_univ_castSucc]
    have hbot :
        ∑ v : Fin (N + 1),
          (Complex.I * (p2Ext (Fin.last N) - q2Ext v) * M₀ (Fin.last N) v) *
            M₀.adjugate v (Fin.last N) =
        ∑ k : Fin N,
          (-Complex.I * (P.q k : ℂ) ^ 2 * a k) * M₀.adjugate k.castSucc (Fin.last N) := by
      rw [Fin.sum_univ_castSucc]
      simp only [p2Ext, q2Ext, M₀, Fin.lastCases_last, Fin.lastCases_castSucc,
        borderedMatrix_apply_last_castSucc, borderedMatrix_apply_last_last, mul_zero, zero_mul,
        add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have htop :
        ∑ j : Fin N, ∑ v : Fin (N + 1),
          (Complex.I * (p2Ext j.castSucc - q2Ext v) * M₀ j.castSucc v) *
            M₀.adjugate v j.castSucc =
        (∑ j : Fin N, ∑ k : Fin N,
          (Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k) *
            M₀.adjugate k.castSucc j.castSucc) +
        (∑ j : Fin N,
          (Complex.I * (P.p j : ℂ) ^ 2 * b j) * M₀.adjugate (Fin.last N) j.castSucc) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [p2Ext, q2Ext, M₀, F, Fin.lastCases_last, Fin.lastCases_castSucc,
        borderedMatrix_apply_castSucc_castSucc, borderedMatrix_apply_castSucc_last]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      · ring
    rw [htop, hbot]
  have hsum_add :
      (∑ j : Fin N, ∑ k : Fin N,
        (Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k -
          Complex.I * ((P.p j + P.q k : ℝ) : ℂ)) * M₀.adjugate k.castSucc j.castSucc) =
      (∑ j : Fin N, ∑ k : Fin N,
        (Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k) *
          M₀.adjugate k.castSucc j.castSucc) +
      (∑ j : Fin N, ∑ k : Fin N, -Complex.I * (P.p j : ℂ) * M₀.adjugate k.castSucc j.castSucc) +
      (∑ j : Fin N, ∑ k : Fin N, -Complex.I * (P.q k : ℂ) * M₀.adjugate k.castSucc j.castSucc) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [sub_eq_add_neg _ (Complex.I * _), neg_mul_eq_neg_mul]
  rw [hsum_pq2, hp2_col, hq2_row, hdbl1, hdbl2, hright, hsplit, hsum_add]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (∑ k : Fin N, Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k *
          M₀.adjugate k.castSucc j.castSucc) +
        Complex.I * (P.p j : ℂ) ^ 2 * b j * M₀.adjugate (Fin.last N) j.castSucc +
        -Complex.I * (P.q j : ℂ) ^ 2 * a j * M₀.adjugate j.castSucc (Fin.last N) +
        -Complex.I * (P.p j : ℂ) ^ 2 * b j * M₀.adjugate (Fin.last N) j.castSucc +
        Complex.I * (P.q j : ℂ) ^ 2 * a j * M₀.adjugate j.castSucc (Fin.last N) +
        (∑ k : Fin N, -Complex.I * (P.p j : ℂ) * M₀.adjugate k.castSucc j.castSucc) +
        ∑ k : Fin N, -Complex.I * (P.q k : ℂ) * M₀.adjugate k.castSucc j.castSucc
      = (∑ k : Fin N, Complex.I * (((P.p j : ℝ) ^ 2 - (P.q k : ℝ) ^ 2 : ℝ) : ℂ) * F j k *
            M₀.adjugate k.castSucc j.castSucc) +
          (∑ k : Fin N, -Complex.I * (P.p j : ℂ) * M₀.adjugate k.castSucc j.castSucc) +
          ∑ k : Fin N, -Complex.I * (P.q k : ℂ) * M₀.adjugate k.castSucc j.castSucc := by ring
    _ = _ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private theorem det_matrixG_eq_neg_bordered {N : ℕ} [NeZero N] (P : NPhaseParams N) (x t : ℂ) :
    (matrixG P x t).det =
      -(borderedMatrix (matrixF P x t) (fun _ ↦ 1) (Pi.single 0 1)).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact det_updateRow_zero_eq_neg_det_borderedMatrix (matrixF P x t) (fun _ ↦ 1)

/-- Spatial derivative `(2.9b)` of `|G(x, t)|`:
`|G|_x = -i (μ |G| - |F(q; e_1)|)`. -/
theorem hasDerivAt_det_matrixG_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (matrixG P s t).det)
      (-Complex.I * ((muTotal P : ℂ) * (matrixG P x t).det -
        (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det)) x := by
  have hG : (fun s : ℝ ↦ (matrixG P s t).det) =
      fun s : ℝ ↦ -(borderedMatrix (matrixF P s t) (fun _ ↦ 1) (Pi.single 0 1)).det :=
    funext fun s ↦ det_matrixG_eq_neg_bordered P s t
  rw [hG]
  have hb := (hasDerivAt_det_borderedMatrix_F_x hP (fun _ ↦ 1) (Pi.single 0 1) x t).neg
  convert hb using 1
  have hp0 : (fun j : Fin N ↦ (P.p j : ℂ) * (Pi.single 0 1 : Fin N → ℂ) j) = fun _ ↦ 0 := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp [hP.p_zero]
    · simp [hj]
  rw [hp0, det_borderedMatrix_right_zero, det_doubleBorderedMatrix_eq_zero_of_row_eq,
    det_matrixG_eq_neg_bordered]
  simp only [mul_one]
  ring

/-- Temporal derivative `(2.9a)` of `|G(x, t)|`:
`|G|_t = i ∑_j (p_j^2 - q_j^2) |G| - i |F(Q; e_1)| - i |F(q, 1; 1, e_1)|`. -/
theorem hasDerivAt_det_matrixG_t {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (matrixG P x s).det)
      (Complex.I * (∑ j : Fin N, (((P.p j : ℂ) ^ 2 - (P.q j : ℂ) ^ 2))) * (matrixG P x t).det -
        Complex.I * (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ) ^ 2)
          (Pi.single 0 1)).det -
        Complex.I * (doubleBorderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)
          (fun _ ↦ 1) (Pi.single 0 1)).det) t := by
  have hG : (fun s : ℝ ↦ (matrixG P x s).det) =
      fun s : ℝ ↦ -(borderedMatrix (matrixF P x s) (fun _ ↦ 1) (Pi.single 0 1)).det :=
    funext fun s ↦ det_matrixG_eq_neg_bordered P x s
  rw [hG]
  have hb := (hasDerivAt_det_borderedMatrix_F_t hP (fun _ ↦ 1) (Pi.single 0 1) x t).neg
  convert hb using 1
  have hp20 : (fun j : Fin N ↦ (P.p j : ℂ) ^ 2 * (Pi.single 0 1 : Fin N → ℂ) j) =
      fun _ ↦ 0 := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp [hP.p_zero]
    · simp [hj]
  rw [hp20, det_borderedMatrix_right_zero, det_doubleBorderedMatrix_eq_zero_of_row_eq,
    det_doubleBorderedMatrix_swap_rows, det_doubleBorderedMatrix_swap_cols,
    det_matrixG_eq_neg_bordered]
  simp only [mul_one]
  ring

/-- Second spatial derivative `(2.9c)` of `|G(x, t)|`:
`|G|_{xx} = -μ^2 |G| + 2 μ |F(q; e_1)| + |F(Q; e_1)| - |F(q, 1; 1, e_1)|`. -/
theorem hasDerivAt_det_matrixG_xx {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        -Complex.I * ((muTotal P : ℂ) * (matrixG P s t).det -
          (borderedMatrix (matrixF P s t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det))
      (-((muTotal P : ℂ) ^ 2) * (matrixG P x t).det +
        2 * (muTotal P : ℂ) *
          (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det +
        (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ) ^ 2) (Pi.single 0 1)).det -
        (doubleBorderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)
          (fun _ ↦ 1) (Pi.single 0 1)).det) x := by
  have h1 := (hasDerivAt_det_matrixG_x hP x t).const_mul (-Complex.I * (muTotal P : ℂ))
  have h2 := (hasDerivAt_det_borderedMatrix_F_x hP (fun k ↦ (P.q k : ℂ))
    (Pi.single 0 1) x t).const_mul Complex.I
  have hcomb :
      (fun s : ℝ ↦
        -Complex.I * ((muTotal P : ℂ) * (matrixG P s t).det -
          (borderedMatrix (matrixF P s t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det)) =
      fun s : ℝ ↦
        (-Complex.I * (muTotal P : ℂ)) * (matrixG P s t).det +
          Complex.I * (borderedMatrix (matrixF P s t) (fun k ↦ (P.q k : ℂ))
            (Pi.single 0 1)).det := by
    funext s; ring
  rw [hcomb]
  convert h1.add h2 using 1
  have hp0 : (fun j : Fin N ↦ (P.p j : ℂ) * (Pi.single 0 1 : Fin N → ℂ) j) = fun _ ↦ 0 := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp [hP.p_zero]
    · simp [hj]
  rw [hp0, det_borderedMatrix_right_zero, det_doubleBorderedMatrix_swap_cols]
  simp only [← sq]
  linear_combination
    (-((muTotal P : ℂ) ^ 2) * (matrixG P x t).det +
      2 * (muTotal P : ℂ) *
        (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det +
      (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ) ^ 2) (Pi.single 0 1)).det +
      (doubleBorderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)
        (Pi.single 0 1) (fun _ ↦ 1)).det) * Complex.I_sq

end

end

end Papers.arxiv_2302_05108
