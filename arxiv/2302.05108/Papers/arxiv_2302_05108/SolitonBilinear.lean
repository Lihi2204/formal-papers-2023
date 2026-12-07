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

public import Papers.arxiv_2302_05108.Solitons
public import Papers.arxiv_2302_05108.ConjugateDeterminants
public import Papers.arxiv_2302_05108.TauIdentities
public import Papers.arxiv_2302_05108.Multiphase
public import Papers.arxiv_2302_05108.PoleReduction
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rational `N`-Soliton Bilinear Equations, Pole Dynamics, and Defocusing Solitons

Formalizes Section 4.2 of Matsuno (`arXiv:2302.05108v2`):
- **Proposition 4.2 (`(4.7a)`–`(4.8b)`)**: Hirota bilinear equations `(4.8a)`–`(4.8b)`,
  `(4.7a)`, Hilbert PDE bridge, and lower-half-plane root factorization with UHP decay bounds.
- **Remark 4.2 (`(4.9)`–`(4.12)`)**: rational pole reduction as `k \to 0`, pole dynamics,
  and rational Calogero–Moser ODEs `(4.12)` (repaired index `l` in `(4.11)`, `preprintR.tex:624`).
- **Remark 4.3 (`(4.13)`–`(4.14)`)**: defocusing rational `N`-soliton, UHP nondegeneracy,
  and squared-modulus identity `(4.13a)`.

Main declarations: `soliton_hirota_bilinear_eq{1,2}`, `nSolitonSol_normSq_eq`,
`nSolitonSol_solves_fNNLS_of_hilbert`, `exists_solitonTauF_roots`,
`exists_norm_solitonTauFLogDeriv_le`, `integrableOn_deriv_solitonTauF_logDeriv`,
`rationalPoleAnsatz`, `remark4_2_rational_pole_dynamics`, `remark4_2_rational_calogero_moser`,
`tendsto_cotKernel{,Deriv}_zero`, `DefocSolitonParams`, `IsAdmissibleDefocSolitonParams`,
`defocNSolitonSol`, `defocSolitonTauF_ne_zero`, `defocNSolitonSol_normSq_eq`.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Polynomial MeasureTheory Filter Topology

public section

noncomputable section

/-! ### Proposition 4.2: Derivatives and Hirota bilinear equations `(4.8a)`–`(4.8b)` -/

private lemma cauchy_delta_eq {N : ℕ} (v : Fin N → ℝ)
    (hv : ∀ {j k : Fin N}, j ≠ k → v j - v k ≠ 0) (c : Fin N → ℂ) (x : ℂ) (j k : Fin N) :
    (if j = k then (1 : ℂ) else 0) = 1 - (Complex.I / 2) * ((v j : ℂ) - v k) *
      (if j = k then x + c j else -(2 * Complex.I) / ((v j - v k : ℝ) : ℂ)) := by
  by_cases hjk : j = k
  · subst hjk; simp
  · have hvn : ((v j - v k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv hjk)
    simp only [hjk, ↓reduceIte]; push_cast at hvn ⊢; field_simp [hvn]; rw [Complex.I_sq]; ring

private lemma sum_double_diff_adj {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ∑ j : Fin n, ∑ k : Fin n, (u j - u k) * F j k * F.adjugate k j = 0 := by
  rw [show (∑ j : Fin n, ∑ k : Fin n, (u j - u k) * F j k * F.adjugate k j) =
      (∑ j : Fin n, u j * ∑ k : Fin n, F j k * F.adjugate k j) -
        ∑ k : Fin n, u k * ∑ j : Fin n, F.adjugate k j * F j k from by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring]
  simp_rw [sum_mul_adjugate_apply F _ _, sum_adjugate_mul_apply F _ _]; simp

private lemma hasDerivAt_cauchyDiag_det_x {N : ℕ} (v : Fin N → ℝ)
    (hv : ∀ {j k : Fin N}, j ≠ k → v j - v k ≠ 0) (c : Fin N → ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Matrix.of fun j k : Fin N ↦
        if j = k then (y : ℂ) + c j else -(2 * Complex.I) / ((v j - v k : ℝ) : ℂ)).det)
      (-(borderedMatrix (Matrix.of fun j k : Fin N ↦
        if j = k then (x : ℂ) + c j else -(2 * Complex.I) / ((v j - v k : ℝ) : ℂ)) 1 1).det)
      x := by
  convert hasDerivAt_det fun j k : Fin N ↦ (by
    by_cases hjk : j = k
    · subst hjk; simpa using ((hasDerivAt_id' x).ofReal_comp.add_const (c j))
    · simpa [hjk] using hasDerivAt_const x _ :
        HasDerivAt (fun y : ℝ ↦ (Matrix.of fun j k : Fin N ↦ if j = k then (y : ℂ) + c j
          else -(2 * Complex.I) / ((v j - v k : ℝ) : ℂ)) j k) (if j = k then 1 else 0) x) using 1
  set F := Matrix.of fun j k : Fin N ↦
    if j = k then (x : ℂ) + c j else -(2 * Complex.I) / ((v j - v k : ℝ) : ℂ)
  rw [det_borderedMatrix, show (∑ j : Fin N, ∑ k : Fin N, (if j = k then (1 : ℂ) else 0) *
      F.adjugate k j) = (∑ j : Fin N, ∑ k : Fin N, F.adjugate k j) - (Complex.I / 2) *
      ∑ j : Fin N, ∑ k : Fin N, ((v j : ℂ) - v k) * F j k * F.adjugate k j from by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      dsimp [F]; rw [cauchy_delta_eq v hv c (x : ℂ) j k]; ring, sum_double_diff_adj]
  simp [mul_one]

private lemma hasDerivAt_solitonMatrixF_x {N : ℕ} [NeZero N] (S : SolitonParams N)
    (j k : Fin N) (x t : ℝ) : HasDerivAt (fun y : ℝ ↦ solitonMatrixF S (y : ℂ) (t : ℂ) j k)
      (if j = k then 1 else 0) x := by
  by_cases hjk : j = k
  · subst hjk; simpa [solitonMatrixF_apply, solitonXi_apply] using
      ((((hasDerivAt_id' x).ofReal_comp.sub_const ((S.v j : ℂ) * t)).sub_const
        (S.x0 j : ℂ)).add_const (if j = 0 then Complex.I * (S.ρ : ℂ) else 0))
  · simpa [solitonMatrixF_apply, hjk] using hasDerivAt_const x _

private lemma hasDerivAt_solitonMatrixF_t {N : ℕ} [NeZero N] (S : SolitonParams N)
    (j k : Fin N) (x t : ℝ) : HasDerivAt (fun s : ℝ ↦ solitonMatrixF S (x : ℂ) (s : ℂ) j k)
      (if j = k then -(S.v j : ℂ) else 0) t := by
  by_cases hjk : j = k
  · subst hjk; simpa [solitonMatrixF_apply, solitonXi_apply] using
      (((hasDerivAt_const t (x : ℂ)).sub ((hasDerivAt_id' t).ofReal_comp.const_mul
        (S.v j : ℂ))).sub_const (S.x0 j : ℂ)).add_const
        (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)
  · simpa [solitonMatrixF_apply, hjk] using hasDerivAt_const t _

private lemma soliton_neg_v_delta_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℂ) (j k : Fin N) :
    (if j = k then -(S.v j : ℂ) else 0) = -((S.v j : ℂ) + (S.v k : ℂ)) / 2 +
      (Complex.I / 4) * ((S.v j : ℂ) ^ 2 - (S.v k : ℂ) ^ 2) * solitonMatrixF S x t j k := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, sub_self, mul_zero, zero_mul, add_zero]; ring
  · have hv : ((S.v j - S.v k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero hjk)
    rw [solitonMatrixF_apply]; simp only [hjk, ↓reduceIte]
    push_cast at hv ⊢; field_simp [hv]; rw [Complex.I_sq]; ring

private lemma sum_bordered_adjugate_last {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (a b c : Fin n → ℂ) :
    (∑ j : Fin n, c j * (borderedMatrix F a b).adjugate (Fin.last n) j.castSucc =
      (borderedMatrix F a c).det) ∧
    (∑ k : Fin n, c k * (borderedMatrix F a b).adjugate k.castSucc (Fin.last n) =
      (borderedMatrix F c b).det) := by
  have hadjR (j : Fin n) : (borderedMatrix F a b).adjugate (Fin.last n) j.castSucc =
      (borderedMatrix F a (Pi.single j 1)).det := by
    rw [← Matrix.transpose_apply (borderedMatrix F a b).adjugate, Matrix.adjugate_transpose,
      Matrix.adjugate_apply, ← Matrix.det_transpose]; congr 1; ext u v
    refine Fin.lastCases ?_ (fun _ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) v <;>
      simp [Pi.single_apply]
  have hadjC (k : Fin n) : (borderedMatrix F a b).adjugate k.castSucc (Fin.last n) =
      (borderedMatrix F (Pi.single k 1) b).det := by
    rw [Matrix.adjugate_apply]; congr 1; ext u v
    refine Fin.lastCases ?_ (fun _ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) v <;>
      simp [Pi.single_apply]
  constructor <;> (
    simp only [hadjR, hadjC, det_borderedMatrix, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Pi.single_apply]; ring)

private lemma sum_bordered_double_diff_adj {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (a b u : Fin n → ℂ) : ∑ j : Fin n, ∑ k : Fin n,
      (u j - u k) * F j k * (borderedMatrix F a b).adjugate k.castSucc j.castSucc =
      (borderedMatrix F (fun k ↦ u k * a k) b).det -
        (borderedMatrix F a (fun j ↦ u j * b j)).det := by
  let M₀ := borderedMatrix F a b; let uExt : Fin (n + 1) → ℂ := Fin.lastCases 0 u
  have htot := sum_double_diff_adj M₀ uExt; rw [Fin.sum_univ_castSucc] at htot
  simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib] at htot
  have h1 : ∑ j : Fin n, (uExt j.castSucc - uExt (Fin.last n)) * M₀ j.castSucc (Fin.last n) *
      M₀.adjugate (Fin.last n) j.castSucc = (borderedMatrix F a (fun j ↦ u j * b j)).det := by
    rw [← (sum_bordered_adjugate_last F a b (fun j ↦ u j * b j)).1]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [uExt, M₀]
  have h2 : ∑ k : Fin n, (uExt (Fin.last n) - uExt k.castSucc) * M₀ (Fin.last n) k.castSucc *
      M₀.adjugate k.castSucc (Fin.last n) = -(borderedMatrix F (fun k ↦ u k * a k) b).det := by
    rw [← (sum_bordered_adjugate_last F a b (fun k ↦ u k * a k)).2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [uExt, M₀]
  have h3 : ∑ j : Fin n, ∑ k : Fin n, (uExt j.castSucc - uExt k.castSucc) *
      M₀ j.castSucc k.castSucc * M₀.adjugate k.castSucc j.castSucc = ∑ j : Fin n, ∑ k : Fin n,
      (u j - u k) * F j k * M₀.adjugate k.castSucc j.castSucc :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp [uExt, M₀]
  rw [h1, h2, h3] at htot; simp only [sub_self, zero_mul, add_zero, uExt] at htot
  linear_combination htot

private lemma hasDerivAt_borderedMatrix_det {N : ℕ} (F : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (F' : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N → ℂ) (s₀ : ℝ)
    (hF : ∀ j k : Fin N, HasDerivAt (fun s ↦ F s j k) (F' j k) s₀) :
    HasDerivAt (fun s : ℝ ↦ (borderedMatrix (F s) a b).det) (∑ j : Fin N, ∑ k : Fin N,
      F' j k * (borderedMatrix (F s₀) a b).adjugate k.castSucc j.castSucc) s₀ := by
  let M' := borderedMatrix F' 0 0
  have hM (u v : Fin (N + 1)) :
      HasDerivAt (fun s : ℝ ↦ borderedMatrix (F s) a b u v) (M' u v) s₀ := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) u <;> refine Fin.lastCases ?_ (fun k ↦ ?_) v <;>
      simp only [M', borderedMatrix_apply_last_last, borderedMatrix_apply_last_castSucc,
        borderedMatrix_apply_castSucc_last, borderedMatrix_apply_castSucc_castSucc, Pi.zero_apply]
    exacts [hasDerivAt_const s₀ 0, hasDerivAt_const s₀ (a k), hasDerivAt_const s₀ (b j), hF j k]
  convert hasDerivAt_det hM using 1
  rw [Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]; simp [M']

private lemma det_doubleBorderedMatrix_eq_adj_sum {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (a b u w : Fin n → ℂ) :
    (doubleBorderedMatrix F a u b w).det = -∑ j : Fin n, ∑ k : Fin n,
      (borderedMatrix F a b).adjugate k.castSucc j.castSucc * w j * u k := by
  rw [doubleBorderedMatrix_def, det_borderedMatrix, Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]; simp

private lemma sum_delta_soliton_mul {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℂ) (G : Fin N → Fin N → ℂ) :
    (∑ j : Fin N, ∑ k : Fin N, (if j = k then (1 : ℂ) else 0) * G j k) =
      ∑ j : Fin N, ∑ k : Fin N, G j k - (Complex.I / 2) * ∑ j : Fin N, ∑ k : Fin N,
        ((S.v j : ℂ) - (S.v k : ℂ)) * solitonMatrixF S x t j k * G j k := by
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hd := cauchy_delta_eq S.v (fun {a b} hab ↦ hS.v_sub_v_ne_zero hab)
    (fun a ↦ -(S.v a : ℂ) * t - (S.x0 a : ℂ) + if a = 0 then Complex.I * (S.ρ : ℂ) else 0) x j k
  rw [show solitonMatrixF S x t j k = if j = k then x + (-(S.v j : ℂ) * t - (S.x0 j : ℂ) +
      if j = 0 then Complex.I * (S.ρ : ℂ) else 0)
      else -(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ) from by
    rw [solitonMatrixF_apply, solitonXi_apply]; split_ifs <;> ring, hd]; ring

private lemma sum_neg_v_delta_soliton_mul {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℂ) (G : Fin N → Fin N → ℂ) :
    (∑ j : Fin N, ∑ k : Fin N, (if j = k then -(S.v j : ℂ) else 0) * G j k) =
      (-(1 / 2 : ℂ) * ∑ j : Fin N, ∑ k : Fin N, G j k * (S.v j : ℂ) * 1 +
        -(1 / 2 : ℂ) * ∑ j : Fin N, ∑ k : Fin N, G j k * 1 * (S.v k : ℂ)) +
      (Complex.I / 4) * ∑ j : Fin N, ∑ k : Fin N,
        ((S.v j : ℂ) ^ 2 - (S.v k : ℂ) ^ 2) * solitonMatrixF S x t j k * G j k := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [soliton_neg_v_delta_eq hS x t j k]; ring

/-- Spatial derivative of a singly bordered `N`-soliton determinant `|\tilde F(a; b)|`. -/
theorem hasDerivAt_det_borderedMatrix_soliton_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (a b : Fin N → ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (borderedMatrix (solitonMatrixF S (y : ℂ) (t : ℂ)) a b).det)
      (-(doubleBorderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          a (fun _ ↦ 1) b (fun _ ↦ 1)).det + (Complex.I / 2) * (borderedMatrix
          (solitonMatrixF S (x : ℂ) (t : ℂ)) a (fun j ↦ (S.v j : ℂ) * b j)).det -
        (Complex.I / 2) * (borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          (fun k ↦ (S.v k : ℂ) * a k) b).det) x := by
  set F := solitonMatrixF S (x : ℂ) (t : ℂ)
  convert hasDerivAt_borderedMatrix_det (fun y ↦ solitonMatrixF S (y : ℂ) (t : ℂ))
    (Matrix.of fun j k ↦ if j = k then 1 else 0) a b x
    fun j k ↦ hasDerivAt_solitonMatrixF_x S j k x t using 1
  simp_rw [Matrix.of_apply]; rw [sum_delta_soliton_mul hS (x : ℂ) (t : ℂ) _,
    sum_bordered_double_diff_adj, det_doubleBorderedMatrix_eq_adj_sum F a b (fun _ ↦ 1)
    (fun _ ↦ 1)]; simp only [mul_one, neg_neg]; ring

/-- Temporal derivative of a singly bordered `N`-soliton determinant `|\tilde F(a; b)|`. -/
theorem hasDerivAt_det_borderedMatrix_soliton_t {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (a b : Fin N → ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (borderedMatrix (solitonMatrixF S (x : ℂ) (s : ℂ)) a b).det)
      ((1 / 2 : ℂ) * ((doubleBorderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
            a (fun _ ↦ 1) b (fun j ↦ (S.v j : ℂ))).det + (doubleBorderedMatrix
            (solitonMatrixF S (x : ℂ) (t : ℂ)) a (fun k ↦ (S.v k : ℂ)) b (fun _ ↦ 1)).det) -
        (Complex.I / 4) * (borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          a (fun j ↦ (S.v j : ℂ) ^ 2 * b j)).det + (Complex.I / 4) * (borderedMatrix
          (solitonMatrixF S (x : ℂ) (t : ℂ)) (fun k ↦ (S.v k : ℂ) ^ 2 * a k) b).det) t := by
  set F := solitonMatrixF S (x : ℂ) (t : ℂ)
  convert hasDerivAt_borderedMatrix_det (fun s ↦ solitonMatrixF S (x : ℂ) (s : ℂ))
    (Matrix.of fun j k ↦ if j = k then -(S.v j : ℂ) else 0) a b t
    fun j k ↦ hasDerivAt_solitonMatrixF_t S j k x t using 1
  simp_rw [Matrix.of_apply]; rw [sum_neg_v_delta_soliton_mul hS (x : ℂ) (t : ℂ) _,
    sum_bordered_double_diff_adj, det_doubleBorderedMatrix_eq_adj_sum F a b (fun _ ↦ 1)
    (fun j ↦ (S.v j : ℂ)), det_doubleBorderedMatrix_eq_adj_sum F a b (fun k ↦ (S.v k : ℂ))
    (fun _ ↦ 1)]; ring

private lemma det_doubleBorderedMatrix_eq_zero_of_row_eq {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a c d : Fin n → ℂ) :
    (doubleBorderedMatrix D a a c d).det = 0 :=
  Matrix.det_zero_of_row_eq (i := (Fin.last n).castSucc) (j := Fin.last (n + 1))
    (Fin.ne_of_lt (Fin.castSucc_lt_last _)) (funext fun k ↦ by
      refine Fin.lastCases ?_ (fun k₀ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) k₀) k <;>
        simp [doubleBorderedMatrix_def])

private lemma det_doubleBorderedMatrix_swap_rows {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n → ℂ) :
    (doubleBorderedMatrix D a b c d).det = -(doubleBorderedMatrix D b a c d).det := by
  let σ := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last _)
  have hsw (k : Fin n) : σ k.castSucc.castSucc = k.castSucc.castSucc :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ (Fin.castSucc_lt_last k).ne (Fin.castSucc_inj.mp h))
      (Fin.ne_of_lt (Fin.castSucc_lt_last k.castSucc))
  rw [show doubleBorderedMatrix D a b c d = (doubleBorderedMatrix D b a c d).submatrix σ id
      from by ext i j; simp only [Matrix.submatrix_apply, id_eq]
              refine Fin.lastCases ?_ (fun i₀ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) i₀) i <;>
                refine Fin.lastCases ?_ (fun j₀ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) j₀) j <;>
                simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hsw,
                  doubleBorderedMatrix_def], Matrix.det_permute, Equiv.Perm.sign_swap hne]; simp

/-- First-order spatial derivative `\tilde f_x = -|\tilde F({\bf 1}; {\bf 1})|`. -/
theorem hasDerivAt_solitonTauF_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ))
      (-(borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ)) (fun _ ↦ 1) (fun _ ↦ 1)).det) x := by
  let c : Fin N → ℂ := fun j ↦ -(S.v j : ℂ) * t - (S.x0 j : ℂ) +
    if j = 0 then Complex.I * (S.ρ : ℂ) else 0
  have heq (y : ℝ) : solitonMatrixF S (y : ℂ) (t : ℂ) = Matrix.of fun j k : Fin N ↦
      if j = k then (y : ℂ) + c j else -(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ) := by
    ext j k; simp only [solitonMatrixF_apply, solitonXi_apply, Matrix.of_apply, c]
    split_ifs <;> ring
  simpa only [solitonTauF_def, ← heq, show (1 : Fin N → ℂ) = fun _ ↦ 1 from rfl] using
    hasDerivAt_cauchyDiag_det_x S.v (fun {a b} hab ↦ hS.v_sub_v_ne_zero hab) c x

/-- First-order temporal derivative `\tilde f_t` (Proposition 4.2). -/
theorem hasDerivAt_solitonTauF_t {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ solitonTauF S (x : ℂ) (s : ℂ)) ((1 / 2 : ℂ) *
      ((borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ)) (fun _ ↦ 1) (fun j ↦ (S.v j : ℂ))).det
      + (borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ)) (fun k ↦ (S.v k : ℂ))
        (fun _ ↦ 1)).det)) t := by
  simp only [solitonTauF_def]
  convert hasDerivAt_det fun j k ↦ hasDerivAt_solitonMatrixF_t S j k x t
  rw [sum_neg_v_delta_soliton_mul hS (x : ℂ) (t : ℂ) _, sum_double_diff_adj, mul_zero, add_zero,
    det_borderedMatrix, det_borderedMatrix]; ring

/-- Second-order spatial derivative `\tilde f_{xx}`. -/
theorem hasDerivAt_solitonTauF_xx {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y)
      (-(Complex.I / 2) * ((borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ)) (fun _ ↦ 1)
          (fun j ↦ (S.v j : ℂ))).det - (borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          (fun k ↦ (S.v k : ℂ)) (fun _ ↦ 1)).det)) x := by
  rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y) = fun y : ℝ ↦
      -(borderedMatrix (solitonMatrixF S (y : ℂ) (t : ℂ)) (fun _ ↦ 1) (fun _ ↦ 1)).det from
    funext fun y ↦ (hasDerivAt_solitonTauF_x hS y t).deriv]
  have hd := (hasDerivAt_det_borderedMatrix_soliton_x hS (fun _ ↦ 1) (fun _ ↦ 1) x t).neg
  rw [det_doubleBorderedMatrix_eq_zero_of_row_eq, neg_zero, zero_add] at hd
  convert hd using 1; simp only [mul_one]; ring

private lemma solitonTauG_eq_neg_bordered {N : ℕ} (S : SolitonParams (N + 1)) (x t : ℂ) :
    solitonTauG S x t =
      solitonG0 S * -(borderedMatrix (solitonMatrixF S x t) (fun _ ↦ 1) (Pi.single 0 1)).det := by
  rw [solitonTauG_def, solitonMatrixG_def, det_updateRow_zero_eq_neg_det_borderedMatrix]

private lemma bordered_mul_v_single_zero_det {N : ℕ} [NeZero N]
    (F : Matrix (Fin N) (Fin N) ℂ) (a p : Fin N → ℂ) (hp0 : p 0 = 0) :
    (borderedMatrix F a (fun j ↦ p j * (Pi.single 0 (1 : ℂ) : Fin N → ℂ) j)).det = 0 := by
  rw [show (fun j : Fin N ↦ p j * (Pi.single (0 : Fin N) (1 : ℂ) : Fin N → ℂ) j) = 0 from
    funext fun j ↦ by by_cases hj : j = 0 <;> simp [hj, hp0], det_borderedMatrix]; simp

/-- First-order spatial derivative `\tilde g_x` (Proposition 4.2). -/
theorem hasDerivAt_solitonTauG_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ))
      (solitonG0 S * ((Complex.I / 2) * (borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
        (fun k ↦ (S.v k : ℂ)) (Pi.single 0 1)).det)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [show (fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ)) = fun y : ℝ ↦ solitonG0 S *
      -(borderedMatrix (solitonMatrixF S (y : ℂ) (t : ℂ)) (fun _ ↦ 1) (Pi.single 0 1)).det from
    funext fun y ↦ solitonTauG_eq_neg_bordered S _ _]
  have hd := ((hasDerivAt_det_borderedMatrix_soliton_x hS (fun _ ↦ 1)
    (Pi.single 0 1) x t).neg).const_mul (solitonG0 S)
  rw [det_doubleBorderedMatrix_eq_zero_of_row_eq,
    bordered_mul_v_single_zero_det _ _ _ (by simp [hS.v_zero])] at hd
  convert hd using 1; simp only [mul_one]; ring

/-- First-order temporal derivative of `\tilde g(x, t) = \tilde g_0 |\tilde G|`. -/
theorem hasDerivAt_solitonTauG_t {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ solitonTauG S (x : ℂ) (s : ℂ))
      (solitonG0 S * (-(Complex.I / 4) * (borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          (fun k ↦ (S.v k : ℂ) ^ 2) (Pi.single 0 1)).det +
        (1 / 2 : ℂ) * (doubleBorderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          (fun k ↦ (S.v k : ℂ)) (fun _ ↦ 1) (Pi.single 0 1) (fun _ ↦ 1)).det)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [show (fun s : ℝ ↦ solitonTauG S (x : ℂ) (s : ℂ)) = fun s : ℝ ↦ solitonG0 S *
      -(borderedMatrix (solitonMatrixF S (x : ℂ) (s : ℂ)) (fun _ ↦ 1) (Pi.single 0 1)).det from
    funext fun s ↦ solitonTauG_eq_neg_bordered S _ _]
  have hd := ((hasDerivAt_det_borderedMatrix_soliton_t hS (fun _ ↦ 1)
    (Pi.single 0 1) x t).neg).const_mul (solitonG0 S)
  rw [bordered_mul_v_single_zero_det _ _ _ (by simp [hS.v_zero]),
    det_doubleBorderedMatrix_eq_zero_of_row_eq,
    det_doubleBorderedMatrix_swap_rows _ (fun _ ↦ 1) (fun k ↦ (S.v k : ℂ))] at hd
  convert hd using 1; simp only [mul_one]; ring

/-- Second-order spatial derivative of `\tilde g(x, t) = \tilde g_0 |\tilde G|`. -/
theorem hasDerivAt_solitonTauG_xx {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauG S (z : ℂ) (t : ℂ)) y)
      (solitonG0 S * ((1 / 4 : ℂ) * (borderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          (fun k ↦ (S.v k : ℂ) ^ 2) (Pi.single 0 1)).det -
        (Complex.I / 2) * (doubleBorderedMatrix (solitonMatrixF S (x : ℂ) (t : ℂ))
          (fun k ↦ (S.v k : ℂ)) (fun _ ↦ 1) (Pi.single 0 1) (fun _ ↦ 1)).det)) x := by
  rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauG S (z : ℂ) (t : ℂ)) y) = fun y : ℝ ↦
      solitonG0 S * ((Complex.I / 2) * (borderedMatrix (solitonMatrixF S (y : ℂ) (t : ℂ))
        (fun k ↦ (S.v k : ℂ)) (Pi.single 0 1)).det) from
    funext fun y ↦ (hasDerivAt_solitonTauG_x hS y t).deriv]
  have hd := ((hasDerivAt_det_borderedMatrix_soliton_x hS (fun k ↦ (S.v k : ℂ))
    (Pi.single 0 1) x t).const_mul (Complex.I / 2)).const_mul (solitonG0 S)
  rw [bordered_mul_v_single_zero_det _ _ _ (by simp [hS.v_zero]), show (fun k : Fin N ↦
    (S.v k : ℂ) * (S.v k : ℂ)) = fun k ↦ (S.v k : ℂ) ^ 2 from funext fun k ↦ (sq _).symm] at hd
  convert hd using 1; linear_combination (1 / 4 : ℂ) * solitonG0 S * (borderedMatrix
    (solitonMatrixF S (x : ℂ) (t : ℂ)) (fun k ↦ (S.v k : ℂ) ^ 2) (Pi.single 0 1)).det * I_sq

/-- First Hirota bilinear equation `(4.8a)` of Proposition 4.2 for the rational `N`-soliton:
`{\rm i} D_t \tilde g \cdot \tilde f = D_x^2 \tilde g \cdot \tilde f`. -/
theorem soliton_hirota_bilinear_eq1 {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    Complex.I * hirotaDt (solitonTauG S (x : ℂ) (t : ℂ)) (solitonTauF S (x : ℂ) (t : ℂ))
        (deriv (fun s : ℝ ↦ solitonTauG S (x : ℂ) (s : ℂ)) t)
        (deriv (fun s : ℝ ↦ solitonTauF S (x : ℂ) (s : ℂ)) t) =
      hirotaDxx (solitonTauG S (x : ℂ) (t : ℂ)) (solitonTauF S (x : ℂ) (t : ℂ))
        (deriv (fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ)) x)
        (deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauG S (z : ℂ) (t : ℂ)) y) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y) x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [hirotaDt_def, hirotaDxx_def, (hasDerivAt_solitonTauG_t hS x t).deriv,
    (hasDerivAt_solitonTauF_t hS x t).deriv, (hasDerivAt_solitonTauG_xx hS x t).deriv,
    (hasDerivAt_solitonTauG_x hS x t).deriv, (hasDerivAt_solitonTauF_x hS x t).deriv,
    (hasDerivAt_solitonTauF_xx hS x t).deriv, solitonTauF_def, solitonTauG_eq_neg_bordered]
  set F := solitonMatrixF S (x : ℂ) (t : ℂ)
  linear_combination I * solitonG0 S * (det_doubleBorderedMatrix_mul_det F (fun j ↦ (S.v j : ℂ))
    (fun _ ↦ 1) (Pi.single 0 1) (fun _ ↦ 1)) - (1 / 4 : ℂ) * solitonG0 S * F.det *
    (borderedMatrix F (fun k ↦ (S.v k : ℂ) ^ 2) (Pi.single 0 1)).det * I_sq

private lemma star_det_eq_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    star M.det = (Mᵀ.map (starRingEnd ℂ)).det := by
  rw [Complex.star_def, RingHom.map_det, ← Matrix.det_transpose]; rfl

/-- Second Hirota bilinear equation `(4.8b)` for real `x, t`. -/
theorem soliton_hirota_bilinear_eq2 {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    Complex.I * hirotaDx (star (solitonTauF S (x : ℂ) (t : ℂ))) (solitonTauF S (x : ℂ) (t : ℂ))
        (deriv (fun y : ℝ ↦ star (solitonTauF S (y : ℂ) (t : ℂ))) x)
        (deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x) =
      -star (solitonTauG S (x : ℂ) (t : ℂ)) * solitonTauG S (x : ℂ) (t : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  set F := solitonMatrixF S (x : ℂ) (t : ℂ); let u : Fin (m + 1) → ℂ := F.adjugate *ᵥ 1
  have hF_conj (j k : Fin (m + 1)) : F j k - starRingEnd ℂ (F k j) =
      if j = 0 ∧ k = 0 then 2 * I * (S.ρ : ℂ) else 0 := by
    simp only [F, solitonMatrixF_apply, solitonXi_apply]; by_cases hjk : j = k
    · subst hjk; by_cases hj : j = 0 <;> simp [hj]; ring
    · simp only [hjk, Ne.symm hjk, show ¬(j = 0 ∧ k = 0) from fun h ↦ hjk (h.1.trans h.2.symm),
        ↓reduceIte, map_div₀, map_neg, map_mul, conj_ofNat, conj_I, conj_ofReal, mul_neg, neg_neg]
      push_cast; rw [show (S.v k : ℂ) - S.v j = -(S.v j - S.v k) by ring, div_neg]; ring
  have hfx : deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x = ∑ k : Fin (m + 1), u k := by
    rw [(hasDerivAt_solitonTauF_x hS x t).deriv, det_borderedMatrix, Finset.sum_comm]
    simp only [mul_one, neg_neg, u, mulVec, dotProduct, Pi.one_apply]; rfl
  have hFu (j : Fin (m + 1)) : (∑ k : Fin (m + 1), F j k * u k) = F.det := by
    simpa [mulVec, dotProduct, Matrix.one_apply, u] using congr_fun (show F *ᵥ (F.adjugate *ᵥ 1) =
      (F.det • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *ᵥ 1 by
      rw [mulVec_mulVec, mul_adjugate]) j
  have hdiff : deriv (fun y : ℝ ↦ star (solitonTauF S (y : ℂ) (t : ℂ))) x *
        solitonTauF S (x : ℂ) (t : ℂ) - star (solitonTauF S (x : ℂ) (t : ℂ)) *
        deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x = 2 * I * (S.ρ : ℂ) * star (u 0) * u 0
      := by
    rw [(hasDerivAt_solitonTauF_x hS x t).star.deriv, ← (hasDerivAt_solitonTauF_x hS x t).deriv,
      hfx, star_sum, solitonTauF_def, Finset.sum_mul, Finset.mul_sum,
      show (∑ j, star (u j) * F.det) = ∑ j, ∑ k, star (u j) * F j k * u k from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← hFu j, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      show (∑ k, star F.det * u k) = ∑ j, ∑ k, star (u j) * starRingEnd ℂ (F k j) * u k from by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hs := congrArg (starRingEnd ℂ) (hFu j)
        simp only [map_sum, map_mul, ← Complex.star_def] at hs; rw [← hs, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.star_def]; ring]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ by
        have h := hF_conj j k; simp only [hj, false_and, ↓reduceIte] at h
        linear_combination star (u j) * u k * h) (by simp),
      Finset.sum_eq_single 0 (fun k _ hk ↦ by
        have h := hF_conj 0 k; simp only [hk, and_false, ↓reduceIte] at h
        linear_combination star (u 0) * u k * h) (by simp)]
    have h := hF_conj 0 0; simp only [and_self, ↓reduceIte] at h
    linear_combination star (u 0) * u 0 * h
  have hG_star : star (u 0) = (solitonMatrixG S (x : ℂ) (t : ℂ)).det := by
    rw [show u 0 = (F.updateCol 0 (fun _ ↦ 1)).det from by
        rw [show F.updateCol 0 (fun _ ↦ 1) = (Fᵀ.updateRow 0 (fun _ ↦ 1))ᵀ from Matrix.ext fun _ k
            ↦ by by_cases hk : k = 0 <;> simp [hk], det_transpose,
          det_updateRow_zero_eq_neg_det_borderedMatrix, det_borderedMatrix, Finset.sum_comm]
        simp [Pi.single_apply, ← adjugate_transpose, u, mulVec, dotProduct],
      star_det_eq_conjTranspose]; congr 1; ext j k
    simp only [map_apply, transpose_apply, updateCol_apply, solitonMatrixG_apply]
    by_cases hj : j = 0
    · simp [hj]
    · have hfc := hF_conj j k; simp only [hj, false_and, ↓reduceIte] at hfc ⊢
      exact (sub_eq_zero.mp hfc).symm
  have hg0_norm : star (solitonG0 S) * solitonG0 S = 2 * (S.ρ : ℂ) := by
    rw [Complex.star_def, ← normSq_eq_conj_mul_self, solitonG0_def, normSq_mul, normSq_mul,
      normSq_neg, normSq_I, one_mul, normSq_ofReal, mul_comm I, normSq_eq_norm_sq,
      norm_exp_ofReal_mul_I, one_pow, mul_one]
    exact_mod_cast Real.mul_self_sqrt (by linarith [hS.rho_pos])
  rw [hirotaDx_def, hdiff, solitonTauG_def, star_mul, ← hG_star, star_star]
  linear_combination 2 * (S.ρ : ℂ) * star (u 0) * u 0 * I_mul_I + u 0 * star (u 0) * hg0_norm

/-- Squared-modulus formula `(4.7a)` for the rational `N`-soliton solution. -/
theorem nSolitonSol_normSq_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    (Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) : ℂ) =
      -Complex.I * (deriv (fun y : ℝ ↦ star (solitonTauF S (y : ℂ) (t : ℂ))) x /
          star (solitonTauF S (x : ℂ) (t : ℂ)) -
        deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x / solitonTauF S (x : ℂ) (t : ℂ)) := by
  have hf_ne := solitonTauF_ne_zero hS x t; have hfs_ne := star_ne_zero.mpr hf_ne
  have h48b := soliton_hirota_bilinear_eq2 hS x t; rw [hirotaDx_def] at h48b
  rw [show (normSq (nSolitonSol S (x : ℂ) (t : ℂ)) : ℂ) = (star (solitonTauG S (x : ℂ) (t : ℂ)) *
      solitonTauG S (x : ℂ) (t : ℂ)) / (star (solitonTauF S (x : ℂ) (t : ℂ)) *
      solitonTauF S (x : ℂ) (t : ℂ)) from by
    rw [nSolitonSol_def, mul_comm, Complex.star_def, normSq_eq_conj_mul_self, map_div₀,
      ← Complex.star_def, div_mul_div_comm]; ring]
  field_simp [hf_ne, hfs_ne]; linear_combination h48b

/-- Hilbert-transform PDE bridge for the rational `N`-soliton `(4.7)` (Proposition 4.2). -/
theorem nSolitonSol_solves_fNNLS_of_hilbert {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {H : (ℝ → ℂ) → (ℝ → ℂ)} {x t : ℝ}
    (hH : deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z : ℝ ↦
          (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y) x =
      2 * Complex.I * deriv (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y / solitonTauF S (y : ℂ) (t : ℂ)) x) :
    fnnlsResidual H (fun y s : ℝ ↦ nSolitonSol S (y : ℂ) (s : ℂ)) x t = 0 := by
  let f := fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)
  let g := fun y : ℝ ↦ solitonTauG S (y : ℂ) (t : ℂ)
  have hbil := (prop2_1_bilinear_eq1 (f := f) (g := g) (fx := deriv f) (gx := deriv g)
    (ft := fun s ↦ solitonTauF S (x : ℂ) (s : ℂ)) (gt := fun s ↦ solitonTauG S (x : ℂ) (s : ℂ))
    (x := x) (t := t) (fxx := deriv (deriv f) x) (gxx := deriv (deriv g) x)
    (f_t := deriv (fun s : ℝ ↦ solitonTauF S (x : ℂ) (s : ℂ)) t)
    (g_t := deriv (fun s : ℝ ↦ solitonTauG S (x : ℂ) (s : ℂ)) t) (solitonTauF_ne_zero hS x t)
    rfl rfl (Filter.Eventually.of_forall fun y ↦
      (hasDerivAt_solitonTauF_x hS y t).differentiableAt.hasDerivAt)
    (hasDerivAt_solitonTauF_xx hS x t).differentiableAt.hasDerivAt
    (Filter.Eventually.of_forall fun y ↦
      (hasDerivAt_solitonTauG_x hS y t).differentiableAt.hasDerivAt)
    (hasDerivAt_solitonTauG_xx hS x t).differentiableAt.hasDerivAt
    (hasDerivAt_solitonTauF_t hS x t).differentiableAt.hasDerivAt
    (hasDerivAt_solitonTauG_t hS x t).differentiableAt.hasDerivAt).mpr
    (soliton_hirota_bilinear_eq1 hS x t)
  simp only [fnnlsResidual_apply]; rw [hH]; simp_rw [nSolitonSol_def] at *
  linear_combination hbil + 2 * (g x / f x) * deriv (fun y ↦ deriv f y / f y) x * I_sq

/-! ### Lower-half-plane root factorization and UHP logarithmic-derivative bounds -/

/-- Matrix polynomial in `ℂ[X]` whose determinant equals `solitonTauF S z (t : ℂ)`. -/
def solitonMatrixFPoly {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ[X] :=
  Matrix.of fun j k ↦ if j = k then Polynomial.X - Polynomial.C ((S.v j * t + S.x0 j : ℝ) : ℂ) +
    if j = 0 then Polynomial.C (Complex.I * (S.ρ : ℂ)) else 0
  else Polynomial.C (-(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ))
theorem solitonMatrixFPoly_def {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    solitonMatrixFPoly S t = Matrix.of fun j k ↦ if j = k then Polynomial.X - Polynomial.C
      ((S.v j * t + S.x0 j : ℝ) : ℂ) + if j = 0 then Polynomial.C (Complex.I * (S.ρ : ℂ)) else 0
    else Polynomial.C (-(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)) := by
  unfold solitonMatrixFPoly; rfl
@[simp] theorem solitonMatrixFPoly_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ)
    (j k : Fin N) : solitonMatrixFPoly S t j k = if j = k then Polynomial.X - Polynomial.C
      ((S.v j * t + S.x0 j : ℝ) : ℂ) + if j = 0 then Polynomial.C (Complex.I * (S.ρ : ℂ)) else 0
    else Polynomial.C (-(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)) := by
  unfold solitonMatrixFPoly; rfl

/-- Polynomial `solitonTauPoly S t : ℂ[X]` whose evaluation at `z` equals `solitonTauF S z t`. -/
def solitonTauPoly {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) : ℂ[X] :=
  (solitonMatrixFPoly S t).det
theorem solitonTauPoly_def {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    solitonTauPoly S t = (solitonMatrixFPoly S t).det := by unfold solitonTauPoly; rfl

theorem eval_solitonTauPoly {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) (z : ℂ) :
    (solitonTauPoly S t).eval z = solitonTauF S z (t : ℂ) := by
  rw [solitonTauPoly_def, ← coe_evalRingHom, RingHom.map_det, solitonTauF_def]; congr 1; ext j k
  simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom, solitonMatrixFPoly_apply,
    solitonMatrixF_apply, solitonXi_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, eval_add, eval_sub, eval_X, eval_C, ofReal_add, ofReal_mul]
    split_ifs <;> simp <;> ring
  · simp only [hjk, ↓reduceIte, eval_C]

private lemma solitonTauPoly_diag_rem {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    let d := Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) •
      ∏ i : Fin N, solitonMatrixFPoly S t ((1 : Equiv.Perm (Fin N)) i) i
    let r := ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
      Equiv.Perm.sign σ • ∏ i : Fin N, solitonMatrixFPoly S t (σ i) i
    d.Monic ∧ d.natDegree = N ∧ r.natDegree < N := by
  have hdiag (i : Fin N) : solitonMatrixFPoly S t i i = X + C
      (-((S.v i * t + S.x0 i : ℝ) : ℂ) + if i = 0 then I * (S.ρ : ℂ) else 0) := by
    simp only [solitonMatrixFPoly_apply, ↓reduceIte, map_add, map_neg]
    split_ifs <;> simp <;> ring
  have hm (i : Fin N) : (solitonMatrixFPoly S t i i).Monic := by rw [hdiag]; exact monic_X_add_C _
  have hd (i : Fin N) : (solitonMatrixFPoly S t i i).natDegree = 1 := by
    rw [hdiag]; exact natDegree_X_add_C _
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_one, one_smul, Equiv.Perm.coe_one, id_eq] using
      monic_prod_of_monic _ _ fun i _ ↦ hm i
  · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [natDegree_prod _ _ fun i _ ↦ (hm i).ne_zero]; simp_rw [hd]; simp
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun σ hσ ↦ ?_)
      (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) zero_lt_one)
    rcases not_forall.mp (fun hall ↦ (Finset.mem_erase.mp hσ).1 (Equiv.ext hall)) with ⟨i₀, hi₀⟩
    simp only [Equiv.Perm.coe_one, id_eq] at hi₀
    have hle (i : Fin N) : (solitonMatrixFPoly S t (σ i) i).natDegree ≤ 1 := by
      by_cases h : σ i = i
      · rw [h, hd]
      · rw [solitonMatrixFPoly_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; simp
    have hlt : (solitonMatrixFPoly S t (σ i₀) i₀).natDegree < 1 := by
      rw [solitonMatrixFPoly_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' hi₀]; simp
    exact Nat.le_pred_of_lt (lt_of_le_of_lt ((natDegree_smul_le _ _).trans (natDegree_prod_le
      Finset.univ _)) (lt_of_lt_of_eq (Finset.sum_lt_sum (fun i _ ↦ hle i)
        ⟨i₀, Finset.mem_univ i₀, hlt⟩) (by simp)))

theorem solitonTauPoly_monic {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    (solitonTauPoly S t).Monic := by
  have ⟨hm, hd, hr⟩ := solitonTauPoly_diag_rem S t
  rw [solitonTauPoly_def, det_apply,
    ← add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N)))]
  exact hm.add_of_left (degree_lt_degree (hd.symm ▸ hr))

theorem solitonTauPoly_natDegree {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    (solitonTauPoly S t).natDegree = N := by
  have ⟨_, hd, hr⟩ := solitonTauPoly_diag_rem S t
  rw [solitonTauPoly_def, det_apply,
    ← add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N))),
    natDegree_add_eq_left_of_natDegree_lt (hd.symm ▸ hr), hd]

/-- Lower-half-plane root factorization of `solitonTauF`: for every admissible `S` and real `t`,
`solitonTauF S z (t : ℂ)` factors as `∏ m : Fin N, (z - r m)` with `(r m).im < 0`. -/
theorem exists_solitonTauF_roots {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) :
    ∃ r : Fin N → ℂ, (∀ m : Fin N, (r m).im < 0) ∧
      ∀ z : ℂ, solitonTauF S z (t : ℂ) = ∏ m : Fin N, (z - r m) := by
  let p := solitonTauPoly S t; have hm := solitonTauPoly_monic S t
  have hsplits := IsAlgClosed.splits p
  have hcard : p.roots.toList.length = N := by
    rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, solitonTauPoly_natDegree]
  let r : Fin N → ℂ := fun m ↦ p.roots.toList[m.1]'(hcard.symm ▸ m.isLt)
  refine ⟨r, fun m ↦ ?_, fun z ↦ ?_⟩
  · by_contra! him
    have hroot : p.eval (r m) = 0 :=
      (mem_roots hm.ne_zero).mp (Multiset.mem_toList.mp (List.getElem_mem _))
    rw [eval_solitonTauPoly] at hroot; exact solitonTauF_ne_zero_of_im_nonneg hS him t hroot
  · have heq := hsplits.eq_prod_roots; rw [hm.leadingCoeff, map_one, one_mul] at heq
    have hl : p.roots.toList = List.ofFn r :=
      List.ext_getElem (by simp [hcard]) fun i _ _ ↦ by simp [r]
    rw [← eval_solitonTauPoly S t z]; change p.eval z = _
    rw [show p = ∏ m : Fin N, (X - C (r m)) from by
      conv_lhs => rw [heq, ← Multiset.coe_toList p.roots, hl]
      rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl]
    simp [eval_prod]

private lemma hasDerivAt_finset_prod_sub {N : ℕ} (r : Fin N → ℂ) (s : Finset (Fin N)) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∏ m ∈ s, (w - r m)) (∑ m ∈ s, ∏ l ∈ s.erase m, (z - r l)) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | @insert a s ha ih =>
    rw [show (fun w : ℂ ↦ ∏ m ∈ insert a s, (w - r m)) =
        fun w : ℂ ↦ (w - r a) * ∏ m ∈ s, (w - r m) from funext fun w ↦ prod_insert ha]
    convert ((hasDerivAt_id' z).sub_const (r a)).fun_mul ih using 1
    rw [sum_insert ha, erase_insert ha, one_mul, mul_sum]; congr 1
    exact sum_congr rfl fun m hm ↦ by rw [erase_insert_of_ne (by rintro rfl; exact ha hm),
      prod_insert (fun h ↦ ha (mem_of_mem_erase h))]

/-- Logarithmic derivative of `solitonTauF` and its real-axis derivative. -/
theorem deriv_solitonTauF_logDeriv_eq {N : ℕ} [NeZero N] {S : SolitonParams N} {t : ℝ}
    (r : Fin N → ℂ) (hr : ∀ m : Fin N, (r m).im < 0)
    (hfac : ∀ z : ℂ, solitonTauF S z (t : ℂ) = ∏ m : Fin N, (z - r m)) :
    (∀ z : ℂ, 0 ≤ z.im → deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z /
        solitonTauF S z (t : ℂ) = ∑ m : Fin N, (z - r m)⁻¹) ∧
    (∀ x : ℝ, deriv (fun y : ℝ ↦
        deriv (fun w : ℝ ↦ solitonTauF S (w : ℂ) (t : ℂ)) y / solitonTauF S (y : ℂ) (t : ℂ)) x =
        -∑ m : Fin N, ((x : ℂ) - r m)⁻¹ ^ 2) := by
  have hne (z : ℂ) (hz : 0 ≤ z.im) (m : Fin N) : z - r m ≠ 0 := fun h ↦ by
    have him := congrArg im h; simp only [sub_im, zero_im] at him; linarith [hr m]
  have hlog (z : ℂ) (hz : 0 ≤ z.im) : deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z /
      solitonTauF S z (t : ℂ) = ∑ m : Fin N, (z - r m)⁻¹ := by
    have hd := hasDerivAt_finset_prod_sub r Finset.univ z
    rw [show (fun w : ℂ ↦ ∏ m : Fin N, (w - r m)) = fun w ↦ solitonTauF S w (t : ℂ) from
      (funext hfac).symm] at hd
    rw [hd.deriv, hfac z, div_eq_iff (prod_ne_zero_iff.mpr fun m _ ↦ hne z hz m), sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← mul_prod_erase Finset.univ (fun l ↦ z - r l) (mem_univ m)]; field_simp [hne z hz m]
  refine ⟨hlog, fun x ↦ ?_⟩
  have hd (m : Fin N) : HasDerivAt (fun y : ℝ ↦ ((y : ℂ) - r m)⁻¹)
      (-((x : ℂ) - r m)⁻¹ ^ 2) x := (((hasDerivAt_id' x).ofReal_comp.sub_const (r m)).fun_inv
    (hne (x : ℂ) (by simp) m)).congr_deriv (by simp [inv_pow, div_eq_mul_inv])
  rw [show (fun y : ℝ ↦ deriv (fun w : ℝ ↦ solitonTauF S (w : ℂ) (t : ℂ)) y /
      solitonTauF S (y : ℂ) (t : ℂ)) = fun y : ℝ ↦ ∑ m : Fin N, ((y : ℂ) - r m)⁻¹ from by
    ext y; have hdc := hasDerivAt_finset_prod_sub r Finset.univ (y : ℂ)
    rw [show (fun w : ℂ ↦ ∏ m : Fin N, (w - r m)) = fun w ↦ solitonTauF S w (t : ℂ) from
      (funext hfac).symm] at hdc
    rw [hdc.comp_ofReal.deriv, ← hdc.deriv]; exact hlog (y : ℂ) (by simp),
    (HasDerivAt.fun_sum fun m _ ↦ hd m).deriv, sum_neg_distrib]

/-- Uniform upper-half-plane decay bound for `\tilde f_z / \tilde f`. -/
theorem exists_norm_solitonTauFLogDeriv_le {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im →
      ‖deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ)‖ ≤ C ∧
      ‖z‖ * ‖deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) z / solitonTauF S z (t : ℂ)‖ ≤ C := by
  rcases exists_solitonTauF_roots hS t with ⟨r, hr, hfac⟩
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun m ↦ -(r m).im)
  have hδ_pos : 0 < δ := (lt_inf'_iff _).mpr fun m _ ↦ neg_pos.mpr (hr m)
  refine ⟨max ((N : ℝ) * δ⁻¹) (∑ m : Fin N, (1 + ‖r m‖ * δ⁻¹)),
    le_trans (by positivity) (le_max_left _ _), fun z hz ↦ ?_⟩
  rw [(deriv_solitonTauF_logDeriv_eq r hr hfac).1 z hz]
  have him_le (m : Fin N) : δ ≤ ‖z - r m‖ := (inf'_le _ (mem_univ m)).trans
    (le_trans (by rw [sub_im]; exact le_trans (by linarith) (le_abs_self _)) (abs_im_le_norm _))
  refine ⟨le_trans (norm_sum_le _ _) (le_trans (sum_le_card_nsmul _ _ δ⁻¹ fun m _ ↦
    (norm_inv _).le.trans (inv_anti₀ hδ_pos (him_le m))) (by simp [nsmul_eq_mul])),
    le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg z)) ?_⟩
  rw [mul_sum]; refine le_trans (sum_le_sum fun m _ ↦ ?_) (le_max_right _ _)
  have hpos : 0 < ‖z - r m‖ := lt_of_lt_of_le hδ_pos (him_le m)
  calc ‖z‖ * ‖(z - r m)⁻¹‖ ≤ (‖z - r m‖ + ‖r m‖) * ‖z - r m‖⁻¹ := by
        rw [norm_inv]; exact mul_le_mul_of_nonneg_right
          (by simpa using norm_add_le (z - r m) (r m)) (by positivity)
    _ = 1 + ‖r m‖ * ‖z - r m‖⁻¹ := by field_simp [hpos.ne']
    _ ≤ 1 + ‖r m‖ * δ⁻¹ := by gcongr; exact him_le m

/-- Real-line integrability of `(\tilde f_x / \tilde f)_x`. -/
theorem integrable_deriv_solitonTauF_logDeriv {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) :
    Integrable (fun y : ℝ ↦ deriv (fun w : ℝ ↦
      deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) w / solitonTauF S (w : ℂ) (t : ℂ)) y)
      volume := by
  rcases exists_solitonTauF_roots hS t with ⟨r, hr, hfac⟩
  rw [show (fun y : ℝ ↦ deriv (fun w : ℝ ↦ deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) w /
      solitonTauF S (w : ℂ) (t : ℂ)) y) = fun y : ℝ ↦ -∑ m : Fin N, ((y : ℂ) - r m)⁻¹ ^ 2 from
    funext (deriv_solitonTauF_logDeriv_eq r hr hfac).2]
  refine Integrable.neg (integrable_finsetSum Finset.univ fun m _ ↦ ?_)
  let a : ℝ := (r m).re; let b : ℝ := -(r m).im; have hb : 0 < b := neg_pos.mpr (hr m)
  refine (((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hb.ne')).comp_sub_right
    a).const_mul (b ^ 2)⁻¹).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact (((by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) - r m).inv₀ fun w h ↦ by
      have him := congrArg im h; simp only [sub_im, ofReal_im, zero_im] at him
      linarith [hr m]).pow 2).measurable.aestronglyMeasurable
  · rw [norm_pow, norm_inv, inv_pow, ← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im]
    rw [show (0 - (r m).im) = b from by simp [b]]; exact le_of_eq (by field_simp [hb.ne']; ring)

/-- Truncated principal-value domain integrability of `(\tilde f_x / \tilde f)_x`. -/
theorem integrableOn_deriv_solitonTauF_logDeriv {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t x δ : ℝ) :
    IntegrableOn (fun y : ℝ ↦ deriv (fun w : ℝ ↦
      deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) w / solitonTauF S (w : ℂ) (t : ℂ)) y)
      {y : ℝ | δ ≤ |x - y|} volume :=
  (integrable_deriv_solitonTauF_logDeriv hS t).integrableOn

/-! ### Remark 4.2: Rational pole reduction and rational Calogero–Moser system `(4.9)`–`(4.12)` -/

/-- Rational pole ansatz `u(z) = \sum_{j=1}^N c_j / (z - x_j)` `(4.9)`. -/
def rationalPoleAnsatz {N : ℕ} (c x_pole : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin N, c j / (z - x_pole j)
theorem rationalPoleAnsatz_def {N : ℕ} (c x_pole : Fin N → ℂ) (z : ℂ) :
    rationalPoleAnsatz c x_pole z = ∑ j : Fin N, c j / (z - x_pole j) := by
  unfold rationalPoleAnsatz; rfl
@[simp] theorem rationalPoleAnsatz_apply {N : ℕ} (c x_pole : Fin N → ℂ) (z : ℂ) :
    rationalPoleAnsatz c x_pole z = ∑ j : Fin N, c j / (z - x_pole j) := by
  unfold rationalPoleAnsatz; rfl

private lemma tendsto_ofReal_mul_zero_within {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun k : ℝ ↦ (k : ℂ) * z) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (((continuous_ofReal.tendsto 0).mul_const
    z).mono_left nhdsWithin_le_nhds), eventually_mem_nhdsWithin.mono fun _ hk ↦
    mul_ne_zero (ofReal_ne_zero.mpr hk) hz⟩

/-- Long-wave limit `(k \to 0)` of the trigonometric pole kernel `cotKernel k z`. -/
theorem tendsto_cotKernel_zero {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun k : ℝ ↦ cotKernel k z) (nhdsWithin 0 {0}ᶜ) (𝓝 (1 / z)) := by
  refine ((((tendsto_mul_cotKernel_zero one_ne_zero).comp (tendsto_ofReal_mul_zero_within
    hz)).const_mul z⁻¹).congr' ?_).trans (by rw [mul_one, one_div])
  filter_upwards [eventually_mem_nhdsWithin] with k hk
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  simp only [Function.comp_apply, cotKernel_def, ofReal_one, one_mul, ofReal_div]
  field_simp [hz, hk']

/-- Long-wave limit `(k \to 0)` of the derivative kernel `cotKernelDeriv k z`. -/
theorem tendsto_cotKernelDeriv_zero {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun k : ℝ ↦ cotKernelDeriv k z) (nhdsWithin 0 {0}ᶜ) (𝓝 (-1 / z ^ 2)) := by
  refine ((((tendsto_sq_mul_cotKernelDeriv_zero one_ne_zero).comp (tendsto_ofReal_mul_zero_within
    hz)).const_mul (z ^ 2)⁻¹).congr' ?_).trans (by simp [div_eq_mul_inv])
  filter_upwards [eventually_mem_nhdsWithin] with k hk
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  simp only [Function.comp_apply, cotKernelDeriv_def, ofReal_div, ofReal_pow, ofReal_one]
  field_simp [hz, hk']

private lemma polynomial_eq_zero_of_eval_ofReal {p : ℂ[X]}
    (h : ∀ x : ℝ, p.eval (x : ℂ) = 0) : p = 0 := by
  by_contra hp
  rcases Infinite.exists_notMem_finset (p.roots.toFinset.preimage Complex.ofReal
    fun _ _ _ _ hxy ↦ ofReal_inj.mp hxy) with ⟨x, hx⟩
  exact hx (mem_preimage.mpr (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (h x))))

private lemma continuousAt_sum_erase_invPow {N : ℕ} (x₀ a : Fin N → ℂ)
    (hx_inj : Function.Injective x₀) (j : Fin N) (p : ℕ) :
    ContinuousAt (fun z : ℂ ↦ ∑ l ∈ Finset.univ.erase j, a l / (z - x₀ l) ^ p) (x₀ j) :=
  tendsto_finsetSum _ fun l hl ↦ ((continuousAt_const (y := a l)).div ((continuousAt_id.sub
    (continuousAt_const (y := x₀ l))).pow p) (pow_ne_zero p (sub_ne_zero.mpr (hx_inj.ne
      (mem_erase.mp hl).1.symm)))).tendsto

private noncomputable def rationalPoleR {N : ℕ} (x₀ c₀ xd cd A : Fin N → ℂ) (z : ℂ) : ℂ :=
  I * ∑ j : Fin N, (cd j / (z - x₀ j) + c₀ j * xd j / (z - x₀ j) ^ 2) -
    2 * ∑ j : Fin N, c₀ j / (z - x₀ j) ^ 3 -
    2 * I * (∑ j : Fin N, c₀ j / (z - x₀ j)) * (∑ k : Fin N, A k / (z - x₀ k) ^ 2)

private lemma rationalPole_ratEq {N : ℕ} (c x_pole : Fin N → ℝ → ℂ) (H : (ℝ → ℂ) → ℝ → ℂ)
    (t : ℝ) (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (hx_im : ∀ j : Fin N, (x_pole j t).im < 0)
    (hres : ∀ x : ℝ, fnnlsResidual H
      (fun y s ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (y : ℂ)) x t = 0)
    (hH : ∀ x : ℝ, deriv (fun y : ℝ ↦ (Complex.normSq
        (rationalPoleAnsatz (fun j ↦ c j t) (fun j ↦ x_pole j t) (y : ℂ)) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z : ℝ ↦ (Complex.normSq
          (rationalPoleAnsatz (fun j ↦ c j t) (fun j ↦ x_pole j t) (z : ℂ)) : ℂ)) y) x =
      -2 * ∑ j : Fin N, (∑ l : Fin N, c j t * star (c l t) /
        (x_pole j t - star (x_pole l t))) / ((x : ℂ) - x_pole j t) ^ 2) (x : ℝ) :
    rationalPoleR (fun j ↦ x_pole j t) (fun j ↦ c j t) (fun j ↦ deriv (x_pole j) t)
      (fun j ↦ deriv (c j) t) (fun j ↦ ∑ l : Fin N, c j t * star (c l t) /
        (x_pole j t - star (x_pole l t))) (x : ℂ) = 0 := by
  have hne (y : ℝ) (j : Fin N) : (y : ℂ) - x_pole j t ≠ 0 := fun h ↦ by
    have him := congrArg im h; simp at him; linarith [hx_im j]
  have hsub (j : Fin N) (y : ℝ) : HasDerivAt (fun w : ℝ ↦ (w : ℂ) - x_pole j t) 1 y := by
    simpa using (hasDerivAt_id' y).ofReal_comp.sub_const (x_pole j t)
  have hdt : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin N, c j s / ((x : ℂ) - x_pole j s))
      (∑ j : Fin N, (deriv (c j) t / ((x : ℂ) - x_pole j t) +
        c j t * deriv (x_pole j) t / ((x : ℂ) - x_pole j t) ^ 2)) t :=
    HasDerivAt.fun_sum fun j _ ↦ ((hc_diff j).hasDerivAt.fun_div ((hasDerivAt_const t
      (x : ℂ)).fun_sub (hx_diff j).hasDerivAt) (hne x j)).congr_deriv
        (by field_simp [hne x j]; ring)
  have hdx_y (y : ℝ) : deriv (fun w : ℝ ↦ rationalPoleAnsatz (fun j ↦ c j t)
      (fun j ↦ x_pole j t) (w : ℂ)) y = -∑ j : Fin N, c j t / ((y : ℂ) - x_pole j t) ^ 2 := by
    have hd1 (j : Fin N) : HasDerivAt (fun w : ℝ ↦ c j t / ((w : ℂ) - x_pole j t))
        (-c j t / ((y : ℂ) - x_pole j t) ^ 2) y := ((hasDerivAt_const y (c j t)).fun_div
      (hsub j y) (hne y j)).congr_deriv (by field_simp [hne y j]; ring)
    rw [show (fun w : ℝ ↦ rationalPoleAnsatz (fun j ↦ c j t) (fun j ↦ x_pole j t) (w : ℂ)) =
        fun w : ℝ ↦ ∑ j : Fin N, c j t / ((w : ℂ) - x_pole j t) from rfl,
      (HasDerivAt.fun_sum fun j _ ↦ hd1 j).deriv, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hdxx : deriv (fun y : ℝ ↦ deriv (fun w : ℝ ↦ rationalPoleAnsatz (fun j ↦ c j t)
      (fun j ↦ x_pole j t) (w : ℂ)) y) x =
      2 * ∑ j : Fin N, c j t / ((x : ℂ) - x_pole j t) ^ 3 := by
    have hd2 (j : Fin N) : HasDerivAt (fun y : ℝ ↦ c j t / ((y : ℂ) - x_pole j t) ^ 2)
        (-2 * c j t / ((x : ℂ) - x_pole j t) ^ 3) x := ((hasDerivAt_const x (c j t)).fun_div
      ((hsub j x).fun_pow 2) (pow_ne_zero 2 (hne x j))).congr_deriv
        (by simp [Nat.cast_ofNat]; field_simp [hne x j])
    rw [funext hdx_y, show (fun y : ℝ ↦ -∑ j : Fin N, c j t / ((y : ℂ) - x_pole j t) ^ 2) =
        -fun y : ℝ ↦ ∑ j : Fin N, c j t / ((y : ℂ) - x_pole j t) ^ 2 from rfl,
      (HasDerivAt.fun_sum fun j _ ↦ hd2 j).neg.deriv, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hre := hres x; rw [fnnlsResidual_apply, hH x, hdxx, rationalPoleAnsatz_apply] at hre
  rw [show (fun s : ℝ ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (x : ℂ)) =
      fun s : ℝ ↦ ∑ j : Fin N, c j s / ((x : ℂ) - x_pole j s) from rfl, hdt.deriv] at hre
  dsimp only [rationalPoleR]; linear_combination hre

private lemma rationalPole_R_zero_of_real {N : ℕ} (x₀ c₀ xd cd A : Fin N → ℂ)
    (hne_real : ∀ (y : ℝ) (j : Fin N), (y : ℂ) - x₀ j ≠ 0)
    (hreal : ∀ x : ℝ, rationalPoleR x₀ c₀ xd cd A (x : ℂ) = 0)
    (z : ℂ) (hz : ∀ m : Fin N, z - x₀ m ≠ 0) : rationalPoleR x₀ c₀ xd cd A z = 0 := by
  let q : Fin N → ℂ[X] := fun m ↦ X - C (x₀ m)
  let Q₁ : Fin N → ℂ[X] := fun m ↦ ∏ l ∈ Finset.univ.erase m, q l; let P₀p : ℂ[X] := ∏ l, q l
  let P : ℂ[X] := C I * (P₀p ^ 2 * ∑ m, C (cd m) * Q₁ m + P₀p * ∑ m, C (c₀ m * xd m) *
      Q₁ m ^ 2) - 2 * ∑ m, C (c₀ m) * Q₁ m ^ 3 -
    2 * C I * (∑ m, C (c₀ m) * Q₁ m) * (∑ k, C (A k) * Q₁ k ^ 2)
  have hP_eval (w : ℂ) (hw : ∀ m : Fin N, w - x₀ m ≠ 0) :
      P.eval w = rationalPoleR x₀ c₀ xd cd A w * (∏ l : Fin N, (w - x₀ l)) ^ 3 := by
    let P₀ : ℂ := ∏ l : Fin N, (w - x₀ l)
    have hmul (f : Fin N → ℂ) (k : ℕ) : (∑ m, f m * (Q₁ m).eval w ^ k) =
        (∑ m, f m / (w - x₀ m) ^ k) * P₀ ^ k := by
      rw [sum_mul]; refine sum_congr rfl fun m _ ↦ ?_
      have hQ₁ : (Q₁ m).eval w * (w - x₀ m) = P₀ := by
        simp only [Q₁, q, P₀, eval_prod, eval_sub, eval_X, eval_C, mul_comm _ (w - x₀ m)]
        exact mul_prod_erase Finset.univ (fun l ↦ w - x₀ l) (mem_univ m)
      rw [← hQ₁, mul_pow]; field_simp [hw m]
    simp only [P, P₀p, q, eval_sub, eval_mul, eval_add, eval_finsetSum, eval_pow, eval_prod,
      eval_X, eval_C, eval_ofNat]
    have hc1 := hmul cd 1; have h0 := hmul c₀ 1; simp only [pow_one] at hc1 h0
    change I * (P₀ ^ 2 * _ + P₀ * _) - 2 * _ - 2 * I * _ * _ = _
    rw [hc1, hmul (fun m ↦ c₀ m * xd m) 2, hmul c₀ 3, h0, hmul A 2]
    simp only [rationalPoleR, sum_add_distrib]; ring
  have hPe := hP_eval z hz
  rw [polynomial_eq_zero_of_eval_ofReal (p := P) fun x ↦ by
    rw [hP_eval (x : ℂ) (hne_real x), hreal x, zero_mul], eval_zero] at hPe
  exact (mul_eq_zero.mp hPe.symm).resolve_right
    (pow_ne_zero 3 (prod_ne_zero_iff.mpr fun m _ ↦ hz m))

private noncomputable def rpURem {N : ℕ} (x₀ c₀ : Fin N → ℂ) (j : Fin N) (z : ℂ) : ℂ :=
  ∑ l ∈ Finset.univ.erase j, c₀ l / (z - x₀ l)
private noncomputable def rpVRem {N : ℕ} (x₀ A : Fin N → ℂ) (j : Fin N) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.univ.erase j, A k / (z - x₀ k) ^ 2
private noncomputable def rpRRem {N : ℕ} (x₀ c₀ xd cd A : Fin N → ℂ) (j : Fin N) (z : ℂ) : ℂ :=
  I * (rpURem x₀ cd j z + ∑ l ∈ Finset.univ.erase j, (c₀ l * xd l) / (z - x₀ l) ^ 2) -
    2 * ∑ l ∈ Finset.univ.erase j, c₀ l / (z - x₀ l) ^ 3 -
    2 * I * rpURem x₀ c₀ j z * rpVRem x₀ A j z

private lemma rationalPole_split {N : ℕ} (x₀ c₀ xd cd A : Fin N → ℂ) (j : Fin N) {z : ℂ}
    (hzj : z - x₀ j ≠ 0) : (z - x₀ j) ^ 3 * rationalPoleR x₀ c₀ xd cd A z =
      -2 * c₀ j * (1 + I * A j) +
      (z - x₀ j) * (I * c₀ j * xd j - 2 * I * A j * rpURem x₀ c₀ j z) +
      (z - x₀ j) ^ 2 * (I * cd j - 2 * I * c₀ j * rpVRem x₀ A j z) +
      (z - x₀ j) ^ 3 * rpRRem x₀ c₀ xd cd A j z := by
  rw [rationalPoleR, rpRRem, ← add_sum_erase Finset.univ (fun l ↦ cd l / (z - x₀ l) +
      c₀ l * xd l / (z - x₀ l) ^ 2) (mem_univ j), sum_add_distrib,
    ← add_sum_erase Finset.univ (fun l ↦ c₀ l / (z - x₀ l) ^ 3) (mem_univ j),
    ← add_sum_erase Finset.univ (fun l ↦ c₀ l / (z - x₀ l)) (mem_univ j),
    ← add_sum_erase Finset.univ (fun k ↦ A k / (z - x₀ k) ^ 2) (mem_univ j)]
  dsimp only [rpURem, rpVRem]; field_simp [hzj]; ring

private lemma limit_vanish_of_mul {f₀ f₁ : ℂ → ℂ} {a : ℂ} (h0 : ContinuousAt f₀ a)
    (h1 : ContinuousAt f₁ a) (hev : ∀ᶠ z in nhdsWithin a {a}ᶜ, f₀ z + (z - a) * f₁ z = 0) :
    f₀ a = 0 :=
  have hc : ContinuousAt (fun z ↦ f₀ z + (z - a) * f₁ z) a :=
    h0.add ((continuousAt_id.sub continuousAt_const).mul h1)
  tendsto_nhds_unique ((by simpa using hc.tendsto : Tendsto _ (𝓝 a) (𝓝 (f₀ a))).mono_left
    nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private lemma rationalPole_pole_balance {N : ℕ} (x₀ c₀ xd cd A : Fin N → ℂ)
    (hc_ne : ∀ j : Fin N, c₀ j ≠ 0) (hx_inj : Function.Injective x₀)
    (hR_zero : ∀ z : ℂ, (∀ m : Fin N, z - x₀ m ≠ 0) → rationalPoleR x₀ c₀ xd cd A z = 0) :
    (∀ j : Fin N, A j = I) ∧ (∀ j : Fin N, xd j = (2 * I / c₀ j) * rpURem x₀ c₀ j (x₀ j)) ∧
    (∀ j : Fin N, cd j = 2 * I * ∑ l ∈ Finset.univ.erase j, (c₀ j - c₀ l) / (x₀ j - x₀ l) ^ 2)
    := by
  have hI2 : I * I = -1 := I_mul_I
  have hne_er {a b : Fin N} (h : b ∈ Finset.univ.erase a) : x₀ a - x₀ b ≠ 0 :=
    sub_ne_zero.mpr (hx_inj.ne (mem_erase.mp h).1.symm)
  have hca (a : Fin N → ℂ) (j : Fin N) (p : ℕ) := continuousAt_sum_erase_invPow x₀ a hx_inj j p
  have hU (a : Fin N → ℂ) (j : Fin N) : ContinuousAt (rpURem x₀ a j) (x₀ j) :=
    show ContinuousAt (fun z ↦ ∑ l ∈ Finset.univ.erase j, a l / (z - x₀ l)) (x₀ j) from by
      simpa only [pow_one] using hca a j 1
  let f₂ (j : Fin N) (z : ℂ) := I * c₀ j * xd j - 2 * I * A j * rpURem x₀ c₀ j z
  let f₃ (j : Fin N) (z : ℂ) := I * cd j - 2 * I * c₀ j * rpVRem x₀ A j z
  have hR (j : Fin N) : ContinuousAt (rpRRem x₀ c₀ xd cd A j) (x₀ j) :=
    ((continuousAt_const.mul ((hU cd j).add (hca (fun l ↦ c₀ l * xd l) j 2))).sub
      (continuousAt_const.mul (hca c₀ j 3))).sub
      ((continuousAt_const.mul (hU c₀ j)).mul (hca A j 2))
  have htail (j : Fin N) : ContinuousAt (fun z ↦ f₃ j z + (z - x₀ j) *
      rpRRem x₀ c₀ xd cd A j z) (x₀ j) := (continuousAt_const.sub (continuousAt_const.mul
    (hca A j 2))).add ((continuousAt_id.sub continuousAt_const).mul (hR j))
  have hev (j : Fin N) : ∀ᶠ z in nhdsWithin (x₀ j) {x₀ j}ᶜ, (∀ m : Fin N, z - x₀ m ≠ 0) ∧
      -2 * c₀ j * (1 + I * A j) + (z - x₀ j) *
        (f₂ j z + (z - x₀ j) * (f₃ j z + (z - x₀ j) * rpRRem x₀ c₀ xd cd A j z)) = 0 := by
    refine ((eventually_all.mpr fun m ↦ if hmj : m = j then
        hmj ▸ eventually_mem_nhdsWithin.mono fun _ hz ↦ sub_ne_zero.mpr hz
      else nhdsWithin_le_nhds (((continuous_id.sub continuous_const).isOpen_preimage _
        isOpen_ne).mem_nhds (sub_ne_zero.mpr (hx_inj.ne (Ne.symm hmj)))))).mono fun z hz ↦ ?_
    have hzm : ∀ m : Fin N, z - x₀ m ≠ 0 := fun m ↦ hz m
    have hs := rationalPole_split x₀ c₀ xd cd A j (hzm j); rw [hR_zero z hzm, mul_zero] at hs
    exact ⟨hzm, by dsimp only [f₂, f₃]; linear_combination -hs⟩
  have hA (j : Fin N) : A j = I := by
    have hg0 := limit_vanish_of_mul (f₀ := fun _ ↦ -2 * c₀ j * (1 + I * A j))
      (f₁ := fun z ↦ f₂ j z + (z - x₀ j) * (f₃ j z + (z - x₀ j) * rpRRem x₀ c₀ xd cd A j z))
      continuousAt_const ((continuousAt_const.sub (continuousAt_const.mul (hU c₀ j))).add
        ((continuousAt_id.sub continuousAt_const).mul (htail j))) ((hev j).mono fun _ h ↦ h.2)
    have hIA : I * A j = -1 := (mul_eq_zero.mp hg0).elim
      (fun hc ↦ absurd (by linear_combination -hc / 2 : c₀ j = 0) (hc_ne j))
      (by linear_combination ·)
    linear_combination -I * hIA + A j * hI2
  have hbal (j : Fin N) : xd j = (2 * I / c₀ j) * rpURem x₀ c₀ j (x₀ j) ∧ cd j =
      2 * I * ∑ l ∈ Finset.univ.erase j, (c₀ j - c₀ l) / (x₀ j - x₀ l) ^ 2 := by
    let E := Finset.univ.erase j
    have hev2 : ∀ᶠ z in nhdsWithin (x₀ j) {x₀ j}ᶜ,
        f₂ j z + (z - x₀ j) * (f₃ j z + (z - x₀ j) * rpRRem x₀ c₀ xd cd A j z) = 0 := by
      filter_upwards [hev j] with z ⟨hz, htot⟩
      rw [show 1 + I * A j = 0 by rw [hA j, hI2]; ring, mul_zero, zero_add] at htot
      exact (mul_eq_zero.mp htot).resolve_left (hz j)
    have hzero2 : f₂ j (x₀ j) = 0 := limit_vanish_of_mul (f₀ := f₂ j)
      (continuousAt_const.sub (continuousAt_const.mul (hU c₀ j))) (htail j) hev2
    refine ⟨?_, ?_⟩
    · have h02 : I * c₀ j * xd j + 2 * rpURem x₀ c₀ j (x₀ j) = 0 := by
        dsimp only [f₂] at hzero2; rw [hA j] at hzero2
        linear_combination hzero2 + 2 * rpURem x₀ c₀ j (x₀ j) * hI2
      field_simp [hc_ne j]; linear_combination -I * h02 + c₀ j * xd j * hI2
    · let rpUQ (z : ℂ) := -∑ l ∈ E, c₀ l / ((z - x₀ l) * (x₀ j - x₀ l))
      have hzero3 : -2 * I * A j * (-∑ l ∈ E, c₀ l / (x₀ j - x₀ l) ^ 2) + f₃ j (x₀ j) = 0 := by
        simpa [rpUQ, sq] using limit_vanish_of_mul (f₀ := fun z ↦ -2 * I * A j * rpUQ z + f₃ j z)
          ((continuousAt_const.mul (tendsto_finsetSum _ fun l hl ↦ ((continuousAt_const
            (y := c₀ l)).div ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
            (mul_ne_zero (hne_er hl) (hne_er hl))).tendsto).neg).add (continuousAt_const.sub
            (continuousAt_const.mul (hca A j 2)))) (hR j) (by
          filter_upwards [hev2, hev j] with z h2 ⟨hzall, _⟩; apply mul_left_cancel₀ (hzall j)
          have hUfac : rpURem x₀ c₀ j z - rpURem x₀ c₀ j (x₀ j) = (z - x₀ j) * rpUQ z := by
            simp only [rpURem, rpUQ, E, mul_neg, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
            exact sum_congr rfl fun l hl ↦ by field_simp [hzall l, hne_er hl]; ring
          dsimp only [f₂] at hzero2 ⊢
          linear_combination h2 - hzero2 + 2 * I * A j * hUfac)
      have hv : rpVRem x₀ A j (x₀ j) = I * ∑ l ∈ E, 1 / (x₀ j - x₀ l) ^ 2 := by
        dsimp [rpVRem, E]; rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by rw [hA l]; ring
      dsimp only [f₃] at hzero3; rw [hA j, hv] at hzero3
      have hcd : I * cd j = -2 * ∑ l ∈ E, (c₀ j - c₀ l) / (x₀ j - x₀ l) ^ 2 := by
        rw [show (∑ l ∈ E, (c₀ j - c₀ l) / (x₀ j - x₀ l) ^ 2) = c₀ j * (∑ l ∈ E,
            1 / (x₀ j - x₀ l) ^ 2) - ∑ l ∈ E, c₀ l / (x₀ j - x₀ l) ^ 2 from by
          rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
        linear_combination hzero3 + (2 * c₀ j * ∑ l ∈ E, 1 / (x₀ j - x₀ l) ^ 2 -
          2 * ∑ l ∈ E, c₀ l / (x₀ j - x₀ l) ^ 2) * hI2
      linear_combination -I * hcd + cd j * hI2
  exact ⟨hA, fun j ↦ (hbal j).1, fun j ↦ (hbal j).2⟩

/-- Remark 4.2 (`(4.10)` and repaired `(4.11)`): rational pole dynamics and residue balance. -/
theorem remark4_2_rational_pole_dynamics {N : ℕ} (c x_pole : Fin N → ℝ → ℂ)
    (H : (ℝ → ℂ) → ℝ → ℂ) (t : ℝ) (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0) (hx_im : ∀ j : Fin N, (x_pole j t).im < 0)
    (hx_inj : Function.Injective (fun j : Fin N ↦ x_pole j t))
    (hres : ∀ x : ℝ, fnnlsResidual H
      (fun y s ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (y : ℂ)) x t = 0)
    (hH : ∀ x : ℝ, deriv (fun y : ℝ ↦ (Complex.normSq
        (rationalPoleAnsatz (fun j ↦ c j t) (fun j ↦ x_pole j t) (y : ℂ)) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z : ℝ ↦ (Complex.normSq
          (rationalPoleAnsatz (fun j ↦ c j t) (fun j ↦ x_pole j t) (z : ℂ)) : ℂ)) y) x =
      -2 * ∑ j : Fin N, (∑ l : Fin N,
        c j t * star (c l t) / (x_pole j t - star (x_pole l t))) / ((x : ℂ) - x_pole j t) ^ 2) :
    (∀ j : Fin N, deriv (x_pole j) t = (2 * Complex.I / c j t) *
        ∑ l ∈ Finset.univ.erase j, c l t / (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N, deriv (c j) t = 2 * Complex.I *
        ∑ l ∈ Finset.univ.erase j, (c j t - c l t) / (x_pole j t - x_pole l t) ^ 2) ∧
    (∀ j : Fin N, 1 + Complex.I * c j t *
      ∑ l : Fin N, star (c l t) / (x_pole j t - star (x_pole l t)) = 0) := by
  let A (j : Fin N) := ∑ l : Fin N, c j t * star (c l t) / (x_pole j t - star (x_pole l t))
  obtain ⟨hA, hxd, hcd⟩ := rationalPole_pole_balance (fun j ↦ x_pole j t) (fun j ↦ c j t)
    (fun j ↦ deriv (x_pole j) t) (fun j ↦ deriv (c j) t) A hc_ne hx_inj
    (rationalPole_R_zero_of_real _ _ _ _ A (fun y j h ↦ by
      have him := congrArg im h; simp at him; linarith [hx_im j])
      (rationalPole_ratEq c x_pole H t hc_diff hx_diff hx_im hres hH))
  refine ⟨hxd, hcd, fun j ↦ ?_⟩
  have hA' : c j t * ∑ l : Fin N, star (c l t) / (x_pole j t - star (x_pole l t)) = A j := by
    simp only [A, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  linear_combination (by rw [hA j, I_mul_I] : I * A j = -1) + I * hA'

private lemma calogero_sum_elim {N : ℕ} (j : Fin N) (d : Fin N → ℂ) (g h1 h2 : Fin N → Fin N → ℂ)
    (h1_eq : ∀ l ∈ Finset.univ.erase j, -(g l j / d l) = h1 l j)
    (h2_eq : ∀ l ∈ Finset.univ.erase j,
      ∀ m ∈ Finset.univ.erase j, l ≠ m → -(g l m / d l) = h2 l m) :
    2 * I * ∑ l ∈ Finset.univ.erase j, (2 * I * ∑ m ∈ Finset.univ.erase l, g l m) / d l =
      4 * (∑ l ∈ Finset.univ.erase j, h1 l j +
        ∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase j, if l = m then 0 else h2 l m) := by
  rw [show (2 * I) * ∑ l ∈ Finset.univ.erase j, (2 * I * ∑ m ∈ Finset.univ.erase l, g l m) / d l =
      4 * ∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase l, -(g l m / d l) by
    simp_rw [mul_sum, sum_div, mul_sum]
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ by
      linear_combination 4 * (g l m / d l) * I_sq]
  congr 1; rw [← sum_add_distrib]; refine sum_congr rfl fun l hl ↦ ?_
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(mem_erase.mp hl).1.symm, mem_univ j⟩),
    erase_right_comm, ← add_sum_erase _ (fun m ↦ if l = m then 0 else h2 l m) hl, h1_eq l hl]
  simp only [↓reduceIte, zero_add]; exact congrArg (_ + ·) (sum_congr rfl fun m hm ↦ by
    have hne := (mem_erase.mp hm).1.symm; simp only [hne, ↓reduceIte]
    exact h2_eq l hl m (erase_subset _ _ hm) hne)

private lemma calogero_double_sum_cancel {N : ℕ} (x₀ c₀ : Fin N → ℂ) (j : Fin N)
    (hne : ∀ {k l : Fin N}, k ≠ l → x₀ k - x₀ l ≠ 0) :
    (∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase j,
      if l = m then 0 else c₀ m / ((x₀ j - x₀ l) ^ 2 * (x₀ j - x₀ m))) +
    (∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase j,
      if l = m then 0 else -(c₀ l - c₀ m) / ((x₀ j - x₀ l) * (x₀ l - x₀ m) ^ 2)) +
    (∑ l ∈ Finset.univ.erase j, ∑ m ∈ Finset.univ.erase j,
      if l = m then 0 else -c₀ m / ((x₀ j - x₀ l) ^ 2 * (x₀ l - x₀ m))) = 0 := by
  let S := Finset.univ.erase j
  rw [show (∑ l ∈ S, ∑ m ∈ S, if l = m then 0 else
      -(c₀ l - c₀ m) / ((x₀ j - x₀ l) * (x₀ l - x₀ m) ^ 2)) =
      (∑ l ∈ S, ∑ m ∈ S, if l = m then 0 else c₀ m / ((x₀ j - x₀ l) * (x₀ l - x₀ m) ^ 2)) -
        ∑ l ∈ S, ∑ m ∈ S, if l = m then 0 else c₀ m / ((x₀ j - x₀ m) * (x₀ m - x₀ l) ^ 2) by
    rw [← show (∑ l ∈ S, ∑ m ∈ S, if l = m then 0 else c₀ l / ((x₀ j - x₀ l) * (x₀ l - x₀ m) ^ 2))
        = ∑ l ∈ S, ∑ m ∈ S, if l = m then 0 else c₀ m / ((x₀ j - x₀ m) * (x₀ m - x₀ l) ^ 2) by
      rw [sum_comm]; exact sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ by
        by_cases h : l = m <;> simp [h, eq_comm]]
    simp_rw [← sum_sub_distrib]; exact sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ by
      by_cases h : l = m <;> simp [h]; ring, sub_eq_add_neg]
  simp_rw [S, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun l hl ↦ sum_eq_zero fun m hm ↦ ?_
  by_cases hlm : l = m
  · simp [hlm]
  · simp only [hlm, ↓reduceIte]; field_simp [hne (mem_erase.mp hl).1.symm,
      hne (mem_erase.mp hm).1.symm, hne hlm, hne (Ne.symm hlm)]; ring

/-- Remark 4.2 (`(4.12)`): differentiating `(4.10)` eliminates `c_j` and yields the rational
Calogero–Moser second-order ODEs `\ddot x_j = 8 \sum_{l \ne j} (x_j - x_l)^{-3}`. -/
theorem remark4_2_rational_calogero_moser {N : ℕ} (c x_pole : Fin N → ℝ → ℂ) (t : ℝ)
    (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0) (hx_inj : Function.Injective (fun j : Fin N ↦ x_pole j t))
    (hx_ode : ∀ᶠ s in 𝓝 t, ∀ j : Fin N, deriv (x_pole j) s =
      (2 * Complex.I / c j s) * ∑ l ∈ Finset.univ.erase j, c l s / (x_pole j s - x_pole l s))
    (hc_ode : ∀ j : Fin N, deriv (c j) t =
      2 * Complex.I * ∑ l ∈ Finset.univ.erase j, (c j t - c l t) / (x_pole j t - x_pole l t) ^ 2)
    (j : Fin N) : deriv (fun s : ℝ ↦ deriv (x_pole j) s) t =
      8 * ∑ l ∈ Finset.univ.erase j, (x_pole j t - x_pole l t)⁻¹ ^ 3 := by
  let x₀ (k : Fin N) := x_pole k t; let c₀ (k : Fin N) := c k t
  let xd (k : Fin N) := deriv (x_pole k) t; let cd (k : Fin N) := deriv (c k) t
  let E := fun a : Fin N ↦ Finset.univ.erase a; have hc0 (k : Fin N) : c₀ k ≠ 0 := hc_ne k
  have hne {k l : Fin N} (hkl : k ≠ l) : x₀ k - x₀ l ≠ 0 := sub_ne_zero.mpr (hx_inj.ne hkl)
  have hne_er {a b : Fin N} (h : b ∈ E a) : x₀ a - x₀ b ≠ 0 := hne (mem_erase.mp h).1.symm
  have hxd (k : Fin N) : xd k = (2 * I / c₀ k) * ∑ l ∈ E k, c₀ l / (x₀ k - x₀ l) :=
    hx_ode.self_of_nhds k
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ 2 * I * ∑ l ∈ E j, c l s / (x_pole j s - x_pole l s))
      (2 * I * ∑ l ∈ E j, (cd l * (x₀ j - x₀ l) - c₀ l * (xd j - xd l)) / (x₀ j - x₀ l) ^ 2) t :=
    (HasDerivAt.fun_sum fun l hl ↦ (hc_diff l).hasDerivAt.fun_div
      ((hx_diff j).hasDerivAt.fun_sub (hx_diff l).hasDerivAt) (hne_er hl)).const_mul _
  have hxd_diff : DifferentiableAt ℝ (deriv (x_pole j)) t :=
    (((hc_diff j).fun_inv (hc0 j)).fun_mul hd_rhs.differentiableAt).congr_of_eventuallyEq
      (hx_ode.mono fun s hs ↦ by simp only [E]; rw [hs j]; ring)
  have hprod := (hd_rhs.congr_of_eventuallyEq (by
    filter_upwards [hx_ode, (hc_diff j).continuousAt.eventually_ne (hc0 j)] with s hs hcs
    simp only [E]; rw [hs j]; field_simp [hcs])).unique
    ((hc_diff j).hasDerivAt.fun_mul hxd_diff.hasDerivAt)
  rw [show (∑ l ∈ E j, (cd l * (x₀ j - x₀ l) - c₀ l * (xd j - xd l)) / (x₀ j - x₀ l) ^ 2) =
      (∑ l ∈ E j, cd l / (x₀ j - x₀ l)) - (∑ l ∈ E j, c₀ l / (x₀ j - x₀ l) ^ 2) * xd j +
        ∑ l ∈ E j, c₀ l * xd l / (x₀ j - x₀ l) ^ 2 from by
    rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l hl ↦ by field_simp [hne_er hl]; ring] at hprod
  have hS_A : -(cd j + 2 * I * ∑ l ∈ E j, c₀ l / (x₀ j - x₀ l) ^ 2) * xd j =
      4 * (∑ l ∈ E j, c₀ l / (x₀ j - x₀ l) ^ 3 + ∑ l ∈ E j, ∑ m ∈ E j,
        if l = m then 0 else c₀ m / ((x₀ j - x₀ l) ^ 2 * (x₀ j - x₀ m))) := by
    have h0 : -(cd j + 2 * I * ∑ l ∈ E j, c₀ l / (x₀ j - x₀ l) ^ 2) * xd j =
        4 * ∑ l ∈ E j, ∑ m ∈ E j, c₀ m / ((x₀ j - x₀ l) ^ 2 * (x₀ j - x₀ m)) := by
      rw [show -(cd j + 2 * I * ∑ l ∈ E j, c₀ l / (x₀ j - x₀ l) ^ 2) =
          -(2 * I * c₀ j) * ∑ l ∈ E j, 1 / (x₀ j - x₀ l) ^ 2 from by
        rw [show cd j = _ from hc_ode j]; simp_rw [mul_sum]
        rw [← sum_add_distrib, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring, hxd j,
        show -(2 * I * c₀ j) * (∑ l ∈ E j, 1 / (x₀ j - x₀ l) ^ 2) * ((2 * I / c₀ j) * ∑ m ∈ E j,
          c₀ m / (x₀ j - x₀ m)) = (-(2 * I * c₀ j) * (2 * I / c₀ j)) * ((∑ l ∈ E j, 1 /
          (x₀ j - x₀ l) ^ 2) * ∑ m ∈ E j, c₀ m / (x₀ j - x₀ m)) by ring,
        show -(2 * I * c₀ j) * (2 * I / c₀ j) = 4 by
          field_simp [hc0 j]; linear_combination -4 * I_sq, sum_mul_sum]
      exact congrArg (4 * ·) (sum_congr rfl fun l hl ↦ sum_congr rfl fun m hm ↦ by
        field_simp [hne_er hl, hne_er hm])
    rw [h0]; congr 1; rw [← sum_add_distrib]; refine sum_congr rfl fun l hl ↦ ?_
    rw [← add_sum_erase _ _ hl,
      show (x₀ j - x₀ l) ^ 2 * (x₀ j - x₀ l) = (x₀ j - x₀ l) ^ 3 by ring,
      ← add_sum_erase (E j) (fun m ↦ if l = m then 0 else c₀ m / ((x₀ j - x₀ l) ^ 2 *
        (x₀ j - x₀ m))) hl]; simp only [↓reduceIte, zero_add]
    exact congrArg (_ + ·) (sum_congr rfl fun m hm ↦ by simp [(mem_erase.mp hm).1.symm])
  have hS_B : 2 * I * ∑ l ∈ E j, cd l / (x₀ j - x₀ l) =
      4 * (∑ l ∈ E j, (c₀ j - c₀ l) / (x₀ j - x₀ l) ^ 3 + ∑ l ∈ E j, ∑ m ∈ E j,
        if l = m then 0 else -(c₀ l - c₀ m) / ((x₀ j - x₀ l) * (x₀ l - x₀ m) ^ 2)) := by
    rw [show (∑ l ∈ E j, cd l / (x₀ j - x₀ l)) = ∑ l ∈ E j, (2 * I *
        ∑ m ∈ E l, (c₀ l - c₀ m) / (x₀ l - x₀ m) ^ 2) / (x₀ j - x₀ l) from
      sum_congr rfl fun l _ ↦ by rw [show cd l = _ from hc_ode l]]
    exact calogero_sum_elim j (fun l ↦ x₀ j - x₀ l) (fun l m ↦ (c₀ l - c₀ m) / (x₀ l - x₀ m) ^ 2)
      (fun l _ ↦ (c₀ j - c₀ l) / (x₀ j - x₀ l) ^ 3)
      (fun l m ↦ -(c₀ l - c₀ m) / ((x₀ j - x₀ l) * (x₀ l - x₀ m) ^ 2))
      (fun l hl ↦ by
        rw [show (x₀ l - x₀ j) ^ 2 = (x₀ j - x₀ l) ^ 2 by ring]; field_simp [hne_er hl]; ring)
      (fun l hl _ _ hlm ↦ by field_simp [hne_er hl, hne hlm])
  have hS_C : 2 * I * ∑ l ∈ E j, c₀ l * xd l / (x₀ j - x₀ l) ^ 2 =
      4 * (∑ l ∈ E j, c₀ j * (x₀ j - x₀ l)⁻¹ ^ 3 + ∑ l ∈ E j, ∑ m ∈ E j,
        if l = m then 0 else -c₀ m / ((x₀ j - x₀ l) ^ 2 * (x₀ l - x₀ m))) := by
    rw [show (∑ l ∈ E j, c₀ l * xd l / (x₀ j - x₀ l) ^ 2) = ∑ l ∈ E j,
        (2 * I * ∑ m ∈ E l, c₀ m / (x₀ l - x₀ m)) / (x₀ j - x₀ l) ^ 2 from
      sum_congr rfl fun l _ ↦ by rw [hxd l, ← mul_assoc, mul_div_cancel₀ _ (hc0 l)]]
    exact calogero_sum_elim j (fun l ↦ (x₀ j - x₀ l) ^ 2) (fun l m ↦ c₀ m / (x₀ l - x₀ m))
      (fun l _ ↦ c₀ j * (x₀ j - x₀ l)⁻¹ ^ 3)
      (fun l m ↦ -c₀ m / ((x₀ j - x₀ l) ^ 2 * (x₀ l - x₀ m)))
      (fun l hl ↦ by rw [show x₀ l - x₀ j = -(x₀ j - x₀ l) by ring]; field_simp [hne_er hl])
      (fun l hl _ _ hlm ↦ by field_simp [hne_er hl, hne hlm])
  have hsng : 4 * ∑ l ∈ E j, c₀ l / (x₀ j - x₀ l) ^ 3 + 4 * ∑ l ∈ E j,
      (c₀ j - c₀ l) / (x₀ j - x₀ l) ^ 3 + 4 * ∑ l ∈ E j, c₀ j * (x₀ j - x₀ l)⁻¹ ^ 3 =
      c₀ j * (8 * ∑ l ∈ E j, (x₀ j - x₀ l)⁻¹ ^ 3) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
  apply mul_left_cancel₀ (hc0 j); linear_combination
    -hprod + hS_A + hS_B + hS_C + 4 * calogero_double_sum_cancel x₀ c₀ j hne + hsng

/-! ### Remark 4.3: Defocusing rational `N`-soliton solution `(4.13)`–`(4.14)` -/

/-- Parameter data `(v_j, a_j, x_{j0}, χ)` for the defocusing rational `N`-soliton `(4.13)`. -/
structure DefocSolitonParams (N : ℕ) where
  /-- Soliton velocities `v_j` satisfying `v_j(v_j + 2) + 2a_j = 0`. -/
  v : Fin N → ℝ
  /-- Positive amplitude parameters `0 < a_j < 1 / 2`. -/
  a : Fin N → ℝ
  /-- Spatial position offsets `x_{j0}`. -/
  x0 : Fin N → ℝ
  /-- Overall phase angle `χ`. -/
  χ : ℝ

/-- Admissibility conditions `(4.14)` for defocusing rational `N`-soliton parameters:
`0 < a_j < 1/2`, `v_j(v_j + 2) + 2a_j = 0`, and distinct velocities `v_j \ne v_k`. -/
def IsAdmissibleDefocSolitonParams {N : ℕ} (D : DefocSolitonParams N) : Prop :=
  (∀ j : Fin N, 0 < D.a j ∧ D.a j < 1 / 2 ∧ D.v j * (D.v j + 2) + 2 * D.a j = 0) ∧
  Function.Injective D.v

theorem isAdmissibleDefocSolitonParams_iff {N : ℕ} (D : DefocSolitonParams N) :
    IsAdmissibleDefocSolitonParams D ↔
      (∀ j : Fin N, 0 < D.a j ∧ D.a j < 1 / 2 ∧ D.v j * (D.v j + 2) + 2 * D.a j = 0) ∧
      Function.Injective D.v :=
  Iff.rfl

namespace IsAdmissibleDefocSolitonParams
variable {N : ℕ} {D : DefocSolitonParams N}
theorem a_pos (h : IsAdmissibleDefocSolitonParams D) (j : Fin N) : 0 < D.a j := (h.1 j).1
theorem a_lt_half (h : IsAdmissibleDefocSolitonParams D) (j : Fin N) :
    D.a j < 1 / 2 := (h.1 j).2.1
theorem dispersion (h : IsAdmissibleDefocSolitonParams D) (j : Fin N) :
    D.v j * (D.v j + 2) + 2 * D.a j = 0 := (h.1 j).2.2
theorem v_injective (h : IsAdmissibleDefocSolitonParams D) : Function.Injective D.v := h.2
theorem v_sub_v_ne_zero (h : IsAdmissibleDefocSolitonParams D) {j k : Fin N} (hjk : j ≠ k) :
    D.v j - D.v k ≠ 0 := sub_ne_zero.mpr (h.v_injective.ne hjk)
theorem v_lt_zero (h : IsAdmissibleDefocSolitonParams D) (j : Fin N) : D.v j < 0 := by
  nlinarith [h.a_pos j, h.dispersion j]
theorem neg_two_lt_v (h : IsAdmissibleDefocSolitonParams D) (j : Fin N) : -2 < D.v j := by
  nlinarith [h.a_pos j, h.dispersion j]
theorem v_ne_zero (h : IsAdmissibleDefocSolitonParams D) (j : Fin N) : D.v j ≠ 0 :=
  (h.v_lt_zero j).ne
theorem v_add_two_ne_zero (h : IsAdmissibleDefocSolitonParams D) (j : Fin N) : D.v j + 2 ≠ 0 :=
  ne_of_gt (by linarith [h.neg_two_lt_v j])
end IsAdmissibleDefocSolitonParams

/-- Defocusing traveling-wave coordinate `\xi_j(x, t) = x - v_j t - x_{j0}` `(4.13d)`. -/
def defocSolitonXi {N : ℕ} (D : DefocSolitonParams N) (j : Fin N) (x t : ℂ) : ℂ :=
  x - (D.v j : ℂ) * t - (D.x0 j : ℂ)
theorem defocSolitonXi_def {N : ℕ} (D : DefocSolitonParams N) (j : Fin N) (x t : ℂ) :
    defocSolitonXi D j x t = x - (D.v j : ℂ) * t - (D.x0 j : ℂ) := by unfold defocSolitonXi; rfl
@[simp] theorem defocSolitonXi_apply {N : ℕ} (D : DefocSolitonParams N) (j : Fin N) (x t : ℂ) :
    defocSolitonXi D j x t = x - (D.v j : ℂ) * t - (D.x0 j : ℂ) := by unfold defocSolitonXi; rfl

/-- Defocusing `N`-soliton denominator matrix `\tilde F` `(4.13b)`. -/
def defocSolitonMatrixF {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ if j = k then defocSolitonXi D j x t + Complex.I / (D.a j : ℂ)
    else -(2 * Complex.I) / ((D.v j - D.v k : ℝ) : ℂ)
theorem defocSolitonMatrixF_def {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocSolitonMatrixF D x t = Matrix.of fun j k ↦ if j = k then defocSolitonXi D j x t +
      Complex.I / (D.a j : ℂ) else -(2 * Complex.I) / ((D.v j - D.v k : ℝ) : ℂ) := by
  unfold defocSolitonMatrixF; rfl
@[simp] theorem defocSolitonMatrixF_apply {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ)
    (j k : Fin N) : defocSolitonMatrixF D x t j k = if j = k then defocSolitonXi D j x t +
      Complex.I / (D.a j : ℂ) else -(2 * Complex.I) / ((D.v j - D.v k : ℝ) : ℂ) := by
  unfold defocSolitonMatrixF; rfl

/-- Defocusing `N`-soliton numerator matrix `\tilde G` `(4.13c)`. -/
def defocSolitonMatrixG {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ if j = k then defocSolitonXi D j x t + Complex.I * (1 / (D.a j : ℂ) +
    2 / (D.v j : ℂ)) else -(2 * Complex.I) / ((D.v j - D.v k : ℝ) : ℂ)
theorem defocSolitonMatrixG_def {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocSolitonMatrixG D x t = Matrix.of fun j k ↦ if j = k then defocSolitonXi D j x t +
      Complex.I * (1 / (D.a j : ℂ) + 2 / (D.v j : ℂ)) else -(2 * Complex.I) /
      ((D.v j - D.v k : ℝ) : ℂ) := by unfold defocSolitonMatrixG; rfl
@[simp] theorem defocSolitonMatrixG_apply {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ)
    (j k : Fin N) : defocSolitonMatrixG D x t j k = if j = k then defocSolitonXi D j x t +
      Complex.I * (1 / (D.a j : ℂ) + 2 / (D.v j : ℂ)) else -(2 * Complex.I) /
      ((D.v j - D.v k : ℝ) : ℂ) := by unfold defocSolitonMatrixG; rfl

/-- Defocusing `N`-soliton prefactor `\tilde g_0 = e^{{\rm i}\chi}` `(4.13d)`. -/
def defocSolitonG0 {N : ℕ} (D : DefocSolitonParams N) : ℂ := Complex.exp (Complex.I * (D.χ : ℂ))
theorem defocSolitonG0_def {N : ℕ} (D : DefocSolitonParams N) :
    defocSolitonG0 D = Complex.exp (Complex.I * (D.χ : ℂ)) := by unfold defocSolitonG0; rfl
@[simp] theorem defocSolitonG0_apply {N : ℕ} (D : DefocSolitonParams N) :
    defocSolitonG0 D = Complex.exp (Complex.I * (D.χ : ℂ)) := by unfold defocSolitonG0; rfl

/-- Defocusing denominator tau-function `\tilde f(x, t) = \det \tilde F(x, t)` `(4.13a)`. -/
def defocSolitonTauF {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) : ℂ :=
  (defocSolitonMatrixF D x t).det
theorem defocSolitonTauF_def {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocSolitonTauF D x t = (defocSolitonMatrixF D x t).det := by unfold defocSolitonTauF; rfl
@[simp] theorem defocSolitonTauF_apply {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocSolitonTauF D x t = (defocSolitonMatrixF D x t).det := by unfold defocSolitonTauF; rfl

/-- Defocusing numerator `\tilde g(x, t) = \tilde g_0 \det \tilde G(x, t)` `(4.13a)`. -/
def defocSolitonTauG {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) : ℂ :=
  defocSolitonG0 D * (defocSolitonMatrixG D x t).det
theorem defocSolitonTauG_def {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocSolitonTauG D x t = defocSolitonG0 D * (defocSolitonMatrixG D x t).det := by
  unfold defocSolitonTauG; rfl
@[simp] theorem defocSolitonTauG_apply {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocSolitonTauG D x t = defocSolitonG0 D * (defocSolitonMatrixG D x t).det := by
  unfold defocSolitonTauG; rfl

/-- Defocusing rational `N`-soliton `u(x, t) = \tilde g(x, t) / \tilde f(x, t)` `(4.13a)`. -/
def defocNSolitonSol {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) : ℂ :=
  defocSolitonTauG D x t / defocSolitonTauF D x t
theorem defocNSolitonSol_def {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocNSolitonSol D x t = defocSolitonTauG D x t / defocSolitonTauF D x t := by
  unfold defocNSolitonSol; rfl
@[simp] theorem defocNSolitonSol_apply {N : ℕ} (D : DefocSolitonParams N) (x t : ℂ) :
    defocNSolitonSol D x t = defocSolitonTauG D x t / defocSolitonTauF D x t := by
  unfold defocNSolitonSol; rfl

private lemma im_cauchy_quad_eq {N : ℕ} (v : Fin N → ℝ) (d u : Fin N → ℂ) :
    (∑ j : Fin N, star (u j) * (d j * u j - 2 * I *
      ∑ k ∈ Finset.univ.erase j, u k / ((v j - v k : ℝ) : ℂ))).im =
      ∑ j : Fin N, (d j).im * normSq (u j) := by
  let Q := ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, star (u j) * u k / ((v j - v k : ℝ) : ℂ)
  have hQ_re : Q.re = 0 := by
    have hstar : star Q = -Q := by
      simp only [Q, map_sum, map_div₀, map_mul, Complex.star_def, conj_ofReal,
        starRingEnd_self_apply, ← sum_neg_distrib]
      rw [show (∑ j, ∑ k ∈ Finset.univ.erase j, u j * starRingEnd ℂ (u k) /
          ((v j - v k : ℝ) : ℂ)) = ∑ k, ∑ j ∈ Finset.univ.erase k, u j * starRingEnd ℂ (u k) /
          ((v j - v k : ℝ) : ℂ) by
        simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]; rw [sum_comm]]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by
        rw [show ((v k - v j : ℝ) : ℂ) = -((v j - v k : ℝ) : ℂ) by push_cast; ring, div_neg]; ring
    linarith [show Q.re = -Q.re by simpa [Complex.star_def] using congr_arg re hstar]
  rw [show (∑ j : Fin N, star (u j) * (d j * u j - 2 * I *
      ∑ k ∈ Finset.univ.erase j, u k / ((v j - v k : ℝ) : ℂ))) =
      (∑ j : Fin N, d j * (normSq (u j) : ℂ)) - 2 * (I * Q) by
    simp only [Q, mul_sub, sum_sub_distrib, mul_sum]; refine congrArg₂ (· - ·)
      (sum_congr rfl fun j _ ↦ by rw [Complex.star_def, mul_left_comm, normSq_eq_conj_mul_self])
      (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)]
  simp [sub_im, mul_im, hQ_re, im_sum]

/-- Upper-half-plane nondegeneracy `\tilde f(z, t) \ne 0` for `{\rm Im}\,z \ge 0` and real `t`. -/
theorem defocSolitonTauF_ne_zero_of_im_nonneg {N : ℕ} {D : DefocSolitonParams N}
    (hD : IsAdmissibleDefocSolitonParams D) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    defocSolitonTauF D z (t : ℂ) ≠ 0 := by
  rw [defocSolitonTauF_def]; intro hdet0
  obtain ⟨r, hr_ne, hr_mul⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  have hsum_im : ∑ j : Fin N, (z.im + (D.a j)⁻¹) * normSq (r j) = 0 := by
    have hrow (j : Fin N) : (defocSolitonXi D j z t + I / (D.a j : ℂ)) * r j -
        2 * I * ∑ k ∈ Finset.univ.erase j, r k / ((D.v j - D.v k : ℝ) : ℂ) = 0 := by
      have h0 := congr_fun hr_mul j
      simp only [mulVec, dotProduct, defocSolitonMatrixF_apply, Pi.zero_apply,
        ← add_sum_erase Finset.univ _ (mem_univ j), ↓reduceIte] at h0
      rw [show ∑ x ∈ Finset.univ.erase j, (if j = x then defocSolitonXi D j z t + I / (D.a j : ℂ)
          else -(2 * I) / ((D.v j - D.v x : ℝ) : ℂ)) * r x =
          -(2 * I * ∑ k ∈ Finset.univ.erase j, r k / ((D.v j - D.v k : ℝ) : ℂ)) by
        simp_rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun k hk ↦ by
          simp [(ne_of_mem_erase hk).symm]; ring] at h0; linear_combination h0
    have htot := congrArg im (sum_eq_zero fun j _ ↦ by rw [hrow j, mul_zero]
      : ∑ j : Fin N, star (r j) * ((defocSolitonXi D j z t + I / (D.a j : ℂ)) * r j -
        2 * I * ∑ k ∈ Finset.univ.erase j, r k / ((D.v j - D.v k : ℝ) : ℂ)) = 0)
    rw [zero_im, im_cauchy_quad_eq] at htot; convert htot using 2 with j _
    simp [defocSolitonXi_apply, div_ofReal, add_im, sub_im]
  exact hr_ne (funext fun j ↦ normSq_eq_zero.mp ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    fun i _ ↦ mul_nonneg (add_nonneg hz (inv_nonneg.mpr (hD.a_pos i).le))
      (normSq_nonneg _)).mp hsum_im j (mem_univ j))).resolve_left
    (add_pos_of_nonneg_of_pos hz (inv_pos.mpr (hD.a_pos j))).ne'))

/-- Real-axis nondegeneracy `\tilde f(x, t) \ne 0` for the defocusing rational `N`-soliton. -/
theorem defocSolitonTauF_ne_zero {N : ℕ} {D : DefocSolitonParams N}
    (hD : IsAdmissibleDefocSolitonParams D) (x t : ℝ) : defocSolitonTauF D (x : ℂ) (t : ℂ) ≠ 0 :=
  defocSolitonTauF_ne_zero_of_im_nonneg hD (by simp) t

private lemma det_eq_sub_bordered {n : ℕ} (M F : Matrix (Fin n) (Fin n) ℂ) (d u w : Fin n → ℂ)
    (c : ℂ) (hd : ∀ j, d j ≠ 0) (hm : ∀ j k, d j * M j k * (d k)⁻¹ = F j k + c * w j * u k) :
    M.det = F.det - c * (borderedMatrix F u w).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
    ⟨Sum.elim Fin.castSucc fun _ ↦ Fin.last n, Fin.lastCases (.inr 0) .inl,
      by rintro (i | j) <;> [simp; (fin_cases j; simp)], Fin.lastCases (by simp) fun _ ↦ by simp⟩
  let B : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun j _ ↦ c * w j
  let C : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ k ↦ u k
  have hUV : fromBlocks 1 B 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) * fromBlocks F (-B) C 1 =
      fromBlocks (F + Matrix.of fun j k ↦ c * w j * u k) 0 C 1 := by
    rw [fromBlocks_multiply]; congr 1 <;> [ext j k; ext j _; simp; simp] <;>
      simp [B, C, Matrix.mul_apply]
  have hM : (diagonal d * M * diagonal (fun k ↦ (d k)⁻¹)).det = M.det := by
    rw [det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm, ← prod_mul_distrib,
      prod_eq_one fun j _ ↦ mul_inv_cancel₀ (hd j), one_mul]
  have hD : diagonal d * M * diagonal (fun k ↦ (d k)⁻¹) =
      F + Matrix.of fun j k ↦ c * w j * u k := by
    ext j k; simp [Matrix.mul_apply, Matrix.diagonal_apply, hm j k]
  have hB : fromBlocks F (-B) C (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (borderedMatrixCorner F u (-(c • w)) 1).submatrix e e := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      [skip; fin_cases j; fin_cases i; (fin_cases i; fin_cases j)] <;> simp [B, C, e]
  rw [← hM, hD, show (F + Matrix.of fun j k ↦ c * w j * u k).det = (fromBlocks 1 B 0
      (1 : Matrix (Fin 1) (Fin 1) ℂ) * fromBlocks F (-B) C 1).det by
      rw [hUV, det_fromBlocks_zero₁₂]; simp, det_mul, det_fromBlocks_zero₂₁, det_one, det_one,
    mul_one, one_mul, hB, det_submatrix_equiv_self, det_borderedMatrixCorner, det_borderedMatrix,
    mul_one]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg, neg_mul, sum_neg_distrib,
    neg_neg, sub_eq_add_neg, add_right_inj, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma det_borderedMatrix_linear {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a₁ a₂ b₁ b₂ : Fin n → ℂ) (c : ℂ) :
    (borderedMatrix D (a₁ + c • a₂) b₁).det =
      (borderedMatrix D a₁ b₁).det + c * (borderedMatrix D a₂ b₁).det ∧
    (borderedMatrix D a₁ (b₁ + c • b₂)).det =
      (borderedMatrix D a₁ b₁).det + c * (borderedMatrix D a₁ b₂).det := by
  refine ⟨?_, ?_⟩ <;> simp only [det_borderedMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, add_mul, sum_add_distrib]
  · rw [show (∑ x, ∑ x_1, D.adjugate x_1 x * b₁ x * (c * a₂ x_1)) =
        c * ∑ x, ∑ x_1, D.adjugate x_1 x * b₁ x * a₂ x_1 by
      simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]; ring
  · rw [show (∑ x, ∑ x_1, D.adjugate x_1 x * (c * b₂ x) * a₁ x_1) =
        c * ∑ x, ∑ x_1, D.adjugate x_1 x * b₂ x * a₁ x_1 by
      simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Spatial derivative `\tilde f_x = -|\tilde F({\bf 1}; {\bf 1})|` for defocusing solitons. -/
theorem hasDerivAt_defocSolitonTauF_x {N : ℕ} {D : DefocSolitonParams N}
    (hD : IsAdmissibleDefocSolitonParams D) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ defocSolitonTauF D (y : ℂ) (t : ℂ))
      (-(borderedMatrix (defocSolitonMatrixF D (x : ℂ) (t : ℂ)) 1 1).det) x := by
  let c : Fin N → ℂ := fun j ↦ -(D.v j : ℂ) * t - (D.x0 j : ℂ) + I / (D.a j : ℂ)
  have heq (y : ℝ) : defocSolitonMatrixF D (y : ℂ) (t : ℂ) = Matrix.of fun j k : Fin N ↦
      if j = k then (y : ℂ) + c j else -(2 * I) / ((D.v j - D.v k : ℝ) : ℂ) := by
    ext j k; simp only [defocSolitonMatrixF_apply, defocSolitonXi_apply, of_apply, c]
    split_ifs <;> ring
  simpa only [defocSolitonTauF_def, ← heq] using
    hasDerivAt_cauchyDiag_det_x D.v (fun {a b} hab ↦ hD.v_sub_v_ne_zero hab) c x

/-- Defocusing rational `N`-soliton squared-modulus identity `(4.13a)`. -/
theorem defocNSolitonSol_normSq_eq {N : ℕ} {D : DefocSolitonParams N}
    (hD : IsAdmissibleDefocSolitonParams D) (x t : ℝ) :
    (Complex.normSq (defocNSolitonSol D (x : ℂ) (t : ℂ)) : ℂ) =
      1 + Complex.I * (deriv (fun y : ℝ ↦ star (defocSolitonTauF D (y : ℂ) (t : ℂ))) x /
          star (defocSolitonTauF D (x : ℂ) (t : ℂ)) -
        deriv (fun y : ℝ ↦ defocSolitonTauF D (y : ℂ) (t : ℂ)) x /
          defocSolitonTauF D (x : ℂ) (t : ℂ)) := by
  set F := defocSolitonMatrixF D (x : ℂ) (t : ℂ); set G := defocSolitonMatrixG D (x : ℂ) (t : ℂ)
  let Fh := Fᵀ.map (starRingEnd ℂ); let Gh := Gᵀ.map (starRingEnd ℂ)
  let av (j : Fin N) := (D.v j : ℂ)⁻¹; let bv (j : Fin N) := (D.v j + 2 : ℂ)⁻¹
  let s (j : Fin N) := (D.v j + 2 : ℂ) / (D.v j : ℂ)
  have hv (j : Fin N) : (D.v j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hD.v_ne_zero j)
  have hv2 (j : Fin N) : (D.v j + 2 : ℂ) ≠ 0 := by exact_mod_cast hD.v_add_two_ne_zero j
  have ha (j : Fin N) : (D.a j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hD.a_pos j).ne'
  have hdisp (j : Fin N) : (D.v j : ℂ) * ((D.v j : ℂ) + 2) + 2 * (D.a j : ℂ) = 0 := by
    exact_mod_cast hD.dispersion j
  have hcauchy {j k : Fin N} (hjk : j ≠ k) :
      starRingEnd ℂ (-(2 * I) / ((D.v k - D.v j : ℝ) : ℂ)) =
        -(2 * I) / ((D.v j - D.v k : ℝ) : ℂ) := by
    simp only [map_div₀, map_neg, map_mul, conj_ofNat, conj_I, conj_ofReal, mul_neg, neg_neg]
    push_cast; rw [show (D.v k : ℂ) - D.v j = -((D.v j : ℂ) - D.v k) by ring, div_neg]; ring
  have hFh_mat (j k : Fin N) : s j * Fh j k * (s k)⁻¹ = F j k + 4 * I * av j * bv k := by
    simp only [Fh, map_apply, transpose_apply, F, s, av, bv]; by_cases hjk : j = k
    · subst hjk; simp only [defocSolitonMatrixF_apply, defocSolitonXi_apply, ↓reduceIte, map_add,
        map_sub, map_mul, map_div₀, conj_ofReal, conj_I]
      field_simp [hv j, hv2 j, ha j]; linear_combination -2 * I * hdisp j
    · have hd : (D.v j : ℂ) - D.v k ≠ 0 := by exact_mod_cast hD.v_sub_v_ne_zero hjk
      simp only [defocSolitonMatrixF_apply, hjk, Ne.symm hjk, ↓reduceIte]
      rw [hcauchy hjk]; push_cast; field_simp [hv j, hv k, hv2 j, hv2 k, hd]; ring
  have hG_eq : G.det = F.det - 2 * I * (borderedMatrix F 1 av).det :=
    det_eq_sub_bordered G F av 1 av (2 * I) (fun j ↦ inv_ne_zero (hv j)) fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [G, F, av]; field_simp [hv j, ha j]; ring
      · have hd : (D.v j : ℂ) - D.v k ≠ 0 := by exact_mod_cast hD.v_sub_v_ne_zero hjk
        simp [G, F, av, hjk]; field_simp [hv j, hv k, hd]; ring
  have hGh_eq : star G.det = F.det + 2 * I * (borderedMatrix F bv 1).det := by
    rw [star_det_eq_conjTranspose, det_eq_sub_bordered Gh F (fun j ↦ (D.v j + 2 : ℂ)) bv 1
      (-2 * I) hv2 fun j k ↦ by
      simp only [Gh, map_apply, transpose_apply, G, F, Pi.one_apply, bv]; by_cases hjk : j = k
      · subst hjk; simp only [defocSolitonMatrixG_apply, defocSolitonMatrixF_apply,
          defocSolitonXi_apply, ↓reduceIte, map_add, map_sub, map_mul, map_div₀, map_one,
          conj_ofReal, conj_I, conj_ofNat]
        field_simp [hv j, hv2 j, ha j]; linear_combination -2 * I * hdisp j
      · have hd : (D.v j : ℂ) - D.v k ≠ 0 := by exact_mod_cast hD.v_sub_v_ne_zero hjk
        simp only [defocSolitonMatrixG_apply, defocSolitonMatrixF_apply, hjk, Ne.symm hjk,
          ↓reduceIte]; rw [hcauchy hjk]; push_cast; field_simp [hv2 j, hv2 k, hd]; ring]; ring
  have hF_star : star F.det = F.det - 4 * I * (borderedMatrix F bv av).det :=
    (star_det_eq_conjTranspose F).trans (det_eq_sub_bordered Fh F s bv av (4 * I)
      (fun j ↦ div_ne_zero (hv2 j) (hv j)) hFh_mat)
  let a₁ := 1 + (-2 : ℂ) • bv; let b₁ := 1 + (2 : ℂ) • av; let lin := det_borderedMatrix_linear F
  have hB_eq : (borderedMatrix Fh 1 1).det = (borderedMatrix F a₁ b₁).det -
      4 * I * (doubleBorderedMatrix F a₁ bv b₁ av).det := by
    rw [det_eq_sub_bordered (borderedMatrix Fh 1 1) (borderedMatrix F a₁ b₁) (Fin.lastCases 1 s)
      (Fin.lastCases 0 bv) (Fin.lastCases 0 av) (4 * I) (fun p ↦ Fin.lastCases (by simp)
        (fun j ↦ by simp only [Fin.lastCases_castSucc, s]; exact div_ne_zero (hv2 j) (hv j)) p)
      fun p q ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) p <;> refine Fin.lastCases ?_ (fun k ↦ ?_) q
        · simp
        · simp [a₁, s, bv]; field_simp [hv k, hv2 k]; ring
        · simp [b₁, s, av]; field_simp [hv j]
        · simpa using hFh_mat j k, doubleBorderedMatrix_def]
  have ha1b1 : (borderedMatrix F a₁ b₁).det = (borderedMatrix F 1 1).det +
      2 * (borderedMatrix F 1 av).det - 2 * (borderedMatrix F bv 1).det -
      4 * (borderedMatrix F bv av).det := by
    dsimp [a₁, b₁]
    rw [(lin 1 bv (1 + (2 : ℂ) • av) av (-2)).1, (lin 1 bv 1 av 2).2, (lin bv bv 1 av 2).2]; ring
  have hJac := det_doubleBorderedMatrix_mul_det F a₁ bv b₁ av
  rw [ha1b1, show (borderedMatrix F a₁ av).det = (borderedMatrix F 1 av).det -
      2 * (borderedMatrix F bv av).det from by dsimp [a₁]; rw [(lin 1 bv av 1 (-2)).1]; ring,
    show (borderedMatrix F bv b₁).det = (borderedMatrix F bv 1).det +
      2 * (borderedMatrix F bv av).det from by dsimp [b₁]; rw [(lin bv 1 1 av 2).2]] at hJac
  have hF_ne : F.det ≠ 0 := by simpa [defocSolitonTauF_def] using defocSolitonTauF_ne_zero hD x t
  rw [show (normSq (defocNSolitonSol D (x : ℂ) (t : ℂ)) : ℂ) = (star G.det * G.det) /
      (star F.det * F.det) from by
      rw [defocNSolitonSol_def, defocSolitonTauG_def, defocSolitonTauF_def, normSq_div,
        normSq_mul, show normSq (defocSolitonG0 D) = 1 from by
          rw [defocSolitonG0_def, mul_comm I, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow],
        one_mul, ofReal_div, normSq_eq_conj_mul_self, normSq_eq_conj_mul_self,
        ← Complex.star_def], (hasDerivAt_defocSolitonTauF_x hD x t).deriv,
    show deriv (fun y : ℝ ↦ star (defocSolitonTauF D (y : ℂ) (t : ℂ))) x =
      -(borderedMatrix Fh 1 1).det from by
      rw [(hasDerivAt_defocSolitonTauF_x hD x t).star.deriv, star_neg, star_det_eq_conjTranspose]
      congr 2; ext p q; refine Fin.lastCases ?_ (fun j ↦ ?_) p <;>
        refine Fin.lastCases ?_ (fun k ↦ ?_) q <;> simp [Fh, F]]
  change _ = 1 + I * (-(borderedMatrix Fh 1 1).det / star F.det -
    -(borderedMatrix F 1 1).det / F.det)
  field_simp [hF_ne, star_ne_zero.mpr hF_ne]
  rw [hGh_eq, hG_eq, hF_star, hB_eq, ha1b1]; linear_combination -4 * I ^ 2 * hJac

end

end

end Papers.arxiv_2302_05108
