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

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2302_05108.ConjugateDeterminants
public import Papers.arxiv_2302_05108.TauIdentities

/-!
# Hirota Bilinearization and Bilinear Verification (Sections 2.1–2.2)

Formalizes Proposition 2.1 (Hirota bilinearization `(2.6)`–`(2.7)`) and verifies both Hirota
bilinear equations `(2.6)` and `(2.7)` for the `N`-phase tau-functions via Lemma 2.1, Jacobi's
determinant identity `(B.3)`, and Lemma 2.2 (`(2.11)`–`(2.12)`).

## Main declarations

- `Papers.arxiv_2302_05108.prop2_1_bilinear_eq1`, `prop2_1_bilinear_eq2`:
  Proposition 2.1 (`(2.6)`–`(2.7)`).
- `Papers.arxiv_2302_05108.hirota_tauG_tauF_eq_zero`:
  first Hirota bilinear equation `(2.6)` for `g = g_0 |G|` and `f = |F|`.
- `Papers.arxiv_2302_05108.hirota_star_tauF_tauF_eq`:
  second Hirota bilinear equation `(2.7)` for `f = |F|` and `g = g_0 |G|`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v2`):
  Sections 2.1–2.2 (`(2.6)`–`(2.16)`), Proposition 2.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex

public section

noncomputable section

/-! ### Section 2.1: Hirota bilinearization (Proposition 2.1, `(2.6)`–`(2.7)`) -/

/-- First bilinear equation `(2.6)` of Proposition 2.1: for nonvanishing `f`, the rational ansatz
`u = g / f` satisfies `{\rm i} u_t = u_{xx} + 2 (g / f) (f_x / f)_x` if and only if
`{\rm i} D_t g \cdot f = D_x^2 g \cdot f` `(2.6)`. -/
theorem prop2_1_bilinear_eq1 {f g fx gx : ℝ → ℂ} {ft gt : ℝ → ℂ} {x t : ℝ}
    {fxx gxx f_t g_t : ℂ}
    (hf0 : f x ≠ 0) (hft0 : ft t = f x) (hgt0 : gt t = g x)
    (hfx_nhds : ∀ᶠ y in nhds x, HasDerivAt f (fx y) y) (hfxx : HasDerivAt fx fxx x)
    (hgx_nhds : ∀ᶠ y in nhds x, HasDerivAt g (gx y) y) (hgxx : HasDerivAt gx gxx x)
    (hft : HasDerivAt ft f_t t) (hgt : HasDerivAt gt g_t t) :
    Complex.I * (deriv (fun s ↦ gt s / ft s) t) =
      deriv (fun y ↦ deriv (fun z ↦ g z / f z) y) x +
        2 * (deriv (fun y ↦ deriv f y / f y) x) * (g x / f x) ↔
      Complex.I * hirotaDt (g x) (f x) g_t f_t =
        hirotaDxx (g x) (f x) (gx x) (fx x) gxx fxx := by
  have hfx : HasDerivAt f (fx x) x := hfx_nhds.self_of_nhds
  have hgx : HasDerivAt g (gx x) x := hgx_nhds.self_of_nhds
  have hut : HasDerivAt (fun s ↦ gt s / ft s) ((g_t * f x - g x * f_t) / f x ^ 2) t := by
    have h := hgt.div hft (hft0.symm ▸ hf0)
    convert h using 1
    simp [hft0, hgt0]
  have hux_fn : ∀ᶠ y in nhds x,
      deriv (fun z ↦ g z / f z) y = (gx y * f y - g y * fx y) / f y ^ 2 := by
    have hne : ∀ᶠ y in nhds x, f y ≠ 0 := hfx.continuousAt.eventually_ne hf0
    filter_upwards [hne, hgx_nhds, hfx_nhds] with y hy0 hyg hyf
    exact (hyg.div hyf hy0).deriv
  have huxx_pt :
      HasDerivAt (fun y ↦ (gx y * f y - g y * fx y) / f y ^ 2)
        ((gxx * f x - 2 * gx x * fx x + g x * fxx) / f x ^ 2 -
          2 * (g x / f x) * ((fxx * f x - fx x ^ 2) / f x ^ 2)) x := by
    have hnum :
        HasDerivAt (fun y ↦ gx y * f y - g y * fx y)
          ((gxx * f x + gx x * fx x) - (gx x * fx x + g x * fxx)) x :=
      (hgxx.mul hfx).sub (hgx.mul hfxx)
    have hden : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x ^ 1 * fx x) x := hfx.pow 2
    have hdiv := hnum.div hden (pow_ne_zero 2 hf0)
    convert hdiv using 1
    field_simp [hf0]
    ring
  have huxx :
      deriv (fun y ↦ deriv (fun z ↦ g z / f z) y) x =
        (gxx * f x - 2 * gx x * fx x + g x * fxx) / f x ^ 2 -
          2 * (g x / f x) * ((fxx * f x - fx x ^ 2) / f x ^ 2) := by
    rw [Filter.EventuallyEq.deriv_eq hux_fn, huxx_pt.deriv]
  have hflog_fn : ∀ᶠ y in nhds x, deriv f y / f y = fx y / f y :=
    hfx_nhds.mono fun y hy ↦ by rw [hy.deriv]
  have hflog_pt :
      HasDerivAt (fun y ↦ fx y / f y) ((fxx * f x - fx x ^ 2) / f x ^ 2) x := by
    convert hfxx.div hfx hf0 using 1
    ring
  have hflog : deriv (fun y ↦ deriv f y / f y) x = (fxx * f x - fx x ^ 2) / f x ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hflog_fn, hflog_pt.deriv]
  rw [hut.deriv, huxx, hflog, hirotaDt_def, hirotaDxx_def]
  have hf2 : f x ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  constructor
  · intro h
    field_simp [hf0, hf2] at h
    apply mul_left_cancel₀ hf0
    linear_combination h
  · intro h
    field_simp [hf0, hf2]
    linear_combination f x * h

/-- Second bilinear equation `(2.7)` of Proposition 2.1: for nonvanishing `f` and `u = g / f`,
the density identity `|u|^2 = -\mu - {\rm i} \partial_x \ln(f^* / f)` `(2.5)` is equivalent to
`{\rm i} D_x f^* \cdot f = -\mu f^* f - g^* g` `(2.7)`. -/
theorem prop2_1_bilinear_eq2 {f g : ℝ → ℂ} {x : ℝ} {fx : ℂ} (mu : ℝ)
    (hf0 : f x ≠ 0) :
    star (g x / f x) * (g x / f x) =
        -(mu : ℂ) + Complex.I * ((fx * star (f x) - f x * star fx) / (f x * star (f x))) ↔
      Complex.I * hirotaDx (star (f x)) (f x) (star fx) fx =
        -(mu : ℂ) * star (f x) * f x - star (g x) * g x := by
  rw [hirotaDx_def]
  have hsf0 : star (f x) ≠ 0 := star_ne_zero.mpr hf0
  have hprod0 : f x * star (f x) ≠ 0 := mul_ne_zero hf0 hsf0
  rw [star_div₀]
  constructor
  · intro h
    have h' := congr_arg (· * (f x * star (f x))) h
    field_simp [hf0, hsf0, hprod0] at h'
    linear_combination h'
  · intro h
    field_simp [hf0, hsf0, hprod0]
    linear_combination h

/-! ### Section 2.2.1: Proof of the first Hirota bilinear equation `(2.6)` -/

private theorem deriv_tauF_x_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun y : ℝ ↦ tauF P y t) x =
      -Complex.I * (muTotal P : ℂ) * tauF P x t -
        Complex.I * (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det :=
  (hasDerivAt_tauF_x hP x t).deriv

private theorem deriv_tauF_t_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun s : ℝ ↦ tauF P x s) t =
      Complex.I * (∑ j : Fin N, ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ)) * tauF P x t +
        Complex.I *
          ((borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun j ↦ (P.p j : ℂ))).det +
            (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)).det) :=
  (hasDerivAt_tauF_t hP x t).deriv

private theorem deriv_tauF_xx_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) x =
      -((muTotal P : ℂ) ^ 2) * tauF P x t -
        2 * (muTotal P : ℂ) * (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det +
        (borderedMatrix (matrixF P x t) (fun _ ↦ 1) (fun j ↦ (P.p j : ℂ))).det -
        (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)).det := by
  have hfn : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) =
      fun y : ℝ ↦ -Complex.I * (muTotal P : ℂ) * tauF P y t -
        Complex.I * (borderedMatrix (matrixF P y t) (fun _ ↦ 1) (fun _ ↦ 1)).det :=
    funext fun y ↦ deriv_tauF_x_eq hP y t
  rw [hfn]
  exact (hasDerivAt_tauF_xx hP x t).deriv

private theorem deriv_tauG_x_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun y : ℝ ↦ tauG P y t) x =
      g0Coeff P * (-Complex.I * ((muTotal P : ℂ) * (matrixG P x t).det -
        (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det)) := by
  have hfn : (fun y : ℝ ↦ tauG P y t) = fun y : ℝ ↦ g0Coeff P * (matrixG P y t).det :=
    funext fun y ↦ tauG_def P y t
  rw [hfn]
  exact ((hasDerivAt_det_matrixG_x hP x t).const_mul (g0Coeff P)).deriv

private theorem deriv_tauG_t_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun s : ℝ ↦ tauG P x s) t =
      g0Coeff P * (Complex.I * (∑ j : Fin N, (((P.p j : ℂ) ^ 2 - (P.q j : ℂ) ^ 2))) *
        (matrixG P x t).det -
        Complex.I * (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ) ^ 2)
          (Pi.single 0 1)).det -
        Complex.I * (doubleBorderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)
          (fun _ ↦ 1) (Pi.single 0 1)).det) := by
  have hfn : (fun s : ℝ ↦ tauG P x s) = fun s : ℝ ↦ g0Coeff P * (matrixG P x s).det :=
    funext fun s ↦ tauG_def P x s
  rw [hfn]
  exact ((hasDerivAt_det_matrixG_t hP x t).const_mul (g0Coeff P)).deriv

private theorem deriv_tauG_xx_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauG P z t) y) x =
      g0Coeff P * (-((muTotal P : ℂ) ^ 2) * (matrixG P x t).det +
        2 * (muTotal P : ℂ) *
          (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det +
        (borderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ) ^ 2) (Pi.single 0 1)).det -
        (doubleBorderedMatrix (matrixF P x t) (fun k ↦ (P.q k : ℂ)) (fun _ ↦ 1)
          (fun _ ↦ 1) (Pi.single 0 1)).det) := by
  have hfn : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauG P z t) y) =
      fun y : ℝ ↦ g0Coeff P * (-Complex.I * ((muTotal P : ℂ) * (matrixG P y t).det -
        (borderedMatrix (matrixF P y t) (fun k ↦ (P.q k : ℂ)) (Pi.single 0 1)).det)) :=
    funext fun y ↦ deriv_tauG_x_eq hP y t
  rw [hfn]
  exact ((hasDerivAt_det_matrixG_xx hP x t).const_mul (g0Coeff P)).deriv

/-- First Hirota bilinear equation `(2.6)` for the `N`-phase tau-functions `g = g_0 |G|` and
`f = |F|`: `{\rm i} D_t g \cdot f = D_x^2 g \cdot f` holds identically on `\mathbb{R}^2`. -/
theorem hirota_tauG_tauF_eq_zero {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    Complex.I *
        hirotaDt (tauG P x t) (tauF P x t)
          (deriv (fun s : ℝ ↦ tauG P x s) t) (deriv (fun s : ℝ ↦ tauF P x s) t) =
      hirotaDxx (tauG P x t) (tauF P x t)
        (deriv (fun y : ℝ ↦ tauG P y t) x) (deriv (fun y : ℝ ↦ tauF P y t) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauG P z t) y) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ tauF P z t) y) x) := by
  rw [hirotaDt_def, hirotaDxx_def, deriv_tauG_t_eq hP, deriv_tauF_t_eq hP,
    deriv_tauG_xx_eq hP, deriv_tauG_x_eq hP, deriv_tauF_x_eq hP, deriv_tauF_xx_eq hP,
    tauG_def, tauF_def]
  set F := matrixF P x t
  set G := matrixG P x t
  set a : Fin N → ℂ := fun k ↦ (P.q k : ℂ)
  set b : Fin N → ℂ := fun _ ↦ 1
  set c : Fin N → ℂ := fun _ ↦ 1
  set d : Fin N → ℂ := Pi.single 0 1
  have hjacobi :
      (doubleBorderedMatrix F a b c d).det * F.det =
        (borderedMatrix F a c).det * (borderedMatrix F b d).det -
          (borderedMatrix F a d).det * (borderedMatrix F b c).det :=
    det_doubleBorderedMatrix_mul_det F a b c d
  have hG_bord : G.det = -(borderedMatrix F b d).det := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    exact det_updateRow_zero_eq_neg_det_borderedMatrix F b
  have hpoly :
      2 * (doubleBorderedMatrix F a b c d).det * F.det +
        2 * (borderedMatrix F a c).det * G.det +
        2 * (borderedMatrix F a d).det * (borderedMatrix F b c).det = 0 := by
    rw [hG_bord]
    linear_combination 2 * hjacobi
  have hsum_sq :
      (∑ j : Fin N, ((P.p j ^ 2 - P.q j ^ 2 : ℝ) : ℂ)) =
        ∑ j : Fin N, (((P.p j : ℂ) ^ 2 - (P.q j : ℂ) ^ 2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [hsum_sq]
  dsimp only [b, c] at hpoly ⊢
  ring_nf
  simp only [Complex.I_sq]
  linear_combination g0Coeff P * hpoly

/-! ### Section 2.2.2: Proof of the second Hirota bilinear equation `(2.7)` -/

private theorem det_succ_split_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    M.det =
      M 0 0 * (Matrix.of fun i k : Fin m ↦ M i.succ k.succ).det +
        (borderedMatrix (Matrix.of fun i k : Fin m ↦ M i.succ k.succ)
          (fun k : Fin m ↦ M 0 k.succ) (fun i : Fin m ↦ M i.succ 0)).det := by
  let e := finRotate (m + 1)
  have hreidx : (Matrix.reindex e.symm e.symm M).det = M.det := Matrix.det_reindex_self e.symm M
  have he_last : e (Fin.last m) = 0 := finRotate_last
  have he_cast (j : Fin m) : e j.castSucc = j.succ := by
    ext
    simp [e, finRotate, finAddFlip]
  have hmat : Matrix.reindex e.symm e.symm M =
      borderedMatrixCorner (Matrix.of fun i k : Fin m ↦ M i.succ k.succ)
        (fun k : Fin m ↦ M 0 k.succ) (fun i : Fin m ↦ M i.succ 0) (M 0 0) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [he_last, borderedMatrixCorner_last_last]
    · simp only [he_last, he_cast, borderedMatrixCorner_last_castSucc]
    · simp only [he_last, he_cast, borderedMatrixCorner_castSucc_last]
    · simp only [he_cast, borderedMatrixCorner_castSucc_castSucc, Matrix.of_apply]
  rw [← hreidx, hmat, det_borderedMatrixCorner, det_borderedMatrix]
  ring

private theorem det_updateRow_zero_add_single {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Δ : ℂ) :
    (M.updateRow 0 (fun k ↦ M 0 k + if k = 0 then Δ else 0)).det =
      M.det + Δ * (Matrix.of fun i k : Fin m ↦ M i.succ k.succ).det := by
  rw [det_succ_split_zero, det_succ_split_zero M]
  have hsub :
      (Matrix.of fun i k : Fin m ↦
        (M.updateRow 0 (fun l ↦ M 0 l + if l = 0 then Δ else 0)) i.succ k.succ) =
      Matrix.of fun i k : Fin m ↦ M i.succ k.succ := by
    ext i k; simp
  have hrow :
      (fun k : Fin m ↦ (M.updateRow 0 (fun l ↦ M 0 l + if l = 0 then Δ else 0)) 0 k.succ) =
      (fun k : Fin m ↦ M 0 k.succ) := by
    ext k; simp
  have hcol :
      (fun i : Fin m ↦ (M.updateRow 0 (fun l ↦ M 0 l + if l = 0 then Δ else 0)) i.succ 0) =
      (fun i : Fin m ↦ M i.succ 0) := by
    ext i; simp
  rw [hsub, hrow, hcol]
  simp only [Matrix.updateRow_self, ↓reduceIte]
  ring

private theorem det_borderedMatrix_add_row {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a₁ a₂ b : Fin n → ℂ) :
    (borderedMatrix D (a₁ + a₂) b).det =
      (borderedMatrix D a₁ b).det + (borderedMatrix D a₂ b).det := by
  rw [Matrix.det_succ_row (borderedMatrix D (a₁ + a₂) b) (Fin.last n),
    Matrix.det_succ_row (borderedMatrix D a₁ b) (Fin.last n),
    Matrix.det_succ_row (borderedMatrix D a₂ b) (Fin.last n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub (u : Fin n → ℂ) :
      (borderedMatrix D u b).submatrix (Fin.last n).succAbove j.succAbove =
        (borderedMatrix D 0 b).submatrix (Fin.last n).succAbove j.succAbove := by
    ext i k
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    refine Fin.lastCases ?_ (fun k₀ ↦ ?_) (j.succAbove k)
    · simp only [borderedMatrix_apply_castSucc_last]
    · simp only [borderedMatrix_apply_castSucc_castSucc]
  rw [hsub (a₁ + a₂), hsub a₁, hsub a₂]
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp only [borderedMatrix_apply_last_last]
    ring
  · simp only [borderedMatrix_apply_last_castSucc, Pi.add_apply]
    ring

private theorem det_borderedMatrix_add_col {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (a b₁ b₂ : Fin n → ℂ) :
    (borderedMatrix D a (b₁ + b₂)).det =
      (borderedMatrix D a b₁).det + (borderedMatrix D a b₂).det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (borderedMatrix D a b₁),
    ← Matrix.det_transpose (borderedMatrix D a b₂)]
  have ht (u v : Fin n → ℂ) : (borderedMatrix D u v)ᵀ = borderedMatrix Dᵀ v u := by
    ext i j
    simp only [Matrix.transpose_apply]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [borderedMatrix_apply_last_last]
    · simp only [borderedMatrix_apply_last_castSucc, borderedMatrix_apply_castSucc_last]
    · simp only [borderedMatrix_apply_castSucc_last, borderedMatrix_apply_last_castSucc]
    · simp only [borderedMatrix_apply_castSucc_castSucc, Matrix.transpose_apply]
  rw [ht, ht, ht, det_borderedMatrix_add_row]

private theorem det_borderedMatrix_single_last_row {m : ℕ}
    (D : Matrix (Fin m) (Fin m) ℂ) (a c : Fin m → ℂ) (f₂ : Fin m → ℂ) :
    (borderedMatrix (borderedMatrix D a c)
      (Pi.single (Fin.last m) 1) (Fin.lastCases 0 f₂)).det =
      -(borderedMatrix D a f₂).det := by
  let M := borderedMatrix (borderedMatrix D a c) (Pi.single (Fin.last m) 1) (Fin.lastCases 0 f₂)
  rw [Matrix.det_succ_row M (Fin.last (m + 1))]
  rw [Finset.sum_eq_single (Fin.last m).castSucc]
  · have hM_entry : M (Fin.last (m + 1)) (Fin.last m).castSucc = 1 := by
      simp only [M, borderedMatrix_apply_last_castSucc, Pi.single_eq_same]
    have hsign : (-1 : ℂ) ^ ((Fin.last (m + 1)).1 + (Fin.last m).castSucc.1) = -1 := by
      simp only [Fin.val_last, Fin.val_castSucc]
      have : (m + 1) + m = 2 * m + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    have hsub : M.submatrix (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove =
        borderedMatrix D a f₂ := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, M]
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp only [Fin.succAbove_castSucc_self]
        rw [Fin.succ_last]
        simp only [borderedMatrix_apply_castSucc_last, Fin.lastCases_last,
          borderedMatrix_apply_last_last]
      · have hne : (Fin.last m).castSucc.succAbove j₀.castSucc = j₀.castSucc.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt]
          simp [Fin.castSucc_lt_last]
        rw [hne]
        simp only [borderedMatrix_apply_castSucc_castSucc, borderedMatrix_apply_last_castSucc]
      · simp only [Fin.succAbove_castSucc_self]
        rw [Fin.succ_last]
        simp only [borderedMatrix_apply_castSucc_last, Fin.lastCases_castSucc]
      · have hne : (Fin.last m).castSucc.succAbove j₀.castSucc = j₀.castSucc.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt]
          simp [Fin.castSucc_lt_last]
        rw [hne]
        simp only [borderedMatrix_apply_castSucc_castSucc]
    rw [hM_entry, hsign, hsub]
    ring
  · intro j _ hj
    have hj' : M (Fin.last (m + 1)) j = 0 := by
      revert hj
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · intro _
        simp only [M, borderedMatrix_apply_last_last]
      · intro hj
        have hj₀ : j₀ ≠ Fin.last m := fun h ↦ hj (by rw [h])
        simp only [M, borderedMatrix_apply_last_castSucc, Pi.single_eq_of_ne hj₀]
    simp [hj']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem det_borderedMatrix_single_last_col {m : ℕ}
    (D : Matrix (Fin m) (Fin m) ℂ) (a c : Fin m → ℂ) (f₁ : Fin m → ℂ) :
    (borderedMatrix (borderedMatrix D a c)
      (Fin.lastCases 0 f₁) (Pi.single (Fin.last m) 1)).det =
      -(borderedMatrix D f₁ c).det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (borderedMatrix D f₁ c)]
  have ht (u v : Fin m → ℂ) : (borderedMatrix D u v)ᵀ = borderedMatrix Dᵀ v u := by
    ext i j
    simp only [Matrix.transpose_apply]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [borderedMatrix_apply_last_last]
    · simp only [borderedMatrix_apply_last_castSucc, borderedMatrix_apply_castSucc_last]
    · simp only [borderedMatrix_apply_castSucc_last, borderedMatrix_apply_last_castSucc]
    · simp only [borderedMatrix_apply_castSucc_castSucc, Matrix.transpose_apply]
  have ht2 (u v : Fin (m + 1) → ℂ) :
      (borderedMatrix (borderedMatrix D a c) u v)ᵀ =
        borderedMatrix (borderedMatrix Dᵀ c a) v u := by
    ext i j
    simp only [Matrix.transpose_apply]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [borderedMatrix_apply_last_last]
    · simp only [borderedMatrix_apply_last_castSucc, borderedMatrix_apply_castSucc_last]
    · simp only [borderedMatrix_apply_castSucc_last, borderedMatrix_apply_last_castSucc]
    · simp only [borderedMatrix_apply_castSucc_castSucc]
      refine Fin.lastCases ?_ (fun i₀' ↦ ?_) i₀ <;> refine Fin.lastCases ?_ (fun j₀' ↦ ?_) j₀
      · simp only [borderedMatrix_apply_last_last]
      · simp only [borderedMatrix_apply_last_castSucc, borderedMatrix_apply_castSucc_last]
      · simp only [borderedMatrix_apply_castSucc_last, borderedMatrix_apply_last_castSucc]
      · simp only [borderedMatrix_apply_castSucc_castSucc, Matrix.transpose_apply]
  rw [ht2, ht, det_borderedMatrix_single_last_row]

private theorem det_borderedMatrix_single_last_both {m : ℕ}
    (D : Matrix (Fin m) (Fin m) ℂ) (a c : Fin m → ℂ) :
    (borderedMatrix (borderedMatrix D a c)
      (Pi.single (Fin.last m) 1) (Pi.single (Fin.last m) 1)).det = -D.det := by
  let M := borderedMatrix (borderedMatrix D a c)
    (Pi.single (Fin.last m) 1) (Pi.single (Fin.last m) 1)
  rw [Matrix.det_succ_row M (Fin.last (m + 1))]
  rw [Finset.sum_eq_single (Fin.last m).castSucc]
  · have hM_entry : M (Fin.last (m + 1)) (Fin.last m).castSucc = 1 := by
      simp only [M, borderedMatrix_apply_last_castSucc, Pi.single_eq_same]
    have hsign : (-1 : ℂ) ^ ((Fin.last (m + 1)).1 + (Fin.last m).castSucc.1) = -1 := by
      simp only [Fin.val_last, Fin.val_castSucc]
      have : (m + 1) + m = 2 * m + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    let M' := M.submatrix (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove
    have hM' : M'.det = D.det := by
      rw [Matrix.det_succ_column M' (Fin.last m)]
      rw [Finset.sum_eq_single (Fin.last m)]
      · have h1 : M' (Fin.last m) (Fin.last m) = 1 := by
          simp only [M', M, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_castSucc_self]
          rw [Fin.succ_last]
          simp only [borderedMatrix_apply_castSucc_last, Pi.single_eq_same]
        have h2 : (-1 : ℂ) ^ ((Fin.last m).1 + (Fin.last m).1) = 1 := by
          simp only [Fin.val_last, ← two_mul, pow_mul]
          norm_num
        have h3 : M'.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = D := by
          ext i j
          have hne (k : Fin m) :
              (Fin.last m).castSucc.succAbove k.castSucc = k.castSucc.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt]
            simp [Fin.castSucc_lt_last]
          simp only [M', M, Matrix.submatrix_apply, Fin.succAbove_last, hne,
            borderedMatrix_apply_castSucc_castSucc]
        rw [h1, h2, h3]
        ring
      · intro i _ hi
        have hi' : M' i (Fin.last m) = 0 := by
          revert hi
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · intro hi; exact absurd rfl hi
          · intro _
            simp only [M', M, Matrix.submatrix_apply, Fin.succAbove_last,
              Fin.succAbove_castSucc_self]
            rw [Fin.succ_last]
            simp only [borderedMatrix_apply_castSucc_last,
              Pi.single_eq_of_ne (Fin.castSucc_ne_last i₀)]
        simp [hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hM_entry, hsign]
    dsimp only [M'] at hM'
    rw [hM']
    ring
  · intro j _ hj
    have hj' : M (Fin.last (m + 1)) j = 0 := by
      revert hj
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · intro _
        simp only [M, borderedMatrix_apply_last_last]
      · intro hj
        have hj₀ : j₀ ≠ Fin.last m := fun h ↦ hj (by rw [h])
        simp only [M, borderedMatrix_apply_last_castSucc, Pi.single_eq_of_ne hj₀]
    simp [hj']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem det_borderedMatrix_corner_one_one {m : ℕ}
    (D : Matrix (Fin m) (Fin m) ℂ) (f₁ f₂ : Fin m → ℂ) :
    (borderedMatrix (borderedMatrix D (fun _ ↦ 1) (fun _ ↦ 1))
      (Fin.lastCases 1 f₁) (Fin.lastCases 1 f₂)).det =
      -D.det - (borderedMatrix D f₁ (fun _ ↦ 1)).det -
        (borderedMatrix D (fun _ ↦ 1) f₂).det +
        (doubleBorderedMatrix D (fun _ ↦ 1) f₁ (fun _ ↦ 1) f₂).det := by
  have h1 : Fin.lastCases (motive := fun _ ↦ ℂ) 1 f₁ =
      Fin.lastCases (motive := fun _ ↦ ℂ) 0 f₁ + Pi.single (Fin.last m) 1 := by
    ext i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp
  have h2 : Fin.lastCases (motive := fun _ ↦ ℂ) 1 f₂ =
      Fin.lastCases (motive := fun _ ↦ ℂ) 0 f₂ + Pi.single (Fin.last m) 1 := by
    ext i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp
  rw [h1, h2, det_borderedMatrix_add_row, det_borderedMatrix_add_col, det_borderedMatrix_add_col,
    ← doubleBorderedMatrix_def, det_borderedMatrix_single_last_col,
    det_borderedMatrix_single_last_row, det_borderedMatrix_single_last_both]
  ring

private theorem det_add_last_row_mul {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (u : Fin m → ℂ) :
    (Matrix.of fun i j : Fin (m + 1) ↦
      M i j + Fin.lastCases (0 : ℂ) u i * M (Fin.last m) j).det = M.det := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ m),
      (Matrix.of fun i j : Fin (m + 1) ↦
        M i j + Fin.lastCases (0 : ℂ)
          (fun i₀ : Fin m ↦ if i₀.1 < k then u i₀ else 0) i * M (Fin.last m) j).det = M.det := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (Matrix.of fun i j : Fin (m + 1) ↦
          M i j + Fin.lastCases (0 : ℂ)
            (fun i₀ : Fin m ↦ if i₀.1 < 0 then u i₀ else 0) i * M (Fin.last m) j) = M := by
        ext i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp
      rw [heq]
    | succ k ih =>
      intro hk
      let idx : Fin m := ⟨k, by omega⟩
      let Mprev := Matrix.of fun i j : Fin (m + 1) ↦
        M i j + Fin.lastCases (0 : ℂ)
          (fun i₀ : Fin m ↦ if i₀.1 < k then u i₀ else 0) i * M (Fin.last m) j
      have hupd :
          (Matrix.of fun i j : Fin (m + 1) ↦
            M i j + Fin.lastCases (0 : ℂ)
              (fun i₀ : Fin m ↦ if i₀.1 < k + 1 then u i₀ else 0) i * M (Fin.last m) j) =
          Mprev.updateRow idx.castSucc (Mprev idx.castSucc + u idx • Mprev (Fin.last m)) := by
        ext i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · simp only [Mprev, Matrix.of_apply, Fin.lastCases_last, zero_mul, add_zero,
            Matrix.updateRow_apply, Fin.ne_of_gt (Fin.castSucc_lt_last idx), ↓reduceIte]
        · by_cases hi : i₀ = idx
          · subst hi
            simp only [Mprev, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
              zero_mul, add_zero, Matrix.updateRow_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            dsimp only [idx]
            simp
          · have hne : i₀.castSucc ≠ idx.castSucc := fun h ↦ hi (Fin.castSucc_inj.mp h)
            have hlt : i₀.1 < k + 1 ↔ i₀.1 < k := by
              have hval : i₀.1 ≠ k := fun h ↦ hi (Fin.ext h)
              omega
            simp only [Mprev, Matrix.of_apply, Fin.lastCases_castSucc, Matrix.updateRow_apply,
              hne, ↓reduceIte, hlt]
      rw [hupd, Matrix.det_updateRow_add_smul_self _ (Fin.castSucc_ne_last idx), ih (by omega)]
  simpa using hstep m (le_refl m)

private theorem det_add_outerProduct_one {m : ℕ}
    (D : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    D.det - (borderedMatrix D v (fun _ ↦ 1)).det =
      (D + Matrix.of fun _ k ↦ v k).det := by
  let M₁ := borderedMatrixCorner (D + Matrix.of fun _ k ↦ v k) v (fun _ ↦ 1) 1
  have hM₁_det :
      M₁.det = (D + Matrix.of fun _ k ↦ v k).det + (borderedMatrix D v (fun _ ↦ 1)).det := by
    have hrow :
        borderedMatrix (D + Matrix.of fun _ k ↦ v k) v (fun _ ↦ 1) =
          Matrix.of fun i j : Fin (m + 1) ↦
            (borderedMatrix D v (fun _ ↦ 1)) i j +
              Fin.lastCases (0 : ℂ) (fun _ ↦ 1) i *
                (borderedMatrix D v (fun _ ↦ 1)) (Fin.last m) j := by
      ext i j
      simp only [Matrix.of_apply]
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp only [borderedMatrix_apply_last_last, Fin.lastCases_last, zero_mul, add_zero]
      · simp only [borderedMatrix_apply_last_castSucc, Fin.lastCases_last, zero_mul, add_zero]
      · simp only [borderedMatrix_apply_castSucc_last, borderedMatrix_apply_last_last,
          Fin.lastCases_castSucc, one_mul, add_zero]
      · simp only [borderedMatrix_apply_castSucc_castSucc, borderedMatrix_apply_last_castSucc,
          Fin.lastCases_castSucc, Matrix.add_apply, Matrix.of_apply, one_mul]
    have hsub :
        (borderedMatrix (D + Matrix.of fun _ k ↦ v k) v (fun _ ↦ 1)).det =
          (borderedMatrix D v (fun _ ↦ 1)).det := by
      rw [hrow, det_add_last_row_mul]
    have h0 :
        M₁.det = (D + Matrix.of fun _ k ↦ v k).det * 1 -
          ∑ j, ∑ k, (D + Matrix.of fun _ k ↦ v k).adjugate k j * 1 * v k := by
      dsimp only [M₁]
      rw [det_borderedMatrixCorner]
    have h1 :
        (borderedMatrix D v (fun _ ↦ 1)).det =
          -∑ j, ∑ k, D.adjugate k j * 1 * v k := det_borderedMatrix _ _ _
    have h2 :
        (borderedMatrix (D + Matrix.of fun _ k ↦ v k) v (fun _ ↦ 1)).det =
          -∑ j, ∑ k, (D + Matrix.of fun _ k ↦ v k).adjugate k j * 1 * v k :=
      det_borderedMatrix _ _ _
    linear_combination h0 + hsub - h2
  have hM₁_tri : M₁.det = D.det := by
    let M₂ := borderedMatrixCorner D v (fun _ ↦ 0) 1
    have hM₁_M₂ :
        M₁ = Matrix.of fun i j : Fin (m + 1) ↦
          M₂ i j + Fin.lastCases (0 : ℂ) (fun _ ↦ 1) i * M₂ (Fin.last m) j := by
      ext i j
      simp only [Matrix.of_apply, M₁, M₂]
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simp only [borderedMatrixCorner_last_last, Fin.lastCases_last, zero_mul, add_zero]
      · simp only [borderedMatrixCorner_last_castSucc, Fin.lastCases_last, zero_mul, add_zero]
      · simp only [borderedMatrixCorner_castSucc_last, borderedMatrixCorner_last_last,
          Fin.lastCases_castSucc, one_mul, zero_add]
      · simp only [borderedMatrixCorner_castSucc_castSucc, borderedMatrixCorner_last_castSucc,
          Fin.lastCases_castSucc, Matrix.add_apply, Matrix.of_apply, one_mul]
    rw [hM₁_M₂, det_add_last_row_mul]
    dsimp only [M₂]
    rw [det_borderedMatrixCorner]
    simp
  linear_combination hM₁_det - hM₁_tri

private theorem det_borderedMatrix_updateRow_zero_add_single {m : ℕ}
    (F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Δ : ℂ) :
    (borderedMatrix (F.updateRow 0 fun k ↦ F 0 k + if k = 0 then Δ else 0)
      (fun _ ↦ 1) (fun _ ↦ 1)).det =
      (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det +
        Δ * (borderedMatrix (Matrix.of fun i k : Fin m ↦ F i.succ k.succ)
          (fun _ ↦ 1) (fun _ ↦ 1)).det := by
  have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ Fin.castSucc (0 : Fin (m + 1)) := by
    intro h; exact absurd (congr_arg Fin.val h) (by simp)
  have hupd :
      borderedMatrix (F.updateRow 0 fun k ↦ F 0 k + if k = 0 then Δ else 0)
        (fun _ ↦ 1) (fun _ ↦ 1) =
      (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).updateRow (Fin.castSucc 0)
        (fun k ↦ (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) (Fin.castSucc 0) k +
          if k = Fin.castSucc 0 then Δ else 0) := by
    ext j k
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
    · simp only [borderedMatrix_apply_last_last, Matrix.updateRow_apply, hlast, ↓reduceIte]
    · simp only [borderedMatrix_apply_last_castSucc, Matrix.updateRow_apply, hlast, ↓reduceIte]
    · simp only [borderedMatrix_apply_castSucc_last, Matrix.updateRow_apply,
        Fin.castSucc_inj, hlast, ↓reduceIte]
      split_ifs <;> ring
    · simp only [borderedMatrix_apply_castSucc_castSucc, Matrix.updateRow_apply,
        Fin.castSucc_inj]
  rw [hupd]
  change ((borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).updateRow 0
    (fun k ↦ (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) 0 k + if k = 0 then Δ else 0)).det = _
  rw [det_updateRow_zero_add_single]
  congr 1
  refine congr_arg (Δ * ·) (congr_arg Matrix.det ?_)
  ext i k
  simp only [Matrix.of_apply]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
  · rw [Fin.succ_last]
    simp only [borderedMatrix_apply_last_last]
  · rw [Fin.succ_last, ← Fin.castSucc_succ]
    simp only [borderedMatrix_apply_last_castSucc]
  · rw [← Fin.castSucc_succ, Fin.succ_last]
    simp only [borderedMatrix_apply_castSucc_last]
  · rw [← Fin.castSucc_succ, ← Fin.castSucc_succ]
    simp only [borderedMatrix_apply_castSucc_castSucc, Matrix.of_apply]

private theorem hasDerivAt_conjMatrixF_det_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (conjMatrixF P s t).det)
      (-Complex.I * (muTotal P : ℂ) * (conjMatrixF P x t).det -
        Complex.I * (borderedMatrix (conjMatrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let Δ (s : ℝ) : ℂ := (Complex.exp (-2 * (phiParam P 0 : ℂ)) - 1) * zetaEntry P 0 s t
  let Fhat (s : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i k : Fin m ↦ matrixF P s t i.succ k.succ
  have hFbar (s : ℝ) :
      conjMatrixF P s t =
        (matrixF P s t).updateRow 0 (fun k ↦ matrixF P s t 0 k + if k = 0 then Δ s else 0) := by
    ext j k
    by_cases hj : j = 0
    · subst hj
      by_cases hk : k = 0
      · subst hk; simp [conjMatrixF_def, matrixF_def, Δ]; ring
      · simp [conjMatrixF_def, matrixF_def, hk, Ne.symm hk]
    · have hphi : phiParam P j = 0 := by rw [phiParam_def]; simp [hj]
      simp [conjMatrixF_def, matrixF_def, hj, hphi]
  have hdet (s : ℝ) : (conjMatrixF P s t).det = tauF P s t + Δ s * (Fhat s).det := by
    rw [hFbar s, det_updateRow_zero_add_single, tauF_def]
  have hbord (s : ℝ) :
      (borderedMatrix (conjMatrixF P s t) (fun _ ↦ 1) (fun _ ↦ 1)).det =
        (borderedMatrix (matrixF P s t) (fun _ ↦ 1) (fun _ ↦ 1)).det +
          Δ s * (borderedMatrix (Fhat s) (fun _ ↦ 1) (fun _ ↦ 1)).det := by
    rw [hFbar s, det_borderedMatrix_updateRow_zero_add_single]
  have hFhat_deriv :
      HasDerivAt (fun s : ℝ ↦ (Fhat s).det)
        (-Complex.I * (∑ i : Fin m, ((P.p i.succ - P.q i.succ : ℝ) : ℂ)) * (Fhat x).det -
          Complex.I * (borderedMatrix (Fhat x) (fun _ ↦ 1) (fun _ ↦ 1)).det) x := by
    have hM (i k : Fin m) :
        HasDerivAt (fun s : ℝ ↦ Fhat s i k)
          (-Complex.I * ((P.p i.succ - P.q k.succ : ℝ) : ℂ) * Fhat x i k + Complex.I) x := by
      simpa [Fhat] using hasDerivAt_matrixF_x hP i.succ k.succ x t
    have hd := hasDerivAt_det hM
    convert hd using 1
    set D := Fhat x
    have hsum_row :
        (∑ i : Fin m, ((P.p i.succ : ℝ) : ℂ)) * D.det =
          ∑ i : Fin m, ∑ k : Fin m, ((P.p i.succ : ℝ) : ℂ) * D i k * D.adjugate k i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hl := sum_mul_adjugate_apply D i i
      simp only [↓reduceIte] at hl
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_col :
        (∑ k : Fin m, ((P.q k.succ : ℝ) : ℂ)) * D.det =
          ∑ i : Fin m, ∑ k : Fin m, ((P.q k.succ : ℝ) : ℂ) * D i k * D.adjugate k i := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hl := sum_adjugate_mul_apply D k k
      simp only [↓reduceIte] at hl
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hbord_exp := det_borderedMatrix D (fun _ : Fin m ↦ (1 : ℂ)) (fun _ : Fin m ↦ (1 : ℂ))
    have hsum_split :
        (∑ i : Fin m, ((P.p i.succ - P.q i.succ : ℝ) : ℂ)) =
          (∑ i : Fin m, ((P.p i.succ : ℝ) : ℂ)) - ∑ k : Fin m, ((P.q k.succ : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    rw [hsum_split, mul_sub, sub_mul, mul_assoc, mul_assoc, hsum_row, hsum_col, hbord_exp]
    simp only [mul_one, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hΔ_deriv :
      HasDerivAt Δ (-Complex.I * ((P.p 0 - P.q 0 : ℝ) : ℂ) * Δ x) x := by
    have h := (hasDerivAt_zetaEntry_x P 0 x t).const_mul (Complex.exp (-2 * (phiParam P 0 : ℂ)) - 1)
    convert h using 1
    dsimp [Δ]; ring
  have hmu_split :
      (muTotal P : ℂ) = ((P.p 0 - P.q 0 : ℝ) : ℂ) +
        ∑ i : Fin m, ((P.p i.succ - P.q i.succ : ℝ) : ℂ) := by
    rw [muTotal_def, Fin.sum_univ_succ]
    push_cast
    ring
  have hfn : (fun s : ℝ ↦ (conjMatrixF P s t).det) = fun s : ℝ ↦ tauF P s t + Δ s * (Fhat s).det :=
    funext hdet
  rw [hfn]
  have hcomb := (hasDerivAt_tauF_x hP x t).add (hΔ_deriv.mul hFhat_deriv)
  convert hcomb using 1
  rw [hdet x, hbord x, hmu_split]
  ring

private theorem hasDerivAt_star_tauF_x {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ star (tauF P s t))
      (Complex.exp (∑ j : Fin N, (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ))) *
        (-Complex.I * (borderedMatrix (conjMatrixF P x t) (fun _ ↦ 1) (fun _ ↦ 1)).det)) x := by
  let E (s : ℝ) : ℂ :=
    Complex.exp (∑ j : Fin N, (Complex.I * phaseTheta P j s t + (phiParam P j : ℂ)))
  have hstar_eq (s : ℝ) : star (tauF P s t) = E s * (conjMatrixF P s t).det := by
    rw [tauF_def, det_conjMatrixF_eq hP s t]
    dsimp [E]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  have hθ_deriv (j : Fin N) :
      HasDerivAt (fun s : ℝ ↦ Complex.I * phaseTheta P j s t + (phiParam P j : ℂ))
        (Complex.I * ((P.p j - P.q j : ℝ) : ℂ)) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - ((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ) -
        (P.x0 j : ℂ)) 1 x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).sub_const
        (((P.p j + P.q j : ℝ) : ℂ) * (t : ℂ))).sub_const (P.x0 j : ℂ)
    have h2 : HasDerivAt (fun s : ℝ ↦ phaseTheta P j s t) ((P.p j - P.q j : ℝ) : ℂ) x := by
      simpa [phaseTheta_def] using h1.const_mul ((P.p j - P.q j : ℝ) : ℂ)
    have h3 := (h2.const_mul Complex.I).add_const (phiParam P j : ℂ)
    simpa [mul_one] using h3
  have hE_deriv : HasDerivAt E (E x * (Complex.I * (muTotal P : ℂ))) x := by
    have hsum :
        HasDerivAt
          (fun s : ℝ ↦ ∑ j : Fin N, (Complex.I * phaseTheta P j s t + (phiParam P j : ℂ)))
          (∑ j : Fin N, Complex.I * ((P.p j - P.q j : ℝ) : ℂ)) x := by
      convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hθ_deriv j using 1
      ext s
      simp
    have hexp := hsum.cexp
    change HasDerivAt E (E x * ∑ j : Fin N, Complex.I * ((P.p j - P.q j : ℝ) : ℂ)) x at hexp
    convert hexp using 1
    rw [muTotal_def]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
  have hfn : (fun s : ℝ ↦ star (tauF P s t)) = fun s : ℝ ↦ E s * (conjMatrixF P s t).det :=
    funext hstar_eq
  rw [hfn]
  have hprod := hE_deriv.mul (hasDerivAt_conjMatrixF_det_x hP x t)
  convert hprod using 1
  ring

/-- Second Hirota bilinear equation `(2.7)` for the `N`-phase tau-functions `f = |F|` and
`g = g_0 |G|`: `{\rm i} D_x f^* \cdot f = -\mu f^* f - g^* g` holds identically on
`\mathbb{R}^2`. -/
theorem hirota_star_tauF_tauF_eq {N : ℕ} [NeZero N] {P : NPhaseParams N}
    (hP : IsAdmissibleNPhaseParams P) (x t : ℝ) :
    Complex.I *
        hirotaDx (star (tauF P x t)) (tauF P x t)
          (deriv (fun y : ℝ ↦ star (tauF P y t)) x) (deriv (fun y : ℝ ↦ tauF P y t) x) =
      -(muTotal P : ℂ) * star (tauF P x t) * tauF P x t - star (tauG P x t) * tauG P x t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let E : ℂ :=
    Complex.exp (∑ j : Fin (m + 1), (Complex.I * phaseTheta P j x t + (phiParam P j : ℂ)))
  have hstar_f : star (tauF P x t) = E * (conjMatrixF P x t).det := by
    rw [tauF_def, det_conjMatrixF_eq hP x t]
    dsimp [E]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  rw [hirotaDx_def, (hasDerivAt_star_tauF_x hP x t).deriv, (hasDerivAt_tauF_x hP x t).deriv,
    hstar_f, tauF_def]
  set F := matrixF P x t
  set Fbar := conjMatrixF P x t
  set Fhat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k : Fin m ↦ F i.succ k.succ
  set f₁ : Fin m → ℂ := fun k : Fin m ↦ F 0 k.succ
  set f₂ : Fin m → ℂ := fun i : Fin m ↦ F i.succ 0
  set Δ : ℂ := (Complex.exp (-2 * (phiParam P 0 : ℂ)) - 1) * zetaEntry P 0 x t
  have h214 :
      Complex.I *
          (E * (-Complex.I * (borderedMatrix Fbar (fun _ ↦ 1) (fun _ ↦ 1)).det) * F.det -
            E * Fbar.det *
              (-Complex.I * (muTotal P : ℂ) * F.det -
                Complex.I * (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det)) +
        (muTotal P : ℂ) * (E * Fbar.det) * F.det =
      E * ((borderedMatrix Fbar (fun _ ↦ 1) (fun _ ↦ 1)).det * F.det -
        (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det * Fbar.det) := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hFbar_eq : Fbar = F.updateRow 0 (fun k ↦ F 0 k + if k = 0 then Δ else 0) := by
    ext j k
    by_cases hj : j = 0
    · subst hj
      by_cases hk : k = 0
      · subst hk; simp [Fbar, F, conjMatrixF_def, matrixF_def, Δ]; ring
      · simp [Fbar, F, conjMatrixF_def, matrixF_def, hk, Ne.symm hk]
    · have hphi : phiParam P j = 0 := by rw [phiParam_def]; simp [hj]
      simp [Fbar, F, conjMatrixF_def, matrixF_def, hj, hphi]
  have hFbar_det : Fbar.det = F.det + Δ * Fhat.det := by
    rw [hFbar_eq, det_updateRow_zero_add_single]
  have hFbar_bord :
      (borderedMatrix Fbar (fun _ ↦ 1) (fun _ ↦ 1)).det =
        (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det +
          Δ * (borderedMatrix Fhat (fun _ ↦ 1) (fun _ ↦ 1)).det := by
    rw [hFbar_eq, det_borderedMatrix_updateRow_zero_add_single]
  have hF_exp : F.det = F 0 0 * Fhat.det + (borderedMatrix Fhat f₁ f₂).det := by
    rw [det_succ_split_zero F]
  have hG_exp : (matrixG P x t).det = Fhat.det + (borderedMatrix Fhat (fun _ ↦ 1) f₂).det := by
    rw [det_succ_split_zero (matrixG P x t)]
    have hg00 : matrixG P x t 0 0 = 1 := by simp [matrixG_def]
    have hg0 : (fun k : Fin m ↦ matrixG P x t 0 k.succ) = fun _ ↦ 1 := by ext k; simp [matrixG_def]
    have hgi0 : (fun i : Fin m ↦ matrixG P x t i.succ 0) = f₂ := by
      ext i; simp [matrixG_def, f₂, F]
    have hsub : (Matrix.of fun i k : Fin m ↦ matrixG P x t i.succ k.succ) = Fhat := by
      ext i k; simp [matrixG_def, Fhat, F]
    rw [hg00, hg0, hgi0, hsub, one_mul]
  have hFbord_exp :
      (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det =
        F 0 0 * (borderedMatrix Fhat (fun _ ↦ 1) (fun _ ↦ 1)).det -
          Fhat.det - (borderedMatrix Fhat f₁ (fun _ ↦ 1)).det -
          (borderedMatrix Fhat (fun _ ↦ 1) f₂).det +
          (doubleBorderedMatrix Fhat (fun _ ↦ 1) f₁ (fun _ ↦ 1) f₂).det := by
    rw [det_succ_split_zero (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1))]
    have h00 : (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) 0 0 = F 0 0 := by
      change (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) (Fin.castSucc 0) (Fin.castSucc 0) = F 0 0
      simp only [borderedMatrix_apply_castSucc_castSucc]
    have h0 :
        (fun k : Fin (m + 1) ↦ (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) 0 k.succ) =
          Fin.lastCases 1 f₁ := by
      ext k
      change (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) (Fin.castSucc 0) k.succ =
        Fin.lastCases 1 f₁ k
      refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
      · rw [Fin.succ_last]
        simp only [borderedMatrix_apply_castSucc_last, Fin.lastCases_last]
      · rw [← Fin.castSucc_succ]
        simp only [borderedMatrix_apply_castSucc_castSucc, Fin.lastCases_castSucc, f₁]
    have hi0 :
        (fun i : Fin (m + 1) ↦ (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) i.succ 0) =
          Fin.lastCases 1 f₂ := by
      ext i
      change (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) i.succ (Fin.castSucc 0) =
        Fin.lastCases 1 f₂ i
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · rw [Fin.succ_last]
        simp only [borderedMatrix_apply_last_castSucc, Fin.lastCases_last]
      · rw [← Fin.castSucc_succ]
        simp only [borderedMatrix_apply_castSucc_castSucc, Fin.lastCases_castSucc, f₂]
    have hsub :
        (Matrix.of fun i k : Fin (m + 1) ↦
          (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)) i.succ k.succ) =
          borderedMatrix Fhat (fun _ ↦ 1) (fun _ ↦ 1) := by
      ext i k
      simp only [Matrix.of_apply]
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
      · rw [Fin.succ_last]
        simp only [borderedMatrix_apply_last_last]
      · rw [Fin.succ_last, ← Fin.castSucc_succ]
        simp only [borderedMatrix_apply_last_castSucc]
      · rw [← Fin.castSucc_succ, Fin.succ_last]
        simp only [borderedMatrix_apply_castSucc_last]
      · rw [← Fin.castSucc_succ, ← Fin.castSucc_succ]
        simp only [borderedMatrix_apply_castSucc_castSucc, Matrix.of_apply, Fhat]
    rw [h00, h0, hi0, hsub, det_borderedMatrix_corner_one_one]
    ring
  have hjacobi :
      (doubleBorderedMatrix Fhat (fun _ ↦ 1) f₁ (fun _ ↦ 1) f₂).det * Fhat.det =
        (borderedMatrix Fhat (fun _ ↦ 1) (fun _ ↦ 1)).det * (borderedMatrix Fhat f₁ f₂).det -
          (borderedMatrix Fhat (fun _ ↦ 1) f₂).det * (borderedMatrix Fhat f₁ (fun _ ↦ 1)).det :=
    det_doubleBorderedMatrix_mul_det Fhat (fun _ ↦ 1) f₁ (fun _ ↦ 1) f₂
  have hQ12 :
      (borderedMatrix Fbar (fun _ ↦ 1) (fun _ ↦ 1)).det * F.det -
        (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det * Fbar.det =
      Δ * (Fhat.det + (borderedMatrix Fhat f₁ (fun _ ↦ 1)).det) * (matrixG P x t).det := by
    rw [hFbar_det, hFbar_bord, hF_exp, hFbord_exp, hG_exp]
    linear_combination -Δ * hjacobi
  have hC6 :
      Fhat.det + (borderedMatrix Fhat f₁ (fun _ ↦ 1)).det =
        (∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ))) * (conjMatrixG P x t).det := by
    have hneg : (borderedMatrix Fhat f₁ (fun _ ↦ 1)).det =
        -(borderedMatrix Fhat (-f₁) (fun _ ↦ 1)).det := by
      let M0 := borderedMatrix Fhat f₁ (fun _ ↦ 1)
      have hrow :
          borderedMatrix Fhat (-f₁) (fun _ ↦ 1) =
            M0.updateRow (Fin.last m) ((-1 : ℂ) • M0 (Fin.last m)) := by
        ext i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp [M0]
          · simp [M0, Pi.neg_apply]
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [M0]
      have hdet_upd := Matrix.det_updateRow_smul M0 (Fin.last m) (-1 : ℂ) (M0 (Fin.last m))
      rw [← hrow, Matrix.updateRow_eq_self] at hdet_upd
      dsimp [M0] at hdet_upd
      linear_combination hdet_upd
    rw [hneg, ← sub_eq_add_neg, det_add_outerProduct_one]
    let M_upd := Fhat + Matrix.of fun _ k : Fin m ↦ (-f₁) k
    have hscale :
        conjMatrixG P x t =
          Matrix.diagonal (fun j : Fin m ↦ ((P.p j.succ : ℂ))⁻¹) * M_upd *
            Matrix.diagonal (fun k : Fin m ↦ (P.q k.succ : ℂ)) := by
      ext j k
      have hj_ne : j.succ ≠ 0 := Fin.succ_ne_zero j
      have hk_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
      have hpj : (P.p j.succ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos hj_ne))
      have hqk : (P.q k.succ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos hk_ne))
      have hpqk : ((P.p j.succ - P.q k.succ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j.succ k.succ)
      have hp0 : (P.p 0 : ℂ) = 0 := by exact_mod_cast hP.p_zero
      change (if j = k then ((P.q j.succ : ℂ) / (P.p j.succ : ℂ)) * zetaEntry P j.succ x t else 0) +
          1 / ((P.p j.succ - P.q k.succ : ℝ) : ℂ) =
        (Matrix.diagonal (fun i : Fin m ↦ ((P.p i.succ : ℂ))⁻¹) * M_upd *
          Matrix.diagonal (fun l : Fin m ↦ (P.q l.succ : ℂ))) j k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [M_upd, Fhat, F, f₁, matrixF_def, Matrix.add_apply, Matrix.of_apply,
        Pi.neg_apply, hk_ne.symm, ↓reduceIte, zero_add]
      push_cast at hpqk ⊢
      rw [hp0]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        field_simp [hpj, hqk, hpqk]
        ring
      · have hjk' : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_injective _ h)
        simp only [hjk, hjk', ↓reduceIte]
        field_simp [hpj, hqk, hpqk]
        ring
    have hp_prod_ne : (∏ j : Fin m, (P.p j.succ : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.p_pos (Fin.succ_ne_zero j)))
    have hq_prod_ne : (∏ k : Fin m, (P.q k.succ : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hP.q_pos (Fin.succ_ne_zero k)))
    have hdet_scale :
        (conjMatrixG P x t).det =
          (∏ j : Fin m, ((P.p j.succ : ℂ))⁻¹) * M_upd.det *
            (∏ k : Fin m, (P.q k.succ : ℂ)) := by
      rw [hscale, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      rfl
    rw [hdet_scale, Finset.prod_div_distrib, Finset.prod_inv_distrib]
    dsimp [M_upd]
    field_simp [hp_prod_ne, hq_prod_ne]
  have hG_conj :
      (conjMatrixG P x t).det =
        Complex.exp (-Complex.I * (∑ j : Fin m, phaseTheta P j.succ x t) -
          (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ)) * star (matrixG P x t).det :=
    det_conjMatrixG_eq hP x t
  have hpref :
      E * Δ * (∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ))) *
        Complex.exp (-Complex.I * (∑ j : Fin m, phaseTheta P j.succ x t) -
          (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ)) =
      -(g0NormSq P : ℂ) := by
    have hq0_ne : (P.q 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hP.q_zero_neg)
    have hp0 : (P.p 0 : ℂ) = 0 := by exact_mod_cast hP.p_zero
    have hdelta0 :
        (deltaParam P 0 : ℂ) =
          (phiParam P 0 : ℂ) + (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ) := by
      rw [deltaParam_def]
      have herase : (Finset.univ.erase (0 : Fin (m + 1))) = Finset.univ.image Fin.succ := by
        ext i; refine Fin.cases ?_ (fun i₀ ↦ ?_) i <;> simp
      rw [herase, Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
      push_cast; ring
    have hzeta0 :
        zetaEntry P 0 x t =
          -(1 / (P.q 0 : ℂ)) *
            Complex.exp (-Complex.I * phaseTheta P 0 x t + (phiParam P 0 : ℂ) +
              (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ)) := by
      rw [zetaEntry_def]
      push_cast
      rw [hp0, hdelta0]
      field_simp [hq0_ne]
      ring
    have hphi0 : (phiParam P 0 : ℂ) = -((P.q 0 : ℂ) * (P.ρ : ℂ)) := by
      rw [phiParam_def]; simp
    have hphi_succ : ∑ j : Fin m, (phiParam P j.succ : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [phiParam_def]; simp
    have hE_split :
        E = Complex.exp (Complex.I * phaseTheta P 0 x t + (phiParam P 0 : ℂ) +
          Complex.I * ∑ j : Fin m, phaseTheta P j.succ x t) := by
      dsimp [E]
      rw [Fin.sum_univ_succ, Finset.sum_add_distrib, ← Finset.mul_sum, hphi_succ, add_zero]
    have hg0_eq :
        (g0NormSq P : ℂ) =
          (1 / (P.q 0 : ℂ)) * (1 - Complex.exp (-2 * ((P.q 0 : ℂ) * (P.ρ : ℂ)))) *
            ∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ)) := by
      rw [g0NormSq_def]
      have herase : (Finset.univ.erase (0 : Fin (m + 1))) = Finset.univ.image Fin.succ := by
        ext i; refine Fin.cases ?_ (fun i₀ ↦ ?_) i <;> simp
      rw [herase, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
      push_cast
      ring
    rw [hg0_eq, hE_split]
    dsimp [Δ]
    rw [hzeta0, hphi0]
    have hexp_cancel :
        Complex.exp (Complex.I * phaseTheta P 0 x t + -((P.q 0 : ℂ) * (P.ρ : ℂ)) +
          Complex.I * ∑ j : Fin m, phaseTheta P j.succ x t) *
        (Complex.exp (-Complex.I * phaseTheta P 0 x t + -((P.q 0 : ℂ) * (P.ρ : ℂ)) +
          (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ)) *
        Complex.exp (-Complex.I * (∑ j : Fin m, phaseTheta P j.succ x t) -
          (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ))) =
        Complex.exp (-2 * ((P.q 0 : ℂ) * (P.ρ : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hexp_one :
        Complex.exp (-2 * ((P.q 0 : ℂ) * (P.ρ : ℂ))) *
          Complex.exp (2 * ((P.q 0 : ℂ) * (P.ρ : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc
      Complex.exp (Complex.I * phaseTheta P 0 x t + -((P.q 0 : ℂ) * (P.ρ : ℂ)) +
          Complex.I * ∑ j : Fin m, phaseTheta P j.succ x t) *
        ((Complex.exp (-2 * -((P.q 0 : ℂ) * (P.ρ : ℂ))) - 1) *
          (-(1 / (P.q 0 : ℂ)) *
            Complex.exp (-Complex.I * phaseTheta P 0 x t + -((P.q 0 : ℂ) * (P.ρ : ℂ)) +
              (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ)))) *
        (∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ))) *
        Complex.exp (-Complex.I * (∑ j : Fin m, phaseTheta P j.succ x t) -
          (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ))
        = -(1 / (P.q 0 : ℂ)) * (Complex.exp (2 * ((P.q 0 : ℂ) * (P.ρ : ℂ))) - 1) *
            (Complex.exp (Complex.I * phaseTheta P 0 x t + -((P.q 0 : ℂ) * (P.ρ : ℂ)) +
              Complex.I * ∑ j : Fin m, phaseTheta P j.succ x t) *
            (Complex.exp (-Complex.I * phaseTheta P 0 x t + -((P.q 0 : ℂ) * (P.ρ : ℂ)) +
              (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ)) *
            Complex.exp (-Complex.I * (∑ j : Fin m, phaseTheta P j.succ x t) -
              (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ)))) *
            ∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ)) := by ring
      _ = -(1 / (P.q 0 : ℂ)) * (Complex.exp (2 * ((P.q 0 : ℂ) * (P.ρ : ℂ))) - 1) *
            Complex.exp (-2 * ((P.q 0 : ℂ) * (P.ρ : ℂ))) *
            ∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ)) := by rw [hexp_cancel]
      _ = -((1 / (P.q 0 : ℂ)) * (1 - Complex.exp (-2 * ((P.q 0 : ℂ) * (P.ρ : ℂ)))) *
            ∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ))) := by
            linear_combination
              -(1 / (P.q 0 : ℂ)) * (∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ))) *
                hexp_one
  have hG_term :
      star (tauG P x t) * tauG P x t =
        (g0NormSq P : ℂ) * star (matrixG P x t).det * (matrixG P x t).det := by
    rw [tauG_def, star_mul, ← normSq_g0Coeff hP, ← Complex.mul_conj]
    simp only [← Complex.star_def]
    ring
  have htot :
      Complex.I *
          (E * (-Complex.I * (borderedMatrix Fbar (fun _ ↦ 1) (fun _ ↦ 1)).det) * F.det -
            E * Fbar.det *
              (-Complex.I * (muTotal P : ℂ) * F.det -
                Complex.I * (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det)) +
        (muTotal P : ℂ) * (E * Fbar.det) * F.det + star (tauG P x t) * tauG P x t = 0 := by
    calc
      Complex.I *
          (E * (-Complex.I * (borderedMatrix Fbar (fun _ ↦ 1) (fun _ ↦ 1)).det) * F.det -
            E * Fbar.det *
              (-Complex.I * (muTotal P : ℂ) * F.det -
                Complex.I * (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det)) +
        (muTotal P : ℂ) * (E * Fbar.det) * F.det + star (tauG P x t) * tauG P x t
        = E * ((borderedMatrix Fbar (fun _ ↦ 1) (fun _ ↦ 1)).det * F.det -
            (borderedMatrix F (fun _ ↦ 1) (fun _ ↦ 1)).det * Fbar.det) +
            star (tauG P x t) * tauG P x t := by rw [h214]
      _ = (E * Δ * (∏ j : Fin m, ((P.p j.succ : ℂ) / (P.q j.succ : ℂ))) *
            Complex.exp (-Complex.I * (∑ j : Fin m, phaseTheta P j.succ x t) -
              (1 / 2 : ℂ) * ∑ k : Fin m, (phaseShiftA P 0 k.succ : ℂ))) *
            star (matrixG P x t).det * (matrixG P x t).det +
            (g0NormSq P : ℂ) * star (matrixG P x t).det * (matrixG P x t).det := by
            rw [hQ12, hC6, hG_conj, hG_term]; ring
      _ = 0 := by rw [hpref]; ring
  linear_combination htot

end

end

end Papers.arxiv_2302_05108
