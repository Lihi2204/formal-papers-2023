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

public import Papers.arxiv_2302_05108.DeterminantIdentities
public import Papers.arxiv_2302_05108.Integrability
public import Papers.arxiv_2302_05108.TauFunctions
public import Papers.arxiv_2302_05108.Multiphase
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rational `N`-Soliton Long-Wave Limit and Nondegeneracy (Section 4.2)

Formalizes the rational `N`-soliton parameters `(4.7d)`, determinantal tau functions
`\tilde F`, `\tilde G`, `\tilde f`, `\tilde g`, `u = \tilde g / \tilde f` `(4.7a)`–`(4.7c)`,
upper-half-plane nondegeneracy `\tilde f(z, t) \ne 0` (`{\rm Im}\,z \ge 0`), and the
long-wave limit from `N`-phase solutions (`tendsto_longWave_nPhaseSol`, `(4.7)`) of
Matsuno (`arXiv:2302.05108v1`).

## Main declarations

- `Papers.arxiv_2302_05108.SolitonParams`, `IsAdmissibleSolitonParams`: `N`-soliton parameter
  configuration and velocity ordering `(4.7d)`.
- `Papers.arxiv_2302_05108.solitonMatrixF`, `solitonMatrixG`, `solitonG0`, `solitonTauF`,
  `solitonTauG`, `nSolitonSol`: rational `N`-soliton determinantal solution `(4.7a)`–`(4.7c)`.
- `Papers.arxiv_2302_05108.solitonTauF_ne_zero_of_im_nonneg`, `solitonTauF_ne_zero`:
  nondegeneracy of `\tilde f(z, t)` in `{\rm Im}\,z \ge 0`.
- `Papers.arxiv_2302_05108.longWaveNPhaseParams`, `tendsto_longWave_nPhaseSol`: long-wave
  limit `(4.7)` from `N`-phase solutions.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Section 4.2 (`(4.7a)`–`(4.7d)`, Proposition 4.2 long-wave limit and nondegeneracy).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Polynomial MeasureTheory intervalIntegral Filter Topology

public section

noncomputable section

/-! ### Section 4.2: `N`-soliton parameters and determinantal formulas `(4.7a)`–`(4.7d)` -/

/-- Parameter data `(v_j, x_{j0}, ρ, χ)` for a rational `N`-soliton solution `(4.7)`. -/
structure SolitonParams (N : ℕ) where
  /-- Soliton velocities `v_j` (`v_0 = 0` in 0-based indexing). -/
  v : Fin N → ℝ
  /-- Spatial position offsets `x_{j0}`. -/
  x0 : Fin N → ℝ
  /-- Positive amplitude/width parameter `ρ > 0`. -/
  ρ : ℝ
  /-- Overall phase angle `χ`. -/
  χ : ℝ

/-- Admissibility conditions `(4.7d)` for `N`-soliton parameters:
`ρ > 0`, `v_1 = 0`, `v_j > 0` for `j ≥ 2`, and strictly increasing velocities
`v_1 < v_2 < ... < v_N`. -/
def IsAdmissibleSolitonParams {N : ℕ} [NeZero N] (S : SolitonParams N) : Prop :=
  0 < S.ρ ∧
  S.v 0 = 0 ∧
  (∀ j : Fin N, j ≠ 0 → 0 < S.v j) ∧
  StrictMono S.v

theorem isAdmissibleSolitonParams_iff {N : ℕ} [NeZero N] (S : SolitonParams N) :
    IsAdmissibleSolitonParams S ↔
      0 < S.ρ ∧
      S.v 0 = 0 ∧
      (∀ j : Fin N, j ≠ 0 → 0 < S.v j) ∧
      StrictMono S.v :=
  Iff.rfl

theorem IsAdmissibleSolitonParams.rho_pos {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) : 0 < S.ρ := hS.1

theorem IsAdmissibleSolitonParams.v_zero {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) : S.v 0 = 0 := hS.2.1

theorem IsAdmissibleSolitonParams.v_pos {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {j : Fin N} (hj : j ≠ 0) : 0 < S.v j := hS.2.2.1 j hj

theorem IsAdmissibleSolitonParams.v_strictMono {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) : StrictMono S.v := hS.2.2.2

theorem IsAdmissibleSolitonParams.v_injective {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) : Function.Injective S.v := hS.v_strictMono.injective

theorem IsAdmissibleSolitonParams.v_sub_v_ne_zero {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {j k : Fin N} (hjk : j ≠ k) : S.v j - S.v k ≠ 0 :=
  sub_ne_zero.mpr (hS.v_injective.ne hjk)

/-- Traveling-wave coordinate `\xi_j(x, t) = x - v_j t - x_{j0}` `(4.7d)`. -/
def solitonXi {N : ℕ} (S : SolitonParams N) (j : Fin N) (x t : ℂ) : ℂ :=
  x - (S.v j : ℂ) * t - (S.x0 j : ℂ)

theorem solitonXi_def {N : ℕ} (S : SolitonParams N) (j : Fin N) (x t : ℂ) :
    solitonXi S j x t = x - (S.v j : ℂ) * t - (S.x0 j : ℂ) := by
  unfold solitonXi; rfl

@[simp]
theorem solitonXi_apply {N : ℕ} (S : SolitonParams N) (j : Fin N) (x t : ℂ) :
    solitonXi S j x t = x - (S.v j : ℂ) * t - (S.x0 j : ℂ) := by
  unfold solitonXi; rfl

/-- `N`-soliton denominator matrix `\tilde F` `(4.7b)` with entries
`\tilde f_{jk} = (\xi_j + {\rm i}\rho \delta_{j1})\delta_{jk} -
(2{\rm i}/(v_j - v_k))(1 - \delta_{jk})`. -/
def solitonMatrixF {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    if j = k then
      solitonXi S j x t + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)
    else
      -(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)

theorem solitonMatrixF_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    solitonMatrixF S x t =
      Matrix.of fun j k ↦
        if j = k then
          solitonXi S j x t + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)
        else
          -(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ) := by
  unfold solitonMatrixF; rfl

@[simp]
theorem solitonMatrixF_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) (j k : Fin N) :
    solitonMatrixF S x t j k =
      if j = k then
        solitonXi S j x t + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)
      else
        -(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ) := by
  unfold solitonMatrixF; rfl

/-- `N`-soliton numerator matrix `\tilde G` `(4.7c)` obtained by replacing row `0` of `\tilde F`
by `(1, \dots, 1)`. -/
def solitonMatrixG {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (solitonMatrixF S x t).updateRow 0 (fun _ ↦ 1)

theorem solitonMatrixG_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    solitonMatrixG S x t = (solitonMatrixF S x t).updateRow 0 (fun _ ↦ 1) := by
  unfold solitonMatrixG; rfl

@[simp]
theorem solitonMatrixG_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) (j k : Fin N) :
    solitonMatrixG S x t j k = if j = 0 then 1 else solitonMatrixF S x t j k := by
  rw [solitonMatrixG_def, Matrix.updateRow_apply]

/-- `N`-soliton amplitude prefactor
`\tilde g_0 = -{\rm i}\sqrt{2\rho}\,e^{{\rm i}\chi}` `(4.7d)`. -/
def solitonG0 {N : ℕ} (S : SolitonParams N) : ℂ :=
  -Complex.I * (Real.sqrt (2 * S.ρ) : ℂ) * Complex.exp (Complex.I * (S.χ : ℂ))

theorem solitonG0_def {N : ℕ} (S : SolitonParams N) :
    solitonG0 S =
      -Complex.I * (Real.sqrt (2 * S.ρ) : ℂ) * Complex.exp (Complex.I * (S.χ : ℂ)) := by
  unfold solitonG0; rfl

@[simp]
theorem solitonG0_apply {N : ℕ} (S : SolitonParams N) :
    solitonG0 S =
      -Complex.I * (Real.sqrt (2 * S.ρ) : ℂ) * Complex.exp (Complex.I * (S.χ : ℂ)) := by
  unfold solitonG0; rfl

/-- Denominator soliton tau-function `\tilde f(x, t) = \det \tilde F(x, t)` `(4.7a)`. -/
def solitonTauF {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) : ℂ :=
  (solitonMatrixF S x t).det

theorem solitonTauF_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    solitonTauF S x t = (solitonMatrixF S x t).det := by
  unfold solitonTauF; rfl

@[simp]
theorem solitonTauF_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    solitonTauF S x t = (solitonMatrixF S x t).det := by
  unfold solitonTauF; rfl

/-- Numerator soliton tau-function `\tilde g(x, t) = \tilde g_0 \det \tilde G(x, t)` `(4.7a)`. -/
def solitonTauG {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) : ℂ :=
  solitonG0 S * (solitonMatrixG S x t).det

theorem solitonTauG_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    solitonTauG S x t = solitonG0 S * (solitonMatrixG S x t).det := by
  unfold solitonTauG; rfl

@[simp]
theorem solitonTauG_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    solitonTauG S x t = solitonG0 S * (solitonMatrixG S x t).det := by
  unfold solitonTauG; rfl

/-- Rational `N`-soliton solution `u(x, t) = \tilde g(x, t) / \tilde f(x, t)` `(4.7a)`. -/
def nSolitonSol {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) : ℂ :=
  solitonTauG S x t / solitonTauF S x t

theorem nSolitonSol_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    nSolitonSol S x t = solitonTauG S x t / solitonTauF S x t := by
  unfold nSolitonSol; rfl

@[simp]
theorem nSolitonSol_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℂ) :
    nSolitonSol S x t = solitonTauG S x t / solitonTauF S x t := by
  unfold nSolitonSol; rfl

/-! ### Nondegeneracy of `\tilde F(z, t)` in `{\rm Im}\,z \ge 0` (Proposition 4.2) -/

private lemma im_cauchy_quadratic_form {N : ℕ} (v : Fin N → ℝ) (d u : Fin N → ℂ) :
    (∑ j : Fin N, star (u j) *
      (d j * u j - 2 * Complex.I * ∑ k ∈ Finset.univ.erase j, u k / ((v j - v k : ℝ) : ℂ))).im =
      ∑ j : Fin N, (d j).im * Complex.normSq (u j) := by
  let Q : ℂ := ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
    star (u j) * u k / ((v j - v k : ℝ) : ℂ)
  have hstar : star Q = -Q := by
    dsimp only [Q]
    simp only [map_sum, map_div₀, map_mul, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    rw [← Finset.sum_neg_distrib]
    have hswap :
        (∑ x : Fin N, ∑ x_1 ∈ Finset.univ.erase x,
          u x * (starRingEnd ℂ) (u x_1) / ((v x - v x_1 : ℝ) : ℂ)) =
        ∑ x_1 : Fin N, ∑ x ∈ Finset.univ.erase x_1,
          u x * (starRingEnd ℂ) (u x_1) / ((v x - v x_1 : ℝ) : ℂ) := by
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hv : ((v k - v j : ℝ) : ℂ) = -((v j - v k : ℝ) : ℂ) := by push_cast; ring
    rw [hv, div_neg]
    ring
  have hQ_re : Q.re = 0 := by
    have h1 := congr_arg Complex.re hstar
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h1
    linarith
  have hsplit :
      (∑ j : Fin N, star (u j) *
        (d j * u j - 2 * Complex.I * ∑ k ∈ Finset.univ.erase j, u k / ((v j - v k : ℝ) : ℂ))) =
      (∑ j : Fin N, d j * (Complex.normSq (u j) : ℂ)) - 2 * (Complex.I * Q) := by
    dsimp only [Q]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
    · have hnr : star (u j) * u j = (Complex.normSq (u j) : ℂ) := by
        rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
      rw [← hnr]; ring
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  simp [Complex.sub_im, Complex.mul_im, hQ_re, Complex.im_sum]

/-- Nondegeneracy of the `N`-soliton matrix `\tilde F(z, t)` in the closed upper half-plane
`{\rm Im}\,z \ge 0` for all `t \in \mathbb{R}`. -/
theorem solitonTauF_ne_zero_of_im_nonneg {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    solitonTauF S z t ≠ 0 := by
  rw [solitonTauF_def]
  intro hdet0
  obtain ⟨r, hr_ne, hr_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hrow (j : Fin N) :
      (solitonXi S j z t + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)) * r j -
        2 * Complex.I * ∑ k ∈ Finset.univ.erase j, r k / ((S.v j - S.v k : ℝ) : ℂ) = 0 := by
    have h0 := congr_fun hr_mul j
    simp only [Matrix.mulVec, dotProduct, solitonMatrixF_apply, Pi.zero_apply] at h0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h0
    simp only [↓reduceIte] at h0
    have hrest :
        (∑ x ∈ Finset.univ.erase j,
          (if j = x then solitonXi S j z t + if j = 0 then Complex.I * (S.ρ : ℂ) else 0
            else -(2 * Complex.I) / ((S.v j - S.v x : ℝ) : ℂ)) * r x) =
        -(2 * Complex.I * ∑ k ∈ Finset.univ.erase j, r k / ((S.v j - S.v k : ℝ) : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp only [hjk, ↓reduceIte]
      ring
    rw [hrest] at h0
    linear_combination h0
  have hsum_im :
      ∑ j : Fin N, (z.im + (if j = 0 then S.ρ else 0)) * Complex.normSq (r j) = 0 := by
    have htot :
        (∑ j : Fin N, star (r j) *
          ((solitonXi S j z t + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)) * r j -
            2 * Complex.I *
              ∑ k ∈ Finset.univ.erase j, r k / ((S.v j - S.v k : ℝ) : ℂ))).im = 0 := by
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [hrow j, mul_zero], Complex.zero_im]
    rw [im_cauchy_quadratic_form] at htot
    convert htot using 2 with j _
    by_cases hj : j = 0
    · subst hj
      simp [solitonXi_apply, Complex.sub_im, Complex.mul_im]
    · simp [hj, solitonXi_apply, Complex.sub_im, Complex.mul_im]
  have hr0 : r 0 = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      refine mul_nonneg ?_ (Complex.normSq_nonneg _)
      by_cases hj : j = 0 <;> simp [hj] <;> linarith [hS.rho_pos]).mp hsum_im 0 (Finset.mem_univ 0)
    simp only [↓reduceIte] at h0
    have hpos : 0 < z.im + S.ρ := by linarith [hS.rho_pos]
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hpos))
  by_cases hzim : 0 < z.im
  · apply hr_ne
    ext j
    by_cases hj : j = 0
    · subst hj; exact hr0
    · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        refine mul_nonneg ?_ (Complex.normSq_nonneg _)
        by_cases hi : i = 0 <;> simp [hi] <;> linarith [hS.rho_pos]).mp
          hsum_im j (Finset.mem_univ j)
      simp only [hj, ↓reduceIte, add_zero] at hj0
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left (ne_of_gt hzim))
  · have hsum_v : ∑ k ∈ Finset.univ.erase (0 : Fin N), r k / (S.v k : ℂ) = 0 := by
      have h0 := hrow 0
      rw [hr0, mul_zero, zero_sub, neg_eq_zero] at h0
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      have hsum0 := (mul_eq_zero.mp h0).resolve_left h2i
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
      convert hsum0 using 2 with k _
      have hv0 : ((S.v 0 - S.v k : ℝ) : ℂ) = -(S.v k : ℂ) := by
        rw [hS.v_zero]; push_cast; ring
      rw [hv0, div_neg]
    let rTilde : Fin N → ℂ := fun j ↦ if j = 0 then 0 else r j / (S.v j : ℂ)
    have hsum_rTilde : ∑ k : Fin N, rTilde k = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
      simp only [rTilde, ↓reduceIte, zero_add]
      convert hsum_v using 2 with k hk
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      simp [hk0]
    have hrow_tilde (j : Fin N) (hj : j ≠ 0) :
        (solitonXi S j z t - 2 * Complex.I / (S.v j : ℂ)) * rTilde j -
          2 * Complex.I * ∑ k ∈ Finset.univ.erase j, rTilde k / ((S.v j - S.v k : ℝ) : ℂ) = 0 := by
      have hvj : (S.v j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hS.v_pos hj))
      have hsplit_sum :
          (∑ k ∈ Finset.univ.erase j, r k / ((S.v j - S.v k : ℝ) : ℂ)) =
            (S.v j : ℂ) * ∑ k ∈ Finset.univ.erase j, rTilde k / ((S.v j - S.v k : ℝ) : ℂ) +
              rTilde j := by
        have hterm (k : Fin N) (hk : k ∈ Finset.univ.erase j) :
            r k / ((S.v j - S.v k : ℝ) : ℂ) =
              (S.v j : ℂ) * (rTilde k / ((S.v j - S.v k : ℝ) : ℂ)) - rTilde k := by
          by_cases hk0 : k = 0
          · subst hk0; simp [rTilde, hr0]
          · have hvk : (S.v k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hS.v_pos hk0))
            have hvjk : ((S.v j - S.v k : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero (Finset.ne_of_mem_erase hk).symm)
            simp only [rTilde, hk0, ↓reduceIte]
            push_cast at hvjk ⊢
            field_simp [hvk, hvjk]
            ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have herase_sum : ∑ k ∈ Finset.univ.erase j, rTilde k = -rTilde j := by
          have h := hsum_rTilde
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h
          linear_combination h
        rw [herase_sum]
        ring
      have h1 := hrow j
      simp only [hj, ↓reduceIte, add_zero] at h1
      rw [hsplit_sum] at h1
      have hrj_eq : r j = (S.v j : ℂ) * rTilde j := by
        simp only [rTilde, hj, ↓reduceIte]
        field_simp [hvj]
      rw [hrj_eq] at h1
      field_simp [hvj]
      linear_combination h1
    have hsum_tilde_im :
        ∑ j ∈ Finset.univ.erase (0 : Fin N),
          (2 / S.v j) * Complex.normSq (rTilde j) = 0 := by
      have htot :
          (∑ j : Fin N, star (rTilde j) *
            ((solitonXi S j z t - 2 * Complex.I / (S.v j : ℂ)) * rTilde j -
              2 * Complex.I *
                ∑ k ∈ Finset.univ.erase j, rTilde k / ((S.v j - S.v k : ℝ) : ℂ))).im = 0 := by
        have hzero :
            ∑ j : Fin N, star (rTilde j) *
              ((solitonXi S j z t - 2 * Complex.I / (S.v j : ℂ)) * rTilde j -
                2 * Complex.I *
                  ∑ k ∈ Finset.univ.erase j, rTilde k / ((S.v j - S.v k : ℝ) : ℂ)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : j = 0
          · subst hj; simp [rTilde]
          · rw [hrow_tilde j hj, mul_zero]
        rw [hzero, Complex.zero_im]
      rw [im_cauchy_quadratic_form] at htot
      have hzim0 : z.im = 0 := le_antisymm (not_lt.mp hzim) hz
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))] at htot
      simp only [rTilde, ↓reduceIte, Complex.normSq_zero, mul_zero, zero_add] at htot
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun k hk ↦ ?_) htot
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hdiv_im : (2 * Complex.I / (S.v k : ℂ)).im = 2 / S.v k := by
        have h : (2 * Complex.I / (S.v k : ℂ)) = ((2 / S.v k : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h]; simp
      simp [rTilde, solitonXi_apply, Complex.sub_im, Complex.mul_im, hzim0, hdiv_im]
    apply hr_ne
    ext j
    by_cases hj : j = 0
    · subst hj; exact hr0
    · have hj_mem : j ∈ Finset.univ.erase (0 : Fin N) :=
        Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        mul_nonneg (div_nonneg zero_le_two (le_of_lt (hS.v_pos (Finset.ne_of_mem_erase hi))))
          (Complex.normSq_nonneg _)).mp hsum_tilde_im j hj_mem
      have hpos : 0 < 2 / S.v j := div_pos zero_lt_two (hS.v_pos hj)
      have hrt0 : rTilde j = 0 :=
        Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left (ne_of_gt hpos))
      have hvj : (S.v j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hS.v_pos hj))
      simp only [rTilde, hj, ↓reduceIte, div_eq_zero_iff, hvj, or_false] at hrt0
      exact hrt0

/-- Nondegeneracy on the real axis: `\tilde f(x, t) = \det \tilde F(x, t) \ne 0` for all
`x, t \in \mathbb{R}` under `IsAdmissibleSolitonParams S`. -/
theorem solitonTauF_ne_zero {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    solitonTauF S x t ≠ 0 :=
  solitonTauF_ne_zero_of_im_nonneg hS (by simp) t

/-! ### Long-wave limit reduction from `N`-phase solution `(4.7)` (Proposition 4.2) -/

/-- `N`-phase parameter family `P(\varepsilon)` approaching the `N`-soliton configuration `S`
in the long-wave limit `k_j = \varepsilon \kappa_j \to 0^+` with spatial phase shift
`x_{j0} \mapsto x_{j0} + \pi / k_j` `(4.7)`. -/
@[expose] def longWaveNPhaseParams {N : ℕ} [NeZero N] (S : SolitonParams N) (κ : Fin N → ℝ)
    (ε : ℝ) : NPhaseParams N where
  p j := if j = 0 then 0 else (S.v j + ε * κ j) / 2
  q j := if j = 0 then -ε * κ 0 else (S.v j - ε * κ j) / 2
  ρ := S.ρ
  x0 j := S.x0 j + Real.pi / (ε * κ j)
  χ := S.χ

private lemma longWave_p_sub_q {N : ℕ} [NeZero N] (S : SolitonParams N) (κ : Fin N → ℝ)
    (ε : ℝ) (j : Fin N) :
    (longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).q j = ε * κ j := by
  dsimp only [longWaveNPhaseParams]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]; ring

private lemma longWave_p_add_q {N : ℕ} [NeZero N] (S : SolitonParams N) (κ : Fin N → ℝ)
    (ε : ℝ) (j : Fin N) :
    (longWaveNPhaseParams S κ ε).p j + (longWaveNPhaseParams S κ ε).q j =
      if j = 0 then -ε * κ 0 else S.v j := by
  dsimp only [longWaveNPhaseParams]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]; ring

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℝ → α} {a : ι → α} {l : Filter ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_mul_const_nhdsGT (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * c) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ ↦ ε * c) (𝓝 0) (𝓝 (0 * c)) :=
    (continuous_id.tendsto (0 : ℝ)).mul_const c
  rw [zero_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma continuousAt_of_tendsto_nhdsNE {β α : Type*}
    [TopologicalSpace β] [TopologicalSpace α]
    {g : β → α} {x : β} (h : Tendsto g (𝓝[≠] x) (𝓝 (g x))) :
    ContinuousAt g x :=
  continuousWithinAt_compl_self.mp h

private lemma continuousAt_realLogSlope :
    ContinuousAt (fun t : ℝ ↦ if t = 0 then (1 : ℝ) else Real.log (1 + t) / t) 0 := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num : (1 + (0 : ℝ)) ≠ 0)
    simpa using h1
  refine continuousAt_of_tendsto_nhdsNE ?_
  simp only [↓reduceIte]
  refine hlog.tendsto_slope_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp [ht, div_eq_inv_mul]

private lemma continuousAt_cexpSlope :
    ContinuousAt (fun z : ℂ ↦ if z = 0 then (1 : ℂ) else (Complex.exp z - 1) / z) 0 := by
  have hexp : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  refine continuousAt_of_tendsto_nhdsNE ?_
  simp only [↓reduceIte]
  refine hexp.tendsto_slope_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp [hz, div_eq_inv_mul]

/-- For admissible `N`-soliton parameters `S` and positive scaling rates `\kappa_j > 0`, the
long-wave `N`-phase parameters `longWaveNPhaseParams S \kappa \varepsilon` satisfy `(2.4)` for
all sufficiently small `\varepsilon > 0`. -/
theorem longWaveNPhaseParams_isAdmissible {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsAdmissibleNPhaseParams (longWaveNPhaseParams S κ ε) := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ j : Fin N, j ≠ 0 → 0 < (longWaveNPhaseParams S κ ε).q j ∧
        (longWaveNPhaseParams S κ ε).q j < (longWaveNPhaseParams S κ ε).p j := by
    rw [eventually_all]
    intro j
    by_cases hj : j = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * κ j < S.v j :=
        (tendsto_mul_const_nhdsGT (κ j)).eventually (gt_mem_nhds (hS.v_pos hj))
      filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hεv _
      dsimp only [longWaveNPhaseParams]
      simp only [hj, ↓reduceIte]
      have hκj : 0 < κ j := hκ j
      have hε' : 0 < ε := hε
      constructor <;> nlinarith
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ j k : Fin N, j ≠ 0 → j < k →
        (longWaveNPhaseParams S κ ε).p j < (longWaveNPhaseParams S κ ε).q k := by
    rw [eventually_all]; intro j
    rw [eventually_all]; intro k
    by_cases hjk : j ≠ 0 ∧ j < k
    · rcases hjk with ⟨hj, hlt⟩
      have hv : 0 < S.v k - S.v j := sub_pos.mpr (hS.v_strictMono hlt)
      have hlt' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (κ j + κ k) < S.v k - S.v j :=
        (tendsto_mul_const_nhdsGT (κ j + κ k)).eventually (gt_mem_nhds hv)
      filter_upwards [hlt'] with ε hε _ _
      dsimp only [longWaveNPhaseParams]
      have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hlt)
      simp only [hj, hk0, ↓reduceIte]
      linarith
    · exact Eventually.of_forall fun _ hj hlt ↦ absurd ⟨hj, hlt⟩ hjk
  filter_upwards [self_mem_nhdsWithin, h1, h2] with ε hε h1' h2'
  rw [IsAdmissibleNPhaseParams_def]
  refine ⟨?_, ?_, hS.rho_pos, h1', h2'⟩
  · dsimp [longWaveNPhaseParams]
  · dsimp [longWaveNPhaseParams]
    have hκ0 : 0 < κ 0 := hκ 0
    have hε' : 0 < ε := hε
    nlinarith

private lemma tendsto_longWave_diff_helper {N : ℕ} {S : SolitonParams N}
    (a b : ℝ) (j l : Fin N)
    (f : ℝ → ℝ) (hf : ∀ ε, f ε = (S.v j - S.v l) / 2 + ε * a + ε * b) :
    Tendsto f (𝓝[>] 0) (𝓝 ((S.v j - S.v l) / 2)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (S.v j - S.v l) / 2 + ε * a + ε * b)
      (𝓝[>] 0) (𝓝 ((S.v j - S.v l) / 2)) := by
    simpa using (tendsto_const_nhds.add (tendsto_mul_const_nhdsGT a)).add
      (tendsto_mul_const_nhdsGT b)
  exact h1.congr fun ε ↦ (hf ε).symm

private lemma tendsto_longWave_p_sub_q {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (κ : Fin N → ℝ) (j l : Fin N) :
    Tendsto (fun ε : ℝ ↦ (longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).q l)
      (𝓝[>] 0) (𝓝 ((S.v j - S.v l) / 2)) := by
  refine tendsto_longWave_diff_helper
    (if j = 0 then 0 else κ j / 2) (if l = 0 then κ 0 else κ l / 2) j l _ fun ε ↦ ?_
  dsimp only [longWaveNPhaseParams]
  by_cases hj : j = 0 <;> by_cases hl : l = 0 <;> simp [hj, hl, hS.v_zero] <;> ring

private lemma tendsto_longWave_q_sub_p {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (κ : Fin N → ℝ) (j l : Fin N) :
    Tendsto (fun ε : ℝ ↦ (longWaveNPhaseParams S κ ε).q j - (longWaveNPhaseParams S κ ε).p l)
      (𝓝[>] 0) (𝓝 ((S.v j - S.v l) / 2)) := by
  refine tendsto_longWave_diff_helper
    (if j = 0 then -κ 0 else -κ j / 2) (if l = 0 then 0 else -κ l / 2) j l _ fun ε ↦ ?_
  dsimp only [longWaveNPhaseParams]
  by_cases hj : j = 0 <;> by_cases hl : l = 0 <;> simp [hj, hl, hS.v_zero] <;> ring

/-- In the long-wave limit `\varepsilon \to 0^+`, `e^{A_{jl}(\varepsilon)} \to 1` for
`j \ne l` `(4.7)`. -/
theorem tendsto_longWave_phaseShiftExp {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (κ : Fin N → ℝ) {j l : Fin N} (hjl : j ≠ l) :
    Tendsto (fun ε : ℝ ↦ phaseShiftExp (longWaveNPhaseParams S κ ε) j l)
      (𝓝[>] 0) (𝓝 1) := by
  have hp_sub_p :
      Tendsto (fun ε : ℝ ↦ (longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).p l)
        (𝓝[>] 0) (𝓝 ((S.v j - S.v l) / 2)) := by
    refine tendsto_longWave_diff_helper
      (if j = 0 then 0 else κ j / 2) (if l = 0 then 0 else -κ l / 2) j l _ fun ε ↦ ?_
    dsimp only [longWaveNPhaseParams]
    by_cases hj : j = 0 <;> by_cases hl : l = 0 <;> simp [hj, hl, hS.v_zero] <;> ring
  have hq_sub_q :
      Tendsto (fun ε : ℝ ↦ (longWaveNPhaseParams S κ ε).q j - (longWaveNPhaseParams S κ ε).q l)
        (𝓝[>] 0) (𝓝 ((S.v j - S.v l) / 2)) := by
    refine tendsto_longWave_diff_helper
      (if j = 0 then -κ 0 else -κ j / 2) (if l = 0 then κ 0 else κ l / 2) j l _ fun ε ↦ ?_
    dsimp only [longWaveNPhaseParams]
    by_cases hj : j = 0 <;> by_cases hl : l = 0 <;> simp [hj, hl, hS.v_zero] <;> ring
  have hp_sub_q := tendsto_longWave_p_sub_q hS κ j l
  have hq_sub_p := tendsto_longWave_q_sub_p hS κ j l
  have hv_ne : ((S.v j - S.v l) / 2) * ((S.v j - S.v l) / 2) ≠ 0 := by
    have h := hS.v_sub_v_ne_zero hjl
    positivity
  have hdiv := (hp_sub_p.mul hq_sub_q).div (hp_sub_q.mul hq_sub_p) hv_ne
  rw [div_self hv_ne] at hdiv
  refine hdiv.congr fun ε ↦ ?_
  rw [phaseShiftExp_def]
  simp [hjl]

/-- In the long-wave limit `\varepsilon \to 0^+`, `\delta_j(\varepsilon) / \varepsilon \to
\kappa_1 \rho \delta_{j1}` `(4.7)`. -/
theorem tendsto_longWave_deltaParam_div {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (κ : Fin N → ℝ) (j : Fin N) :
    Tendsto (fun ε : ℝ ↦ deltaParam (longWaveNPhaseParams S κ ε) j / ε)
      (𝓝[>] 0) (𝓝 (if j = 0 then κ 0 * S.ρ else 0)) := by
  have hA_div (l : Fin N) (hl : l ∈ Finset.univ.erase j) :
      Tendsto (fun ε : ℝ ↦ phaseShiftA (longWaveNPhaseParams S κ ε) j l / ε)
        (𝓝[>] 0) (𝓝 0) := by
    have hjl : j ≠ l := (Finset.ne_of_mem_erase hl).symm
    have hE := tendsto_longWave_phaseShiftExp hS κ hjl
    have hE_sub_div :
        Tendsto (fun ε : ℝ ↦ (phaseShiftExp (longWaveNPhaseParams S κ ε) j l - 1) / ε)
          (𝓝[>] 0) (𝓝 0) := by
      have htop : Tendsto (fun ε : ℝ ↦ ε * (κ j * κ l)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_mul_const_nhdsGT (κ j * κ l)
      have hbot :
          Tendsto (fun ε : ℝ ↦
            ((longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).q l) *
              ((longWaveNPhaseParams S κ ε).q j - (longWaveNPhaseParams S κ ε).p l))
            (𝓝[>] 0) (𝓝 (((S.v j - S.v l) / 2) * ((S.v j - S.v l) / 2))) :=
        (tendsto_longWave_p_sub_q hS κ j l).mul (tendsto_longWave_q_sub_p hS κ j l)
      have hv_ne : ((S.v j - S.v l) / 2) * ((S.v j - S.v l) / 2) ≠ 0 := by
        have h := hS.v_sub_v_ne_zero hjl
        positivity
      have hnum :
          Tendsto (fun ε : ℝ ↦
            (ε * (κ j * κ l)) /
              (((longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).q l) *
                ((longWaveNPhaseParams S κ ε).q j - (longWaveNPhaseParams S κ ε).p l)))
            (𝓝[>] 0) (𝓝 0) := by
        have hd := htop.div hbot hv_ne
        rw [zero_div] at hd
        exact hd
      have hden_ne :
          ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            ((longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).q l) *
              ((longWaveNPhaseParams S κ ε).q j - (longWaveNPhaseParams S κ ε).p l) ≠ 0 :=
        hbot.eventually (isOpen_ne.mem_nhds hv_ne)
      refine hnum.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hden_ne] with ε (hε : 0 < ε) hden
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      rw [phaseShiftExp_def]
      simp only [hjl, ↓reduceIte]
      set A := (longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).q l
      set B := (longWaveNPhaseParams S κ ε).q j - (longWaveNPhaseParams S κ ε).p l
      have hd1 : (longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).p l =
          A - ε * κ l := by
        dsimp only [A]; linarith [longWave_p_sub_q S κ ε l]
      have hd2 : (longWaveNPhaseParams S κ ε).q j - (longWaveNPhaseParams S κ ε).q l =
          B + ε * κ l := by
        dsimp only [B]; linarith [longWave_p_sub_q S κ ε l]
      have hsum_pq : A - B = ε * κ j + ε * κ l := by
        dsimp only [A, B]; linarith [longWave_p_sub_q S κ ε j, longWave_p_sub_q S κ ε l]
      have hden_ab : A * B ≠ 0 := hden
      rw [div_sub_one hden_ab, hd1, hd2]
      have hnum_id : (A - ε * κ l) * (B + ε * κ l) - A * B = ε * (ε * (κ j * κ l)) := by
        linear_combination (ε * κ l) * hsum_pq
      rw [hnum_id, div_div, mul_comm (A * B) ε, ← div_div, mul_div_mul_left _ _ hε_ne, div_div]
    have hE_sub_tendsto :
        Tendsto (fun ε : ℝ ↦ phaseShiftExp (longWaveNPhaseParams S κ ε) j l - 1)
          (𝓝[>] 0) (𝓝 0) := by
      simpa using hE.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hcomp := continuousAt_realLogSlope.tendsto.comp hE_sub_tendsto
    have hprod :
        Tendsto (fun ε : ℝ ↦
          (if phaseShiftExp (longWaveNPhaseParams S κ ε) j l - 1 = 0 then (1 : ℝ)
           else Real.log (1 + (phaseShiftExp (longWaveNPhaseParams S κ ε) j l - 1)) /
             (phaseShiftExp (longWaveNPhaseParams S κ ε) j l - 1)) *
            ((phaseShiftExp (longWaveNPhaseParams S κ ε) j l - 1) / ε))
          (𝓝[>] 0) (𝓝 0) := by
      have hm := hcomp.mul hE_sub_div
      simpa using hm
    refine hprod.congr fun ε ↦ ?_
    rw [phaseShiftA_def]
    by_cases hz : phaseShiftExp (longWaveNPhaseParams S κ ε) j l - 1 = 0
    · have heq : phaseShiftExp (longWaveNPhaseParams S κ ε) j l = 1 := sub_eq_zero.mp hz
      simp [heq]
    · simp only [hz, ↓reduceIte, add_sub_cancel]
      field_simp [hz]
  have hsum :
      Tendsto (fun ε : ℝ ↦
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, phaseShiftA (longWaveNPhaseParams S κ ε) j l / ε)
        (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_finset_sum_nhds _ hA_div).const_mul (1 / 2 : ℝ)
  have hphi :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        phiParam (longWaveNPhaseParams S κ ε) j / ε = if j = 0 then κ 0 * S.ρ else 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    rw [phiParam_def]
    dsimp only [longWaveNPhaseParams]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      field_simp [hε_ne]
    · simp [hj]
  have htot := (tendsto_const_nhds (x := if j = 0 then κ 0 * S.ρ else 0)).add hsum
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hphi] with ε hphi'
  rw [deltaParam_def, add_div, hphi', mul_div_assoc, Finset.sum_div]

/-- Long-wave asymptotic `(4.7)` for `\zeta_j`:
`\zeta_j(\varepsilon) + 1 / (\varepsilon \kappa_j) \to {\rm i}(\xi_j + {\rm i}\rho \delta_{j1})`. -/
theorem tendsto_longWave_zetaEntry_add_inv {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j)
    (j : Fin N) (x t : ℂ) :
    Tendsto (fun ε : ℝ ↦
      zetaEntry (longWaveNPhaseParams S κ ε) j x t + 1 / ((ε * κ j : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (Complex.I * (solitonXi S j x t + if j = 0 then Complex.I * (S.ρ : ℂ) else 0))) := by
  let W (ε : ℝ) : ℂ :=
    -Complex.I * ((ε * κ j : ℝ) : ℂ) *
      (x - ((if j = 0 then -ε * κ 0 else S.v j : ℝ) : ℂ) * t - (S.x0 j : ℂ)) +
      (deltaParam (longWaveNPhaseParams S κ ε) j : ℂ)
  have hW_div :
      Tendsto (fun ε : ℝ ↦ W ε / ((ε * κ j : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (-Complex.I * (solitonXi S j x t + if j = 0 then Complex.I * (S.ρ : ℂ) else 0))) := by
    have hδ := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_longWave_deltaParam_div hS κ j)
    have hδ_div :
        Tendsto (fun ε : ℝ ↦
          ((deltaParam (longWaveNPhaseParams S κ ε) j / ε : ℝ) : ℂ) / (κ j : ℂ))
          (𝓝[>] 0) (𝓝 (((if j = 0 then κ 0 * S.ρ else 0 : ℝ) : ℂ) / (κ j : ℂ))) :=
      hδ.div_const (κ j : ℂ)
    have hv_lim :
        Tendsto (fun ε : ℝ ↦ ((if j = 0 then -ε * κ 0 else S.v j : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (S.v j : ℂ)) := by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, hS.v_zero, Complex.ofReal_zero]
        have ht : Tendsto (fun ε : ℝ ↦ ε * (-κ 0)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_mul_const_nhdsGT (-κ 0)
        have ht' : Tendsto (fun ε : ℝ ↦ -ε * κ 0) (𝓝[>] 0) (𝓝 0) :=
          ht.congr fun ε ↦ by ring
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp ht'
        rw [Function.comp_def, Complex.ofReal_zero] at hc
        exact hc
      · simp [hj]
    have hxi_lim :
        Tendsto (fun ε : ℝ ↦
          -Complex.I * (x - ((if j = 0 then -ε * κ 0 else S.v j : ℝ) : ℂ) * t - (S.x0 j : ℂ)))
          (𝓝[>] 0) (𝓝 (-Complex.I * solitonXi S j x t)) := by
      have h1 :
          Tendsto (fun ε : ℝ ↦
            -Complex.I * (x - ((if j = 0 then -ε * κ 0 else S.v j : ℝ) : ℂ) * t - (S.x0 j : ℂ)))
            (𝓝[>] 0) (𝓝 (-Complex.I * (x - (S.v j : ℂ) * t - (S.x0 j : ℂ)))) :=
        (((tendsto_const_nhds (x := x)).sub (hv_lim.mul_const t)).sub_const
          (S.x0 j : ℂ)).const_mul (-Complex.I)
      simpa [solitonXi_apply] using h1
    have hlim_eq :
        -Complex.I * solitonXi S j x t +
          ((if j = 0 then κ 0 * S.ρ else 0 : ℝ) : ℂ) / (κ j : ℂ) =
        -Complex.I * (solitonXi S j x t + if j = 0 then Complex.I * (S.ρ : ℂ) else 0) := by
      have hκj : (κ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hκ j))
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        push_cast
        rw [mul_div_cancel_left₀ _ hκj]
        ring_nf
        rw [Complex.I_sq]
        ring
      · simp [hj]
    rw [← hlim_eq]
    refine (hxi_lim.add hδ_div).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    have hκj_ne : (κ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hκ j))
    dsimp only [W]
    push_cast
    field_simp [hε_ne, hκj_ne]
  have hW_zero : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have hmul :
        Tendsto (fun ε : ℝ ↦ (W ε / ((ε * κ j : ℝ) : ℂ)) * ((ε * κ j : ℝ) : ℂ))
          (𝓝[>] 0)
          (𝓝 ((-Complex.I * (solitonXi S j x t +
            if j = 0 then Complex.I * (S.ρ : ℂ) else 0)) * 0)) := by
      have ht : Tendsto (fun ε : ℝ ↦ ((ε * κ j : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_mul_const_nhdsGT (κ j))
        simpa [Function.comp_def] using hc
      exact hW_div.mul ht
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hne : ((ε * κ j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hε (hκ j)))
    exact div_mul_cancel₀ _ hne
  have hcomp := (continuousAt_cexpSlope.tendsto.comp hW_zero).neg
  have htot :
      Tendsto (fun ε : ℝ ↦
        -(if W ε = 0 then (1 : ℂ) else (Complex.exp (W ε) - 1) / W ε) *
          (W ε / ((ε * κ j : ℝ) : ℂ)))
        (𝓝[>] 0)
        (𝓝 (Complex.I * (solitonXi S j x t + if j = 0 then Complex.I * (S.ρ : ℂ) else 0))) := by
    have hm := hcomp.mul hW_div
    simpa using hm
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
  have hκj_ne : (κ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hκ j))
  have hne : ((ε * κ j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hε (hκ j)))
  have hθ :
      -Complex.I * phaseTheta (longWaveNPhaseParams S κ ε) j x t +
        (deltaParam (longWaveNPhaseParams S κ ε) j : ℂ) =
      W ε + (Real.pi : ℂ) * Complex.I := by
    rw [phaseTheta_def, longWave_p_sub_q, longWave_p_add_q]
    dsimp only [W, longWaveNPhaseParams]
    push_cast
    field_simp [hε_ne, hκj_ne]
    ring
  rw [zetaEntry_def, longWave_p_sub_q, hθ, Complex.exp_add_pi_mul_I]
  by_cases hz : W ε = 0
  · rw [hz]
    simp only [↓reduceIte, zero_div, mul_zero, Complex.exp_zero]
    push_cast
    field_simp [hε_ne, hκj_ne]
    ring
  · simp only [hz, ↓reduceIte]
    field_simp [hz, hne]
    ring

/-- Entrywise long-wave convergence `F(\varepsilon, x, t) \to {\rm i}\,\tilde F(x, t)` `(4.7)`. -/
theorem tendsto_longWave_matrixF {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j) (x t : ℂ) :
    Tendsto (fun ε : ℝ ↦ matrixF (longWaveNPhaseParams S κ ε) x t)
      (𝓝[>] 0) (𝓝 (Complex.I • solitonMatrixF S x t)) := by
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    have h1 := tendsto_longWave_zetaEntry_add_inv hS hκ j x t
    have h1' : Tendsto (fun ε : ℝ ↦
        zetaEntry (longWaveNPhaseParams S κ ε) j x t + 1 / ((ε * κ j : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((Complex.I • solitonMatrixF S x t) j j)) := by
      simpa [solitonMatrixF_apply, smul_eq_mul] using h1
    refine h1'.congr fun ε ↦ ?_
    rw [matrixF_def, Matrix.of_apply, longWave_p_sub_q]
    simp
  · have hpq_lim :
        Tendsto (fun ε : ℝ ↦
          (((longWaveNPhaseParams S κ ε).p j - (longWaveNPhaseParams S κ ε).q k : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (((S.v j - S.v k) / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_longWave_p_sub_q hS κ j k)
    have hv_ne : (((S.v j - S.v k) / 2 : ℝ) : ℂ) ≠ 0 := by
      have h := hS.v_sub_v_ne_zero hjk
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hdiv := tendsto_const_nhds (x := (1 : ℂ)).div hpq_lim hv_ne
    have heq : (1 : ℂ) / (((S.v j - S.v k) / 2 : ℝ) : ℂ) =
        (Complex.I • solitonMatrixF S x t) j k := by
      simp only [Matrix.smul_apply, solitonMatrixF_apply, hjk, ↓reduceIte, smul_eq_mul]
      push_cast at hv_ne ⊢
      field_simp [hv_ne]
      simp only [Complex.I_sq]
      ring
    rw [heq] at hdiv
    refine hdiv.congr fun ε ↦ ?_
    rw [matrixF_def, Matrix.of_apply]
    simp [hjk]

/-- Long-wave determinant limit `|F(\varepsilon, x, t)| \to {\rm i}^N |\tilde F(x, t)|` `(4.7)`. -/
theorem tendsto_longWave_tauF {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j) (x t : ℂ) :
    Tendsto (fun ε : ℝ ↦ tauF (longWaveNPhaseParams S κ ε) x t)
      (𝓝[>] 0) (𝓝 (Complex.I ^ N * solitonTauF S x t)) := by
  have hdet := (continuous_id.matrix_det.continuousAt.tendsto.comp
    (tendsto_longWave_matrixF hS hκ x t))
  change Tendsto (fun ε : ℝ ↦ (matrixF (longWaveNPhaseParams S κ ε) x t).det)
    (𝓝[>] 0) (𝓝 ((Complex.I • solitonMatrixF S x t).det)) at hdet
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  simpa [tauF_def, solitonTauF_def] using hdet

/-- Long-wave amplitude limit `|g_0(\varepsilon)|^2 \to 2\rho` `(4.7)`. -/
theorem tendsto_longWave_g0NormSq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j) :
    Tendsto (fun ε : ℝ ↦ g0NormSq (longWaveNPhaseParams S κ ε))
      (𝓝[>] 0) (𝓝 (2 * S.ρ)) := by
  have h0 :
      Tendsto (fun ε : ℝ ↦
        (1 / (-ε * κ 0)) * (1 - Real.exp (-2 * (-ε * κ 0) * S.ρ)))
        (𝓝[>] 0) (𝓝 (2 * S.ρ)) := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * κ 0 * S.ρ * s)) (2 * κ 0 * S.ρ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * κ 0 * S.ρ)).exp
    have hslope := hexp.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hε ↦ ne_of_gt (Set.mem_Ioi.mp hε))
    have hdiv := hslope.div_const (κ 0)
    have hκ0 : κ 0 ≠ 0 := ne_of_gt (hκ 0)
    have heq : (2 * κ 0 * S.ρ) / κ 0 = 2 * S.ρ := by field_simp [hκ0]
    rw [heq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp [hε_ne, hκ0]
    have hexp_eq : Real.exp (ε * κ 0 * S.ρ * 2) = Real.exp (2 * κ 0 * S.ρ * ε) := by ring_nf
    linarith
  have hprod :
      Tendsto (fun ε : ℝ ↦
        ∏ j ∈ Finset.univ.erase (0 : Fin N),
          ((longWaveNPhaseParams S κ ε).p j / (longWaveNPhaseParams S κ ε).q j))
        (𝓝[>] 0) (𝓝 1) := by
    have hterm (j : Fin N) (hj : j ∈ Finset.univ.erase (0 : Fin N)) :
        Tendsto (fun ε : ℝ ↦
          (longWaveNPhaseParams S κ ε).p j / (longWaveNPhaseParams S κ ε).q j)
          (𝓝[>] 0) (𝓝 1) := by
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hvj : S.v j / 2 ≠ 0 := by have := hS.v_pos hj0; positivity
      have hp : Tendsto (fun ε : ℝ ↦ (S.v j + ε * κ j) / 2) (𝓝[>] 0) (𝓝 (S.v j / 2)) := by
        have ht : Tendsto (fun ε : ℝ ↦ S.v j / 2 + ε * (κ j / 2)) (𝓝[>] 0) (𝓝 (S.v j / 2)) := by
          simpa using tendsto_const_nhds.add (tendsto_mul_const_nhdsGT (κ j / 2))
        exact ht.congr fun ε ↦ by ring
      have hq : Tendsto (fun ε : ℝ ↦ (S.v j - ε * κ j) / 2) (𝓝[>] 0) (𝓝 (S.v j / 2)) := by
        have ht : Tendsto (fun ε : ℝ ↦ S.v j / 2 - ε * (κ j / 2)) (𝓝[>] 0) (𝓝 (S.v j / 2)) := by
          simpa using tendsto_const_nhds.sub (tendsto_mul_const_nhdsGT (κ j / 2))
        exact ht.congr fun ε ↦ by ring
      have hd := hp.div hq hvj
      rw [div_self hvj] at hd
      refine hd.congr fun ε ↦ ?_
      dsimp only [longWaveNPhaseParams]
      simp only [hj0, ↓reduceIte, Pi.div_apply]
    simpa using tendsto_finset_prod_nhds _ hterm
  have hmul := h0.mul hprod
  rw [mul_one] at hmul
  refine hmul.congr fun ε ↦ ?_
  rw [g0NormSq_def]
  dsimp only [longWaveNPhaseParams]
  simp only [↓reduceIte]

/-- Long-wave prefactor limit `g_0(\varepsilon) \to {\rm i}\,\tilde g_0` `(4.7)`. -/
theorem tendsto_longWave_g0Coeff {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j) :
    Tendsto (fun ε : ℝ ↦ g0Coeff (longWaveNPhaseParams S κ ε))
      (𝓝[>] 0) (𝓝 (Complex.I * solitonG0 S)) := by
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_longWave_g0NormSq hS hκ))
  have hmul := (Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt).mul_const
    (Complex.exp (Complex.I * (S.χ : ℂ)))
  have heq :
      (Real.sqrt (2 * S.ρ) : ℂ) * Complex.exp (Complex.I * (S.χ : ℂ)) =
        Complex.I * solitonG0 S := by
    rw [solitonG0_apply]
    linear_combination (Real.sqrt (2 * S.ρ) : ℂ) * Complex.exp (Complex.I * (S.χ : ℂ)) *
      Complex.I_mul_I
  rw [heq] at hmul
  exact hmul.congr fun ε ↦ by rw [g0Coeff_def]; rfl

/-- Long-wave numerator tau-function limit `g(\varepsilon, x, t) \to {\rm i}^N \tilde g(x, t)`
`(4.7)`. -/
theorem tendsto_longWave_tauG {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j) (x t : ℂ) :
    Tendsto (fun ε : ℝ ↦ tauG (longWaveNPhaseParams S κ ε) x t)
      (𝓝[>] 0) (𝓝 (Complex.I ^ N * solitonTauG S x t)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hG_lim :
      Tendsto (fun ε : ℝ ↦ matrixG (longWaveNPhaseParams S κ ε) x t)
        (𝓝[>] 0) (𝓝 (Matrix.of fun j k : Fin (m + 1) ↦
          if j = 0 then 1 else Complex.I * solitonMatrixG S x t j k)) := by
    refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ ?_
    by_cases hj : j = 0
    · subst hj
      simp [matrixG_def, Matrix.updateRow_apply]
    · have hF := tendsto_longWave_matrixF hS hκ x t
      have hjk := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hF) j)) k
      simpa [matrixG_def, solitonMatrixG_def, Matrix.updateRow_apply, hj, smul_eq_mul] using hjk
  have hdetG := continuous_id.matrix_det.continuousAt.tendsto.comp hG_lim
  dsimp only [id_eq] at hdetG
  have hdet_eq :
      (Matrix.of fun j k : Fin (m + 1) ↦
        if j = 0 then (1 : ℂ) else Complex.I * solitonMatrixG S x t j k).det =
      Complex.I ^ m * (solitonMatrixG S x t).det := by
    let D : Fin (m + 1) → ℂ := fun j ↦ if j = 0 then 1 else Complex.I
    have hmat :
        (Matrix.of fun j k : Fin (m + 1) ↦
          if j = 0 then (1 : ℂ) else Complex.I * solitonMatrixG S x t j k) =
        Matrix.diagonal D * solitonMatrixG S x t := by
      ext j k
      rw [Matrix.diagonal_mul]
      by_cases hj : j = 0
      · subst hj; simp [D, solitonMatrixG_apply]
      · simp [D, hj]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : ∏ j : Fin (m + 1), D j = Complex.I ^ m := by
      rw [Fin.prod_univ_succ]
      simp [D]
    rw [hprod]
  rw [hdet_eq] at hdetG
  have htot := (tendsto_longWave_g0Coeff hS hκ).mul hdetG
  have heq :
      (Complex.I * solitonG0 S) * (Complex.I ^ m * (solitonMatrixG S x t).det) =
        Complex.I ^ (m + 1) * solitonTauG S x t := by
    rw [solitonTauG_apply, pow_succ']
    ring
  rw [heq] at htot
  exact htot

/-- Full long-wave convergence
`u_{N\text{-phase}}(\varepsilon, x, t) \to u_{N\text{-soliton}}(x, t)` `(4.7)` for all
`x \in \mathbb{C}` with `{\rm Im}\,x \ge 0` and all `t \in \mathbb{R}`. -/
theorem tendsto_longWave_nPhaseSol {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {κ : Fin N → ℝ} (hκ : ∀ j, 0 < κ j)
    {x : ℂ} (hx : 0 ≤ x.im) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦ nPhaseSol (longWaveNPhaseParams S κ ε) x t)
      (𝓝[>] 0) (𝓝 (nSolitonSol S x t)) := by
  have hf_ne : Complex.I ^ N * solitonTauF S x t ≠ 0 :=
    mul_ne_zero (pow_ne_zero N Complex.I_ne_zero) (solitonTauF_ne_zero_of_im_nonneg hS hx t)
  have hdiv := (tendsto_longWave_tauG hS hκ x t).div (tendsto_longWave_tauF hS hκ x t) hf_ne
  have heq :
      (Complex.I ^ N * solitonTauG S x t) / (Complex.I ^ N * solitonTauF S x t) =
        nSolitonSol S x t := by
    rw [nSolitonSol_apply, mul_div_mul_left _ _ (pow_ne_zero N Complex.I_ne_zero)]
  rw [heq] at hdiv
  exact hdiv

end

end

end Papers.arxiv_2302_05108

