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

public import Papers.arxiv_2302_05108.Integrability
public import Papers.arxiv_2302_05108.TauFunctions
public import Papers.arxiv_2302_05108.MultiphaseSpectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equal-Wavenumber Specialization and Cotangent Kernel Identities (Section 4.1)

Formalizes the equal-wavenumber specialization `(4.1a)`–`(4.1c)` (`k_j = k > 0`), the
lower-half-plane root factorization of `f(z, t) = |F(z, t)|`, and the analytic, algebraic,
and Fourier properties of the periodic cotangent kernel `\Phi(z) = (k/2)\cot(kz/2)` and
pole ansatz `(4.2)` from Section 4.1 of Matsuno (`arXiv:2302.05108v1`).

## Main declarations

- `Papers.arxiv_2302_05108.EqualWavenumberParams`, `IsAdmissibleEqualWavenumberParams`,
  `EqualWavenumberParams.toNPhaseParams`: equal-wavenumber parameterization.
- `Papers.arxiv_2302_05108.equalWavenumber_matrixF_eq_4_1a`,
  `equalWavenumber_zetaEntry_eq_4_1b`, `equalWavenumber_exp_phaseShiftA_eq_4_1c`:
  identities `(4.1a)`–`(4.1c)`.
- `Papers.arxiv_2302_05108.equalWavenumber_tauFComplex_eq_eval_poly`,
  `equalWavenumber_exists_lowerHalfPlane_roots`: degree-`N` polynomial representation in
  `e^{-i k z}` and lower half-plane pole locations `{\rm Im}\,x_j(t) < 0`.
- `Papers.arxiv_2302_05108.cotKernel`, `cotKernelDeriv`, `periodicPoleAnsatz`,
  `cotKernel_add_sub_mul`, `cotKernel_addition_deriv_identity`, `poleAmpA`,
  `normSq_periodicPoleAnsatz_eq`, `cotKernel_tsum_fourier_of_im_neg`,
  `cotKernel_tsum_fourier_of_im_pos`: cotangent pole kernel identities `(4.2)`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Section 4.1 (`(4.1a)`–`(4.1c)` and `(4.2)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Polynomial Filter Topology

public section

noncomputable section

/-! ### Section 4.1: Equal-wavenumber specialization (`(4.1a)`–`(4.1c)`) -/

/-- Equal-wavenumber parameter data `(k, v_j, x_{j0}, ρ, χ)` (`k_j = k` for all `j`). -/
structure EqualWavenumberParams (N : ℕ) where
  /-- Common positive wavenumber `k > 0`. -/
  k : ℝ
  /-- Wave velocities `v_j` (`v_0 = -k` in 0-based indexing). -/
  v : Fin N → ℝ
  /-- Spatial phase offsets `x_{j0}`. -/
  x0 : Fin N → ℝ
  /-- Positive soliton width/amplitude parameter `ρ > 0`. -/
  ρ : ℝ
  /-- Overall phase angle `χ`. -/
  χ : ℝ

/-- Admissibility conditions for equal-wavenumber parameters equivalent to `(2.4)`:
`k > 0`, `ρ > 0`, `v_1 = -k`, `v_j > k` (`j ≥ 2`), and `v_j + 2k < v_l` (`2 ≤ j < l`). -/
def IsAdmissibleEqualWavenumberParams {N : ℕ} [NeZero N] (E : EqualWavenumberParams N) : Prop :=
  0 < E.k ∧
  0 < E.ρ ∧
  E.v 0 = -E.k ∧
  (∀ j : Fin N, j ≠ 0 → E.k < E.v j) ∧
  (∀ j l : Fin N, j ≠ 0 → j < l → E.v j + 2 * E.k < E.v l)

theorem isAdmissibleEqualWavenumberParams_iff {N : ℕ} [NeZero N] (E : EqualWavenumberParams N) :
    IsAdmissibleEqualWavenumberParams E ↔
      0 < E.k ∧
      0 < E.ρ ∧
      E.v 0 = -E.k ∧
      (∀ j : Fin N, j ≠ 0 → E.k < E.v j) ∧
      (∀ j l : Fin N, j ≠ 0 → j < l → E.v j + 2 * E.k < E.v l) :=
  Iff.rfl

theorem IsAdmissibleEqualWavenumberParams.k_pos {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) : 0 < E.k := hE.1

theorem IsAdmissibleEqualWavenumberParams.k_ne_zero {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) : E.k ≠ 0 :=
  ne_of_gt hE.1

theorem IsAdmissibleEqualWavenumberParams.rho_pos {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) : 0 < E.ρ := hE.2.1

theorem IsAdmissibleEqualWavenumberParams.v_zero {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) :
    E.v 0 = -E.k := hE.2.2.1

theorem IsAdmissibleEqualWavenumberParams.k_lt_v {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E)
    {j : Fin N} (hj : j ≠ 0) : E.k < E.v j := hE.2.2.2.1 j hj

theorem IsAdmissibleEqualWavenumberParams.v_gap {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E)
    {j l : Fin N} (hj : j ≠ 0) (hjl : j < l) : E.v j + 2 * E.k < E.v l := hE.2.2.2.2 j l hj hjl

theorem IsAdmissibleEqualWavenumberParams.v_strictMono {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) :
    StrictMono E.v := by
  intro j l hjl
  by_cases hj : j = 0
  · subst hj; linarith [hE.k_pos, hE.v_zero, hE.k_lt_v (ne_of_gt hjl)]
  · linarith [hE.k_pos, hE.v_gap hj hjl]

theorem IsAdmissibleEqualWavenumberParams.v_injective {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) :
    Function.Injective E.v :=
  hE.v_strictMono.injective

theorem IsAdmissibleEqualWavenumberParams.v_sub_v_add_two_k_ne_zero {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E)
    (j l : Fin N) : E.v j - E.v l + 2 * E.k ≠ 0 := by
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · by_cases hj : j = 0
    · subst hj; linarith [hE.v_zero, hE.k_lt_v (ne_of_gt hjl)]
    · linarith [hE.v_gap hj hjl]
  · linarith [hE.k_pos]
  · linarith [hE.k_pos, hE.v_strictMono hlj]

theorem IsAdmissibleEqualWavenumberParams.v_sub_v_sq_sub_four_k_sq_ne_zero {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E)
    {j l : Fin N} (_hjl : j ≠ l) : (E.v j - E.v l) ^ 2 - 4 * E.k ^ 2 ≠ 0 := by
  have hfac :
      (E.v j - E.v l) ^ 2 - 4 * E.k ^ 2 =
        (E.v j - E.v l + 2 * E.k) * (-(E.v l - E.v j + 2 * E.k)) := by ring
  rw [hfac]
  exact mul_ne_zero (hE.v_sub_v_add_two_k_ne_zero j l)
    (neg_ne_zero.mpr (hE.v_sub_v_add_two_k_ne_zero l j))

/-- Conversion of equal-wavenumber parameters `(k, v_j)` to `NPhaseParams` via
`p_j = (v_j + k) / 2` and `q_j = (v_j - k) / 2`. -/
def EqualWavenumberParams.toNPhaseParams {N : ℕ}
    (E : EqualWavenumberParams N) : NPhaseParams N where
  p := fun j ↦ (E.v j + E.k) / 2
  q := fun j ↦ (E.v j - E.k) / 2
  ρ := E.ρ
  x0 := E.x0
  χ := E.χ

theorem EqualWavenumberParams.toNPhaseParams_p {N : ℕ} (E : EqualWavenumberParams N) (j : Fin N) :
    E.toNPhaseParams.p j = (E.v j + E.k) / 2 := by
  unfold EqualWavenumberParams.toNPhaseParams; rfl

theorem EqualWavenumberParams.toNPhaseParams_q {N : ℕ} (E : EqualWavenumberParams N) (j : Fin N) :
    E.toNPhaseParams.q j = (E.v j - E.k) / 2 := by
  unfold EqualWavenumberParams.toNPhaseParams; rfl

theorem EqualWavenumberParams.isAdmissible_toNPhaseParams {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) :
    IsAdmissibleNPhaseParams E.toNPhaseParams := by
  rw [IsAdmissibleNPhaseParams_def]
  refine ⟨?_, ?_, hE.rho_pos, ?_, ?_⟩
  · simp [EqualWavenumberParams.toNPhaseParams_p, hE.v_zero]
  · simp only [EqualWavenumberParams.toNPhaseParams_q, hE.v_zero]; linarith [hE.k_pos]
  · intro j hj
    simp only [EqualWavenumberParams.toNPhaseParams_q, EqualWavenumberParams.toNPhaseParams_p]
    constructor <;> linarith [hE.k_pos, hE.k_lt_v hj]
  · intro j l hj hjl
    simp only [EqualWavenumberParams.toNPhaseParams_q, EqualWavenumberParams.toNPhaseParams_p]
    linarith [hE.v_gap hj hjl]

theorem isAdmissible_toNPhaseParams_iff {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hk : 0 < E.k) :
    IsAdmissibleNPhaseParams E.toNPhaseParams ↔ IsAdmissibleEqualWavenumberParams E := by
  refine ⟨fun hP ↦ ⟨hk, hP.rho_pos, ?_, ?_, ?_⟩,
    fun hE ↦ EqualWavenumberParams.isAdmissible_toNPhaseParams hE⟩
  · have hp0 := hP.p_zero; simp only [EqualWavenumberParams.toNPhaseParams_p] at hp0; linarith
  · intro j hj
    have hqj := hP.q_pos hj; simp only [EqualWavenumberParams.toNPhaseParams_q] at hqj; linarith
  · intro j l hj hjl
    have hpq := hP.p_lt_q hj hjl
    simp only [EqualWavenumberParams.toNPhaseParams_p, EqualWavenumberParams.toNPhaseParams_q]
      at hpq
    linarith

/-- Traveling-wave phase coordinate `\xi_j = x - v_j t - x_{j0}` `(4.1b)`. -/
def equalWavenumberXi {N : ℕ} (E : EqualWavenumberParams N) (j : Fin N) (x t : ℂ) : ℂ :=
  x - (E.v j : ℂ) * t - (E.x0 j : ℂ)

theorem equalWavenumberXi_def {N : ℕ} (E : EqualWavenumberParams N) (j : Fin N) (x t : ℂ) :
    equalWavenumberXi E j x t = x - (E.v j : ℂ) * t - (E.x0 j : ℂ) := by
  unfold equalWavenumberXi; rfl

/-- Phase identity `\theta_j = k \xi_j` in the equal-wavenumber specialization `(4.1b)`. -/
theorem equalWavenumber_phaseTheta {N : ℕ} (E : EqualWavenumberParams N) (j : Fin N) (x t : ℂ) :
    phaseTheta E.toNPhaseParams j x t = (E.k : ℂ) * equalWavenumberXi E j x t := by
  have hx0 : E.toNPhaseParams.x0 j = E.x0 j := rfl
  rw [phaseTheta_def, equalWavenumberXi_def, EqualWavenumberParams.toNPhaseParams_p,
    EqualWavenumberParams.toNPhaseParams_q, hx0]
  push_cast; ring

/-- Formula `(4.1b)` for `\zeta_j = e^{-{\rm i}k\xi_j + \delta_j} / k`. -/
theorem equalWavenumber_zetaEntry_eq_4_1b {N : ℕ} [NeZero N] (E : EqualWavenumberParams N)
    (j : Fin N) (x t : ℂ) :
    zetaEntry E.toNPhaseParams j x t =
      Complex.exp (-Complex.I * (E.k : ℂ) * equalWavenumberXi E j x t +
        (deltaParam E.toNPhaseParams j : ℂ)) / (E.k : ℂ) := by
  rw [zetaEntry_def, equalWavenumber_phaseTheta, EqualWavenumberParams.toNPhaseParams_p,
    EqualWavenumberParams.toNPhaseParams_q]
  push_cast
  congr 2 <;> ring

/-- Formula `(4.1a)` for the entries `f_{jl} = \zeta_j\delta_{jl} + 2 / (v_j - v_l + 2k)`. -/
theorem equalWavenumber_matrixF_eq_4_1a {N : ℕ} [NeZero N] (E : EqualWavenumberParams N)
    (x t : ℂ) (j l : Fin N) :
    matrixF E.toNPhaseParams x t j l =
      (if j = l then zetaEntry E.toNPhaseParams j x t else 0) +
        2 / ((E.v j - E.v l + 2 * E.k : ℝ) : ℂ) := by
  rw [matrixF_def, Matrix.of_apply, EqualWavenumberParams.toNPhaseParams_p,
    EqualWavenumberParams.toNPhaseParams_q]
  congr 1; push_cast
  by_cases h0 : ((E.v j : ℂ) - (E.v l : ℂ) + 2 * (E.k : ℂ)) = 0
  · have hhalf : (((E.v j : ℂ) + (E.k : ℂ)) / 2 - ((E.v l : ℂ) - (E.k : ℂ)) / 2) = 0 := by
      linear_combination (1 / 2 : ℂ) * h0
    rw [h0, hhalf, div_zero, div_zero]
  · field_simp [h0]; ring

/-- Formula `(4.1c)` for `e^{A_{jl}} = (v_j - v_l)^2 / ((v_j - v_l)^2 - 4k^2)` (`j ≠ l`). -/
theorem equalWavenumber_exp_phaseShiftA_eq_4_1c {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E)
    {j l : Fin N} (hjl : j ≠ l) :
    Real.exp (phaseShiftA E.toNPhaseParams j l) =
      (E.v j - E.v l) ^ 2 / ((E.v j - E.v l) ^ 2 - 4 * E.k ^ 2) := by
  rw [exp_phaseShiftA (EqualWavenumberParams.isAdmissible_toNPhaseParams hE), phaseShiftExp_def]
  simp only [hjl, ↓reduceIte, EqualWavenumberParams.toNPhaseParams_p,
    EqualWavenumberParams.toNPhaseParams_q]
  have hden := hE.v_sub_v_sq_sub_four_k_sq_ne_zero hjl
  field_simp [hden]; ring

private noncomputable def equalWavenumberZetaCoeff {N : ℕ} [NeZero N]
    (E : EqualWavenumberParams N) (j : Fin N) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (E.k : ℂ) * ((E.v j : ℂ) * (t : ℂ) + (E.x0 j : ℂ)) +
    (deltaParam E.toNPhaseParams j : ℂ)) / (E.k : ℂ)

private lemma equalWavenumberZetaCoeff_ne_zero {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E)
    (j : Fin N) (t : ℝ) : equalWavenumberZetaCoeff E j t ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hE.k_ne_zero)

private lemma equalWavenumber_zetaEntryComplex_eq {N : ℕ} [NeZero N]
    (E : EqualWavenumberParams N) (j : Fin N) (z : ℂ) (t : ℝ) :
    zetaEntryComplex E.toNPhaseParams j z t =
      equalWavenumberZetaCoeff E j t * Complex.exp (-Complex.I * (E.k : ℂ) * z) := by
  have hx0 : E.toNPhaseParams.x0 j = E.x0 j := rfl
  rw [zetaEntryComplex_def, phaseThetaComplex_def, EqualWavenumberParams.toNPhaseParams_p,
    EqualWavenumberParams.toNPhaseParams_q, hx0, equalWavenumberZetaCoeff]
  push_cast
  have hexp :
      Complex.exp (-Complex.I * ((((E.v j : ℂ) + (E.k : ℂ)) / 2 -
        ((E.v j : ℂ) - (E.k : ℂ)) / 2) *
        (z - (((E.v j : ℂ) + (E.k : ℂ)) / 2 + ((E.v j : ℂ) - (E.k : ℂ)) / 2) * (t : ℂ) -
          (E.x0 j : ℂ))) + (deltaParam E.toNPhaseParams j : ℂ)) =
      Complex.exp (Complex.I * (E.k : ℂ) * ((E.v j : ℂ) * (t : ℂ) + (E.x0 j : ℂ)) +
        (deltaParam E.toNPhaseParams j : ℂ)) *
      Complex.exp (-Complex.I * (E.k : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hden : ((E.v j : ℂ) + (E.k : ℂ)) / 2 - ((E.v j : ℂ) - (E.k : ℂ)) / 2 = (E.k : ℂ) := by
    ring
  rw [hexp, hden, div_mul_eq_mul_div]

private noncomputable def equalWavenumberPolyMatrix {N : ℕ} [NeZero N]
    (E : EqualWavenumberParams N) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ[X] :=
  Matrix.of fun j l ↦
    (if j = l then C (equalWavenumberZetaCoeff E j t) * X else 0) +
      C (1 / ((E.toNPhaseParams.p j - E.toNPhaseParams.q l : ℝ) : ℂ))

private lemma natDegree_equalWavenumberPoly_eq {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) (t : ℝ) :
    (equalWavenumberPolyMatrix E t).det.natDegree = N ∧
      (equalWavenumberPolyMatrix E t).det.leadingCoeff =
        ∏ j : Fin N, equalWavenumberZetaCoeff E j t := by
  let M := equalWavenumberPolyMatrix E t
  let α : Fin N → ℂ := fun j ↦ equalWavenumberZetaCoeff E j t
  let c : Fin N → Fin N → ℂ := fun j l ↦
    1 / ((E.toNPhaseParams.p j - E.toNPhaseParams.q l : ℝ) : ℂ)
  have hα_ne : ∀ j, α j ≠ 0 := fun j ↦ equalWavenumberZetaCoeff_ne_zero hE j t
  have hdiag (j : Fin N) : (M j j).natDegree = 1 ∧ (M j j).leadingCoeff = α j := by
    have hMjj : M j j = C (α j) * X + C (c j j) := by simp [M, equalWavenumberPolyMatrix, α, c]
    rw [hMjj]
    have hdeg1 : (C (α j) * X).natDegree = 1 := Polynomial.natDegree_C_mul_X (α j) (hα_ne j)
    have hdeg0 : (C (c j j)).natDegree < (C (α j) * X).natDegree := by
      rw [hdeg1, Polynomial.natDegree_C]; exact zero_lt_one
    exact ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg0, hdeg1],
      by rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hdeg0),
        Polynomial.leadingCoeff_C_mul_X]⟩
  have hoff (j l : Fin N) (hjl : j ≠ l) : (M j l).natDegree = 0 := by
    have hMjl : M j l = C (c j l) := by simp [M, equalWavenumberPolyMatrix, hjl, c]
    rw [hMjl, Polynomial.natDegree_C]
  have hterm_off (σ : Equiv.Perm (Fin N)) (hσ : σ ≠ 1) :
      (∏ j : Fin N, M (σ j) j).natDegree < N := by
    have hex : ∃ j0 : Fin N, σ j0 ≠ j0 := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    obtain ⟨j0, hj0⟩ := hex
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
    calc
      (∑ j : Fin N, (M (σ j) j).natDegree)
        = (M (σ j0) j0).natDegree +
            ∑ j ∈ Finset.univ.erase j0, (M (σ j) j).natDegree :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
      _ ≤ 0 + ∑ _j ∈ Finset.univ.erase j0, 1 := by
          rw [hoff (σ j0) j0 hj0]
          gcongr with j _
          by_cases hσj : σ j = j
          · rw [hσj, (hdiag j).1]
          · rw [hoff (σ j) j hσj]; exact zero_le_one
      _ = N - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j0)]
      _ < N := Nat.sub_lt hN_pos zero_lt_one
  have hid_term :
      (∏ j : Fin N, M j j).natDegree = N ∧
        (∏ j : Fin N, M j j).leadingCoeff = ∏ j : Fin N, α j := by
    have hnz : ∀ j ∈ (Finset.univ : Finset (Fin N)), M j j ≠ 0 := by
      intro j _ h0; have hd := (hdiag j).1; rw [h0, Polynomial.natDegree_zero] at hd; omega
    exact ⟨by rw [Polynomial.natDegree_prod _ _ hnz]; simp [fun j ↦ (hdiag j).1],
      by rw [Polynomial.leadingCoeff_prod]; simp [fun j ↦ (hdiag j).2]⟩
  have hdet_split :
      M.det = (∏ j : Fin N, M j j) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
          Equiv.Perm.sign σ • ∏ j : Fin N, M (σ j) j := by
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N)))]
    simp
  have hrest_lt :
      (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
        Equiv.Perm.sign σ • ∏ j : Fin N, M (σ j) j).natDegree < (∏ j : Fin N, M j j).natDegree := by
    rw [hid_term.1]
    have hle :
        (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
          Equiv.Perm.sign σ • ∏ j : Fin N, M (σ j) j).natDegree ≤ N - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ hσ ↦
        Nat.le_pred_of_lt (lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _)
          (hterm_off σ (Finset.ne_of_mem_erase hσ)))
    exact lt_of_le_of_lt hle (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) zero_lt_one)
  rw [hdet_split]
  refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest_lt, hid_term.1], ?_⟩
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hrest_lt),
    hid_term.2]

/-- In the equal-wavenumber specialization, `f(z, t) = |F(z, t)|` is a polynomial `Q(w)` of
exact degree `N` in `w = e^{-{\rm i} k z}` with `Q(0) ≠ 0`. -/
theorem equalWavenumber_tauFComplex_eq_eval_poly {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) (t : ℝ) :
    ∃ Q : ℂ[X], Q.natDegree = N ∧ Q.eval 0 ≠ 0 ∧
      ∀ z : ℂ, tauFComplex E.toNPhaseParams z t =
        Q.eval (Complex.exp (-Complex.I * (E.k : ℂ) * z)) := by
  refine ⟨(equalWavenumberPolyMatrix E t).det, (natDegree_equalWavenumberPoly_eq hE t).1, ?_, ?_⟩
  · have hP := EqualWavenumberParams.isAdmissible_toNPhaseParams hE
    have hev0 :
        (equalWavenumberPolyMatrix E t).det.eval 0 =
          (Matrix.cauchySubMatrix (fun j ↦ (E.toNPhaseParams.p j : ℂ))
            (fun l ↦ (E.toNPhaseParams.q l : ℂ))).det := by
      change (Polynomial.evalRingHom 0) (equalWavenumberPolyMatrix E t).det = _
      rw [RingHom.map_det]; congr 1; ext j l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, equalWavenumberPolyMatrix,
        Matrix.of_apply, Polynomial.coe_evalRingHom, Matrix.cauchySubMatrix_apply]
      split_ifs <;> simp [Complex.ofReal_sub]
    rw [hev0]
    exact Matrix.det_cauchySubMatrix_ne_zero
      (fun j l ↦ by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (hP.p_sub_q_ne_zero j l))
      (Complex.ofReal_injective.comp hP.p_injective)
      (Complex.ofReal_injective.comp hP.q_injective)
  · intro z
    symm
    let w := Complex.exp (-Complex.I * (E.k : ℂ) * z)
    change (Polynomial.evalRingHom w) (equalWavenumberPolyMatrix E t).det =
      tauFComplex E.toNPhaseParams z t
    rw [RingHom.map_det, tauFComplex_def]; congr 1; ext j l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, equalWavenumberPolyMatrix,
      Matrix.of_apply, Polynomial.coe_evalRingHom, matrixFComplex_def,
      equalWavenumber_zetaEntryComplex_eq, w]
    split_ifs <;> simp

/-- Every zero `z \in \mathbb{C}` of `f(z, t) = |F(z, t)|` lies strictly in the lower
half-plane `{\rm Im}\,z < 0` (immediate consequence of Proposition 2.2). -/
theorem equalWavenumber_tauFComplex_zero_im_neg {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E)
    {z : ℂ} {t : ℝ} (hz : tauFComplex E.toNPhaseParams z t = 0) :
    z.im < 0 := by
  by_contra hnot; push Not at hnot
  exact tauFComplex_ne_zero_of_im_nonneg (EqualWavenumberParams.isAdmissible_toNPhaseParams hE)
    hnot t hz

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

/-- Factorization of `f(z, t)` into `N` roots `x_j(t)` in `e^{-{\rm i} k z}` with
`{\rm Im}\,x_j(t) < 0` for all `j = 1, ..., N`. -/
theorem equalWavenumber_exists_lowerHalfPlane_roots {N : ℕ} [NeZero N]
    {E : EqualWavenumberParams N} (hE : IsAdmissibleEqualWavenumberParams E) (t : ℝ) :
    ∃ (a₀ : ℂ) (x_pole : Fin N → ℂ),
      a₀ ≠ 0 ∧
      (∀ j : Fin N, (x_pole j).im < 0) ∧
      (∀ j : Fin N, tauFComplex E.toNPhaseParams (x_pole j) t = 0) ∧
      (∀ z : ℂ, tauFComplex E.toNPhaseParams z t =
        a₀ * ∏ j : Fin N,
          (Complex.exp (-Complex.I * (E.k : ℂ) * z) -
            Complex.exp (-Complex.I * (E.k : ℂ) * x_pole j))) := by
  obtain ⟨Q, hQdeg, hQ0, hQeval⟩ := equalWavenumber_tauFComplex_eq_eval_poly hE t
  have hcard : Q.roots.card = N := complex_poly_roots_card_eq_natDegree N Q hQdeg
  have hQne : Q ≠ 0 := by intro h0; simp [h0] at hQ0
  let e : Fin N ≃ Fin Q.roots.card := finCongr hcard.symm
  let w_root : Fin N → ℂ := fun j ↦ Q.roots.toList[e j]
  have hw_isRoot (j : Fin N) : Q.IsRoot (w_root j) :=
    (Polynomial.mem_roots hQne).mp ((Multiset.mem_toList).mp (List.getElem_mem _))
  have hw_ne_zero (j : Fin N) : w_root j ≠ 0 := by
    intro h0; have hev := hw_isRoot j; rw [Polynomial.IsRoot, h0] at hev; exact hQ0 hev
  let x_pole : Fin N → ℂ := fun j ↦ Complex.I * Complex.log (w_root j) / (E.k : ℂ)
  have hk_ne : (E.k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.k_ne_zero
  have hexp_x (j : Fin N) :
      Complex.exp (-Complex.I * (E.k : ℂ) * x_pole j) = w_root j := by
    have harg : -Complex.I * (E.k : ℂ) * x_pole j = Complex.log (w_root j) := by
      dsimp only [x_pole]; field_simp [hk_ne]; simp [Complex.I_sq]
    rw [harg, Complex.exp_log (hw_ne_zero j)]
  have htau_zero (j : Fin N) : tauFComplex E.toNPhaseParams (x_pole j) t = 0 := by
    rw [hQeval, hexp_x]; exact hw_isRoot j
  have hprod_eq :
      (Multiset.map (fun a ↦ X - C a) Q.roots).prod =
        ∏ j : Fin N, (X - C (w_root j)) := by
    have hlist : Q.roots = ↑Q.roots.toList := (Multiset.coe_toList Q.roots).symm
    conv_lhs => rw [hlist, Multiset.map_coe, Multiset.prod_coe]
    have hofFn :
        List.map (fun a ↦ X - C a) Q.roots.toList =
          List.ofFn fun i : Fin Q.roots.toList.length ↦ X - C Q.roots.toList[i] := by
      refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have hlen : Q.roots.toList.length = Q.roots.card := Multiset.length_toList _
    rw [hofFn, List.prod_ofFn, ← (e.trans (finCongr hlen.symm)).prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ rfl
  have hQ_fac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hQdeg.symm)
  rw [hprod_eq] at hQ_fac
  refine ⟨Q.leadingCoeff, x_pole, Polynomial.leadingCoeff_ne_zero.mpr hQne,
    fun j ↦ equalWavenumber_tauFComplex_zero_im_neg hE (htau_zero j), htau_zero, ?_⟩
  intro z
  rw [hQeval]
  conv_lhs => rw [← hQ_fac]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, hexp_x]

/-! ### Proposition 4.1 (`(4.2)`–`(4.5)`): Pole ansatz and dynamical ODEs -/

/-- Periodic cotangent pole kernel `\Phi(z) = (k/2)\cot(kz/2)` `(4.2)`. -/
def cotKernel (k : ℝ) (z : ℂ) : ℂ :=
  ((k / 2 : ℝ) : ℂ) * Complex.cos ((k : ℂ) * z / 2) / Complex.sin ((k : ℂ) * z / 2)

theorem cotKernel_def (k : ℝ) (z : ℂ) :
    cotKernel k z =
      ((k / 2 : ℝ) : ℂ) * Complex.cos ((k : ℂ) * z / 2) / Complex.sin ((k : ℂ) * z / 2) := by
  unfold cotKernel; rfl

/-- Complex derivative `\Phi'(z) = -(k^2/4)/\sin^2(kz/2)` of `cotKernel`. -/
def cotKernelDeriv (k : ℝ) (z : ℂ) : ℂ :=
  -((k ^ 2 / 4 : ℝ) : ℂ) / Complex.sin ((k : ℂ) * z / 2) ^ 2

theorem cotKernelDeriv_def (k : ℝ) (z : ℂ) :
    cotKernelDeriv k z = -((k ^ 2 / 4 : ℝ) : ℂ) / Complex.sin ((k : ℂ) * z / 2) ^ 2 := by
  unfold cotKernelDeriv; rfl

/-- Periodic cotangent pole ansatz `u(x) = \beta + {\rm i}\sum_{j=1}^N c_j \Phi(x - x_j)`
`(4.2)`. -/
def periodicPoleAnsatz {N : ℕ} (k β : ℝ) (c x_pole : Fin N → ℂ) (x : ℝ) : ℂ :=
  (β : ℂ) + Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)

theorem periodicPoleAnsatz_def {N : ℕ} (k β : ℝ) (c x_pole : Fin N → ℂ) (x : ℝ) :
    periodicPoleAnsatz k β c x_pole x =
      (β : ℂ) + Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j) := by
  unfold periodicPoleAnsatz; rfl

theorem cotKernel_neg (k : ℝ) (z : ℂ) : cotKernel k (-z) = -cotKernel k z := by
  simp only [cotKernel_def, mul_neg, neg_div, Complex.cos_neg, Complex.sin_neg]; ring

theorem cotKernelDeriv_neg (k : ℝ) (z : ℂ) : cotKernelDeriv k (-z) = cotKernelDeriv k z := by
  simp only [cotKernelDeriv_def, mul_neg, neg_div, Complex.sin_neg, neg_sq]

theorem cotKernel_conj (k : ℝ) (z : ℂ) : star (cotKernel k z) = cotKernel k (star z) := by
  simp only [cotKernel_def, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal,
    Complex.conj_ofNat, ← Complex.cos_conj, ← Complex.sin_conj]

theorem cotKernelDeriv_eq_neg_sq {k : ℝ} {z : ℂ}
    (hsin : Complex.sin ((k : ℂ) * z / 2) ≠ 0) :
    cotKernelDeriv k z = -((k / 2 : ℝ) : ℂ) ^ 2 - (cotKernel k z) ^ 2 := by
  rw [cotKernelDeriv_def, cotKernel_def]
  have hpyth := Complex.sin_sq_add_cos_sq ((k : ℂ) * z / 2)
  push_cast; field_simp [hsin]; linear_combination (4 * (k : ℂ) ^ 2) * hpyth

theorem cotKernel_add_sub_mul {k : ℝ} {z a b : ℂ}
    (hza : Complex.sin ((k : ℂ) * (z - a) / 2) ≠ 0)
    (hzb : Complex.sin ((k : ℂ) * (z - b) / 2) ≠ 0)
    (hab : Complex.sin ((k : ℂ) * (a - b) / 2) ≠ 0) :
    cotKernel k (z - a) * cotKernel k (z - b) =
      -((k / 2 : ℝ) : ℂ) ^ 2 +
        cotKernel k (a - b) * (cotKernel k (z - a) - cotKernel k (z - b)) := by
  rw [cotKernel_def, cotKernel_def, cotKernel_def]
  set A := (k : ℂ) * (z - a) / 2
  set B := (k : ℂ) * (z - b) / 2
  have hAB : (k : ℂ) * (a - b) / 2 = B - A := by dsimp [A, B]; ring
  have hab' : Complex.sin (B - A) ≠ 0 := by rw [← hAB]; exact hab
  rw [hAB, Complex.sin_sub B A, Complex.cos_sub B A]
  rw [Complex.sin_sub B A, mul_comm (Complex.sin B) (Complex.cos A)] at hab'
  have hab'' : Complex.cos A * Complex.sin B - Complex.cos B * Complex.sin A ≠ 0 := hab'
  rw [mul_comm (Complex.sin B) (Complex.cos A)]
  clear hab'
  generalize hA_eq : A = uA at hza hab'' ⊢
  generalize hB_eq : B = uB at hzb hab'' ⊢
  set D := Complex.cos uA * Complex.sin uB - Complex.cos uB * Complex.sin uA
  have hD : D ≠ 0 := hab''
  push_cast
  field_simp [hza, hzb, hD]
  dsimp [D]
  ring

theorem cotKernel_addition_deriv_identity {k : ℝ} {a b : ℂ}
    (ha : Complex.sin ((k : ℂ) * a / 2) ≠ 0)
    (hb : Complex.sin ((k : ℂ) * b / 2) ≠ 0)
    (hab : Complex.sin ((k : ℂ) * (a + b) / 2) ≠ 0) :
    (cotKernel k (a + b) - cotKernel k a) * cotKernelDeriv k b -
      (cotKernel k (a + b) - cotKernel k b) * cotKernelDeriv k a = 0 := by
  have hnb : Complex.sin ((k : ℂ) * (0 - -b) / 2) ≠ 0 := by
    simpa [sub_neg_eq_add] using hb
  have hmul := cotKernel_add_sub_mul (k := k) (z := a) (a := 0) (b := -b)
    (by simpa using ha) (by simpa [sub_neg_eq_add] using hab) hnb
  simp only [sub_zero, sub_neg_eq_add, zero_add] at hmul
  rw [cotKernelDeriv_eq_neg_sq ha, cotKernelDeriv_eq_neg_sq hb]
  linear_combination (cotKernel k a - cotKernel k b) * hmul

theorem neg_eight_mul_cotKernel_mul_cotKernelDeriv (k : ℝ) (z : ℂ) :
    -8 * cotKernel k z * cotKernelDeriv k z =
      ((k ^ 3 : ℝ) : ℂ) * Complex.cos ((k : ℂ) * z / 2) /
        Complex.sin ((k : ℂ) * z / 2) ^ 3 := by
  rw [cotKernel_def, cotKernelDeriv_def]; push_cast; ring

theorem hasDerivAt_cotKernel {k : ℝ} {z : ℂ}
    (hsin : Complex.sin ((k : ℂ) * z / 2) ≠ 0) :
    HasDerivAt (cotKernel k) (cotKernelDeriv k z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w / 2) ((k : ℂ) / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul (k : ℂ)).div_const (2 : ℂ)
  have hdiv := ((hlin.ccos.const_mul ((k / 2 : ℝ) : ℂ)).div hlin.csin hsin)
  have hpyth := Complex.sin_sq_add_cos_sq ((k : ℂ) * z / 2)
  convert hdiv using 1
  · ext w; simp [cotKernel_def]
  · rw [cotKernelDeriv_def]; push_cast; field_simp [hsin]
    linear_combination (4 * (k : ℂ) ^ 2) * hpyth

theorem hasDerivAt_cotKernelDeriv {k : ℝ} {z : ℂ}
    (hsin : Complex.sin ((k : ℂ) * z / 2) ≠ 0) :
    HasDerivAt (cotKernelDeriv k)
      (2 * (cotKernel k z) ^ 3 + ((k ^ 2 / 2 : ℝ) : ℂ) * cotKernel k z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w / 2) ((k : ℂ) / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul (k : ℂ)).div_const (2 : ℂ)
  have hsin_sq := hlin.csin.pow 2
  have hdiv := (hasDerivAt_const z (-((k ^ 2 / 4 : ℝ) : ℂ))).div hsin_sq (pow_ne_zero 2 hsin)
  have hpyth := Complex.sin_sq_add_cos_sq ((k : ℂ) * z / 2)
  convert hdiv using 1
  · ext w; simp [cotKernelDeriv_def]
  · simp only [Pi.pow_apply]
    rw [cotKernel_def]; push_cast; field_simp [hsin]
    linear_combination (4 * (k : ℂ) ^ 3 * Complex.cos ((k : ℂ) * z / 2)) * hpyth

theorem eventually_sin_half_mul_ne_zero {k : ℝ} (hk : k ≠ 0) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, Complex.sin ((k : ℂ) * w / 2) ≠ 0 := by
  have hk_ne : (k : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hk) two_ne_zero
  have hlin : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w / 2) ((k : ℂ) / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (k : ℂ)).div_const (2 : ℂ)
  have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin ((k : ℂ) * w / 2)) ((k : ℂ) / 2) 0 := by
    simpa using hlin.csin
  have hslope : Tendsto (fun w : ℂ ↦ Complex.sin ((k : ℂ) * w / 2) / w) (𝓝[≠] 0)
      (𝓝 ((k : ℂ) / 2)) := by
    simpa [slope_def_field, div_eq_mul_inv, mul_comm] using hsin.tendsto_slope_zero
  filter_upwards [self_mem_nhdsWithin, hslope.eventually_ne hk_ne] with w _ hratio h0
  simp [h0] at hratio

theorem tendsto_mul_cotKernel_zero {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun w : ℂ ↦ w * cotKernel k w) (𝓝[≠] 0) (𝓝 1) := by
  have hk_ne : (k : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hk) two_ne_zero
  have hlin : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w / 2) ((k : ℂ) / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (k : ℂ)).div_const (2 : ℂ)
  have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin ((k : ℂ) * w / 2)) ((k : ℂ) / 2) 0 := by
    simpa using hlin.csin
  have hslope : Tendsto (fun w : ℂ ↦ Complex.sin ((k : ℂ) * w / 2) / w) (𝓝[≠] 0)
      (𝓝 ((k : ℂ) / 2)) := by
    simpa [slope_def_field, div_eq_mul_inv, mul_comm] using hsin.tendsto_slope_zero
  have hcos : Tendsto (fun w : ℂ ↦ ((k / 2 : ℝ) : ℂ) * Complex.cos ((k : ℂ) * w / 2))
      (𝓝[≠] 0) (𝓝 ((k : ℂ) / 2)) := by
    have hc : Continuous (fun w : ℂ ↦ ((k / 2 : ℝ) : ℂ) * Complex.cos ((k : ℂ) * w / 2)) := by
      fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    convert h0 using 2; simp
  have hdiv := hcos.div hslope hk_ne
  rw [div_self hk_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Pi.div_apply]; rw [cotKernel_def]; field_simp [hw]

theorem tendsto_sq_mul_cotKernelDeriv_zero {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun w : ℂ ↦ w ^ 2 * cotKernelDeriv k w) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hmul := (tendsto_mul_cotKernel_zero hk).pow 2
  rw [one_pow] at hmul
  have hconst : Tendsto (fun w : ℂ ↦ -((k / 2 : ℝ) : ℂ) ^ 2 * w ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ ↦ -((k / 2 : ℝ) : ℂ) ^ 2 * w ^ 2) := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    convert h0 using 2; simp
  have hsub := hconst.sub hmul
  rw [zero_sub] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_sin_half_mul_ne_zero hk] with w hsin
  rw [cotKernelDeriv_eq_neg_sq hsin]; ring

theorem tendsto_cube_mul_cotKernel_cube_zero {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun w : ℂ ↦ w ^ 3 * (cotKernel k w) ^ 3) (𝓝[≠] 0) (𝓝 1) := by
  have h := (tendsto_mul_cotKernel_zero hk).pow 3
  rw [one_pow] at h
  refine h.congr fun w ↦ by ring

theorem sin_half_mul_ne_zero_of_im_ne_zero {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hz : z.im ≠ 0) :
    Complex.sin ((k : ℂ) * z / 2) ≠ 0 := by
  intro hsin
  obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hsin
  have him := congr_arg Complex.im hn
  simp only [Complex.mul_im, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.intCast_im, mul_zero] at him
  have him2 : k * z.im = 0 := by linarith
  exact hz ((mul_eq_zero.mp him2).resolve_left hk)

/-- Residue-interaction amplitude
`A_j = {\rm i}\beta c_j + c_j \sum_{l=1}^N c_l^* \Phi(x_j - x_l^*)` appearing in `(4.5)`
(`A_j = {\rm i}`). -/
def poleAmpA {N : ℕ} (k β : ℝ) (c x_pole : Fin N → ℂ) (j : Fin N) : ℂ :=
  Complex.I * (β : ℂ) * c j +
    c j * ∑ l : Fin N, star (c l) * cotKernel k (x_pole j - star (x_pole l))

theorem poleAmpA_def {N : ℕ} (k β : ℝ) (c x_pole : Fin N → ℂ) (j : Fin N) :
    poleAmpA k β c x_pole j =
      Complex.I * (β : ℂ) * c j +
        c j * ∑ l : Fin N, star (c l) * cotKernel k (x_pole j - star (x_pole l)) := by
  unfold poleAmpA; rfl

/-- Constraint `(4.5)` is equivalent to `poleAmpA k β c x_pole j = Complex.I`. -/
theorem poleAmpA_eq_I_iff_4_5 {N : ℕ} (k β : ℝ) (c x_pole : Fin N → ℂ) (j : Fin N) :
    poleAmpA k β c x_pole j = Complex.I ↔
      1 - (β : ℂ) * c j +
        Complex.I * c j *
          ∑ l : Fin N, cotKernel k (x_pole j - star (x_pole l)) * star (c l) = 0 := by
  rw [poleAmpA_def]
  have hsum :
      (∑ l : Fin N, star (c l) * cotKernel k (x_pole j - star (x_pole l))) =
        ∑ l : Fin N, cotKernel k (x_pole j - star (x_pole l)) * star (c l) :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hsum]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination Complex.I * h + (1 - (β : ℂ) * c j) * hI2
  · linear_combination -Complex.I * h +
      (c j * ∑ l : Fin N, cotKernel k (x_pole j - star (x_pole l)) * star (c l)) * hI2

/-- Partial-fraction decomposition of `|u(x)|^2` for `u(x) = periodicPoleAnsatz k β c x_pole x`
into upper-half-plane analytic (`{\rm Im}\,x_j < 0`) and lower-half-plane analytic
(`{\rm Im}\,x_j^* > 0`) cotangent poles. -/
theorem normSq_periodicPoleAnsatz_eq {N : ℕ} {k β : ℝ} (hk : k ≠ 0)
    (c x_pole : Fin N → ℂ) (him : ∀ j : Fin N, (x_pole j).im < 0) (x : ℝ) :
    (Complex.normSq (periodicPoleAnsatz k β c x_pole x) : ℂ) =
      ((β : ℂ) ^ 2 -
        ((k / 2 : ℝ) : ℂ) ^ 2 * (∑ j : Fin N, c j) * (∑ l : Fin N, star (c l))) +
      ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernel k ((x : ℂ) - x_pole j) +
      ∑ l : Fin N, star (poleAmpA k β c x_pole l) * cotKernel k ((x : ℂ) - star (x_pole l)) := by
  have hstar_u :
      star (periodicPoleAnsatz k β c x_pole x) =
        (β : ℂ) -
          Complex.I * ∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l)) := by
    rw [periodicPoleAnsatz_def]
    have hI : star Complex.I = -Complex.I := by simp
    have hβ : star (β : ℂ) = (β : ℂ) := by simp
    have hrx : star (x : ℂ) = (x : ℂ) := by simp
    simp only [star_add, star_mul, star_sum, star_sub, cotKernel_conj, hI, hβ, hrx]
    simp_rw [mul_comm (cotKernel _ _) (star (c _))]
    ring
  have hnorm :
      (Complex.normSq (periodicPoleAnsatz k β c x_pole x) : ℂ) =
        star (periodicPoleAnsatz k β c x_pole x) * periodicPoleAnsatz k β c x_pole x := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [hnorm, hstar_u, periodicPoleAnsatz_def]
  have hpf (j l : Fin N) :
      cotKernel k ((x : ℂ) - x_pole j) * cotKernel k ((x : ℂ) - star (x_pole l)) =
        -((k / 2 : ℝ) : ℂ) ^ 2 +
          cotKernel k (x_pole j - star (x_pole l)) *
            (cotKernel k ((x : ℂ) - x_pole j) - cotKernel k ((x : ℂ) - star (x_pole l))) := by
    refine cotKernel_add_sub_mul ?_ ?_ ?_
    · exact sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [Complex.sub_im]; linarith [him j])
    · exact sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [Complex.sub_im]; linarith [him l])
    · exact sin_half_mul_ne_zero_of_im_ne_zero hk
        (by simp [Complex.sub_im]; linarith [him j, him l])
  have hprod_sum :
      (Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)) *
        (-Complex.I * ∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l))) =
      -((k / 2 : ℝ) : ℂ) ^ 2 * (∑ j : Fin N, c j) * (∑ l : Fin N, star (c l)) +
      ∑ j : Fin N,
        (c j * ∑ l : Fin N, star (c l) * cotKernel k (x_pole j - star (x_pole l))) *
          cotKernel k ((x : ℂ) - x_pole j) +
      ∑ l : Fin N,
        star (c l * ∑ j : Fin N, star (c j) * cotKernel k (x_pole l - star (x_pole j))) *
          cotKernel k ((x : ℂ) - star (x_pole l)) := by
    have hI : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
    have hs0 :
        (Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)) *
          (-Complex.I * ∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l))) =
        ∑ j : Fin N, ∑ l : Fin N,
          c j * star (c l) *
            (cotKernel k ((x : ℂ) - x_pole j) * cotKernel k ((x : ℂ) - star (x_pole l))) := by
      have hfac :
          (Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)) *
            (-Complex.I * ∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l))) =
          (Complex.I * -Complex.I) *
            ((∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)) *
              (∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l)))) := by ring
      rw [hfac, hI, one_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hs0]
    have hs_pf :
        (∑ j : Fin N, ∑ l : Fin N,
          c j * star (c l) *
            (cotKernel k ((x : ℂ) - x_pole j) * cotKernel k ((x : ℂ) - star (x_pole l)))) =
        ∑ j : Fin N, ∑ l : Fin N,
          (-((k / 2 : ℝ) : ℂ) ^ 2 * c j * star (c l) +
            c j * star (c l) * cotKernel k (x_pole j - star (x_pole l)) *
              cotKernel k ((x : ℂ) - x_pole j) -
            c j * star (c l) * cotKernel k (x_pole j - star (x_pole l)) *
              cotKernel k ((x : ℂ) - star (x_pole l))) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hpf j l]; ring
    rw [hs_pf]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 :
        (∑ j : Fin N, ∑ l : Fin N, -((k / 2 : ℝ) : ℂ) ^ 2 * c j * star (c l)) =
          -((k / 2 : ℝ) : ℂ) ^ 2 * (∑ j : Fin N, c j) * (∑ l : Fin N, star (c l)) := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hs2 :
        (∑ j : Fin N, ∑ l : Fin N,
          c j * star (c l) * cotKernel k (x_pole j - star (x_pole l)) *
            cotKernel k ((x : ℂ) - x_pole j)) =
        ∑ j : Fin N,
          (c j * ∑ l : Fin N, star (c l) * cotKernel k (x_pole j - star (x_pole l))) *
            cotKernel k ((x : ℂ) - x_pole j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hs3 :
        -(∑ j : Fin N, ∑ l : Fin N,
          c j * star (c l) * cotKernel k (x_pole j - star (x_pole l)) *
            cotKernel k ((x : ℂ) - star (x_pole l))) =
        ∑ l : Fin N,
          star (c l * ∑ j : Fin N, star (c j) * cotKernel k (x_pole l - star (x_pole j))) *
            cotKernel k ((x : ℂ) - star (x_pole l)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [star_mul, star_sum, star_star, cotKernel_conj, star_sub]
      rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hneg : cotKernel k (star (x_pole l) - x_pole j) =
          -cotKernel k (x_pole j - star (x_pole l)) := by
        rw [← cotKernel_neg]; congr 1; ring
      rw [hneg]; ring
    rw [hs1, hs2, sub_eq_add_neg, hs3]
  have hexpand :
      ((β : ℂ) - Complex.I * ∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l))) *
        ((β : ℂ) + Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)) =
      (β : ℂ) ^ 2 +
        (Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)) *
          (-Complex.I * ∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l))) +
        ∑ j : Fin N, (Complex.I * (β : ℂ) * c j) * cotKernel k ((x : ℂ) - x_pole j) +
        ∑ l : Fin N,
          star (Complex.I * (β : ℂ) * c l) * cotKernel k ((x : ℂ) - star (x_pole l)) := by
    have h1 :
        (β : ℂ) * (Complex.I * ∑ j : Fin N, c j * cotKernel k ((x : ℂ) - x_pole j)) =
          ∑ j : Fin N, (Complex.I * (β : ℂ) * c j) * cotKernel k ((x : ℂ) - x_pole j) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        -(Complex.I * ∑ l : Fin N, star (c l) * cotKernel k ((x : ℂ) - star (x_pole l))) *
          (β : ℂ) =
          ∑ l : Fin N,
            star (Complex.I * (β : ℂ) * c l) * cotKernel k ((x : ℂ) - star (x_pole l)) := by
      have hI : star Complex.I = -Complex.I := by simp
      have hβ : star (β : ℂ) = (β : ℂ) := by simp
      simp only [star_mul, hI, hβ]
      rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    linear_combination h1 + h2
  rw [hexpand, hprod_sum]
  simp only [poleAmpA_def, star_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Spatial derivative `(|u|^2)_x` of the periodic pole ansatz `(4.2)`. -/
theorem hasDerivAt_normSq_periodicPoleAnsatz {N : ℕ} {k β : ℝ} (hk : k ≠ 0)
    (c x_pole : Fin N → ℂ) (him : ∀ j : Fin N, (x_pole j).im < 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.normSq (periodicPoleAnsatz k β c x_pole y) : ℂ))
      (∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((x : ℂ) - x_pole j) +
        ∑ l : Fin N, star (poleAmpA k β c x_pole l) * cotKernelDeriv k ((x : ℂ) - star (x_pole l)))
      x := by
  have hfn :
      (fun y : ℝ ↦ (Complex.normSq (periodicPoleAnsatz k β c x_pole y) : ℂ)) =
        fun y : ℝ ↦
          ((β : ℂ) ^ 2 -
            ((k / 2 : ℝ) : ℂ) ^ 2 * (∑ j : Fin N, c j) * (∑ l : Fin N, star (c l))) +
          ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernel k ((y : ℂ) - x_pole j) +
          ∑ l : Fin N, star (poleAmpA k β c x_pole l) * cotKernel k ((y : ℂ) - star (x_pole l)) :=
    funext (normSq_periodicPoleAnsatz_eq hk c x_pole him)
  rw [hfn]
  have hd_ofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
    HasDerivAt.ofReal_comp (hasDerivAt_id x)
  have hd1 :
      HasDerivAt
        (fun y : ℝ ↦ ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernel k ((y : ℂ) - x_pole j))
        (∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((x : ℂ) - x_pole j)) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hsin : Complex.sin ((k : ℂ) * ((x : ℂ) - x_pole j) / 2) ≠ 0 :=
      sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [Complex.sub_im]; linarith [him j])
    simpa [Function.comp_def, smul_eq_mul] using
      ((hasDerivAt_cotKernel hsin).scomp x (hd_ofReal.sub_const (x_pole j))).const_mul
        (poleAmpA k β c x_pole j)
  have hd2 :
      HasDerivAt
        (fun y : ℝ ↦
          ∑ l : Fin N, star (poleAmpA k β c x_pole l) * cotKernel k ((y : ℂ) - star (x_pole l)))
        (∑ l : Fin N,
          star (poleAmpA k β c x_pole l) * cotKernelDeriv k ((x : ℂ) - star (x_pole l))) x := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    have hsin : Complex.sin ((k : ℂ) * ((x : ℂ) - star (x_pole l)) / 2) ≠ 0 :=
      sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [Complex.sub_im]; linarith [him l])
    simpa [Function.comp_def, smul_eq_mul] using
      ((hasDerivAt_cotKernel hsin).scomp x (hd_ofReal.sub_const (star (x_pole l)))).const_mul
        (star (poleAmpA k β c x_pole l))
  simpa using ((hasDerivAt_const x _).fun_add hd1).fun_add hd2

/-- Positive-frequency Fourier series of `\Phi(x - a)` when `k > 0` and `{\rm Im}\,a < 0`:
`\Phi(x - a) = -{\rm i}(k/2) - {\rm i}k \sum_{n=0}^\infty e^{{\rm i}(n+1)k(x - a)}`. -/
theorem cotKernel_tsum_fourier_of_im_neg {k : ℝ} (hk : 0 < k) {a : ℂ} (ha : a.im < 0) (x : ℝ) :
    cotKernel k ((x : ℂ) - a) =
      -Complex.I * ((k / 2 : ℝ) : ℂ) -
        Complex.I * (k : ℂ) *
          ∑' n : ℕ, Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - a)) := by
  let q : ℂ := Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - a))
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hcot :
      cotKernel k ((x : ℂ) - a) =
        ((k / 2 : ℝ) : ℂ) * ((q + 1) / (Complex.I * (1 - q))) := by
    rw [cotKernel_def, mul_div_assoc]
    congr 1
    change Complex.cot ((k : ℂ) * ((x : ℂ) - a) / 2) = _
    rw [Complex.cot_eq_exp_ratio]
    have h2 : 2 * Complex.I * ((k : ℂ) * ((x : ℂ) - a) / 2) =
        Complex.I * (k : ℂ) * ((x : ℂ) - a) := by ring
    rw [h2]
  have hgeom : (1 - q)⁻¹ = ∑' n : ℕ, q ^ n := (tsum_geometric_of_norm_lt_one hq_norm).symm
  have hseries :
      (∑' n : ℕ, Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - a))) =
        q * ∑' n : ℕ, q ^ n := by
    have hq_pow (n : ℕ) :
        q ^ (n + 1) = Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - a)) := by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [← hq_pow, pow_succ']; exact tsum_mul_left
  have h1q : 1 - q ≠ 0 := by
    intro h0; have hq1 : q = 1 := (sub_eq_zero.mp h0).symm
    rw [hq1, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm
  rw [hcot, hseries, ← hgeom]; push_cast
  field_simp [h1q, Complex.I_ne_zero]
  linear_combination ((k : ℂ) * (q + 1)) * Complex.I_sq

/-- Negative-frequency Fourier series of `\Phi(x - a)` when `k > 0` and `{\rm Im}\,a > 0`:
`\Phi(x - a) = {\rm i}(k/2) + {\rm i}k \sum_{n=0}^\infty e^{-{\rm i}(n+1)k(x - a)}`. -/
theorem cotKernel_tsum_fourier_of_im_pos {k : ℝ} (hk : 0 < k) {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    cotKernel k ((x : ℂ) - a) =
      Complex.I * ((k / 2 : ℝ) : ℂ) +
        Complex.I * (k : ℂ) *
          ∑' n : ℕ, Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - a)) := by
  have h := congr_arg star (cotKernel_tsum_fourier_of_im_neg hk (by simp [ha] : (star a).im < 0) x)
  have htsum :
      star (∑' n : ℕ,
        Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - star a))) =
      ∑' n : ℕ,
        Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - a)) := by
    rw [Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_natCast,
      Complex.conj_ofReal, ← Complex.star_def, star_star]
  have h_lhs : star (cotKernel k ((x : ℂ) - star a)) = cotKernel k ((x : ℂ) - a) := by
    rw [cotKernel_conj, star_sub, star_star]
    simp
  have hI : star Complex.I = -Complex.I := by simp
  have hk2 : star ((k / 2 : ℝ) : ℂ) = ((k / 2 : ℝ) : ℂ) := by simp
  have hk1 : star (k : ℂ) = (k : ℂ) := by simp
  simp only [h_lhs, star_sub, star_neg, star_mul, hI, hk2, hk1, htsum] at h
  linear_combination h


end

end

end Papers.arxiv_2302_05108
