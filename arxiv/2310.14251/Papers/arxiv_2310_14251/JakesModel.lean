module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Jakes Spatial Correlation Model and Spectral Channel Synthesis

This module formalizes under standard Lean axioms the Jakes spatial correlation matrix across
fluid antenna system (FAS) ports, its symmetry, positive semidefiniteness via the Jacobi--Anger
integral representation, strict positive definiteness for nontrivial port spacings and apertures,
and the spectral channel synthesis of correlated circularly symmetric complex Gaussian port
channels from Section 2 (eqs. (1)–(2) and (5)–(6)) of Zheng et al.,
"FAS-assisted NOMA Short-Packet Communication Systems" (`arXiv:2310.14251v1`).

## Main declarations

- `jakesWaveNumber`, `jakesCorrelationEntry`, `jakesCorrelationMatrix`: spatial correlation entries
  $J_{m,n} = \sigma^2 J_0(2\pi(m-n)W/(N-1))$ and the $N \times N$ correlation matrix $\mathbf{J}$,
  with `_def`, `_apply`, diagonal, parity, and uniform entry-bound lemmas.
- `jakesCorrelationMatrix_isSymm`, `jakesCorrelationMatrix_isHermitian`: symmetry of $\mathbf{J}$.
- `jakesCorrelationMatrix_quadForm_eq_integral`, `jakesCorrelationMatrix_posSemidef`: exact
  angular quadratic-form identity $c^T \mathbf{J} c = \frac{\sigma^2}{2\pi} \int_0^{2\pi}
  |\sum_m c_m e^{i\alpha m \cos\theta}|^2\,d\theta$ and positive semidefiniteness of $\mathbf{J}$.
- `jakesCorrelationMatrix_posDef`, `jakesCorrelationMatrix_det_pos`,
  `jakesCorrelationMatrix_isUnit`: strict positive definiteness, determinant positivity, and
  invertibility of $\mathbf{J}$ for $\sigma \ne 0$, $W > 0$, and $N \ge 1$.
- `jakesSynthChannel`, `map_jakesSynthChannel_properComplexGaussianMeasure`,
  `hasLaw_jakesSynthChannel`, `exists_jakesSynthChannel_eq_properComplexGaussianMeasure`:
  spectral synthesis $g_n = \sum_{m=1}^N u_{n,m}\sqrt{\lambda_m}\omega_m$ from standard proper
  complex Gaussian innovations $\omega \sim \mathcal{CN}(0, \mathbf{I}_N)$ to
  $g \sim \mathcal{CN}(0, \mathbf{J})$, together with existence of a unitary eigendecomposition
  synthesis for every real positive-semidefinite covariance matrix.
- `properComplexGaussianMeasure_sup_norm_lt_eq`, `properComplexGaussianMeasure_sup_norm_le_eq`:
  equivalence between the maximum port-magnitude distribution $\max_n |g_n|$ and the rectangular
  port-magnitude probability under $\mathcal{CN}(0, \mathbf{J})$.

## Source correspondence

`CL2023-FAS-URLLC-v2.tex` (Section 2):
- Eq. `\eqref{q1}`: `jakesCorrelationEntry`, `jakesCorrelationEntry_def`.
- Eq. `\eqref{q2}`: `jakesCorrelationMatrix`, `jakesCorrelationMatrix_def`,
  `jakesCorrelationMatrix_apply`, `jakesCorrelationMatrix_isSymm`,
  `jakesCorrelationMatrix_posSemidef`, `jakesCorrelationMatrix_posDef`.
- Eqs. `\eqref{q5}`–`\eqref{q6}`: `jakesSynthChannel`, `jakesSynthChannel_def`,
  `jakesSynthChannel_apply`, `map_jakesSynthChannel_properComplexGaussianMeasure`,
  `hasLaw_jakesSynthChannel`, `exists_jakesSynthChannel_eq_properComplexGaussianMeasure`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Matrix
open scoped BigOperators ComplexOrder Matrix Real Topology

namespace Papers.arxiv_2310_14251

/-! ### Jakes Spatial Correlation Entry and Matrix -/

/-- Normalized spatial wavenumber $\alpha = \frac{2\pi W}{N - 1}$ for $N \ge 2$ ports over an
aperture of $W$ wavelengths, set to $0$ when $N \le 1$. -/
@[expose] def jakesWaveNumber (W : ℝ) (N : ℕ) : ℝ :=
  if N ≤ 1 then 0 else 2 * Real.pi * W / ((N : ℝ) - 1)

/-- Unfolding lemma for `jakesWaveNumber`. -/
theorem jakesWaveNumber_def (W : ℝ) (N : ℕ) :
    jakesWaveNumber W N = if N ≤ 1 then 0 else 2 * Real.pi * W / ((N : ℝ) - 1) := rfl

/-- When `N ≤ 1`, `jakesWaveNumber W N = 0`. -/
theorem jakesWaveNumber_of_le_one (W : ℝ) {N : ℕ} (hN : N ≤ 1) :
    jakesWaveNumber W N = 0 := by
  simp [jakesWaveNumber_def, hN]

/-- When `2 ≤ N`, `jakesWaveNumber W N = 2 * π * W / (N - 1)`. -/
theorem jakesWaveNumber_of_two_le (W : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    jakesWaveNumber W N = 2 * Real.pi * W / ((N : ℝ) - 1) := by
  simp [jakesWaveNumber_def, show ¬ N ≤ 1 by omega]

/-- Positivity of `jakesWaveNumber W N` when `0 < W` and `2 ≤ N`. -/
theorem jakesWaveNumber_pos {W : ℝ} (hW : 0 < W) {N : ℕ} (hN : 2 ≤ N) :
    0 < jakesWaveNumber W N := by
  rw [jakesWaveNumber_of_two_le W hN]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  positivity

/-- Jakes spatial correlation between ports `m` and `n` of an `N`-port fluid antenna over a
normalized linear aperture `W` with large-scale fading variance `σ ^ 2`:
$J_{m,n} = \sigma^2 J_0\!\left(\frac{2\pi(m-n)W}{N-1}\right)$. -/
@[expose] def jakesCorrelationEntry (σ W : ℝ) (N : ℕ) (m n : Fin N) : ℝ :=
  σ ^ 2 * Real.besselJ 0
    (if N ≤ 1 then 0 else 2 * Real.pi * ((m : ℝ) - (n : ℝ)) * W / ((N : ℝ) - 1))

/-- Unfolding lemma for `jakesCorrelationEntry`. -/
theorem jakesCorrelationEntry_def (σ W : ℝ) (N : ℕ) (m n : Fin N) :
    jakesCorrelationEntry σ W N m n =
      σ ^ 2 * Real.besselJ 0
        (if N ≤ 1 then 0 else 2 * Real.pi * ((m : ℝ) - (n : ℝ)) * W / ((N : ℝ) - 1)) := rfl

/-- The Bessel argument in `jakesCorrelationEntry` equals `jakesWaveNumber W N * (m - n)`. -/
theorem jakesCorrelationEntry_eq_waveNumber (σ W : ℝ) (N : ℕ) (m n : Fin N) :
    jakesCorrelationEntry σ W N m n =
      σ ^ 2 * Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) := by
  rw [jakesCorrelationEntry_def, jakesWaveNumber_def]
  split_ifs
  · simp
  · congr 2
    ring

/-- Diagonal entries of the Jakes correlation kernel equal `σ ^ 2`. -/
@[simp, grind =]
theorem jakesCorrelationEntry_self (σ W : ℝ) (N : ℕ) (m : Fin N) :
    jakesCorrelationEntry σ W N m m = σ ^ 2 := by
  simp [jakesCorrelationEntry_def]

/-- For `N ≤ 1`, every entry of the Jakes correlation kernel equals `σ ^ 2`. -/
theorem jakesCorrelationEntry_of_le_one (σ W : ℝ) {N : ℕ} (hN : N ≤ 1) (m n : Fin N) :
    jakesCorrelationEntry σ W N m n = σ ^ 2 := by
  simp [jakesCorrelationEntry_def, hN]

/-- Explicit Jakes correlation formula when `2 ≤ N`. -/
theorem jakesCorrelationEntry_of_two_le (σ W : ℝ) {N : ℕ} (hN : 2 ≤ N) (m n : Fin N) :
    jakesCorrelationEntry σ W N m n =
      σ ^ 2 * Real.besselJ 0 (2 * Real.pi * ((m : ℝ) - (n : ℝ)) * W / ((N : ℝ) - 1)) := by
  simp [jakesCorrelationEntry_def, show ¬ N ≤ 1 by omega]

/-- Symmetry of the Jakes correlation kernel under swapping port indices
(`Real.even_besselJ_zero`). -/
theorem jakesCorrelationEntry_swap (σ W : ℝ) (N : ℕ) (m n : Fin N) :
    jakesCorrelationEntry σ W N m n = jakesCorrelationEntry σ W N n m := by
  rw [jakesCorrelationEntry_eq_waveNumber, jakesCorrelationEntry_eq_waveNumber]
  congr 1
  have hneg : jakesWaveNumber W N * ((m : ℝ) - (n : ℝ)) =
      -(jakesWaveNumber W N * ((n : ℝ) - (m : ℝ))) := by ring
  rw [hneg, Real.even_besselJ_zero]

/-- Uniform bound $|J_{m,n}| \le \sigma^2$ for all ports `m, n`. -/
theorem abs_jakesCorrelationEntry_le (σ W : ℝ) (N : ℕ) (m n : Fin N) :
    |jakesCorrelationEntry σ W N m n| ≤ σ ^ 2 := by
  rw [jakesCorrelationEntry_def, abs_mul, abs_of_nonneg (sq_nonneg σ)]
  refine mul_le_of_le_one_right (sq_nonneg σ) ?_
  simpa using Real.abs_besselJ_natCast_le_one 0 _

/-- The $N \times N$ Jakes spatial correlation matrix $\mathbf{J}$. -/
@[expose] def jakesCorrelationMatrix (σ W : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (jakesCorrelationEntry σ W N)

/-- Unfolding lemma for `jakesCorrelationMatrix`. -/
theorem jakesCorrelationMatrix_def (σ W : ℝ) (N : ℕ) :
    jakesCorrelationMatrix σ W N = Matrix.of (jakesCorrelationEntry σ W N) := rfl

/-- Entry evaluation lemma for `jakesCorrelationMatrix`. -/
@[simp, grind =]
theorem jakesCorrelationMatrix_apply (σ W : ℝ) (N : ℕ) (m n : Fin N) :
    jakesCorrelationMatrix σ W N m n = jakesCorrelationEntry σ W N m n := rfl

/-- Diagonal entries of `jakesCorrelationMatrix` equal `σ ^ 2`. -/
theorem jakesCorrelationMatrix_diag (σ W : ℝ) (N : ℕ) (m : Fin N) :
    jakesCorrelationMatrix σ W N m m = σ ^ 2 :=
  jakesCorrelationEntry_self σ W N m

/-! ### Symmetry and Positive Semidefiniteness via Jacobi--Anger Integral -/

/-- The Jakes spatial correlation matrix $\mathbf{J}$ is real symmetric. -/
theorem jakesCorrelationMatrix_isSymm (σ W : ℝ) (N : ℕ) :
    (jakesCorrelationMatrix σ W N).IsSymm := by
  ext m n
  simp [Matrix.transpose_apply, jakesCorrelationEntry_swap]

/-- The Jakes spatial correlation matrix $\mathbf{J}$ is Hermitian. -/
theorem jakesCorrelationMatrix_isHermitian (σ W : ℝ) (N : ℕ) :
    (jakesCorrelationMatrix σ W N).IsHermitian :=
  jakesCorrelationMatrix_isSymm σ W N

private def jakesChar (W : ℝ) (N : ℕ) (m : Fin N) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (jakesWaveNumber W N : ℂ) * (m : ℂ) * (Real.cos θ : ℂ))

private lemma jakesChar_mul_star (W : ℝ) (N : ℕ) (m n : Fin N) (θ : ℝ) :
    jakesChar W N m θ * star (jakesChar W N n θ) =
      Complex.exp (Complex.I * ((jakesWaveNumber W N * ((m : ℝ) - (n : ℝ)) : ℝ) : ℂ) *
        (Real.cos (θ - 0) : ℂ)) := by
  dsimp only [jakesChar]
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, sub_zero]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma intervalIntegral_jakesChar_mul_star (W : ℝ) (N : ℕ) (m n : Fin N) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), jakesChar W N m θ * star (jakesChar W N n θ) =
      2 * Real.pi * (Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) : ℂ) := by
  simp_rw [jakesChar_mul_star]
  exact Real.integral_exp_I_mul_cos_sub (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) 0

private lemma continuous_jakesChar (W : ℝ) (N : ℕ) (m : Fin N) :
    Continuous (jakesChar W N m) := by
  unfold jakesChar
  fun_prop

private lemma continuous_sum_finset {ι α β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] [TopologicalSpace β] (s : Finset ι) (f : ι → β → α)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : IntervalIntegrable (fun θ ↦ ∑ j ∈ s, f j θ) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext θ
      simp
    have h1 : (∫ θ in a..b, f i θ + ∑ j ∈ s, f j θ) =
        (∫ θ in a..b, f i θ) + ∫ θ in a..b, ∑ j ∈ s, f j θ :=
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum
    simp only [Finset.sum_insert hi]
    rw [h1, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Exact Jacobi--Anger quadratic-form identity:
$$c^T \mathbf{J} c = \frac{\sigma^2}{2\pi} \int_0^{2\pi}
  \left|\sum_{m=0}^{N-1} c_m e^{i\alpha m \cos\theta}\right|^2 d\theta.$$ -/
theorem jakesCorrelationMatrix_quadForm_eq_integral (σ W : ℝ) (N : ℕ) (c : Fin N → ℝ) :
    star c ⬝ᵥ (jakesCorrelationMatrix σ W N *ᵥ c) =
      (σ ^ 2 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖∑ m : Fin N, (c m : ℂ) *
            Complex.exp (Complex.I * (jakesWaveNumber W N : ℂ) * (m : ℂ) *
              (Real.cos θ : ℂ))‖ ^ 2 := by
  have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((‖∑ m : Fin N, (c m : ℂ) * jakesChar W N m θ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ m : Fin N, ∑ n : Fin N, (c m : ℂ) * (c n : ℂ) *
        (2 * Real.pi * (Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) : ℂ)) := by
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖∑ m : Fin N, (c m : ℂ) * jakesChar W N m θ‖ ^ 2 : ℝ) : ℂ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ m : Fin N, ∑ n : Fin N,
            (c m : ℂ) * (c n : ℂ) * (jakesChar W N m θ * star (jakesChar W N n θ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def,
        star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
      ring
    rw [hcongr, intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_jakesChar_mul_star]
      · intro n _
        exact ((continuous_const.mul ((continuous_jakesChar W N m).mul
          (continuous_jakesChar W N n).star)).intervalIntegrable _ _)
    · intro m _
      exact (continuous_sum_finset Finset.univ _ fun n _ ↦
        continuous_const.mul ((continuous_jakesChar W N m).mul
          (continuous_jakesChar W N n).star)).intervalIntegrable _ _
  rw [intervalIntegral.integral_ofReal] at hint
  have hreal := congrArg Complex.re hint
  simp only [Complex.ofReal_re, Complex.re_sum] at hreal
  have hterm (m n : Fin N) :
      ((c m : ℂ) * (c n : ℂ) *
        (2 * Real.pi * (Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) : ℂ))).re =
        2 * Real.pi * (c m * (Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) *
          c n)) := by
    have heq : (c m : ℂ) * (c n : ℂ) *
        (2 * Real.pi * (Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) : ℂ)) =
        ((2 * Real.pi * (c m * (Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) *
          c n)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.ofReal_re]
  simp_rw [hterm, ← Finset.mul_sum] at hreal
  have h2pi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hquad : star c ⬝ᵥ (jakesCorrelationMatrix σ W N *ᵥ c) =
      σ ^ 2 * ∑ m : Fin N, ∑ n : Fin N,
        c m * (Real.besselJ 0 (jakesWaveNumber W N * ((m : ℝ) - (n : ℝ))) * c n) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [jakesCorrelationMatrix_apply, jakesCorrelationEntry_eq_waveNumber]
    ring
  dsimp only [jakesChar] at hreal
  rw [hquad, hreal]
  field_simp
  simp only [Finset.mul_sum, mul_assoc]

/-- The Jakes spatial correlation matrix $\mathbf{J}$ is positive semidefinite for all
$\sigma, W \in \mathbb{R}$ and $N \in \mathbb{N}$. -/
theorem jakesCorrelationMatrix_posSemidef (σ W : ℝ) (N : ℕ) :
    (jakesCorrelationMatrix σ W N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨jakesCorrelationMatrix_isHermitian σ W N, fun c ↦ ?_⟩
  rw [jakesCorrelationMatrix_quadForm_eq_integral]
  refine mul_nonneg (div_nonneg (sq_nonneg σ) Real.two_pi_pos.le) ?_
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _

/-! ### Positive Definiteness and Invertibility -/

private lemma eq_zero_on_Icc_of_ae_zero {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hae : f =ᵐ[volume.restrict (Set.Ioc 0 b ∪ Set.Ioc b 0)] 0) :
    ∀ x ∈ Set.Icc 0 b, f x = 0 := by
  rw [Set.Ioc_eq_empty (not_lt.mpr hb.le), Set.union_empty] at hae
  intro x hx
  by_contra hx0
  have hpos : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm hx0)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf) x hpos
  set d := min (δ / 2) (b / 4)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (by linarith)
  have hd_lt_δ : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hd_le_b : d ≤ b / 4 := min_le_right _ _
  let y : ℝ := if x < b / 2 then x + d else x - d
  have hy_mem : y ∈ {z | 0 < f z} ∩ Set.Ioo 0 b := by
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      dsimp only [y]
      split_ifs
      · simpa [abs_of_pos hd_pos] using hd_lt_δ
      · simpa [abs_of_neg (neg_lt_zero.mpr hd_pos)] using hd_lt_δ
    · dsimp only [y]
      split_ifs with hlt
      · exact ⟨by linarith [hx.1], by linarith⟩
      · have hge : b / 2 ≤ x := not_lt.mp hlt
        exact ⟨by linarith, by linarith [hx.2]⟩
  have hmeas_pos : 0 < volume ({z | 0 < f z} ∩ Set.Ioo 0 b) :=
    ((isOpen_lt continuous_const hf).inter isOpen_Ioo).measure_pos volume ⟨y, hy_mem⟩
  have hnull : volume ({z | 0 < f z} ∩ Set.Ioc 0 b) = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, ae_iff] at hae
    refine measure_mono_null (fun z hz ↦ ?_) hae
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.zero_apply] at hz ⊢
    exact fun h ↦ hz.1.ne' (h hz.2)
  have hle : volume ({z | 0 < f z} ∩ Set.Ioo 0 b) ≤ volume ({z | 0 < f z} ∩ Set.Ioc 0 b) :=
    measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self)
  exact hmeas_pos.ne' (le_antisymm (hle.trans hnull.le) zero_le)

private lemma coeff_sum_finset {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private lemma infinite_image_cexp_waveNumber_cos {W : ℝ} (hW : 0 < W) {N : ℕ} (hN : 2 ≤ N) :
    Set.Infinite
      ((fun θ : ℝ ↦ Complex.exp (Complex.I * (jakesWaveNumber W N : ℂ) * (Real.cos θ : ℂ))) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  set α := jakesWaveNumber W N
  have hα : 0 < α := jakesWaveNumber_pos hW hN
  set b := min α Real.pi
  have hb : 0 < b := lt_min hα Real.pi_pos
  have hsub : (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) '' Set.Icc 0 b ⊆
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (Real.cos θ : ℂ))) ''
        Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rintro _ ⟨t, ht, rfl⟩
    have hcont : ContinuousOn (fun θ : ℝ ↦ α * Real.cos θ) (Set.Icc 0 Real.pi) := by
      fun_prop
    have hmem : t ∈ Set.Icc (α * Real.cos Real.pi) (α * Real.cos 0) := by
      rw [Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one]
      have htb : t ≤ α := ht.2.trans (min_le_left α Real.pi)
      exact ⟨by linarith [ht.1, hα], htb⟩
    obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc' Real.pi_pos.le hcont hmem
    refine ⟨θ, ⟨hθ_Icc.1, hθ_Icc.2.trans (by linarith [Real.pi_pos])⟩, ?_⟩
    have hc : ((α * Real.cos θ : ℝ) : ℂ) = (t : ℂ) := congrArg Complex.ofReal hθ_eq
    dsimp only
    rw [mul_assoc Complex.I (α : ℂ) (Real.cos θ : ℂ), ← Complex.ofReal_mul, hc]
  refine ((Set.Icc_infinite hb).image ?_).mono hsub
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((t₁ - t₂ : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hk
  have him := congrArg Complex.im hk'
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have ht₁_le : t₁ ≤ Real.pi := ht₁.2.trans (min_le_right α Real.pi)
  have ht₂_le : t₂ ≤ Real.pi := ht₂.2.trans (min_le_right α Real.pi)
  have hk0 : k = 0 := by
    by_contra hk_ne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have habs : 2 * Real.pi ≤ |t₁ - t₂| := by
      rw [him, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
    by_cases hsign : 0 ≤ t₁ - t₂
    · rw [abs_of_nonneg hsign] at habs
      linarith [ht₁_le, ht₂.1, Real.pi_pos]
    · rw [abs_of_neg (not_le.mp hsign)] at habs
      linarith [ht₂_le, ht₁.1, Real.pi_pos]
  subst hk0
  simp at him
  linarith

/-- For $\sigma \ne 0$, $W > 0$, and $N \ge 1$, the Jakes spatial correlation matrix $\mathbf{J}$
is strictly positive definite. -/
theorem jakesCorrelationMatrix_posDef {σ W : ℝ} (hσ : σ ≠ 0) (hW : 0 < W) {N : ℕ} (hN : 1 ≤ N) :
    (jakesCorrelationMatrix σ W N).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨jakesCorrelationMatrix_isHermitian σ W N, fun c hc ↦ ?_⟩
  have hnonneg : 0 ≤ star c ⬝ᵥ (jakesCorrelationMatrix σ W N *ᵥ c) :=
    (jakesCorrelationMatrix_posSemidef σ W N).dotProduct_mulVec_nonneg c
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ hc ?_)
  symm at hzero
  by_cases hN1 : N = 1
  · subst hN1
    ext m
    fin_cases m
    simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Pi.star_apply, star_trivial, jakesCorrelationMatrix_diag] at hzero
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have hc0 : c 0 * c 0 = 0 := by
      have : σ ^ 2 * (c 0 * c 0) = 0 := by linear_combination hzero
      exact (mul_eq_zero.mp this).resolve_left hσ2
    exact mul_self_eq_zero.mp hc0
  · have hN2 : 2 ≤ N := by omega
    rw [jakesCorrelationMatrix_quadForm_eq_integral] at hzero
    have hpref : 0 < σ ^ 2 / (2 * Real.pi) := div_pos (sq_pos_of_ne_zero hσ) Real.two_pi_pos
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ m : Fin N, (c m : ℂ) * jakesChar W N m θ‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hpref.ne'
    have hcont : Continuous fun θ : ℝ ↦ ‖∑ m : Fin N, (c m : ℂ) * jakesChar W N m θ‖ ^ 2 :=
      (continuous_sum_finset Finset.univ _ fun m _ ↦
        continuous_const.mul (continuous_jakesChar W N m)).norm.pow 2
    rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hcont.intervalIntegrable _ _)] at hint0
    have hae : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∑ m : Fin N, (c m : ℂ) * jakesChar W N m θ = 0 := by
      have hce := eq_zero_on_Icc_of_ae_zero Real.two_pi_pos hcont (fun _ ↦ sq_nonneg _) hint0
      intro θ hθ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hce θ hθ))
    let P : Polynomial ℂ := ∑ m : Fin N, Polynomial.monomial (m : ℕ) (c m : ℂ)
    have hP0 : P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot P ?_
      refine (infinite_image_cexp_waveNumber_cos hW hN2).mono ?_
      rintro _ ⟨θ, hθ, rfl⟩
      change (∑ m : Fin N, Polynomial.monomial (m : ℕ) (c m : ℂ)).eval _ = 0
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (hae θ hθ)
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      congr 1
      dsimp only [jakesChar]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    ext m
    have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff (m : ℕ)) hP0
    simp only [P, coeff_sum_finset, Polynomial.coeff_monomial, Finsupp.single_apply,
      Polynomial.coeff_zero, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.ofReal_eq_zero] at hcoeff
    simpa using hcoeff

/-- Positivity of $\det(\mathbf{J})$ for $\sigma \ne 0$, $W > 0$, and $N \ge 1$. -/
theorem jakesCorrelationMatrix_det_pos {σ W : ℝ} (hσ : σ ≠ 0) (hW : 0 < W) {N : ℕ} (hN : 1 ≤ N) :
    0 < (jakesCorrelationMatrix σ W N).det :=
  (jakesCorrelationMatrix_posDef hσ hW hN).det_pos

/-- Invertibility of $\mathbf{J}$ for $\sigma \ne 0$, $W > 0$, and $N \ge 1$. -/
theorem jakesCorrelationMatrix_isUnit {σ W : ℝ} (hσ : σ ≠ 0) (hW : 0 < W) {N : ℕ} (hN : 1 ≤ N) :
    IsUnit (jakesCorrelationMatrix σ W N) :=
  (jakesCorrelationMatrix_posDef hσ hW hN).isUnit

/-! ### Spectral Channel Synthesis and Induced Port-Selection Box Probability -/

/-- Spectral synthesis of correlated complex port channels from i.i.d. standard proper complex
Gaussian variables $\omega \sim \mathcal{CN}(0, \mathbf{I}_N)$ using an eigendecomposition
$\mathbf{J} = \mathbf{U} \mathrm{diag}(\lambda) \mathbf{U}^H$:
$$g_n = \sum_{m=0}^{N-1} u_{n,m} \sqrt{\lambda_m}\, \omega_m.$$ -/
@[expose] def jakesSynthChannel {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ)
    (ω : Fin N → ℂ) (n : Fin N) : ℂ :=
  ∑ m : Fin N, U n m * ((Real.sqrt (lam m) : ℝ) : ℂ) * ω m

/-- Unfolding lemma for `jakesSynthChannel`. -/
theorem jakesSynthChannel_def {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ)
    (ω : Fin N → ℂ) :
    jakesSynthChannel U lam ω =
      fun n ↦ ∑ m : Fin N, U n m * ((Real.sqrt (lam m) : ℝ) : ℂ) * ω m := rfl

/-- Portwise evaluation lemma for `jakesSynthChannel`. -/
@[simp, grind =]
theorem jakesSynthChannel_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ)
    (ω : Fin N → ℂ) (n : Fin N) :
    jakesSynthChannel U lam ω n = ∑ m : Fin N, U n m * ((Real.sqrt (lam m) : ℝ) : ℂ) * ω m := rfl

private def jakesSynthesisMatrix {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  U * Matrix.diagonal (fun m ↦ ((Real.sqrt (lam m) : ℝ) : ℂ))

private lemma jakesSynthChannel_eq_mulVec {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (ω : Fin N → ℂ) :
    jakesSynthChannel U lam ω = jakesSynthesisMatrix U lam *ᵥ ω := by
  ext n
  simp [jakesSynthChannel_apply, jakesSynthesisMatrix, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

private lemma jakesSynthesisMatrix_mul_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    {lam : Fin N → ℝ} (hlam : ∀ m, 0 ≤ lam m) :
    jakesSynthesisMatrix U lam * (jakesSynthesisMatrix U lam)ᴴ =
      U * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Uᴴ := by
  set D : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun m ↦ ((Real.sqrt (lam m) : ℝ) : ℂ))
  have hDH : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDD : D * D = Matrix.diagonal (fun m ↦ (lam m : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext m
    exact_mod_cast Real.mul_self_sqrt (hlam m)
  calc
    jakesSynthesisMatrix U lam * (jakesSynthesisMatrix U lam)ᴴ = (U * D) * (U * D)ᴴ := rfl
    _ = U * D * (Dᴴ * Uᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = U * (D * D) * Uᴴ := by simp only [hDH, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Uᴴ := by rw [hDD]

/-- Pushforward law of `jakesSynthChannel U lam`: when $\omega \sim \mathcal{CN}(0, \mathbf{I}_N)$,
$\lambda_m \ge 0$, and $\mathbf{U} \mathrm{diag}(\lambda) \mathbf{U}^H = \mathbf{J}$, the
synthesized channel vector $g = \mathbf{U}\mathrm{diag}(\sqrt{\lambda})\omega$ has law
$\mathcal{CN}(0, \mathbf{J})$. -/
theorem map_jakesSynthChannel_properComplexGaussianMeasure {N : ℕ}
    (J : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (_hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {lam : Fin N → ℝ} (hlam : ∀ m, 0 ≤ lam m)
    (hdecomp : U * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Uᴴ = J.map Complex.ofReal) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (jakesSynthChannel U lam) =
      TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal) := by
  have hfun : jakesSynthChannel U lam = fun ω ↦ jakesSynthesisMatrix U lam *ᵥ ω + 0 := by
    ext ω
    rw [jakesSynthChannel_eq_mulVec, add_zero]
  rw [hfun, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
    (Matrix.PosSemidef.one (n := Fin N) (R := ℂ)) (jakesSynthesisMatrix U lam) 0]
  simp only [Matrix.mulVec_zero, add_zero, Matrix.mul_one,
    jakesSynthesisMatrix_mul_conjTranspose U hlam, hdecomp]

/-- `HasLaw` form of spectral channel synthesis for random variables on any probability space. -/
theorem hasLaw_jakesSynthChannel {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (_hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {lam : Fin N → ℝ} (hlam : ∀ m, 0 ≤ lam m)
    (hdecomp : U * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Uᴴ = J.map Complex.ofReal)
    {ω : Ω → Fin N → ℂ}
    (hω : ProbabilityTheory.HasLaw ω
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P) :
    ProbabilityTheory.HasLaw (fun x ↦ jakesSynthChannel U lam (ω x))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)) P := by
  have hfun : (fun x ↦ jakesSynthChannel U lam (ω x)) =
      fun x ↦ jakesSynthesisMatrix U lam *ᵥ ω x + 0 := by
    ext x
    rw [jakesSynthChannel_eq_mulVec, add_zero]
  rw [hfun]
  simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_one,
    jakesSynthesisMatrix_mul_conjTranspose U hlam, hdecomp] using
    hω.affine_properComplexGaussianMeasure (Matrix.PosSemidef.one (n := Fin N) (R := ℂ))
      (jakesSynthesisMatrix U lam) 0

/-- Existence of a unitary spectral synthesis representation for any real positive-semidefinite
covariance matrix `J` (in particular, `jakesCorrelationMatrix σ W N`). -/
theorem exists_jakesSynthChannel_eq_properComplexGaussianMeasure {N : ℕ}
    {J : Matrix (Fin N) (Fin N) ℝ} (hJ : J.PosSemidef) :
    ∃ (U : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ),
      U ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      (∀ m, 0 ≤ lam m) ∧
      U * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Uᴴ = J.map Complex.ofReal ∧
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
          (jakesSynthChannel U lam) =
        TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal) := by
  have hH : J.IsHermitian := hJ.isHermitian
  let U₀ : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let U : Matrix (Fin N) (Fin N) ℂ := U₀.map Complex.ofReal
  let lam : Fin N → ℝ := hH.eigenvalues
  have hU₀_orth : U₀ * star U₀ = 1 := by
    simp [U₀]
  have hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hij := congrFun (congrFun hU₀_orth i) j
    simpa [U, U₀, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite Complex.ofReal]
      using congrArg Complex.ofReal hij
  have hlam : ∀ m, 0 ≤ lam m := fun m ↦ by
    dsimp only [lam]
    rw [hH.eigenvalues_eq]
    simpa [RCLike.re_to_real, dotProduct_comm] using
      hJ.dotProduct_mulVec_nonneg (⇑(hH.eigenvectorBasis m))
  have hspec : U₀ * Matrix.diagonal lam * star U₀ = J := by
    have hs := hH.spectral_theorem
    simpa [U₀, lam, Unitary.conjStarAlgAut_apply] using hs.symm
  have hdecomp : U * Matrix.diagonal (fun m ↦ (lam m : ℂ)) * Uᴴ = J.map Complex.ofReal := by
    ext i j
    have hij := congrFun (congrFun hspec i) j
    simpa [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.star_apply] using congrArg Complex.ofReal hij
  exact ⟨U, lam, hU, hlam, hdecomp,
    map_jakesSynthChannel_properComplexGaussianMeasure J U hU hlam hdecomp⟩

/-- Equivalence between the strict threshold event for the maximum port magnitude
$\max_n |g_n| < x$ and the rectangular portwise event $\forall n, |g_n| < x$ under
$\mathcal{CN}(0, \mathbf{J})$. -/
theorem properComplexGaussianMeasure_sup_norm_lt_eq {N : ℕ} [NeZero N]
    (J : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖g n‖) < x} =
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | ∀ n : Fin N, ‖g n‖ < x} := by
  congr 1
  ext g
  simp [Finset.sup'_lt_iff]

/-- Equivalence between the non-strict threshold event for the maximum port magnitude
$\max_n |g_n| \le x$ and the rectangular portwise event $\forall n, |g_n| \le x$ under
$\mathcal{CN}(0, \mathbf{J})$. -/
theorem properComplexGaussianMeasure_sup_norm_le_eq {N : ℕ} [NeZero N]
    (J : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖g n‖) ≤ x} =
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | ∀ n : Fin N, ‖g n‖ ≤ x} := by
  congr 1
  ext g
  simp [Finset.sup'_le_iff]

end Papers.arxiv_2310_14251
