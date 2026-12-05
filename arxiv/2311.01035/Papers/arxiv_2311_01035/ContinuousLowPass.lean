module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gregoratti, Xavier Arteaga, Joaquim
   Broquetas, "Mathematical Properties of the Zadoff-Chu Sequences", arXiv:2311.01035 (v1),
   https://arxiv.org/abs/2311.01035. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01035.Discrete
public import Papers.arxiv_2311_01035.FourierGauss
public import Papers.arxiv_2311_01035.ContinuousChirp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Low-Pass Continuous Zadoff--Chu Signals and Correlations

This module formalizes the time-continuous low-pass (OFDM) Zadoff--Chu (ZC) signal `zcLowPass`
and its continuous autocorrelation and cross-correlation `zcLowPassCorr` from Section 4 and
Appendix C.2 of Gregoratti, Arteaga, and Broquetas, *"Mathematical Properties of the Zadoff--Chu
Sequences"* (`arXiv:2311.01035v1`), under standard Lean axioms.

## Main declarations

- `zcLowPass`, `zcLowPass_def`: time-continuous low-pass Zadoff--Chu signal built as an
  `N`-term Fourier sum of the DFT coefficients `zcDFT N u k`.
- `zcLowPass_eq_circularShift`: circular-shift representation separating the DC term and
  symmetric positive/negative frequency pairs.
- `zcLowPass_periodic`, `continuous_zcLowPass`, `differentiable_zcLowPass`: `T`-periodicity,
  continuity, and differentiability on `ℝ`.
- `zcLowPass_eq_sum_dirichletKernel`, `zcLowPass_sample`: Dirichlet kernel interpolation
  expansion and exact recovery of the discrete sequence `zcSeq N u m` at `t = m * T / N`.
- `exists_im_zcLowPass_gt_one`, `exists_norm_zcLowPass_ne_one`: explicit non-unimodularity
  witness for `N = 5` and `u = 4`.
- `zcLowPassCorr`, `zcLowPassCorr_def`, `zcLowPassCorr_eq_sum_dft`: continuous correlation
  `R_{u,v}(tau)` and its frequency-domain DFT expansion.
- `integral_norm_sq_zcLowPass_eq_sum_norm_sq_dft`, `integral_norm_sq_zcLowPass`: Parseval
  identity and unitary power `(1 / T) * ∫_0^T ‖x_u(t)‖^2 dt = 1`.
- `zcLowPassAutoCorr_eq_dirichletKernel`, `zcLowPassAutoCorr_eq_dirichletKernel_of_mem_Icc`,
  `zcLowPassAutoCorr_mul_period`, `zcLowPassAutoCorr_zero_points`,
  `zcLowPassAutoCorr_ne_zero_of_not_dvd`: continuous autocorrelation equal to `D_N(tau / T)`,
  unit peaks at `l * T`, zeros at `(m / N + l) * T`, and nonvanishing away from `k * T / N`.
- `zcLowPassCrossCorr_sample`, `norm_zcLowPassCrossCorr_sample`,
  `norm_zcLowPassCrossCorr_sample_of_mem_Icc`, `exists_norm_zcLowPassCrossCorr_ne`: discrete
  cross-correlation sampling identity, constant modulus `1 / √N` at sample lags `n * T / N`, and
  non-constant cross-correlation magnitude witness for `N = 7, u = 1, v = 2`.

## Source correspondence

- Low-pass continuous ZC signal definition, circular-shift convention, and non-unimodularity:
  Section 4 and Figure 3
- Dirichlet kernel expansion and sample recovery: Section 4 and Appendix C.1
- Unitary power and continuous autocorrelation / cross-correlation: Section 4, Figure 4, and
  Appendix C.2

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_01035

/-- Time-continuous low-pass (OFDM) Zadoff--Chu signal of length `N`, root `u`, and period `T`
at time `t`, formed by modulating the `N` centered DFT coefficients `zcDFT N u k`. -/
noncomputable def zcLowPass (N : ℕ) (u : ℤ) (T t : ℝ) : ℂ :=
  (1 / (N : ℂ)) *
    ∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
      zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * t) / T)

/-- Unfolding lemma for `zcLowPass`. -/
theorem zcLowPass_def (N : ℕ) (u : ℤ) (T t : ℝ) :
    zcLowPass N u T t =
      (1 / (N : ℂ)) *
        ∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
          zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * t) / T) :=
  rfl

private lemma exp_add_int_mul_two_pi_mul_I (w : ℂ) (m : ℤ) :
    Complex.exp (w + (m : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma conj_zcSeq_eq (N : ℕ) (u n : ℤ) :
    starRingEnd ℂ (zcSeq N u n) =
      Complex.exp (Complex.I * Real.pi * u * (n * (n + 1)) / N) := by
  rw [zcSeq_eq_exp, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal,
    map_intCast, map_natCast, map_one]
  ring

private lemma sum_Icc_neg_eq_sum_range (M : ℕ) {f : ℤ → ℂ}
    (hf : Function.Periodic f (2 * M + 1)) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k = ∑ k ∈ Finset.range (2 * M + 1), f k := by
  have hbij :
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k =
        ∑ k ∈ Finset.range (2 * M + 1), f ((k : ℤ) - M) := by
    refine (Finset.sum_nbij (fun k : ℕ => (k : ℤ) - M) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h
      exact Nat.cast_injective (sub_left_inj.mp h)
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨(j + M).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only
      omega
    · intro k _
      rfl
  rw [hbij]
  exact sum_range_periodic_sub (2 * M + 1) hf M

/-- Circular-shift representation of `zcLowPass N u T t` separating the zero-frequency term and
symmetric positive and negative frequency pairs via `X_u[-k] = X_u[N - k]`. -/
theorem zcLowPass_eq_circularShift (N : ℕ) (hN : Odd N) (u : ℤ) (T t : ℝ) :
    let N₀ : ℤ := (((N - 1) / 2 : ℕ) : ℤ)
    zcLowPass N u T t =
      (1 / (N : ℂ)) * (zcDFT N u 0 +
        ∑ k ∈ Finset.Icc (1 : ℤ) N₀,
          (zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * t) / T) +
           zcDFT N u (N - k) * Complex.exp (-2 * Complex.I * Real.pi * (k * t) / T))) := by
  dsimp only
  set N₀ : ℤ := (((N - 1) / 2 : ℕ) : ℤ)
  have hN₀ : 0 ≤ N₀ := Int.natCast_nonneg _
  rw [zcLowPass_def]
  congr 1
  have hsplit :
      Finset.Icc (-N₀) N₀ =
        insert 0 (Finset.Icc (-N₀) (-1) ∪ Finset.Icc (1 : ℤ) N₀) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℤ) ∉ Finset.Icc (-N₀) (-1) ∪ Finset.Icc (1 : ℤ) N₀ := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (-N₀) (-1)) (Finset.Icc (1 : ℤ) N₀) :=
    Finset.disjoint_left.mpr (by simp only [Finset.mem_Icc]; omega)
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
  have hneg :
      (∑ k ∈ Finset.Icc (-N₀) (-1),
        zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * t) / T)) =
      ∑ k ∈ Finset.Icc (1 : ℤ) N₀,
        zcDFT N u (N - k) * Complex.exp (-2 * Complex.I * Real.pi * (k * t) / T) := by
    refine Finset.sum_nbij (fun k : ℤ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      exact neg_inj.mp h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg k⟩
    · intro k _
      rw [← zcDFT_neg_eq_sub N hN.pos.ne' u (-k), neg_neg]
      congr 2
      push_cast
      ring
  rw [hneg]
  simp only [Int.cast_zero, zero_mul, mul_zero, zero_div, Complex.exp_zero, mul_one,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => add_comm _ _

/-- For any nonzero period `T`, `zcLowPass N u T` is periodic with period `T`. -/
theorem zcLowPass_periodic (N : ℕ) (u : ℤ) {T : ℝ} (hT : T ≠ 0) :
    Function.Periodic (zcLowPass N u T) T := by
  intro t
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [zcLowPass_def, zcLowPass_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← exp_add_int_mul_two_pi_mul_I (2 * Complex.I * Real.pi * (k * t) / T) k]
  congr 1
  push_cast
  field_simp [hT']

/-- The low-pass continuous Zadoff--Chu signal `zcLowPass N u T` is differentiable on `ℝ`. -/
theorem differentiable_zcLowPass (N : ℕ) (u : ℤ) {T : ℝ} (hT : T ≠ 0) :
    Differentiable ℝ (zcLowPass N u T) := by
  rw [show zcLowPass N u T = _ from funext (zcLowPass_def N u T)]
  intro t
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hre : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hdiv :
      HasDerivAt (fun x : ℝ => (x : ℂ) / (T : ℂ)) ((1 * (T : ℂ) - (t : ℂ) * 0) / (T : ℂ) ^ 2)
        t :=
    hre.div (hasDerivAt_const t (T : ℂ)) hT'
  have hterm :
      ∀ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
        HasDerivAt
          (fun x : ℝ => zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * x) / T))
          (zcDFT N u k *
            (Complex.exp (2 * Complex.I * Real.pi * (k * t) / T) *
              ((2 * Complex.I * Real.pi * (k : ℂ)) *
                ((1 * (T : ℂ) - (t : ℂ) * 0) / (T : ℂ) ^ 2))))
          t := by
    intro k _
    have hlin :
        HasDerivAt (fun x : ℝ => 2 * Complex.I * Real.pi * (k * x) / T)
          ((2 * Complex.I * Real.pi * (k : ℂ)) *
            ((1 * (T : ℂ) - (t : ℂ) * 0) / (T : ℂ) ^ 2)) t := by
      convert hdiv.const_mul (2 * Complex.I * Real.pi * (k : ℂ)) using 1
      ext x
      ring
    exact hlin.cexp.const_mul (zcDFT N u k)
  exact ((HasDerivAt.fun_sum hterm).const_mul (1 / (N : ℂ))).differentiableAt

/-- The low-pass continuous Zadoff--Chu signal `zcLowPass N u T` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_zcLowPass (N : ℕ) (u : ℤ) {T : ℝ} (hT : T ≠ 0) :
    Continuous (zcLowPass N u T) :=
  (differentiable_zcLowPass N u hT).continuous

/-- Interpolation expansion of `zcLowPass N u T t` as a linear combination of shifted normalized
Dirichlet kernels `zcDirichletKernel N (t / T - n / N)` weighted by `zcSeq N u n`. -/
theorem zcLowPass_eq_sum_dirichletKernel (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ} (hT : T ≠ 0)
    (t : ℝ) :
    zcLowPass N u T t =
      ∑ n ∈ Finset.range N, zcSeq N u n * (zcDirichletKernel N (t / T - n / N) : ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [zcLowPass_def]
  simp_rw [zcDFT_def, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← zcDirichletKernel_neg N (t / T - n / N), zcDirichletKernel_eq_sum_exp N hN,
    mul_left_comm, Finset.mul_sum (a := zcSeq N u n)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hN', hT']
  ring

/-- Sampling `zcLowPass N u T` at `t = m * T / N` recovers the discrete Zadoff--Chu value
`zcSeq N u m` for odd `N` and `T ≠ 0`. -/
theorem zcLowPass_sample (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ} (hT : T ≠ 0) (m : ℤ) :
    zcLowPass N u T (m * T / N) = zcSeq N u m := by
  have hNpos : 0 < N := hN.pos
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [zcLowPass_eq_sum_dirichletKernel N hN u hT (m * T / N)]
  set r : ℕ := (m % (N : ℤ)).toNat
  have hr_nonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by positivity)
  have hr_eq : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < N := by
    have hlt : m % (N : ℤ) < N := Int.emod_lt_of_pos m (by positivity)
    omega
  have hr_mem : r ∈ Finset.range N := Finset.mem_range.mpr hr_lt
  rw [Finset.sum_eq_single r]
  · have harg : (m : ℝ) * T / N / T - (r : ℝ) / N = ((m / (N : ℤ) : ℤ) : ℝ) := by
      have hm_eq : (m : ℝ) = (N : ℝ) * (m / (N : ℤ) : ℤ) + r := by
        exact_mod_cast (Int.mul_ediv_add_emod m N).symm.trans (by rw [hr_eq])
      field_simp [hT, hNne]
      linarith
    rw [harg, zcDirichletKernel_intCast N hN, Complex.ofReal_one, mul_one]
    exact zcSeq_congr N hN u (by rw [hr_eq]; exact Int.mod_modEq m N)
  · intro n hn hnr
    have hn_lt : n < N := Finset.mem_range.mp hn
    have hnot_int : ∀ k : ℤ, (m : ℝ) * T / N / T - (n : ℝ) / N ≠ (k : ℝ) := by
      intro k hk
      have hkR : (m : ℝ) - n = (k : ℝ) * N := by
        field_simp [hT, hNne] at hk
        linarith
      have hkZ : m - (n : ℤ) = k * N := by exact_mod_cast hkR
      have hdvd : (N : ℤ) ∣ (m - (n : ℤ)) := ⟨k, by linarith⟩
      have hmod : (n : ℤ) % (N : ℤ) = m % (N : ℤ) :=
        Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd)
      have hn_mod : (n : ℤ) % (N : ℤ) = n := Int.emod_eq_of_lt (by positivity) (by omega)
      rw [← hr_eq, hn_mod] at hmod
      exact hnr (Int.ofNat.inj hmod)
    rw [zcDirichletKernel_of_not_intCast N hN hnot_int]
    have hsin_arg :
        Real.pi * N * ((m : ℝ) * T / N / T - (n : ℝ) / N) = ((m - n : ℤ) : ℝ) * Real.pi := by
      push_cast
      field_simp [hT, hNne]
    rw [hsin_arg, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero, mul_zero]
  · intro hmem
    exact False.elim (hmem hr_mem)

private lemma not_isSquare_eight_mod_five : ¬ IsSquare ((8 : ℤ) : ZMod 5) := by decide

private lemma zcLowPass_five_four_im {T : ℝ} (hT : T ≠ 0) :
    (zcLowPass 5 4 T (3 * T / 20)).im =
      (Real.sin (Real.pi / 5) + 2 * Real.sin (2 * Real.pi / 5)) / Real.sqrt 5 := by
  have h5prime : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5odd : Odd 5 := by decide
  have h5ndvd : ¬ (5 : ℤ) ∣ 4 := by decide
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hleg : legendreSym 5 8 = -1 :=
    (legendreSym.eq_neg_one_iff 5).mpr not_isSquare_eight_mod_five
  have hX0 :
      zcDFT 5 4 0 = -(Real.sqrt 5 : ℂ) * Complex.exp (-4 * Complex.I * Real.pi / 5) := by
    rw [zcDFT_zero_eq 5 h5odd 4 h5ndvd, show (2 * (4 : ℤ)) = 8 from rfl,
      hleg, zcEta_of_mod_four_eq_one (by decide)]
    have hcub : ((((5 : ℕ) : ℤ) + 1) / 2 : ℤ) = 3 := by decide
    rw [hcub, ← exp_add_int_mul_two_pi_mul_I (-4 * Complex.I * Real.pi / 5) 22]
    congr 1
    · push_cast
      ring
    · congr 1
      push_cast
      ring
  have hterm :
      ∀ k : ℤ,
        zcDFT 5 4 k *
            Complex.exp (2 * Complex.I * Real.pi * ((k : ℂ) * ((3 * T / 20 : ℝ) : ℂ)) / T) =
          -(Real.sqrt 5 : ℂ) *
            Complex.exp (Complex.I * Real.pi *
              ((-8 + 8 * ((-1 * k) * (-1 * k + 1)) + 3 * k : ℤ) : ℂ) / 10) := by
    intro k
    rw [zcDFT_eq_zero_mul 5 Fact.out h5odd 4 (-1) (by decide) k, hX0, conj_zcSeq_eq,
      mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hT']
    ring
  rw [zcLowPass_def]
  have hIcc : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
  have h5cast : ((((5 - 1) / 2 : ℕ) : ℤ)) = 2 := rfl
  rw [h5cast, Finset.sum_congr rfl fun k _ => hterm k, hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hm2 :
      Complex.exp (Complex.I * Real.pi *
          ((-8 + 8 * ((-1 * (-2 : ℤ)) * (-1 * (-2 : ℤ) + 1)) + 3 * (-2 : ℤ) : ℤ) : ℂ) / 10) =
        Complex.exp (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-8 + 8 * ((-1 * (-2 : ℤ)) * (-1 * (-2 : ℤ) + 1)) + 3 * (-2 : ℤ) : ℤ) =
          -6 + 20 * 2 := by
      decide
    rw [ha, ← exp_add_int_mul_two_pi_mul_I (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) 2]
    congr 1
    push_cast
    ring
  have hm1 :
      Complex.exp (Complex.I * Real.pi *
          ((-8 + 8 * ((-1 * (-1 : ℤ)) * (-1 * (-1 : ℤ) + 1)) + 3 * (-1 : ℤ) : ℤ) : ℂ) / 10) =
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-8 + 8 * ((-1 * (-1 : ℤ)) * (-1 * (-1 : ℤ) + 1)) + 3 * (-1 : ℤ) : ℤ) = 5 := by
      decide
    rw [ha]
    congr 1
    push_cast
    ring
  have h0 :
      Complex.exp (Complex.I * Real.pi *
          ((-8 + 8 * ((-1 * (0 : ℤ)) * (-1 * (0 : ℤ) + 1)) + 3 * (0 : ℤ) : ℤ) : ℂ) / 10) =
        Complex.exp (((-4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-8 + 8 * ((-1 * (0 : ℤ)) * (-1 * (0 : ℤ) + 1)) + 3 * (0 : ℤ) : ℤ) = -8 := by
      decide
    rw [ha]
    congr 1
    push_cast
    ring
  have h1 :
      Complex.exp (Complex.I * Real.pi *
          ((-8 + 8 * ((-1 * (1 : ℤ)) * (-1 * (1 : ℤ) + 1)) + 3 * (1 : ℤ) : ℤ) : ℂ) / 10) =
        Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-8 + 8 * ((-1 * (1 : ℤ)) * (-1 * (1 : ℤ) + 1)) + 3 * (1 : ℤ) : ℤ) = -5 := by
      decide
    rw [ha]
    congr 1
    push_cast
    ring
  have h2 :
      Complex.exp (Complex.I * Real.pi *
          ((-8 + 8 * ((-1 * (2 : ℤ)) * (-1 * (2 : ℤ) + 1)) + 3 * (2 : ℤ) : ℤ) : ℂ) / 10) =
        Complex.exp (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-8 + 8 * ((-1 * (2 : ℤ)) * (-1 * (2 : ℤ) + 1)) + 3 * (2 : ℤ) : ℤ) =
          -6 + 20 * 1 := by
      decide
    rw [ha, ← exp_add_int_mul_two_pi_mul_I (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) 1]
    congr 1
    push_cast
    ring
  rw [hm2, hm1, h0, h1, h2]
  have hre_div :
      ((1 / ((5 : ℕ) : ℂ)) * -(Real.sqrt 5 : ℂ)) = (((-Real.sqrt 5 / 5 : ℝ)) : ℂ) := by
    push_cast
    ring
  have hsum_fac :
      -(Real.sqrt 5 : ℂ) * Complex.exp (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) +
          (-(Real.sqrt 5 : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
            (-(Real.sqrt 5 : ℂ) * Complex.exp (((-4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) +
              (-(Real.sqrt 5 : ℂ) * Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
                -(Real.sqrt 5 : ℂ) * Complex.exp (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)))) =
        -(Real.sqrt 5 : ℂ) *
          (Complex.exp (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) := by
    ring
  rw [hsum_fac, ← mul_assoc, hre_div, Complex.im_ofReal_mul]
  simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im]
  have hsin3 : Real.sin (-3 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
    rw [show -3 * Real.pi / 5 = 2 * Real.pi / 5 - Real.pi by ring, Real.sin_sub_pi]
  have hsin4 : Real.sin (-4 * Real.pi / 5) = -Real.sin (Real.pi / 5) := by
    rw [show -4 * Real.pi / 5 = Real.pi / 5 - Real.pi by ring, Real.sin_sub_pi]
  have hsin_neg : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  rw [hsin3, hsin4, hsin_neg, Real.sin_pi_div_two]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
  field_simp [hsqrt_ne]
  rw [hsq5]
  ring

/-- For `N = 5`, `u = 4`, and any `T ≠ 0`, the imaginary part of `zcLowPass 5 4 T` exceeds `1`,
showing that the low-pass continuous Zadoff--Chu signal is not unimodular. -/
theorem exists_im_zcLowPass_gt_one {T : ℝ} (hT : T ≠ 0) :
    ∃ t : ℝ, 1 < (zcLowPass 5 4 T t).im := by
  refine ⟨3 * T / 20, ?_⟩
  rw [zcLowPass_five_four_im hT]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsin1 : (0.58 : ℝ) < Real.sin (Real.pi / 5) := by
    have hcube := Real.sin_gt_sub_cube (by positivity : 0 < Real.pi / 5)
    nlinarith [sq_nonneg (Real.pi / 5)]
  have hsin2 : (0.92 : ℝ) < Real.sin (2 * Real.pi / 5) := by
    have hcube := Real.sin_gt_sub_cube (by positivity : 0 < 2 * Real.pi / 5)
    nlinarith [sq_nonneg (2 * Real.pi / 5)]
  have hsqrt5 : Real.sqrt 5 < (2.3 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  rw [one_lt_div hsqrt_pos]
  linarith

/-- For `N = 5`, `u = 4`, and any `T ≠ 0`, `zcLowPass 5 4 T` fails to have unit modulus. -/
theorem exists_norm_zcLowPass_ne_one {T : ℝ} (hT : T ≠ 0) :
    ∃ t : ℝ, ‖zcLowPass 5 4 T t‖ ≠ 1 := by
  obtain ⟨t, ht⟩ := exists_im_zcLowPass_gt_one hT
  exact ⟨t, ne_of_gt (ht.trans_le (Complex.im_le_norm _))⟩

/-- Continuous periodic correlation at lag `tau` between two time-continuous low-pass
Zadoff--Chu signals `zcLowPass N u T` and `zcLowPass N v T`. -/
noncomputable def zcLowPassCorr (N : ℕ) (u v : ℤ) (T τ : ℝ) : ℂ :=
  (1 / (T : ℂ)) *
    ∫ t in (0 : ℝ)..T, zcLowPass N u T t * starRingEnd ℂ (zcLowPass N v T (t + τ))

/-- Unfolding lemma for `zcLowPassCorr`. -/
theorem zcLowPassCorr_def (N : ℕ) (u v : ℤ) (T τ : ℝ) :
    zcLowPassCorr N u v T τ =
      (1 / (T : ℂ)) *
        ∫ t in (0 : ℝ)..T, zcLowPass N u T t * starRingEnd ℂ (zcLowPass N v T (t + τ)) :=
  rfl

private lemma inv_T_mul_integral_exp_sub (k l : ℤ) {T : ℝ} (hT : T ≠ 0) :
    (1 / (T : ℂ)) *
        ∫ t in (0 : ℝ)..T, Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T) =
      if k = l then 1 else 0 := by
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  split_ifs with hkl
  · subst l
    simp only [sub_self, Int.cast_zero, zero_mul, mul_zero, zero_div, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    exact one_div_mul_cancel hT'
  · set c : ℂ := 2 * Complex.I * Real.pi * ((k - l : ℤ) : ℂ) / T
    have hkl' : ((k - l : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hkl)
    have hc : c ≠ 0 :=
      div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hkl')
        hT'
    have hint :
        (∫ t in (0 : ℝ)..T, Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T)) =
          (Complex.exp (c * T) - Complex.exp (c * (0 : ℝ))) / c := by
      rw [← integral_exp_mul_complex hc]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [c]
      congr 1
      push_cast
      ring
    have hcT : c * T = ((k - l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      field_simp [hT']
    rw [hint, hcT, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, zero_div, mul_zero]

/-- Frequency-domain representation of `zcLowPassCorr N u v T tau` in terms of the DFT
coefficients `zcDFT N u k` and `zcDFT N v k`. -/
theorem zcLowPassCorr_eq_sum_dft (N : ℕ) (hN : Odd N) (u v : ℤ) {T : ℝ} (hT : T ≠ 0) (τ : ℝ) :
    zcLowPassCorr N u v T τ =
      (1 / (N : ℂ) ^ 2) *
        ∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
          zcDFT N u k * starRingEnd ℂ (zcDFT N v k) *
            Complex.exp (-2 * Complex.I * Real.pi * (k * τ) / T) := by
  obtain ⟨M, hM⟩ := hN
  have hM' : (N - 1) / 2 = M := by omega
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hint_eq :
      (∫ t in (0 : ℝ)..T, zcLowPass N u T t * starRingEnd ℂ (zcLowPass N v T (t + τ))) =
        (1 / (N : ℂ) ^ 2) *
          ∑ k ∈ S, ∑ l ∈ S,
            (zcDFT N u k * starRingEnd ℂ (zcDFT N v l) *
                Complex.exp (-2 * Complex.I * Real.pi * (l * τ) / T)) *
              ∫ t in (0 : ℝ)..T,
                Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T) := by
    have hfun :
        (fun t : ℝ => zcLowPass N u T t * starRingEnd ℂ (zcLowPass N v T (t + τ))) =
          fun t : ℝ =>
            (1 / (N : ℂ) ^ 2) *
              ∑ k ∈ S, ∑ l ∈ S,
                (zcDFT N u k * starRingEnd ℂ (zcDFT N v l) *
                    Complex.exp (-2 * Complex.I * Real.pi * (l * τ) / T)) *
                  Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T) := by
      ext t
      have hconj :
          starRingEnd ℂ (zcLowPass N v T (t + τ)) =
            (1 / (N : ℂ)) *
              ∑ l ∈ S,
                starRingEnd ℂ (zcDFT N v l) *
                  Complex.exp (-2 * Complex.I * Real.pi * (l * (t + τ)) / T) := by
        rw [zcLowPass_def, hM', map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        simp only [map_div₀, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal,
          Complex.ofReal_add, map_intCast, map_ofNat]
        ring
      rw [hconj, zcLowPass_def, hM']
      have hscale :
          ((1 / (N : ℂ)) *
              ∑ k ∈ S, zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * t) / T)) *
            ((1 / (N : ℂ)) *
              ∑ l ∈ S,
                starRingEnd ℂ (zcDFT N v l) *
                  Complex.exp (-2 * Complex.I * Real.pi * (l * (t + τ)) / T)) =
            (1 / (N : ℂ) ^ 2) *
              ((∑ k ∈ S, zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * t) / T)) *
                (∑ l ∈ S,
                  starRingEnd ℂ (zcDFT N v l) *
                    Complex.exp (-2 * Complex.I * Real.pi * (l * (t + τ)) / T))) := by
        ring
      rw [hscale]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hexp :
          Complex.exp (2 * Complex.I * Real.pi * (k * t) / T) *
              Complex.exp (-2 * Complex.I * Real.pi * (l * (t + τ)) / T) =
            Complex.exp (-2 * Complex.I * Real.pi * (l * τ) / T) *
              Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hT']
        ring
      calc
        zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (k * t) / T) *
            (starRingEnd ℂ (zcDFT N v l) *
              Complex.exp (-2 * Complex.I * Real.pi * (l * (t + τ)) / T))
            = zcDFT N u k * starRingEnd ℂ (zcDFT N v l) *
                (Complex.exp (2 * Complex.I * Real.pi * (k * t) / T) *
                  Complex.exp (-2 * Complex.I * Real.pi * (l * (t + τ)) / T)) := by ring
        _ = (zcDFT N u k * starRingEnd ℂ (zcDFT N v l) *
                Complex.exp (-2 * Complex.I * Real.pi * (l * τ) / T)) *
              Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T) := by
            rw [hexp]
            ring
    rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => intervalIntegral.integral_const_mul _ _
      · intro l _
        exact Continuous.intervalIntegrable (by fun_prop) 0 T
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [zcLowPassCorr_def, hint_eq, hM']
  have hrearrange :
      (1 / (T : ℂ)) *
          ((1 / (N : ℂ) ^ 2) *
            ∑ k ∈ S, ∑ l ∈ S,
              (zcDFT N u k * starRingEnd ℂ (zcDFT N v l) *
                  Complex.exp (-2 * Complex.I * Real.pi * (l * τ) / T)) *
                ∫ t in (0 : ℝ)..T,
                  Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T)) =
        (1 / (N : ℂ) ^ 2) *
          ∑ k ∈ S, ∑ l ∈ S,
            (zcDFT N u k * starRingEnd ℂ (zcDFT N v l) *
                Complex.exp (-2 * Complex.I * Real.pi * (l * τ) / T)) *
              ((1 / (T : ℂ)) *
                ∫ t in (0 : ℝ)..T,
                  Complex.exp (2 * Complex.I * Real.pi * ((k - l : ℤ) * t) / T)) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hrearrange]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  simp_rw [inv_T_mul_integral_exp_sub k _ hT]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [hlk.symm]
  · intro hmem
    exact False.elim (hmem hk)

/-- Parseval identity equating the average squared norm of `zcLowPass N u T` over one period `T`
to the normalized sum of squared magnitudes of its centered DFT coefficients. -/
theorem integral_norm_sq_zcLowPass_eq_sum_norm_sq_dft (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ}
    (hT : T ≠ 0) :
    (1 / T) * ∫ t in (0 : ℝ)..T, ‖zcLowPass N u T t‖ ^ 2 =
      (1 / (N : ℝ) ^ 2) *
        ∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
          ‖zcDFT N u k‖ ^ 2 := by
  have hcorr := zcLowPassCorr_eq_sum_dft N hN u u hT 0
  have hlhs :
      zcLowPassCorr N u u T 0 =
        (((1 / T) * ∫ t in (0 : ℝ)..T, ‖zcLowPass N u T t‖ ^ 2 : ℝ) : ℂ) := by
    rw [zcLowPassCorr_def]
    have hint :
        (∫ t in (0 : ℝ)..T, zcLowPass N u T t * starRingEnd ℂ (zcLowPass N u T (t + 0))) =
          ((∫ t in (0 : ℝ)..T, ‖zcLowPass N u T t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hint]
    push_cast
    rfl
  have hrhs :
      (1 / (N : ℂ) ^ 2) *
          ∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
            zcDFT N u k * starRingEnd ℂ (zcDFT N u k) *
              Complex.exp (-2 * Complex.I * Real.pi * (k * (0 : ℝ)) / T) =
        (((1 / (N : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
            ‖zcDFT N u k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp
  rw [hlhs, hrhs] at hcorr
  exact Complex.ofReal_injective hcorr

/-- Continuous cross-correlation sampled at lag `tau = n * T / N` equals `(1 / N)` times the
discrete periodic cross-correlation `zcCorr N u v 1 0 0 n` for all odd `N` and `u, v : ℤ`. -/
theorem zcLowPassCrossCorr_sample (N : ℕ) (hN : Odd N) (u v : ℤ) {T : ℝ} (hT : T ≠ 0) (n : ℤ) :
    zcLowPassCorr N u v T (n * T / N) = (1 / (N : ℂ)) * zcCorr N u v 1 0 0 n := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  obtain ⟨M, hM⟩ := hN
  rw [zcLowPassCorr_eq_sum_dft N (⟨M, hM⟩ : Odd N) u v hT (n * T / N)]
  have hM' : (N - 1) / 2 = M := by omega
  let g : ℤ → ℂ := fun k =>
    zcDFT N u k * starRingEnd ℂ (zcDFT N v k) * Complex.exp (-2 * Complex.I * Real.pi * (k * n) / N)
  have hg_per : Function.Periodic g N := by
    intro k
    dsimp only [g]
    rw [zcDFT_periodic N hN0 u k, zcDFT_periodic N hN0 v k]
    congr 1
    rw [← exp_add_int_mul_two_pi_mul_I (-2 * Complex.I * Real.pi * (k * n) / N) (-n)]
    congr 1
    push_cast
    field_simp [hN']
    ring
  have hsum_Icc :
      (∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
        zcDFT N u k * starRingEnd ℂ (zcDFT N v k) *
          Complex.exp (-2 * Complex.I * Real.pi * ((k : ℂ) * ((n : ℝ) * T / N : ℝ)) / T)) =
      ∑ k ∈ Finset.range N, g k := by
    have hcongr :
        (∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
          zcDFT N u k * starRingEnd ℂ (zcDFT N v k) *
            Complex.exp
              (-2 * Complex.I * Real.pi * ((k : ℂ) * ((n : ℝ) * T / N : ℝ)) / T)) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, g k := by
      rw [hM']
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [g]
      congr 2
      push_cast
      field_simp [hN', hT']
    rw [hcongr]
    have hMZ : (N : ℤ) = 2 * (M : ℤ) + 1 := by exact_mod_cast hM
    have hg_per' : Function.Periodic g (2 * M + 1) := fun x => by
      rw [← hMZ]
      exact hg_per x
    rw [sum_Icc_neg_eq_sum_range M hg_per', hM]
  rw [hsum_Icc]
  have hdouble :
      (∑ k ∈ Finset.range N, g k) =
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          zcSeq N u a * starRingEnd ℂ (zcSeq N v b) *
            (if (N : ℤ) ∣ (b - a - n : ℤ) then (N : ℂ) else 0) := by
    have hexpand :
        (∑ k ∈ Finset.range N, g k) =
          ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            zcSeq N u a * starRingEnd ℂ (zcSeq N v b) *
              Complex.exp (2 * Complex.I * Real.pi * (((b - a - n : ℤ) : ℤ) * k) / N) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [g]
      rw [zcDFT_def, zcDFT_def, map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        map_intCast, map_natCast, map_ofNat]
      have hexp :
          Complex.exp (-2 * Complex.I * Real.pi * (((k : ℤ) : ℂ) * a) / N) *
              Complex.exp (-2 * -Complex.I * Real.pi * (((k : ℤ) : ℂ) * b) / N) *
              Complex.exp (-2 * Complex.I * Real.pi * (((k : ℤ) : ℂ) * n) / N) =
            Complex.exp (2 * Complex.I * Real.pi * (((b - a - n : ℤ) : ℤ) * k) / N) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hN']
        ring
      rw [← hexp]
      ring
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, sum_range_exp_two_pi_mul_div N hN0 (b - a - n)]
  have hcollapse :
      (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        zcSeq N u a * starRingEnd ℂ (zcSeq N v b) *
          (if (N : ℤ) ∣ (b - a - n : ℤ) then (N : ℂ) else 0)) =
      (N : ℂ) * zcCorr N u v 1 0 0 n := by
    rw [zcCorr_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    set r : ℕ := ((a + n : ℤ) % (N : ℤ)).toNat
    have hr_nonneg : 0 ≤ (a + n : ℤ) % (N : ℤ) := Int.emod_nonneg (a + n) (by positivity)
    have hr_eq : (r : ℤ) = (a + n : ℤ) % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r < N := by
      have hlt : (a + n : ℤ) % (N : ℤ) < N := Int.emod_lt_of_pos (a + n) (by positivity)
      omega
    have hr_mem : r ∈ Finset.range N := Finset.mem_range.mpr hr_lt
    rw [Finset.sum_eq_single r]
    · have hdvd : (N : ℤ) ∣ ((r : ℤ) - a - n) := by
        rw [hr_eq]
        refine ⟨(a + n : ℤ) / (N : ℤ) * (-1), ?_⟩
        linarith [Int.mul_ediv_add_emod (a + n : ℤ) N]
      simp only [hdvd, ↓reduceIte]
      have hcongr : (r : ℤ) ≡ (a + n : ℤ) [ZMOD N] := by
        rw [hr_eq]
        exact Int.mod_modEq (a + n : ℤ) N
      have hv : zcSeq N v r = zcSeq N v (a + n) :=
        zcSeq_congr N (⟨M, hM⟩ : Odd N) v hcongr
      rw [hv, zcSeq_def, zcSeq_def]
      ring
    · intro b hb hbr
      have hb_lt : b < N := Finset.mem_range.mp hb
      have hndvd : ¬ (N : ℤ) ∣ ((b : ℤ) - a - n) := by
        intro hdvd
        have hdvd' : (N : ℤ) ∣ ((a + n : ℤ) - (b : ℤ)) := by
          obtain ⟨q, hq⟩ := hdvd
          exact ⟨-q, by linarith⟩
        have hmod : (b : ℤ) % (N : ℤ) = (a + n : ℤ) % (N : ℤ) :=
          Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd')
        have hb_mod : (b : ℤ) % (N : ℤ) = b := Int.emod_eq_of_lt (by positivity) (by omega)
        rw [← hr_eq, hb_mod] at hmod
        exact hbr (Int.ofNat.inj hmod)
      simp [hndvd]
    · intro hmem
      exact False.elim (hmem hr_mem)
  rw [hdouble, hcollapse]
  field_simp [hN']

/-- Every low-pass continuous Zadoff--Chu signal of odd length `N` and nonzero period `T` has
unitary average power over `[0, T]`. -/
theorem integral_norm_sq_zcLowPass (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ} (hT : T ≠ 0) :
    (1 / T) * ∫ t in (0 : ℝ)..T, ‖zcLowPass N u T t‖ ^ 2 = 1 := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hsamp := zcLowPassCrossCorr_sample N hN u u hT 0
  have hzero : ((0 : ℤ) : ℝ) * T / N = 0 := by simp
  rw [hzero] at hsamp
  have hlhs :
      zcLowPassCorr N u u T 0 =
        (((1 / T) * ∫ t in (0 : ℝ)..T, ‖zcLowPass N u T t‖ ^ 2 : ℝ) : ℂ) := by
    rw [zcLowPassCorr_def]
    have hint :
        (∫ t in (0 : ℝ)..T, zcLowPass N u T t * starRingEnd ℂ (zcLowPass N u T (t + 0))) =
          ((∫ t in (0 : ℝ)..T, ‖zcLowPass N u T t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hint]
    push_cast
    rfl
  have hcorr0 : zcCorr N u u 1 0 0 0 = (N : ℂ) := by
    rw [zcCorr_def]
    have hterm :
        ∀ a ∈ Finset.range N,
          zcSeqFull N u 1 0 a * starRingEnd ℂ (zcSeqFull N u 1 0 (a + 0)) = 1 := by
      intro a _
      rw [add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zcSeqFull]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
  rw [hlhs, hcorr0, one_div_mul_cancel hN'] at hsamp
  exact Complex.ofReal_injective (by simpa using hsamp)

/-- For odd prime `N` and `N ∤ u`, the continuous autocorrelation `zcLowPassCorr N u u T tau`
equals the normalized Dirichlet kernel `zcDirichletKernel N (tau / T)`. -/
theorem zcLowPassAutoCorr_eq_dirichletKernel (N : ℕ) [Fact N.Prime] (hN : Odd N) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) {T : ℝ} (hT : T ≠ 0) (τ : ℝ) :
    zcLowPassCorr N u u T τ = (zcDirichletKernel N (τ / T) : ℂ) := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [zcLowPassCorr_eq_sum_dft N hN u u hT τ, zcDirichletKernel_eq_sum_exp N hN (τ / T)]
  have hterm :
      ∀ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
        zcDFT N u k * starRingEnd ℂ (zcDFT N u k) *
            Complex.exp (-2 * Complex.I * Real.pi * (k * τ) / T) =
          (N : ℂ) * Complex.exp (-2 * Complex.I * Real.pi * k * ((τ / T : ℝ) : ℂ)) := by
    intro k _
    have hnorm : zcDFT N u k * starRingEnd ℂ (zcDFT N u k) = (N : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zcDFT N hN u hu k,
        Real.sq_sqrt (Nat.cast_nonneg N)]
      simp
    rw [hnorm]
    congr 2
    push_cast
    field_simp [hT']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmul : (1 / (N : ℂ) ^ 2) * (N : ℂ) = 1 / (N : ℂ) := by
    field_simp [hN']
  rw [← mul_assoc, hmul]

/-- Continuous autocorrelation formula `zcLowPassCorr N u u T tau = zcDirichletKernel N (tau / T)`
for natural root indices `1 ≤ u ≤ N - 1`. -/
theorem zcLowPassAutoCorr_eq_dirichletKernel_of_mem_Icc (N : ℕ) [Fact N.Prime] (hN : Odd N)
    (u : ℕ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ N - 1) {T : ℝ} (hT : T ≠ 0) (τ : ℝ) :
    zcLowPassCorr N u u T τ = (zcDirichletKernel N (τ / T) : ℂ) := by
  have hu_ndvd : ¬ (N : ℤ) ∣ (u : ℤ) := by
    intro hdvd
    have hle : N ≤ u := Nat.le_of_dvd hu₁ (Int.ofNat_dvd.mp hdvd)
    omega
  exact zcLowPassAutoCorr_eq_dirichletKernel N hN u hu_ndvd hT τ

/-- At integer multiples `l * T` of the period `T`, the continuous autocorrelation of
`zcLowPass N u T` attains its peak value `1`. -/
theorem zcLowPassAutoCorr_mul_period (N : ℕ) [Fact N.Prime] (hN : Odd N) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) {T : ℝ} (hT : T ≠ 0) (l : ℤ) :
    zcLowPassCorr N u u T (l * T) = 1 := by
  rw [zcLowPassAutoCorr_eq_dirichletKernel N hN u hu hT (l * T),
    mul_div_cancel_right₀ _ hT, zcDirichletKernel_intCast N hN l, Complex.ofReal_one]

/-- At lags `m * T / N + l * T` with `1 ≤ m ≤ N - 1` and `l : ℤ`, the continuous autocorrelation
of `zcLowPass N u T` vanishes. -/
theorem zcLowPassAutoCorr_zero_points (N : ℕ) [Fact N.Prime] (hN : Odd N) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) {T : ℝ} (hT : T ≠ 0) (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ N - 1) (l : ℤ) :
    zcLowPassCorr N u u T (m * T / N + l * T) = 0 := by
  have hNpos : 0 < N := hN.pos
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [zcLowPassAutoCorr_eq_dirichletKernel N hN u hu hT (m * T / N + l * T)]
  have harg : ((m : ℝ) * T / N + l * T) / T = (m : ℝ) / N + l := by
    field_simp [hT, hNne]
  rw [harg, zcDirichletKernel_add_int N ((m : ℝ) / N) l]
  have hnot_int : ∀ k : ℤ, (m : ℝ) / N ≠ (k : ℝ) := by
    intro k hk
    have hkR : (m : ℝ) = (k : ℝ) * N := (div_eq_iff hNne).mp hk
    have hkZ : (m : ℤ) = k * N := by exact_mod_cast hkR
    have hdvd : N ∣ m := Int.ofNat_dvd.mp ⟨k, by linarith⟩
    have hle : N ≤ m := Nat.le_of_dvd hm₁ hdvd
    omega
  rw [zcDirichletKernel_of_not_intCast N hN hnot_int]
  have hsin_arg : Real.pi * N * ((m : ℝ) / N) = (m : ℝ) * Real.pi := by
    field_simp [hNne]
  rw [hsin_arg, Real.sin_nat_mul_pi, zero_div, Complex.ofReal_zero]

/-- Away from sample lags `k * T / N`, the continuous autocorrelation `zcLowPassCorr N u u T tau`
is strictly nonzero. -/
theorem zcLowPassAutoCorr_ne_zero_of_not_dvd (N : ℕ) [Fact N.Prime] (hN : Odd N) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) {T : ℝ} (hT : T ≠ 0) {τ : ℝ} (hτ : ∀ k : ℤ, τ ≠ k * T / N) :
    zcLowPassCorr N u u T τ ≠ 0 := by
  have hNpos : 0 < N := hN.pos
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [zcLowPassAutoCorr_eq_dirichletKernel N hN u hu hT τ, Ne, Complex.ofReal_eq_zero]
  have hnot_int : ∀ m : ℤ, τ / T ≠ (m : ℝ) := by
    intro m hm
    apply hτ (m * N)
    have h1 : τ = (m : ℝ) * T := (div_eq_iff hT).mp hm
    push_cast
    field_simp [hNne]
    linarith
  rw [zcDirichletKernel_of_not_intCast N hN hnot_int]
  have hnum : Real.sin (Real.pi * N * (τ / T)) ≠ 0 := by
    intro hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have h1 : (N : ℝ) * (τ / T) = k := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    apply hτ k
    field_simp [hT, hNne] at h1 ⊢
    linarith
  have hden_sin : Real.sin (Real.pi * (τ / T)) ≠ 0 := by
    intro hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨m, hm⟩ := hsin
    exact hnot_int m (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  exact div_ne_zero hnum (mul_ne_zero hNne hden_sin)

/-- When `gcd(|u - v|, N) = 1` and `N` is odd, the continuous cross-correlation at every sample lag
`tau = n * T / N` has constant magnitude `1 / √N`. -/
theorem norm_zcLowPassCrossCorr_sample (N : ℕ) (hN : Odd N) (u v : ℤ)
    (huv : Nat.Coprime (u - v).natAbs N) {T : ℝ} (hT : T ≠ 0) (n : ℤ) :
    ‖zcLowPassCorr N u v T (n * T / N)‖ = 1 / Real.sqrt N := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hc : (1 : ℤ) ≡ (N : ℤ) [ZMOD 2] := by
    obtain ⟨r, rfl⟩ := hN
    exact Int.modEq_iff_dvd.mpr ⟨r, by push_cast; ring⟩
  rw [zcLowPassCrossCorr_sample N hN u v hT n, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, norm_zcCrossCorr N hN0 u v huv hc 0 0 n]
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqrt_ne : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN.pos)
  field_simp [hsqrt_ne]
  exact hsq

/-- Constant-magnitude continuous cross-correlation `1 / √N` at sample lags `n * T / N` for
natural root indices `1 ≤ u, v ≤ N - 1` with `gcd(|u - v|, N) = 1`. -/
theorem norm_zcLowPassCrossCorr_sample_of_mem_Icc (N : ℕ) (hN : Odd N) (u v : ℕ) (hu₁ : 1 ≤ u)
    (hu₂ : u ≤ N - 1) (hv₁ : 1 ≤ v) (hv₂ : v ≤ N - 1)
    (huv : Nat.Coprime ((u : ℤ) - v).natAbs N) {T : ℝ} (hT : T ≠ 0) (n : ℤ) :
    ‖zcLowPassCorr N u v T (n * T / N)‖ = 1 / Real.sqrt N := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hc : (1 : ℤ) ≡ (N : ℤ) [ZMOD 2] := by
    obtain ⟨r, rfl⟩ := hN
    exact Int.modEq_iff_dvd.mpr ⟨r, by push_cast; ring⟩
  rw [zcLowPassCrossCorr_sample N hN u v hT n, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, norm_zcCrossCorr_of_mem_Icc N hN0 u v hu₁ hu₂ hv₁ hv₂ huv hc 0 0 n]
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqrt_ne : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN.pos)
  field_simp [hsqrt_ne]
  exact hsq

private lemma zmod_seven_two_ne_zero : ((2 : ℤ) : ZMod 7) ≠ 0 := by decide

private lemma zmod_seven_two_sq : ((2 : ℤ) : ZMod 7) = 3 * 3 := by decide

private lemma zmod_seven_four_ne_zero : ((4 : ℤ) : ZMod 7) ≠ 0 := by decide

private lemma zmod_seven_four_sq : ((4 : ℤ) : ZMod 7) = 2 * 2 := by decide

private lemma zcLowPassCrossCorr_seven_half_re {T : ℝ} (hT : T ≠ 0) :
    7 * (zcLowPassCorr 7 1 2 T (T / 2)).re =
      2 + 2 * Real.cos (Real.pi / 7) - Real.cos (2 * Real.pi / 7) := by
  have h7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7odd : Odd 7 := by decide
  have h7ndvd1 : ¬ (7 : ℤ) ∣ 1 := by decide
  have h7ndvd2 : ¬ (7 : ℤ) ∣ 2 := by decide
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hleg2 : legendreSym 7 2 = 1 :=
    (legendreSym.eq_one_iff 7 zmod_seven_two_ne_zero).mpr ⟨3, zmod_seven_two_sq⟩
  have hleg4 : legendreSym 7 4 = 1 :=
    (legendreSym.eq_one_iff 7 zmod_seven_four_ne_zero).mpr ⟨2, zmod_seven_four_sq⟩
  have hcub : ((((7 : ℕ) : ℤ) + 1) / 2 : ℤ) = 4 := by decide
  have hX1 :
      zcDFT 7 1 0 = -Complex.I * (Real.sqrt 7 : ℂ) * Complex.exp (2 * Complex.I * Real.pi / 7) := by
    rw [zcDFT_zero_eq 7 h7odd 1 h7ndvd1, show (2 * (1 : ℤ)) = 2 from rfl,
      hleg2, zcEta_of_mod_four_eq_three (by decide), hcub,
      ← exp_add_int_mul_two_pi_mul_I (2 * Complex.I * Real.pi / 7) 9]
    congr 1
    · push_cast
      ring
    · congr 1
      push_cast
      ring
  have hX2 :
      zcDFT 7 2 0 = -Complex.I * (Real.sqrt 7 : ℂ) * Complex.exp (4 * Complex.I * Real.pi / 7) := by
    rw [zcDFT_zero_eq 7 h7odd 2 h7ndvd2, show (2 * (2 : ℤ)) = 4 from rfl,
      hleg4, zcEta_of_mod_four_eq_three (by decide), hcub,
      ← exp_add_int_mul_two_pi_mul_I (4 * Complex.I * Real.pi / 7) 18]
    congr 1
    · push_cast
      ring
    · congr 1
      push_cast
      ring
  have hterm :
      ∀ k : ℤ,
        zcDFT 7 1 k * starRingEnd ℂ (zcDFT 7 2 k) *
            Complex.exp (-2 * Complex.I * Real.pi * ((k : ℂ) * ((T / 2 : ℝ) : ℂ)) / T) =
          7 * Complex.exp (Complex.I * Real.pi *
            ((-2 + k * (k + 1) - 2 * (4 * k) * (4 * k + 1) - 7 * k : ℤ) : ℂ) / 7) := by
    intro k
    rw [zcDFT_eq_zero_mul 7 Fact.out h7odd 1 1 (by decide) k,
      zcDFT_eq_zero_mul 7 Fact.out h7odd 2 4 (by decide) k, hX1, hX2, conj_zcSeq_eq,
      conj_zcSeq_eq]
    simp only [map_div₀, map_mul, map_add, map_neg, neg_neg, Complex.conj_I,
      Complex.conj_ofReal, map_intCast, map_natCast, map_one, map_ofNat, ← Complex.exp_conj]
    have hsq7 : (Real.sqrt 7 : ℂ) * (Real.sqrt 7 : ℂ) = 7 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    have hpre :
        ∀ a b c d e : ℂ,
          -Complex.I * (Real.sqrt 7 : ℂ) * a * b *
              (Complex.I * (Real.sqrt 7 : ℂ) * c * d) * e =
            7 * (a * (b * (c * (d * e)))) := by
      intro a b c d e
      calc
        _ = (-Complex.I * Complex.I) * ((Real.sqrt 7 : ℂ) * (Real.sqrt 7 : ℂ)) *
              (a * (b * (c * (d * e)))) := by ring
        _ = 7 * (a * (b * (c * (d * e)))) := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, hsq7]
    rw [hpre, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hT']
    ring
  rw [zcLowPassCorr_eq_sum_dft 7 h7odd 1 2 hT (T / 2)]
  have hIcc : Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have h7cast : ((((7 - 1) / 2 : ℕ) : ℤ)) = 3 := rfl
  rw [h7cast, Finset.sum_congr rfl fun k _ => hterm k, hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hm3 :
      Complex.exp (Complex.I * Real.pi *
          ((-2 + (-3 : ℤ) * ((-3 : ℤ) + 1) - 2 * (4 * (-3 : ℤ)) * (4 * (-3 : ℤ) + 1) -
            7 * (-3 : ℤ) : ℤ) : ℂ) / 7) =
        Complex.exp (((-Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-2 + (-3 : ℤ) * ((-3 : ℤ) + 1) - 2 * (4 * (-3 : ℤ)) * (4 * (-3 : ℤ) + 1) -
          7 * (-3 : ℤ) : ℤ) = -1 + 14 * (-17) := by
      decide
    rw [ha, ← exp_add_int_mul_two_pi_mul_I (((-Real.pi / 7 : ℝ) : ℂ) * Complex.I) (-17)]
    congr 1
    push_cast
    ring
  have hm2 :
      Complex.exp (Complex.I * Real.pi *
          ((-2 + (-2 : ℤ) * ((-2 : ℤ) + 1) - 2 * (4 * (-2 : ℤ)) * (4 * (-2 : ℤ) + 1) -
            7 * (-2 : ℤ) : ℤ) : ℂ) / 7) = 1 := by
    have ha :
        (-2 + (-2 : ℤ) * ((-2 : ℤ) + 1) - 2 * (4 * (-2 : ℤ)) * (4 * (-2 : ℤ) + 1) -
          7 * (-2 : ℤ) : ℤ) = 0 + 14 * (-7) := by
      decide
    rw [ha, ← Complex.exp_zero, ← exp_add_int_mul_two_pi_mul_I 0 (-7)]
    congr 1
    push_cast
    ring
  have hm1 :
      Complex.exp (Complex.I * Real.pi *
          ((-2 + (-1 : ℤ) * ((-1 : ℤ) + 1) - 2 * (4 * (-1 : ℤ)) * (4 * (-1 : ℤ) + 1) -
            7 * (-1 : ℤ) : ℤ) : ℂ) / 7) =
        -Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-2 + (-1 : ℤ) * ((-1 : ℤ) + 1) - 2 * (4 * (-1 : ℤ)) * (4 * (-1 : ℤ) + 1) -
          7 * (-1 : ℤ) : ℤ) = 2 + 7 + 14 * (-2) := by
      decide
    have hpi :
        Complex.exp (Complex.I * Real.pi * ((2 + 7 + 14 * (-2) : ℤ) : ℂ) / 7) =
          Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I) := by
      rw [← exp_add_int_mul_two_pi_mul_I
        (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I) (-2)]
      congr 1
      push_cast
      ring
    rw [ha, hpi, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h0 :
      Complex.exp (Complex.I * Real.pi *
          ((-2 + (0 : ℤ) * ((0 : ℤ) + 1) - 2 * (4 * (0 : ℤ)) * (4 * (0 : ℤ) + 1) -
            7 * (0 : ℤ) : ℤ) : ℂ) / 7) =
        Complex.exp (((-2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-2 + (0 : ℤ) * ((0 : ℤ) + 1) - 2 * (4 * (0 : ℤ)) * (4 * (0 : ℤ) + 1) -
          7 * (0 : ℤ) : ℤ) = -2 := by
      decide
    rw [ha]
    congr 1
    push_cast
    ring
  have h1 :
      Complex.exp (Complex.I * Real.pi *
          ((-2 + (1 : ℤ) * ((1 : ℤ) + 1) - 2 * (4 * (1 : ℤ)) * (4 * (1 : ℤ) + 1) -
            7 * (1 : ℤ) : ℤ) : ℂ) / 7) =
        -Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-2 + (1 : ℤ) * ((1 : ℤ) + 1) - 2 * (4 * (1 : ℤ)) * (4 * (1 : ℤ) + 1) -
          7 * (1 : ℤ) : ℤ) = 2 + 7 + 14 * (-4) := by
      decide
    have hpi :
        Complex.exp (Complex.I * Real.pi * ((2 + 7 + 14 * (-4) : ℤ) : ℂ) / 7) =
          Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I) := by
      rw [← exp_add_int_mul_two_pi_mul_I
        (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I) (-4)]
      congr 1
      push_cast
      ring
    rw [ha, hpi, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 :
      Complex.exp (Complex.I * Real.pi *
          ((-2 + (2 : ℤ) * ((2 : ℤ) + 1) - 2 * (4 * (2 : ℤ)) * (4 * (2 : ℤ) + 1) -
            7 * (2 : ℤ) : ℤ) : ℂ) / 7) = 1 := by
    have ha :
        (-2 + (2 : ℤ) * ((2 : ℤ) + 1) - 2 * (4 * (2 : ℤ)) * (4 * (2 : ℤ) + 1) -
          7 * (2 : ℤ) : ℤ) = 0 + 14 * (-11) := by
      decide
    rw [ha, ← Complex.exp_zero, ← exp_add_int_mul_two_pi_mul_I 0 (-11)]
    congr 1
    push_cast
    ring
  have h3 :
      Complex.exp (Complex.I * Real.pi *
          ((-2 + (3 : ℤ) * ((3 : ℤ) + 1) - 2 * (4 * (3 : ℤ)) * (4 * (3 : ℤ) + 1) -
            7 * (3 : ℤ) : ℤ) : ℂ) / 7) =
        Complex.exp (((-Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
    have ha :
        (-2 + (3 : ℤ) * ((3 : ℤ) + 1) - 2 * (4 * (3 : ℤ)) * (4 * (3 : ℤ) + 1) -
          7 * (3 : ℤ) : ℤ) = -1 + 14 * (-23) := by
      decide
    rw [ha, ← exp_add_int_mul_two_pi_mul_I (((-Real.pi / 7 : ℝ) : ℂ) * Complex.I) (-23)]
    congr 1
    push_cast
    ring
  rw [hm3, hm2, hm1, h0, h1, h2, h3]
  have hcomb :
      (7 : ℂ) *
          ((1 / ((7 : ℕ) : ℂ) ^ 2) *
            (7 * Complex.exp (((-Real.pi / 7 : ℝ) : ℂ) * Complex.I) +
              (7 * 1 +
                (7 * -Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) +
                  (7 * Complex.exp (((-2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) +
                    (7 * -Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) +
                      (7 * 1 + 7 * Complex.exp (((-Real.pi / 7 : ℝ) : ℂ) * Complex.I)))))))) =
        2 + 2 * Complex.exp (((-Real.pi / 7 : ℝ) : ℂ) * Complex.I) -
          2 * Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have h7re :
      ∀ z : ℂ,
        7 * z.re =
          ((7 : ℂ) * z).re := fun z => by
    simp
  rw [h7re, hcomb]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.re_ofNat, Complex.im_ofNat]
  rw [neg_div, Real.cos_neg, show -2 * Real.pi / 7 = -(2 * Real.pi / 7) by ring, Real.cos_neg]
  ring

/-- For `N = 7`, `u = 1`, `v = 2`, and any `T ≠ 0`, the continuous cross-correlation magnitude
`‖zcLowPassCorr 7 1 2 T tau‖` is not constant in `tau`. -/
theorem exists_norm_zcLowPassCrossCorr_ne {T : ℝ} (hT : T ≠ 0) :
    ∃ τ₁ τ₂ : ℝ, ‖zcLowPassCorr 7 1 2 T τ₁‖ ≠ ‖zcLowPassCorr 7 1 2 T τ₂‖ := by
  refine ⟨0, T / 2, ?_⟩
  have h7odd : Odd 7 := by decide
  have hcop : Nat.Coprime ((1 : ℤ) - 2).natAbs 7 := by decide
  have hn0 : ‖zcLowPassCorr 7 1 2 T 0‖ = 1 / Real.sqrt 7 := by
    simpa using norm_zcLowPassCrossCorr_sample 7 h7odd 1 2 hcop hT 0
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos1 : Real.cos (Real.pi / 4) < Real.cos (Real.pi / 7) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hcos2 : Real.cos (2 * Real.pi / 7) < Real.cos (Real.pi / 4) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hsqrt2_lo : (14 / 10 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_hi : Real.sqrt 2 < (3 / 2 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hre_gt : (53 / 20 : ℝ) < 7 * (zcLowPassCorr 7 1 2 T (T / 2)).re := by
    rw [zcLowPassCrossCorr_seven_half_re hT]
    linarith
  have hsqrt7_lt : Real.sqrt 7 < (53 / 20 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt7_pos : 0 < Real.sqrt 7 := by positivity
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hlt_re : 1 / Real.sqrt 7 < (zcLowPassCorr 7 1 2 T (T / 2)).re := by
    have h1 : (1 / Real.sqrt 7) * 7 = Real.sqrt 7 := by
      field_simp [hsqrt7_pos.ne']
      exact hsq7.symm
    linarith
  have hlt_norm : ‖zcLowPassCorr 7 1 2 T 0‖ < ‖zcLowPassCorr 7 1 2 T (T / 2)‖ := by
    rw [hn0]
    exact hlt_re.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact ne_of_lt hlt_norm

end Papers.arxiv_2311_01035

end
