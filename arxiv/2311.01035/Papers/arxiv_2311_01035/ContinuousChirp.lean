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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Chirp Zadoff--Chu Signals and Dirichlet Kernels

This module formalizes the time-continuous chirp Zadoff--Chu (ZC) signal `zcChirp` from Section 4
and the normalized Dirichlet kernel `zcDirichletKernel` from Section 4 and Appendix C.1 of
Gregoratti, Arteaga, and Broquetas, *"Mathematical Properties of the Zadoff--Chu Sequences"*
(`arXiv:2311.01035v1`), under standard Lean axioms.

## Main declarations

- `zcChirp`, `zcChirp_def`: periodic chirp-like continuous Zadoff--Chu signal
- `zcChirp_eq_of_mem_Ico`, `norm_zcChirp`, `zcChirp_zero`, `zcChirp_periodic`, `zcChirp_sample`:
  fundamental-interval formula, unimodularity, normalization at `0`, `T`-periodicity, and discrete
  sampling identity
- `tendsto_zcChirp_left_T`, `continuous_zcChirp`, `hasDerivAt_zcChirp_Ioo`,
  `not_differentiableAt_zcChirp_mul`, `tendsto_zcChirp_instFreq_left_T`,
  `zcChirp_max_instFreq_gt`: continuity on `ℝ`, piecewise smoothness on `(0, T)`,
  non-differentiability at period multiples `m * T`, and instantaneous frequency limit and bound
- `zcDirichletKernel`, `zcDirichletKernel_def`, `zcDirichletKernel_eq_sum_exp`,
  `zcDirichletKernel_neg`, `zcDirichletKernel_periodic`, `zcDirichletKernel_add_int`,
  `zcDirichletKernel_intCast`, `zcDirichletKernel_of_not_intCast`, `zcDirichletKernel_eq_ite`,
  `continuous_zcDirichletKernel`: normalized Dirichlet kernel `D_N`, symmetries, integer-shift
  invariance, and closed-form trigonometric formulas

## Source correspondence

- Chirp ZC signal definition, continuity, non-differentiability, and instantaneous frequency limit
  and bound (`tendsto_zcChirp_instFreq_left_T`, `zcChirp_max_instFreq_gt`): Section 4
- Normalized Dirichlet kernel (`zcDirichletKernel`, `zcDirichletKernel_add_int`,
  `zcDirichletKernel_intCast`, `zcDirichletKernel_of_not_intCast`, `zcDirichletKernel_eq_ite`):
  Section 4 and Appendix C.1
-/

@[expose] public section

namespace AddCircle

/-- The Dirichlet kernel of order `N` on `AddCircle T`, defined as the real part of the
symmetric Fourier polynomial `∑ k ∈ Finset.Icc (-N : ℤ) N, fourier k x`. -/
noncomputable def dirichletKernel {T : ℝ} (N : ℕ) (x : AddCircle T) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourier k x).re

private theorem ofReal_dirichletKernel {T : ℝ} (N : ℕ) (x : AddCircle T) :
    (dirichletKernel N x : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourier k x := by
  unfold dirichletKernel
  refine Complex.conj_eq_iff_re.mp ?_
  rw [map_sum]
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
    exact fourier_neg.symm

private theorem dirichletKernel_neg {T : ℝ} (N : ℕ) (x : AddCircle T) :
    dirichletKernel N (-x) = dirichletKernel N x := by
  unfold dirichletKernel
  congr 1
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
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      rw [← AddCircle.coe_neg, fourier_coe_apply, fourier_coe_apply]
      congr 1
      push_cast
      ring

private theorem dirichletKernel_zero_right {T : ℝ} (N : ℕ) :
    dirichletKernel N (0 : AddCircle T) = 2 * (N : ℝ) + 1 := by
  unfold dirichletKernel
  simp only [fourier_eval_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one,
    Complex.natCast_re]
  have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [h]
  push_cast
  ring

private theorem dirichletKernel_coe_of_sin_ne_zero (N : ℕ) {z : ℝ}
    (hsin : Real.sin (Real.pi * z) ≠ 0) :
    dirichletKernel N (z : UnitAddCircle) =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * z) / Real.sin (Real.pi * z) := by
  induction N with
  | zero =>
    unfold dirichletKernel
    simp [hsin]
  | succ N ih =>
    have hsplit :
        Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ))
            (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hstep :
        dirichletKernel (N + 1) (z : UnitAddCircle) =
          dirichletKernel N (z : UnitAddCircle) +
            2 * Real.cos (2 * ((N : ℝ) + 1) * Real.pi * z) := by
      unfold dirichletKernel
      rw [hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
        Complex.add_re, Complex.add_re]
      have hre (k : ℤ) :
          (fourier k (z : UnitAddCircle)).re = Real.cos (2 * Real.pi * (k : ℝ) * z) := by
        rw [fourier_coe_apply]
        have harg :
            2 * Real.pi * Complex.I * (k : ℂ) * (z : ℂ) / (1 : ℝ) =
              ((2 * Real.pi * (k : ℝ) * z : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      rw [hre (-((N + 1 : ℕ) : ℤ)), hre ((N + 1 : ℕ) : ℤ)]
      have hcos :
          Real.cos (2 * Real.pi * ((-((N + 1 : ℕ) : ℤ) : ℤ) : ℝ) * z) =
            Real.cos (2 * ((N : ℝ) + 1) * Real.pi * z) := by
        have hneg :
            2 * Real.pi * ((-((N + 1 : ℕ) : ℤ) : ℤ) : ℝ) * z =
              -(2 * ((N : ℝ) + 1) * Real.pi * z) := by
          push_cast
          ring
        rw [hneg, Real.cos_neg]
      have hcos' :
          Real.cos (2 * Real.pi * (((N + 1 : ℕ) : ℤ) : ℝ) * z) =
            Real.cos (2 * ((N : ℝ) + 1) * Real.pi * z) := by
        congr 1
        push_cast
        ring
      rw [hcos, hcos']
      ring
    rw [hstep, ih, eq_div_iff hsin, add_mul, div_mul_cancel₀ _ hsin]
    have hadd := Real.sin_add (2 * ((N : ℝ) + 1) * Real.pi * z) (Real.pi * z)
    have hsub := Real.sin_sub (2 * ((N : ℝ) + 1) * Real.pi * z) (Real.pi * z)
    have h1 :
        (2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * z =
          2 * ((N : ℝ) + 1) * Real.pi * z + Real.pi * z := by
      push_cast
      ring
    have h2 :
        (2 * (N : ℝ) + 1) * Real.pi * z =
          2 * ((N : ℝ) + 1) * Real.pi * z - Real.pi * z := by
      ring
    rw [h1, h2, hadd, hsub]
    ring

private theorem continuous_dirichletKernel {T : ℝ} (N : ℕ) :
    Continuous (dirichletKernel (T := T) N) := by
  unfold dirichletKernel
  fun_prop

end AddCircle

namespace Papers.arxiv_2311_01035

/-- Chirp-like continuous Zadoff--Chu signal of length `N`, root `u`, and period `T` at time `t`,
defined on `[0, T)` by `exp(-i * pi * u * (N * t * (N * t + T)) / (N * T ^ 2))` and extended
periodically modulo `T`. -/
noncomputable def zcChirp (N : ℕ) (u : ℤ) (T t : ℝ) : ℂ :=
  let s := Int.fract (t / T) * T
  Complex.exp (-Complex.I * Real.pi * u * (N * s * (N * s + T)) / (N * T ^ 2))

/-- Unfolding lemma for `zcChirp`. -/
theorem zcChirp_def (N : ℕ) (u : ℤ) (T t : ℝ) :
    zcChirp N u T t =
      let s := Int.fract (t / T) * T
      Complex.exp (-Complex.I * Real.pi * u * (N * s * (N * s + T)) / (N * T ^ 2)) :=
  rfl

private noncomputable def zcChirpBase (N : ℕ) (u : ℤ) (T t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * u * (N * t * (N * t + T)) / (N * T ^ 2))

/-- On `[0, T)`, `zcChirp N u T t` equals the unreduced chirp exponential. -/
theorem zcChirp_eq_of_mem_Ico (N : ℕ) (u : ℤ) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Set.Ico 0 T) :
    zcChirp N u T t =
      Complex.exp (-Complex.I * Real.pi * u * (N * t * (N * t + T)) / (N * T ^ 2)) := by
  rw [zcChirp_def]
  dsimp only
  have hmem : t / T ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr ht.2⟩
  rw [Int.fract_eq_self.mpr hmem, div_mul_cancel₀ t hT.ne']

/-- The chirp Zadoff--Chu signal has constant unit modulus everywhere on `ℝ`. -/
@[simp]
theorem norm_zcChirp (N : ℕ) (u : ℤ) (T t : ℝ) : ‖zcChirp N u T t‖ = 1 := by
  rw [zcChirp_def]
  dsimp only
  set s : ℝ := Int.fract (t / T) * T
  have hexp :
      -Complex.I * Real.pi * u * (N * s * (N * s + T)) / (N * T ^ 2) =
        ((-(Real.pi * u * (N * s * (N * s + T)) / (N * T ^ 2)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- At `t = 0`, the chirp Zadoff--Chu signal takes the value `1`. -/
@[simp]
theorem zcChirp_zero (N : ℕ) (u : ℤ) (T : ℝ) : zcChirp N u T 0 = 1 := by
  rw [zcChirp_def]
  simp

/-- For any nonzero period `T`, `zcChirp N u T` is periodic with period `T`. -/
theorem zcChirp_periodic (N : ℕ) (u : ℤ) {T : ℝ} (hT : T ≠ 0) :
    Function.Periodic (zcChirp N u T) T := by
  intro t
  rw [zcChirp_def, zcChirp_def]
  simp only [add_div, div_self hT, Int.fract_add_one]

/-- Sampling `zcChirp N u T` at `t = n * T / N` recovers `zcSeq N u n` when `N` is odd. -/
theorem zcChirp_sample (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ} (hT : 0 < T) (n : ℤ) :
    zcChirp N u T (n * T / N) = zcSeq N u n := by
  have hNpos : 0 < N := hN.pos
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  set q : ℤ := n / (N : ℤ)
  set r : ℤ := n % (N : ℤ)
  have hdiv : (n : ℝ) * T / N / T = (q : ℝ) + (r : ℝ) / N := by
    have hn : (n : ℝ) = (N : ℝ) * q + r := by
      exact_mod_cast (Int.mul_ediv_add_emod n N).symm
    have hNneR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    field_simp [hT.ne', hNneR]
    linarith
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg n (by positivity)
  have hrN : (r : ℝ) < N := Int.cast_lt.mpr (Int.emod_lt_of_pos n (by positivity))
  have hfract : Int.fract ((n : ℝ) * T / N / T) = (r : ℝ) / N := by
    rw [hdiv, Int.fract_intCast_add,
      Int.fract_eq_self.mpr ⟨div_nonneg hr0 (Nat.cast_nonneg N),
        (div_lt_one (Nat.cast_pos.mpr hNpos)).mpr hrN⟩]
  rw [zcChirp_def]
  dsimp only
  rw [hfract]
  have hexp :
      -Complex.I * Real.pi * u *
          (N * (((r : ℝ) / N * T : ℝ) : ℂ) * (N * (((r : ℝ) / N * T : ℝ) : ℂ) + T)) /
          (N * T ^ 2) =
        -Complex.I * Real.pi * u * (r * (r + 1)) / N := by
    push_cast
    field_simp [hNne, hTne]
  rw [hexp, ← zcSeq_eq_exp]
  exact zcSeq_congr N hN u (Int.mod_modEq n N)

private lemma zcChirpBase_T (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ} (hT : 0 < T) :
    zcChirpBase N u T T = 1 := by
  obtain ⟨k, rfl⟩ := hN
  have hNne : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [zcChirpBase]
  have hexp :
      -Complex.I * Real.pi * u * ((2 * k + 1 : ℕ) * T * ((2 * k + 1 : ℕ) * T + T)) /
          ((2 * k + 1 : ℕ) * T ^ 2) =
        ((-u * (k + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hNne, hTne]
    ring
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

private lemma continuous_zcChirpBase (N : ℕ) (u : ℤ) (T : ℝ) :
    Continuous (zcChirpBase N u T) := by
  unfold zcChirpBase
  fun_prop

/-- As `t` approaches `T` from the left, `zcChirp N u T t` converges to `zcChirp N u T 0 = 1`. -/
theorem tendsto_zcChirp_left_T (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (zcChirp N u T) (nhdsWithin T (Set.Iio T)) (nhds (zcChirp N u T 0)) := by
  rw [zcChirp_zero, ← zcChirpBase_T N hN u hT]
  have htend :
      Filter.Tendsto (zcChirpBase N u T) (nhdsWithin T (Set.Iio T))
        (nhds (zcChirpBase N u T T)) :=
    (continuous_zcChirpBase N u T).continuousAt.continuousWithinAt
  refine htend.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Iio T) (Ioi_mem_nhds hT)] with t ht
  exact (zcChirp_eq_of_mem_Ico N u hT ⟨ht.2.le, ht.1⟩).symm

/-- For odd `N` and `0 < T`, `zcChirp N u T` is continuous on `ℝ`. -/
theorem continuous_zcChirp (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ} (hT : 0 < T) :
    Continuous (zcChirp N u T) := by
  have hIco : ∀ t ∈ Set.Ico 0 T, ContinuousAt (zcChirp N u T) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hright : ContinuousWithinAt (zcChirp N u T) (Set.Ici 0) 0 := by
        rw [continuousWithinAt_Ioi_iff_Ici.symm]
        have hbase : ContinuousWithinAt (zcChirpBase N u T) (Set.Ioi 0) 0 :=
          (continuous_zcChirpBase N u T).continuousAt.continuousWithinAt
        have h0 : zcChirp N u T 0 = zcChirpBase N u T 0 := by simp [zcChirpBase]
        refine hbase.congr_of_eventuallyEq ?_ h0
        filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hT)] with y hy
        exact zcChirp_eq_of_mem_Ico N u hT ⟨hy.1.le, hy.2⟩
      have hleft : ContinuousWithinAt (zcChirp N u T) (Set.Iic 0) 0 := by
        rw [continuousWithinAt_Iio_iff_Iic.symm]
        have hshift :
            Filter.Tendsto (fun y : ℝ => y + T) (nhdsWithin 0 (Set.Iio 0))
              (nhdsWithin T (Set.Iio T)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous fun y : ℝ => y + T := continuous_id.add continuous_const
            simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y hy
            exact add_lt_of_neg_of_le hy le_rfl
        have hcomp := (tendsto_zcChirp_left_T N hN u hT).comp hshift
        refine hcomp.congr' (Filter.Eventually.of_forall fun y => ?_)
        rw [Function.comp_apply]
        exact zcChirp_periodic N u hT.ne' y
      rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
      exact hleft.union hright
    · have hmem : Set.Ioo 0 T ∈ nhds t := Ioo_mem_nhds htpos ht.2
      have heq : zcChirpBase N u T =ᶠ[nhds t] zcChirp N u T := by
        filter_upwards [hmem] with y hy
        exact (zcChirp_eq_of_mem_Ico N u hT ⟨hy.1.le, hy.2⟩).symm
      exact (continuous_zcChirpBase N u T).continuousAt.congr heq
  rw [continuous_iff_continuousAt]
  intro x
  set k : ℤ := ⌊x / T⌋
  set t : ℝ := Int.fract (x / T) * T
  have htIco : t ∈ Set.Ico 0 T :=
    ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
      (mul_lt_iff_lt_one_left hT).mpr (Int.fract_lt_one _)⟩
  have hxt : x - k * T = t := by
    dsimp [t, k]
    rw [Int.fract]
    field_simp [hT.ne']
  have hshift : ContinuousAt (fun y : ℝ => zcChirp N u T (y - k * T)) x := by
    refine (hIco t htIco).comp_of_eq ?_ hxt
    exact (continuous_sub_right _).continuousAt
  refine hshift.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hper := (zcChirp_periodic N u hT.ne').int_mul k (y - k * T)
  rw [sub_add_cancel] at hper
  exact hper.symm

private lemma hasDerivAt_zcChirpBase (N : ℕ) (hN : N ≠ 0) (u : ℤ) {T : ℝ} (hT : 0 < T)
    (t : ℝ) :
    HasDerivAt (zcChirpBase N u T)
      (-Complex.I * Real.pi * u * (2 * N * t + T) / T ^ 2 * zcChirpBase N u T t) t := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (N : ℂ) * x) N t := by
    simpa using hid.const_mul (N : ℂ)
  have h2 : HasDerivAt (fun x : ℝ => (N : ℂ) * x + T) N t := by
    simpa using h1.add_const (T : ℂ)
  have hmul :
      HasDerivAt (fun x : ℝ => ((N : ℂ) * x) * ((N : ℂ) * x + T))
        (N * ((N : ℂ) * t + T) + ((N : ℂ) * t) * N) t :=
    h1.mul h2
  set c : ℂ := -Complex.I * Real.pi * u / (N * T ^ 2)
  have hexp :
      HasDerivAt (fun x : ℝ => c * (((N : ℂ) * x) * ((N : ℂ) * x + T)))
        (c * (N * ((N : ℂ) * t + T) + ((N : ℂ) * t) * N)) t :=
    hmul.const_mul c
  have hcexp := hexp.cexp
  have hfun :
      (fun x : ℝ => Complex.exp (c * (((N : ℂ) * x) * ((N : ℂ) * x + T)))) =
        zcChirpBase N u T := by
    ext x
    rw [zcChirpBase]
    congr 1
    dsimp [c]
    ring
  rw [hfun] at hcexp
  have hderiv :
      Complex.exp (c * (((N : ℂ) * t) * ((N : ℂ) * t + T))) *
          (c * (N * ((N : ℂ) * t + T) + ((N : ℂ) * t) * N)) =
        -Complex.I * Real.pi * u * (2 * N * t + T) / T ^ 2 * zcChirpBase N u T t := by
    have hbase : Complex.exp (c * (((N : ℂ) * t) * ((N : ℂ) * t + T))) = zcChirpBase N u T t :=
      congr_fun hfun t
    rw [hbase]
    dsimp [c]
    field_simp [hNne, hTne]
    ring
  rwa [hderiv] at hcexp

/-- On `(0, T)`, `zcChirp N u T` has derivative
`-i * pi * u * (2 * N * t + T) / T ^ 2 * zcChirp N u T t`. -/
theorem hasDerivAt_zcChirp_Ioo (N : ℕ) (hN : N ≠ 0) (u : ℤ) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (zcChirp N u T)
      (-Complex.I * Real.pi * u * (2 * N * t + T) / T ^ 2 * zcChirp N u T t) t := by
  have heq : zcChirp N u T =ᶠ[nhds t] zcChirpBase N u T := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact zcChirp_eq_of_mem_Ico N u hT ⟨hy.1.le, hy.2⟩
  have hbase := hasDerivAt_zcChirpBase N hN u hT t
  have hval : zcChirp N u T t = zcChirpBase N u T t :=
    zcChirp_eq_of_mem_Ico N u hT ⟨ht.1.le, ht.2⟩
  rw [hval]
  exact hbase.congr_of_eventuallyEq heq

/-- When `N` is odd, `u ≠ 0`, and `0 < T`, `zcChirp N u T` is not differentiable at `m * T`. -/
theorem not_differentiableAt_zcChirp_mul (N : ℕ) (hN : Odd N) {u : ℤ} (hu : u ≠ 0) {T : ℝ}
    (hT : 0 < T) (m : ℤ) : ¬ DifferentiableAt ℝ (zcChirp N u T) (m * T) := by
  intro hm
  have h0 : DifferentiableAt ℝ (zcChirp N u T) 0 := by
    have hm' : DifferentiableAt ℝ (zcChirp N u T) (0 + m * T) := by simpa using hm
    have hshift : DifferentiableAt ℝ (zcChirp N u T ∘ fun x : ℝ => x + m * T) 0 :=
      DifferentiableAt.comp 0 hm' ((hasDerivAt_id 0).add_const (m * T)).differentiableAt
    have hfun : (zcChirp N u T ∘ fun x : ℝ => x + m * T) = zcChirp N u T := by
      ext x
      exact (zcChirp_periodic N u hT.ne').int_mul m x
    rwa [hfun] at hshift
  obtain ⟨f', hf'⟩ := h0
  have hL : HasDerivAt (zcChirp N u T) (f' 1) 0 := hf'.hasDerivAt
  have hNne : N ≠ 0 := hN.pos.ne'
  have hright :
      HasDerivWithinAt (zcChirp N u T)
        (-Complex.I * Real.pi * u * (2 * (N : ℂ) * (0 : ℝ) + T) / T ^ 2 * zcChirpBase N u T 0)
        (Set.Ici 0) 0 := by
    refine (hasDerivAt_zcChirpBase N hNne u hT 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE hT] with y hy
      exact zcChirp_eq_of_mem_Ico N u hT hy
    · exact zcChirp_eq_of_mem_Ico N u hT ⟨le_rfl, hT⟩
  have hL_right :
      f' 1 =
        -Complex.I * Real.pi * u * (2 * (N : ℂ) * (0 : ℝ) + T) / T ^ 2 *
          zcChirpBase N u T 0 := by
    have hclm := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hL.hasDerivWithinAt hright
    simpa using congrArg (fun φ : ℝ →L[ℝ] ℂ => φ 1) hclm
  have hleft_base :
      HasDerivAt (zcChirpBase N u T ∘ fun x : ℝ => x + T)
        (-Complex.I * Real.pi * u * (2 * N * T + T) / T ^ 2 * zcChirpBase N u T T) 0 := by
    simpa [Function.comp_def] using
      (hasDerivAt_zcChirpBase N hNne u hT T).scomp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).add_const T) (by simp)
  have hleft :
      HasDerivWithinAt (zcChirp N u T)
        (-Complex.I * Real.pi * u * (2 * N * T + T) / T ^ 2 * zcChirpBase N u T T)
        (Set.Iic 0) 0 := by
    refine hleft_base.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioc_mem_nhdsLE (neg_lt_zero.mpr hT)] with y hy
      rw [Function.comp_apply, ← zcChirp_periodic N u hT.ne' y]
      rcases eq_or_lt_of_le hy.2 with rfl | hy0
      · rw [zcChirp_periodic N u hT.ne' 0, zero_add, zcChirp_zero, zcChirpBase_T N hN u hT]
      · exact zcChirp_eq_of_mem_Ico N u hT ⟨by linarith [hy.1], by linarith⟩
    · rw [Function.comp_apply, zero_add, zcChirp_zero, zcChirpBase_T N hN u hT]
  have hL_left :
      f' 1 = -Complex.I * Real.pi * u * (2 * N * T + T) / T ^ 2 * zcChirpBase N u T T := by
    have hclm := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq hL.hasDerivWithinAt hleft
    simpa using congrArg (fun φ : ℝ →L[ℝ] ℂ => φ 1) hclm
  have hb0 : zcChirpBase N u T 0 = 1 := by simp [zcChirpBase]
  have hbT : zcChirpBase N u T T = 1 := zcChirpBase_T N hN u hT
  have heq :
      -Complex.I * Real.pi * u * (2 * (N : ℂ) * (0 : ℝ) + T) / T ^ 2 =
        -Complex.I * Real.pi * u * (2 * N * T + T) / T ^ 2 := by
    have h := hL_right.symm.trans hL_left
    rwa [hb0, hbT, mul_one, mul_one] at h
  have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNne
  have hune : (u : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod : -Complex.I * Real.pi * u * (2 * N * T) / T ^ 2 = 0 := by
    have h0 : (2 * (N : ℂ) * ((0 : ℝ) : ℂ) + T) = T := by simp
    rw [h0] at heq
    linear_combination -heq
  simp [Complex.I_ne_zero, hpi, hune, hNneC, hTne] at hprod

/-- For `0 < N`, `1 ≤ u`, and `0 < T`, the maximum instantaneous frequency
`u * (2 * N + 1) / (2 * T)` strictly exceeds the discrete sampling rate `N / T`. -/
theorem zcChirp_max_instFreq_gt (N : ℕ) (hN : 0 < N) (u : ℕ) (hu : 1 ≤ u) {T : ℝ} (hT : 0 < T) :
    (N : ℝ) / T < (u : ℝ) * (2 * N + 1) / (2 * T) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu' : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu
  rw [div_lt_div_iff₀ hT (by positivity)]
  have hu1 : 2 * (N : ℝ) + 1 ≤ (u : ℝ) * (2 * N + 1) :=
    le_mul_of_one_le_left (by positivity) hu'
  have hmul : (2 * (N : ℝ) + 1) * T ≤ (u : ℝ) * (2 * N + 1) * T :=
    mul_le_mul_of_nonneg_right hu1 hT.le
  linarith

/-- As `t` approaches `T` from the left, the instantaneous frequency
`u * (2 * N * t + T) / (2 * T ^ 2)` of `zcChirp N u T` on `(0, T)` converges to
`u * (2 * N + 1) / (2 * T)`. -/
theorem tendsto_zcChirp_instFreq_left_T (N : ℕ) (u : ℤ) {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (fun t : ℝ => (u : ℝ) * (2 * N * t + T) / (2 * T ^ 2))
      (nhdsWithin T (Set.Iio T)) (nhds ((u : ℝ) * (2 * N + 1) / (2 * T))) := by
  have hval :
      (u : ℝ) * (2 * N * T + T) / (2 * T ^ 2) = (u : ℝ) * (2 * N + 1) / (2 * T) := by
    field_simp [hT.ne']
  rw [← hval]
  have hc : Continuous fun t : ℝ => (u : ℝ) * (2 * N * t + T) / (2 * T ^ 2) := by fun_prop
  exact hc.continuousAt.continuousWithinAt

/-- Normalized Dirichlet kernel `D_N(z) = (1 / N) * AddCircle.dirichletKernel ((N - 1) / 2) z`
associated with a Zadoff--Chu signal of length `N`. -/
noncomputable def zcDirichletKernel (N : ℕ) (z : ℝ) : ℝ :=
  (1 / (N : ℝ)) * AddCircle.dirichletKernel ((N - 1) / 2) (z : UnitAddCircle)

/-- Unfolding lemma for `zcDirichletKernel`. -/
theorem zcDirichletKernel_def (N : ℕ) (z : ℝ) :
    zcDirichletKernel N z =
      (1 / (N : ℝ)) * AddCircle.dirichletKernel ((N - 1) / 2) (z : UnitAddCircle) :=
  rfl

/-- Complex exponential sum representation of `zcDirichletKernel`. -/
theorem zcDirichletKernel_eq_sum_exp (N : ℕ) (hN : Odd N) (z : ℝ) :
    (zcDirichletKernel N z : ℂ) =
      (1 / (N : ℂ)) *
        ∑ k ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ),
          Complex.exp (-2 * Complex.I * Real.pi * k * z) := by
  obtain ⟨M, rfl⟩ := hN
  rw [zcDirichletKernel_def]
  push_cast
  rw [AddCircle.ofReal_dirichletKernel]
  congr 1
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
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring

/-- The normalized Dirichlet kernel is an even function on `ℝ`. -/
@[simp]
theorem zcDirichletKernel_neg (N : ℕ) (z : ℝ) :
    zcDirichletKernel N (-z) = zcDirichletKernel N z := by
  rw [zcDirichletKernel_def, zcDirichletKernel_def, AddCircle.coe_neg,
    AddCircle.dirichletKernel_neg]

/-- The normalized Dirichlet kernel is periodic with period `1`. -/
theorem zcDirichletKernel_periodic (N : ℕ) : Function.Periodic (zcDirichletKernel N) 1 := by
  intro z
  rw [zcDirichletKernel_def, zcDirichletKernel_def, AddCircle.coe_add_period]

/-- Shifting the argument of `zcDirichletKernel N` by any integer `m` leaves its value unchanged. -/
theorem zcDirichletKernel_add_int (N : ℕ) (z : ℝ) (m : ℤ) :
    zcDirichletKernel N (z + m) = zcDirichletKernel N z := by
  simpa using (zcDirichletKernel_periodic N).int_mul m z

/-- At any integer `m`, the normalized Dirichlet kernel `zcDirichletKernel N` equals `1` when
`N` is odd. -/
theorem zcDirichletKernel_intCast (N : ℕ) (hN : Odd N) (m : ℤ) :
    zcDirichletKernel N m = 1 := by
  obtain ⟨M, rfl⟩ := hN
  have hM : (2 * M + 1 - 1) / 2 = M := by omega
  have hNne : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [zcDirichletKernel_def, hM]
  have hcoe : ((m : ℝ) : UnitAddCircle) = 0 := by
    simp
  rw [hcoe, AddCircle.dirichletKernel_zero_right]
  push_cast
  field_simp [hNne]

/-- Outside the integers, the normalized Dirichlet kernel `zcDirichletKernel N` has the closed-form
trigonometric expression `sin (pi * N * z) / (N * sin (pi * z))` when `N` is odd. -/
theorem zcDirichletKernel_of_not_intCast (N : ℕ) (hN : Odd N) {z : ℝ} (hz : ∀ m : ℤ, z ≠ m) :
    zcDirichletKernel N z = Real.sin (Real.pi * N * z) / (N * Real.sin (Real.pi * z)) := by
  obtain ⟨M, rfl⟩ := hN
  have hM : (2 * M + 1 - 1) / 2 = M := by omega
  have hNne : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  rw [zcDirichletKernel_def, hM]
  have hsin : Real.sin (Real.pi * z) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    exact hz m (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  rw [AddCircle.dirichletKernel_coe_of_sin_ne_zero M hsin]
  push_cast
  have harg : (2 * (M : ℝ) + 1) * Real.pi * z = Real.pi * (2 * (M : ℝ) + 1) * z := by ring
  rw [harg]
  field_simp [hNne, hsin]

/-- Closed-form trigonometric expression for `zcDirichletKernel` when `N` is odd. -/
theorem zcDirichletKernel_eq_ite (N : ℕ) (hN : Odd N) (z : ℝ) [Decidable (∃ m : ℤ, z = m)] :
    zcDirichletKernel N z =
      if ∃ m : ℤ, z = m then 1
      else Real.sin (Real.pi * N * z) / (N * Real.sin (Real.pi * z)) := by
  split_ifs with hz
  · obtain ⟨m, rfl⟩ := hz
    exact zcDirichletKernel_intCast N hN m
  · exact zcDirichletKernel_of_not_intCast N hN (fun m hm => hz ⟨m, hm⟩)

/-- The normalized Dirichlet kernel `zcDirichletKernel N` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_zcDirichletKernel (N : ℕ) : Continuous (zcDirichletKernel N) := by
  rw [show zcDirichletKernel N = _ from funext (zcDirichletKernel_def N)]
  exact continuous_const.mul
    ((AddCircle.continuous_dirichletKernel ((N - 1) / 2)).comp continuous_quotient_mk')

end Papers.arxiv_2311_01035

end
