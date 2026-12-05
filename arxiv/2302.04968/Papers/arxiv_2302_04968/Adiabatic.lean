module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Gereon Koßmann, Timo
   Ziegler, René Schwonnek, "Elementary Proof of QAOA Convergence", arXiv:2302.04968,
   https://arxiv.org/abs/2302.04968, DOI: https://doi.org/10.1088/1367-2630/ad59bb. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04968.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Adiabatic Theorem Without Gap Condition (Theorem 2)

This module proves **Theorem 2** (`adiabatic_theorem`, `\label{theorem:AdiabaticTheorem}` in
`main.tex:270-285`, citing Teufel 2001) unconditionally under
standard Lean axioms for any finite-dimensional complex inner product space `E`:

- Let `H ∈ C²([0, 1], ℒ(E))` be a family of self-adjoint operators, and let `U_T(t) := Ũ_T(t T)`
  be the unique quasi-adiabatic evolution solving `(d/ds) Ũ_T(s) = -i H(s / T) Ũ_T(s)`,
  `Ũ_T(0) = 1`.
- Let `λ(t)` be an eigenvalue of `H(t)` with spectral projection `ℙ(t)` onto `ker(H(t) - λ(t) 1)`.
- Let `P ∈ C²([0, 1], ℒ(E))` be a family of projections with `H(t) P(t) = λ(t) P(t)` for all
  `t ∈ [0, 1]` and `P(t) = ℙ(t)` for almost every `t ∈ [0, 1]`.
- Then `lim_{T → ∞} (1 - P(t)) U_T(t) P(0) = 0` uniformly in `t ∈ [0, 1]`.
-/

public section

noncomputable section

open scoped InnerProductSpace
open Set Filter Topology MeasureTheory

namespace Papers.arxiv_2302_04968

section UnitaryEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem inner_self_eq_ofReal_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (v : F) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow ‖v‖ 2).symm

/-- Unitary operators on a complex Hilbert space preserve norms and have operator norm `≤ 1`. -/
theorem norm_le_one_of_mem_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    ‖U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound U zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hsq : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← Complex.ofReal_inj, ← inner_self_eq_ofReal_norm_sq (U v),
      ← inner_self_eq_ofReal_norm_sq v, ← ContinuousLinearMap.adjoint_inner_right]
    change ⟪v, (star U * U) v⟫_ℂ = ⟪v, v⟫_ℂ
    rw [(Unitary.mem_iff.mp hU).1]
    rfl
  nlinarith [norm_nonneg (U v), norm_nonneg v]

/-- An orthogonal projection `Q` (`Q * Q = Q`, `IsSelfAdjoint Q`) has operator norm `≤ 1`. -/
theorem norm_le_one_of_orthProj {Q : E →L[ℂ] E} (hsa : IsSelfAdjoint Q) (hid : Q * Q = Q) :
    ‖Q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hre : ‖Q v‖ ^ 2 = (⟪v, Q v⟫_ℂ).re := by
    have h1 := inner_self_eq_ofReal_norm_sq (Q v)
    have h2 : ⟪Q v, Q v⟫_ℂ = ⟪v, Q v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change ⟪v, (star Q * Q) v⟫_ℂ = ⟪v, Q v⟫_ℂ
      rw [hsa.star_eq, hid]
    rw [← Complex.ofReal_re (‖Q v‖ ^ 2), ← h1, h2]
  have hcs : (⟪v, Q v⟫_ℂ).re ≤ ‖v‖ * ‖Q v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm v (Q v))
  nlinarith [norm_nonneg (Q v), norm_nonneg v]

/-- For a continuous skew-adjoint generator `p : ℝ → E →L[ℂ] E`, `TauCeti.dysonSeriesLeft p t`
is unitary for all `t : ℝ`. -/
theorem dysonSeriesLeft_mem_unitary {p : ℝ → E →L[ℂ] E} (hp : Continuous p)
    (hskew : ∀ t, star (p t) = -p t) (t : ℝ) :
    TauCeti.dysonSeriesLeft p t ∈ unitary (E →L[ℂ] E) := by
  set U := TauCeti.dysonSeriesLeft p
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ star (U r) * U r) 0 s := fun s ↦ by
    have hU := TauCeti.hasDerivAt_dysonSeriesLeft hp s
    have hstar : HasDerivAt (fun r ↦ star (U r)) (star (p s * U s)) s := hU.star
    refine (hstar.mul hU).congr_deriv ?_
    rw [star_mul, hskew s]
    simp [mul_assoc]
  have hconst : star (U t) * U t = star (U 0) * U 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hleft : star (U t) * U t = 1 := by
    simpa [U, TauCeti.dysonSeriesLeft_zero] using hconst
  have hinv := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t
  have hstareq : star (U t) = TauCeti.dysonSeries (-p) t := by
    calc star (U t) = star (U t) * (U t * TauCeti.dysonSeries (-p) t) := by rw [hinv, mul_one]
      _ = (star (U t) * U t) * TauCeti.dysonSeries (-p) t := by rw [mul_assoc]
      _ = TauCeti.dysonSeries (-p) t := by rw [hleft, one_mul]
  rw [Unitary.mem_iff]
  exact ⟨hleft, by rw [hstareq]; exact hinv⟩

/-- The quasi-adiabatic evolution `U_T(t)` of a continuous self-adjoint family `H` on `[0, 1]`
is unitary for all `T` and `t`. -/
theorem quasiAdiabaticEvolution_mem_unitary {H : ℝ → E →L[ℂ] E}
    (hH_cont : ContinuousOn H (Icc 0 1)) (hH_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t))
    {T : ℝ} (t : ℝ) :
    quasiAdiabaticEvolution H T t ∈ unitary (E →L[ℂ] E) := by
  have hp_cont : Continuous (fun r : ℝ ↦ (-Complex.I) • H (clampUnit (r / T))) :=
    (hH_cont.comp_continuous (continuous_clampUnit.comp (continuous_id.div_const T))
      fun _ ↦ clampUnit_mem_Icc _).const_smul (-Complex.I)
  have hp_skew : ∀ r : ℝ, star ((-Complex.I) • H (clampUnit (r / T))) =
      -((-Complex.I) • H (clampUnit (r / T))) := fun r ↦ by
    rw [star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      (hH_sa _ (clampUnit_mem_Icc _)).star_eq, neg_smul, neg_neg]
  rw [quasiAdiabaticEvolution_eq, unrescaledEvolution_eq]
  exact dysonSeriesLeft_mem_unitary hp_cont hp_skew (t * T)

/-- Continuity of `t ↦ quasiAdiabaticEvolution H T t`. -/
theorem continuous_quasiAdiabaticEvolution {H : ℝ → E →L[ℂ] E}
    (hH_cont : ContinuousOn H (Icc 0 1)) (T : ℝ) :
    Continuous (fun t ↦ quasiAdiabaticEvolution H T t) := by
  have hp_cont : Continuous (fun r : ℝ ↦ (-Complex.I) • H (clampUnit (r / T))) :=
    (hH_cont.comp_continuous (continuous_clampUnit.comp (continuous_id.div_const T))
      fun _ ↦ clampUnit_mem_Icc _).const_smul (-Complex.I)
  have hUT_eq : (fun t ↦ quasiAdiabaticEvolution H T t) =
      (TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H (clampUnit (r / T)))) ∘
        (fun r ↦ r * T) := by
    funext r; rw [Function.comp_apply, quasiAdiabaticEvolution_eq, unrescaledEvolution_eq]
  rw [hUT_eq]
  exact (TauCeti.continuous_dysonSeriesLeft hp_cont).comp (continuous_id.mul continuous_const)

/-- On `[0, 1]`, `t ↦ quasiAdiabaticEvolution H T t` satisfies
`(d/dt) U_T(t) = -i T H(t) U_T(t)` for `T > 0`. -/
theorem hasDerivAt_quasiAdiabaticEvolution {H : ℝ → E →L[ℂ] E}
    (hH_cont : ContinuousOn H (Icc 0 1)) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun r ↦ quasiAdiabaticEvolution H T r)
      (((-Complex.I * (T : ℂ)) • H t) * quasiAdiabaticEvolution H T t) t := by
  have hp_cont : Continuous (fun r : ℝ ↦ (-Complex.I) • H (clampUnit (r / T))) :=
    (hH_cont.comp_continuous (continuous_clampUnit.comp (continuous_id.div_const T))
      fun _ ↦ clampUnit_mem_Icc _).const_smul (-Complex.I)
  have h1 := TauCeti.hasDerivAt_dysonSeriesLeft hp_cont (t * T)
  have h2 : HasDerivAt (fun r : ℝ ↦ r * T) T t := by
    simpa using (hasDerivAt_id t).mul_const T
  have hcomp := HasDerivAt.scomp t h1 h2
  have heq : (fun r ↦ quasiAdiabaticEvolution H T r) =
      (TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H (clampUnit (r / T)))) ∘
        (fun r ↦ r * T) := by
    funext r; rw [Function.comp_apply, quasiAdiabaticEvolution_eq, unrescaledEvolution_eq]
  rw [heq]
  refine hcomp.congr_deriv ?_
  have hclamp : clampUnit (t * T / T) = t := by
    rw [mul_div_cancel_right₀ t hT.ne', clampUnit_eq_self ht]
  rw [hclamp, quasiAdiabaticEvolution_eq, unrescaledEvolution_eq]
  set U0 := TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H (clampUnit (r / T))) (t * T)
  calc T • (((-Complex.I) • H t) * U0)
      = (T : ℂ) • (((-Complex.I) • H t) * U0) := (Complex.coe_smul _ _).symm
    _ = ((T : ℂ) • ((-Complex.I) • H t)) * U0 := (smul_mul_assoc _ _ _).symm
    _ = (((T : ℂ) * (-Complex.I)) • H t) * U0 := by rw [smul_smul]
    _ = ((-Complex.I * (T : ℂ)) • H t) * U0 := by rw [mul_comm (T : ℂ)]

/-- **Uniqueness of the quasi-adiabatic ODE (Equation (11))**: any continuous solution `Ũ` on
`[0, T]` satisfying `(d/ds) Ũ(s) = -i H(s / T) Ũ(s)` on `(0, T)` and `Ũ(0) = 1` agrees with
`quasiAdiabaticEvolution H T t` at `s = t T` for all `t ∈ [0, 1]`. -/
theorem eq_quasiAdiabaticEvolution_of_hasDerivAt {H : ℝ → E →L[ℂ] E}
    (hH_cont : ContinuousOn H (Icc 0 1)) (hH_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t))
    {T : ℝ} (hT : 0 < T) {Utilde : ℝ → E →L[ℂ] E}
    (hU_cont : ContinuousOn Utilde (Icc 0 T))
    (hU_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt Utilde (((-Complex.I) • H (s / T)) * Utilde s) s)
    (hU0 : Utilde 0 = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Utilde (t * T) = quasiAdiabaticEvolution H T t := by
  have hp_cont : Continuous (fun r : ℝ ↦ (-Complex.I) • H (clampUnit (r / T))) :=
    (hH_cont.comp_continuous (continuous_clampUnit.comp (continuous_id.div_const T))
      fun _ ↦ clampUnit_mem_Icc _).const_smul (-Complex.I)
  have hp_skew : ∀ r : ℝ, star ((-Complex.I) • H (clampUnit (r / T))) =
      -((-Complex.I) • H (clampUnit (r / T))) := fun r ↦ by
    rw [star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      (hH_sa _ (clampUnit_mem_Icc _)).star_eq, neg_smul, neg_neg]
  set V := unrescaledEvolution H T
  have hV_eq : V = TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H (clampUnit (r / T))) := by
    funext s; exact unrescaledEvolution_eq H T s
  have hV_unit : ∀ s, V s ∈ unitary (E →L[ℂ] E) := fun s ↦ by
    rw [hV_eq]; exact dysonSeriesLeft_mem_unitary hp_cont hp_skew s
  let g : ℝ → E →L[ℂ] E := fun s ↦ star (V s) * Utilde s
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    rw [show g = fun s ↦ star (V s) * Utilde s from rfl, hV_eq]
    exact ((TauCeti.continuous_dysonSeriesLeft hp_cont).star.continuousOn).mul hU_cont
  have hg_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt g 0 s := fun s hs ↦ by
    have hV_d : HasDerivAt V (((-Complex.I) • H (clampUnit (s / T))) * V s) s := by
      rw [hV_eq]; exact TauCeti.hasDerivAt_dysonSeriesLeft hp_cont s
    have hU_d := hU_deriv s hs
    have hs_mem : s / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1.le hT.le, (div_le_one hT).mpr hs.2.le⟩
    refine (hV_d.star.mul hU_d).congr_deriv ?_
    rw [star_mul, hp_skew s, clampUnit_eq_self hs_mem]
    simp [mul_assoc]
  have hs_le : t * T ∈ Icc 0 T := ⟨mul_nonneg ht.1 hT.le, by nlinarith [ht.2]⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_le.1
    (hg_cont.mono (Icc_subset_Icc_right hs_le.2))
    (fun s hs ↦ hg_deriv s ⟨hs.1, hs.2.trans_le hs_le.2⟩)
    (by simp)
  have hg_eq : g (t * T) = g 0 := by
    simp only [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hg0 : g 0 = 1 := by
    simp [g, hV_eq, TauCeti.dysonSeriesLeft_zero, hU0]
  rw [hg0] at hg_eq
  rw [quasiAdiabaticEvolution_eq]
  calc Utilde (t * T)
      = (V (t * T) * star (V (t * T))) * Utilde (t * T) := by
          rw [(Unitary.mem_iff.mp (hV_unit (t * T))).2, one_mul]
    _ = V (t * T) * g (t * T) := by simp [g, mul_assoc]
    _ = V (t * T) := by rw [hg_eq, mul_one]

end UnitaryEvolution

section TeufelProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]

private def opTrace : (E →L[ℂ] E) →L[ℂ] ℂ :=
  ∑ i, (innerSL ℂ (stdOrthonormalBasis ℂ E i)).comp
    (ContinuousLinearMap.apply ℂ E (stdOrthonormalBasis ℂ E i))

omit [CompleteSpace E] in
private theorem opTrace_apply (A : E →L[ℂ] E) :
    opTrace A = ∑ i, ⟪stdOrthonormalBasis ℂ E i, A (stdOrthonormalBasis ℂ E i)⟫_ℂ := by
  simp [opTrace, ContinuousLinearMap.comp_apply]

omit [CompleteSpace E] in
private theorem opTrace_mul_comm (A B : E →L[ℂ] E) :
    opTrace (A * B) = opTrace (B * A) := by
  let b := stdOrthonormalBasis ℂ E
  simp only [opTrace_apply, mul_apply_eq_comp]
  have hexpand : ∀ (X Y : E →L[ℂ] E),
      ∑ i, ⟪b i, X (Y (b i))⟫_ℂ = ∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ * ⟪b j, Y (b i)⟫_ℂ := by
    intro X Y
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← b.sum_repr' (Y (b i))]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
  rw [hexpand A B, hexpand B A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem opTrace_orthProj_re_pos {Q : E →L[ℂ] E} (hsa : IsSelfAdjoint Q) (hid : Q * Q = Q)
    (hne : Q ≠ 0) :
    0 < (opTrace Q).re ∧ (opTrace Q).im = 0 := by
  let b := stdOrthonormalBasis ℂ E
  have hterm : ∀ i, ⟪b i, Q (b i)⟫_ℂ = ((‖Q (b i)‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [← inner_self_eq_ofReal_norm_sq (Q (b i)), ← ContinuousLinearMap.adjoint_inner_right]
    change ⟪b i, Q (b i)⟫_ℂ = ⟪b i, (star Q * Q) (b i)⟫_ℂ
    rw [hsa.star_eq, hid]
  have hsum : opTrace Q = ((∑ i, ‖Q (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [opTrace_apply]
    simp only [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hnz : ∃ i, Q (b i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext v
    rw [← b.sum_repr' v, map_sum]
    simp [hall]
  obtain ⟨i₀, hi₀⟩ := hnz
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩

private theorem dense_of_ae_Icc {p : ℝ → Prop}
    (hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), p t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ s ∈ Icc (0 : ℝ) 1, |s - t| < ε ∧ p s := by
  intro t ht ε hε
  let a : ℝ := max 0 (t - ε / 2)
  let b : ℝ := min 1 (t + ε / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  have hpos : 0 < (volume.restrict (Icc (0 : ℝ) 1)) (Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hnot : ¬ (Ioo a b ⊆ {s | ¬ p s}) := by
    intro hle
    have h0 : (volume.restrict (Icc (0 : ℝ) 1)) {s | ¬ p s} = 0 := hae
    exact hpos.ne' (le_antisymm ((measure_mono hle).trans h0.le) bot_le)
  rw [Set.not_subset] at hnot
  obtain ⟨s, hs, hps⟩ := hnot
  simp only [Set.mem_ofPred_eq, not_not] at hps
  refine ⟨s, hsub hs, ?_, hps⟩
  rw [abs_lt]
  have ha1 : t - ε / 2 ≤ a := le_max_right _ _
  have hb1 : b ≤ t + ε / 2 := min_le_right _ _
  constructor <;> linarith [hs.1, hs.2]

omit [FiniteDimensional ℂ E] in
private theorem inner_M_apply_re {D : E →L[ℂ] E} (hD_sa : IsSelfAdjoint D) (δ : ℝ) (v : E) :
    (⟪v, (D * D + ((δ ^ 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E)) v⟫_ℂ).re =
      ‖D v‖ ^ 2 + δ ^ 2 * ‖v‖ ^ 2 := by
  have hcalc : ⟪v, (D * D + ((δ ^ 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E)) v⟫_ℂ =
      ((‖D v‖ ^ 2 + δ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
      inner_add_right, inner_smul_right]
    have h1 : ⟪v, D (D v)⟫_ℂ = ⟪D v, D v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪(star D) v, D v⟫_ℂ = ⟪D v, D v⟫_ℂ
      rw [hD_sa.star_eq]
    rw [h1, inner_self_eq_ofReal_norm_sq (D v), inner_self_eq_ofReal_norm_sq v,
      Complex.ofReal_add, Complex.ofReal_mul]
  rw [hcalc, Complex.ofReal_re]

/-- Helper 1 for Theorem 2: self-adjointness of `P`, derivative identities for `P'`, and `C²`
regularity of `λ`. -/
private theorem adiabatic_projection_regularity
    {H : ℝ → E →L[ℂ] E}
    (hH_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t))
    (hH_smooth : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1))
    {lam : ℝ → ℝ}
    (hlam_eig : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : E, v ≠ 0 ∧ H t v = (lam t : ℂ) • v)
    {P : ℝ → E →L[ℂ] E}
    (hP_smooth : ContDiffOn ℝ 2 P (Icc (0 : ℝ) 1))
    (hP_proj : ∀ t ∈ Icc (0 : ℝ) 1, P t * P t = P t)
    (hP_eig : ∀ t ∈ Icc (0 : ℝ) 1, H t * P t = (lam t : ℂ) • P t)
    (hP_ae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      P t = (LinearMap.ker ((H t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection) :
    let P' : ℝ → E →L[ℂ] E := derivWithin P (Icc 0 1)
    (∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, P t * H t = (lam t : ℂ) • P t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, P' t * P t + P t * P' t = P' t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, P t * P' t * P t = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P' t)) ∧
    ContDiffOn ℝ 2 lam (Icc 0 1) := by
  intro P'
  have hP_cont : ContinuousOn P (Icc 0 1) := hP_smooth.continuousOn
  have hP_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P t) := by
    intro t ht
    rw [isSelfAdjoint_iff]
    by_contra hne
    have hpos : 0 < ‖star (P t) - P t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcont_sub : ContinuousOn (fun s ↦ star (P s) - P s) (Icc 0 1) :=
      hP_cont.star.sub hP_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont_sub t ht)
      (‖star (P t) - P t‖ / 2) (half_pos hpos)
    obtain ⟨s, hs_mem, hs_dist, hs_eq⟩ := dense_of_ae_Icc hP_ae t ht δ hδ_pos
    have hclose := hδ hs_mem (by simpa [Real.dist_eq] using hs_dist)
    have hs_sa : star (P s) - P s = 0 := by
      have hstar : star (P s) = P s := by
        rw [hs_eq]
        exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
          (Submodule.starProjection_isSymmetric _)).star_eq
      rw [hstar, sub_self]
    rw [hs_sa, dist_zero_left] at hclose
    linarith
  have hPH : ∀ t ∈ Icc (0 : ℝ) 1, P t * H t = (lam t : ℂ) • P t := fun t ht ↦ by
    have h := congrArg star (hP_eig t ht)
    rw [star_mul, star_smul, Complex.star_def, Complex.conj_ofReal,
      (hP_sa t ht).star_eq, (hH_sa t ht).star_eq] at h
    exact h
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hP_hasDeriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (P' t) (Icc 0 1) t := fun t ht ↦
    (hP_smooth.differentiableOn (by decide) t ht).hasDerivWithinAt
  have hP_hasDerivAt : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' t) t := fun t ht ↦
    (hP_hasDeriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hP'_id : ∀ t ∈ Icc (0 : ℝ) 1, P' t * P t + P t * P' t = P' t := by
    intro t ht
    have hmul : HasDerivWithinAt (fun s ↦ P s * P s) (P' t * P t + P t * P' t) (Icc 0 1) t :=
      (hP_hasDeriv t ht).mul (hP_hasDeriv t ht)
    have heq := (hP_hasDeriv t ht).congr (fun s hs ↦ hP_proj s hs) (hP_proj t ht)
    rw [← hmul.derivWithin (huniq t ht), heq.derivWithin (huniq t ht)]
  have hPP'P : ∀ t ∈ Icc (0 : ℝ) 1, P t * P' t * P t = 0 := by
    intro t ht
    have h1 := congrArg (fun X ↦ P t * X * P t) (hP'_id t ht)
    have ha : P t * (P' t * P t) * P t = P t * P' t * P t := by
      rw [← mul_assoc (P t) (P' t) (P t), mul_assoc (P t * P' t), hP_proj t ht]
    have hb : P t * (P t * P' t) * P t = P t * P' t * P t := by
      rw [← mul_assoc (P t) (P t) (P' t), hP_proj t ht]
    have h2 : P t * P' t * P t + P t * P' t * P t = P t * P' t * P t := by
      calc P t * P' t * P t + P t * P' t * P t
          = P t * (P' t * P t) * P t + P t * (P t * P' t) * P t := by rw [ha, hb]
        _ = P t * (P' t * P t + P t * P' t) * P t := by simp only [mul_add, add_mul]
        _ = P t * P' t * P t := h1
    exact add_left_cancel (by simpa using h2 : P t * P' t * P t + P t * P' t * P t =
      P t * P' t * P t + 0)
  have hP'_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P' t) := by
    intro t ht
    have h1 := (hP_hasDeriv t ht).star
    have h2 := (hP_hasDeriv t ht).congr (fun s hs ↦ (hP_sa s hs).star_eq) (hP_sa t ht).star_eq
    rw [isSelfAdjoint_iff, ← h1.derivWithin (huniq t ht), h2.derivWithin (huniq t ht)]
  have htr_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ opTrace (P s)) 0 t := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have h1 : HasDerivAt (fun s ↦ opTrace (P s)) (opTrace (P' t)) t :=
      ((opTrace (E := E)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hP_hasDerivAt t ht)
    refine h1.congr_deriv ?_
    rw [← hP'_id t ht_icc, map_add]
    have htr1 : opTrace (P' t * P t) = 0 := by
      calc opTrace (P' t * P t) = opTrace (P' t * (P t * P t)) := by rw [hP_proj t ht_icc]
        _ = opTrace ((P' t * P t) * P t) := by rw [mul_assoc]
        _ = opTrace (P t * (P' t * P t)) := opTrace_mul_comm _ _
        _ = opTrace (P t * P' t * P t) := by rw [mul_assoc]
        _ = 0 := by rw [hPP'P t ht_icc, map_zero]
    have htr2 : opTrace (P t * P' t) = 0 := by
      calc opTrace (P t * P' t) = opTrace ((P t * P t) * P' t) := by rw [hP_proj t ht_icc]
        _ = opTrace (P t * (P t * P' t)) := by rw [mul_assoc]
        _ = opTrace ((P t * P' t) * P t) := opTrace_mul_comm _ _
        _ = 0 := by rw [hPP'P t ht_icc, map_zero]
    rw [htr1, htr2, add_zero]
  have htr_const : ∀ t ∈ Icc (0 : ℝ) 1, opTrace (P t) = opTrace (P 0) := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((opTrace.continuous.comp_continuousOn hP_cont).mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ htr_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) (by simp)
    simp only [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  obtain ⟨t₀, ht₀_mem, _, ht₀_eq⟩ := dense_of_ae_Icc hP_ae 0 ⟨le_rfl, zero_le_one⟩ 1 zero_lt_one
  have hP0_ne : P t₀ ≠ 0 := by
    obtain ⟨v, hv0, hHv⟩ := hlam_eig t₀ ht₀_mem
    intro h0
    have hv_ker : v ∈ LinearMap.ker ((H t₀).toLinearMap - (lam t₀ : ℂ) • LinearMap.id) := by
      simp [hHv]
    have hPv : P t₀ v = v := by
      rw [ht₀_eq]
      exact Submodule.starProjection_eq_self_iff.mpr hv_ker
    rw [h0, zero_apply] at hPv
    exact hv0 hPv.symm
  have htr_pos := opTrace_orthProj_re_pos (hP_sa t₀ ht₀_mem) (hP_proj t₀ ht₀_mem) hP0_ne
  set r : ℝ := (opTrace (P 0)).re
  have hr_pos : 0 < r := by
    have := congrArg Complex.re (htr_const t₀ ht₀_mem)
    simpa [r] using this ▸ htr_pos.1
  have htr_eq_r : ∀ t ∈ Icc (0 : ℝ) 1, opTrace (P t) = (r : ℂ) := fun t ht ↦ by
    rw [htr_const t ht]
    apply Complex.ext
    · rfl
    · rw [← htr_const t₀ ht₀_mem]; exact htr_pos.2
  have hlam_eq : ∀ t ∈ Icc (0 : ℝ) 1, lam t = (opTrace (H t * P t)).re / r := by
    intro t ht
    have h1 := congrArg opTrace (hP_eig t ht)
    rw [map_smul, htr_eq_r t ht, smul_eq_mul] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    exact (eq_div_iff hr_pos.ne').mpr hre.symm
  have hlam_smooth : ContDiffOn ℝ 2 lam (Icc 0 1) := by
    have hHP : ContDiffOn ℝ 2 (fun t ↦ H t * P t) (Icc 0 1) := hH_smooth.mul hP_smooth
    have h1 : ContDiffOn ℝ 2 (fun t ↦ Complex.reCLM ((opTrace.restrictScalars ℝ) (H t * P t)))
        (Icc 0 1) :=
      (Complex.reCLM.comp (opTrace.restrictScalars ℝ)).contDiff.comp_contDiffOn hHP
    have htr_sm : ContDiffOn ℝ 2 (fun t ↦ (opTrace (H t * P t)).re / r) (Icc 0 1) := by
      simpa [div_eq_mul_inv] using h1.mul contDiffOn_const
    exact htr_sm.congr hlam_eq
  exact ⟨hP_sa, hPH, hP'_id, hPP'P, hP'_sa, hlam_smooth⟩

omit [FiniteDimensional ℂ E] in
/-- Helper 2 for Theorem 2: Kato's intertwining evolution `U_A` and Duhamel norm estimate. -/
private theorem adiabatic_duhamel_bound
    {H P P' : ℝ → E →L[ℂ] E} {lam : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 0 1))
    (hH_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t))
    (hP_cont : ContinuousOn P (Icc 0 1))
    (hP'_cont : ContinuousOn P' (Icc 0 1))
    (hP_hasDerivAt : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' t) t)
    (hP_proj : ∀ t ∈ Icc (0 : ℝ) 1, P t * P t = P t)
    (hP_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P t))
    (hP'_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P' t))
    (hP'_id : ∀ t ∈ Icc (0 : ℝ) 1, P' t * P t + P t * P' t = P' t)
    (hPP'P : ∀ t ∈ Icc (0 : ℝ) 1, P t * P' t * P t = 0)
    (hP_eig : ∀ t ∈ Icc (0 : ℝ) 1, H t * P t = (lam t : ℂ) • P t)
    (hPH : ∀ t ∈ Icc (0 : ℝ) 1, P t * H t = (lam t : ℂ) • P t)
    {T : ℝ} (hT : 0 < T) :
    let K : ℝ → E →L[ℂ] E := fun t ↦ P' t * P t - P t * P' t
    let genA : ℝ → E →L[ℂ] E :=
      fun s ↦ ((-Complex.I * (T : ℂ)) • H (clampUnit s)) + K (clampUnit s)
    let UA : ℝ → E →L[ℂ] E := TauCeti.dysonSeriesLeft genA
    Continuous genA ∧
    (∀ t, UA t ∈ unitary (E →L[ℂ] E)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - P t) * quasiAdiabaticEvolution H T t * P 0‖ ≤
        ‖∫ s in (0 : ℝ)..t, star (quasiAdiabaticEvolution H T s) *
          ((1 - P s) * P' s * P s) * UA s‖ := by
  intro K genA UA
  have hK_cont : ContinuousOn K (Icc 0 1) :=
    (hP'_cont.mul hP_cont).sub (hP_cont.mul hP'_cont)
  have hK_skew : ∀ t ∈ Icc (0 : ℝ) 1, star (K t) = -K t := fun t ht ↦ by
    simp only [K, star_sub, star_mul, (hP_sa t ht).star_eq, (hP'_sa t ht).star_eq, neg_sub]
  have hKP_comm : ∀ t ∈ Icc (0 : ℝ) 1, K t * P t - P t * K t = P' t := fun t ht ↦ by
    have h0 := hPP'P t ht
    calc K t * P t - P t * K t
        = (P' t * (P t * P t) - P t * P' t * P t) -
            (P t * P' t * P t - (P t * P t) * P' t) := by
            simp only [K, sub_mul, mul_sub, mul_assoc]
      _ = P' t * P t + P t * P' t := by
            rw [hP_proj t ht, h0, sub_zero, zero_sub, sub_neg_eq_add]
      _ = P' t := hP'_id t ht
  have hKP : ∀ t ∈ Icc (0 : ℝ) 1, K t * P t = (1 - P t) * P' t * P t := fun t ht ↦ by
    calc K t * P t = P' t * (P t * P t) - P t * P' t * P t := by
            simp only [K, sub_mul, mul_assoc]
      _ = P' t * P t - P t * P' t * P t := by rw [hP_proj t ht]
      _ = (1 - P t) * P' t * P t := by simp only [sub_mul, one_mul]
  have hgenA_cont : Continuous genA := by
    have h1 : Continuous (fun s ↦ (-Complex.I * (T : ℂ)) • H (clampUnit s)) :=
      (hH_cont.comp_continuous continuous_clampUnit clampUnit_mem_Icc).const_smul
        (-Complex.I * (T : ℂ))
    have h2 : Continuous (fun s ↦ K (clampUnit s)) :=
      hK_cont.comp_continuous continuous_clampUnit clampUnit_mem_Icc
    exact h1.add h2
  have hgenA_skew : ∀ s : ℝ, star (genA s) = -genA s := fun s ↦ by
    simp only [genA, star_add, star_smul, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, (hH_sa _ (clampUnit_mem_Icc s)).star_eq,
      hK_skew _ (clampUnit_mem_Icc s), neg_add, ← neg_smul]
    simp
  have hUA_unit : ∀ t : ℝ, UA t ∈ unitary (E →L[ℂ] E) := fun t ↦
    dysonSeriesLeft_mem_unitary hgenA_cont hgenA_skew t
  have hUA_intertwine : ∀ t ∈ Icc (0 : ℝ) 1, P t * UA t = UA t * P 0 := by
    intro t ht
    let g : ℝ → E →L[ℂ] E := fun s ↦ star (UA s) * P s * UA s
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (((TauCeti.continuous_dysonSeriesLeft hgenA_cont).star.continuousOn).mul hP_cont).mul
        (TauCeti.continuous_dysonSeriesLeft hgenA_cont).continuousOn
    have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 s := fun s hs ↦ by
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have hU := TauCeti.hasDerivAt_dysonSeriesLeft hgenA_cont s
      have hP_d := hP_hasDerivAt s hs
      refine ((hU.star.mul hP_d).mul hU).congr_deriv ?_
      rw [star_mul, hgenA_skew s]
      simp only [genA, clampUnit_eq_self hs_icc, Pi.mul_apply]
      have hcommH : H s * P s = P s * H s := by rw [hP_eig s hs_icc, hPH s hs_icc]
      have hcommK : K s * P s - P s * K s = P' s := hKP_comm s hs_icc
      have hmid :
          - (((-Complex.I * (T : ℂ)) • H s) + K s) * P s + P' s +
            P s * (((-Complex.I * (T : ℂ)) • H s) + K s) = 0 := by
        simp only [neg_add, add_mul, mul_add, neg_mul, smul_mul_assoc, mul_smul_comm, hcommH]
        rw [← hcommK]
        abel
      calc (star (UA s) * -((-Complex.I * ↑T) • H s + K s) * P s + star (UA s) * P' s) * UA s +
              star (UA s) * P s * (((-Complex.I * ↑T) • H s + K s) * UA s)
          = star (UA s) * (-((-Complex.I * ↑T) • H s + K s) * P s + P' s +
              P s * ((-Complex.I * ↑T) • H s + K s)) * UA s := by
              simp only [mul_add, add_mul, mul_assoc]
        _ = 0 := by rw [hmid, mul_zero, zero_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hg_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) (by simp)
    simp only [intervalIntegral.integral_zero] at hftc
    have hgeq : g t = g 0 := sub_eq_zero.mp hftc.symm
    have hg0 : g 0 = P 0 := by simp [g, UA, TauCeti.dysonSeriesLeft_zero]
    rw [hg0] at hgeq
    calc P t * UA t
        = (UA t * star (UA t)) * (P t * UA t) := by
            rw [(Unitary.mem_iff.mp (hUA_unit t)).2, one_mul]
      _ = UA t * g t := by simp [g, mul_assoc]
      _ = UA t * P 0 := by rw [hgeq]
  refine ⟨hgenA_cont, hUA_unit, fun t ht ↦ ?_⟩
  let UT := fun s ↦ quasiAdiabaticEvolution H T s
  have hUT_cont : Continuous UT := continuous_quasiAdiabaticEvolution hH_cont T
  have hUT_unit : ∀ s, UT s ∈ unitary (E →L[ℂ] E) := fun s ↦
    quasiAdiabaticEvolution_mem_unitary hH_cont hH_sa s
  let h : ℝ → E →L[ℂ] E := fun s ↦ star (UT s) * UA s
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    (hUT_cont.star.continuousOn).mul (TauCeti.continuous_dysonSeriesLeft hgenA_cont).continuousOn
  have hh_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt h (star (UT s) * K s * UA s) s := fun s hs ↦ by
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have h1 := hasDerivAt_quasiAdiabaticEvolution hH_cont hT hs_icc
    have h2 := TauCeti.hasDerivAt_dysonSeriesLeft hgenA_cont s
    refine (h1.star.mul h2).congr_deriv ?_
    set uT : E →L[ℂ] E := UT s
    set uA : E →L[ℂ] E := UA s
    change star (((-Complex.I * (T : ℂ)) • H s) * uT) * uA +
        star uT * ((((-Complex.I * (T : ℂ)) • H (clampUnit s)) + K (clampUnit s)) * uA) =
      star uT * K s * uA
    rw [clampUnit_eq_self hs_icc, star_mul, star_smul, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, (hH_sa s hs_icc).star_eq]
    simp only [neg_neg, mul_add, add_mul, mul_assoc, neg_mul, mul_neg, neg_smul,
      smul_mul_assoc, mul_smul_comm]
    abel
  have hint : IntervalIntegrable (fun s ↦ star (UT s) * K s * UA s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact (((hUT_cont.star.continuousOn).mul hK_cont).mul
      (TauCeti.continuous_dysonSeriesLeft hgenA_cont).continuousOn).mono
      (Icc_subset_Icc_right ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hh_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hh_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hint
  have hh0 : h 0 = 1 := by
    simp [h, UT, UA, quasiAdiabaticEvolution_zero, TauCeti.dysonSeriesLeft_zero]
  rw [hh0] at hftc
  have hdiff : (UA t - UT t) * P 0 =
      UT t * (∫ s in (0 : ℝ)..t, star (UT s) * ((1 - P s) * P' s * P s) * UA s) := by
    have hmul : UA t - UT t = UT t * (∫ s in (0 : ℝ)..t, star (UT s) * K s * UA s) := by
      rw [hftc, mul_sub, mul_one]
      simp only [h, ← mul_assoc, (Unitary.mem_iff.mp (hUT_unit t)).2, one_mul]
    rw [hmul, mul_assoc]
    congr 1
    let mulR : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
      (ContinuousLinearMap.mul ℝ (E →L[ℂ] E)).flip (P 0)
    have hmulR : (∫ s in (0 : ℝ)..t, star (UT s) * K s * UA s) * P 0 =
        ∫ s in (0 : ℝ)..t, (star (UT s) * K s * UA s) * P 0 :=
      (mulR.intervalIntegral_comp_comm hint).symm
    rw [hmulR]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [mul_assoc, mul_assoc, ← hUA_intertwine s hs_icc, ← mul_assoc, ← mul_assoc,
      mul_assoc (star (UT s)), hKP s hs_icc]
  have hkill : (1 - P t) * UA t * P 0 = 0 := by
    rw [mul_assoc, ← hUA_intertwine t ht, ← mul_assoc, sub_mul, one_mul, hP_proj t ht,
      sub_self, zero_mul]
  have hneg : -((1 - P t) * UT t * P 0) = (1 - P t) * ((UA t - UT t) * P 0) := by
    calc -((1 - P t) * UT t * P 0)
        = (1 - P t) * UA t * P 0 - (1 - P t) * UT t * P 0 := by rw [hkill, zero_sub]
      _ = (1 - P t) * ((UA t - UT t) * P 0) := by simp [mul_sub, sub_mul, mul_assoc]
  have h1P_norm : ‖1 - P t‖ ≤ 1 :=
    norm_le_one_of_orthProj ((IsSelfAdjoint.one _).sub (hP_sa t ht))
      (by simp [mul_sub, sub_mul, hP_proj t ht])
  have hUT_norm : ‖UT t‖ ≤ 1 := norm_le_one_of_mem_unitary (hUT_unit t)
  calc ‖(1 - P t) * UT t * P 0‖
      = ‖-((1 - P t) * UT t * P 0)‖ := (norm_neg _).symm
    _ = ‖(1 - P t) * (UT t * ∫ s in (0 : ℝ)..t,
          star (UT s) * ((1 - P s) * P' s * P s) * UA s)‖ := by
        rw [hneg, hdiff]
    _ ≤ ‖1 - P t‖ * ‖UT t * ∫ s in (0 : ℝ)..t, star (UT s) * ((1 - P s) * P' s * P s) * UA s‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖UT t‖ * ‖∫ s in (0 : ℝ)..t, star (UT s) * ((1 - P s) * P' s * P s) * UA s‖) :=
        mul_le_mul h1P_norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ ‖∫ s in (0 : ℝ)..t, star (UT s) * ((1 - P s) * P' s * P s) * UA s‖ := by
        rw [one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hUT_norm

/-- Helper 3 for Theorem 2: invertibility and Dominated Convergence for the regularized
resolvent error `Eop δ s = δ² ((H s - λ s)² + δ²)⁻¹ (1 - P s)`. -/
private theorem adiabatic_resolvent_dct
    {H P P' : ℝ → E →L[ℂ] E} {lam : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 0 1))
    (hH_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t))
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hP_cont : ContinuousOn P (Icc 0 1))
    (hP'_cont : ContinuousOn P' (Icc 0 1))
    (hP_proj : ∀ t ∈ Icc (0 : ℝ) 1, P t * P t = P t)
    (hP_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P t))
    (hP_ae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      P t = (LinearMap.ker ((H t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection) :
    let D : ℝ → E →L[ℂ] E := fun s ↦ H s - (lam s : ℂ) • 1
    let M : ℝ → ℝ → E →L[ℂ] E := fun δ s ↦ D s * D s + ((δ ^ 2 : ℝ) : ℂ) • 1
    let Eop : ℝ → ℝ → E →L[ℂ] E := fun δ s ↦ ((δ ^ 2 : ℝ) : ℂ) • (Ring.inverse (M δ s) * (1 - P s))
    (∀ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (M δ s)) ∧
    Tendsto (fun n : ℕ ↦
      ∫ s in Icc (0 : ℝ) 1, ‖Eop (1 / ((n : ℝ) + 1)) s * P' s * P s‖) atTop (𝓝 0) := by
  intro D M Eop
  have hD_cont : ContinuousOn D (Icc 0 1) :=
    hH_cont.sub ((Complex.ofRealCLM.continuous.comp_continuousOn hlam_cont).smul continuousOn_const)
  have hD_sa : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s) := fun s hs ↦ by
    refine (hH_sa s hs).sub ?_
    rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  have hM_unit : ∀ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (M δ s) := by
    intro δ hδ s hs
    have hinj : Function.Injective (M δ s).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hre : ‖D s v‖ ^ 2 + δ ^ 2 * ‖v‖ ^ 2 = 0 := by
        rw [← inner_M_apply_re (hD_sa s hs) δ v]
        have hMv : (D s * D s + ((δ ^ 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E)) v = 0 := hv
        rw [hMv, inner_zero_right, Complex.zero_re]
      have hvn : ‖v‖ ^ 2 = 0 := by
        have h1 : 0 ≤ ‖D s v‖ ^ 2 := sq_nonneg _
        have h2 : 0 ≤ δ ^ 2 * ‖v‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have h3 : δ ^ 2 * ‖v‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hδ.ne')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvn)
    have hbij : Function.Bijective (M δ s).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : E ≃L[ℂ] E := (LinearEquiv.ofBijective (M δ s).toLinearMap hbij).toContinuousLinearEquiv
    exact ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
      by ext v; exact e.apply_symm_apply v, by ext v; exact e.symm_apply_apply v⟩, rfl⟩
  have hEop_norm_le : ∀ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ‖Eop δ s‖ ≤ 1 := by
    intro δ hδ s hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    set w : E := Ring.inverse (M δ s) ((1 - P s) v)
    have hMw : M δ s w = (1 - P s) v := by
      change (M δ s * Ring.inverse (M δ s)) ((1 - P s) v) = (1 - P s) v
      rw [Ring.mul_inverse_cancel _ (hM_unit δ hδ s hs), one_apply_eq_self]
    have hinner : (⟪w, (1 - P s) v⟫_ℂ).re = ‖D s w‖ ^ 2 + δ ^ 2 * ‖w‖ ^ 2 := by
      rw [← hMw]; exact inner_M_apply_re (hD_sa s hs) δ w
    have h1P_norm : ‖1 - P s‖ ≤ 1 :=
      norm_le_one_of_orthProj ((IsSelfAdjoint.one _).sub (hP_sa s hs))
        (by simp [mul_sub, sub_mul, hP_proj s hs])
    have hcs : δ ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
      have h1 : δ ^ 2 * ‖w‖ ^ 2 ≤ (⟪w, (1 - P s) v⟫_ℂ).re := by linarith [sq_nonneg ‖D s w‖]
      have h2 : (⟪w, (1 - P s) v⟫_ℂ).re ≤ ‖w‖ * ‖(1 - P s) v‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h3 : ‖(1 - P s) v‖ ≤ ‖v‖ := by
        calc ‖(1 - P s) v‖ ≤ ‖1 - P s‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h1P_norm (norm_nonneg v)
          _ = ‖v‖ := one_mul _
      nlinarith [norm_nonneg w]
    have hEw : ‖Eop δ s v‖ = δ ^ 2 * ‖w‖ := by
      simp only [Eop, smul_apply, mul_apply_eq_comp, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg δ), w]
    rw [hEw]
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0, mul_zero]; exact norm_nonneg v
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      nlinarith
  have hEop_tendsto : ∀ s ∈ Icc (0 : ℝ) 1,
      P s = (LinearMap.ker ((H s).toLinearMap - (lam s : ℂ) • LinearMap.id)).starProjection →
      Tendsto (fun n : ℕ ↦ ‖Eop (1 / ((n : ℝ) + 1)) s * P' s * P s‖) atTop (𝓝 0) := by
    intro s hs hPs
    set Ksub : Submodule ℂ E := LinearMap.ker ((H s).toLinearMap - (lam s : ℂ) • LinearMap.id)
    have hD_inv : ∀ u ∈ Ksubᗮ, D s u ∈ Ksubᗮ := by
      intro u hu v hv
      have hDv : D s v = 0 := by simpa [D, Ksub, sub_eq_zero] using hv
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪(star (D s)) v, u⟫_ℂ = 0
      rw [(hD_sa s hs).star_eq, hDv, inner_zero_left]
    let Dre : Ksubᗮ →ₗ[ℂ] Ksubᗮ := (D s).toLinearMap.restrict hD_inv
    have hDre_inj : Function.Injective Dre := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hDu0 : D s u.1 = 0 := congrArg Subtype.val hu
      have huK : u.1 ∈ Ksub := by simpa [D, Ksub, sub_eq_zero] using hDu0
      exact Subtype.ext (inner_self_eq_zero.mp (u.2 u.1 huK))
    let eD : Ksubᗮ ≃L[ℂ] Ksubᗮ :=
      (LinearEquiv.ofBijective Dre ⟨hDre_inj, LinearMap.injective_iff_surjective.mp hDre_inj⟩
        ).toContinuousLinearEquiv
    set Cinv : ℝ := ‖eD.symm.toContinuousLinearMap‖ + 1
    have hlower : ∀ u ∈ Ksubᗮ, ‖u‖ ≤ Cinv * ‖D s u‖ := by
      intro u hu
      have h1 : ‖(⟨u, hu⟩ : Ksubᗮ)‖ = ‖eD.symm (eD ⟨u, hu⟩)‖ := by rw [eD.symm_apply_apply]
      have h2 : ‖eD.symm (eD ⟨u, hu⟩)‖ ≤ ‖eD.symm.toContinuousLinearMap‖ * ‖eD ⟨u, hu⟩‖ :=
        eD.symm.toContinuousLinearMap.le_opNorm (eD ⟨u, hu⟩)
      have h3 : ‖eD ⟨u, hu⟩‖ = ‖D s u‖ := rfl
      have h4 : ‖(⟨u, hu⟩ : Ksubᗮ)‖ = ‖u‖ := rfl
      rw [← h1, h4, h3] at h2
      nlinarith [norm_nonneg (D s u)]
    have hM_inv_sub : ∀ δ > 0, ∀ u ∈ Ksubᗮ, Ring.inverse (M δ s) u ∈ Ksubᗮ := by
      intro δ hδ u hu
      have hM_pres : ∀ x ∈ Ksubᗮ, M δ s x ∈ Ksubᗮ := fun x hx ↦ by
        simp only [M, add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self]
        exact Submodule.add_mem _ (hD_inv _ (hD_inv x hx)) (Submodule.smul_mem _ _ hx)
      let Mre : Ksubᗮ →ₗ[ℂ] Ksubᗮ := (M δ s).toLinearMap.restrict hM_pres
      have hMre_inj : Function.Injective Mre := fun x y hxy ↦ by
        have hM_eq : M δ s x.1 = M δ s y.1 := congrArg Subtype.val hxy
        have hinv_eq := congrArg (fun z ↦ Ring.inverse (M δ s) z) hM_eq
        change (Ring.inverse (M δ s) * M δ s) x.1 = (Ring.inverse (M δ s) * M δ s) y.1 at hinv_eq
        rw [Ring.inverse_mul_cancel _ (hM_unit δ hδ s hs), one_apply_eq_self,
          one_apply_eq_self] at hinv_eq
        exact Subtype.ext hinv_eq
      obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hMre_inj) ⟨u, hu⟩
      have hMw : M δ s w.1 = u := congrArg Subtype.val hw
      have hweq : Ring.inverse (M δ s) u = w.1 := by
        rw [← hMw]
        change (Ring.inverse (M δ s) * M δ s) w.1 = w.1
        rw [Ring.inverse_mul_cancel _ (hM_unit δ hδ s hs), one_apply_eq_self]
      rw [hweq]
      exact w.2
    have hEop_bound : ∀ δ > 0, ‖Eop δ s‖ ≤ δ ^ 2 * Cinv ^ 2 := by
      intro δ hδ
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have h1Pv_mem : (1 - P s) v ∈ Ksubᗮ := by
        rw [hPs, ← Submodule.starProjection_orthogonal']
        exact Submodule.starProjection_apply_mem _ _
      set w : E := Ring.inverse (M δ s) ((1 - P s) v)
      have hw_mem : w ∈ Ksubᗮ := hM_inv_sub δ hδ _ h1Pv_mem
      have hMw : M δ s w = (1 - P s) v := by
        change (M δ s * Ring.inverse (M δ s)) ((1 - P s) v) = (1 - P s) v
        rw [Ring.mul_inverse_cancel _ (hM_unit δ hδ s hs), one_apply_eq_self]
      have hinner : (⟪w, (1 - P s) v⟫_ℂ).re = ‖D s w‖ ^ 2 + δ ^ 2 * ‖w‖ ^ 2 := by
        rw [← hMw]; exact inner_M_apply_re (hD_sa s hs) δ w
      have h1P_norm : ‖1 - P s‖ ≤ 1 :=
        norm_le_one_of_orthProj ((IsSelfAdjoint.one _).sub (hP_sa s hs))
          (by simp [mul_sub, sub_mul, hP_proj s hs])
      have hDw_le : ‖D s w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
        have h1 : ‖D s w‖ ^ 2 ≤ (⟪w, (1 - P s) v⟫_ℂ).re := by
          linarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖w‖)]
        have h2 : (⟪w, (1 - P s) v⟫_ℂ).re ≤ ‖w‖ * ‖(1 - P s) v‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have h3 : ‖(1 - P s) v‖ ≤ ‖v‖ := by
          calc ‖(1 - P s) v‖ ≤ ‖1 - P s‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h1P_norm (norm_nonneg v)
            _ = ‖v‖ := one_mul _
        nlinarith [norm_nonneg w]
      have hlow_sq : ‖w‖ ^ 2 ≤ Cinv ^ 2 * ‖D s w‖ ^ 2 := by
        have := hlower w hw_mem
        nlinarith [norm_nonneg w, norm_nonneg (D s w)]
      have hw_le : ‖w‖ ≤ Cinv ^ 2 * ‖v‖ := by
        by_cases hw0 : ‖w‖ = 0
        · rw [hw0]; positivity
        · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
          have hmul : ‖w‖ ^ 2 ≤ Cinv ^ 2 * (‖w‖ * ‖v‖) :=
            hlow_sq.trans (mul_le_mul_of_nonneg_left hDw_le (sq_nonneg Cinv))
          nlinarith
      have hEw : ‖Eop δ s v‖ = δ ^ 2 * ‖w‖ := by
        simp only [Eop, smul_apply, mul_apply_eq_comp, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ), w]
      rw [hEw]
      nlinarith [sq_nonneg δ]
    refine squeeze_zero (g := fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2 * Cinv ^ 2 * ‖P' s * P s‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have h1 : ‖Eop (1 / ((n : ℝ) + 1)) s * P' s * P s‖ ≤
          ‖Eop (1 / ((n : ℝ) + 1)) s‖ * ‖P' s * P s‖ := by
        rw [mul_assoc]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      exact h1.trans (mul_le_mul_of_nonneg_right
        (hEop_bound (1 / ((n : ℝ) + 1)) (by positivity)) (norm_nonneg _))
    · have hzero : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2 * Cinv ^ 2 * ‖P' s * P s‖)
          atTop (𝓝 (0 ^ 2 * Cinv ^ 2 * ‖P' s * P s‖)) :=
        (((tendsto_one_div_add_atTop_nhds_zero_nat).pow 2).mul_const _).mul_const _
      simpa using hzero
  refine ⟨hM_unit, ?_⟩
  have hbound_int : Integrable (fun s ↦ ‖P' s * P s‖) (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((hP'_cont.mul hP_cont).norm).integrableOn_Icc
  have hcont_Eop : ∀ δ > 0, ContinuousOn (Eop δ) (Icc 0 1) := fun δ hδ ↦ by
    have hM_cont : ContinuousOn (M δ) (Icc 0 1) :=
      (hD_cont.mul hD_cont).add continuousOn_const
    have hMinv_cont : ContinuousOn (fun s ↦ Ring.inverse (M δ s)) (Icc 0 1) := fun s hs ↦ by
      obtain ⟨u, hu⟩ := hM_unit δ hδ s hs
      have hci : ContinuousAt Ring.inverse (M δ s) := by
        rw [← hu]; exact NormedRing.inverse_continuousAt u
      exact hci.comp_continuousWithinAt (hM_cont s hs)
    have h1P_cont : ContinuousOn (fun s ↦ (1 : E →L[ℂ] E) - P s) (Icc 0 1) :=
      continuousOn_const.sub hP_cont
    exact (hMinv_cont.mul h1P_cont).const_smul ((δ ^ 2 : ℝ) : ℂ)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun s ↦ ‖Eop (1 / ((n : ℝ) + 1)) s * P' s * P s‖) (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun n ↦ ((((hcont_Eop _ (by positivity)).mul hP'_cont).mul hP_cont).norm).aestronglyMeasurable
      measurableSet_Icc
  have hdom : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ‖‖Eop (1 / ((n : ℝ) + 1)) s * P' s * P s‖‖ ≤ ‖P' s * P s‖ := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _), mul_assoc]
    calc ‖Eop (1 / ((n : ℝ) + 1)) s * (P' s * P s)‖
        ≤ ‖Eop (1 / ((n : ℝ) + 1)) s‖ * ‖P' s * P s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖P' s * P s‖ :=
          mul_le_mul_of_nonneg_right (hEop_norm_le _ (by positivity) s hs) (norm_nonneg _)
      _ = ‖P' s * P s‖ := one_mul _
  have hlim : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ ‖Eop (1 / ((n : ℝ) + 1)) s * P' s * P s‖) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hP_ae] with s hs hPs
    exact hEop_tendsto s hs hPs
  simpa using tendsto_integral_of_dominated_convergence (fun s ↦ ‖P' s * P s‖) hmeas
    hbound_int hdom hlim

/-- **Theorem 2 (Adiabatic Theorem without Gap Condition, Teufel 2001)**
(`\label{theorem:AdiabaticTheorem}`, `main.tex:270-285`):
Let `H ∈ C²([0, 1], ℒ(E))` be self-adjoint on a finite-dimensional complex Hilbert space `E`,
`λ(t)` an eigenvalue of `H(t)` with spectral projection `ℙ(t)`, and `P ∈ C²([0, 1], ℒ(E))` a
family of projections satisfying `H(t) P(t) = λ(t) P(t)` for all `t ∈ [0, 1]` and `P(t) = ℙ(t)`
for almost all `t ∈ [0, 1]`. Then `(1 - P(t)) U_T(t) P(0) → 0` as `T → ∞`, uniformly for
`t ∈ [0, 1]`. -/
theorem adiabatic_theorem
    {H : ℝ → E →L[ℂ] E}
    (hH_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t))
    (hH_smooth : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1))
    {lam : ℝ → ℝ}
    (hlam_eig : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : E, v ≠ 0 ∧ H t v = (lam t : ℂ) • v)
    {P : ℝ → E →L[ℂ] E}
    (hP_smooth : ContDiffOn ℝ 2 P (Icc (0 : ℝ) 1))
    (hP_proj : ∀ t ∈ Icc (0 : ℝ) 1, P t * P t = P t)
    (hP_eig : ∀ t ∈ Icc (0 : ℝ) 1, H t * P t = (lam t : ℂ) • P t)
    (hP_ae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      P t = (LinearMap.ker ((H t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection) :
    ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - P t) * quasiAdiabaticEvolution H T t * P 0‖ < ε := by
  have hH_cont : ContinuousOn H (Icc 0 1) := hH_smooth.continuousOn
  have hP_cont : ContinuousOn P (Icc 0 1) := hP_smooth.continuousOn
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let P' : ℝ → E →L[ℂ] E := derivWithin P (Icc 0 1)
  have hP'_smooth : ContDiffOn ℝ 1 P' (Icc 0 1) := hP_smooth.derivWithin huniq (m := 1) (by decide)
  have hP'_cont : ContinuousOn P' (Icc 0 1) := hP'_smooth.continuousOn
  have hP_hasDerivAt : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' t) t := fun t ht ↦
    ((hP_smooth.differentiableOn (by decide) t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  -- Step 1: Projection regularity and smoothness of `lam`.
  obtain ⟨hP_sa, hPH, hP'_id, hPP'P, hP'_sa, hlam_smooth⟩ :=
    adiabatic_projection_regularity hH_sa hH_smooth hlam_eig hP_smooth hP_proj hP_eig hP_ae
  -- Step 2: Regularized resolvent invertibility and Dominated Convergence.
  let D : ℝ → E →L[ℂ] E := fun s ↦ H s - (lam s : ℂ) • 1
  let M : ℝ → ℝ → E →L[ℂ] E := fun δ s ↦ D s * D s + ((δ ^ 2 : ℝ) : ℂ) • 1
  let Eop : ℝ → ℝ → E →L[ℂ] E := fun δ s ↦ ((δ ^ 2 : ℝ) : ℂ) • (Ring.inverse (M δ s) * (1 - P s))
  obtain ⟨hM_unit, hDCT⟩ := adiabatic_resolvent_dct hH_cont hH_sa hlam_smooth.continuousOn
    hP_cont hP'_cont hP_proj hP_sa hP_ae
  -- Step 3: Fix `δ = 1 / (n₀ + 1)` making the error integral `< ε / 2`, then integrate by parts.
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hDCT (ε / 2) (half_pos hε)
  set δ : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have herr_lt : (∫ s in Icc (0 : ℝ) 1, ‖Eop δ s * P' s * P s‖) < ε / 2 := by
    have h := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
    exact h
  have hD_smooth : ContDiffOn ℝ 2 D (Icc 0 1) :=
    hH_smooth.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlam_smooth).smul contDiffOn_const)
  have hM_smooth : ContDiffOn ℝ 1 (M δ) (Icc 0 1) :=
    ((hD_smooth.of_le (by decide)).mul (hD_smooth.of_le (by decide))).add contDiffOn_const
  have hMinv_smooth : ContDiffOn ℝ 1 (fun s ↦ Ring.inverse (M δ s)) (Icc 0 1) := fun s hs ↦ by
    obtain ⟨u, hu⟩ := hM_unit δ hδ_pos s hs
    have hcd : ContDiffAt ℝ 1 Ring.inverse (M δ s) := by
      have hu' : (u : E →L[ℂ] E) = M δ s := hu
      rw [← hu']; exact contDiffAt_ringInverse ℝ u
    exact hcd.comp_contDiffWithinAt s (hM_smooth s hs)
  let F : ℝ → E →L[ℂ] E := fun s ↦ D s * Ring.inverse (M δ s) * (1 - P s) * P' s * P s
  have hF_smooth : ContDiffOn ℝ 1 F (Icc 0 1) :=
    ((((hD_smooth.of_le (by decide)).mul hMinv_smooth).mul (contDiffOn_const.sub
      (hP_smooth.of_le (by decide)))).mul hP'_smooth).mul (hP_smooth.of_le (by decide))
  have hF_cont : ContinuousOn F (Icc 0 1) := hF_smooth.continuousOn
  let F' : ℝ → E →L[ℂ] E := derivWithin F (Icc 0 1)
  have hF'_cont : ContinuousOn F' (Icc 0 1) :=
    (hF_smooth.derivWithin huniq (m := 0) le_rfl).continuousOn
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s := fun s hs ↦
    ((hF_smooth.differentiableOn (by decide) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hcomm_id : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - P s) * P' s * P s = (H s * F s - F s * H s) + Eop δ s * P' s * P s := by
    intro s hs
    have hFH : F s * H s = (lam s : ℂ) • F s := by
      simp only [F, mul_assoc, hPH s hs, mul_smul_comm]
    have hcomm_HF : H s * F s - F s * H s = D s * F s := by
      rw [hFH]
      simp only [D, sub_mul, smul_mul_assoc, one_mul]
    have hDM : D s * (D s * Ring.inverse (M δ s)) +
        ((δ ^ 2 : ℝ) : ℂ) • Ring.inverse (M δ s) = 1 := by
      calc D s * (D s * Ring.inverse (M δ s)) + ((δ ^ 2 : ℝ) : ℂ) • Ring.inverse (M δ s)
          = (D s * D s + ((δ ^ 2 : ℝ) : ℂ) • 1) * Ring.inverse (M δ s) := by
              simp [add_mul, mul_assoc]
        _ = M δ s * Ring.inverse (M δ s) := rfl
        _ = 1 := Ring.mul_inverse_cancel _ (hM_unit δ hδ_pos s hs)
    rw [hcomm_HF]
    calc (1 - P s) * P' s * P s
        = 1 * ((1 - P s) * P' s * P s) := (one_mul _).symm
      _ = (D s * (D s * Ring.inverse (M δ s)) + ((δ ^ 2 : ℝ) : ℂ) • Ring.inverse (M δ s)) *
            ((1 - P s) * P' s * P s) := by rw [hDM]
      _ = D s * F s + Eop δ s * P' s * P s := by
          simp only [F, Eop, add_mul, smul_mul_assoc, mul_assoc]
  let K : ℝ → E →L[ℂ] E := fun t ↦ P' t * P t - P t * P' t
  have hK_cont : ContinuousOn K (Icc 0 1) :=
    (hP'_cont.mul hP_cont).sub (hP_cont.mul hP'_cont)
  obtain ⟨CF0, hCF0⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  let Irem : ℝ := ∫ s in Icc (0 : ℝ) 1, ‖F' s + F s * K s‖
  have hIrem_nn : 0 ≤ Irem := integral_nonneg fun _ ↦ norm_nonneg _
  let Ctot : ℝ := 2 * max CF0 0 + Irem + 1
  have hCtot_pos : 0 < Ctot := by linarith [le_max_right CF0 0]
  refine ⟨2 * Ctot / ε, by positivity, fun T hT t ht ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨hgenA_cont, hUA_unit, hduhamel⟩ :=
    adiabatic_duhamel_bound hH_cont hH_sa hP_cont hP'_cont hP_hasDerivAt hP_proj hP_sa hP'_sa
      hP'_id hPP'P hP_eig hPH hT_pos
  let UT := fun s ↦ quasiAdiabaticEvolution H T s
  let genA : ℝ → E →L[ℂ] E :=
    fun s ↦ ((-Complex.I * (T : ℂ)) • H (clampUnit s)) + K (clampUnit s)
  let UA : ℝ → E →L[ℂ] E := TauCeti.dysonSeriesLeft genA
  have hUT_cont : Continuous UT := continuous_quasiAdiabaticEvolution hH_cont T
  have hUT_unit : ∀ s, UT s ∈ unitary (E →L[ℂ] E) := fun s ↦
    quasiAdiabaticEvolution_mem_unitary hH_cont hH_sa s
  -- Integration by parts on `G s := star (UT s) * F s * UA s`.
  let G : ℝ → E →L[ℂ] E := fun s ↦ star (UT s) * F s * UA s
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    ((hUT_cont.star.continuousOn).mul hF_cont).mul
      (TauCeti.continuous_dysonSeriesLeft hgenA_cont).continuousOn
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G
        ((Complex.I * (T : ℂ)) • (star (UT s) * (H s * F s - F s * H s) * UA s) +
          star (UT s) * (F' s + F s * K s) * UA s) s := fun s hs ↦ by
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have h1 := hasDerivAt_quasiAdiabaticEvolution hH_cont hT_pos hs_icc
    have h2 := hF_deriv s hs
    have h3 := TauCeti.hasDerivAt_dysonSeriesLeft hgenA_cont s
    refine ((h1.star.mul h2).mul h3).congr_deriv ?_
    set uT : E →L[ℂ] E := UT s
    set uA : E →L[ℂ] E := UA s
    change (star (((-Complex.I * (T : ℂ)) • H s) * uT) * F s + star uT * F' s) * uA +
        (star uT * F s) * ((((-Complex.I * (T : ℂ)) • H (clampUnit s)) + K (clampUnit s)) * uA) =
      (Complex.I * (T : ℂ)) • (star uT * (H s * F s - F s * H s) * uA) +
        star uT * (F' s + F s * K s) * uA
    rw [clampUnit_eq_self hs_icc, star_mul, star_smul, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, (hH_sa s hs_icc).star_eq]
    simp only [neg_neg, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, neg_mul, mul_neg,
      neg_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hint_comm : IntervalIntegrable
      (fun s ↦ star (UT s) * (H s * F s - F s * H s) * UA s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact (((hUT_cont.star.continuousOn).mul
      ((hH_cont.mul hF_cont).sub (hF_cont.mul hH_cont))).mul
      (TauCeti.continuous_dysonSeriesLeft hgenA_cont).continuousOn).mono
      (Icc_subset_Icc_right ht.2)
  have hint_rem : IntervalIntegrable
      (fun s ↦ star (UT s) * (F' s + F s * K s) * UA s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact (((hUT_cont.star.continuousOn).mul
      (hF'_cont.add (hF_cont.mul hK_cont))).mul
      (TauCeti.continuous_dysonSeriesLeft hgenA_cont).continuousOn).mono
      (Icc_subset_Icc_right ht.2)
  have hE_cont : ContinuousOn (Eop δ) (Icc 0 1) := by
    have h1P_cont : ContinuousOn (fun s ↦ (1 : E →L[ℂ] E) - P s) (Icc 0 1) :=
      continuousOn_const.sub hP_cont
    exact (hMinv_smooth.continuousOn.mul h1P_cont).const_smul ((δ ^ 2 : ℝ) : ℂ)
  have hint_err : IntervalIntegrable
      (fun s ↦ star (UT s) * (Eop δ s * P' s * P s) * UA s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact (((hUT_cont.star.continuousOn).mul ((hE_cont.mul hP'_cont).mul hP_cont)).mul
      (TauCeti.continuous_dysonSeriesLeft hgenA_cont).continuousOn).mono
      (Icc_subset_Icc_right ht.2)
  have hint_comm_smul : IntervalIntegrable
      (fun s ↦ (Complex.I * (T : ℂ)) • (star (UT s) * (H s * F s - F s * H s) * UA s))
      volume 0 t :=
    IntervalIntegrable.smul hint_comm (Complex.I * (T : ℂ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hG_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hG_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (IntervalIntegrable.add hint_comm_smul hint_rem)
  rw [intervalIntegral.integral_add hint_comm_smul hint_rem,
    intervalIntegral.integral_smul] at hftc
  have hunit_sand : ∀ (s : ℝ) (X : E →L[ℂ] E), ‖star (UT s) * X * UA s‖ ≤ ‖X‖ := fun s X ↦ by
    have hU1 : ‖star (UT s)‖ ≤ 1 := by
      rw [norm_star]; exact norm_le_one_of_mem_unitary (hUT_unit s)
    have hU2 : ‖UA s‖ ≤ 1 := norm_le_one_of_mem_unitary (hUA_unit s)
    calc ‖star (UT s) * X * UA s‖
        ≤ ‖star (UT s) * X‖ * ‖UA s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖star (UT s)‖ * ‖X‖) * 1 :=
          mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hU2 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ 1 * ‖X‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hU1 (norm_nonneg _)
      _ = ‖X‖ := one_mul _
  have hcomm_int_norm :
      ‖∫ s in (0 : ℝ)..t, star (UT s) * (H s * F s - F s * H s) * UA s‖ ≤ Ctot / T := by
    have heq : (Complex.I * (T : ℂ)) •
        (∫ s in (0 : ℝ)..t, star (UT s) * (H s * F s - F s * H s) * UA s) =
        (G t - G 0) - ∫ s in (0 : ℝ)..t, star (UT s) * (F' s + F s * K s) * UA s :=
      eq_sub_of_add_eq hftc
    have hnorm_eq : T * ‖∫ s in (0 : ℝ)..t, star (UT s) * (H s * F s - F s * H s) * UA s‖ =
        ‖(G t - G 0) - ∫ s in (0 : ℝ)..t, star (UT s) * (F' s + F s * K s) * UA s‖ := by
      have hn := congrArg norm heq
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hT_pos] at hn
      exact hn
    have hG_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖G s‖ ≤ max CF0 0 := fun s hs ↦
      (hunit_sand s (F s)).trans ((hCF0 s hs).trans (le_max_left _ _))
    have hrem_bd : ‖∫ s in (0 : ℝ)..t, star (UT s) * (F' s + F s * K s) * UA s‖ ≤ Irem := by
      have h1 : ‖∫ s in (0 : ℝ)..t, star (UT s) * (F' s + F s * K s) * UA s‖ ≤
          ∫ s in (0 : ℝ)..t, ‖star (UT s) * (F' s + F s * K s) * UA s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      have h2 : (∫ s in (0 : ℝ)..t, ‖star (UT s) * (F' s + F s * K s) * UA s‖) ≤
          ∫ s in (0 : ℝ)..t, ‖F' s + F s * K s‖ :=
        intervalIntegral.integral_mono_on ht.1 (hint_rem.norm)
          (((hF'_cont.add (hF_cont.mul hK_cont)).norm).mono (Icc_subset_Icc_right ht.2)
            |>.intervalIntegrable_of_Icc ht.1) fun s _ ↦ hunit_sand s _
      have h3 : (∫ s in (0 : ℝ)..t, ‖F' s + F s * K s‖) ≤ Irem := by
        rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact MeasureTheory.setIntegral_mono_set
          (((hF'_cont.add (hF_cont.mul hK_cont)).norm).integrableOn_Icc)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.Eventually.of_forall (Icc_subset_Icc_right ht.2))
      exact h1.trans (h2.trans h3)
    have hnum_le :
        T * ‖∫ s in (0 : ℝ)..t, star (UT s) * (H s * F s - F s * H s) * UA s‖ ≤ Ctot := by
      rw [hnorm_eq]
      calc ‖(G t - G 0) - ∫ s in (0 : ℝ)..t, star (UT s) * (F' s + F s * K s) * UA s‖
          ≤ ‖G t - G 0‖ + ‖∫ s in (0 : ℝ)..t, star (UT s) * (F' s + F s * K s) * UA s‖ :=
            norm_sub_le _ _
        _ ≤ (‖G t‖ + ‖G 0‖) + Irem := add_le_add (norm_sub_le _ _) hrem_bd
        _ ≤ (max CF0 0 + max CF0 0) + Irem :=
            add_le_add (add_le_add (hG_bd t ht) (hG_bd 0 ⟨le_rfl, zero_le_one⟩)) le_rfl
        _ ≤ Ctot := by simp only [Ctot]; linarith
    exact (le_div_iff₀ hT_pos).mpr (by linarith)
  have herr_int_norm :
      ‖∫ s in (0 : ℝ)..t, star (UT s) * (Eop δ s * P' s * P s) * UA s‖ ≤
        ∫ s in Icc (0 : ℝ) 1, ‖Eop δ s * P' s * P s‖ := by
    have h1 : ‖∫ s in (0 : ℝ)..t, star (UT s) * (Eop δ s * P' s * P s) * UA s‖ ≤
        ∫ s in (0 : ℝ)..t, ‖star (UT s) * (Eop δ s * P' s * P s) * UA s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have h2 : (∫ s in (0 : ℝ)..t, ‖star (UT s) * (Eop δ s * P' s * P s) * UA s‖) ≤
        ∫ s in (0 : ℝ)..t, ‖Eop δ s * P' s * P s‖ :=
      intervalIntegral.integral_mono_on ht.1 (hint_err.norm)
        ((((hE_cont.mul hP'_cont).mul hP_cont).norm).mono (Icc_subset_Icc_right ht.2)
          |>.intervalIntegrable_of_Icc ht.1) fun s _ ↦ hunit_sand s _
    have h3 : (∫ s in (0 : ℝ)..t, ‖Eop δ s * P' s * P s‖) ≤
        ∫ s in Icc (0 : ℝ) 1, ‖Eop δ s * P' s * P s‖ := by
      rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set
        ((((hE_cont.mul hP'_cont).mul hP_cont).norm).integrableOn_Icc)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall (Icc_subset_Icc_right ht.2))
    exact h1.trans (h2.trans h3)
  have hsplit :
      (∫ s in (0 : ℝ)..t, star (UT s) * ((1 - P s) * P' s * P s) * UA s) =
      (∫ s in (0 : ℝ)..t, star (UT s) * (H s * F s - F s * H s) * UA s) +
      (∫ s in (0 : ℝ)..t, star (UT s) * (Eop δ s * P' s * P s) * UA s) := by
    rw [← intervalIntegral.integral_add hint_comm hint_err]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hcomm_id s hs_icc, mul_add, add_mul]
  have hCdiv : Ctot / T ≤ ε / 2 := by
    have h1 : 2 * Ctot ≤ ε * T := by
      have := (div_le_iff₀ hε).mp hT
      linarith
    rw [div_le_div_iff₀ hT_pos zero_lt_two]
    linarith
  calc ‖(1 - P t) * UT t * P 0‖
      ≤ ‖∫ s in (0 : ℝ)..t, star (UT s) * ((1 - P s) * P' s * P s) * UA s‖ := hduhamel t ht
    _ = ‖(∫ s in (0 : ℝ)..t, star (UT s) * (H s * F s - F s * H s) * UA s) +
          (∫ s in (0 : ℝ)..t, star (UT s) * (Eop δ s * P' s * P s) * UA s)‖ := by rw [hsplit]
    _ ≤ ‖∫ s in (0 : ℝ)..t, star (UT s) * (H s * F s - F s * H s) * UA s‖ +
          ‖∫ s in (0 : ℝ)..t, star (UT s) * (Eop δ s * P' s * P s) * UA s‖ := norm_add_le _ _
    _ ≤ Ctot / T + ∫ s in Icc (0 : ℝ) 1, ‖Eop δ s * P' s * P s‖ :=
        add_le_add hcomm_int_norm herr_int_norm
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hCdiv herr_lt
    _ = ε := add_halves ε

end TeufelProof

end Papers.arxiv_2302_04968
