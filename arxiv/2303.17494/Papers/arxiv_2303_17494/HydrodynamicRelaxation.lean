module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.HydrodynamicGreen
public import Papers.arxiv_2303_17494.LocalObservables

import PaperLib.Analysis.Fourier.TwistedLattice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hydrodynamic Particle Content `P_w^{hydro}(ᾱ; 0)` (§5.4.1)

Formalizes §5.4.1 of Etienne Granet, *"Wavelet representation of hardcore bosons"*,
`arXiv:2303.17494v2`, under standard Lean axioms, together with shared asymptotic kernel bounds for
the off-diagonal relaxation modules:

1. Free-evolution particle content expectation `obsBoxExpectation` (`⟨O_b(w)⟩_t`, `Eq. 892`,
   bridged to `boxObsExpectationState` via
   `boxObsExpectationState_zero_potential_eq_obsBoxExpectation`) and hydrodynamic single-particle
   content `hydroParticleContent` (`P_w^{hydro}(ᾱ; 0)`, `Eq. 896`), both in the physical
   untransposed order `G_t(⟨b, m⟩, ᾱ)`.
2. Exact Fourier evaluation `tsum_one_sub_exp_norm_sq_div_sq` (`Eq. 922`) via
   `TwistedLattice.tsum_inv_sq_mul_exp` and reduction to `periodicTriangle`.
3. Hydrodynamic limit `tendsto_hydroParticleContent_sub_periodicTriangle` (`Eqs. 907–938` modulo
   `n`), non-periodic window specialization `tendsto_hydroParticleContent_sub_eq938`, wraparound
   witness `hydroParticleContent_wraparound_witness`, and transposed-argument counterexample
   `hydroParticle_transposed_arg_counterexample`.

## Source correspondence (`main.tex`, `arXiv:2303.17494v2`)
* `\label{palpha}` (Eqs. 892–938): `obsBoxExpectation`,
  `boxObsExpectationState_zero_potential_eq_obsBoxExpectation`, `hydroParticleContent`,
  `periodicTriangle`, `eq938Triangle`, `tendsto_hydroParticleContent_sub_periodicTriangle`,
  `tendsto_hydroParticleContent_sub_eq938`, `hydroParticleContent_wraparound_witness`,
  `hydroParticle_transposed_arg_counterexample`.

## Formalization Notes
* `Eqs. (892, 896, 938)` inherit the argument transposition from `Eq. (633)` (`G_t(ᾱ, β̄)` vs
  `G_t(β̄, ᾱ)`, flipping `b - b(ᾱ)` to `b(ᾱ) - b` and velocity `+2α` to `-2α` relative to GHD
  `Eq. 776` and `main.tex:940`); see `hydroParticle_transposed_arg_counterexample`.
* `Eq. 938` omits modulo-`n` periodicity (`|b - b(ᾱ) - 2 t κ α| < n - 1`; fails when
  `2 t κ α = n`, see `hydroParticleContent_wraparound_witness`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2303_17494

/-! ### Common Kernel and Tail-Sum Helpers -/

private lemma norm_exp_I_real_mul (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem norm_exp_neg_I_sq (t a : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (a : ℂ) ^ 2)‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) * (a : ℂ) ^ 2 = Complex.I * ((-t * a ^ 2 : ℝ) : ℂ) by
    push_cast; ring, norm_exp_I_real_mul]

theorem exp_neg_I_sq_mul_exp_I_sq (t a : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ) * (a : ℂ) ^ 2) *
      Complex.exp (Complex.I * (t : ℂ) * (a : ℂ) ^ 2) = 1 := by
  rw [← Complex.exp_add, show -Complex.I * (t : ℂ) * (a : ℂ) ^ 2 +
    Complex.I * (t : ℂ) * (a : ℂ) ^ 2 = 0 by ring, Complex.exp_zero]

private lemma norm_one_sub_exp_neg_I_mul (r : ℝ) :
    ‖1 - Complex.exp (-Complex.I * (r : ℂ))‖ = ‖1 - Complex.exp (Complex.I * (r : ℂ))‖ := by
  rw [← Complex.norm_conj, map_sub, map_one, ← Complex.exp_conj]; congr 3; simp

theorem norm_one_sub_exp_I_phase (x : ℝ) (r : ℤ) :
    ‖1 - Complex.exp (Complex.I * (x : ℂ) * r)‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq <| by
    rw [norm_one, show Complex.I * (x : ℂ) * r = Complex.I * ((x * r : ℝ) : ℂ) by
      push_cast; ring, norm_exp_I_real_mul]; norm_num

theorem norm_one_sub_exp_neg_I_phase (x : ℝ) (r : ℤ) :
    ‖1 - Complex.exp (-Complex.I * (x : ℂ) * r)‖ ≤ 2 := by
  rw [show -Complex.I * (x : ℂ) * r = -Complex.I * ((x * r : ℝ) : ℂ) by push_cast; ring,
    norm_one_sub_exp_neg_I_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_exp_I_real_mul]; norm_num)

theorem boxMomentum_add_freq (L : ℝ) {n : ℕ} (u : WaveletMode n) (k : ℤ) :
    boxMomentum L n (u.freq + k) = modeMomentum L u + 2 * Real.pi * boxSpacing L n * k := by
  rw [modeMomentum_apply, boxMomentum_apply, boxMomentum_apply, boxSpacing_apply]; push_cast; ring

theorem tildeDelta_im (n : ℕ) (j : ℤ) : (tildeDelta n j).im = 0 := by
  rw [tildeDelta_def]; split_ifs <;> [exact Complex.one_im;
    (rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_zpow, Complex.ofReal_im]);
    exact Complex.zero_im]

theorem discreteDeriv_im (n : ℕ) (i j : ℤ) : (discreteDeriv n i j).im = 0 := by
  rw [discreteDeriv_apply, Complex.sub_im, tildeDelta_im, tildeDelta_im, sub_zero]

private lemma norm_tildeDelta_le_one {n : ℕ} (hn : 0 < n) (j : ℤ) : ‖tildeDelta n j‖ ≤ 1 := by
  rw [norm_tildeDelta hn]; split_ifs <;> norm_num

private lemma norm_discreteDeriv_le_two {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    ‖discreteDeriv n i j‖ ≤ 2 := by
  rw [discreteDeriv_apply]; exact (norm_sub_le _ _).trans <| by
    linarith [norm_tildeDelta_le_one hn (i - j), norm_tildeDelta_le_one hn (i - j - 1)]

theorem summable_inv_int_sq : Summable (fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
  (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two

theorem summable_inv_int_sq_add {a : ℤ} :
    Summable (fun m : ℤ ↦ (1 : ℝ) / ((m + a : ℤ) : ℝ) ^ 2) :=
  (Equiv.addRight a).summable_iff.mpr summable_inv_int_sq

private lemma summable_ite_zero_inv_sq (a b : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then a else b * (1 / (k : ℝ) ^ 2)) :=
  ((summable_of_ne_finset_zero (s := {0}) (f := fun k : ℤ ↦ if k = 0 then a else 0)
    fun _ hk ↦ by simp_all).add (summable_inv_int_sq.mul_left b)).congr fun k ↦ by
      split_ifs <;> simp [*]

theorem tendsto_sum_Icc_tsum' {α : Type*} [NormedAddCommGroup α] {f : ℤ → α}
    (hf : Summable f) : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m)
      atTop (nhds (∑' m : ℤ, f m)) := hf.hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦
  ⟨s.sup Int.natAbs, fun _ hM _ hm ↦ Finset.mem_Icc.mpr
    ⟨by have := (Finset.le_sup hm).trans hM; omega,
     by have := (Finset.le_sup hm).trans hM; omega⟩⟩)

theorem tendsto_tsum_sub_of_tail_bound {E ι : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {l : Filter ι} {f g : ι → ℤ → E} {B : ℤ → ℝ} (hB : Summable B)
    (hB0 : ∀ k, 0 ≤ B k) (hbound : ∀ᶠ i in l, ∀ k, ‖f i k‖ ≤ B k ∧ ‖g i k‖ ≤ B k)
    (hpw : ∀ k, Tendsto (fun i ↦ f i k - g i k) l (nhds 0)) :
    Tendsto (fun i ↦ (∑' k, f i k) - ∑' k, g i k) l (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  rcases (Metric.tendsto_nhds.mp hB.hasSum (ε / 4) (by positivity)).exists with ⟨s0, hs0⟩
  have hcomplB : ∑' k : ↥(s0 : Set ℤ)ᶜ, B k.1 < ε / 4 := by
    have := hB.sum_add_tsum_compl (s := s0); have := hB.sum_le_tsum s0 fun k _ ↦ hB0 k
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hs0; linarith
  have hfin : ∀ᶠ i in l, ∑ k ∈ s0, ‖f i k - g i k‖ < ε / 2 := ((Metric.tendsto_nhds.mp <| by
    simpa using tendsto_finsetSum s0 fun k _ ↦ tendsto_zero_iff_norm_tendsto_zero.mp (hpw k))
    (ε / 2) (by positivity)).mono fun i hi ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using hi
  filter_upwards [hbound, hfin] with i hi hfin_i
  have hfi := hB.of_norm_bounded fun k ↦ (hi k).1
  have hgi := hB.of_norm_bounded fun k ↦ (hi k).2
  have hle : ∀ k : ↥(s0 : Set ℤ)ᶜ, ‖f i k.1 - g i k.1‖ ≤ 2 * B k.1 :=
    fun k ↦ (norm_sub_le _ _).trans (by linarith [(hi k.1).1, (hi k.1).2])
  have hcn := ((hB.subtype _).mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have htail : ‖∑' k : ↥(s0 : Set ℤ)ᶜ, (f i k.1 - g i k.1)‖ ≤
      2 * ∑' k : ↥(s0 : Set ℤ)ᶜ, B k.1 := (norm_tsum_le_tsum_norm hcn).trans <|
    (hcn.tsum_le_tsum hle ((hB.subtype _).mul_left 2)).trans_eq tsum_mul_left
  rw [dist_zero_right, ← hfi.tsum_sub hgi, ← (hfi.sub hgi).sum_add_tsum_compl (s := s0)]
  exact (norm_add_le _ _).trans_lt (by linarith [norm_sum_le s0 fun k ↦ f i k - g i k])

theorem norm_hydroGreen_diag_le {n : ℕ} (hn : 0 < n) (L t : ℝ) (u : WaveletMode n)
    (b : Fin n) : ‖hydroGreen L t ⟨b, u.freq⟩ u‖ ≤ 2 := by
  rw [hydroGreen_of_freq_eq (u := ⟨b, u.freq⟩) (w := u) L t rfl, norm_mul, norm_exp_neg_I_sq,
    one_mul]; set y := 2 * t * boxSpacing L n * modeMomentum L ⟨b, u.freq⟩
  have hy : |y - ⌊y + 1 / 2⌋| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [Int.floor_le (y + 1 / 2)], by linarith [Int.lt_floor_add_one (y + 1 / 2)]⟩
  refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_tildeDelta_le_one hn ((boxIndex (⟨b, u.freq⟩ : WaveletMode n) : ℤ) -
    (boxIndex u : ℤ) - ⌊y + 1 / 2⌋), norm_discreteDeriv_le_two hn
    ((boxIndex (⟨b, u.freq⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ)) ⌊y⌋,
    abs_nonneg (y - ⌊y + 1 / 2⌋)]

theorem norm_hydroGreen_offDiag_shift_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (t : ℝ) (u : WaveletMode n) (b : Fin n) {r : ℤ} (hr : r ≠ 0) :
    ‖hydroGreen L t ⟨b, u.freq + r⟩ u‖ ≤ 2 / (Real.pi * |(r : ℝ)|) := by
  rw [hydroGreen_of_freq_ne L t (fun h ↦ hr (by linarith)), norm_mul]
  have hκ : 0 < boxSpacing L n := by rw [boxSpacing_apply]; positivity
  have hdiff : modeMomentum L ⟨b, u.freq + r⟩ - modeMomentum L u =
      2 * Real.pi * boxSpacing L n * (r : ℝ) := by
    rw [modeMomentum_apply, modeMomentum_apply, boxMomentum_apply, boxMomentum_apply,
      boxSpacing_apply]; push_cast; ring
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (c := 4) ?_)
    (norm_nonneg _)).trans_eq ?_
  · simp only [norm_mul, norm_exp_neg_I_sq, one_mul]
    linarith [norm_discreteDeriv_le_two hn ((boxIndex (⟨b, u.freq + r⟩ : WaveletMode n) : ℤ) -
      (boxIndex u : ℤ)) ⌊2 * t * boxSpacing L n * modeMomentum L ⟨b, u.freq + r⟩⌋,
      norm_discreteDeriv_le_two hn ((boxIndex (⟨b, u.freq + r⟩ : WaveletMode n) : ℤ) -
        (boxIndex u : ℤ)) ⌊2 * t * boxSpacing L n * modeMomentum L u⌋]
  · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, Real.norm_eq_abs, hdiff, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * boxSpacing L n)]
    field_simp [hκ.ne', Real.pi_ne_zero, abs_ne_zero.mpr (Int.cast_ne_zero.mpr hr)]; ring

private lemma norm_hydroGreen_offDiag_shift_sq_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (t : ℝ) (u : WaveletMode n) (b : Fin n) {r : ℤ} (hr : r ≠ 0) :
    ‖hydroGreen L t ⟨b, u.freq + r⟩ u‖ ^ 2 ≤ 4 / (Real.pi ^ 2 * (r : ℝ) ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_hydroGreen_offDiag_shift_le hL hn t u b hr) 2).trans_eq
    (by rw [div_pow, mul_pow, sq_abs]; ring)

theorem summable_hydroGreen_sq {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u : WaveletMode n) (b : Fin n) : Summable (fun m : ℤ ↦ ‖hydroGreen L t ⟨b, m⟩ u‖ ^ 2) := by
  refine ((Equiv.addLeft u.freq).summable_iff).mp <| (summable_ite_zero_inv_sq 4
    (4 / Real.pi ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun r ↦ ?_
  by_cases hr : r = 0
  · subst hr; simp only [Function.comp_apply, Equiv.coe_addLeft, add_zero, ↓reduceIte]
    nlinarith [norm_hydroGreen_diag_le hn L t u b, norm_nonneg (hydroGreen L t ⟨b, u.freq⟩ u)]
  · simp only [Equiv.coe_addLeft, hr, ↓reduceIte]
    exact (norm_hydroGreen_offDiag_shift_sq_le hL hn t u b hr).trans_eq (by ring)

/-! ### 1. Free-Evolution Particle Content `P_w^{hydro}(ᾱ; 0)` (§5.4.1, Eqs. 892–940) -/

/-- Exact expectation value `⟨O_b(w)⟩_t` in the non-interacting (`v = 0`) regime (`Eq. 892`,
in physical untransposed argument order `G_t(⟨b, m⟩, α r)` matching `Eq. 682` and `Eq. 776`). -/
def obsBoxExpectation (L t : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) (b : Fin n)
    (w : ℝ → ℂ) : ℂ :=
  ∑ r : Fin N, ∑' m : ℤ, w (boxMomentum L n m) * ((‖freeGreen L t ⟨b, m⟩ (α r)‖ ^ 2 : ℝ) : ℂ)

theorem obsBoxExpectation_def (L t : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) (b : Fin n)
    (w : ℝ → ℂ) : obsBoxExpectation L t α b w = ∑ r : Fin N, ∑' m : ℤ,
      w (boxMomentum L n m) * ((‖freeGreen L t ⟨b, m⟩ (α r)‖ ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem obsBoxExpectation_apply (L t : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n)
    (b : Fin n) (w : ℝ → ℂ) : obsBoxExpectation L t α b w = ∑ r : Fin N, ∑' m : ℤ,
      w (boxMomentum L n m) * ((‖freeGreen L t ⟨b, m⟩ (α r)‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Exact bridge equating `boxObsExpectationState` (`LocalObservables.lean`) in the `v = 0`
regime to `obsBoxExpectation` (`Eq. 892` repaired). -/
theorem boxObsExpectationState_zero_potential_eq_obsBoxExpectation
    (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n) (hN : 1 ≤ N) (t : ℝ)
    (b : Fin n) (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {w : ℝ → ℂ} (hw : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C) :
    boxObsExpectationState b (fun u ↦ w (modeMomentum L u))
        (slaterMapEquiv (dressedPsiOp L hL hn (v := fun _ _ ↦ 0) continuous_const t)
          (slaterBasis n N α₀)) =
      obsBoxExpectation L t α₀.1 b w := by
  have hv : Continuous (fun (_ : ℝ) (_ : Fin n) ↦ (0 : ℝ)) := continuous_const
  have hw' : ∃ C : ℝ, ∀ u : WaveletMode n, ‖w (modeMomentum L u)‖ ≤ C :=
    let ⟨C, hC⟩ := hw; ⟨C, fun u ↦ hC _⟩
  rw [evolvedBoxObsExpectation_eq_effectiveRootDensity L hL hn hN hv t b α₀ hw',
    obsBoxExpectation_apply]
  have hsumm (r : Fin N) : Summable fun m : ℤ ↦
      w (boxMomentum L n m) * ((‖freeGreen L t ⟨b, m⟩ (α₀.1 r)‖ ^ 2 : ℝ) : ℂ) := by
    rcases hw with ⟨C, hC⟩
    have hs : Summable fun m : ℤ ↦ ‖freeGreen L t ⟨b, m⟩ (α₀.1 r)‖ ^ 2 :=
      (summable_norm_freeGreen_sq_left hL hn t (α₀.1 r)).comp_injective
        fun m₁ m₂ h ↦ by cases h; rfl
    refine Summable.of_norm_bounded (hs.mul_left (max C 0)) fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul ((hC _).trans (le_max_left _ _)) le_rfl (sq_nonneg _) (le_max_right _ _)
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun r _ ↦ hsumm r]
  refine tsum_congr fun m ↦ ?_
  rw [effectiveRootDensity_def, modeMomentum_apply, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dressedPsi_zero_potential]

/-- Hydrodynamic single-particle content `P_w^{hydro}(ᾱ; 0)` in box `b` (`Eq. 896`,
in physical untransposed argument order `G_t^{hydro}(⟨b, m⟩, u)`). -/
def hydroParticleContent (L t : ℝ) {n : ℕ} (u : WaveletMode n) (b : Fin n) (w : ℝ → ℂ) : ℂ :=
  ∑' m : ℤ, w (boxMomentum L n m) * ((‖hydroGreen L t ⟨b, m⟩ u‖ ^ 2 : ℝ) : ℂ)

theorem hydroParticleContent_def (L t : ℝ) {n : ℕ} (u : WaveletMode n) (b : Fin n) (w : ℝ → ℂ) :
    hydroParticleContent L t u b w =
      ∑' m : ℤ, w (boxMomentum L n m) * ((‖hydroGreen L t ⟨b, m⟩ u‖ ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem hydroParticleContent_apply (L t : ℝ) {n : ℕ} (u : WaveletMode n)
    (b : Fin n) (w : ℝ → ℂ) : hydroParticleContent L t u b w =
      ∑' m : ℤ, w (boxMomentum L n m) * ((‖hydroGreen L t ⟨b, m⟩ u‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Modulo-`n` periodic triangle kernel `∑_{r ∈ ℤ} max(0, 1 - |d + n r - y|)`. -/
def periodicTriangle (n : ℕ) (d : ℤ) (y : ℝ) : ℝ :=
  ∑' r : ℤ, max (0 : ℝ) (1 - |((d + (n : ℤ) * r : ℤ) : ℝ) - y|)

theorem periodicTriangle_def (n : ℕ) (d : ℤ) (y : ℝ) : periodicTriangle n d y =
    ∑' r : ℤ, max (0 : ℝ) (1 - |((d + (n : ℤ) * r : ℤ) : ℝ) - y|) := by rfl

@[simp, grind =] theorem periodicTriangle_apply (n : ℕ) (d : ℤ) (y : ℝ) : periodicTriangle n d y =
    ∑' r : ℤ, max (0 : ℝ) (1 - |((d + (n : ℤ) * r : ℤ) : ℝ) - y|) := by rfl

/-- Non-periodic spatial triangle `(1 - |d - y|) * 1_{|d - y| < 1}` from `Eq. 938`. -/
def eq938Triangle (d : ℤ) (y : ℝ) : ℝ := if |(d : ℝ) - y| < 1 then 1 - |(d : ℝ) - y| else 0

theorem eq938Triangle_def (d : ℤ) (y : ℝ) :
    eq938Triangle d y = if |(d : ℝ) - y| < 1 then 1 - |(d : ℝ) - y| else 0 := by rfl

@[simp, grind =] theorem eq938Triangle_apply (d : ℤ) (y : ℝ) :
    eq938Triangle d y = if |(d : ℝ) - y| < 1 then 1 - |(d : ℝ) - y| else 0 := by rfl

theorem summable_hydroParticleContent {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u : WaveletMode n) (b : Fin n) {w : ℝ → ℂ} (hw : ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M) :
    Summable (fun m : ℤ ↦ w (boxMomentum L n m) * ((‖hydroGreen L t ⟨b, m⟩ u‖ ^ 2 : ℝ) : ℂ)) := by
  rcases hw with ⟨M, hM⟩; refine Summable.of_norm_bounded
    ((summable_hydroGreen_sq hL hn t u b).mul_left (max M 0)) fun _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul ((hM _).trans (le_max_left _ _)) le_rfl (sq_nonneg _) (le_max_right _ _)

/-- Exact Fourier sum (`Eq. 922`) evaluated via `TwistedLattice.tsum_inv_sq_mul_exp`. -/
theorem tsum_one_sub_exp_norm_sq_div_sq (t κ α : ℝ) :
    (1 / (4 * Real.pi ^ 2)) *
        ∑' m : {m : ℤ // m ≠ 0},
          ‖1 - Complex.exp (Complex.I * (4 * Real.pi * t * κ * α) * m)‖ ^ 2 / (m : ℝ) ^ 2 =
      |2 * t * κ * α - ⌊2 * t * κ * α + 1 / 2⌋| -
        (2 * t * κ * α - ⌊2 * t * κ * α + 1 / 2⌋) ^ 2 := by
  set x := 4 * Real.pi * t * κ * α; set z := 2 * t * κ * α - ⌊2 * t * κ * α + 1 / 2⌋
  have hpi := Real.pi_pos
  have h0 : ∑' m : {m : ℤ // m ≠ 0}, (1 : ℂ) / (m : ℂ) ^ 2 = ((Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
    simpa [Int.floor_eq_zero_iff.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹ ∧ (2⁻¹ : ℝ) < 1)] using
      TwistedLattice.tsum_inv_sq_mul_exp 0
  have hx := TwistedLattice.tsum_inv_sq_mul_exp x
  rw [show x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋ = 2 * Real.pi * z by
      rw [show x / (2 * Real.pi) = 2 * t * κ * α by dsimp [x]; field_simp [hpi.ne']; ring]
      dsimp [x, z]; ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hx
  have hs0 : Summable (fun m : {m : ℤ // m ≠ 0} ↦ (1 : ℂ) / (m : ℂ) ^ 2) := by
    simpa using TwistedLattice.summable_inv_sq_mul_exp 0
  have hsx := TwistedLattice.summable_inv_sq_mul_exp x
  let e : {m : ℤ // m ≠ 0} ≃ {m : ℤ // m ≠ 0} :=
    ⟨fun m ↦ ⟨-m.1, neg_ne_zero.mpr m.2⟩, fun m ↦ ⟨-m.1, neg_ne_zero.mpr m.2⟩,
      fun _ ↦ Subtype.ext (neg_neg _), fun _ ↦ Subtype.ext (neg_neg _)⟩
  have hneg (m : {m : ℤ // m ≠ 0}) : Complex.exp (-Complex.I * x * m) / (m : ℂ) ^ 2 =
      Complex.exp (Complex.I * x * ((e m).1 : ℤ)) / (((e m).1 : ℤ) : ℂ) ^ 2 := by
    dsimp [e]; push_cast; rw [neg_sq]; congr 2; ring
  have hterm (m : {m : ℤ // m ≠ 0}) : ((‖1 - Complex.exp (Complex.I * x * m)‖ ^ 2 /
        (m : ℝ) ^ 2 : ℝ) : ℂ) = (2 : ℂ) * ((1 : ℂ) / (m : ℂ) ^ 2) -
      Complex.exp (Complex.I * x * m) / (m : ℂ) ^ 2 -
      Complex.exp (-Complex.I * x * m) / (m : ℂ) ^ 2 := by
    have hc : starRingEnd ℂ (Complex.exp (Complex.I * x * m)) =
        Complex.exp (-Complex.I * x * m) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    rw [Complex.ofReal_div, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, hc,
      Complex.ofReal_pow, Complex.ofReal_intCast]
    linear_combination (by rw [← Complex.exp_add]; simp :
      Complex.exp (Complex.I * x * m) * Complex.exp (-Complex.I * x * m) = 1) / (m.1 : ℂ) ^ 2
  have hreal := Complex.ofReal_injective (by
    rw [Complex.ofReal_tsum]; simp_rw [hterm]
    rw [((hs0.mul_left 2).sub hsx).tsum_sub (by simp_rw [hneg]; exact e.summable_iff.mpr hsx),
      (hs0.mul_left 2).tsum_sub hsx, tsum_mul_left, show ∑' m : {m : ℤ // m ≠ 0},
        Complex.exp (-Complex.I * x * m) / (m : ℂ) ^ 2 = ∑' m : {m : ℤ // m ≠ 0},
          Complex.exp (Complex.I * x * m) / (m : ℂ) ^ 2 by
        simp_rw [hneg]; exact e.tsum_eq (fun m ↦ Complex.exp (Complex.I * x * m) / (m : ℂ) ^ 2),
      h0, hx]; push_cast; ring : ((∑' m : {m : ℤ // m ≠ 0},
      ‖1 - Complex.exp (Complex.I * x * m)‖ ^ 2 / (m : ℝ) ^ 2 : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2 * (|z| - z ^ 2) : ℝ) : ℂ))
  dsimp [x, z] at hreal ⊢; push_cast at hreal ⊢; rw [hreal]; field_simp [hpi.ne']

private lemma tsum_ite_add_mul_eq {n : ℕ} (hn : 0 < n) (d j : ℤ) (c : ℝ) :
    (∑' r : ℤ, if d + (n : ℤ) * r = j then c else 0) = if (n : ℤ) ∣ (d - j) then c else 0 := by
  have hnZ : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  by_cases hd : (n : ℤ) ∣ (d - j)
  · rcases hd with ⟨q, hq⟩
    rw [ite_eq_left ⟨q, hq⟩, tsum_eq_single (-q) fun r hr ↦ ite_eq_right fun h ↦
      hr (mul_left_cancel₀ hnZ.ne' (by linarith)), ite_eq_left (by linarith)]
  · rw [ite_eq_right hd, show (fun r : ℤ ↦ if d + (n : ℤ) * r = j then c else 0) = fun _ ↦ 0
      from funext fun r ↦ ite_eq_right fun hr ↦ hd ⟨-r, by linarith⟩, tsum_zero]

/-- Exact algebraic reduction (`Eqs. 907–938` modulo `n`) to the periodic triangle kernel. -/
theorem hydroParticleContent_const_kernel_eq_periodicTriangle {n : ℕ} (hn : 2 ≤ n) (d : ℤ)
    (y : ℝ) :
    let z : ℝ := y - ⌊y + 1 / 2⌋
    ‖tildeDelta n (d - ⌊y + 1 / 2⌋)‖ ^ 2 * (1 - 2 * |z|) +
        z ^ 2 * ‖discreteDeriv n d ⌊y⌋‖ ^ 2 + ‖discreteDeriv n d ⌊y⌋‖ ^ 2 * (|z| - z ^ 2) =
      periodicTriangle n d y := by
  intro z; have hn0 : 0 < n := by omega
  have hnZ : (0 : ℤ) < n := Nat.cast_pos.mpr hn0
  set k := ⌊y⌋; have := Int.floor_le y; have := Int.lt_floor_add_one y
  have hsupp (r : ℤ) : max (0 : ℝ) (1 - |((d + (n : ℤ) * r : ℤ) : ℝ) - y|) =
      (if d + (n : ℤ) * r = k then 1 - (y - (k : ℝ)) else 0) +
        (if d + (n : ℤ) * r = k + 1 then y - (k : ℝ) else 0) := by
    by_cases h1 : d + (n : ℤ) * r = k
    · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero, h1, abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]; ring
    · by_cases h2 : d + (n : ℤ) * r = k + 1
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add, h2]; push_cast
        rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      · simp only [h1, ↓reduceIte, h2, zero_add]; refine max_eq_left ?_
        rcases le_or_gt (d + (n : ℤ) * r) (k - 1) with hle | hgt
        · have : ((d + (n : ℤ) * r : ℤ) : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hle
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (k : ℝ) + 2 ≤ ((d + (n : ℤ) * r : ℤ) : ℝ) := by exact_mod_cast (by omega : _)
          rw [abs_of_nonneg (by linarith)]; linarith
  have hfin (j : ℤ) (c : ℝ) : Summable (fun r : ℤ ↦ if d + (n : ℤ) * r = j then c else 0) :=
    summable_of_ne_finset_zero (s := {(j - d) / (n : ℤ)}) fun r hr ↦ ite_eq_right fun heq ↦ hr <|
      Finset.mem_singleton.mpr (by rw [show j - d = r * n by rw [← heq]; ring,
        Int.mul_ediv_cancel r hnZ.ne'])
  have htri : periodicTriangle n d y = (if (n : ℤ) ∣ (d - k) then 1 - (y - (k : ℝ)) else 0) +
      (if (n : ℤ) ∣ (d - k - 1) then y - (k : ℝ) else 0) := by
    rw [periodicTriangle_apply]; simp_rw [hsupp]
    rw [(hfin k _).tsum_add (hfin (k + 1) _), tsum_ite_add_mul_eq hn0 d k _,
      tsum_ite_add_mul_eq hn0 d (k + 1) _, show d - (k + 1) = d - k - 1 by omega]
  have hnot (a : ℤ) (ha : (n : ℤ) ∣ a) (hb : (n : ℤ) ∣ (a - 1)) : False := by
    have := Int.le_of_dvd one_pos (by simpa using dvd_sub ha hb : (n : ℤ) ∣ 1); omega
  rw [htri, show ‖tildeDelta n (d - ⌊y + 1 / 2⌋)‖ ^ 2 * (1 - 2 * |z|) +
      z ^ 2 * ‖discreteDeriv n d k‖ ^ 2 + ‖discreteDeriv n d k‖ ^ 2 * (|z| - z ^ 2) =
      (if (n : ℤ) ∣ (d - ⌊y + 1 / 2⌋) then 1 else 0) * (1 - 2 * |z|) +
        ((if (n : ℤ) ∣ (d - k) then 1 else 0) + (if (n : ℤ) ∣ (d - k - 1) then 1 else 0)) * |z| by
      rw [norm_tildeDelta_sq hn0, norm_discreteDeriv_sq hn]; ring]
  rcases lt_or_ge (y - (k : ℝ)) (1 / 2) with hlt | hge
  · have hfl : ⌊y + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl, show z = y - (k : ℝ) by dsimp [z]; rw [hfl], abs_of_nonneg (by linarith)]
    by_cases hd1 : (n : ℤ) ∣ (d - k) <;> by_cases hd2 : (n : ℤ) ∣ (d - k - 1) <;>
      first | exact absurd (hnot _ hd1 hd2) id | (simp only [hd1, hd2, ↓reduceIte]; ring)
  · have hfl : ⌊y + 1 / 2⌋ = k + 1 := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    rw [hfl, show d - (k + 1) = d - k - 1 by omega, show z = y - ((k : ℝ) + 1) by
      dsimp [z]; rw [hfl]; push_cast; ring, abs_of_nonpos (by linarith)]
    by_cases hd1 : (n : ℤ) ∣ (d - k) <;> by_cases hd2 : (n : ℤ) ∣ (d - k - 1) <;>
      first | exact absurd (hnot _ hd1 hd2) id | (simp only [hd1, hd2, ↓reduceIte]; ring)

theorem periodicTriangle_eq_eq938Triangle_of_lt {n : ℕ} (d : ℤ) {y : ℝ}
    (hy : |(d : ℝ) - y| < (n : ℝ) - 1) : periodicTriangle n d y = eq938Triangle d y := by
  rw [periodicTriangle_apply, eq938Triangle_apply, tsum_eq_single 0 fun r hr ↦ by
    have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    have hnr : (n : ℝ) ≤ |(n : ℝ) * (r : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]; nlinarith
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * (r : ℝ)) (y - (d : ℝ))
    rw [show |(n : ℝ) * (r : ℝ) - (y - (d : ℝ))| = |((d + (n : ℤ) * r : ℤ) : ℝ) - y| by
      congr 1; push_cast; ring, abs_sub_comm y (d : ℝ)] at this; exact max_eq_left (by linarith)]
  simp only [mul_zero, add_zero]
  split_ifs <;> [exact max_eq_right (by linarith); exact max_eq_left (by linarith)]

/-- Wraparound witness (`2 t κ α = n`, `d = 0`): `periodicTriangle n 0 n = 1` and
`(hydroParticleContent L t u b (fun _ ↦ 1)).re ≥ 1`, while `eq938Triangle 0 n = 0` (`Eq. 938`). -/
theorem hydroParticleContent_wraparound_witness {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n)
    (b : Fin n) {m₀ : ℤ} (hm0 : m₀ ≠ 0) :
    let u : WaveletMode n := ⟨b, m₀⟩
    let α : ℝ := modeMomentum L u
    let κ : ℝ := boxSpacing L n
    let t : ℝ := (n : ℝ) / (2 * κ * α)
    periodicTriangle n 0 (2 * t * κ * α) = 1 ∧ eq938Triangle 0 (2 * t * κ * α) = 0 ∧
      1 ≤ (hydroParticleContent L t u b (fun _ ↦ 1)).re := by
  intro u α κ t
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hα : α ≠ 0 := by
    dsimp [α, u]; rw [modeMomentum_apply, boxMomentum_apply]
    exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm0)) hL.ne'
  have hy : 2 * t * κ * α = (n : ℝ) := by dsimp [t]; field_simp [hκ.ne', hα]
  refine ⟨?_, ?_, ?_⟩
  · rw [hy, periodicTriangle_apply, tsum_eq_single 1 fun r hr ↦ by
      have hr1 : (1 : ℝ) ≤ |(r : ℝ) - 1| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hr)
      have hnr : (n : ℝ) ≤ |(n : ℝ) * ((r : ℝ) - 1)| := by rw [abs_mul, abs_of_pos hnR]; nlinarith
      rw [show |((0 + (n : ℤ) * r : ℤ) : ℝ) - (n : ℝ)| = |(n : ℝ) * ((r : ℝ) - 1)| by
        congr 1; push_cast; ring]
      exact max_eq_left (by linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn])]
    simp
  · rw [eq938Triangle_apply, hy, ite_eq_right fun h ↦ by
      rw [Int.cast_zero, zero_sub, abs_neg, abs_of_pos hnR] at h
      linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn]]
  · have hle := (summable_hydroGreen_sq hL hn0 t u b).le_tsum m₀ (fun _ _ ↦ sq_nonneg _)
    have hm0_val : ‖hydroGreen L t ⟨b, m₀⟩ u‖ ^ 2 = 1 := by
      rw [hydroGreen_of_freq_eq (u := ⟨b, m₀⟩) (w := u) L t rfl, hy,
        show (boxIndex (⟨b, m₀⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ) = 0 by
          simp [u, boxIndex_apply],
        show ⌊(n : ℝ) + 1 / 2⌋ = (n : ℤ) from by rw [Int.floor_eq_iff]; push_cast; norm_num,
        show (0 : ℤ) - (n : ℤ) = (n : ℤ) * (-1) by ring, tildeDelta_of_dvd hn0.ne',
        Int.cast_natCast, sub_self, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul,
        norm_exp_neg_I_sq]; norm_num
    rw [hydroParticleContent_apply, show (fun m : ℤ ↦
        (1 : ℂ) * ((‖hydroGreen L t ⟨b, m⟩ u‖ ^ 2 : ℝ) : ℂ)) =
      fun m ↦ ((‖hydroGreen L t ⟨b, m⟩ u‖ ^ 2 : ℝ) : ℂ) from funext fun _ ↦ one_mul _,
      ← Complex.ofReal_tsum, Complex.ofReal_re]; linarith

private lemma norm_diag_hydroGreen_sq_eq {n : ℕ} (hn : 2 ≤ n) (L t : ℝ) (u : WaveletMode n)
    (b : Fin n) :
    let y : ℝ := 2 * t * boxSpacing L n * modeMomentum L u
    let d : ℤ := (b.val + 1 : ℤ) - (boxIndex u : ℤ)
    ‖hydroGreen L t ⟨b, u.freq⟩ u‖ ^ 2 =
      ‖tildeDelta n (d - ⌊y + 1 / 2⌋)‖ ^ 2 * (1 - 2 * |y - ⌊y + 1 / 2⌋|) +
        (y - ⌊y + 1 / 2⌋) ^ 2 * ‖discreteDeriv n d ⌊y⌋‖ ^ 2 := by
  intro y d; have hn0 : 0 < n := by omega
  rw [hydroGreen_of_freq_eq (u := ⟨b, u.freq⟩) (w := u) L t rfl,
    show (boxIndex (⟨b, u.freq⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ) = d by
      simp [d, boxIndex_apply], norm_mul, norm_exp_neg_I_sq, one_mul]
  change ‖tildeDelta n (d - ⌊2 * t * boxSpacing L n * modeMomentum L ⟨b, u.freq⟩ + 1 / 2⌋) -
      ((2 * t * boxSpacing L n * modeMomentum L ⟨b, u.freq⟩ -
        (⌊2 * t * boxSpacing L n * modeMomentum L ⟨b, u.freq⟩ + 1 / 2⌋ : ℝ) : ℝ) : ℂ) *
        discreteDeriv n d ⌊2 * t * boxSpacing L n * modeMomentum L ⟨b, u.freq⟩⌋‖ ^ 2 = _
  rw [show modeMomentum L (⟨b, u.freq⟩ : WaveletMode n) = modeMomentum L u by
    simp only [modeMomentum_apply]]
  set a := tildeDelta n (d - ⌊y + 1 / 2⌋)
  set c := discreteDeriv n d ⌊y⌋
  set z := y - ⌊y + 1 / 2⌋
  have hai : a.im = 0 := tildeDelta_im n _
  have hci : c.im = 0 := discreteDeriv_im n _ _
  have hnorm_sq : ‖a - (z : ℂ) * c‖ ^ 2 = ‖a‖ ^ 2 - 2 * z * (a * c).re + z ^ 2 * ‖c‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hai, hci]
    ring
  have hprod_re : z * (a * c).re = |z| * ‖a‖ ^ 2 := by
    dsimp [a, c]; rw [tildeDelta_mul_discreteDeriv hn d y, norm_tildeDelta_sq hn0]
    by_cases hdvd : (n : ℤ) ∣ (d - ⌊y + 1 / 2⌋)
    · simp only [hdvd, ↓reduceIte, mul_one]
      rcases lt_trichotomy z 0 with hz | hz | hz
      · rw [ite_eq_right hz.ne, Complex.ofReal_re, Real.sign_of_neg hz, abs_of_neg hz]; ring
      · rw [ite_eq_left hz, Complex.one_re, mul_one, hz, abs_zero]
      · rw [ite_eq_right hz.ne', Complex.ofReal_re, Real.sign_of_pos hz, abs_of_pos hz]; ring
    · simp only [hdvd, ↓reduceIte, Complex.zero_re, mul_zero]
  rw [hnorm_sq, mul_assoc 2 _ _, hprod_re]; ring

theorem tendsto_sub_of_deriv_bound {ι : Type*} {l : Filter ι}
    {w : ι → ℝ → ℂ} {α κ D : ι → ℝ} (hw : ∀ i, Differentiable ℝ (w i))
    (hD : ∀ᶠ i in l, ∀ x : ℝ, ‖deriv (w i) x‖ ≤ D i) (hκ : ∀ᶠ i in l, 0 ≤ κ i)
    (hlim : Filter.Tendsto (fun i ↦ κ i * D i) l (nhds 0)) (k : ℤ) :
    Filter.Tendsto (fun i ↦ w i (α i + 2 * Real.pi * κ i * k) - w i (α i)) l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hlim.const_mul (2 * Real.pi * |(k : ℝ)|))
  filter_upwards [hD, hκ] with i hDi hκi
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := w i)
    (fun x _ ↦ hw i x) (fun x _ ↦ hDi x) convex_univ
    (Set.mem_univ (α i)) (Set.mem_univ (α i + 2 * Real.pi * κ i * k))
  rw [show ‖α i + 2 * Real.pi * κ i * k - α i‖ = 2 * Real.pi * |(k : ℝ)| * κ i by
    rw [show α i + 2 * Real.pi * κ i * k - α i = 2 * Real.pi * κ i * k by ring, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg hκi]; ring]
    at hmv; exact hmv.trans_eq (by ring)

/-- Asymptotic off-diagonal hydrodynamic Green kernel approximation for shift `r ≠ 0`. -/
def approxG (n : ℕ) (d : ℤ) (t κ α : ℝ) (r : ℤ) : ℂ :=
  -(1 / (2 * Real.pi * Complex.I * r)) * Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
    (1 - Complex.exp (-Complex.I * (4 * Real.pi * t * κ * α) * r)) *
    discreteDeriv n d ⌊2 * t * κ * α⌋

theorem approxG_def (n : ℕ) (d : ℤ) (t κ α : ℝ) (r : ℤ) :
    approxG n d t κ α r =
      -(1 / (2 * Real.pi * Complex.I * r)) * Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
        (1 - Complex.exp (-Complex.I * (4 * Real.pi * t * κ * α) * r)) *
        discreteDeriv n d ⌊2 * t * κ * α⌋ := by rfl

@[simp, grind =] theorem approxG_apply (n : ℕ) (d : ℤ) (t κ α : ℝ) (r : ℤ) :
    approxG n d t κ α r =
      -(1 / (2 * Real.pi * Complex.I * r)) * Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
        (1 - Complex.exp (-Complex.I * (4 * Real.pi * t * κ * α) * r)) *
        discreteDeriv n d ⌊2 * t * κ * α⌋ := by rfl

theorem conj_approxG (n : ℕ) (d : ℤ) (t κ α : ℝ) {r : ℤ} (hr : r ≠ 0) :
    starRingEnd ℂ (approxG n d t κ α r) = (1 / (2 * Real.pi * Complex.I * r)) *
      Complex.exp (Complex.I * t * (α : ℂ) ^ 2) *
      (1 - Complex.exp (Complex.I * (4 * Real.pi * t * κ * α) * r)) *
      discreteDeriv n d ⌊2 * t * κ * α⌋ := by
  have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
  rw [approxG_apply]; simp only [map_mul, map_sub, map_neg, map_div₀, map_one, map_ofNat,
    map_intCast, map_pow, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_eq_iff_im.mpr (discreteDeriv_im n _ _)]
  rw [show -((1 : ℂ) / (2 * (Real.pi : ℂ) * (-Complex.I) * r)) = 1 / (2 * (Real.pi : ℂ) *
      Complex.I * r) by field_simp [Complex.I_ne_zero, hrC, Real.pi_ne_zero],
    show -(-Complex.I) * (t : ℂ) * (α : ℂ) ^ 2 = Complex.I * (t : ℂ) * (α : ℂ) ^ 2 by ring,
    show -(-Complex.I) * (4 * (Real.pi : ℂ) * t * κ * α) * r =
      Complex.I * (4 * (Real.pi : ℂ) * t * κ * α) * r by ring]

private lemma norm_approxG (n : ℕ) (d : ℤ) (t κ α : ℝ) (r : ℤ) : ‖approxG n d t κ α r‖ =
    ‖1 - Complex.exp (Complex.I * (4 * Real.pi * t * κ * α) * r)‖ /
      (2 * Real.pi * |(r : ℝ)|) * ‖discreteDeriv n d ⌊2 * t * κ * α⌋‖ := by
  rw [approxG_apply]; simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_intCast, norm_exp_neg_I_sq]
  rw [show -Complex.I * (4 * (Real.pi : ℂ) * t * κ * α) * r =
      -Complex.I * ((4 * Real.pi * t * κ * α * r : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * (4 * (Real.pi : ℂ) * t * κ * α) * r =
      Complex.I * ((4 * Real.pi * t * κ * α * r : ℝ) : ℂ) by push_cast; ring,
    norm_one_sub_exp_neg_I_mul, one_div, inv_mul_eq_div]

theorem norm_approxG_le {n : ℕ} (hn : 0 < n) (d : ℤ) (t κ α : ℝ) {r : ℤ} (hr : r ≠ 0) :
    ‖approxG n d t κ α r‖ ≤ 2 / (Real.pi * |(r : ℝ)|) := by
  have hrR : |(r : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hr)
  have h1 := norm_one_sub_exp_I_phase (4 * Real.pi * t * κ * α) r; push_cast at h1
  rw [norm_approxG]; exact (mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity))
    (norm_discreteDeriv_le_two hn d _) (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, hrR])

theorem norm_conj_approxG_le {n : ℕ} (hn : 0 < n) (d : ℤ) (t κ α : ℝ) {r : ℤ}
    (hr : r ≠ 0) : ‖starRingEnd ℂ (approxG n d t κ α r)‖ ≤ 2 / (Real.pi * |(r : ℝ)|) := by
  rw [Complex.norm_conj]; exact norm_approxG_le hn d t κ α hr

private lemma tendsto_exp_quad_phase_sub_one {ι : Type*} {l : Filter ι} {t κ : ι → ℝ}
    (htκ2 : Tendsto (fun i ↦ t i * κ i ^ 2) l (nhds 0)) (r : ℤ) : Tendsto (fun i ↦ Complex.exp
      (-4 * Real.pi ^ 2 * Complex.I * t i * κ i ^ 2 * (r : ℂ) ^ 2) - 1) l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa only [abs_zero, mul_zero] using htκ2.abs.const_mul (4 * Real.pi ^ 2 * (r : ℝ) ^ 2))
  rw [show -4 * (Real.pi : ℂ) ^ 2 * Complex.I * t i * κ i ^ 2 * (r : ℂ) ^ 2 =
    Complex.I * ((-(4 * Real.pi ^ 2 * (t i * κ i ^ 2) * (r : ℝ) ^ 2) : ℝ) : ℂ) by push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2), abs_of_nonneg (sq_nonneg (r : ℝ))]; ring

private lemma eventually_floor_shift_eq {ι : Type*} {l : Filter ι} {t κ α : ι → ℝ} {η : ℝ}
    (hη : 0 < η) (hres : ∀ᶠ i in l, ∀ k : ℤ, η ≤ |2 * t i * κ i * α i - k|)
    (htκ2 : Tendsto (fun i ↦ t i * κ i ^ 2) l (nhds 0)) (r : ℤ) :
    ∀ᶠ i in l, ⌊2 * t i * κ i * (α i + 2 * Real.pi * κ i * r)⌋ = ⌊2 * t i * κ i * α i⌋ := by
  have hlt : ∀ᶠ i in l, 4 * Real.pi * |(r : ℝ)| * |t i * κ i ^ 2| < η := by
    have h0 := htκ2.abs.const_mul (4 * Real.pi * |(r : ℝ)|); rw [abs_zero, mul_zero] at h0
    filter_upwards [Metric.tendsto_nhds.mp h0 η hη] with i hi
    simpa [Real.dist_eq,
      abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * |(r : ℝ)| * |t i * κ i ^ 2|)] using hi
  filter_upwards [hres, hlt] with i hresi hlti; set y := 2 * t i * κ i * α i
  have hw : |2 * t i * κ i * (α i + 2 * Real.pi * κ i * r) - y| < η := by
    rw [show 2 * t i * κ i * (α i + 2 * Real.pi * κ i * r) - y =
      4 * Real.pi * (r : ℝ) * (t i * κ i ^ 2) by dsimp [y]; ring, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * Real.pi)]; simpa only [abs_mul, abs_sq] using hlti
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · have := hresi ⌊y⌋; rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))] at this
    linarith [neg_abs_le (2 * t i * κ i * (α i + 2 * Real.pi * κ i * r) - y)]
  · have := hresi (⌊y⌋ + 1)
    rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith [Int.lt_floor_add_one y])] at this
    linarith [le_abs_self (2 * t i * κ i * (α i + 2 * Real.pi * κ i * r) - y)]

private lemma norm_hydroGreen_sub_approxG {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u : WaveletMode n) (b : Fin n) {r : ℤ} (hr : r ≠ 0)
    (hfl : ⌊2 * t * boxSpacing L n * (modeMomentum L u + 2 * Real.pi * boxSpacing L n * r)⌋ =
      ⌊2 * t * boxSpacing L n * modeMomentum L u⌋) :
    let κ := boxSpacing L n; let α := modeMomentum L u
    let d := (b.val + 1 : ℤ) - (boxIndex u : ℤ)
    ‖hydroGreen L t ⟨b, u.freq + r⟩ u - approxG n d t κ α r‖ ≤ (1 / (Real.pi * |(r : ℝ)|)) *
      ‖Complex.exp (-4 * Real.pi ^ 2 * Complex.I * t * κ ^ 2 * (r : ℂ) ^ 2) - 1‖ := by
  intro κ α d; have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
  have hβ : modeMomentum L ⟨b, u.freq + r⟩ = α + 2 * Real.pi * κ * r := by
    simpa [α, κ, modeMomentum_apply] using boxMomentum_add_freq L u r
  rw [hydroGreen_of_freq_ne L t (fun h ↦ hr (by linarith)), hβ,
    show ((boxIndex (⟨b, u.freq + r⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ)) = d by
      simp [d, boxIndex_apply]]
  have hpref : (κ : ℂ) / (Complex.I * (((α + 2 * Real.pi * κ * r) - α : ℝ) : ℂ)) =
      1 / (2 * Real.pi * Complex.I * r) := by
    rw [show (α + 2 * Real.pi * κ * r) - α = 2 * Real.pi * κ * r by ring]
    push_cast; field_simp [hκ.ne', Complex.I_ne_zero, hrC, Real.pi_ne_zero]
  have hexp_sq : Complex.exp (-Complex.I * t * ((α + 2 * Real.pi * κ * r : ℝ) : ℂ) ^ 2) =
      Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * Complex.exp (-Complex.I * (4 * Real.pi * t *
        κ * α) * r) * Complex.exp (-4 * Real.pi ^ 2 * Complex.I * t * κ ^ 2 * (r : ℂ) ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [approxG_apply]; change _ ≤ _
  rw [show modeMomentum L u = α from rfl, show boxSpacing L n = κ from rfl, hfl,
    hpref, hexp_sq, show ∀ a b c e D : ℂ, a * (b * c * e * D - b * D) - (-a) * b * (1 - c) * D =
      -a * b * c * (1 - e) * D from fun _ _ _ _ _ ↦ by ring]
  simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
    norm_exp_neg_I_sq]
  rw [show -Complex.I * (4 * (Real.pi : ℂ) * t * κ * α) * r =
      Complex.I * ((-(4 * Real.pi * t * κ * α * r) : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_real_mul, mul_one, norm_sub_rev]
  have habs : |(r : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hr)
  exact (mul_le_mul_of_nonneg_left (norm_discreteDeriv_le_two hn d _) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, habs])

theorem tendsto_hydroGreen_sub_approxG {ι : Type*} {l : Filter ι} {L t : ι → ℝ}
    {n : ι → ℕ} {u : (i : ι) → WaveletMode (n i)} {b : (i : ι) → Fin (n i)} {η : ℝ}
    (hη : 0 < η) (hL : ∀ᶠ i in l, 0 < L i) (hn : ∀ᶠ i in l, 0 < n i)
    (hres : ∀ᶠ i in l, ∀ k : ℤ,
      η ≤ |2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i) - k|)
    (htκ2 : Tendsto (fun i ↦ t i * boxSpacing (L i) (n i) ^ 2) l (nhds 0)) {r : ℤ}
    (hr : r ≠ 0) : Tendsto (fun i ↦ hydroGreen (L i) (t i) ⟨b i, (u i).freq + r⟩ (u i) -
      approxG (n i) (((b i).val + 1 : ℤ) - (boxIndex (u i) : ℤ)) (t i) (boxSpacing (L i) (n i))
        (modeMomentum (L i) (u i)) r) l (nhds 0) := by
  have hph := (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_exp_quad_phase_sub_one htκ2 r)).const_mul (1 / (Real.pi * |(r : ℝ)|))
  rw [mul_zero] at hph; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hph
  filter_upwards [hL, hn, eventually_floor_shift_eq hη hres htκ2 r] with i hLi hni hfli
  exact norm_hydroGreen_sub_approxG hLi hni (t i) (u i) (b i) hr hfli

theorem tendsto_hydroGreen_conj_sub_approxG {ι : Type*} {l : Filter ι} {L t : ι → ℝ}
    {n : ι → ℕ} {u : (i : ι) → WaveletMode (n i)} {b : (i : ι) → Fin (n i)} {η : ℝ}
    (hη : 0 < η) (hL : ∀ᶠ i in l, 0 < L i) (hn : ∀ᶠ i in l, 0 < n i)
    (hres : ∀ᶠ i in l, ∀ k : ℤ,
      η ≤ |2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i) - k|)
    (htκ2 : Tendsto (fun i ↦ t i * boxSpacing (L i) (n i) ^ 2) l (nhds 0)) {r : ℤ}
    (hr : r ≠ 0) : Tendsto (fun i ↦ starRingEnd ℂ (hydroGreen (L i) (t i)
      ⟨b i, (u i).freq + r⟩ (u i)) - starRingEnd ℂ (approxG (n i) (((b i).val + 1 : ℤ) -
        (boxIndex (u i) : ℤ)) (t i) (boxSpacing (L i) (n i)) (modeMomentum (L i) (u i)) r)) l
      (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← (starRingEnd ℂ).map_sub, Complex.norm_conj] using
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_hydroGreen_sub_approxG hη hL hn hres htκ2 hr)

/-- Hydrodynamic limit of `P_w^{hydro}(ᾱ; 0)` (`Eqs. 907–938` modulo `n`, physical velocity `+2α`
matching GHD `Eq. 776`). -/
theorem tendsto_hydroParticleContent_sub_periodicTriangle {ι : Type*} {l : Filter ι}
    {L t : ι → ℝ} {n : ι → ℕ} {u : (i : ι) → WaveletMode (n i)} {b : (i : ι) → Fin (n i)}
    {w : ι → ℝ → ℂ} {η : ℝ} (hη : 0 < η)
    (hL : ∀ᶠ i in l, 0 < L i) (hn : ∀ᶠ i in l, 2 ≤ n i)
    (hres : ∀ᶠ i in l, ∀ k : ℤ,
      η ≤ |2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i) - k|)
    (htκ2 : Filter.Tendsto (fun i ↦ t i * boxSpacing (L i) (n i) ^ 2) l (nhds 0))
    {M : ℝ} (hw_bdd : ∀ᶠ i in l, ∀ x, ‖w i x‖ ≤ M)
    (hw_slow : ∀ k : ℤ, Filter.Tendsto (fun i ↦
      w i (modeMomentum (L i) (u i) + 2 * Real.pi * boxSpacing (L i) (n i) * k) -
        w i (modeMomentum (L i) (u i))) l (nhds 0)) :
    Filter.Tendsto (fun i ↦
      hydroParticleContent (L i) (t i) (u i) (b i) (w i) -
        w i (modeMomentum (L i) (u i)) *
          ((periodicTriangle (n i) (((b i).val + 1 : ℤ) - (boxIndex (u i) : ℤ))
            (2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i)) : ℝ) : ℂ))
      l (nhds 0) := by
  by_cases hl : l = ⊥; · subst hl; simp
  have hM0 : 0 ≤ M := by
    have : l.NeBot := ⟨hl⟩; rcases hw_bdd.exists with ⟨i, hi⟩; exact (norm_nonneg _).trans (hi 0)
  let κ := fun i ↦ boxSpacing (L i) (n i); let α := fun i ↦ modeMomentum (L i) (u i)
  let d := fun i ↦ ((b i).val + 1 : ℤ) - (boxIndex (u i) : ℤ); let y := fun i ↦ 2 * t i * κ i * α i
  let f : ι → ℤ → ℂ := fun i k ↦ w i (boxMomentum (L i) (n i) ((u i).freq + k)) *
    ((‖hydroGreen (L i) (t i) ⟨b i, (u i).freq + k⟩ (u i)‖ ^ 2 : ℝ) : ℂ)
  let gR : ι → ℤ → ℝ := fun i k ↦ if k = 0 then
    ‖hydroGreen (L i) (t i) ⟨b i, (u i).freq⟩ (u i)‖ ^ 2
    else ‖approxG (n i) (d i) (t i) (κ i) (α i) k‖ ^ 2
  let g : ι → ℤ → ℂ := fun i k ↦ w i (α i) * ((gR i k : ℝ) : ℂ)
  let B : ℤ → ℝ := fun k ↦ if k = 0 then 4 * M else M * (4 / Real.pi ^ 2) * (1 / (k : ℝ) ^ 2)
  have hB : Summable B := summable_ite_zero_inv_sq (4 * M) (M * (4 / Real.pi ^ 2))
  have hgR_le : ∀ i, 0 < n i → ∀ k,
      gR i k ≤ (if k = 0 then 4 else (4 / Real.pi ^ 2) * (1 / (k : ℝ) ^ 2)) := fun i hni k ↦ by
    dsimp [gR]; split_ifs with hk
    · nlinarith [norm_hydroGreen_diag_le hni (L i) (t i) (u i) (b i),
        norm_nonneg (hydroGreen (L i) (t i) ⟨b i, (u i).freq⟩ (u i))]
    · exact (pow_le_pow_left₀ (norm_nonneg _) (norm_approxG_le hni (d i) (t i) (κ i) (α i) hk)
        2).trans_eq (by rw [div_pow, mul_pow, sq_abs]; ring)
  have hbound : ∀ᶠ i in l, ∀ k : ℤ, ‖f i k‖ ≤ B k ∧ ‖g i k‖ ≤ B k := by
    filter_upwards [hL, hn, hw_bdd] with i hLi hni hwi k; have hni0 : 0 < n i := by omega
    refine ⟨?_, ?_⟩
    · dsimp [f, B]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      split_ifs with hk
      · subst hk; rw [add_zero]
        have hsq : ‖hydroGreen (L i) (t i) ⟨b i, (u i).freq⟩ (u i)‖ ^ 2 ≤ 4 := by
          nlinarith [norm_hydroGreen_diag_le hni0 (L i) (t i) (u i) (b i),
            norm_nonneg (hydroGreen (L i) (t i) ⟨b i, (u i).freq⟩ (u i))]
        exact (mul_le_mul (hwi _) hsq (sq_nonneg _) hM0).trans_eq (by ring)
      · exact (mul_le_mul (hwi _) (norm_hydroGreen_offDiag_shift_sq_le hLi hni0 (t i) (u i)
          (b i) hk) (sq_nonneg _) hM0).trans_eq (by ring)
    · have hg0 : 0 ≤ gR i k := by dsimp [gR]; split_ifs <;> positivity
      dsimp [g, B]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg0]
      have hb := hgR_le i hni0 k; split_ifs at hb ⊢ <;>
        exact (mul_le_mul (hwi _) hb hg0 hM0).trans_eq (by ring)
  have hpw : ∀ k : ℤ, Filter.Tendsto (fun i ↦ f i k - g i k) l (nhds 0) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simpa [f, g, gR, α, modeMomentum_apply] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ι ↦ (0 : ℂ)) l (nhds 0))
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa only [zero_mul, mul_zero, add_zero] using ((tendsto_zero_iff_norm_tendsto_zero.mp
          (hw_slow k)).mul_const (4 / (Real.pi ^ 2 * (k : ℝ) ^ 2))).add
          ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_exp_quad_phase_sub_one htκ2 k)).const_mul
            (M * (4 / (Real.pi ^ 2 * (k : ℝ) ^ 2)))))
      filter_upwards [hL, hn, hw_bdd, eventually_floor_shift_eq hη hres htκ2 k] with
          i hLi hni hwi hfli
      have hni0 : 0 < n i := by omega
      dsimp [f, g]; simp only [boxMomentum_add_freq]
      set c1 := ‖hydroGreen (L i) (t i) ⟨b i, (u i).freq + k⟩ (u i)‖ ^ 2
      set c2 := ‖approxG (n i) (d i) (t i) (κ i) (α i) k‖ ^ 2
      have hsplit : ‖w i (α i + 2 * Real.pi * κ i * k) * (c1 : ℂ) -
            w i (α i) * ((gR i k : ℝ) : ℂ)‖ ≤ ‖w i (α i + 2 * Real.pi * κ i * k) - w i (α i)‖ *
          c1 + ‖w i (α i)‖ * |c1 - gR i k| := by
        rw [show w i (α i + 2 * Real.pi * κ i * k) * (c1 : ℂ) - w i (α i) * ((gR i k : ℝ) : ℂ) =
          (w i (α i + 2 * Real.pi * κ i * k) - w i (α i)) * (c1 : ℂ) +
            w i (α i) * ((c1 - gR i k : ℝ) : ℂ) by push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      have hsq2 : |c1 - gR i k| ≤ (4 / (Real.pi ^ 2 * (k : ℝ) ^ 2)) *
          ‖Complex.exp (-4 * Real.pi ^ 2 * Complex.I * t i * κ i ^ 2 * (k : ℂ) ^ 2) - 1‖ := by
        rw [show gR i k = c2 by dsimp [gR]; rw [ite_eq_right (fun h ↦ absurd h hk)],
          show |c1 - c2| = |‖hydroGreen (L i) (t i) ⟨b i, (u i).freq + k⟩ (u i)‖ -
            ‖approxG (n i) (d i) (t i) (κ i) (α i) k‖| * (‖hydroGreen (L i) (t i)
              ⟨b i, (u i).freq + k⟩ (u i)‖ + ‖approxG (n i) (d i) (t i) (κ i) (α i) k‖) by
          rw [← abs_of_nonneg (by positivity : 0 ≤ ‖_‖ + ‖_‖), ← abs_mul]; congr 1; ring]
        have habs : |(k : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
        refine (mul_le_mul ((abs_norm_sub_norm_le _ _).trans
          (norm_hydroGreen_sub_approxG hLi hni0 (t i) (u i) (b i) hk hfli))
          ((add_le_add (norm_hydroGreen_offDiag_shift_le hLi hni0 (t i) (u i) (b i) hk)
            (norm_approxG_le hni0 (d i) (t i) (κ i) (α i) hk)).trans_eq
            (by ring : _ = 4 / (Real.pi * |(k : ℝ)|))) (by positivity) (by positivity)).trans_eq
          (by dsimp [κ]; rw [← sq_abs (k : ℝ)]; field_simp [Real.pi_ne_zero, habs])
      have hc1 := norm_hydroGreen_offDiag_shift_sq_le hLi hni0 (t i) (u i) (b i) hk
      linarith [mul_le_mul_of_nonneg_left hc1
        (norm_nonneg (w i (α i + 2 * Real.pi * κ i * k) - w i (α i))),
        mul_le_mul (hwi (α i)) hsq2 (abs_nonneg _) hM0]
  refine (tendsto_tsum_sub_of_tail_bound hB (fun k ↦ by dsimp [B]; split_ifs <;> positivity)
    hbound hpw).congr' ?_
  filter_upwards [hL, hn] with i _ hni; have hni0 : 0 < n i := by omega
  have hf_eq : ∑' k : ℤ, f i k = hydroParticleContent (L i) (t i) (u i) (b i) (w i) := by
    rw [hydroParticleContent_apply]; exact (Equiv.addLeft (u i).freq).tsum_eq fun m ↦
      w i (boxMomentum (L i) (n i) m) * ((‖hydroGreen (L i) (t i) ⟨b i, m⟩ (u i)‖ ^ 2 : ℝ) : ℂ)
  have hg_eq : ∑' k : ℤ, g i k = w i (α i) * ((periodicTriangle (n i) (d i) (y i) : ℝ) : ℂ) := by
    dsimp [g]; rw [tsum_mul_left]; congr 1
    have hgR_summ : Summable (gR i) := (summable_ite_zero_inv_sq 4
      (4 / Real.pi ^ 2)).of_nonneg_of_le (fun _ ↦ by dsimp [gR]; split_ifs <;> positivity)
      fun k ↦ by have hb := hgR_le i hni0 k; split_ifs at hb ⊢ <;> simpa using hb
    rw [← Complex.ofReal_tsum, Complex.ofReal_inj,
      ← hgR_summ.sum_add_tsum_compl (s := ({0} : Finset ℤ)), Finset.sum_singleton]
    have hcompl : ∑' k : ↥(({0} : Finset ℤ) : Set ℤ)ᶜ, gR i k.1 = ‖discreteDeriv (n i) (d i)
        ⌊y i⌋‖ ^ 2 * ((1 / (4 * Real.pi ^ 2)) * ∑' m : {m : ℤ // m ≠ 0},
          ‖1 - Complex.exp (Complex.I * (4 * Real.pi * t i * κ i * α i) * m)‖ ^ 2 /
            (m : ℝ) ^ 2) := by
      let e : ↥(({0} : Finset ℤ) : Set ℤ)ᶜ ≃ {m : ℤ // m ≠ 0} :=
        ⟨fun m ↦ ⟨m.1, by simpa using m.2⟩, fun m ↦ ⟨m.1, by simpa using m.2⟩,
          fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      rw [← tsum_mul_left, ← tsum_mul_left, ← e.symm.tsum_eq]; refine tsum_congr fun m ↦ ?_
      dsimp [gR, e]; rw [ite_eq_right m.2, norm_approxG, mul_pow, div_pow, mul_pow, sq_abs]
      dsimp [y]; ring
    rw [hcompl, tsum_one_sub_exp_norm_sq_div_sq]
    dsimp [gR]; rw [norm_diag_hydroGreen_sq_eq hni (L i) (t i) (u i) (b i)]
    exact hydroParticleContent_const_kernel_eq_periodicTriangle hni (d i) (y i)
  rw [hf_eq, hg_eq]

/-- Corollary matching `Eq. 938` (repaired sign `b - b(ᾱ)`) inside
`|(b.val + 1 : ℤ) - (boxIndex u : ℤ) - 2 t κ α| < n - 1`. -/
theorem tendsto_hydroParticleContent_sub_eq938 {ι : Type*} {l : Filter ι}
    {L t : ι → ℝ} {n : ι → ℕ} {u : (i : ι) → WaveletMode (n i)} {b : (i : ι) → Fin (n i)}
    {w : ι → ℝ → ℂ} {η : ℝ} (hη : 0 < η)
    (hL : ∀ᶠ i in l, 0 < L i) (hn : ∀ᶠ i in l, 2 ≤ n i)
    (hres : ∀ᶠ i in l, ∀ k : ℤ,
      η ≤ |2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i) - k|)
    (hwin : ∀ᶠ i in l,
      |(((b i).val + 1 : ℤ) - (boxIndex (u i) : ℤ) : ℝ) -
        2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i)| < (n i : ℝ) - 1)
    (htκ2 : Filter.Tendsto (fun i ↦ t i * boxSpacing (L i) (n i) ^ 2) l (nhds 0))
    {M : ℝ} (hw_bdd : ∀ᶠ i in l, ∀ x, ‖w i x‖ ≤ M)
    (hw_slow : ∀ k : ℤ, Filter.Tendsto (fun i ↦
      w i (modeMomentum (L i) (u i) + 2 * Real.pi * boxSpacing (L i) (n i) * k) -
        w i (modeMomentum (L i) (u i))) l (nhds 0)) :
    Filter.Tendsto (fun i ↦
      hydroParticleContent (L i) (t i) (u i) (b i) (w i) -
        w i (modeMomentum (L i) (u i)) *
          ((eq938Triangle (((b i).val + 1 : ℤ) - (boxIndex (u i) : ℤ))
            (2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i)) : ℝ) : ℂ))
      l (nhds 0) :=
  (tendsto_hydroParticleContent_sub_periodicTriangle (b := b)
    hη hL hn hres htκ2 hw_bdd hw_slow).congr'
    (hwin.mono fun _ hi ↦ by
      rw [periodicTriangle_eq_eq938Triangle_of_lt _ (by push_cast at hi ⊢; exact hi)])

/-- **Counterexample to the transposed argument order and `-2α` velocity sign propagated from
`Eq. (633)` into `Eqs. (892, 896, 938, 973)`**:
1. At `L = 1, n = 4, u = ⟨0, 1⟩, b = 1, t = 1 / (64π)`, `2 t κ α = 1`: the physical kernel
   `‖hydroGreen 1 t ⟨1, 1⟩ u‖ = 1` and `eq938Triangle ((1 + 1 : ℤ) - 1) 1 = 1` (`+2α` transport),
   whereas the transposed `Eq. (896)/(938)` expressions give `0`.
2. At `L = 1, n = 4, k = 1000, t' = 1 / (64000π)`, on the `N = 2` (even) state
   `α₀ = ![⟨0, 1000⟩, ⟨1, 1000⟩]` with `b = 1` and `w(λ) = 1_{λ = α_1000}`, `obsBoxExpectation`
   (and `effectiveRootDensity`, `Eq. 973`) differs strictly from the transposed `Eq. (892)`. -/
theorem hydroParticle_transposed_arg_counterexample :
    let L : ℝ := 1; let n : ℕ := 4; let u : WaveletMode n := ⟨0, 1⟩; let b : Fin n := 1
    let t : ℝ := 1 / (64 * Real.pi); let y : ℝ := 2 * t * boxSpacing L n * modeMomentum L u
    (‖hydroGreen L t ⟨b, 1⟩ u‖ = 1 ∧ hydroGreen L t u ⟨b, 1⟩ = 0 ∧
      eq938Triangle ((b.val + 1 : ℤ) - (boxIndex u : ℤ)) y = 1 ∧
      eq938Triangle ((boxIndex u : ℤ) - (b.val + 1 : ℤ)) y = 0) ∧
    (let t' : ℝ := 1 / (64000 * Real.pi)
     let α₀ : {α : Fin 2 → WaveletMode n // StrictMono α} :=
       ⟨![⟨0, 1000⟩, ⟨1, 1000⟩], fun i j hij ↦ by
         fin_cases i <;> fin_cases j <;>
           first | exact absurd hij (by decide)
                 | exact (WaveletMode.lt_iff _ _).mpr (Or.inl (by decide))⟩
     let w : ℝ → ℂ := fun lam ↦ if lam = boxMomentum L n 1000 then 1 else 0
     ‖freeGreen L t' (⟨1, 1000⟩ : WaveletMode n) (⟨0, 1000⟩ : WaveletMode n)‖ ^ 2 ≠
       ‖freeGreen L t' (⟨0, 1000⟩ : WaveletMode n) (⟨1, 1000⟩ : WaveletMode n)‖ ^ 2 ∧
       obsBoxExpectation L t' α₀.1 b w ≠
         ∑ r : Fin 2, ∑' m : ℤ,
           w (boxMomentum L n m) * ((‖freeGreen L t' (α₀.1 r) ⟨b, m⟩‖ ^ 2 : ℝ) : ℂ)) := by
  intro L n u b t y
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy : y = 1 := by
    dsimp [y, L, n, u, t]
    rw [boxSpacing_apply, modeMomentum_apply, boxMomentum_apply]
    push_cast; field_simp [hpi]; ring
  have hhg_phys : ‖hydroGreen L t ⟨b, 1⟩ u‖ = 1 := by
    rw [hydroGreen_of_freq_eq L t (u := ⟨b, 1⟩) (w := u) rfl,
      show (boxIndex (⟨b, 1⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ) = 1 by
        simp [b, u, n, boxIndex_apply],
      show modeMomentum L (⟨b, 1⟩ : WaveletMode n) = modeMomentum L u by
        simp only [modeMomentum_apply, u],
      show 2 * t * boxSpacing L n * modeMomentum L u = y from rfl, hy,
      show ⌊(1 : ℝ) + 1 / 2⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      show ⌊(1 : ℝ)⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      discreteDeriv_apply]
    simp only [Int.cast_one, sub_self, Complex.ofReal_zero, zero_mul, sub_zero, tildeDelta_zero,
      mul_one, norm_exp_neg_I_sq]
  have hhg_trans : hydroGreen L t u ⟨b, 1⟩ = 0 := by
    rw [hydroGreen_of_freq_eq L t (u := u) (w := ⟨b, 1⟩) rfl,
      show (boxIndex u : ℤ) - (boxIndex (⟨b, 1⟩ : WaveletMode n) : ℤ) = -1 by
        simp [b, u, n, boxIndex_apply],
      show 2 * t * boxSpacing L n * modeMomentum L u = y from rfl, hy,
      show ⌊(1 : ℝ) + 1 / 2⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      show ⌊(1 : ℝ)⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      tildeDelta_of_not_dvd (by decide), discreteDeriv_apply,
      tildeDelta_of_not_dvd (by decide), tildeDelta_of_not_dvd (by decide),
      sub_zero, mul_zero, sub_zero, mul_zero]
  have heq_phys : eq938Triangle ((b.val + 1 : ℤ) - (boxIndex u : ℤ)) y = 1 := by
    rw [eq938Triangle_apply, hy, show ((b.val + 1 : ℤ) - (boxIndex u : ℤ)) = 1 by
      simp [b, u, n, boxIndex_apply]]
    norm_num
  have heq_trans : eq938Triangle ((boxIndex u : ℤ) - (b.val + 1 : ℤ)) y = 0 := by
    rw [eq938Triangle_apply, hy, show ((boxIndex u : ℤ) - (b.val + 1 : ℤ)) = -1 by
      simp [b, u, n, boxIndex_apply]]
    norm_num
  refine ⟨⟨hhg_phys, hhg_trans, heq_phys, heq_trans⟩, ?_⟩
  intro t' α₀ w
  have ht'0 : 0 ≤ t' := by dsimp [t']; positivity
  have hy' : 2 * t' * boxSpacing L n * modeMomentum L (⟨1, 1000⟩ : WaveletMode n) = 1 := by
    dsimp [t', L, n]
    rw [boxSpacing_apply, modeMomentum_apply, boxMomentum_apply]
    push_cast; field_simp [hpi]; ring
  have h18_lt : 18 * boxSpacing L n * Real.sqrt t' < 1 / 4 := by
    have hpi2 : (16 : ℝ) < 10 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt : (4 : ℝ) < Real.sqrt (10 * Real.pi) :=
      (Real.lt_sqrt_of_sq_lt (by norm_num; linarith)).trans_eq rfl
    have ht_eq : 18 * boxSpacing L n * Real.sqrt t' = 9 / (10 * Real.sqrt (10 * Real.pi)) := by
      dsimp [L, n, t']; rw [boxSpacing_apply, one_div, Real.sqrt_inv]
      have h6400 : Real.sqrt (64000 * Real.pi) = 80 * Real.sqrt (10 * Real.pi) := by
        rw [show (64000 * Real.pi : ℝ) = 80 ^ 2 * (10 * Real.pi) by ring,
          Real.sqrt_mul (sq_nonneg 80), Real.sqrt_sq (by norm_num)]
      rw [h6400]; ring
    rw [ht_eq, div_lt_iff₀ (by positivity)]
    linarith
  have hbd_phys := (norm_freeGreen_sub_hydroGreen_of_freq_eq_le (by norm_num : (0 : ℝ) < L)
    (by decide : 0 < n) ht'0 (u := (⟨1, 1000⟩ : WaveletMode n))
    (w := (⟨0, 1000⟩ : WaveletMode n)) rfl).trans_lt h18_lt
  have hbd_trans := (norm_freeGreen_sub_hydroGreen_of_freq_eq_le (by norm_num : (0 : ℝ) < L)
    (by decide : 0 < n) ht'0 (u := (⟨0, 1000⟩ : WaveletMode n))
    (w := (⟨1, 1000⟩ : WaveletMode n)) rfl).trans_lt h18_lt
  have hhg'_phys : ‖hydroGreen L t' (⟨1, 1000⟩ : WaveletMode n) (⟨0, 1000⟩ : WaveletMode n)‖ =
      1 := by
    rw [hydroGreen_of_freq_eq L t' (u := (⟨1, 1000⟩ : WaveletMode n))
        (w := (⟨0, 1000⟩ : WaveletMode n)) rfl,
      show (boxIndex (⟨1, 1000⟩ : WaveletMode n) : ℤ) -
        (boxIndex (⟨0, 1000⟩ : WaveletMode n) : ℤ) = 1 by simp [n, boxIndex_apply],
      show modeMomentum L (⟨1, 1000⟩ : WaveletMode n) =
        modeMomentum L (⟨1, 1000⟩ : WaveletMode n) from rfl,
      hy', show ⌊(1 : ℝ) + 1 / 2⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      show ⌊(1 : ℝ)⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      discreteDeriv_apply]
    simp only [Int.cast_one, sub_self, Complex.ofReal_zero, zero_mul, sub_zero, tildeDelta_zero,
      mul_one, norm_exp_neg_I_sq]
  have hhg'_trans : hydroGreen L t' (⟨0, 1000⟩ : WaveletMode n) (⟨1, 1000⟩ : WaveletMode n) =
      0 := by
    rw [hydroGreen_of_freq_eq L t' (u := (⟨0, 1000⟩ : WaveletMode n))
        (w := (⟨1, 1000⟩ : WaveletMode n)) rfl,
      show (boxIndex (⟨0, 1000⟩ : WaveletMode n) : ℤ) -
        (boxIndex (⟨1, 1000⟩ : WaveletMode n) : ℤ) = -1 by simp [n, boxIndex_apply],
      show modeMomentum L (⟨0, 1000⟩ : WaveletMode n) =
        modeMomentum L (⟨1, 1000⟩ : WaveletMode n) by simp only [modeMomentum_apply],
      hy', show ⌊(1 : ℝ) + 1 / 2⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      show ⌊(1 : ℝ)⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      tildeDelta_of_not_dvd (by decide), discreteDeriv_apply,
      tildeDelta_of_not_dvd (by decide), tildeDelta_of_not_dvd (by decide),
      sub_zero, mul_zero, sub_zero, mul_zero]
  have hfg_gt : 3 / 4 <
      ‖freeGreen L t' (⟨1, 1000⟩ : WaveletMode n) (⟨0, 1000⟩ : WaveletMode n)‖ := by
    have htri := norm_sub_norm_le
      (hydroGreen L t' (⟨1, 1000⟩ : WaveletMode n) (⟨0, 1000⟩ : WaveletMode n))
      (freeGreen L t' (⟨1, 1000⟩ : WaveletMode n) (⟨0, 1000⟩ : WaveletMode n))
    rw [hhg'_phys, norm_sub_rev] at htri
    linarith [htri.trans_lt hbd_phys]
  have hfg_lt : ‖freeGreen L t' (⟨0, 1000⟩ : WaveletMode n) (⟨1, 1000⟩ : WaveletMode n)‖ <
      1 / 4 := by
    simpa [hhg'_trans] using hbd_trans
  have hsq_ne : ‖freeGreen L t' (⟨1, 1000⟩ : WaveletMode n) (⟨0, 1000⟩ : WaveletMode n)‖ ^ 2 ≠
      ‖freeGreen L t' (⟨0, 1000⟩ : WaveletMode n) (⟨1, 1000⟩ : WaveletMode n)‖ ^ 2 := by
    have h1 : (9 / 16 : ℝ) <
        ‖freeGreen L t' (⟨1, 1000⟩ : WaveletMode n) (⟨0, 1000⟩ : WaveletMode n)‖ ^ 2 := by
      nlinarith
    have h2 : ‖freeGreen L t' (⟨0, 1000⟩ : WaveletMode n) (⟨1, 1000⟩ : WaveletMode n)‖ ^ 2 <
        1 / 16 := by
      nlinarith [norm_nonneg (freeGreen L t' (⟨0, 1000⟩ : WaveletMode n)
        (⟨1, 1000⟩ : WaveletMode n))]
    linarith
  refine ⟨hsq_ne, fun heq ↦ ?_⟩
  have hm_inj : ∀ m : ℤ, w (boxMomentum L n m) = if m = 1000 then 1 else 0 := fun m ↦ by
    dsimp [w]
    by_cases hm : m = 1000
    · simp [hm]
    · simp only [hm, ↓reduceIte]; refine ite_eq_right fun hbm ↦ absurd ?_ hm
      have hbm' := hbm; rw [boxMomentum_apply, boxMomentum_apply] at hbm'
      have : (2 * Real.pi * (n : ℝ) / L) ≠ 0 := by dsimp [L, n]; positivity
      exact_mod_cast (mul_left_cancel₀ this (by linarith :
        (2 * Real.pi * (n : ℝ) / L) * (m : ℝ) = (2 * Real.pi * (n : ℝ) / L) * (1000 : ℝ)))
  rw [obsBoxExpectation_apply, Fin.sum_univ_two, Fin.sum_univ_two] at heq
  simp_rw [hm_inj, ite_mul, one_mul, zero_mul, tsum_ite_eq] at heq
  dsimp [α₀, b] at heq
  have heq' := Complex.ofReal_injective (add_right_cancel heq)
  exact hsq_ne heq'

end Papers.arxiv_2303_17494

end
