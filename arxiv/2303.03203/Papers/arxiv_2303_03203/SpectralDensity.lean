/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Béhani, "Linear dynamics of an
   operator associated to the Collatz map", arXiv:2303.03203, https://arxiv.org/abs/2303.03203v1,
   DOI: https://doi.org/10.1090/proc/16627. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2303_03203.NeklyudovEigenvectors

import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Eigenvector Density, Empty Adjoint Point Spectrum, and Bergman Spectral Bounds

Proves the orbit-sequence lemmas and orthogonality claim yielding density of Neklyudov eigenvectors
on disks and annuli, derives the explicit adjoint formula for $\mathcal{T}^*$ and proves that
$\sigma_p(\mathcal{T}^*) = \emptyset$, and establishes the Section 4 Bergman iterate-norm
polynomial formula and spectral inclusions.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2303_03203`:

* `lemma_sequences`, `claim_coeff_eq_zero`, `theorem_densityeigenvectors`,
  `theorem_densityeigenvectors_bergman`, `dense_span_neklyudovVec_annulus`.
* `quotCoeff_adjoint_collatzOp`, `lemma_sequences2`, `theorem_noeigenvalues`,
  `theorem_noeigenvalues_bergman`.
* `prop_bergman_norm_pow_sq_eq_max_polys`, `bergmanCollatzOp_pointSpectrum_and_spectrum`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.03203`):
* Section 2, Lemma , Claim , and Theorem
   (lines 695--1165): `lemma_sequences`, `claim_coeff_eq_zero`,
  `theorem_densityeigenvectors`, `theorem_densityeigenvectors_bergman`.
* Section 2, Lemma  and Theorem
  (lines 1170--1557): `quotCoeff_adjoint_collatzOp`, `lemma_sequences2`, `theorem_noeigenvalues`,
  `theorem_noeigenvalues_bergman`.
* Section 3 annulus density step (lines 1756--1776): `dense_span_neklyudovVec_annulus`.
* Section 4 spectral inclusion and iterate-norm Proposition (lines 2147--2274):
  `prop_bergman_norm_pow_sq_eq_max_polys`, `bergmanCollatzOp_pointSpectrum_and_spectrum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03203

/-! ### Section 3: Orbit-Sequence Lemma, Claim, and Density of Eigenvectors -/

section DensityEigenvectors

private lemma exists_powTwo_of_seq_hit {k : ℕ} {m j : ℕ → ℕ}
    (hmpos : ∀ n ≥ 1, 1 ≤ m n)
    (hiter : ∀ n ≥ 1, 3 * m n + 2 = collatz^[j n] k)
    (hgt : ∀ n ≥ 1, j (n + 1) > j n ↔ ∀ i : ℕ, 3 * m n + 2 ≠ 2 ^ (i + 2))
    (hdich : StrictMonoOn j {n | 1 ≤ n} ∨ ∃ N ≥ 1, ∀ n ≥ N, j n = j N)
    (hhit : ∃ n i : ℕ, collatz^[n] k = 2 ^ i) :
    ∃ N ≥ 1, ∃ i : ℕ, 3 * m N + 2 = 2 ^ (i + 2) := by
  by_contra hnone; push Not at hnone
  have hstrict : StrictMonoOn j {n | 1 ≤ n} := by
    rcases hdich with hs | ⟨N, hN, hconst⟩
    · exact hs
    · have hlt := (hgt N hN).mpr (hnone N hN); have heq := hconst (N + 1) (by omega); omega
  have hleN : ∀ n ≥ 1, n - 1 ≤ j n := fun n hn ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; induction r with
    | zero => omega
    | succ r ih =>
      have hlt : j (r + 1) < j (r + 1 + 1) := hstrict (by simp) (by simp) (by omega); omega
  rcases hhit with ⟨n₀, i₀, hn₀⟩; set N := n₀ + 1; have hN1 : 1 ≤ N := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by have := hleN N hN1; omega : n₀ ≤ j N)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, collatz^[j N] k = 2 ^ i := by
    rw [hd, add_comm, Function.iterate_add_apply]
    exact collatz_iterate_mem_powTwo_of_mem ⟨i₀, hn₀⟩ d
  rw [← hiter N hN1] at hi; have hmN := hmpos N hN1
  match i, hi with
  | 0, hi => norm_num at hi
  | 1, hi => norm_num at hi; omega
  | i'' + 2, hi => exact hnone N hN1 i'' hi

private lemma coeff_eq_zero_of_lower_bound_subseq {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (f : WeightedBergmanQuotient ω hω) {φ : ℕ → ℕ} (hinj : Function.Injective φ)
    {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ r : ℕ, C * ‖quotCoeff ω hω f k‖ ^ 2 ≤ ‖quotCoeff ω hω f (φ r)‖ ^ 2 / ω (φ r)) :
    quotCoeff ω hω f k = 0 := by
  have hle0 := ge_of_tendsto'
    ((quot_summable_norm_sq_div ω hω f).comp_injective hinj).tendsto_atTop_zero hbound
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle0 hC) (sq_nonneg _)))

private lemma coeff_eq_zero_of_seq_dichotomy {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n) (f : WeightedBergmanQuotient ω hω) {k : ℕ}
    {m p j : ℕ → ℕ} {β : ℕ → ℂ} {γ : ℕ → ℕ}
    (hcoeff : ∀ n ≥ 1, quotCoeff ω hω f k =
      (β n * (ω ((2 * m 1 + 1) * 2 ^ p 1) : ℂ) / (ω (γ n) : ℂ)) * quotCoeff ω hω f (γ n))
    (hmpos : ∀ n ≥ 1, 1 ≤ m n)
    (hiter : ∀ n ≥ 1, 3 * m n + 2 = collatz^[j n] k)
    (hgt : ∀ n ≥ 1, j (n + 1) > j n ↔ ∀ i : ℕ, 3 * m n + 2 ≠ 2 ^ (i + 2))
    (hdich : (StrictMonoOn j {n | 1 ≤ n} ∧ StrictMonoOn γ {n | 1 ≤ n}) ∨
      (∃ N ≥ 1, ∀ n ≥ N, j n = j N ∧ γ n = γ N))
    (hpow_hit : ∀ N ≥ 1, ∀ i : ℕ, 3 * m N + 2 = 2 ^ (i + 2) → quotCoeff ω hω f (γ N) = 0)
    (hβ_pos : ∀ r : ℕ, 0 < ‖β (r + 1)‖)
    (hβ_le : ∀ r : ℕ, ‖β (r + 1)‖ ≤ 1) :
    quotCoeff ω hω f k = 0 := by
  by_cases hhit : ∃ n i : ℕ, collatz^[n] k = 2 ^ i
  · rcases exists_powTwo_of_seq_hit hmpos hiter hgt
      (hdich.imp (fun h ↦ h.1) (fun ⟨N, hN, hc⟩ ↦ ⟨N, hN, fun n hn ↦ (hc n hn).1⟩)) hhit with
      ⟨N, hN, i, hi⟩
    rw [hcoeff N hN, hpow_hit N hN i hi, mul_zero]
  · push Not at hhit
    have hne : ∀ n ≥ 1, ∀ i : ℕ, 3 * m n + 2 ≠ 2 ^ (i + 2) := fun n hn i heq ↦
      hhit (j n) (i + 2) ((hiter n hn).symm.trans heq)
    have hstrict : StrictMonoOn γ {n | 1 ≤ n} := by
      rcases hdich with ⟨_, hs⟩ | ⟨N, hN, hconst⟩
      · exact hs
      · exfalso; have hlt := (hgt N hN).mpr (hne N hN)
        have heq := (hconst (N + 1) (by omega)).1; omega
    let φ : ℕ → ℕ := fun r ↦ γ (r + 1)
    have hinj : Function.Injective φ := fun a b hab ↦ by
      have := hstrict.injOn (by simp : a + 1 ∈ {n | 1 ≤ n}) (by simp : b + 1 ∈ {n | 1 ≤ n}) hab
      omega
    rcases hlow with ⟨c, hc, hle⟩
    refine coeff_eq_zero_of_lower_bound_subseq hω f hinj
      (div_pos hc (sq_pos_of_pos (hω ((2 * m 1 + 1) * 2 ^ p 1)))) fun r ↦ ?_
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hcoeff (r + 1) (by omega))
    simp only [norm_mul, norm_div, Complex.norm_of_nonneg (hω _).le, mul_pow, div_pow] at hnorm
    have hω1 := hω ((2 * m 1 + 1) * 2 ^ p 1); have hωr := hω (γ (r + 1))
    have hβ0 : 0 < ‖β (r + 1)‖ := hβ_pos r
    have hβ_inv : 1 ≤ (‖β (r + 1)‖ ^ 2)⁻¹ :=
      (one_le_inv₀ (sq_pos_of_pos hβ0)).mpr (sq_le_one_iff₀ (norm_nonneg _) |>.mpr (hβ_le r))
    have hrewrite : ‖quotCoeff ω hω f (φ r)‖ ^ 2 / ω (φ r) =
        (‖β (r + 1)‖ ^ 2)⁻¹ * (ω (φ r) / (ω ((2 * m 1 + 1) * 2 ^ p 1)) ^ 2) *
          ‖quotCoeff ω hω f k‖ ^ 2 := by
      rw [hnorm]; dsimp only [φ]; field_simp [hω1.ne', hωr.ne', hβ0.ne']
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (hle (φ r)) (sq_nonneg _)).trans
      (le_mul_of_one_le_left (div_nonneg hωr.le (sq_nonneg _)) hβ_inv)) (sq_nonneg _)

/-- Constructs an orbit-sequence triple `(m, p, j)` relating `quotCoeff ω hω f k` along orbits. -/
theorem lemma_sequences {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (f : WeightedBergmanQuotient ω hω)
    (hrel : ∀ m ≥ 1, ∀ n : ℕ,
      quotCoeff ω hω f ((6 * m + 4) * 2 ^ n) / (ω ((6 * m + 4) * 2 ^ n) : ℂ) =
        quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ))
    {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    ∃ (m p j : ℕ → ℕ),
      (∀ n ≥ 1, quotCoeff ω hω f k =
        ((ω ((2 * m 1 + 1) * 2 ^ p 1) : ℂ) / (ω ((6 * m n + 4) * 2 ^ p n) : ℂ)) *
          quotCoeff ω hω f ((6 * m n + 4) * 2 ^ p n)) ∧
      (∀ n ≥ 1, 1 ≤ m n) ∧
      (∀ n ≥ 1, 3 * m n + 2 = collatz^[j n] k) ∧
      (∀ n ≥ 1, j (n + 1) > j n ↔ ∀ i : ℕ, 3 * m n + 2 ≠ 2 ^ (i + 2)) ∧
      ((StrictMonoOn j {n | 1 ≤ n} ∧
          StrictMonoOn (fun n ↦ (6 * m n + 4) * 2 ^ p n) {n | 1 ≤ n}) ∨
        (∃ N ≥ 1, ∀ n ≥ N, j n = j N ∧
          (6 * m n + 4) * 2 ^ p n = (6 * m N + 4) * 2 ^ p N)) := by
  let t := seqTripleOne k hk3 hk2
  refine ⟨fun n ↦ (t n).1, fun n ↦ (t n).2.1, fun n ↦ (t n).2.2, ?_,
    fun _ hn ↦ seqTripleOne_m_pos hk3 hk2 hn, fun _ hn ↦ seqTripleOne_iterate hk3 hk2 hn,
    fun _ hn ↦ seqTripleOne_j_gt_iff hk3 hk2 hn, seqTripleOne_dichotomy hk3 hk2⟩
  intro n hn; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; induction r with
  | zero =>
    have hinit := (seqTripleOne_init hk3 hk2).1
    have heq := hrel (t 1).1 (seqTripleOne_m_pos hk3 hk2 (n := 1) le_rfl) (t 1).2.1
    have hω1 : (ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) ≠ 0 := by exact_mod_cast (hω _).ne'
    change quotCoeff ω hω f k = _; conv_lhs => rw [hinit]
    have hmul := congrArg (fun z : ℂ ↦ (ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) * z) heq.symm
    rw [mul_div_cancel₀ _ hω1] at hmul; rw [hmul]; ring
  | succ r ih =>
    by_cases hpow : ∃ i : ℕ, 3 * (t (r + 1)).1 + 2 = 2 ^ (i + 2)
    · rcases seqTripleOne_step_powTwo hk3 hk2 (n := r + 1) (by omega) hpow with ⟨h1, h2, _⟩
      change quotCoeff ω hω f k = ((ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) /
          (ω ((6 * (t (r + 1 + 1)).1 + 4) * 2 ^ (t (r + 1 + 1)).2.1) : ℂ)) *
          quotCoeff ω hω f ((6 * (t (r + 1 + 1)).1 + 4) * 2 ^ (t (r + 1 + 1)).2.1)
      rw [h1, h2]; exact ih
    · push Not at hpow
      have htr := (seqTripleOne_step_not_powTwo hk3 hk2 (n := r + 1) (by omega) hpow).1
      have heq := hrel (t (r + 1 + 1)).1 (seqTripleOne_m_pos hk3 hk2 (n := r + 1 + 1) (by omega))
        (t (r + 1 + 1)).2.1
      change quotCoeff ω hω f k = ((ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) /
          (ω ((6 * (t (r + 1 + 1)).1 + 4) * 2 ^ (t (r + 1 + 1)).2.1) : ℂ)) *
          quotCoeff ω hω f ((6 * (t (r + 1 + 1)).1 + 4) * 2 ^ (t (r + 1 + 1)).2.1)
      rw [ih, div_mul_eq_mul_div, htr, mul_div_assoc, ← heq]; ring

/-- If `ω` has a positive lower bound and `f` satisfies the Neklyudov orthogonality relations and
vanishes on `2 ^ (n + 2)`, then `quotCoeff ω hω f k = 0` for every `k ≥ 3`. -/
theorem claim_coeff_eq_zero {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (f : WeightedBergmanQuotient ω hω)
    (hrel : ∀ m ≥ 1, ∀ n : ℕ,
      quotCoeff ω hω f ((6 * m + 4) * 2 ^ n) / (ω ((6 * m + 4) * 2 ^ n) : ℂ) =
        quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ))
    (hpow2 : ∀ n : ℕ, quotCoeff ω hω f (2 ^ (n + 2)) = 0) :
    ∀ k ≥ 3, quotCoeff ω hω f k = 0 := by
  intro k hk3; by_cases hk2 : ∃ i : ℕ, k = 2 ^ (i + 2)
  · rcases hk2 with ⟨i, rfl⟩; exact hpow2 i
  · push Not at hk2
    rcases lemma_sequences hω f hrel hk3 hk2 with ⟨m, p, j, hcoeff, hmpos, hiter, hgt, hdich⟩
    refine coeff_eq_zero_of_seq_dichotomy hω hlow f (m := m) (p := p) (j := j) (β := fun _ ↦ 1)
      (γ := fun n ↦ (6 * m n + 4) * 2 ^ p n)
      (fun n hn ↦ by simpa using hcoeff n hn) hmpos hiter hgt hdich (fun N _ i hi ↦ ?_)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    have hpow_eq : (6 * m N + 4) * 2 ^ p N = 2 ^ (i + p N + 1 + 2) := by
      calc (6 * m N + 4) * 2 ^ p N = (3 * m N + 2) * 2 ^ (p N + 1) := by ring
        _ = 2 ^ (i + 2) * 2 ^ (p N + 1) := by rw [hi]
        _ = 2 ^ (i + p N + 1 + 2) := by rw [← pow_add]; ring_nf
    rw [hpow_eq, hpow2]

private lemma coeff_eq_zero_of_powerSeries_eqOn_zero {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ z : ℂ, ‖z‖ < R → Summable fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ n)
    {s : Set ℂ} (hs_acc : ∃ z₀ ∈ Metric.ball (0 : ℂ) R, z₀ ∈ closure (s \ {z₀}))
    (hvanish : ∀ z ∈ s, ∑' n : ℕ, a n * z ^ n = 0) :
    ∀ n : ℕ, a n = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  let φ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, a n * z ^ n
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine le_of_forall_lt fun r hr ↦ ?_; lift r to NNReal using (hr.trans_le le_top).ne
    have hr_lt : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr; exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr
    let t : NNReal := ⟨((r : ℝ) + R) / 2, by linarith [r.coe_nonneg]⟩
    have hrt : r < t := by change (r : ℝ) < ((r : ℝ) + R) / 2; linarith
    have htR : (t : ℝ) < R := by change ((r : ℝ) + R) / 2 < R; linarith
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hrt) (p.le_radius_of_summable
      ((hsumm (t : ℂ) (by simpa [Complex.norm_of_nonneg t.coe_nonneg] using htR)).congr
        fun n ↦ by simp [p]))
  have hfps : HasFPowerSeriesOnBall φ p 0 (ENNReal.ofReal R) := by
    refine ((p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR) hrad)).mono
      (ENNReal.ofReal_pos.mpr hR) hrad).congr fun z _ ↦ ?_
    change p.sum z = φ z; exact tsum_congr fun n ↦ by simp [p, mul_comm]
  have heball : Metric.eball (0 : ℂ) (ENNReal.ofReal R) = Metric.ball (0 : ℂ) R := by
    ext z; rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR]
  have han : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) := by rw [← heball]; exact hfps.analyticOnNhd
  rcases hs_acc with ⟨z₀, hz₀, hacc⟩
  have hzero : EqOn φ 0 (Metric.ball (0 : ℂ) R) :=
    han.eqOn_zero_of_preconnected_of_mem_closure (convex_ball 0 R).isPreconnected hz₀
      (closure_mono (Set.sdiff_subset_sdiff_left fun z hz ↦ hvanish z hz) hacc)
  have hzero_at : HasFPowerSeriesAt φ (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 :=
    (by simpa using hasFPowerSeriesAt_const (𝕜 := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ)) :
      HasFPowerSeriesAt (fun _ : ℂ ↦ (0 : ℂ)) 0 0).congr
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR))
        fun z hz ↦ (hzero hz).symm)
  have hp0 : p = 0 := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hzero_at
  intro n; simpa [p] using congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1)) hp0

private lemma summable_neklyudov_inner_series {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (f : WeightedBergmanQuotient ω hω) {k : ℕ} (hk : 1 ≤ k) {μ : ℂ}
    (hμ : Summable fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (k * 2 ^ n)) :
    Summable fun n : ℕ ↦ ‖quotCoeff ω hω f (k * 2 ^ n) / (ω (k * 2 ^ n) : ℂ)‖ * ‖μ‖ ^ n := by
  have hf : Summable fun n : ℕ ↦ ‖quotCoeff ω hω f (k * 2 ^ n)‖ ^ 2 / ω (k * 2 ^ n) :=
    (quot_summable_norm_sq_div ω hω f).comp_injective (strictMono_mul_two_pow hk).injective
  refine ((hf.add hμ).div_const 2).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
  rw [norm_div, Complex.norm_of_nonneg (hω _).le]; have hωpos : 0 < ω (k * 2 ^ n) := hω _
  set A := ‖quotCoeff ω hω f (k * 2 ^ n)‖ / Real.sqrt (ω (k * 2 ^ n))
  set B := ‖μ‖ ^ n / Real.sqrt (ω (k * 2 ^ n))
  have hA2 : A ^ 2 = ‖quotCoeff ω hω f (k * 2 ^ n)‖ ^ 2 / ω (k * 2 ^ n) := by
    rw [div_pow, Real.sq_sqrt hωpos.le]
  have hB2 : B ^ 2 = ‖μ‖ ^ (2 * n) / ω (k * 2 ^ n) := by
    rw [div_pow, Real.sq_sqrt hωpos.le, ← pow_mul, mul_comm n 2]
  have hAB : A * B = ‖quotCoeff ω hω f (k * 2 ^ n)‖ / ω (k * 2 ^ n) * ‖μ‖ ^ n := by
    simp only [A, B]; rw [div_mul_div_comm, Real.mul_self_sqrt hωpos.le]; ring
  nlinarith [sq_nonneg (A - B)]

private lemma dense_span_neklyudovVec_of_radius {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n) {R : ℝ} (hR : 0 < R)
    (hmemR : ∀ (m : ℕ) (μ : ℂ), ‖μ‖ < R →
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
        Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n)))
    {s : Set ℂ} (hs_sub : s ⊆ Metric.ball (0 : ℂ) R)
    (hs_acc : ∃ z₀ ∈ Metric.ball (0 : ℂ) R, z₀ ∈ closure (s \ {z₀})) :
    Dense (Submodule.span ℂ
      {v : WeightedBergmanQuotient ω hω |
        ∃ (m : ℕ) (μ : ℂ) (hμ : μ ∈ s),
          v = neklyudovVec ω hω m μ (hmemR m μ (mem_ball_zero_iff.mp (hs_sub hμ)))} :
      Set (WeightedBergmanQuotient ω hω)) := by
  let S : Submodule ℂ (WeightedBergmanQuotient ω hω) := Submodule.span ℂ
    {v : WeightedBergmanQuotient ω hω |
      ∃ (m : ℕ) (μ : ℂ) (hμ : μ ∈ s),
        v = neklyudovVec ω hω m μ (hmemR m μ (mem_ball_zero_iff.mp (hs_sub hμ)))}
  have htop : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro f hf
    have horth : ∀ (m : ℕ) (μ : ℂ) (hμ : μ ∈ s),
        inner ℂ (neklyudovVec ω hω m μ (hmemR m μ (mem_ball_zero_iff.mp (hs_sub hμ)))) f = 0 :=
      fun m μ hμ ↦ S.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨m, μ, hμ, rfl⟩) hf
    let s' : Set ℂ := star '' s
    have hs'_acc : ∃ w₀ ∈ Metric.ball (0 : ℂ) R, w₀ ∈ closure (s' \ {w₀}) := by
      rcases hs_acc with ⟨z₀, hz₀, hacc⟩
      refine ⟨star z₀, by simpa [mem_ball_zero_iff] using hz₀, ?_⟩
      refine closure_mono ?_ (image_closure_subset_closure_image continuous_star ⟨z₀, hacc, rfl⟩)
      rintro _ ⟨z, ⟨hzs, hzne⟩, rfl⟩; exact ⟨⟨z, hzs, rfl⟩, fun h ↦ hzne (star_injective h)⟩
    have hpow2 : ∀ n : ℕ, quotCoeff ω hω f (2 ^ (n + 2)) = 0 := by
      have hcoeff0 := coeff_eq_zero_of_powerSeries_eqOn_zero hR
        (a := fun n ↦ quotCoeff ω hω f (2 ^ (n + 2)) / (ω (2 ^ (n + 2)) : ℂ))
        (fun z hz ↦ (summable_neklyudov_inner_series hω f (k := 4) (by norm_num)
          (hmemR 0 z hz).2).congr fun n ↦ by rw [show 4 * 2 ^ n = 2 ^ (n + 2) by ring])
        hs'_acc fun w ⟨μ, hμ, hμw⟩ ↦ by
          rw [← hμw]; have h := horth 0 μ hμ; rw [quot_inner_neklyudovVec, ite_eq_left rfl] at h
          exact h
      intro n; exact (div_eq_zero_iff.mp (hcoeff0 n)).resolve_right (by exact_mod_cast (hω _).ne')
    have hrel : ∀ m ≥ 1, ∀ n : ℕ,
        quotCoeff ω hω f ((6 * m + 4) * 2 ^ n) / (ω ((6 * m + 4) * 2 ^ n) : ℂ) =
          quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ) := by
      intro m hm
      have hcoeffm := coeff_eq_zero_of_powerSeries_eqOn_zero hR
        (a := fun n ↦ quotCoeff ω hω f ((6 * m + 4) * 2 ^ n) / (ω ((6 * m + 4) * 2 ^ n) : ℂ) -
          quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ))
        (fun z hz ↦ by
          rcases hmemR m z hz with ⟨h2, h6⟩
          exact ((summable_neklyudov_inner_series hω f (k := 6 * m + 4) (by omega) h6).add
            (summable_neklyudov_inner_series hω f (k := 2 * m + 1) (by omega) h2)).of_nonneg_of_le
            (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) fun n ↦
              (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
                (pow_nonneg (norm_nonneg _) _)).trans_eq (add_mul _ _ _))
        hs'_acc fun w ⟨μ, hμ, hμw⟩ ↦ by
          rw [← hμw]; have h := horth m μ hμ
          rw [quot_inner_neklyudovVec, ite_eq_right (by omega)] at h; exact h
      intro n; exact sub_eq_zero.mp (hcoeffm n)
    exact quot_ext_coeff ω hω fun k hk ↦ by
      rw [quotCoeff_zero]; exact claim_coeff_eq_zero hω hlow f hrel hpow2 k hk
  rw [dense_iff_closure_eq]
  exact congrArg (fun M : Submodule ℂ (WeightedBergmanQuotient ω hω) ↦
    (M : Set (WeightedBergmanQuotient ω hω))) htop

/-- If `ω` is bounded below by a positive constant, then the Neklyudov eigenvectors
`{h_m(μ, ·) | m ≥ 0, ‖μ‖ < 1}` span a dense subspace of `WeightedBergmanQuotient ω hω`. -/
theorem theorem_densityeigenvectors {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n) :
    Dense (Submodule.span ℂ
      {v : WeightedBergmanQuotient ω hω |
        ∃ (m : ℕ) (μ : ℂ) (hμ : ‖μ‖ < 1),
          v = neklyudovVec ω hω m μ (neklyudovMem_of_bddBelow hω hlow m hμ)} :
      Set (WeightedBergmanQuotient ω hω)) := by
  have hacc : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨(δ : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hδ0.le]
      exact (min_le_right _ _).trans_lt (by norm_num)
    · rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact hδ0.ne'
    · rw [dist_zero_left, Complex.norm_of_nonneg hδ0.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have h := dense_span_neklyudovVec_of_radius hω hlow zero_lt_one
    (fun m μ hμ ↦ neklyudovMem_of_bddBelow hω hlow m hμ) subset_rfl
    ⟨0, mem_ball_self zero_lt_one, hacc⟩
  refine h.mono (Submodule.span_mono ?_)
  rintro _ ⟨m, μ, hμ, rfl⟩; exact ⟨m, μ, mem_ball_zero_iff.mp hμ, rfl⟩

/-- The Neklyudov eigenvectors with `‖μ‖ < 1` span a dense subspace of the Bergman quotient. -/
theorem theorem_densityeigenvectors_bergman :
    Dense (Submodule.span ℂ
      {v : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos |
        ∃ (m : ℕ) (μ : ℂ) (hμ : ‖μ‖ < 1),
          v = neklyudovVec bergmanWeight bergmanWeight_pos m μ
            (neklyudovMem_of_bddBelow bergmanWeight_pos
              ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩ m hμ)} :
      Set (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos)) :=
  theorem_densityeigenvectors bergmanWeight_pos ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩

/-- Density of Neklyudov eigenvectors with `1 < ‖μ‖ < √ρ` when `ρ^n / ω(k·2^n)` is bounded. -/
theorem dense_span_neklyudovVec_annulus {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n) {ρ : ℝ} (hρ : 1 < ρ)
    (hbdd : ∀ k ≥ 3, BddAbove (Set.range fun n : ℕ ↦ ρ ^ n / ω (k * 2 ^ n))) :
    Dense (Submodule.span ℂ
      {v : WeightedBergmanQuotient ω hω |
        ∃ (m : ℕ) (μ : ℂ) (_ : 1 < ‖μ‖) (hμ2 : ‖μ‖ < Real.sqrt ρ),
          v = neklyudovVec ω hω m μ
            (neklyudovMem_of_bddAbove_pow_div hω hρ hbdd m hμ2)} :
      Set (WeightedBergmanQuotient ω hω)) := by
  have hsqrt_gt : 1 < Real.sqrt ρ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hρ
  have hR : 0 < Real.sqrt ρ := by linarith
  let A : Set ℂ := {μ : ℂ | 1 < ‖μ‖ ∧ ‖μ‖ < Real.sqrt ρ}
  let r₀ : ℝ := (1 + Real.sqrt ρ) / 2
  have hr₀1 : 1 < r₀ := by change 1 < (1 + Real.sqrt ρ) / 2; linarith
  have hr₀2 : r₀ < Real.sqrt ρ := by change (1 + Real.sqrt ρ) / 2 < Real.sqrt ρ; linarith
  have hacc : (r₀ : ℂ) ∈ closure (A \ {(r₀ : ℂ)}) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) ((Real.sqrt ρ - r₀) / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos (by linarith))
    refine ⟨((r₀ + δ : ℝ) : ℂ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Complex.norm_of_nonneg (by linarith)]; linarith
    · rw [Complex.norm_of_nonneg (by linarith)]
      have : δ ≤ (Real.sqrt ρ - r₀) / 2 := min_le_right _ _; linarith
    · rw [Set.mem_singleton_iff, Complex.ofReal_inj]; linarith
    · rw [dist_eq_norm, ← Complex.ofReal_sub, show r₀ - (r₀ + δ) = -δ by ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have h := dense_span_neklyudovVec_of_radius hω hlow hR
    (fun m μ hμ ↦ neklyudovMem_of_bddAbove_pow_div hω hρ hbdd m hμ)
    (s := A) (fun μ hμ ↦ mem_ball_zero_iff.mpr hμ.2)
    ⟨(r₀ : ℂ), by rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by linarith)]; exact hr₀2, hacc⟩
  refine h.mono (Submodule.span_mono ?_)
  rintro _ ⟨m, μ, hμ, rfl⟩; exact ⟨m, μ, hμ.1, hμ.2, rfl⟩

end DensityEigenvectors

/-! ### Section 4: Adjoint Formula and Empty Point Spectrum of $\mathcal{T}^*$ -/

section AdjointSpectrum

/-- Explicit coefficient formula for the Hilbert-space adjoint `(collatzOp ω hω hbdd).adjoint`. -/
theorem quotCoeff_adjoint_collatzOp {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (f : WeightedBergmanQuotient ω hω) :
    quotCoeff ω hω ((ContinuousLinearMap.adjoint (collatzOp ω hω hbdd)) f) 3 =
        ((ω 3 : ℂ) / (ω 5 : ℂ)) * quotCoeff ω hω f 5 ∧
      quotCoeff ω hω ((ContinuousLinearMap.adjoint (collatzOp ω hω hbdd)) f) 4 = 0 ∧
      ∀ k ≥ 5, quotCoeff ω hω ((ContinuousLinearMap.adjoint (collatzOp ω hω hbdd)) f) k =
        ((ω k : ℂ) / (ω (collatz k) : ℂ)) * quotCoeff ω hω f (collatz k) := by
  have hgen : ∀ k ≥ 3,
      quotCoeff ω hω ((ContinuousLinearMap.adjoint (collatzOp ω hω hbdd)) f) k =
        if 3 ≤ collatz k then
          ((ω k : ℂ) / (ω (collatz k) : ℂ)) * quotCoeff ω hω f (collatz k)
        else 0 := fun k hk ↦ by
    have hin := ContinuousLinearMap.adjoint_inner_right (collatzOp ω hω hbdd)
      (quotMonomial ω hω k) f
    rw [inner_quotMonomial_left, collatzOp_quotMonomial hω hbdd hk] at hin
    have hωk : (ω k : ℂ) ≠ 0 := by exact_mod_cast (hω k).ne'
    split_ifs with hck
    · rw [ite_eq_left hck, inner_quotMonomial_left] at hin
      have hmul := congrArg (fun z : ℂ ↦ (ω k : ℂ) * z) hin
      rw [mul_div_cancel₀ _ hωk] at hmul; rw [hmul]; ring
    · rw [ite_eq_right hck, inner_zero_left] at hin
      exact (div_eq_zero_iff.mp hin).resolve_right hωk
  refine ⟨?_, ?_, fun k hk ↦ ?_⟩
  · simpa [collatz_three] using hgen 3 le_rfl
  · simpa [collatz_four] using hgen 4 (by norm_num)
  · have hck : 3 ≤ collatz k := (three_le_collatz_iff (by omega)).mpr (Or.inr hk)
    simpa [hck] using hgen k (by omega)

/-- Constructs an orbit-sequence triple `(m, p, j)` for the adjoint eigenvalue relations. -/
theorem lemma_sequences2 {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) {μ : ℂ}
    (f : WeightedBergmanQuotient ω hω)
    (hrel : ∀ m ≥ 1, ∀ n : ℕ,
      μ⁻¹ * quotCoeff ω hω f ((3 * m + 2) * 2 ^ n) / (ω ((3 * m + 2) * 2 ^ n) : ℂ) =
        quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ))
    (hpow2 : ∀ n : ℕ, quotCoeff ω hω f (2 ^ (n + 2)) = 0)
    {k : ℕ} (hk3 : 3 ≤ k) (hk2 : ∀ i : ℕ, k ≠ 2 ^ (i + 2)) :
    ∃ (m p j : ℕ → ℕ),
      (∀ n ≥ 1, quotCoeff ω hω f k =
        (μ⁻¹ ^ n * (ω ((2 * m 1 + 1) * 2 ^ p 1) : ℂ) /
          (ω ((3 * m n + 2) * 2 ^ p n) : ℂ)) *
          quotCoeff ω hω f ((3 * m n + 2) * 2 ^ p n)) ∧
      (∀ n ≥ 1, 1 ≤ m n) ∧
      (∀ n ≥ 1, 3 * m n + 2 = collatz^[j n] k) ∧
      (∀ n ≥ 1, j (n + 1) > j n ↔ ∀ i : ℕ, 3 * m n + 2 ≠ 2 ^ (i + 2)) ∧
      ((StrictMonoOn j {n | 1 ≤ n} ∧
          StrictMonoOn (fun n ↦ (3 * m n + 2) * 2 ^ p n) {n | 1 ≤ n}) ∨
        (∃ N ≥ 1, ∀ n ≥ N, j n = j N ∧
          (3 * m n + 2) * 2 ^ p n = (3 * m N + 2) * 2 ^ p N)) := by
  let t := seqTripleTwo k hk3 hk2
  refine ⟨fun n ↦ (t n).1, fun n ↦ (t n).2.1, fun n ↦ (t n).2.2, ?_,
    fun _ hn ↦ seqTripleTwo_m_pos hk3 hk2 hn, fun _ hn ↦ seqTripleTwo_iterate hk3 hk2 hn,
    fun _ hn ↦ seqTripleTwo_j_gt_iff hk3 hk2 hn, seqTripleTwo_dichotomy hk3 hk2⟩
  intro n hn; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; induction r with
  | zero =>
    have hinit := (seqTripleTwo_init hk3 hk2).1
    have heq := hrel (t 1).1 (seqTripleTwo_m_pos hk3 hk2 (n := 1) le_rfl) (t 1).2.1
    have hω1 : (ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) ≠ 0 := by exact_mod_cast (hω _).ne'
    change quotCoeff ω hω f k = _; conv_lhs => rw [hinit]
    have hmul := congrArg (fun z : ℂ ↦ (ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) * z) heq.symm
    rw [mul_div_cancel₀ _ hω1] at hmul; rw [hmul, pow_one]; ring
  | succ r ih =>
    by_cases hpow : ∃ i : ℕ, 3 * (t (r + 1)).1 + 2 = 2 ^ (i + 2)
    · rcases hpow with ⟨i, hi⟩
      rcases seqTripleTwo_step_powTwo hk3 hk2 (n := r + 1) (by omega) ⟨i, hi⟩ with ⟨h1, h2, _⟩
      have hpow_eq : (3 * (t (r + 1)).1 + 2) * 2 ^ (t (r + 1)).2.1 =
          2 ^ (i + (t (r + 1)).2.1 + 2) := by rw [hi, ← pow_add]; ring_nf
      change quotCoeff ω hω f k = (μ⁻¹ ^ (r + 1 + 1) * (ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) /
          (ω ((3 * (t (r + 1 + 1)).1 + 2) * 2 ^ (t (r + 1 + 1)).2.1) : ℂ)) *
          quotCoeff ω hω f ((3 * (t (r + 1 + 1)).1 + 2) * 2 ^ (t (r + 1 + 1)).2.1)
      rw [h1, h2, hpow_eq, hpow2, mul_zero, ih, hpow_eq, hpow2, mul_zero]
    · push Not at hpow
      have htr := (seqTripleTwo_step_not_powTwo hk3 hk2 (n := r + 1) (by omega) hpow).1
      have heq := hrel (t (r + 1 + 1)).1 (seqTripleTwo_m_pos hk3 hk2 (n := r + 1 + 1) (by omega))
        (t (r + 1 + 1)).2.1
      change quotCoeff ω hω f k = (μ⁻¹ ^ (r + 1 + 1) * (ω ((2 * (t 1).1 + 1) * 2 ^ (t 1).2.1) : ℂ) /
          (ω ((3 * (t (r + 1 + 1)).1 + 2) * 2 ^ (t (r + 1 + 1)).2.1) : ℂ)) *
          quotCoeff ω hω f ((3 * (t (r + 1 + 1)).1 + 2) * 2 ^ (t (r + 1 + 1)).2.1)
      rw [ih, htr, div_mul_eq_mul_div, mul_div_assoc, ← heq, pow_succ]; ring

/-- If `ω` is bounded below by a positive constant, then the Hilbert-space adjoint of
`collatzOp ω hω hbdd` has no eigenvalues. -/
theorem theorem_noeigenvalues {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n) :
    ∀ μ : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.adjoint (collatzOp ω hω hbdd)).toLinearMap μ := by
  intro μ hμ; obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hf_mem
  have heig : (ContinuousLinearMap.adjoint (collatzOp ω hω hbdd)) f = μ • f := hf_mem
  obtain ⟨h3, h4, hge5⟩ := quotCoeff_adjoint_collatzOp hω hbdd f
  have hcoeff_eq : ∀ k : ℕ,
      quotCoeff ω hω ((ContinuousLinearMap.adjoint (collatzOp ω hω hbdd)) f) k =
        μ * quotCoeff ω hω f k := fun k ↦ by rw [heig, quotCoeff_smul]
  have heven : ∀ m ≥ 3, ((ω (2 * m) : ℂ) / (ω m : ℂ)) * quotCoeff ω hω f m =
      μ * quotCoeff ω hω f (2 * m) := fun m hm ↦ by
    have h := hge5 (2 * m) (by omega); rw [collatz_two_mul, hcoeff_eq (2 * m)] at h; exact h.symm
  have hodd : ∀ m ≥ 1, ((ω (2 * m + 1) : ℂ) / (ω (3 * m + 2) : ℂ)) *
      quotCoeff ω hω f (3 * m + 2) = μ * quotCoeff ω hω f (2 * m + 1) := fun m hm ↦ by
    rcases m with _ | m'; · omega
    rcases m' with _ | m''
    · rw [hcoeff_eq 3] at h3; simpa using h3.symm
    · have h := hge5 (2 * (m'' + 2) + 1) (by omega)
      rw [collatz_two_mul_add_one, hcoeff_eq] at h; exact h.symm
  have h4eq : μ * quotCoeff ω hω f 4 = 0 := by rw [← hcoeff_eq 4, h4]
  by_cases hμ0 : μ = 0
  · subst hμ0; refine hf_ne (quot_ext_coeff ω hω fun m hm ↦ ?_); rw [quotCoeff_zero]
    have h := heven m hm; rw [zero_mul, mul_eq_zero] at h
    exact h.resolve_left (div_ne_zero (by exact_mod_cast (hω _).ne') (by exact_mod_cast (hω _).ne'))
  have hscale : ∀ m ≥ 3, ∀ n : ℕ, quotCoeff ω hω f (m * 2 ^ n) =
      μ⁻¹ ^ n * ((ω (m * 2 ^ n) : ℂ) / (ω m : ℂ)) * quotCoeff ω hω f m := fun m hm n ↦ by
    induction n with
    | zero => simp [div_self (show (ω m : ℂ) ≠ 0 by exact_mod_cast (hω m).ne')]
    | succ n ih =>
      have hm2 : 3 ≤ m * 2 ^ n := by have := Nat.one_le_two_pow (n := n); nlinarith
      have h := heven (m * 2 ^ n) hm2
      rw [show 2 * (m * 2 ^ n) = m * 2 ^ (n + 1) by ring] at h
      have hmul := congrArg (fun z : ℂ ↦ μ⁻¹ * z) h.symm
      rw [inv_mul_cancel_left₀ hμ0] at hmul
      have hωn : (ω (m * 2 ^ n) : ℂ) ≠ 0 := by exact_mod_cast (hω _).ne'
      rw [hmul, ih, pow_succ]
      calc μ⁻¹ * ((ω (m * 2 ^ (n + 1)) : ℂ) / (ω (m * 2 ^ n) : ℂ) *
            (μ⁻¹ ^ n * ((ω (m * 2 ^ n) : ℂ) / (ω m : ℂ)) * quotCoeff ω hω f m))
          = (μ⁻¹ ^ n * μ⁻¹) * ((ω (m * 2 ^ (n + 1)) : ℂ) / (ω m : ℂ)) *
              ((ω (m * 2 ^ n) : ℂ) / (ω (m * 2 ^ n) : ℂ)) * quotCoeff ω hω f m := by ring
        _ = (μ⁻¹ ^ n * μ⁻¹) * ((ω (m * 2 ^ (n + 1)) : ℂ) / (ω m : ℂ)) * quotCoeff ω hω f m := by
            rw [div_self hωn, mul_one]
  have hpow2 : ∀ n : ℕ, quotCoeff ω hω f (2 ^ (n + 2)) = 0 := fun n ↦ by
    have hc4 : quotCoeff ω hω f 4 = 0 := (mul_eq_zero.mp h4eq).resolve_left hμ0
    rw [show 2 ^ (n + 2) = 4 * 2 ^ n by ring, hscale 4 (by norm_num) n, hc4, mul_zero]
  have hrel : ∀ m ≥ 1, ∀ n : ℕ,
      μ⁻¹ * quotCoeff ω hω f ((3 * m + 2) * 2 ^ n) / (ω ((3 * m + 2) * 2 ^ n) : ℂ) =
        quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ) := fun m hm n ↦ by
    rw [hscale (3 * m + 2) (by omega) n, hscale (2 * m + 1) (by omega) n]
    have ho := hodd m hm
    have hω1 : (ω ((3 * m + 2) * 2 ^ n) : ℂ) ≠ 0 := by exact_mod_cast (hω _).ne'
    have hω2 : (ω ((2 * m + 1) * 2 ^ n) : ℂ) ≠ 0 := by exact_mod_cast (hω _).ne'
    have hω3 : (ω (3 * m + 2) : ℂ) ≠ 0 := by exact_mod_cast (hω _).ne'
    have hω4 : (ω (2 * m + 1) : ℂ) ≠ 0 := by exact_mod_cast (hω _).ne'
    field_simp [hω1, hω2, hω3, hω4, hμ0] at ho ⊢; linear_combination ho
  rcases hlow with ⟨c, hc, hle⟩
  refine hf_ne (quot_ext_coeff ω hω fun k hk3 ↦ ?_); rw [quotCoeff_zero]
  by_cases hk2 : ∃ i : ℕ, k = 2 ^ (i + 2)
  · rcases hk2 with ⟨i, rfl⟩; exact hpow2 i
  · push Not at hk2
    by_cases hnorm_le : ‖μ‖ ≤ 1
    · refine coeff_eq_zero_of_lower_bound_subseq hω f
        (strictMono_mul_two_pow (by omega : 1 ≤ k)).injective
        (div_pos hc (sq_pos_of_pos (hω k))) fun n ↦ ?_
      rw [hscale k hk3 n]; simp only [norm_mul, norm_pow, norm_inv, norm_div,
        Complex.norm_of_nonneg (hω _).le, mul_pow, div_pow]
      have hinv_ge : (1 : ℝ) ≤ (‖μ‖⁻¹ ^ n) ^ 2 :=
        one_le_pow₀ (one_le_pow₀ ((one_le_inv₀ (norm_pos_iff.mpr hμ0)).mpr hnorm_le))
      have hωk := hω k; have hωn := hω (k * 2 ^ n)
      have hrw : (‖μ‖⁻¹ ^ n) ^ 2 * (ω (k * 2 ^ n) ^ 2 / ω k ^ 2) *
          ‖quotCoeff ω hω f k‖ ^ 2 / ω (k * 2 ^ n) =
          (‖μ‖⁻¹ ^ n) ^ 2 * (ω (k * 2 ^ n) / ω k ^ 2) * ‖quotCoeff ω hω f k‖ ^ 2 := by
        field_simp [hωk.ne', hωn.ne']
      rw [hrw]; exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (hle _)
        (sq_nonneg _)).trans (le_mul_of_one_le_left (div_nonneg hωn.le (sq_nonneg _)) hinv_ge))
        (sq_nonneg _)
    · have hnorm_gt : 1 < ‖μ‖ := lt_of_not_ge hnorm_le
      rcases lemma_sequences2 hω f hrel hpow2 hk3 hk2 with
        ⟨m, p, j, hcoeff, hmpos, hiter, hgt, hdich⟩
      refine coeff_eq_zero_of_seq_dichotomy hω ⟨c, hc, hle⟩ f (m := m) (p := p) (j := j)
        (β := fun n ↦ μ⁻¹ ^ n) (γ := fun n ↦ (3 * m n + 2) * 2 ^ p n)
        hcoeff hmpos hiter hgt hdich (fun N _ i hi ↦ ?_) (fun r ↦ ?_) (fun r ↦ ?_)
      · rw [show (3 * m N + 2) * 2 ^ p N = 2 ^ (i + p N + 2) by rw [hi, ← pow_add]; ring_nf,
          hpow2]
      · simp only [norm_pow, norm_inv]; exact pow_pos (inv_pos.mpr (norm_pos_iff.mpr hμ0)) _
      · simp only [norm_pow, norm_inv]
        exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _))
          ((inv_le_one₀ (by linarith)).mpr hnorm_gt.le)

/-- The Hilbert-space adjoint of `bergmanCollatzOp` has no eigenvalues. -/
theorem theorem_noeigenvalues_bergman :
    ∀ μ : ℂ, ¬ Module.End.HasEigenvalue
      (ContinuousLinearMap.adjoint bergmanCollatzOp).toLinearMap μ := by
  rw [bergmanCollatzOp_def]
  exact theorem_noeigenvalues bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight
    ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩

end AdjointSpectrum

/-! ### Section 5: Bergman Iterate Norms and Spectral Inclusion -/

section BergmanSpectral

/-- For every `n ≥ 1`, `‖bergmanCollatzOp ^ n‖ ^ 2` equals the maximum over `0 ≤ r < 3 ^ n` of
`∑ P ∈ collatzPreimagePolys n n r, (P.coeff 1 : ℝ) / 3 ^ n`. -/
theorem prop_bergman_norm_pow_sq_eq_max_polys {n : ℕ} (hn : 1 ≤ n) :
    ‖bergmanCollatzOp ^ n‖ ^ 2 =
      (Finset.range (3 ^ n)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
        (fun r ↦ ∑ P ∈ collatzPreimagePolys n n r, (P.coeff 1 : ℝ) / (3 ^ n : ℝ)) := by
  rw [bergmanCollatzOp_def,
    prop_norm_pow_sq bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight n,
    ← sSup_collatzPreimage_bergman_eq_max_polys hn]
  refine congrArg iSup (funext fun ⟨k, _⟩ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [bergmanWeight_def, div_div_div_cancel_right₀ Real.pi_pos.ne']

/-- Point-spectrum containment of `‖μ‖ < √2` and spectral bounds `‖μ‖ ≤ √(8 / 3)`, `‖μ‖ ≤ 8 / 3`. -/
theorem bergmanCollatzOp_pointSpectrum_and_spectrum :
    (∀ μ : ℂ, ‖μ‖ < Real.sqrt 2 → Module.End.HasEigenvalue bergmanCollatzOp.toLinearMap μ) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue bergmanCollatzOp.toLinearMap μ →
        μ ∈ spectrum ℂ bergmanCollatzOp) ∧
      (∀ μ : ℂ, μ ∈ spectrum ℂ bergmanCollatzOp → ‖μ‖ ≤ Real.sqrt (8 / 3)) ∧
      (∀ μ : ℂ, μ ∈ spectrum ℂ bergmanCollatzOp → ‖μ‖ ≤ 8 / 3) := by
  have hnorm : ‖bergmanCollatzOp‖ = Real.sqrt (8 / 3) := by
    rw [← norm_bergmanCollatzOp_sq, Real.sqrt_sq (norm_nonneg _)]
  have hspec_bound : ∀ μ : ℂ, μ ∈ spectrum ℂ bergmanCollatzOp → ‖μ‖ ≤ Real.sqrt (8 / 3) := by
    intro μ hμ
    have hle := mem_closedBall_zero_iff.mp (spectrum.subset_closedBall_norm_mul bergmanCollatzOp hμ)
    have h1 : ‖(1 : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos →L[ℂ]
        WeightedBergmanQuotient bergmanWeight bergmanWeight_pos)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    calc ‖μ‖ ≤ ‖bergmanCollatzOp‖ * ‖(1 :
            WeightedBergmanQuotient bergmanWeight bergmanWeight_pos →L[ℂ]
              WeightedBergmanQuotient bergmanWeight bergmanWeight_pos)‖ := hle
      _ ≤ ‖bergmanCollatzOp‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = Real.sqrt (8 / 3) := by rw [mul_one, hnorm]
  refine ⟨?_, ?_, hspec_bound, fun μ hμ ↦ ?_⟩
  · intro μ hμ; have hmem := neklyudovMem_bergmanWeight 0 hμ
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, neklyudovVec_ne_zero bergmanWeight_pos 0 μ hmem⟩
    rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, bergmanCollatzOp_def]
    exact collatzOp_neklyudovVec bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight 0 μ hmem
  · intro μ hμ hunit; obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem; rcases hunit with ⟨u, hu⟩
    have h0 : (algebraMap ℂ _ μ - bergmanCollatzOp) v = 0 := by
      change μ • v - bergmanCollatzOp v = 0
      rw [show bergmanCollatzOp v = μ • v from hv_mem, sub_self]
    have h1 : (u.inv * u.val) v = v := by simp
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hu, h0, map_zero] at h1
    exact hv_ne h1.symm
  · refine (hspec_bound μ hμ).trans ?_
    have hsq : (Real.sqrt (8 / 3)) ^ 2 ≤ (8 / 3 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp hsq

end BergmanSpectral

end Papers.arxiv_2303_03203
