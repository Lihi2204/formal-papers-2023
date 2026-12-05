module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11648.RiemannSiegelOscillatoryBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Oscillatory Term Bounds for the Approximate Functional Equation

Paper-local oscillatory integral bounds for the near-resonant and non-resonant Fourier-sine and
cosine terms in the Hardy–Littlewood / Riemann–Siegel approximate functional equation, built on
`Papers.arxiv_2308_11648.RiemannSiegelOscillatoryBounds` using standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Complex Filter MeasureTheory Real Set Topology

/-! ### Phase Decomposition Identities -/

private lemma cpow_neg_eq_rpow_mul_exp {u : ℝ} (hu : 0 < u) (s : ℂ) :
    (u : ℂ) ^ (-s) = ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 u := by
  rw [oscPhase_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, Real.rpow_def_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; apply Complex.ext <;> simp; ring

private lemma exp_phase_mul_exp_I (t c u : ℝ) :
    oscPhase t 0 u * Complex.exp (((c * u : ℝ) : ℂ) * Complex.I) = oscPhase t c u := by
  simp only [oscPhase_apply]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma two_mul_cpow_neg_mul_cos {u : ℝ} (hu : 0 < u) (s : ℂ) (c : ℝ) :
    2 * ((u : ℂ) ^ (-s) * (Real.cos (c * u) : ℂ)) =
      ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u +
        ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im (-c) u := by
  rw [cpow_neg_eq_rpow_mul_exp hu s, Complex.ofReal_cos, Complex.cos,
    ← exp_phase_mul_exp_I s.im c u,
    ← show oscPhase s.im 0 u * Complex.exp (-(((c * u : ℝ) : ℂ)) * Complex.I) =
      oscPhase s.im (-c) u by simpa [neg_mul] using exp_phase_mul_exp_I s.im (-c) u]; ring

private lemma cpow_neg_sub_one_mul_sin {u : ℝ} (hu : 0 < u) (s : ℂ) (c : ℝ) :
    (u : ℂ) ^ (-s - 1) * (Real.sin (c * u) : ℂ) =
      (1 / (2 * Complex.I)) * (((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u -
        ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im (-c) u) := by
  have hpow : (u : ℂ) ^ (-s - 1) = ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im 0 u := by
    simpa [sub_eq_add_neg, add_comm, neg_add] using cpow_neg_eq_rpow_mul_exp hu (s + 1)
  have hsin : (Real.sin (c * u) : ℂ) = (1 / (2 * Complex.I)) *
      (Complex.exp (((c * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((c * u : ℝ) : ℂ)) * Complex.I)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [(by simp : (2 * Complex.I : ℂ) ≠ 0)]; ring_nf; simp [Complex.I_sq]
  rw [hpow, hsin, ← exp_phase_mul_exp_I s.im c u,
    ← show oscPhase s.im 0 u * Complex.exp (-(((c * u : ℝ) : ℂ)) * Complex.I) =
      oscPhase s.im (-c) u by simpa [neg_mul] using exp_phase_mul_exp_I s.im (-c) u]; ring

/-- Periodicity of `oscPhase` at integer multiples of $2\pi$. -/
theorem oscPhase_nat_mul_two_pi (m N : ℕ) (t : ℝ) :
    oscPhase t (2 * Real.pi * (m : ℝ)) N = oscPhase t 0 N ∧
      oscPhase t (-(2 * Real.pi * (m : ℝ))) N = oscPhase t 0 N := by
  have hint : ∀ k : ℤ,
      Complex.exp (Complex.I * (((k : ℝ) * (2 * Real.pi) - t * Real.log N : ℝ) : ℂ)) =
        oscPhase t 0 N := fun k ↦ by
    rw [oscPhase_apply,
      show Complex.I * (((k : ℝ) * (2 * Real.pi) - t * Real.log N : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) +
          Complex.I * ((0 * (N : ℝ) - t * Real.log N : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  exact ⟨by rw [oscPhase_apply]; convert hint ((m * N : ℕ) : ℤ) using 3; push_cast; ring,
    by rw [oscPhase_apply]; convert hint (-((m * N : ℕ) : ℤ)) using 3; push_cast; ring⟩

/-- Splits $2\int_a^b u^{-s}\cos(cu)\,du$ into positive and negative `oscPhase` integrals. -/
theorem two_mul_integral_cos_eq_add {s : ℂ} (hs1 : s.re < 1) {a b : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    2 * ∫ u in Ioc a b, (u : ℂ) ^ (-s) * (Real.cos (c * u) : ℂ) =
      (∫ u in Ioc a b, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioc a b, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im (-c) u := by
  have hr : IntegrableOn (fun u : ℝ ↦ u ^ (-s.re)) (Ioc a b) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b)
      (by linarith : -1 < -s.re)).1).mono_set fun _ hu ↦ ⟨ha.trans_lt hu.1, hu.2⟩
  rw [← integral_const_mul, ← integral_add
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ ha.trans_lt hu.1) hr s.im c)
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ ha.trans_lt hu.1) hr s.im (-c))]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
    two_mul_cpow_neg_mul_cos (ha.trans_lt hu.1) s c

/-- Splits $\int_B^\infty u^{-s-1}\sin(cu)\,du$ into positive and negative `oscPhase` integrals. -/
theorem integral_sin_Ioi_eq_sub {s : ℂ} (hs0 : 0 < s.re) {B : ℝ} (hB : 0 < B) (c : ℝ) :
    ∫ u in Ioi B, (u : ℂ) ^ (-s - 1) * (Real.sin (c * u) : ℂ) =
      (1 / (2 * Complex.I)) *
        ((∫ u in Ioi B, ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u) -
          ∫ u in Ioi B, ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im (-c) u) := by
  have hr := integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hB
  rw [← integral_sub
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hr s.im c)
    (integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hB.trans hu) hr s.im (-c)),
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
    cpow_neg_sub_one_mul_sin (hB.trans hu) s c

/-! ### Near-Resonant and Non-Resonant Integral Bounds -/

/-- Uniform bound for near-resonant lower cosine integrals with $m \le N$. -/
theorem norm_near_lower_term_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (hN23 : 23 ≤ N)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im) (hm : m ≤ N) :
    ‖2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ)‖ ≤
      102 * (N : ℝ) ^ (-s.re) := by
  have ⟨hN_r, hN_pos, hm_r, ht_pos⟩ :
      (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (m : ℝ) ≤ N ∧ 0 < s.im :=
    ⟨by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), Nat.cast_le.mpr hm,
      lt_of_lt_of_le (by positivity) him_lo⟩
  have hpiece : ∀ c : ℝ, |c| ≤ 2 * Real.pi * N →
      ‖∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤
        51 * (N : ℝ) ^ (-s.re) := fun c hc ↦ by
    have hsplit : ∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u =
        (∫ u in Ioc (0 : ℝ) ((N : ℝ) / 2), ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioc ((N : ℝ) / 2) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u := by
      have hint := integrableOn_ofReal_mul_oscPhase measurableSet_Ioc (fun _ hu ↦ hu.1)
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (N : ℝ))
          (by linarith : -1 < -s.re)).1 s.im c
      have hu := Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ (N : ℝ) / 2)
        (by linarith : (N : ℝ) / 2 ≤ N)
      rw [← setIntegral_union (s := Ioc (0 : ℝ) ((N : ℝ) / 2)) (t := Ioc ((N : ℝ) / 2) N)
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1)
        measurableSet_Ioc (hint.mono_set (hu ▸ subset_union_left))
        (hint.mono_set (hu ▸ subset_union_right)), hu]
    have hden_lb : ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) / 2), (N : ℝ) ^ 2 ≤ s.im - c * u := fun u hu ↦ by
      have hcu : c * u ≤ 2 * Real.pi * N * ((N : ℝ) / 2) := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hu.1]; exact mul_le_mul hc hu.2 hu.1 (by positivity))
      nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]
    have hlow : ‖∫ u in Ioc (0 : ℝ) ((N : ℝ) / 2),
          ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 3 * (N : ℝ) ^ (-s.re) := by
      obtain ⟨hint_h', hibp⟩ := ibp_rpow_exp_Ioc ((N : ℝ) / 2) s.re s.im c (by positivity)
        (by linarith) (by linarith) ht_pos fun u hu ↦
          (by positivity : (0 : ℝ) < (N : ℝ) ^ 2).trans_le (hden_lb u hu)
      rw [hibp]; refine (norm_sub_le _ _).trans ?_
      rw [norm_I_mul_ofReal_mul_oscPhase, norm_mul, Complex.norm_I, one_mul]
      have ht1 : ((N : ℝ) / 2) ^ (1 - s.re) / (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-s.re) :=
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by linarith : (N : ℝ) / 2 ≤ N) (by linarith)) (by positivity)).trans (by
            rw [rpow_one_sub hN_pos, show (N : ℝ) * (N : ℝ) ^ (-s.re) / (N : ℝ) ^ 2 =
              (1 / N) * (N : ℝ) ^ (-s.re) by field_simp [hN_pos.ne']]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _)
              ((div_le_one hN_pos).mpr (by linarith)))
      have hbd1 : |((N : ℝ) / 2) ^ (1 - s.re) / (s.im - c * ((N : ℝ) / 2))| ≤
          (N : ℝ) ^ (-s.re) := by
        rw [abs_of_nonneg (div_nonneg (by positivity)
          (by linarith [hden_lb ((N : ℝ) / 2) ⟨by positivity, le_rfl⟩, sq_pos_of_pos hN_pos]))]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (hden_lb _ ⟨by positivity, le_rfl⟩)).trans ht1
      have hbd2 := norm_ibp_rem_Ioc_le (by positivity : (0 : ℝ) < (N : ℝ) / 2)
        (by linarith : 0 < s.re) (by linarith) (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)
        hden_lb hint_h'
      have ht2 : |c| * ((N : ℝ) / 2) ^ (2 - s.re) / ((2 - s.re) * ((N : ℝ) ^ 2) ^ 2) ≤
          (N : ℝ) ^ (-s.re) := by
        have h2pow := Real.rpow_le_rpow (by positivity) (by linarith : (N : ℝ) / 2 ≤ N)
          (by linarith : 0 ≤ 2 - s.re)
        have ⟨hc8, h2s⟩ : |c| ≤ 8 * N ∧ (1 : ℝ) ≤ 2 - s.re :=
          ⟨hc.trans (by nlinarith [Real.pi_lt_four]), by linarith⟩
        refine (by gcongr : _ ≤ (8 * N) * (N : ℝ) ^ (2 - s.re) / (1 * ((N : ℝ) ^ 2) ^ 2)).trans ?_
        rw [rpow_two_sub hN_pos, show 8 * N * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-s.re)) /
          (1 * ((N : ℝ) ^ 2) ^ 2) = (8 / N) * (N : ℝ) ^ (-s.re) by field_simp [hN_pos.ne']]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _)
          ((div_le_one hN_pos).mpr (by linarith))
      linarith
    have hhi : ‖∫ u in Ioc ((N : ℝ) / 2) N,
          ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 48 * (N : ℝ) ^ (-s.re) := by
      rw [← intervalIntegral.integral_of_le (by linarith : (N : ℝ) / 2 ≤ N)]
      have hbd := norm_integral_rpow_exp_Icc_le ((N : ℝ) / 2) N s.re s.im c 1 (by positivity)
        (by linarith) (by linarith) ht_pos zero_lt_one
        ((le_div_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]))
      rw [Real.sqrt_one, div_one] at hbd
      have h2pow : ((N : ℝ) / 2) ^ (-s.re) ≤ 2 * (N : ℝ) ^ (-s.re) := by
        rw [Real.div_rpow hN_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith : s.re ≤ 1)).trans_eq (Real.rpow_one 2))
          (Real.rpow_nonneg hN_pos.le _)
      linarith
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  rw [two_mul_integral_cos_eq_add (by linarith) le_rfl]
  exact (norm_add_le _ _).trans (by
    linarith [hpiece (2 * Real.pi * m)
        (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_pos]),
      hpiece (-(2 * Real.pi * m))
        (by rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith [Real.pi_pos])])

/-- Uniform bound for near-resonant upper sine integrals with $m \ge N + 1$. -/
theorem norm_near_upper_term_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hN23 : 23 ≤ N)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im)
    (him_hi : s.im ≤ (5 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2)
    (hs_norm : ‖s‖ ≤ 20 * (N : ℝ) ^ 2) (hm : N + 1 ≤ m) :
    ‖(s / (Real.pi * (m : ℂ))) * ∫ u in Ioi (N : ℝ),
        (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)‖ ≤
      400 * (N : ℝ) ^ (-s.re) := by
  have ⟨hN_r, hN_pos, hm_ge, hm_pos, ht_pos⟩ :
      (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (N : ℝ) ≤ m ∧ (0 : ℝ) < m ∧ 0 < s.im :=
    ⟨by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), by exact_mod_cast (by omega : N ≤ m),
      Nat.cast_pos.mpr (by omega), lt_of_lt_of_le (by positivity) him_lo⟩
  have hpiece : ∀ c : ℝ, ((0 < c ∧ 2 * Real.pi * N ≤ c) ∨ c ≤ -(2 * Real.pi * N)) →
      ‖∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤
        50 * (N : ℝ) ^ (-s.re - 1) := fun c hc ↦ by
    have hsplit : ∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u =
        (∫ u in Ioc (N : ℝ) (2 * N), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioi (2 * (N : ℝ)), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u := by
      have hint := integrableOn_ofReal_mul_oscPhase measurableSet_Ioi (fun _ hu ↦ hN_pos.trans hu)
        (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN_pos) s.im c
      have hu := Ioc_union_Ioi_eq_Ioi (by linarith : (N : ℝ) ≤ 2 * N)
      rw [← setIntegral_union (s := Ioc (N : ℝ) (2 * N)) (t := Ioi (2 * (N : ℝ)))
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi
        (hint.mono_set (hu ▸ subset_union_left)) (hint.mono_set (hu ▸ subset_union_right)), hu]
    have hfin : ‖∫ u in Ioc (N : ℝ) (2 * N),
          ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 48 * (N : ℝ) ^ (-s.re - 1) := by
      rw [← intervalIntegral.integral_of_le (by linarith : (N : ℝ) ≤ 2 * N)]
      have hbd := norm_integral_rpow_exp_Icc_le N (2 * N) (s.re + 1) s.im c (1 / 4) hN_pos
        (by linarith) (by linarith) ht_pos (by norm_num)
        ((le_div_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]))
      rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show -(s.re + 1) = -s.re - 1 by ring] at hbd; linarith
    have hinf : ‖∫ u in Ioi (2 * (N : ℝ)),
          ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u‖ ≤ 2 * (N : ℝ) ^ (-s.re - 1) := by
      obtain ⟨_, hibp, hrem⟩ := ibp_rpow_exp_Ioi (2 * N) s.re s.im c (by positivity)
        (by linarith) ht_pos (hc.elim
          (fun ⟨hc0, _⟩ ↦ Or.inl ⟨hc0, by nlinarith [Real.pi_pos, sq_pos_of_pos hN_pos]⟩)
          (fun _ ↦ Or.inr (by nlinarith [Real.pi_pos])))
      have hden : (N : ℝ) ^ 2 ≤ |c * (2 * N) - s.im| := hc.elim (fun ⟨_, _⟩ ↦ by
          rw [abs_of_pos (by nlinarith [Real.pi_pos, sq_pos_of_pos hN_pos])]
          nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos]) (fun _ ↦ by
          rw [abs_of_neg (by nlinarith [Real.pi_pos, sq_pos_of_pos hN_pos])]
          nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos])
      have hpB : |(2 * (N : ℝ)) ^ (-s.re) / (c * (2 * N) - s.im)| ≤ (N : ℝ) ^ (-s.re - 1) := by
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        refine (div_le_div₀ (by positivity)
          (Real.rpow_le_rpow_of_nonpos hN_pos (by linarith) (by linarith))
          (by positivity) hden).trans ?_
        rw [show (N : ℝ) ^ (-s.re) / (N : ℝ) ^ 2 = (1 / N) * (N : ℝ) ^ (-s.re - 1) by
          rw [← rpow_neg_sub_one hN_pos]; field_simp [hN_pos.ne']]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _)
          ((div_le_one hN_pos).mpr (by linarith))
      rw [hibp]; refine (norm_add_le _ _).trans ?_
      rw [norm_I_mul_ofReal_mul_oscPhase, norm_mul, Complex.norm_I, one_mul]; linarith
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  rw [integral_sin_Ioi_eq_sub (by linarith) hN_pos, ← mul_assoc, norm_mul]
  have hpre : ‖(s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I))‖ ≤ 4 * N := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_natCast, norm_div, norm_one, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one, mul_one_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos, show (N : ℝ) ^ 2 ≤ N * m by nlinarith]
  have hdiff : ‖(∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) *
      oscPhase s.im (2 * Real.pi * m) u) - ∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) *
      oscPhase s.im (-(2 * Real.pi * m)) u‖ ≤ 100 * (N : ℝ) ^ (-s.re - 1) := (norm_sub_le _ _).trans
    (by linarith [hpiece (2 * Real.pi * m) (Or.inl ⟨by positivity, by nlinarith [Real.pi_pos]⟩),
      hpiece (-(2 * Real.pi * m)) (Or.inr (by nlinarith [Real.pi_pos]))])
  exact (mul_le_mul hpre hdiff (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← rpow_neg_sub_one hN_pos]; field_simp [hN_pos.ne']; ring)

/-- Boundary extraction bound for non-resonant lower cosine integrals ($1 \le m \le N - 7$). -/
theorem norm_nonres_lower_sub_boundary_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (hN23 : 23 ≤ N)
    (hδ : |(N : ℝ) - s.im / (2 * Real.pi * (N : ℝ))| ≤ 5)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im)
    (hm1 : 1 ≤ m) (hmN : m ≤ N - 7) :
    let α : ℝ := s.im / (2 * Real.pi * (N : ℝ))
    ‖-(2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ)) -
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)‖ ≤
      (2 / (N : ℝ) + 18 / ((N - m : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
  intro α
  have ⟨hN_r, hN_pos, hm_pos, ht_pos⟩ : (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (0 : ℝ) < m ∧ 0 < s.im :=
    ⟨by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr hm1,
      lt_of_lt_of_le (by positivity) him_lo⟩
  have ⟨hm_le, hNm_ge, hNm_eq⟩ :
      (m : ℝ) ≤ N ∧ (7 : ℝ) ≤ ((N - m : ℕ) : ℝ) ∧ ((N - m : ℕ) : ℝ) = (N : ℝ) - m :=
    ⟨by exact_mod_cast (by omega : m ≤ N), by exact_mod_cast (by omega : 7 ≤ N - m),
      Nat.cast_sub (by omega)⟩
  have hα_sub : (2 / 7 : ℝ) * ((N - m : ℕ) : ℝ) ≤ α - m := by linarith [(abs_le.mp hδ).2]
  have ht_eq : s.im = 2 * Real.pi * N * α := by dsimp [α]; field_simp [Real.pi_ne_zero, hN_pos.ne']
  let c : ℝ := 2 * Real.pi * m; have hc_pos : 0 < c := by dsimp [c]; positivity
  have hden_pos_N : (N : ℝ) * ((N - m : ℕ) : ℝ) ≤ s.im - c * N := by
    have h1 : (N : ℝ) * ((N - m : ℕ) : ℝ) ≤
        2 * Real.pi * N * ((2 / 7 : ℝ) * ((N - m : ℕ) : ℝ)) := by
      nlinarith [Real.pi_gt_three, mul_pos hN_pos (by linarith : 0 < ((N - m : ℕ) : ℝ))]
    exact h1.trans ((mul_le_mul_of_nonneg_left hα_sub (by positivity)).trans_eq
      (by dsimp [c]; rw [ht_eq]; ring))
  have hden_p : ∀ u ∈ Icc (0 : ℝ) N, 0 < s.im - c * u := fun u hu ↦ by
    linarith [mul_le_mul_of_nonneg_left hu.2 hc_pos.le,
      show (0 : ℝ) < N * ((N - m : ℕ) : ℝ) by positivity]
  have hden_m : ∀ u ∈ Icc (0 : ℝ) N, s.im ≤ s.im - (-c) * u := fun u hu ↦ by
    linarith [mul_nonneg hc_pos.le hu.1]
  obtain ⟨hint_m, hibp_m⟩ := ibp_rpow_exp_Ioc N s.re s.im (-c) hN_pos (by linarith) (by linarith)
    ht_pos fun u hu ↦ ht_pos.trans_le (hden_m u hu)
  obtain ⟨_, hibp_p⟩ := ibp_rpow_exp_Ioc N s.re s.im c hN_pos (by linarith) (by linarith)
    ht_pos hden_p
  set Bp : ℂ := Complex.I * (((N : ℝ) ^ (1 - s.re) / (s.im - c * N) : ℝ) : ℂ) * oscPhase s.im c N
  set Bm : ℂ := Complex.I * (((N : ℝ) ^ (1 - s.re) / (s.im - (-c) * N) : ℝ) : ℂ) *
    oscPhase s.im (-c) N
  set Rp : ℂ := ∫ u in Ioc (0 : ℝ) N, (((1 - s.re) * u ^ (-s.re) / (s.im - c * u) +
      c * u ^ (1 - s.re) / (s.im - c * u) ^ 2 : ℝ) : ℂ) * oscPhase s.im c u
  set Rm : ℂ := ∫ u in Ioc (0 : ℝ) N, (((1 - s.re) * u ^ (-s.re) / (s.im - (-c) * u) +
      (-c) * u ^ (1 - s.re) / (s.im - (-c) * u) ^ 2 : ℝ) : ℂ) * oscPhase s.im (-c) u
  have hbd_eq : -(Bp + Bm) =
      Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
    obtain ⟨hep, hem⟩ := oscPhase_nat_mul_two_pi m N s.im
    dsimp only [Bp, Bm]
    rw [show oscPhase s.im c N = oscPhase s.im 0 N from hep,
      show oscPhase s.im (-c) N = oscPhase s.im 0 N from hem,
      ← Complex.ofReal_natCast N, cpow_neg_eq_rpow_mul_exp hN_pos s]
    have hreal : -((N : ℝ) ^ (1 - s.re) / (s.im - c * N) +
        (N : ℝ) ^ (1 - s.re) / (s.im - (-c) * N)) =
        (N : ℝ) ^ (-s.re) * (α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2))) := by
      have hd3 : (m : ℝ) ^ 2 - α ^ 2 ≠ 0 := by
        rw [sq_sub_sq]; exact mul_ne_zero (by linarith) (by linarith)
      dsimp only [c]; rw [ht_eq, rpow_one_sub hN_pos,
        show 2 * Real.pi * N * α - 2 * Real.pi * m * N = 2 * Real.pi * N * (α - m) by ring,
        show 2 * Real.pi * N * α - -(2 * Real.pi * m) * N = 2 * Real.pi * N * (α + m) by ring]
      field_simp [(by linarith : α - m ≠ 0), (by linarith : α + m ≠ 0),
        hd3, Real.pi_ne_zero, hN_pos.ne']; ring
    have hc_eq := congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul] at hc_eq
    linear_combination hc_eq * (Complex.I * oscPhase s.im 0 N)
  rw [two_mul_integral_cos_eq_add (by linarith) le_rfl]
  change ‖-((∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im c u) +
        ∫ u in Ioc (0 : ℝ) N, ((u ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im (-c) u) - _‖ ≤ _
  rw [hibp_p, hibp_m, show -((Bp - Complex.I * Rp) + (Bm - Complex.I * Rm)) -
      Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) =
      Complex.I * Rp + Complex.I * Rm by linear_combination hbd_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
  have hrem_p : ‖Rp‖ ≤ (18 / ((N - m : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
    have h2 := norm_ibp_second_Ioc_pos N s.re s.im c hN_pos (by linarith) (by linarith) ht_pos
      hc_pos ((by positivity : 0 < N * ((N - m : ℕ) : ℝ)).trans_le hden_pos_N)
    dsimp only at h2; refine h2.trans ?_
    have hNm_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by linarith
    let V : ℝ := (N : ℝ) ^ (-s.re) / ((N - m : ℕ) : ℝ) ^ 2
    have ht1 : (1 - s.re) * (N : ℝ) ^ (1 - s.re) / (s.im - c * N) ^ 2 ≤ V := by
      refine (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : 1 - s.re ≤ 1) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 2)).trans ?_
      rw [show 1 * (N : ℝ) ^ (1 - s.re) / ((N : ℝ) * ((N - m : ℕ) : ℝ)) ^ 2 = (1 / N) * V by
        dsimp [V]; rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne', hNm_ne]]
      exact mul_le_of_le_one_left (by dsimp [V]; positivity) ((div_le_one hN_pos).mpr (by linarith))
    have ht2 : c * (N : ℝ) ^ (2 - s.re) / (s.im - c * N) ^ 3 ≤ 8 * V := by
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (by dsimp [c]; nlinarith [Real.pi_lt_four] : c ≤ 8 * N) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 3)).trans ?_
      rw [show 8 * N * (N : ℝ) ^ (2 - s.re) / ((N : ℝ) * ((N - m : ℕ) : ℝ)) ^ 3 =
          (1 / ((N - m : ℕ) : ℝ)) * (8 * V) by
        dsimp [V]; rw [rpow_two_sub hN_pos]; field_simp [hN_pos.ne', hNm_ne]]
      exact mul_le_of_le_one_left (by dsimp [V]; positivity)
        ((div_le_one (by linarith)).mpr (by linarith))
    rw [show 18 / ((N - m : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-s.re) = 18 * V by dsimp [V]; ring]; linarith
  have hrem_m : ‖Rm‖ ≤ (2 / (N : ℝ)) * (N : ℝ) ^ (-s.re) := by
    have h1 := norm_ibp_rem_Ioc_le hN_pos (by linarith : 0 < s.re) (by linarith) ht_pos hden_m
      hint_m
    have hi1 : (N : ℝ) ^ (1 - s.re) / s.im ≤ (N : ℝ) ^ (-s.re) / N :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [Real.pi_gt_three, sq_nonneg (N : ℝ)] : (N : ℝ) ^ 2 ≤ s.im)).trans_eq
        (by rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne'])
    have hi2 : |-c| * (N : ℝ) ^ (2 - s.re) / ((2 - s.re) * s.im ^ 2) ≤ (N : ℝ) ^ (-s.re) / N := by
      rw [abs_neg, abs_of_pos hc_pos]
      have hpi_t : Real.pi * (N : ℝ) ^ 2 ≤ s.im := by
        nlinarith [Real.pi_pos, sq_nonneg (N : ℝ)]
      have h2s : (1 : ℝ) ≤ 2 - s.re := by linarith
      have hc_le : c ≤ 2 * Real.pi * N := mul_le_mul_of_nonneg_left hm_le (by positivity)
      refine (by gcongr : _ ≤ (2 * Real.pi * N) * (N : ℝ) ^ (2 - s.re) /
        (1 * (Real.pi * (N : ℝ) ^ 2) ^ 2)).trans ?_
      rw [show 2 * Real.pi * N * (N : ℝ) ^ (2 - s.re) / (1 * (Real.pi * (N : ℝ) ^ 2) ^ 2) =
        (2 / Real.pi) * ((N : ℝ) ^ (-s.re) / N) by
          rw [rpow_two_sub hN_pos]; field_simp [Real.pi_ne_zero, hN_pos.ne']]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    refine h1.trans ?_
    rw [show 2 / (N : ℝ) * (N : ℝ) ^ (-s.re) = 2 * ((N : ℝ) ^ (-s.re) / N) by ring]; linarith
  exact (add_le_add hrem_p hrem_m).trans_eq (by ring)

/-- Boundary extraction bound for non-resonant upper sine integrals ($m \ge N + 7$). -/
theorem norm_nonres_upper_sub_boundary_le {s : ℂ} {m N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (hN23 : 23 ≤ N)
    (hδ : |(N : ℝ) - s.im / (2 * Real.pi * (N : ℝ))| ≤ 5)
    (him_lo : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im)
    (hs_norm : ‖s‖ ≤ 20 * (N : ℝ) ^ 2) (hmN : N + 7 ≤ m) :
    let α : ℝ := s.im / (2 * Real.pi * (N : ℝ))
    ‖(s / (Real.pi * (m : ℂ))) * (∫ u in Ioi (N : ℝ),
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)) -
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)‖ ≤
      ((N : ℝ) / (m : ℝ) ^ 2 + 73 / ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
  intro α
  have ⟨hN_r, hm_ge⟩ : (23 : ℝ) ≤ N ∧ (N : ℝ) + 7 ≤ m :=
    ⟨by exact_mod_cast hN23, by exact_mod_cast hmN⟩
  have ⟨hN_pos, hm_pos, ht_pos, hα_pos⟩ : (0 : ℝ) < N ∧ (0 : ℝ) < m ∧ 0 < s.im ∧ 0 < α :=
    ⟨by linarith, by linarith, lt_of_lt_of_le (by positivity) him_lo,
      by linarith [(abs_le.mp hδ).2]⟩
  have ⟨hmN_ge, hmN_eq⟩ : (7 : ℝ) ≤ ((m - N : ℕ) : ℝ) ∧ ((m - N : ℕ) : ℝ) = (m : ℝ) - N :=
    ⟨by exact_mod_cast (by omega : 7 ≤ m - N), Nat.cast_sub (by omega)⟩
  have hma_lb : (2 / 7 : ℝ) * ((m - N : ℕ) : ℝ) ≤ (m : ℝ) - α := by linarith [(abs_le.mp hδ).1]
  have ht_eq : s.im = 2 * Real.pi * N * α := by dsimp [α]; field_simp [Real.pi_ne_zero, hN_pos.ne']
  let c : ℝ := 2 * Real.pi * m; have hc_pos : 0 < c := by dsimp [c]; positivity
  have hden_pos_N : (N : ℝ) * ((m - N : ℕ) : ℝ) ≤ c * N - s.im := by
    have h1 : (N : ℝ) * ((m - N : ℕ) : ℝ) ≤
        2 * Real.pi * N * ((2 / 7 : ℝ) * ((m - N : ℕ) : ℝ)) := by
      nlinarith [Real.pi_gt_three, mul_pos hN_pos (by linarith : 0 < ((m - N : ℕ) : ℝ))]
    exact h1.trans ((mul_le_mul_of_nonneg_left hma_lb (by positivity)).trans_eq
      (by dsimp [c]; rw [ht_eq]; ring))
  obtain ⟨_, hibp_p, _⟩ := ibp_rpow_exp_Ioi N s.re s.im c hN_pos (by linarith) ht_pos
    (Or.inl ⟨hc_pos, by linarith [mul_pos hN_pos (by linarith : 0 < ((m - N : ℕ) : ℝ))]⟩)
  obtain ⟨_, hibp_m, hrem_m_bd⟩ := ibp_rpow_exp_Ioi N s.re s.im (-c) hN_pos (by linarith) ht_pos
    (Or.inr (by linarith))
  set Bp : ℂ := Complex.I * (((N : ℝ) ^ (-s.re) / (c * N - s.im) : ℝ) : ℂ) * oscPhase s.im c N
  set Bm : ℂ := Complex.I * (((N : ℝ) ^ (-s.re) / ((-c) * N - s.im) : ℝ) : ℂ) *
    oscPhase s.im (-c) N
  set Rp : ℂ := ∫ u in Ioi (N : ℝ), ((-s.re * u ^ (-s.re - 1) / (c * u - s.im) -
      c * u ^ (-s.re) / (c * u - s.im) ^ 2 : ℝ) : ℂ) * oscPhase s.im c u
  set Rm : ℂ := ∫ u in Ioi (N : ℝ), ((-s.re * u ^ (-s.re - 1) / ((-c) * u - s.im) -
      (-c) * u ^ (-s.re) / ((-c) * u - s.im) ^ 2 : ℝ) : ℂ) * oscPhase s.im (-c) u
  have hbd_eq : (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I)) * (Bp - Bm) =
      (s.re : ℂ) * (N : ℂ) ^ (-s) *
          ((1 / (2 * Real.pi ^ 2 * (N : ℝ) * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) +
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
    obtain ⟨hep, hem⟩ := oscPhase_nat_mul_two_pi m N s.im
    dsimp only [Bp, Bm]
    rw [show oscPhase s.im c N = oscPhase s.im 0 N from hep,
      show oscPhase s.im (-c) N = oscPhase s.im 0 N from hem,
      ← Complex.ofReal_natCast N, cpow_neg_eq_rpow_mul_exp hN_pos s]
    have hreal : (1 / c) * (1 / (c * N - s.im) - 1 / ((-c) * N - s.im)) =
        1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) := by
      have hm1 : (m : ℝ) - α ≠ 0 := by linarith
      have hd3 : (m : ℝ) ^ 2 - α ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero (by linarith) hm1
      dsimp only [c]; rw [ht_eq,
        show 2 * Real.pi * m * N - 2 * Real.pi * N * α = 2 * Real.pi * N * ((m : ℝ) - α) by ring,
        show -(2 * Real.pi * m) * N - 2 * Real.pi * N * α =
          2 * Real.pi * N * (-(m : ℝ) - α) by ring]
      field_simp [hm1, (by linarith : -(m : ℝ) - α ≠ 0), hd3, Real.pi_ne_zero, hN_pos.ne',
        hm_pos.ne']; ring
    have hs_split : s = (s.re : ℂ) + Complex.I * ((2 * Real.pi * N * α : ℝ) : ℂ) := by
      rw [← ht_eq]; apply Complex.ext <;> simp
    have h1 : (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I)) *
        (Complex.I * (((N : ℝ) ^ (-s.re) / (c * N - s.im) : ℝ) : ℂ) * oscPhase s.im 0 N -
         Complex.I * (((N : ℝ) ^ (-s.re) / ((-c) * N - s.im) : ℝ) : ℂ) * oscPhase s.im 0 N) =
        s * (((N : ℝ) ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 N *
          (((1 / c) * (1 / (c * N - s.im) - 1 / ((-c) * N - s.im)) : ℝ) : ℂ) := by
      dsimp only [c]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Complex.I_ne_zero]
    have h2 : ((2 * Real.pi * N * α : ℝ) : ℂ) *
        ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) =
        ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
      exact_mod_cast (by field_simp [Real.pi_ne_zero, hN_pos.ne'] :
        (2 * Real.pi * N * α) * (1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2))) =
          α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)))
    rw [h1, hreal]
    linear_combination hs_split * (((N : ℝ) ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 N *
        ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) +
      Complex.I * (((N : ℝ) ^ (-s.re) : ℝ) : ℂ) * oscPhase s.im 0 N * h2
  rw [integral_sin_Ioi_eq_sub (by linarith) hN_pos]
  change ‖(s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I) *
        ((∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im c u) -
          ∫ u in Ioi (N : ℝ), ((u ^ (-s.re - 1) : ℝ) : ℂ) * oscPhase s.im (-c) u)) - _‖ ≤ _
  have hpre_eq : (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I)) * Complex.I =
      s / (2 * Real.pi * (m : ℂ)) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Complex.I_ne_zero]
  rw [hibp_p, hibp_m, show (s / (Real.pi * (m : ℂ))) * (1 / (2 * Complex.I) *
        ((Bp + Complex.I * Rp) - (Bm + Complex.I * Rm))) -
        Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) =
      (s.re : ℂ) * (N : ℂ) ^ (-s) *
          ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) +
        (s / (2 * Real.pi * (m : ℂ))) * Rp - (s / (2 * Real.pi * (m : ℂ))) * Rm by
    linear_combination hbd_eq + hpre_eq * Rp - hpre_eq * Rm]
  have hpre_norm : ‖s / (2 * Real.pi * (m : ℂ))‖ ≤ 4 * (N : ℝ) ^ 2 / m := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith [Real.pi_gt_three, mul_pos (sq_pos_of_pos hN_pos) hm_pos]
  have hσ_bd : ‖(s.re : ℂ) * (N : ℂ) ^ (-s) *
        ((1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)‖ ≤
      (1 / ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
    have hsq_lb : (2 / 7 : ℝ) * ((m - N : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - α ^ 2 := by
      rw [show (m : ℝ) ^ 2 - α ^ 2 = ((m : ℝ) - α) * ((m : ℝ) + α) by ring]
      exact (mul_le_mul hma_lb (by linarith : ((m - N : ℕ) : ℝ) ≤ (m : ℝ) + α)
        (by positivity) (by linarith)).trans_eq' (by ring)
    have hma_pos : 0 < (m : ℝ) ^ 2 - α ^ 2 := lt_of_lt_of_le (by positivity) hsq_lb
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      ← Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hden_ge : ((m - N : ℕ) : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2) := by
      have h2piN : (20 : ℝ) ≤ 2 * Real.pi ^ 2 * N :=
        (by norm_num : (20 : ℝ) ≤ 2 * 3 ^ 2 * 23).trans (by gcongr; exact Real.pi_gt_three.le)
      exact (by linarith [sq_nonneg ((m - N : ℕ) : ℝ)] :
        ((m - N : ℕ) : ℝ) ^ 2 ≤ 20 * ((2 / 7 : ℝ) * ((m - N : ℕ) : ℝ) ^ 2)).trans (by gcongr)
    exact (by gcongr; linarith : s.re * (N : ℝ) ^ (-s.re) *
      (1 / (2 * Real.pi ^ 2 * N * ((m : ℝ) ^ 2 - α ^ 2))) ≤
      1 * (N : ℝ) ^ (-s.re) * (1 / ((m - N : ℕ) : ℝ) ^ 2)).trans_eq (by ring)
  have hrm_bd : ‖(s / (2 * Real.pi * (m : ℂ))) * Rm‖ ≤ ((N : ℝ) / m ^ 2) * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul]
    have hpN : |(N : ℝ) ^ (-s.re) / ((-c) * N - s.im)| ≤ (N : ℝ) ^ (-s.re) / (6 * m * N) := by
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _),
        abs_of_neg (by linarith [mul_pos hc_pos hN_pos])]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      dsimp only [c]; nlinarith [Real.pi_gt_three, mul_pos hm_pos hN_pos]
    refine (mul_le_mul hpre_norm (hrem_m_bd.trans hpN) (norm_nonneg _) (by positivity)).trans ?_
    rw [show 4 * (N : ℝ) ^ 2 / m * ((N : ℝ) ^ (-s.re) / (6 * m * N)) =
      (2 / 3 : ℝ) * (((N : ℝ) / m ^ 2) * (N : ℝ) ^ (-s.re)) by
        field_simp [hN_pos.ne', hm_pos.ne']; ring]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hrp_bd : ‖(s / (2 * Real.pi * (m : ℂ))) * Rp‖ ≤
      (72 / ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul]
    have h2 := norm_ibp_second_Ioi_pos N s.re s.im c hN_pos (by linarith) (by linarith) ht_pos
      hc_pos (by linarith [mul_pos hN_pos (by linarith : 0 < ((m - N : ℕ) : ℝ))])
    dsimp only at h2
    have hmN_ne : ((m - N : ℕ) : ℝ) ≠ 0 := by linarith
    let U : ℝ := (m : ℝ) / ((N : ℝ) ^ 2 * ((m - N : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (-s.re)
    have ht1 : s.re * (N : ℝ) ^ (-s.re) / (c * N - s.im) ^ 2 ≤ U :=
      (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : s.re ≤ m) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 2)).trans_eq
        (by dsimp [U]; field_simp [hN_pos.ne', hmN_ne])
    have ht2 : c * (N : ℝ) ^ (1 - s.re) / (c * N - s.im) ^ 3 ≤ 8 * U := by
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8) hm_pos.le :
          c ≤ 8 * m) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_pos_N 3)).trans ?_
      rw [show 8 * m * (N : ℝ) ^ (1 - s.re) / ((N : ℝ) * ((m - N : ℕ) : ℝ)) ^ 3 =
          (1 / ((m - N : ℕ) : ℝ)) * (8 * U) by
        dsimp [U]; rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne', hmN_ne]]
      exact mul_le_of_le_one_left (by dsimp [U]; positivity)
        ((div_le_one (by linarith)).mpr (by linarith))
    exact (mul_le_mul hpre_norm (h2.trans (by linarith : _ ≤ 18 * U)) (norm_nonneg _)
      (by positivity)).trans_eq
      (by dsimp [U]; field_simp [hN_pos.ne', hm_pos.ne', hmN_ne]; ring)
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hσ_bd hrp_bd) hrm_bd).trans_eq (by ring))

end Papers.arxiv_2308_11648
