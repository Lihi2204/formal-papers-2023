/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06739.Defs

/-!
# Erratum 1 Disproof for the Literal `n^{it}` Resonator Polynomial

Formal refutation of the literal `n^{it}` resonator asymptotic in Max Wenqiang Xu and Daodao
Yang, *Extreme values of Dirichlet polynomials with multiplicative coefficients*
(`main.tex`, lines 137, 166, 170, 187, 190, 194).

## Main declarations

- `Papers.arxiv_2303_06739.errata_resonatorPolyPlus_momentTwoPlus_mismatch`: fixed-cutoff
  (`N = 2`, `X = 2`) disproof showing that for `f ∈ Papers.arxiv_2303_06739.steinhausFamily`
  with `f 2 = Complex.I`, `r := AnalyticNumberTheory.sqfreeMultR (fun p ↦ if p = 2 then 1 else 0)`,
  and `a n = star (f n) * (r n : ℂ)`, the ratio
  `Papers.arxiv_2303_06739.momentTwoPlus f 2 a 2 T /`
  `Papers.arxiv_2303_06739.momentOnePlus a 2 T`
  converges to `1 / 2` while the claimed diagonal ratio evaluates to `3 / 2`.
- `Papers.arxiv_2303_06739.errata_resonatorPolyPlus_momentTwoPlus_mismatch_parametric`: full
  standing-hypothesis (`0 < δ < 1`, `X = T ^ (1 - 2 * δ / 3)`, `T ≥ max 1 (2 ^ (2 / δ))`)
  disproof under all hypotheses of `main.tex` (lines 137, 172, 187,
  194).
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory

/-! ### Private Fourier-Expansion and Support Helpers -/

private lemma abs_log_div_ge_inv_of_ne {u v : ℕ} {M : ℝ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (huM : (u : ℝ) ≤ M) (hvM : (v : ℝ) ≤ M) (huv : u ≠ v) :
    1 / M ≤ |Real.log ((u : ℝ) / (v : ℝ))| := by
  have hlog_lt : ∀ {p q : ℕ}, 1 ≤ p → p < q → (q : ℝ) ≤ M →
      1 / M ≤ Real.log ((q : ℝ) / (p : ℝ)) := fun {p q} hp hpq hqM ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
    have hlog_inv : Real.log ((p : ℝ) / (q : ℝ)) = -Real.log ((q : ℝ) / (p : ℝ)) := by
      rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne']; ring
    have hdiff : (1 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
      have hle : ((p + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
      push_cast at hle; linarith
    have hdiv_ge : 1 / M ≤ 1 - (p : ℝ) / (q : ℝ) := by
      rw [show 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) by field_simp [hq_pos.ne']]
      exact (one_div_le_one_div_of_le hq_pos hqM).trans
        (div_le_div_of_nonneg_right hdiff hq_pos.le)
    exact hdiv_ge.trans (by linarith)
  rcases lt_trichotomy u v with huv_lt | rfl | huv_gt
  · have hpos := hlog_lt hu1 huv_lt hvM
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) huM
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
    rw [show Real.log ((u : ℝ) / (v : ℝ)) = -Real.log ((v : ℝ) / (u : ℝ)) by
      rw [Real.log_div hu_pos.ne' hv_pos.ne', Real.log_div hv_pos.ne' hu_pos.ne']; ring,
      abs_neg, abs_of_nonneg (le_trans (by positivity) hpos)]; exact hpos
  · exact absurd rfl huv
  · have hpos := hlog_lt hv1 huv_gt huM
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) huM
    rw [abs_of_nonneg (le_trans (by positivity) hpos)]; exact hpos

private lemma integral_mul_smoothResonanceWindow_eq_sum_fourier {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (u v : ι → ℕ) (huv : ∀ i ∈ S, 1 ≤ u i ∧ 1 ≤ v i) {g : ℝ → ℝ}
    (hg_eq : ∀ t : ℝ, ((g t : ℝ) : ℂ) =
      ∑ i ∈ S, c i * Complex.exp (Complex.I * (t : ℂ) * Real.log ((u i : ℝ) / (v i : ℝ))))
    {T : ℝ} (hT : 0 < T) :
    ((∫ t : ℝ, g t * smoothResonanceWindow (t / T) : ℝ) : ℂ) =
      (T : ℂ) * ∑ i ∈ S, c i *
        smoothResonanceFourier (T * Real.log ((v i : ℝ) / (u i : ℝ))) := by
  have hsub : ∫ t : ℝ, g t * smoothResonanceWindow (t / T) =
      T * ∫ y : ℝ, g (T * y) * smoothResonanceWindow y := by
    have hcomp := MeasureTheory.Measure.integral_comp_div
      (fun y : ℝ ↦ g (T * y) * smoothResonanceWindow y) T
    simp only [smul_eq_mul, abs_of_pos hT] at hcomp
    rw [show (fun t : ℝ ↦ g t * smoothResonanceWindow (t / T)) =
        fun t : ℝ ↦ g (T * (t / T)) * smoothResonanceWindow (t / T) from
      funext fun t ↦ by rw [mul_div_cancel₀ t hT.ne'], hcomp]
  rw [hsub, Complex.ofReal_mul, ← integral_complex_ofReal]; congr 1
  have hintegrand : (fun y : ℝ ↦ ((g (T * y) * smoothResonanceWindow y : ℝ) : ℂ)) =
      fun y : ℝ ↦ ∑ i ∈ S, c i * ((smoothResonanceWindow y : ℂ) *
        Complex.exp (-Complex.I * ((T * Real.log ((v i : ℝ) / (u i : ℝ)) : ℝ) : ℂ) * (y : ℂ))) := by
    ext y; rw [Complex.ofReal_mul, hg_eq (T * y), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hu, hv⟩ := huv i hi
    have hu0 : (u i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv0 : (v i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Real.log ((u i : ℝ) / (v i : ℝ)) = -Real.log ((v i : ℝ) / (u i : ℝ)) := by
      rw [Real.log_div hu0 hv0, Real.log_div hv0 hu0]; ring
    rw [mul_comm (c i * _) _, ← mul_assoc, mul_comm (↑(smoothResonanceWindow y)) (c i), mul_assoc,
      hlog]
    congr 3; push_cast; ring
  rw [hintegrand, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, ← smoothResonanceFourier_def]
  · intro i _
    have hint_win : MeasureTheory.Integrable (fun y : ℝ ↦ (smoothResonanceWindow y : ℂ)) :=
      integrable_smoothResonanceWindow.ofReal
    have hcont_exp : Continuous fun y : ℝ ↦ Complex.exp
        (-Complex.I * ((T * Real.log ((v i : ℝ) / (u i : ℝ)) : ℝ) : ℂ) * (y : ℂ)) := by fun_prop
    refine (hint_win.norm.mono'
      ((Complex.continuous_ofReal.comp continuous_smoothResonanceWindow |>.mul
        hcont_exp).aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_)).const_mul (c i)
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [norm_mul, show -Complex.I * ((T * Real.log ((v i : ℝ) / (u i : ℝ)) : ℝ) : ℂ) *
        (y : ℂ) = ((-(T * Real.log ((v i : ℝ) / (u i : ℝ)) * y) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integral_double_sum_mul_double_sum_window
    (J I : Finset ℕ) (hJ : ∀ m ∈ J, 1 ≤ m)
    (c : ℂ) (A B : ℕ → ℕ → ℂ) (u₁ v₁ : ℕ → ℕ → ℕ)
    (huv₁ : ∀ p ∈ I, ∀ q ∈ I, 1 ≤ u₁ p q ∧ 1 ≤ v₁ p q) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ t : ℝ, ((g₁ t : ℝ) : ℂ) = ∑ p ∈ I, ∑ q ∈ I, A p q *
      Complex.exp (Complex.I * (t : ℂ) * Real.log ((u₁ p q : ℝ) / (v₁ p q : ℝ))))
    (hg₂ : ∀ t : ℝ, ((g₂ t : ℝ) : ℂ) = c * ∑ m ∈ J, ∑ n ∈ J, B m n *
      Complex.exp (Complex.I * (t : ℂ) * Real.log ((n : ℝ) / (m : ℝ))))
    {T : ℝ} (hT : 0 < T) :
    ((∫ t : ℝ, g₁ t * smoothResonanceWindow (t / T) * g₂ t : ℝ) : ℂ) =
      (T : ℂ) * c * ∑ m ∈ J, ∑ n ∈ J, ∑ p ∈ I, ∑ q ∈ I,
        B m n * A p q * smoothResonanceFourier
          (T * Real.log (((m * v₁ p q : ℕ) : ℝ) / ((n * u₁ p q : ℕ) : ℝ))) := by
  have hfun : (fun t : ℝ ↦ g₁ t * smoothResonanceWindow (t / T) * g₂ t) =
      fun t : ℝ ↦ (g₁ t * g₂ t) * smoothResonanceWindow (t / T) := funext fun _ ↦ by ring
  rw [hfun]
  have hg_eq : ∀ t : ℝ, ((g₁ t * g₂ t : ℝ) : ℂ) =
      ∑ z ∈ (J ×ˢ J) ×ˢ (I ×ˢ I), (c * (B z.1.1 z.1.2 * A z.2.1 z.2.2)) *
        Complex.exp (Complex.I * (t : ℂ) *
          Real.log (((z.1.2 * u₁ z.2.1 z.2.2 : ℕ) : ℝ) / ((z.1.1 * v₁ z.2.1 z.2.2 : ℕ) : ℝ))) := by
    intro t
    have hs₁ : (∑ p ∈ I, ∑ q ∈ I, A p q *
        Complex.exp (Complex.I * (t : ℂ) * Real.log ((u₁ p q : ℝ) / (v₁ p q : ℝ)))) =
        ∑ x ∈ I ×ˢ I, A x.1 x.2 * Complex.exp
          (Complex.I * (t : ℂ) * Real.log ((u₁ x.1 x.2 : ℝ) / (v₁ x.1 x.2 : ℝ))) :=
      (Finset.sum_product' I I _).symm
    have hs₂ : (∑ m ∈ J, ∑ n ∈ J, B m n *
        Complex.exp (Complex.I * (t : ℂ) * Real.log ((n : ℝ) / (m : ℝ)))) =
        ∑ y ∈ J ×ˢ J, B y.1 y.2 *
          Complex.exp (Complex.I * (t : ℂ) * Real.log ((y.2 : ℝ) / (y.1 : ℝ))) :=
      (Finset.sum_product' J J _).symm
    rw [Complex.ofReal_mul, hg₁ t, hg₂ t, hs₁, hs₂, mul_comm (∑ x ∈ I ×ˢ I, _), mul_assoc,
      Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product' (J ×ˢ J) (I ×ˢ I)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_product] at hz
    rcases hz with ⟨⟨hm, hn⟩, ⟨hp, hq⟩⟩
    obtain ⟨hu, hv⟩ := huv₁ z.2.1 hp z.2.2 hq
    have hlog : Real.log ((z.1.2 : ℝ) / (z.1.1 : ℝ)) +
          Real.log ((u₁ z.2.1 z.2.2 : ℝ) / (v₁ z.2.1 z.2.2 : ℝ)) =
        Real.log (((z.1.2 * u₁ z.2.1 z.2.2 : ℕ) : ℝ) / ((z.1.1 * v₁ z.2.1 z.2.2 : ℕ) : ℝ)) := by
      rw [← Real.log_mul
        (div_pos (Nat.cast_pos.mpr (hJ z.1.2 hn)) (Nat.cast_pos.mpr (hJ z.1.1 hm))).ne'
        (div_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv)).ne']
      congr 1; push_cast; ring
    rw [show c * (B z.1.1 z.1.2 * Complex.exp (Complex.I * (t : ℂ) *
          Real.log ((z.1.2 : ℝ) / (z.1.1 : ℝ))) *
          (A z.2.1 z.2.2 * Complex.exp (Complex.I * (t : ℂ) *
            Real.log ((u₁ z.2.1 z.2.2 : ℝ) / (v₁ z.2.1 z.2.2 : ℝ))))) =
        c * (B z.1.1 z.1.2 * A z.2.1 z.2.2) *
          (Complex.exp (Complex.I * (t : ℂ) * Real.log ((z.1.2 : ℝ) / (z.1.1 : ℝ))) *
          Complex.exp (Complex.I * (t : ℂ) *
            Real.log ((u₁ z.2.1 z.2.2 : ℝ) / (v₁ z.2.1 z.2.2 : ℝ)))) by ring,
      ← Complex.exp_add, ← hlog]
    congr 2; push_cast; ring
  have huv : ∀ z ∈ (J ×ˢ J) ×ˢ (I ×ˢ I),
      1 ≤ z.1.2 * u₁ z.2.1 z.2.2 ∧ 1 ≤ z.1.1 * v₁ z.2.1 z.2.2 := fun z hz ↦ by
    simp only [Finset.mem_product] at hz
    rcases hz with ⟨⟨hm, hn⟩, ⟨hp, hq⟩⟩
    exact ⟨Nat.mul_pos (hJ z.1.2 hn) (huv₁ z.2.1 hp z.2.2 hq).1,
      Nat.mul_pos (hJ z.1.1 hm) (huv₁ z.2.1 hp z.2.2 hq).2⟩
  have hmain := integral_mul_smoothResonanceWindow_eq_sum_fourier ((J ×ˢ J) ×ˢ (I ×ˢ I))
    (fun z ↦ c * (B z.1.1 z.1.2 * A z.2.1 z.2.2))
    (fun z ↦ z.1.2 * u₁ z.2.1 z.2.2) (fun z ↦ z.1.1 * v₁ z.2.1 z.2.2) huv hg_eq hT
  have hsum_eq : ∑ z ∈ (J ×ˢ J) ×ˢ (I ×ˢ I), (c * (B z.1.1 z.1.2 * A z.2.1 z.2.2)) *
      smoothResonanceFourier
        (T * Real.log (((z.1.1 * v₁ z.2.1 z.2.2 : ℕ) : ℝ) / ((z.1.2 * u₁ z.2.1 z.2.2 : ℕ) : ℝ))) =
      c * ∑ m ∈ J, ∑ n ∈ J, ∑ p ∈ I, ∑ q ∈ I, B m n * A p q *
        smoothResonanceFourier
          (T * Real.log (((m * v₁ p q : ℕ) : ℝ) / ((n * u₁ p q : ℕ) : ℝ))) := by
    simp_rw [mul_assoc c, ← Finset.mul_sum]; congr 1
    simp only [Finset.sum_product]
  rw [hmain, hsum_eq, ← mul_assoc]

private lemma norm_sum4_le {α β γ δ : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (s₃ : Finset γ) (s₄ : Finset δ) (f : α → β → γ → δ → ℂ) :
    ‖∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d‖ ≤
      ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ‖f a b c d‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)))

private lemma smoothResonanceFourier_zero_eq_re :
    smoothResonanceFourier 0 = ((smoothResonanceFourier 0).re : ℂ) :=
  Complex.ext rfl (by simp [smoothResonanceFourier_zero_im])

/-! ### Erratum 1 Disproofs for `resonatorPolyPlus` -/

section ErratumOne

private lemma erratum_fourier_ratio_le {C₂ : ℝ} (hC₂_pos : 0 ≤ C₂)
    (hC₂ : ∀ ξ : ℝ, ξ ≠ 0 → ‖smoothResonanceFourier ξ‖ ≤ C₂ / |ξ| ^ 2)
    {u v : ℕ} {T : ℝ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hu4 : u ≤ 4) (hv4 : v ≤ 4)
    (huv : u ≠ v) (hT1 : 1 ≤ T) :
    ‖smoothResonanceFourier (T * Real.log ((v : ℝ) / (u : ℝ)))‖ ≤ 16 * C₂ / T ^ 2 := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hlog_ge : (1 / 4 : ℝ) ≤ |Real.log ((v : ℝ) / (u : ℝ))| :=
    abs_log_div_ge_inv_of_ne hv1 hu1 (by exact_mod_cast hv4) (by exact_mod_cast hu4) huv.symm
  have hfreq_ge : T / 4 ≤ |T * Real.log ((v : ℝ) / (u : ℝ))| := by
    rw [abs_mul, abs_of_pos hT_pos]; nlinarith
  exact (hC₂ _ (abs_pos.mp (lt_of_lt_of_le (by linarith) hfreq_ge))).trans
    ((div_le_div_of_nonneg_left hC₂_pos (by positivity)
      (pow_le_pow_left₀ (by linarith) hfreq_ge 2)).trans_eq (by ring))

private noncomputable def erratumR : ℕ → ℝ :=
  sqfreeMultR (fun p ↦ if p = 2 then (1 : ℝ) else 0)

private noncomputable def erratumA (f : ArithmeticFunction ℂ) (n : ℕ) : ℂ :=
  star (f n) * (erratumR n : ℂ)

private lemma erratumR_nonneg (n : ℕ) : 0 ≤ erratumR n :=
  sqfreeMultR_nonneg (fun p _ ↦ by split_ifs <;> norm_num) n

private lemma erratumR_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    erratumR (m * n) = erratumR m * erratumR n :=
  sqfreeMultR_mul_of_coprime _ hcop

private lemma erratumR_eq_zero_of_two_lt {n : ℕ} (hn : 2 < n) : erratumR n = 0 := by
  by_cases hsq : Squarefree n
  · have h4 : ¬ 4 ∣ n := by
      rintro ⟨k, hk⟩
      have hu : IsUnit 2 := hsq 2 ⟨k, by linarith⟩
      rw [Nat.isUnit_iff] at hu
      omega
    let m : ℕ := if 2 ∣ n then n / 2 else n
    have hm_gt1 : 1 < m := by
      dsimp only [m]
      split_ifs with h2
      · obtain ⟨k, rfl⟩ := h2
        omega
      · exact lt_trans Nat.one_lt_two hn
    have hm_not2 : ¬ 2 ∣ m := by
      dsimp only [m]
      split_ifs with h2
      · obtain ⟨k, rfl⟩ := h2
        omega
      · exact h2
    have hm_dvd : m ∣ n := by
      dsimp only [m]
      split_ifs with h2
      · exact ⟨2, by rw [Nat.div_mul_cancel h2]⟩
      · exact dvd_rfl
    let p : ℕ := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := (Nat.minFac_dvd m).trans hm_dvd
    have hp_ne2 : p ≠ 2 := fun hp_eq ↦ hm_not2 (hp_eq ▸ Nat.minFac_dvd m)
    have hp_mem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hsq.ne_zero⟩
    rw [erratumR, sqfreeMultR_def, ite_eq_left hsq]
    exact Finset.prod_eq_zero hp_mem (ite_eq_right hp_ne2)
  · exact sqfreeMultR_eq_zero_of_not_squarefree _ hsq

private lemma erratumA_eq_zero_of_two_lt (f : ArithmeticFunction ℂ) {n : ℕ} (hn : 2 < n) :
    erratumA f n = 0 := by
  simp [erratumA, erratumR_eq_zero_of_two_lt hn]

private lemma sum_Icc_floor_eq_Icc_two {M : Type*} [AddCommMonoid M] {X : ℝ} (hX : 2 ≤ X)
    (g : ℕ → M) (hg : ∀ n : ℕ, 2 < n → g n = 0) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g n = ∑ n ∈ Finset.Icc 1 2, g n := by
  have h2_le : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right h2_le) fun n hn hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hn hnot
  exact hg n (by omega)

private lemma resonatorPolyPlus_erratumA_eq_two (f : ArithmeticFunction ℂ) {X : ℝ}
    (hX : 2 ≤ X) (t : ℝ) :
    resonatorPolyPlus (erratumA f) X t = resonatorPolyPlus (erratumA f) 2 t := by
  have hfloor2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [resonatorPolyPlus_def, resonatorPolyPlus_def, hfloor2]
  exact sum_Icc_floor_eq_Icc_two hX _ fun n hn ↦ by
    rw [erratumA_eq_zero_of_two_lt f hn, zero_mul]

private lemma momentOnePlus_erratumA_eq_two (f : ArithmeticFunction ℂ) {X : ℝ}
    (hX : 2 ≤ X) (T : ℝ) :
    momentOnePlus (erratumA f) X T = momentOnePlus (erratumA f) 2 T := by
  rw [momentOnePlus_def, momentOnePlus_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [resonatorPolyPlus_erratumA_eq_two f hX t]

private lemma momentTwoPlus_erratumA_eq_two (f : ArithmeticFunction ℂ) (N : ℕ) {X : ℝ}
    (hX : 2 ≤ X) (T : ℝ) :
    momentTwoPlus f N (erratumA f) X T = momentTwoPlus f N (erratumA f) 2 T := by
  rw [momentTwoPlus_def, momentTwoPlus_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [resonatorPolyPlus_erratumA_eq_two f hX t]

private lemma sum_Icc_erratumR_sq_eq_two {X : ℝ} (hX : 2 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (erratumR n) ^ 2 =
      ∑ n ∈ Finset.Icc 1 2, (erratumR n) ^ 2 :=
  sum_Icc_floor_eq_Icc_two hX _ fun n hn ↦ by
    rw [erratumR_eq_zero_of_two_lt hn, zero_pow two_ne_zero]

private lemma sum_diag_erratumR_eq_two (N : ℕ) {X : ℝ} (hX : 2 ≤ X) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
        (if m * p = n * q then erratumR p * erratumR q else 0) =
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ Finset.Icc 1 2, ∑ q ∈ Finset.Icc 1 2,
        (if m * p = n * q then erratumR p * erratumR q else 0) := by
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hp_eq : ∀ p : ℕ,
      (∑ q ∈ Finset.Icc 1 ⌊X⌋₊, if m * p = n * q then erratumR p * erratumR q else 0) =
      (∑ q ∈ Finset.Icc 1 2, if m * p = n * q then erratumR p * erratumR q else 0) :=
    fun p ↦ sum_Icc_floor_eq_Icc_two hX _ fun q hq ↦ by
      rw [erratumR_eq_zero_of_two_lt hq, mul_zero, ite_self]
  simp_rw [hp_eq]
  exact sum_Icc_floor_eq_Icc_two hX _ fun p hp ↦
    Finset.sum_eq_zero fun q _ ↦ by rw [erratumR_eq_zero_of_two_lt hp, zero_mul, ite_self]

private lemma two_le_rpow_of_eight_le {δ T : ℝ} (hδ1 : δ < 1) (hT : 8 ≤ T) :
    2 ≤ T ^ (1 - 2 * δ / 3) := by
  have h8 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  calc
    (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := h8
    _ ≤ (8 : ℝ) ^ (1 - 2 * δ / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ T ^ (1 - 2 * δ / 3) :=
        Real.rpow_le_rpow (by norm_num) hT (by linarith)

private lemma erratum_a2_props {f : ArithmeticFunction ℂ}
    (hf_cm : IsUnitCircleCompletelyMultiplicative f) (hf2 : f 2 = Complex.I) :
    erratumR 1 = 1 ∧ erratumR 2 = 1 ∧ erratumA f 1 = 1 ∧ erratumA f 2 = -Complex.I ∧
      ∀ k ∈ Finset.Icc 1 2, ‖erratumA f k‖ = 1 := by
  have hr1 : erratumR 1 = 1 := sqfreeMultR_one _
  have hr2 : erratumR 2 = 1 := by simp [erratumR, sqfreeMultR_prime _ Nat.prime_two]
  have ha1 : erratumA f 1 = 1 := by simp [erratumA, hf_cm.map_one, hr1]
  have ha2 : erratumA f 2 = -Complex.I := by simp [erratumA, hf2, hr2]
  refine ⟨hr1, hr2, ha1, ha2, fun k hk ↦ ?_⟩
  have hk_icc := Finset.mem_Icc.mp hk
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · rw [ha1, norm_one]
  · rw [ha2, norm_neg, Complex.norm_I]

private lemma erratum_momentOnePlus_two_sub_diag_le {f : ArithmeticFunction ℂ}
    (hf_cm : IsUnitCircleCompletelyMultiplicative f) (hf2 : f 2 = Complex.I)
    {C₂ : ℝ} (hC₂_pos : 0 ≤ C₂)
    (hC₂ : ∀ ξ : ℝ, ξ ≠ 0 → ‖smoothResonanceFourier ξ‖ ≤ C₂ / |ξ| ^ 2)
    {T : ℝ} (hT1 : 1 ≤ T) :
    |momentOnePlus (erratumA f) 2 T - 2 * T * (smoothResonanceFourier 0).re| ≤
      32 * C₂ / T := by
  let a : ℕ → ℂ := erratumA f
  let I2 : Finset ℕ := Finset.Icc 1 2
  obtain ⟨_, _, ha1, ha2, _⟩ := erratum_a2_props hf_cm hf2
  have hIcc12 : I2 = ({1, 2} : Finset ℕ) := by decide
  have hfloor2 : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_natCast 2
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hm1_eq : ((momentOnePlus a 2 T : ℝ) : ℂ) = (T : ℂ) * ∑ p ∈ I2, ∑ q ∈ I2,
      a p * star (a q) * smoothResonanceFourier (T * Real.log ((q : ℝ) / (p : ℝ))) := by
    rw [momentOnePlus_def, integral_mul_smoothResonanceWindow_eq_sum_fourier (I2 ×ˢ I2)
      (fun x ↦ a x.1 * star (a x.2)) Prod.fst Prod.snd (fun x hx ↦ by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx; exact ⟨hx.1.1, hx.2.1⟩)
      (fun t ↦ by rw [norm_resonatorPolyPlus_sq_eq_sum, hfloor2, Finset.sum_product])
      hT_pos, Finset.sum_product]
  let c₀ : ℝ := (smoothResonanceFourier 0).re
  have hc0 : smoothResonanceFourier 0 = (c₀ : ℂ) := smoothResonanceFourier_zero_eq_re
  have hdiff1 : ((momentOnePlus a 2 T - 2 * T * c₀ : ℝ) : ℂ) = (T : ℂ) *
      (Complex.I * smoothResonanceFourier (T * Real.log ((2 : ℝ) / (1 : ℝ))) +
        (-Complex.I) * smoothResonanceFourier (T * Real.log ((1 : ℝ) / (2 : ℝ)))) := by
    rw [Complex.ofReal_sub, hm1_eq]
    simp only [hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), a, ha1, ha2, Nat.cast_one,
      Nat.cast_ofNat, div_self one_ne_zero, div_self (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, mul_zero, hc0, Complex.star_def, map_one, map_neg, Complex.conj_I]
    push_cast; norm_num [Complex.I_mul_I]; ring
  have hnorm_sum : ‖Complex.I * smoothResonanceFourier (T * Real.log ((2 : ℝ) / (1 : ℝ))) +
      (-Complex.I) * smoothResonanceFourier (T * Real.log ((1 : ℝ) / (2 : ℝ)))‖ ≤
      32 * C₂ / T ^ 2 := by
    have hb1 : ‖smoothResonanceFourier (T * Real.log ((2 : ℝ) / (1 : ℝ)))‖ ≤ 16 * C₂ / T ^ 2 := by
      simpa using erratum_fourier_ratio_le hC₂_pos hC₂ (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)
        (by omega) (by omega) (by omega) hT1
    have hb2 : ‖smoothResonanceFourier (T * Real.log ((1 : ℝ) / (2 : ℝ)))‖ ≤ 16 * C₂ / T ^ 2 := by
      simpa using erratum_fourier_ratio_le hC₂_pos hC₂ (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)
        (by omega) (by omega) (by omega) hT1
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul]
    exact (add_le_add hb1 hb2).trans_eq (by ring)
  change |momentOnePlus a 2 T - 2 * T * c₀| ≤ 32 * C₂ / T
  rw [show |momentOnePlus a 2 T - 2 * T * c₀| = ‖((momentOnePlus a 2 T - 2 * T * c₀ : ℝ) : ℂ)‖
      by rw [Complex.norm_real, Real.norm_eq_abs],
    hdiff1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]
  exact (mul_le_mul_of_nonneg_left hnorm_sum hT_pos.le).trans_eq (by field_simp [hT_pos.ne'])

private lemma erratum_momentTwoPlus_two_sub_diag_le {f : ArithmeticFunction ℂ}
    (hf_cm : IsUnitCircleCompletelyMultiplicative f) (hf2 : f 2 = Complex.I)
    {C₂ : ℝ} (hC₂_pos : 0 ≤ C₂)
    (hC₂ : ∀ ξ : ℝ, ξ ≠ 0 → ‖smoothResonanceFourier ξ‖ ≤ C₂ / |ξ| ^ 2)
    {T : ℝ} (hT1 : 1 ≤ T) :
    |momentTwoPlus f 2 (erratumA f) 2 T - T * (smoothResonanceFourier 0).re| ≤
      128 * C₂ / T := by
  let a : ℕ → ℂ := erratumA f
  let I2 : Finset ℕ := Finset.Icc 1 2
  obtain ⟨_, _, ha1, ha2, ha_norm⟩ := erratum_a2_props hf_cm hf2
  have hIcc12 : I2 = ({1, 2} : Finset ℕ) := by decide
  have hfloor2 : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_natCast 2
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  let c₀ : ℝ := (smoothResonanceFourier 0).re
  have hc0 : smoothResonanceFourier 0 = (c₀ : ℂ) := smoothResonanceFourier_zero_eq_re
  have hm2_eq : ((momentTwoPlus f 2 a 2 T : ℝ) : ℂ) = ((T : ℂ) / (2 : ℂ)) *
      ∑ m ∈ I2, ∑ n ∈ I2, ∑ p ∈ I2, ∑ q ∈ I2, f n * star (f m) * a p * star (a q) *
        smoothResonanceFourier (T * Real.log (((m * q : ℕ) : ℝ) / ((n * p : ℕ) : ℝ))) := by
    rw [momentTwoPlus_def]
    have hg₁ : ∀ t : ℝ, ((‖resonatorPolyPlus a 2 t‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ I2, ∑ q ∈ I2, (a p * star (a q)) * Complex.exp
          (Complex.I * (t : ℂ) * Real.log ((p : ℝ) / (q : ℝ))) := fun t ↦ by
      simpa [I2, hfloor2] using norm_resonatorPolyPlus_sq_eq_sum a 2 t
    have hmain := integral_double_sum_mul_double_sum_window I2 I2
      (fun _ hm ↦ (Finset.mem_Icc.mp hm).1) ((2 : ℂ)⁻¹)
      (fun p q ↦ a p * star (a q)) (fun m n ↦ f n * star (f m)) (fun p _ ↦ p) (fun _ q ↦ q)
      (fun p hp q hq ↦ ⟨(Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hq).1⟩)
      hg₁ (fun t ↦ norm_multDirichletPoly_sq_eq_sum f (by omega : 1 ≤ 2) t) hT_pos
    rw [hmain, ← div_eq_mul_inv]; congr 1; simp only [mul_assoc]
  have hdiag_val : ∑ m ∈ I2, ∑ n ∈ I2, ∑ p ∈ I2, ∑ q ∈ I2,
      (if m * q = n * p then f n * star (f m) * a p * star (a q) else 0) = 2 := by
    simp only [hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), a]
    norm_num [hf_cm.map_one, hf2, ha1, ha2]
  have hdiag2 : ((T : ℂ) / (2 : ℂ)) * ∑ m ∈ I2, ∑ n ∈ I2, ∑ p ∈ I2, ∑ q ∈ I2,
      (if m * q = n * p then f n * star (f m) * a p * star (a q) *
        smoothResonanceFourier 0 else 0) = ((T * c₀ : ℝ) : ℂ) := by
    have hpull : ∀ m n p q, (if m * q = n * p then f n * star (f m) * a p * star (a q) *
        smoothResonanceFourier 0 else 0) = (if m * q = n * p then
          f n * star (f m) * a p * star (a q) else 0) * smoothResonanceFourier 0 :=
      fun _ _ _ _ ↦ by split_ifs <;> simp
    simp_rw [hpull, ← Finset.sum_mul]; rw [hdiag_val, hc0]; push_cast; ring
  have hdiff2 : ((momentTwoPlus f 2 a 2 T - T * c₀ : ℝ) : ℂ) =
      ((T : ℂ) / (2 : ℂ)) * ∑ m ∈ I2, ∑ n ∈ I2, ∑ p ∈ I2, ∑ q ∈ I2, (if m * q ≠ n * p then
        f n * star (f m) * a p * star (a q) *
          smoothResonanceFourier (T * Real.log (((m * q : ℕ) : ℝ) / ((n * p : ℕ) : ℝ)))
        else 0) := by
    rw [Complex.ofReal_sub, hm2_eq, ← hdiag2, ← mul_sub]; congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n hn ↦
      Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hnp0 : ((n * p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.mul_pos (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hp).1).ne'
    by_cases heq : m * q = n * p
    · rw [heq, ite_eq_left rfl, ite_eq_right (not_not.mpr rfl), div_self hnp0, Real.log_one,
        mul_zero, sub_self]
    · simp [heq]
  have hnorm_half : ‖(T : ℂ) / (2 : ℂ)‖ = T / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos, Complex.norm_ofNat]
  change |momentTwoPlus f 2 a 2 T - T * c₀| ≤ 128 * C₂ / T
  rw [show |momentTwoPlus f 2 a 2 T - T * c₀| = ‖((momentTwoPlus f 2 a 2 T - T * c₀ : ℝ) : ℂ)‖
      by rw [Complex.norm_real, Real.norm_eq_abs], hdiff2, norm_mul, hnorm_half]
  have hsum2 : ‖∑ m ∈ I2, ∑ n ∈ I2, ∑ p ∈ I2, ∑ q ∈ I2, if m * q ≠ n * p then
      f n * star (f m) * a p * star (a q) *
        smoothResonanceFourier (T * Real.log (((m * q : ℕ) : ℝ) / ((n * p : ℕ) : ℝ))) else 0‖ ≤
      16 * (16 * C₂ / T ^ 2) := by
    have hle : (∑ m ∈ I2, ∑ n ∈ I2, ∑ p ∈ I2, ∑ q ∈ I2, ‖if m * q ≠ n * p then
          f n * star (f m) * a p * star (a q) *
            smoothResonanceFourier (T * Real.log (((m * q : ℕ) : ℝ) / ((n * p : ℕ) : ℝ)))
          else 0‖) ≤ ∑ _ ∈ I2, ∑ _ ∈ I2, ∑ _ ∈ I2, ∑ _ ∈ I2, (16 * C₂ / T ^ 2) := by
      refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
      by_cases heq : m * q = n * p
      · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, norm_zero]; positivity
      · rw [ite_eq_left heq, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star]
        have hm_i := Finset.mem_Icc.mp hm; have hn_i := Finset.mem_Icc.mp hn
        have hp_i := Finset.mem_Icc.mp hp; have hq_i := Finset.mem_Icc.mp hq
        rw [hf_cm.norm_eq_one hn_i.1, hf_cm.norm_eq_one hm_i.1, ha_norm p hp, ha_norm q hq,
          one_mul, one_mul, one_mul, one_mul]
        exact erratum_fourier_ratio_le hC₂_pos hC₂ (Nat.mul_pos hn_i.1 hp_i.1)
          (Nat.mul_pos hm_i.1 hq_i.1) (by nlinarith [hn_i.2, hp_i.2])
          (by nlinarith [hm_i.2, hq_i.2]) (Ne.symm heq) hT1
    exact ((norm_sum4_le I2 I2 I2 I2 _).trans hle).trans_eq
      (by simp only [Finset.sum_const, show I2.card = 2 by simp [I2], nsmul_eq_mul]; ring)
  exact (mul_le_mul_of_nonneg_left hsum2 (by linarith)).trans_eq
    (by field_simp [hT_pos.ne']; ring)

private lemma erratum_mismatch_at_two {f : ArithmeticFunction ℂ}
    (hf_cm : IsUnitCircleCompletelyMultiplicative f) (hf2 : f 2 = Complex.I) :
    ∃ T₀ ≥ (1 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      0 < momentOnePlus (erratumA f) 2 T ∧
      (1 / 2 : ℝ) ≤ |momentTwoPlus f 2 (erratumA f) 2 T / momentOnePlus (erratumA f) 2 T -
        ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
          ∑ p ∈ Finset.Icc 1 2, ∑ q ∈ Finset.Icc 1 2,
            if m * p = n * q then erratumR p * erratumR q else 0) /
        ∑ n ∈ Finset.Icc 1 2, (erratumR n) ^ 2| := by
  obtain ⟨hr1, hr2, _, _, _⟩ := erratum_a2_props hf_cm hf2
  have hclaim_eq : ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
      ∑ p ∈ Finset.Icc 1 2, ∑ q ∈ Finset.Icc 1 2,
        if m * p = n * q then erratumR p * erratumR q else 0) /
      ∑ n ∈ Finset.Icc 1 2, (erratumR n) ^ 2 = 3 / 2 := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num [hr1, hr2]
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_smoothResonanceFourier_le_div_pow 2
  have hc₀_ge : (1 / 4 : ℝ) ≤ (smoothResonanceFourier 0).re :=
    one_fourth_le_smoothResonanceFourier_zero_re
  refine ⟨max 1 (1280 * C₂), le_max_left _ _, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT_big : 1280 * C₂ ≤ T := (le_max_right _ _).trans hT
  have he1_raw := erratum_momentOnePlus_two_sub_diag_le hf_cm hf2 hC₂_pos.le hC₂ hT1
  have he2_raw := erratum_momentTwoPlus_two_sub_diag_le hf_cm hf2 hC₂_pos.le hC₂ hT1
  have he1 := abs_sub_le_iff.mp he1_raw; have he2 := abs_sub_le_iff.mp he2_raw
  have h32_le : 32 * C₂ / T ≤ 32 * C₂ := div_le_self (by positivity) hT1
  have h128_le : 128 * C₂ / T ≤ 128 * C₂ := div_le_self (by positivity) hT1
  have hTc0_ge : T / 4 ≤ T * (smoothResonanceFourier 0).re := by nlinarith
  have hm1_pos : 0 < momentOnePlus (erratumA f) 2 T := by nlinarith [he1.2]
  have hratio_le : momentTwoPlus f 2 (erratumA f) 2 T / momentOnePlus (erratumA f) 2 T ≤ 3 / 4 :=
    (div_le_iff₀ hm1_pos).mpr (by nlinarith [he1.2, he2.1])
  rw [hclaim_eq]; exact ⟨hm1_pos, by rw [abs_of_nonpos (by linarith)]; linarith⟩

/-- Formal disproof of the literal `n^{it}` resonator asymptotic (`Erratum 1` at lines 137, 166,
170, 187, 190, 194 of `main.tex`): taking
`f ∈ Papers.arxiv_2303_06739.steinhausFamily` with `f 2 = Complex.I`,
`r := AnalyticNumberTheory.sqfreeMultR (fun p ↦ if p = 2 then 1 else 0)`,
`a n = star (f n) * (r n : ℂ)`, `N = 2`, and `X = 2`, the ratio
`Papers.arxiv_2303_06739.momentTwoPlus f 2 a 2 T / Papers.arxiv_2303_06739.momentOnePlus a 2 T`
converges to `1 / 2` while the claimed diagonal ratio evaluates to `3 / 2`, so they differ by at
least `1 / 2` for all sufficiently large `T` and no `O(1 / T)` error bound holds. -/
theorem errata_resonatorPolyPlus_momentTwoPlus_mismatch :
    ∃ f ∈ steinhausFamily,
      let r : ℕ → ℝ := sqfreeMultR (fun p ↦ if p = 2 then (1 : ℝ) else 0)
      let a : ℕ → ℂ := fun n ↦ star (f n) * (r n : ℂ)
      (∃ T₀ ≥ (1 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        0 < momentOnePlus a 2 T ∧
        (1 / 2 : ℝ) ≤ |momentTwoPlus f 2 a 2 T / momentOnePlus a 2 T -
          ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
            ∑ p ∈ Finset.Icc 1 2, ∑ q ∈ Finset.Icc 1 2,
              if m * p = n * q then r p * r q else 0) /
          ∑ n ∈ Finset.Icc 1 2, (r n) ^ 2|) ∧
      (¬ ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
        |momentTwoPlus f 2 a 2 T / momentOnePlus a 2 T -
          ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
            ∑ p ∈ Finset.Icc 1 2, ∑ q ∈ Finset.Icc 1 2,
              if m * p = n * q then r p * r q else 0) /
          ∑ n ∈ Finset.Icc 1 2, (r n) ^ 2| ≤ C / T) := by
  obtain ⟨f, hf, hf2⟩ := exists_nonreal_mem_steinhausFamily
  refine ⟨f, hf, ?_⟩
  dsimp only
  have hpart_a := erratum_mismatch_at_two (mem_steinhausFamily_iff.mp hf) hf2
  refine ⟨hpart_a, ?_⟩
  rintro ⟨C, _, hC⟩
  obtain ⟨T₁, hT₁_ge1, hT₁⟩ := hpart_a
  have hT_ge1 : 1 ≤ max T₁ (4 * C) := hT₁_ge1.trans (le_max_left _ _)
  have hlow := (hT₁ (max T₁ (4 * C)) (le_max_left _ _)).2
  have hup := hC (max T₁ (4 * C)) hT_ge1
  change |momentTwoPlus f 2 (erratumA f) 2 (max T₁ (4 * C)) /
      momentOnePlus (erratumA f) 2 (max T₁ (4 * C)) -
    ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
      ∑ p ∈ Finset.Icc 1 2, ∑ q ∈ Finset.Icc 1 2,
        if m * p = n * q then erratumR p * erratumR q else 0) /
    ∑ n ∈ Finset.Icc 1 2, (erratumR n) ^ 2| ≤ C / max T₁ (4 * C) at hup
  have hC_div : C / max T₁ (4 * C) ≤ 1 / 4 :=
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hT_ge1)).mpr (by linarith [le_max_right T₁ (4 * C)])
  linarith

/-- Full parametric disproof of the literal `n^{it}` resonator asymptotic (`Erratum 1` at lines
137, 166, 170, 172, 187, 190, 194 of `main.tex`) under all standing
hypotheses (`0 < δ < 1`, `X = T ^ (1 - 2 * δ / 3)`, `N = 2`, `T ≥ max 1 (2 ^ (2 / δ))`): taking
`f ∈ Papers.arxiv_2303_06739.steinhausFamily` with `f 2 = Complex.I`,
`r := AnalyticNumberTheory.sqfreeMultR (fun p ↦ if p = 2 then 1 else 0)`, and
`a n = star (f n) * (r n : ℂ)`, all sums over `Finset.Icc 1 ⌊X⌋₊` collapse to `Finset.Icc 1 2` for
`T ≥ 8`, so `momentTwoPlus f 2 a X T / momentOnePlus a X T` differs from the claimed diagonal ratio
by at least `1 / 2` for all sufficiently large `T` and no `O(1 / T)` error bound holds. -/
theorem errata_resonatorPolyPlus_momentTwoPlus_mismatch_parametric
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ f ∈ steinhausFamily,
      let r : ℕ → ℝ := sqfreeMultR (fun p ↦ if p = 2 then (1 : ℝ) else 0)
      let a : ℕ → ℂ := fun n ↦ star (f n) * (r n : ℂ)
      (∀ n : ℕ, 0 ≤ r n) ∧
      (∀ m n : ℕ, Nat.Coprime m n → r (m * n) = r m * r n) ∧
      (∃ T₀ ≥ max (1 : ℝ) ((2 : ℝ) ^ (2 / δ)), ∀ T : ℝ, T₀ ≤ T →
        let X := T ^ (1 - 2 * δ / 3)
        0 < momentOnePlus a X T ∧
        (1 / 2 : ℝ) ≤ |momentTwoPlus f 2 a X T / momentOnePlus a X T -
          ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
            ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
              if m * p = n * q then r p * r q else 0) /
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (r n) ^ 2|) ∧
      (¬ ∃ C > 0, ∀ T : ℝ, max (1 : ℝ) ((2 : ℝ) ^ (2 / δ)) ≤ T →
        let X := T ^ (1 - 2 * δ / 3)
        |momentTwoPlus f 2 a X T / momentOnePlus a X T -
          ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
            ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
              if m * p = n * q then r p * r q else 0) /
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (r n) ^ 2| ≤ C / T) := by
  obtain ⟨f, hf, hf2⟩ := exists_nonreal_mem_steinhausFamily
  refine ⟨f, hf, ?_⟩
  dsimp only
  change (∀ n : ℕ, 0 ≤ erratumR n) ∧
    (∀ m n : ℕ, Nat.Coprime m n → erratumR (m * n) = erratumR m * erratumR n) ∧ _
  refine ⟨erratumR_nonneg, fun m n hcop ↦ erratumR_mul_of_coprime hcop, ?_⟩
  obtain ⟨T₁, _, hT₁⟩ := erratum_mismatch_at_two (mem_steinhausFamily_iff.mp hf) hf2
  set T_base : ℝ := max (1 : ℝ) ((2 : ℝ) ^ (2 / δ))
  have hT_base_ge1 : 1 ≤ T_base :=
    (Real.one_le_rpow one_le_two (div_pos zero_lt_two hδ0).le).trans (le_max_right _ _)
  have hpart_a : ∃ T₀ ≥ T_base, ∀ T : ℝ, T₀ ≤ T →
      let X := T ^ (1 - 2 * δ / 3)
      0 < momentOnePlus (erratumA f) X T ∧
      (1 / 2 : ℝ) ≤ |momentTwoPlus f 2 (erratumA f) X T / momentOnePlus (erratumA f) X T -
        ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
          ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
            if m * p = n * q then erratumR p * erratumR q else 0) /
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (erratumR n) ^ 2| := by
    refine ⟨max T₁ (max T_base 8), le_trans (le_max_left _ _) (le_max_right _ _),
      fun T hT ↦ ?_⟩
    dsimp only
    have hT1_le : T₁ ≤ T := (le_max_left _ _).trans hT
    have h8_le : 8 ≤ T := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hT
    have hX2 : 2 ≤ T ^ (1 - 2 * δ / 3) := two_le_rpow_of_eight_le hδ1 h8_le
    rw [momentOnePlus_erratumA_eq_two f hX2 T, momentTwoPlus_erratumA_eq_two f 2 hX2 T,
      sum_diag_erratumR_eq_two 2 hX2, sum_Icc_erratumR_sq_eq_two hX2]
    exact hT₁ T hT1_le
  refine ⟨hpart_a, ?_⟩
  rintro ⟨C, _, hC⟩
  obtain ⟨T₀, hT₀_ge, hT₀⟩ := hpart_a
  have hT_base_le : T_base ≤ max T₀ (4 * C) := hT₀_ge.trans (le_max_left _ _)
  have hT_pos : 0 < max T₀ (4 * C) := lt_of_lt_of_le zero_lt_one (hT_base_ge1.trans hT_base_le)
  have hlow := (hT₀ (max T₀ (4 * C)) (le_max_left _ _)).2
  have hup := hC (max T₀ (4 * C)) hT_base_le
  change |momentTwoPlus f 2 (erratumA f) ((max T₀ (4 * C)) ^ (1 - 2 * δ / 3)) (max T₀ (4 * C)) /
      momentOnePlus (erratumA f) ((max T₀ (4 * C)) ^ (1 - 2 * δ / 3)) (max T₀ (4 * C)) -
    ((1 / (2 : ℝ)) * ∑ m ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
      ∑ p ∈ Finset.Icc 1 ⌊(max T₀ (4 * C)) ^ (1 - 2 * δ / 3)⌋₊,
      ∑ q ∈ Finset.Icc 1 ⌊(max T₀ (4 * C)) ^ (1 - 2 * δ / 3)⌋₊,
        if m * p = n * q then erratumR p * erratumR q else 0) /
    ∑ n ∈ Finset.Icc 1 ⌊(max T₀ (4 * C)) ^ (1 - 2 * δ / 3)⌋₊, (erratumR n) ^ 2| ≤
    C / max T₀ (4 * C) at hup
  have hC_div : C / max T₀ (4 * C) ≤ 1 / 4 :=
    (div_le_iff₀ hT_pos).mpr (by linarith [le_max_right T₀ (4 * C)])
  linarith

end ErratumOne

end Papers.arxiv_2303_06739
