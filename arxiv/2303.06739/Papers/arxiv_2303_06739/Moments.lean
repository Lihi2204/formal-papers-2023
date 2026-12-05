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
# Resonance Moments and Fourier Expansions

Windowed resonance inequalities and Fourier-analytic first and second moment asymptotics for
extreme values of multiplicative Dirichlet polynomials (`main.tex`,
Section 2, lines 134–195).

## Main declarations

- **Windowed resonance inequality**:
  `Papers.arxiv_2303_06739.momentTwo_le_sup_sq_mul_momentOne`,
  `Papers.arxiv_2303_06739.sqrt_momentTwo_div_momentOne_le_sup`,
  `Papers.arxiv_2303_06739.exists_mem_Icc_sqrt_momentTwo_div_momentOne_le_norm`.
- **First moment asymptotic**:
  `Papers.arxiv_2303_06739.momentOne_eq_fourier_sum`,
  `Papers.arxiv_2303_06739.abs_momentOne_sub_diag_le_decay`,
  `Papers.arxiv_2303_06739.abs_momentOne_sub_diag_le`.
- **Second moment Fourier split, off-diagonal bound, and ratio**:
  `Papers.arxiv_2303_06739.momentTwo_eq_fourier_sum`,
  `Papers.arxiv_2303_06739.momentTwo_eq_diag_add_offDiag`,
  `Papers.arxiv_2303_06739.norm_momentTwo_offDiag_le`,
  `Papers.arxiv_2303_06739.momentTwo_diag_eq_of_tilted`,
  `Papers.arxiv_2303_06739.abs_momentTwo_div_momentOne_sub_diag_ratio_le`.

## Source correspondence

- `main.tex` (Section 2, lines 134–195):
  - `\label{Dn}` (lines 147–148):
    `Papers.arxiv_2303_06739.momentTwo_le_sup_sq_mul_momentOne`,
    `Papers.arxiv_2303_06739.sqrt_momentTwo_div_momentOne_le_sup`,
    `Papers.arxiv_2303_06739.exists_mem_Icc_sqrt_momentTwo_div_momentOne_le_norm`.
  - `\label{prop: M1}`, `\label{eqn: M1}` (lines 151–163):
    `Papers.arxiv_2303_06739.momentOne_eq_fourier_sum`,
    `Papers.arxiv_2303_06739.abs_momentOne_sub_diag_le_decay`,
    `Papers.arxiv_2303_06739.abs_momentOne_sub_diag_le`.
  - `\label{eqn: M2}`, `\label{eqn: M_2/M_1}` (lines 165–195):
    `Papers.arxiv_2303_06739.momentTwo_eq_fourier_sum`,
    `Papers.arxiv_2303_06739.momentTwo_eq_diag_add_offDiag`,
    `Papers.arxiv_2303_06739.norm_momentTwo_offDiag_le`,
    `Papers.arxiv_2303_06739.momentTwo_diag_eq_of_tilted`,
    `Papers.arxiv_2303_06739.abs_momentTwo_div_momentOne_sub_diag_ratio_le`.

## Formalization notes

See `Papers/arxiv_2303_06739/ErratumOne.lean` and `Papers/arxiv_2303_06739/README.md`
(`## Formalization Notes`) for the formal counterexample to the literal `n^{it}` resonator
asymptotic (`lines 137, 166, 170, 187, 190, 194`), repaired here via
`Papers.arxiv_2303_06739.resonatorPoly`.
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory

/-! ### Private Analytic and Combinatorial Helpers -/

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

private lemma rpow_le_self_of_one_le {T p : ℝ} (hT : 1 ≤ T) (hp : p ≤ 1) : T ^ p ≤ T :=
  (Real.rpow_le_rpow_of_exponent_le hT hp).trans_eq (Real.rpow_one T)

private lemma rpow_div_rpow_cancel {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    (a ^ (2 / δ)) ^ (δ / 2) = a := by
  rw [← Real.rpow_mul ha, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one]

private lemma sum_Icc_norm_sq_le_X_mul {X : ℝ} (hX : 0 ≤ X) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g n) ^ 2 ≤ X * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (g n) ^ 2 := by
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  have h := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hcard : (I.card : ℝ) ≤ X := (Nat.cast_le.mpr (by simp [I])).trans (Nat.floor_le hX)
  exact h.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma exists_isMaxOn_norm_multDirichletPoly (f : ArithmeticFunction ℂ) (N : ℕ)
    {T : ℝ} (hT : 0 < T) :
    ∃ t₀ ∈ Set.Icc (-T) T, IsMaxOn (fun t : ℝ ↦ ‖multDirichletPoly f N t‖) (Set.Icc (-T) T) t₀ ∧
      sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T) =
        ‖multDirichletPoly f N t₀‖ := by
  have hne : (Set.Icc (-T) T).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_multDirichletPoly f N).norm.continuousOn
  exact ⟨t₀, ht₀_mem, ht₀_max, le_antisymm
    (csSup_le (hne.image _) fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ ht₀_max ht)
    (le_csSup ⟨‖multDirichletPoly f N t₀‖, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ ht₀_max ht⟩
      (Set.mem_image_of_mem _ ht₀_mem))⟩

private lemma sSup_norm_multDirichletPoly_nonneg (f : ArithmeticFunction ℂ) (N : ℕ)
    {T : ℝ} (hT : 0 < T) :
    0 ≤ sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T) := by
  obtain ⟨t₀, _, _, hs⟩ := exists_isMaxOn_norm_multDirichletPoly f N hT
  rw [hs]; exact norm_nonneg _

/-! ### 1. Windowed Resonance Inequality -/

section WindowedResonance

/-- Windowed resonance inequality: for `0 < T`, the second moment `momentTwo f N a X T` is
bounded above by `(sup_{|t| ≤ T} ‖multDirichletPoly f N t‖)^2 * momentOne a X T`. -/
theorem momentTwo_le_sup_sq_mul_momentOne (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ)
    (X : ℝ) {T : ℝ} (hT : 0 < T) :
    momentTwo f N a X T ≤
      (sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T)) ^ 2 *
        momentOne a X T := by
  obtain ⟨t₀, _, ht₀_max, hs⟩ := exists_isMaxOn_norm_multDirichletPoly f N hT
  rw [momentTwo_def, momentOne_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono (integrable_momentTwo_integrand f N a X hT.ne')
    ((integrable_momentOne_integrand a X hT.ne').const_mul _) fun t ↦ ?_
  by_cases ht : t ∈ Set.Icc (-T) T
  · have hsq_le : ‖multDirichletPoly f N t‖ ^ 2 ≤
        (sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hs ▸ ht₀_max ht) 2
    exact (mul_le_mul_of_nonneg_left hsq_le
      (mul_nonneg (sq_nonneg _) (smoothResonanceWindow_nonneg _))).trans_eq (by ring)
  · have hnot : t / T ∉ Set.Icc (1 / 2 : ℝ) 1 := fun hmem ↦ ht <| by
      rw [Set.mem_Icc] at hmem ⊢
      exact ⟨by linarith [(le_div_iff₀ hT).mp hmem.1], by linarith [(div_le_iff₀ hT).mp hmem.2]⟩
    rw [smoothResonanceWindow_eq_zero_of_notMem_Icc hnot]; simp

/-- Square-root ratio form of the windowed resonance inequality: for `0 < T`,
`Real.sqrt (momentTwo f N a X T / momentOne a X T)` is bounded above by
`sup_{|t| ≤ T} ‖multDirichletPoly f N t‖`. -/
theorem sqrt_momentTwo_div_momentOne_le_sup (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ)
    (X : ℝ) {T : ℝ} (hT : 0 < T) :
    Real.sqrt (momentTwo f N a X T / momentOne a X T) ≤
      sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T) := by
  have hS_nn := sSup_norm_multDirichletPoly_nonneg f N hT
  rcases eq_or_lt_of_le (momentOne_nonneg a X T) with hm1 | hm1
  · rw [← hm1, div_zero, Real.sqrt_zero]; exact hS_nn
  · exact Real.sqrt_le_iff.mpr
      ⟨hS_nn, (div_le_iff₀ hm1).mpr (momentTwo_le_sup_sq_mul_momentOne f N a X hT)⟩

/-- Attained resonance point: when `0 < T` and `0 < momentOne a X T`, there exists
`t ∈ Set.Icc (-T) T` such that `Real.sqrt (momentTwo f N a X T / momentOne a X T) ≤
‖multDirichletPoly f N t‖`. -/
theorem exists_mem_Icc_sqrt_momentTwo_div_momentOne_le_norm (f : ArithmeticFunction ℂ) (N : ℕ)
    (a : ℕ → ℂ) (X : ℝ) {T : ℝ} (hT : 0 < T) (hm1 : 0 < momentOne a X T) :
    ∃ t ∈ Set.Icc (-T) T,
      Real.sqrt (momentTwo f N a X T / momentOne a X T) ≤ ‖multDirichletPoly f N t‖ := by
  obtain ⟨t₀, ht₀_mem, _, hs⟩ := exists_isMaxOn_norm_multDirichletPoly f N hT
  exact ⟨t₀, ht₀_mem, hs ▸ Real.sqrt_le_iff.mpr ⟨sSup_norm_multDirichletPoly_nonneg f N hT,
    (div_le_iff₀ hm1).mpr (momentTwo_le_sup_sq_mul_momentOne f N a X hT)⟩⟩

end WindowedResonance

/-! ### 2. First Moment Asymptotic -/

section FirstMoment

/-- Exact complex Fourier expansion of the first weighted resonance moment for `0 < T` via
`t = T * y`. -/
theorem momentOne_eq_fourier_sum (a : ℕ → ℂ) (X : ℝ) {T : ℝ} (hT : 0 < T) :
    ((momentOne a X T : ℝ) : ℂ) =
      (T : ℂ) * ∑ a₁ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ a₂ ∈ Finset.Icc 1 ⌊X⌋₊,
        a a₁ * star (a a₂) * smoothResonanceFourier (T * Real.log ((a₁ : ℝ) / (a₂ : ℝ))) := by
  rw [momentOne_def]
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  have hg_eq : ∀ t : ℝ, ((‖resonatorPoly a X t‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ I ×ˢ I, (a p.1 * star (a p.2)) *
        Complex.exp (Complex.I * (t : ℂ) * Real.log ((p.2 : ℝ) / (p.1 : ℝ))) := fun t ↦ by
    rw [norm_resonatorPoly_sq_eq_sum, Finset.sum_product]
  have huv : ∀ p ∈ I ×ˢ I, 1 ≤ p.2 ∧ 1 ≤ p.1 := fun p hp ↦ by
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp; exact ⟨hp.2.1, hp.1.1⟩
  have hmain := integral_mul_smoothResonanceWindow_eq_sum_fourier (I ×ˢ I)
    (fun p ↦ a p.1 * star (a p.2)) Prod.snd Prod.fst huv hg_eq hT
  rw [hmain, Finset.sum_product]

/-- Quantitative rapid-decay error estimate for the first weighted resonance moment: for
`0 < δ < 1` and `k : ℕ`, there exists `C > 0` (uniform in `a` and `T ≥ 1`) such that with
`X = T ^ (1 - 2 * δ / 3)`, the off-diagonal error in `momentOne a X T` is bounded by
`C / T ^ k` times the diagonal main term. -/
theorem abs_momentOne_sub_diag_le_decay {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    ∃ C > 0, ∀ (a : ℕ → ℂ) (T : ℝ), 1 ≤ T →
      let X := T ^ (1 - 2 * δ / 3)
      |momentOne a X T -
          T * (smoothResonanceFourier 0).re * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2| ≤
        C / T ^ k *
          (T * (smoothResonanceFourier 0).re * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2) := by
  let ν : ℕ := ⌈((k : ℝ) + 1) / (2 * δ / 3)⌉₊
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_smoothResonanceFourier_le_div_pow ν
  refine ⟨4 * C₀, by positivity, fun a T hT ↦ ?_⟩; dsimp only
  set X : ℝ := T ^ (1 - 2 * δ / 3)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hT (by linarith))
  have hX_le_T : X ≤ T := rpow_le_self_of_one_le hT (by linarith)
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  let c₀ : ℝ := (smoothResonanceFourier 0).re
  have hc0 : smoothResonanceFourier 0 = (c₀ : ℂ) := smoothResonanceFourier_zero_eq_re
  have hdiag : (T : ℂ) * ∑ a₁ ∈ I, ∑ a₂ ∈ I,
      (if a₁ = a₂ then a a₁ * star (a a₂) * smoothResonanceFourier 0 else 0) =
      ((T * c₀ * ∑ n ∈ I, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ a₁ ∈ I, (∑ a₂ ∈ I,
        if a₁ = a₂ then a a₁ * star (a a₂) * smoothResonanceFourier 0 else 0) =
        ((‖a a₁‖ ^ 2 : ℝ) : ℂ) * (c₀ : ℂ) := fun a₁ ha₁ ↦ by
      rw [Finset.sum_ite_eq, ite_eq_left ha₁, Complex.ofReal_pow, ← Complex.mul_conj',
        Complex.star_def, hc0]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]; ring
  have hsplit : ((momentOne a X T : ℝ) : ℂ) - ((T * c₀ * ∑ n ∈ I, ‖a n‖ ^ 2 : ℝ) : ℂ) =
      (T : ℂ) * ∑ a₁ ∈ I, ∑ a₂ ∈ I, (if a₁ ≠ a₂ then
          a a₁ * star (a a₂) * smoothResonanceFourier (T * Real.log ((a₁ : ℝ) / (a₂ : ℝ)))
        else 0) := by
    rw [momentOne_eq_fourier_sum a X hT_pos, ← hdiag, ← mul_sub]; congr 1; dsimp only [I]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have ha₁0 : (a₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha₁).1; omega)
    by_cases h12 : a₁ = a₂
    · subst h12; simp [ha₁0]
    · simp [h12]
  rw [show |momentOne a X T - T * c₀ * ∑ n ∈ I, ‖a n‖ ^ 2| =
      ‖((momentOne a X T : ℝ) : ℂ) - ((T * c₀ * ∑ n ∈ I, ‖a n‖ ^ 2 : ℝ) : ℂ)‖ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
    hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]
  have hT_div_X : T / X = T ^ (2 * δ / 3) := by
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [show X = T ^ (1 - 2 * δ / 3) from rfl, ← Real.rpow_sub hT_pos]; congr 1; ring
  have hpow_ge : T ^ ((k : ℝ) + 1) ≤ (T ^ (2 * δ / 3)) ^ ν := by
    have hmul_le : (k : ℝ) + 1 ≤ (ν : ℝ) * (2 * δ / 3) :=
      (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    calc
      _ ≤ T ^ ((ν : ℝ) * (2 * δ / 3)) := Real.rpow_le_rpow_of_exponent_le hT hmul_le
      _ = (T ^ (2 * δ / 3)) ^ ν := by rw [mul_comm, Real.rpow_mul hT_pos.le, Real.rpow_natCast]
  have hterm_le : ∀ a₁ ∈ I, ∀ a₂ ∈ I, ‖if a₁ ≠ a₂ then a a₁ * star (a a₂) *
      smoothResonanceFourier (T * Real.log ((a₁ : ℝ) / (a₂ : ℝ))) else 0‖ ≤
      ‖a a₁‖ * ‖a a₂‖ * (C₀ / T ^ ((k : ℝ) + 1)) := fun a₁ ha₁ a₂ ha₂ ↦ by
    by_cases h12 : a₁ = a₂
    · simp only [ne_eq, h12, not_true_eq_false, ↓reduceIte, norm_zero]; positivity
    · rw [ite_eq_left h12, norm_mul, norm_mul, norm_star]
      have ha₁_icc := Finset.mem_Icc.mp ha₁; have ha₂_icc := Finset.mem_Icc.mp ha₂
      have hlog_ge : 1 / X ≤ |Real.log ((a₁ : ℝ) / (a₂ : ℝ))| :=
        abs_log_div_ge_inv_of_ne ha₁_icc.1 ha₂_icc.1
          ((Nat.cast_le.mpr ha₁_icc.2).trans (Nat.floor_le hX_pos.le))
          ((Nat.cast_le.mpr ha₂_icc.2).trans (Nat.floor_le hX_pos.le)) h12
      have hfreq_ge : T ^ (2 * δ / 3) ≤ |T * Real.log ((a₁ : ℝ) / (a₂ : ℝ))| := by
        rw [abs_mul, abs_of_pos hT_pos, ← hT_div_X, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hlog_ge hT_pos.le
      have hT_rpow_pos : 0 < T ^ (2 * δ / 3) := Real.rpow_pos_of_pos hT_pos _
      have hdecay := hC₀ (T * Real.log ((a₁ : ℝ) / (a₂ : ℝ)))
        (abs_pos.mp (lt_of_lt_of_le hT_rpow_pos hfreq_ge))
      exact mul_le_mul_of_nonneg_left (hdecay.trans (div_le_div_of_nonneg_left hC₀_pos.le
        (Real.rpow_pos_of_pos hT_pos _)
        (hpow_ge.trans (pow_le_pow_left₀ hT_rpow_pos.le hfreq_ge ν))))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum_bound : ‖∑ a₁ ∈ I, ∑ a₂ ∈ I, if a₁ ≠ a₂ then a a₁ * star (a a₂) *
      smoothResonanceFourier (T * Real.log ((a₁ : ℝ) / (a₂ : ℝ))) else 0‖ ≤
      (∑ n ∈ I, ‖a n‖) ^ 2 * (C₀ / T ^ ((k : ℝ) + 1)) := by
    refine (((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)).trans
      (Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.sum_le_sum fun a₂ ha₂ ↦
        hterm_le a₁ ha₁ a₂ ha₂)).trans_eq ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
  have hcs := sum_Icc_norm_sq_le_X_mul hX_pos.le fun n ↦ ‖a n‖
  have hc0_le : (1 : ℝ) ≤ 4 * c₀ := by linarith [one_fourth_le_smoothResonanceFourier_zero_re]
  calc
    T * _ ≤ T * ((∑ n ∈ I, ‖a n‖) ^ 2 * (C₀ / T ^ ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hsum_bound hT_pos.le
    _ ≤ T * ((X * ∑ n ∈ I, ‖a n‖ ^ 2) * (C₀ / T ^ ((k : ℝ) + 1))) := by gcongr
    _ ≤ T * ((T * ∑ n ∈ I, ‖a n‖ ^ 2) * (C₀ / T ^ ((k : ℝ) + 1))) := by gcongr
    _ = (C₀ / T ^ k) * (T * 1 * ∑ n ∈ I, ‖a n‖ ^ 2) := by
        rw [Real.rpow_add hT_pos, Real.rpow_natCast, Real.rpow_one]; field_simp [hT_pos.ne']
    _ ≤ (C₀ / T ^ k) * (T * (4 * c₀) * ∑ n ∈ I, ‖a n‖ ^ 2) := by gcongr
    _ = (4 * C₀) / T ^ k * (T * c₀ * ∑ n ∈ I, ‖a n‖ ^ 2) := by ring

/-- First moment asymptotic: for `0 < δ < 1`, there exists `C > 0` such that uniformly for
`T ≥ 1` and `a : ℕ → ℂ` with `X = T ^ (1 - 2 * δ / 3)`,
`|momentOne a X T - T * (smoothResonanceFourier 0).re * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2| ≤
C / T * (T * (smoothResonanceFourier 0).re * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2)`. -/
theorem abs_momentOne_sub_diag_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ (a : ℕ → ℂ) (T : ℝ), 1 ≤ T →
      let X := T ^ (1 - 2 * δ / 3)
      |momentOne a X T -
          T * (smoothResonanceFourier 0).re * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2| ≤
        C / T *
          (T * (smoothResonanceFourier 0).re * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2) := by
  simpa only [pow_one] using abs_momentOne_sub_diag_le_decay hδ0 hδ1 1

end FirstMoment

/-! ### 3. Second Moment Fourier Split, Off-Diagonal Bound, Diagonal Trick, and Ratio -/

section SecondMoment

/-- Exact complex Fourier expansion of the second weighted resonance moment for `1 ≤ N` and
`0 < T`. -/
theorem momentTwo_eq_fourier_sum (f : ArithmeticFunction ℂ) {N : ℕ} (hN : 1 ≤ N)
    (a : ℕ → ℂ) (X : ℝ) {T : ℝ} (hT : 0 < T) :
    ((momentTwo f N a X T : ℝ) : ℂ) =
      ((T : ℂ) / (N : ℂ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
            f n * star (f m) * a p * star (a q) *
              smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ))) := by
  rw [momentTwo_def]
  have hmain := integral_double_sum_mul_double_sum_window (Finset.Icc 1 N) (Finset.Icc 1 ⌊X⌋₊)
    (fun _ hm ↦ (Finset.mem_Icc.mp hm).1) ((N : ℂ)⁻¹)
    (fun p q ↦ a p * star (a q)) (fun m n ↦ f n * star (f m))
    (fun _ q ↦ q) (fun p _ ↦ p)
    (fun p hp q hq ↦ ⟨(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hp).1⟩)
    (fun t ↦ norm_resonatorPoly_sq_eq_sum a X t)
    (fun t ↦ norm_multDirichletPoly_sq_eq_sum f hN t) hT
  rw [hmain, ← div_eq_mul_inv]
  congr 1; simp only [mul_assoc]

/-- Decomposition of `momentTwo_eq_fourier_sum` into diagonal (`m * p = n * q`, factoring out
`smoothResonanceFourier 0`) and off-diagonal (`m * p ≠ n * q`) sums. -/
theorem momentTwo_eq_diag_add_offDiag (f : ArithmeticFunction ℂ) {N : ℕ} (hN : 1 ≤ N)
    (a : ℕ → ℂ) (X : ℝ) {T : ℝ} (hT : 0 < T) :
    ((momentTwo f N a X T : ℝ) : ℂ) =
      ((T : ℂ) / (N : ℂ)) * smoothResonanceFourier 0 *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
            (if m * p = n * q then f n * star (f m) * a p * star (a q) else 0) +
      ((T : ℂ) / (N : ℂ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
            (if m * p ≠ n * q then
              f n * star (f m) * a p * star (a q) *
                smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))
            else 0) := by
  rw [momentTwo_eq_fourier_sum f hN a X hT]
  let J : Finset ℕ := Finset.Icc 1 N
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  have hsum_split :
      ∑ m ∈ J, ∑ n ∈ J, ∑ p ∈ I, ∑ q ∈ I, f n * star (f m) * a p * star (a q) *
          smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ))) =
      (∑ m ∈ J, ∑ n ∈ J, ∑ p ∈ I, ∑ q ∈ I,
          if m * p = n * q then f n * star (f m) * a p * star (a q) else 0) *
          smoothResonanceFourier 0 +
        ∑ m ∈ J, ∑ n ∈ J, ∑ p ∈ I, ∑ q ∈ I, if m * p ≠ n * q then f n * star (f m) * a p *
          star (a q) * smoothResonanceFourier
            (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ))) else 0 := by
    have hpt : ∀ m ∈ J, ∀ n ∈ J, ∀ p ∈ I, ∀ q ∈ I,
        f n * star (f m) * a p * star (a q) *
          smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ))) =
        (if m * p = n * q then f n * star (f m) * a p * star (a q) else 0) *
          smoothResonanceFourier 0 +
        (if m * p ≠ n * q then f n * star (f m) * a p * star (a q) *
          smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))
        else 0) := fun m _ n hn p _ q hq ↦ by
      have hnq0 : ((n * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.mul_pos (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hq).1).ne'
      by_cases heq : m * p = n * q
      · rw [ite_eq_left heq, ite_eq_right (not_not.mpr heq), add_zero, heq, div_self hnq0,
          Real.log_one, mul_zero]
      · rw [ite_eq_right heq, zero_mul, zero_add, ite_eq_left heq]
    calc
      _ = ∑ m ∈ J, ∑ n ∈ J, ∑ p ∈ I, ∑ q ∈ I, _ := Finset.sum_congr rfl fun m hm ↦
          Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun p hp ↦
          Finset.sum_congr rfl fun q hq ↦ hpt m hm n hn p hp q hq
      _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsum_split, mul_add]; ring

/-- Off-diagonal bound for `momentTwo`: for `0 < δ < 1`, there exists `C > 0` such that
uniformly for `f ∈ steinhausFamily`, `1 ≤ N`, `T ≥ N ^ (2 / δ)`, and `a : ℕ → ℂ` with
`X = T ^ (1 - 2 * δ / 3)`, the off-diagonal sum in `momentTwo` has norm at most
`C * T ^ (-7 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2`. -/
theorem norm_momentTwo_offDiag_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ f ∈ steinhausFamily, ∀ {N : ℕ}, 1 ≤ N →
      ∀ {T : ℝ}, (N : ℝ) ^ (2 / δ) ≤ T → ∀ (a : ℕ → ℂ),
        let X := T ^ (1 - 2 * δ / 3)
        ‖((T : ℂ) / (N : ℂ)) *
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
              (if m * p ≠ n * q then
                f n * star (f m) * a p * star (a q) *
                  smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))
              else 0)‖ ≤
          C * T ^ (-7 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖a n‖ ^ 2 := by
  let ν : ℕ := ⌈(10 : ℝ) / (δ / 6)⌉₊
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_smoothResonanceFourier_le_div_pow ν
  refine ⟨C₀, hC₀_pos, fun f hf N hN T hTN a ↦ ?_⟩
  dsimp only
  set X : ℝ := T ^ (1 - 2 * δ / 3)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have hT_ge1 : 1 ≤ T := (Real.one_le_rpow hN_ge1 (by positivity)).trans hTN
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hN_le_rpow : (N : ℝ) ≤ T ^ (δ / 2) :=
    (rpow_div_rpow_cancel hN_pos.le hδ0).symm ▸
      Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hTN (by positivity)
  have hN_le_T : (N : ℝ) ≤ T := hN_le_rpow.trans (rpow_le_self_of_one_le hT_ge1 (by linarith))
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hT_ge1 (by linarith))
  have hX_le_T : X ≤ T := rpow_le_self_of_one_le hT_ge1 (by linarith)
  have hpow_ge : T ^ (10 : ℝ) ≤ (T ^ (δ / 6)) ^ ν := by
    have hmul_le : (10 : ℝ) ≤ (ν : ℝ) * (δ / 6) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    calc
      _ ≤ T ^ ((ν : ℝ) * (δ / 6)) := Real.rpow_le_rpow_of_exponent_le hT_ge1 hmul_le
      _ = (T ^ (δ / 6)) ^ ν := by rw [mul_comm, Real.rpow_mul hT_pos.le, Real.rpow_natCast]
  let J : Finset ℕ := Finset.Icc 1 N; let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  have hterm_le : ∀ m ∈ J, ∀ n ∈ J, ∀ p ∈ I, ∀ q ∈ I,
      ‖if m * p ≠ n * q then f n * star (f m) * a p * star (a q) *
          smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))
        else 0‖ ≤ ‖a p‖ * ‖a q‖ * (C₀ * T ^ (-10 : ℝ)) := fun m hm n hn p hp q hq ↦ by
    by_cases hneq : m * p = n * q
    · simp only [ne_eq, hneq, not_true_eq_false, ↓reduceIte, norm_zero]; positivity
    · rw [ite_eq_left hneq, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star]
      have hm_icc := Finset.mem_Icc.mp hm; have hn_icc := Finset.mem_Icc.mp hn
      have hp_icc := Finset.mem_Icc.mp hp; have hq_icc := Finset.mem_Icc.mp hq
      rw [(mem_steinhausFamily_iff.mp hf).norm_eq_one hn_icc.1,
        (mem_steinhausFamily_iff.mp hf).norm_eq_one hm_icc.1, one_mul, one_mul]
      have hmp_le : ((m * p : ℕ) : ℝ) ≤ (N : ℝ) * X := by
        push_cast; exact mul_le_mul (Nat.cast_le.mpr hm_icc.2)
          ((Nat.cast_le.mpr hp_icc.2).trans (Nat.floor_le hX_pos.le)) (Nat.cast_nonneg _) hN_pos.le
      have hnq_le : ((n * q : ℕ) : ℝ) ≤ (N : ℝ) * X := by
        push_cast; exact mul_le_mul (Nat.cast_le.mpr hn_icc.2)
          ((Nat.cast_le.mpr hq_icc.2).trans (Nat.floor_le hX_pos.le)) (Nat.cast_nonneg _) hN_pos.le
      have hlog_ge := abs_log_div_ge_inv_of_ne (Nat.mul_pos hm_icc.1 hp_icc.1)
        (Nat.mul_pos hn_icc.1 hq_icc.1) hmp_le hnq_le hneq
      have hT_div_X : T / X = T ^ (2 * δ / 3) := by
        conv_lhs => lhs; rw [← Real.rpow_one T]
        rw [show X = T ^ (1 - 2 * δ / 3) from rfl, ← Real.rpow_sub hT_pos]; congr 1; ring
      have hT_div_NX : T ^ (δ / 6) ≤ T / ((N : ℝ) * X) := by
        calc
          _ = T ^ (2 * δ / 3) / T ^ (δ / 2) := by rw [← Real.rpow_sub hT_pos]; congr 1; ring
          _ ≤ T ^ (2 * δ / 3) / (N : ℝ) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hT_pos.le _) hN_pos hN_le_rpow
          _ = T / ((N : ℝ) * X) := by rw [← hT_div_X, div_div, mul_comm X (N : ℝ)]
      have hfreq_ge : T ^ (δ / 6) ≤ |T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ))| := by
        rw [abs_mul, abs_of_pos hT_pos]
        exact hT_div_NX.trans
          (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlog_ge hT_pos.le)
      have hT_rpow_pos : 0 < T ^ (δ / 6) := Real.rpow_pos_of_pos hT_pos _
      have hdecay := hC₀ (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))
        (abs_pos.mp (lt_of_lt_of_le hT_rpow_pos hfreq_ge))
      have hfourier_le : ‖smoothResonanceFourier
          (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))‖ ≤ C₀ * T ^ (-10 : ℝ) := by
        rw [Real.rpow_neg hT_pos.le, ← div_eq_mul_inv]
        exact hdecay.trans (div_le_div_of_nonneg_left hC₀_pos.le (Real.rpow_pos_of_pos hT_pos _)
          (hpow_ge.trans (pow_le_pow_left₀ hT_rpow_pos.le hfreq_ge ν)))
      exact mul_le_mul_of_nonneg_left hfourier_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum_bound : ‖∑ m ∈ J, ∑ n ∈ J, ∑ p ∈ I, ∑ q ∈ I, if m * p ≠ n * q then
      f n * star (f m) * a p * star (a q) *
        smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))
      else 0‖ ≤ (N : ℝ) * (N : ℝ) * (∑ n ∈ I, ‖a n‖) ^ 2 * (C₀ * T ^ (-10 : ℝ)) := by
    refine ((norm_sum4_le J J I I _).trans (Finset.sum_le_sum fun m hm ↦
      Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun p hp ↦
      Finset.sum_le_sum fun q hq ↦ hterm_le m hm n hn p hp q hq)).trans_eq ?_
    simp only [Finset.sum_const, show J.card = N by simp [J], nsmul_eq_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
  have hcs := sum_Icc_norm_sq_le_X_mul hX_pos.le fun n ↦ ‖a n‖
  have hnorm_pref : ‖(T : ℂ) / (N : ℂ)‖ = T / (N : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hT_pos hN_pos)]
  rw [norm_mul, hnorm_pref]
  calc
    (T / (N : ℝ)) * _ ≤ (T / (N : ℝ)) *
        ((N : ℝ) * (N : ℝ) * (∑ n ∈ I, ‖a n‖) ^ 2 * (C₀ * T ^ (-10 : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum_bound (div_nonneg hT_pos.le hN_pos.le)
    _ ≤ (T / (N : ℝ)) * ((N : ℝ) * (N : ℝ) * (X * ∑ n ∈ I, ‖a n‖ ^ 2) * (C₀ * T ^ (-10 : ℝ))) := by
        gcongr
    _ = C₀ * (T * (N : ℝ) * X * T ^ (-10 : ℝ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by field_simp [hN_pos.ne']
    _ ≤ C₀ * (T * T * T * T ^ (-10 : ℝ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by gcongr
    _ = C₀ * T ^ (-7 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
        rw [show T * T * T = T ^ (3 : ℝ) by
            rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring,
          ← Real.rpow_add hT_pos]; norm_num

/-- Diagonal trick for tilted resonator weights: when `f ∈ steinhausFamily` and
`a n = star (f n) * (r n : ℂ)`, the diagonal term in `momentTwo` eliminates `f` completely. -/
theorem momentTwo_diag_eq_of_tilted {f : ArithmeticFunction ℂ} (hf : f ∈ steinhausFamily)
    (r : ℕ → ℝ) (N : ℕ) (X T : ℝ) :
    let a : ℕ → ℂ := fun n ↦ star (f n) * (r n : ℂ)
    ((T : ℂ) / (N : ℂ)) * smoothResonanceFourier 0 *
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
          (if m * p = n * q then f n * star (f m) * a p * star (a q) else 0) =
      ((T / (N : ℝ) * (smoothResonanceFourier 0).re *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
            (if m * p = n * q then r p * r q else 0) : ℝ) : ℂ) := by
  intro a; let hf_cm := mem_steinhausFamily_iff.mp hf
  have hsum : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 ⌊X⌋₊,
      ∑ q ∈ Finset.Icc 1 ⌊X⌋₊, (if m * p = n * q then f n * star (f m) * a p * star (a q) else 0) =
      ((∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 ⌊X⌋₊,
        ∑ q ∈ Finset.Icc 1 ⌊X⌋₊, (if m * p = n * q then r p * r q else 0) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases heq : m * p = n * q
    · rw [ite_eq_left heq, ite_eq_left heq]
      have hmp1 : 1 ≤ m * p := Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hp).1
      have ha_q : star (a q) = (r q : ℂ) * f q := by
        dsimp only [a]; rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      have hprod_one : f n * star (f m) * star (f p) * f q = 1 := by
        calc
          _ = (f n * f q) * (star (f m) * star (f p)) := by ring
          _ = f (n * q) * star (f (m * p)) := by
              rw [hf_cm.map_mul n q, ← star_mul, mul_comm (f p) (f m), hf_cm.map_mul m p]
          _ = star (f (m * p)) * f (m * p) := by rw [heq, mul_comm]
          _ = 1 := hf_cm.conj_mul_self_eq_one hmp1
      rw [show a p = star (f p) * (r p : ℂ) from rfl, ha_q, Complex.ofReal_mul,
        show f n * star (f m) * (star (f p) * (r p : ℂ)) * ((r q : ℂ) * f q) =
          (f n * star (f m) * star (f p) * f q) * ((r p : ℂ) * (r q : ℂ)) by ring,
        hprod_one, one_mul]
    · rw [ite_eq_right heq, ite_eq_right heq, Complex.ofReal_zero]
  conv_lhs => rw [hsum, smoothResonanceFourier_zero_eq_re]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]

/-- Ratio asymptotic for `momentTwo / momentOne`: for `0 < δ < 1`,
there exist `T₀ ≥ 1` and `C > 0` such that uniformly for `f ∈ steinhausFamily`, `1 ≤ N`,
`T ≥ max T₀ (N ^ (2 / δ))`, and nonnegative `r : ℕ → ℝ` with positive truncated `L^2` sum,
`0 < momentOne a X T` and the ratio `momentTwo f N a X T / momentOne a X T` matches the
diagonal ratio within `C / T`. -/
theorem abs_momentTwo_div_momentOne_sub_diag_ratio_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∀ {f : ArithmeticFunction ℂ}, f ∈ steinhausFamily →
      ∀ {N : ℕ}, 1 ≤ N → ∀ {T : ℝ}, T₀ ≤ T → (N : ℝ) ^ (2 / δ) ≤ T →
        ∀ (r : ℕ → ℝ), (∀ n : ℕ, 0 ≤ r n) →
          0 < ∑ n ∈ Finset.Icc 1 ⌊T ^ (1 - 2 * δ / 3)⌋₊, (r n) ^ 2 →
            let X := T ^ (1 - 2 * δ / 3)
            let a := fun n ↦ star (f n) * (r n : ℂ)
            0 < momentOne a X T ∧
              |momentTwo f N a X T / momentOne a X T -
                ((1 / (N : ℝ)) * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
                  ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ∑ q ∈ Finset.Icc 1 ⌊X⌋₊,
                    if m * p = n * q then r p * r q else 0) /
                  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (r n) ^ 2| ≤ C / T := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_momentOne_sub_diag_le_decay hδ0 hδ1 2
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_momentTwo_offDiag_le hδ0 hδ1
  refine ⟨max 1 (2 * C₁), le_max_left _ _, 4 * C₂ + C₁, by positivity, ?_⟩
  intro f hf N hN T hT₀ hTN r hr_nn hr_pos
  dsimp only
  set X : ℝ := T ^ (1 - 2 * δ / 3)
  let a : ℕ → ℂ := fun n ↦ star (f n) * (r n : ℂ)
  have hT_ge1 : 1 ≤ T := (le_max_left 1 (2 * C₁)).trans hT₀
  have h2C₁_le_T : 2 * C₁ ≤ T := (le_max_right 1 (2 * C₁)).trans hT₀
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  set S : ℝ := ∑ n ∈ I, (r n) ^ 2
  have ha_sq : ∑ n ∈ I, ‖a n‖ ^ 2 = S := Finset.sum_congr rfl fun n hn ↦ by
    dsimp only [a]
    rw [norm_mul, norm_star, (mem_steinhausFamily_iff.mp hf).norm_eq_one (Finset.mem_Icc.mp hn).1,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr_nn n)]
  set c₀ : ℝ := (smoothResonanceFourier 0).re
  have hc₀_ge : (1 / 4 : ℝ) ≤ c₀ := one_fourth_le_smoothResonanceFourier_zero_re
  have hc₀_pos : 0 < c₀ := smoothResonanceFourier_zero_pos
  set M₁_diag : ℝ := T * c₀ * S
  have hM₁_diag_pos : 0 < M₁_diag := mul_pos (mul_pos hT_pos hc₀_pos) hr_pos
  have hM₁_err := hC₁ a T hT_ge1; dsimp only at hM₁_err; rw [ha_sq] at hM₁_err
  have hC₁_div_half : C₁ / T ^ 2 ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left hC₁_pos.le hT_pos (by nlinarith : T ≤ T ^ 2)).trans
      ((div_le_iff₀ hT_pos).mpr (by linarith))
  have hm₁_pos : 0 < momentOne a X T := by
    have hlow : M₁_diag - (C₁ / T ^ 2) * M₁_diag ≤ momentOne a X T := by
      linarith [(abs_sub_le_iff.mp hM₁_err).2]
    have hpos_half : 0 < (1 / 2 : ℝ) * M₁_diag := by positivity
    exact lt_of_lt_of_le hpos_half (le_trans (by nlinarith) hlow)
  refine ⟨hm₁_pos, ?_⟩
  set D_sum : ℝ := ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    ∑ p ∈ I, ∑ q ∈ I, if m * p = n * q then r p * r q else 0
  set D_num : ℝ := (1 / (N : ℝ)) * D_sum
  set M₂_diag : ℝ := T * c₀ * D_num
  have hM₂_err : |momentTwo f N a X T - M₂_diag| ≤ C₂ * T ^ (-7 : ℝ) * S := by
    have hsplit := momentTwo_eq_diag_add_offDiag f hN a X hT_pos
    have hdiag := momentTwo_diag_eq_of_tilted hf r N X T; dsimp only at hdiag
    rw [hdiag, show T / (N : ℝ) * c₀ * D_sum = M₂_diag by dsimp only [M₂_diag, D_num]; ring]
      at hsplit
    have hoff_eq : ((momentTwo f N a X T - M₂_diag : ℝ) : ℂ) = ((T : ℂ) / (N : ℂ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ I, ∑ q ∈ I, if m * p ≠ n * q then
          f n * star (f m) * a p * star (a q) *
            smoothResonanceFourier (T * Real.log (((m * p : ℕ) : ℝ) / ((n * q : ℕ) : ℝ)))
        else 0 := by rw [Complex.ofReal_sub, hsplit]; ring
    rw [show |momentTwo f N a X T - M₂_diag| = ‖((momentTwo f N a X T - M₂_diag : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs], hoff_eq]
    have hoff_bound := hC₂ f hf hN hTN a; dsimp only at hoff_bound; rwa [ha_sq] at hoff_bound
  have hm₂_div_m₁_nn : 0 ≤ momentTwo f N a X T / momentOne a X T :=
    div_nonneg (momentTwo_nonneg f N a X T) hm₁_pos.le
  have hm₂_div_m₁_le : momentTwo f N a X T / momentOne a X T ≤ T ^ (δ / 2) := by
    have hsup_le : sSup ((fun t : ℝ ↦ ‖multDirichletPoly f N t‖) '' Set.Icc (-T) T) ≤
        (N : ℝ).sqrt := csSup_le ((Set.nonempty_Icc.mpr (by linarith)).image _) fun _ ⟨t, _, hEq⟩ ↦
      hEq ▸ norm_multDirichletPoly_le hf N t
    have hm₂_le : momentTwo f N a X T ≤ (N : ℝ) * momentOne a X T :=
      (momentTwo_le_sup_sq_mul_momentOne f N a X hT_pos).trans <| (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sSup_norm_multDirichletPoly_nonneg f N hT_pos) hsup_le 2)
        (momentOne_nonneg a X T)).trans_eq (by rw [Real.sq_sqrt hN_pos.le])
    have hN_le_rpow : (N : ℝ) ≤ T ^ (δ / 2) := (rpow_div_rpow_cancel hN_pos.le hδ0).symm ▸
      Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hTN (by positivity)
    exact ((div_le_iff₀ hm₁_pos).mpr hm₂_le).trans hN_le_rpow
  have hdiff_id : momentTwo f N a X T / momentOne a X T - D_num / S =
      (momentTwo f N a X T - M₂_diag) / M₁_diag +
        (momentTwo f N a X T / momentOne a X T) * ((M₁_diag - momentOne a X T) / M₁_diag) := by
    have hD_eq : D_num / S = M₂_diag / M₁_diag := by
      dsimp only [M₂_diag, M₁_diag]; field_simp [hT_pos.ne', hc₀_pos.ne']
    rw [hD_eq]; field_simp [hm₁_pos.ne', hM₁_diag_pos.ne']; ring
  have hterm1 : |(momentTwo f N a X T - M₂_diag) / M₁_diag| ≤ 4 * C₂ / T := by
    rw [abs_div, abs_of_pos hM₁_diag_pos]
    have hC₂_div : C₂ / c₀ ≤ 4 * C₂ := (div_le_iff₀ hc₀_pos).mpr (by nlinarith)
    have hT_pow : T ^ (-7 : ℝ) / T ≤ 1 / T := div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (-7 : ℝ) ≤ 0)).trans_eq
        (Real.rpow_zero T)) hT_pos.le
    calc
      _ ≤ (C₂ * T ^ (-7 : ℝ) * S) / (T * c₀ * S) :=
          div_le_div_of_nonneg_right hM₂_err hM₁_diag_pos.le
      _ = (C₂ / c₀) * (T ^ (-7 : ℝ) / T) := by field_simp [hr_pos.ne', hT_pos.ne', hc₀_pos.ne']
      _ ≤ (4 * C₂) * (1 / T) := mul_le_mul hC₂_div hT_pow (by positivity) (by positivity)
      _ = 4 * C₂ / T := by ring
  have hterm2 : |(momentTwo f N a X T / momentOne a X T) *
      ((M₁_diag - momentOne a X T) / M₁_diag)| ≤ C₁ / T := by
    rw [abs_mul, abs_of_nonneg hm₂_div_m₁_nn, abs_div, abs_of_pos hM₁_diag_pos, abs_sub_comm]
    calc
      _ ≤ T ^ (δ / 2) * (C₁ / T ^ 2) := mul_le_mul hm₂_div_m₁_le
          ((div_le_iff₀ hM₁_diag_pos).mpr hM₁_err) (by positivity) (Real.rpow_nonneg hT_pos.le _)
      _ = C₁ * (T ^ (δ / 2) / T ^ (2 : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = C₁ * T ^ (δ / 2 - 2) := by rw [← Real.rpow_sub hT_pos]
      _ ≤ C₁ * T ^ (-1 : ℝ) := by gcongr; linarith
      _ = C₁ / T := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [hdiff_id]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

end SecondMoment

end Papers.arxiv_2303_06739
