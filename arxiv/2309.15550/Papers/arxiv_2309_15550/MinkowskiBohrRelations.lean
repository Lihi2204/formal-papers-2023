module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Himadri Halder, Subhadip
   Pal, "Arithmetic Bohr radius for the Minkowski space", arXiv:2309.15550,
   https://arxiv.org/abs/2309.15550, DOI: https://doi.org/10.1515/forum-2023-0425. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15550.HomogeneousAndScaling

import PaperLib.Analysis.Complex.PositiveRealPart

/-!
# Relations Between Arithmetic and Powered Bohr Radii on Minkowski Balls

This module formalizes Theorem 2.1 of Allu, Halder, and Pal (`arXiv:2309.15550v3`, Section 2),
establishing the lower bound $A_p(B_{\ell^n_q}) \ge H^n_p(B_{\ell^n_q}) / n^{1/q}$ for all
$1 \le n$, $1 \le p < \infty$, and $1 \le q \le \infty$, exact equality in dimension $n = 1$
and when $p \ge 2$, $q = \infty$, and a counterexample at $n = 2, p = 2, q = 1$ refuting
equality for $p > 1$.

## Main declarations

* `Papers.«arxiv-2309.15550».arithmeticBohrRadius_lpUnitBall_ofReal_ge`,
  `Papers.«arxiv-2309.15550».arithmeticBohrRadius_lpUnitBall_top_ge`: unconditional lower bound
  $A_p(B_{\ell^n_q}) \ge H^n_p(B_{\ell^n_q}) / n^{1/q}$ for all $1 \le n$, $1 \le p < \infty$,
  and $1 \le q \le \infty$.
* `Papers.«arxiv-2309.15550».arithmeticBohrRadius_lpUnitBall_fin_one_eq`,
  `Papers.«arxiv-2309.15550».arithmeticBohrRadius_lpUnitBall_top_of_two_le_eq`: exact identity
  $A_p(B_{\ell^n_q}) = H^n_p(B_{\ell^n_q}) / n^{1/q}$ in dimension $n = 1$ (for all $p \ge 1$,
  $1 \le q \le \infty$) and for $p \ge 2$, $q = \infty$ (for all $n \ge 1$).
* `Papers.«arxiv-2309.15550».thm_2_2_counterexample_p_two`,
  `Papers.«arxiv-2309.15550».thm_2_2_proof_step_counterexample`: compiling counterexample at
  $n = 2, p = 2, q = 1$ showing
  $A_2(B_{\ell^2_1}) \ge 34/100 > \sqrt{3/28} = H^2_2(B_{\ell^2_1}) / 2$
  (refuting equality in Theorem 2.1 for $p > 1$), together with a counterexample on
  $B_{\ell^2_\infty}$ to the proof's intermediate claim
  $\|u\|_1 \le \|r\|_1 \implies \mathfrak{S}_p(f, (|u_j|)) \le 1$.

## Source correspondence

In `AHP-Bohr-02.tex` (`arXiv:2309.15550v3`):

* `\label{Pal-Vasu-P4-thm-2.2}` (Theorem 2.1):
  `arithmeticBohrRadius_lpUnitBall_ofReal_ge`, `arithmeticBohrRadius_lpUnitBall_top_ge`,
  `arithmeticBohrRadius_lpUnitBall_fin_one_eq`, `arithmeticBohrRadius_lpUnitBall_top_of_two_le_eq`,
  `thm_2_2_counterexample_p_two`, `thm_2_2_proof_step_counterexample`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2309_15550

/-! ### Theorem 2.1: Lower Bound, Exact Cases, and $p > 1$ Counterexample -/

/-- Lower bound in Theorem 2.1 (`\label{Pal-Vasu-P4-thm-2.2}`) for finite `1 ≤ q < ∞`:
`H^n_p(B_{\ell^n_q}) / n^{1/q} ≤ A_p(B_{\ell^n_q})`. -/
theorem arithmeticBohrRadius_lpUnitBall_ofReal_ge {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    poweredBohrRadius p (lpUnitBall (ENNReal.ofReal q) n) / ENNReal.ofReal ((n : ℝ) ^ (1 / q)) ≤
      arithmeticBohrRadius p (lpUnitBall (ENNReal.ofReal q) n) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hlem := arithmeticBohrRadius_ge_reinhardtScaling_mul_poweredBohrRadius hn
    (isBounded_lpUnitBall hq_enn n) (nonempty_lpUnitBall (zero_lt_one.trans_le hq_enn) n)
    (isOpen_lpUnitBall hq_enn n) (isCompleteReinhardt_lpUnitBall (zero_lt_one.trans_le hq_enn) n)
    hp
  rw [reinhardtScaling_lpUnitBall_ofReal_one hn hq] at hlem
  have hscale : (n : ℝ≥0∞) ^ (1 - 1 / q) / (n : ℝ≥0∞) =
      (ENNReal.ofReal ((n : ℝ) ^ (1 / q)))⁻¹ := by
    have h1 : (n : ℝ≥0∞) ^ (1 - 1 / q) = ENNReal.ofReal ((n : ℝ) ^ (1 - 1 / q)) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_rpow_of_pos hn_pos]
    have h2 : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    have h3 : (n : ℝ) ^ (1 - 1 / q) / (n : ℝ) = ((n : ℝ) ^ (1 / q))⁻¹ := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, div_div, mul_comm ((n : ℝ) ^ (1 / q)) (n : ℝ),
        ← div_div, div_self hn_pos.ne', one_div]
    rw [h1, h2, ← ENNReal.ofReal_div_of_pos hn_pos, h3,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  rw [hscale] at hlem
  rw [div_eq_mul_inv, mul_comm]
  exact hlem

/-- Lower bound in Theorem 2.1 (`\label{Pal-Vasu-P4-thm-2.2}`) for `q = ∞`:
`H^n_p(B_{\ell^n_\infty}) ≤ A_p(B_{\ell^n_\infty})`. -/
theorem arithmeticBohrRadius_lpUnitBall_top_ge {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    poweredBohrRadius p (lpUnitBall ⊤ n) ≤ arithmeticBohrRadius p (lpUnitBall ⊤ n) := by
  have hlem := arithmeticBohrRadius_ge_reinhardtScaling_mul_poweredBohrRadius hn
    (isBounded_lpUnitBall le_top n) (nonempty_lpUnitBall ENNReal.zero_lt_top n)
    (isOpen_lpUnitBall le_top n) (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n) hp
  rw [reinhardtScaling_lpUnitBall_top_one n,
    ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) (ENNReal.natCast_ne_top n),
    one_mul] at hlem
  exact hlem

/-- Exact equality in Theorem 2.1 (`\label{Pal-Vasu-P4-thm-2.2}`) in dimension `n = 1` for all
`1 ≤ p` and `1 ≤ q ≤ ∞`: `A_p(B_{\ell^1_q}) = H^1_p(B_{\ell^1_q}) / 1^{1/q}`. -/
theorem arithmeticBohrRadius_lpUnitBall_fin_one_eq {q : ℝ≥0∞} (hq : 1 ≤ q) {p : ℝ} (hp : 1 ≤ p) :
    arithmeticBohrRadius p (lpUnitBall q 1) = poweredBohrRadius p (lpUnitBall q 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  apply le_antisymm
  · rw [arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def, poweredBohrRadius_def]
    refine sSup_le ?_; rintro _ ⟨r, hr₀, rfl, hadm⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      div_one]
    refine le_sSup ⟨r 0, hr₀ 0, rfl, fun f hf z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := hz
    have hw0 : ‖w 0‖ < 1 := norm_apply_lt_one_of_mem_lpUnitBall hq_pos hw 0
    have hz_le : ‖((r 0 : ℂ) • w) 0‖ ≤ r 0 := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg (hr₀ 0)]
      exact mul_le_of_le_one_right (hr₀ 0) hw0.le
    have hbound := hadm f hf
    rw [poweredBohrSum_le_one_iff_tsum hp_pos] at hbound ⊢
    refine le_trans (tsum_le_tsum fun α ↦ ?_) hbound
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp_pos.le
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, abs_norm,
      abs_of_nonneg (hr₀ 0)]
    gcongr
  · rcases eq_or_ne q ⊤ with rfl | hq_top
    · exact arithmeticBohrRadius_lpUnitBall_top_ge le_rfl hp
    · have hq_r : 1 ≤ q.toReal := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hq_top hq
      have h1 : (1 : ℝ) ^ (1 / q.toReal) = 1 := Real.one_rpow _
      have hge := arithmeticBohrRadius_lpUnitBall_ofReal_ge le_rfl hp hq_r
      rw [ENNReal.ofReal_toReal hq_top, Nat.cast_one, h1, ENNReal.ofReal_one, div_one] at hge
      exact hge

private lemma holomorphicTaylorCoeff_comp_single {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (lpUnitBall q n))
    (j : Fin n) (β : Fin 1 → ℕ) :
    holomorphicTaylorCoeff (fun w : Fin 1 → ℂ ↦ f (Pi.single j (w 0))) 0 β =
      holomorphicTaylorCoeff f 0 (Pi.single j (β 0)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hmaps : MapsTo (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) j (w 0))
      (lpUnitBall ⊤ 1) (lpUnitBall q n) := fun w hw ↦ by
    rw [lpUnitBall_top_eq_pi_ball] at hw
    have hw0 : ‖w 0‖ < 1 := mem_ball_zero_iff.mp (hw 0 trivial)
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · rw [lpUnitBall_top_eq_pi_ball]; intro i _
      by_cases hi : i = j
      · subst hi; simpa using hw0
      · simp [Pi.single_eq_of_ne hi]
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
      rw [← ENNReal.ofReal_toReal hq_top, mem_lpUnitBall_ofReal_iff hqr,
        Finset.sum_eq_single j]
      · simpa using Real.rpow_lt_one (norm_nonneg _) hw0 hqr
      · intro i _ hi; simp [Pi.single_eq_of_ne hi, Real.zero_rpow hqr.ne']
      · intro h; exact absurd (Finset.mem_univ j) h
  let L : (Fin 1 → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin n ↦
      if i = j then ContinuousLinearMap.proj (0 : Fin 1) else 0
  have hdiff_single : DifferentiableOn ℂ
      (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) j (w 0)) (lpUnitBall ⊤ 1) := by
    have heq : (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) j (w 0)) = ⇑L := by
      ext w i; by_cases hi : i = j
      · subst hi; simp [L]
      · simp [L, hi]
    rw [heq]; exact L.differentiable.differentiableOn
  have hdiff_g : DifferentiableOn ℂ
      (fun w : Fin 1 → ℂ ↦ f (Pi.single j (w 0))) (lpUnitBall ⊤ 1) :=
    hf.comp hdiff_single hmaps
  let embFun : (Fin 1 → ℕ) → (Fin n → ℕ) := fun γ ↦ Pi.single j (γ 0)
  have hemb_inj : Function.Injective embFun := fun γ₁ γ₂ h ↦ by
    ext i; fin_cases i
    simpa [embFun] using congr_fun h j
  have hhasSum_g : ∀ w ∈ lpUnitBall ⊤ 1,
      HasSum (fun γ : Fin 1 → ℕ ↦
        (∏ i, w i ^ γ i) • holomorphicTaylorCoeff f 0 (Pi.single j (γ 0)))
        (f (Pi.single j (w 0))) := by
    intro w hw
    have hf_sum := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_lpUnitBall hq n) (isCompleteReinhardt_lpUnitBall hq_pos n) hf (hmaps hw)
    have hsum_emb := hemb_inj.hasSum_iff
      (f := fun α : Fin n → ℕ ↦
        (∏ i, (Pi.single (M := fun _ : Fin n ↦ ℂ) j (w 0) i) ^ α i) •
          holomorphicTaylorCoeff f 0 α)
      (a := f (Pi.single j (w 0)))
    rw [← hsum_emb] at hf_sum
    · convert hf_sum using 1
      ext γ
      have hprod : (∏ i : Fin n, (Pi.single (M := fun _ : Fin n ↦ ℂ) j (w 0) i) ^ (embFun γ i)) =
          ∏ i : Fin 1, w i ^ γ i := by
        rw [Finset.prod_eq_single j]
        · simp [embFun]
        · intro i _ hi; simp [embFun, Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [Function.comp_apply, hprod]
    · intro α hnot
      have hex_ne : ∃ i : Fin n, i ≠ j ∧ α i ≠ 0 := by
        by_contra! hall
        apply hnot
        refine ⟨fun _ : Fin 1 ↦ α j, ?_⟩
        ext i; by_cases hi : i = j
        · subst hi; simp [embFun]
        · simp [embFun, Pi.single_eq_of_ne hi, hall i hi]
      obtain ⟨i, hi_ne, hi_nz⟩ := hex_ne
      have hprod0 : (∏ k : Fin n, (Pi.single (M := fun _ : Fin n ↦ ℂ) j (w 0) k) ^ α k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [Pi.single_eq_of_ne hi_ne, zero_pow hi_nz])
      rw [hprod0, zero_smul]
  have huniq := (existsUnique_hasSum_monomial_of_isCompleteReinhardt
    (nonempty_lpUnitBall ENNReal.zero_lt_top 1)
    (isOpen_lpUnitBall le_top 1)
    (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top 1)
    hdiff_g).unique
    (fun w hw ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_lpUnitBall le_top 1)
      (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top 1)
      hdiff_g hw) hhasSum_g
  exact congr_fun huniq β

/-- Exact equality in Theorem 2.1 (`\label{Pal-Vasu-P4-thm-2.2}`) for `q = ∞` and `2 ≤ p`:
`A_p(B_{\ell^n_\infty}) = H^n_p(B_{\ell^n_\infty})`. -/
theorem arithmeticBohrRadius_lpUnitBall_top_of_two_le_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 2 ≤ p) :
    arithmeticBohrRadius p (lpUnitBall ⊤ n) = poweredBohrRadius p (lpUnitBall ⊤ n) := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply le_antisymm
  · rw [poweredBohrRadius_lpUnitBall_of_two_le hn le_top hp,
      ← poweredBohrRadius_lpUnitBall_top_one hp_pos, arithmeticBohrRadius_def,
      arithmeticBohrRadiusClass_def]
    refine sSup_le ?_; rintro _ ⟨r, hr₀, rfl, hadm⟩
    have hj_le (j : Fin n) : ENNReal.ofReal (r j) ≤ poweredBohrRadius p (lpUnitBall ⊤ 1) := by
      rw [poweredBohrRadius_def]
      refine le_sSup ⟨r j, hr₀ j, rfl, fun g hg z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := hz
      let f : (Fin n → ℂ) → ℂ := fun u ↦ g (fun _ ↦ u j)
      have hmaps : MapsTo (fun u : Fin n → ℂ ↦ (fun _ : Fin 1 ↦ u j))
          (lpUnitBall ⊤ n) (lpUnitBall ⊤ 1) := fun u hu ↦ by
        rw [lpUnitBall_top_eq_pi_ball] at hu ⊢; intro _ _; exact hu j trivial
      have hf_mem : f ∈ caratheodoryClass (lpUnitBall ⊤ n) :=
        comp_mem_caratheodoryClass (by fun_prop) hmaps (by ext; simp) hg
      have hbound := hadm f hf_mem
      rw [poweredBohrSum_le_one_iff_tsum hp_pos] at hbound ⊢
      have hw0 : ‖w 0‖ < 1 := by
        rw [lpUnitBall_top_eq_pi_ball] at hw; exact mem_ball_zero_iff.mp (hw 0 trivial)
      let emb : (Fin 1 → ℕ) ↪ (Fin n → ℕ) :=
        ⟨fun α ↦ Pi.single j (α 0), fun α β h ↦ by
          ext i; fin_cases i
          simpa using congr_fun h j⟩
      have hsum_emb :
          (∑' α : Fin 1 → ℕ,
            (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 α‖ *
              ∏ i, |‖((r j : ℂ) • w) i‖| ^ α i)) ^ p) ≤
            ∑' β : Fin n → ℕ,
              (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 β‖ * ∏ i, |r i| ^ β i)) ^ p := by
        refine CompleteLattice.summable.tsum_le_tsum_of_inj emb emb.injective
          (fun _ _ ↦ bot_le) (fun α ↦ ?_) CompleteLattice.summable
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp_pos.le
        have hcoeff_eq : holomorphicTaylorCoeff f 0 (emb α) = holomorphicTaylorCoeff g 0 α := by
          have hg_eq : g = fun w : Fin 1 → ℂ ↦ f (Pi.single j (w 0)) := by
            ext w; dsimp only [f]; simp only [Pi.single_eq_same]
            congr 1; ext i; fin_cases i; rfl
          rw [hg_eq]
          exact (holomorphicTaylorCoeff_comp_single le_top
            (mem_caratheodoryClass_iff.mp hf_mem).1 j α).symm
        rw [hcoeff_eq]
        have hprod_emb : (∏ i : Fin n, |r i| ^ (emb α) i) = |r j| ^ α 0 := by
          rw [Finset.prod_eq_single j]
          · change |r j| ^ (Pi.single (M := fun _ : Fin n ↦ ℕ) j (α 0) j) = |r j| ^ α 0; simp
          · intro i _ hi
            change |r i| ^ (Pi.single (M := fun _ : Fin n ↦ ℕ) j (α 0) i) = 1
            simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ j) h
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hprod_emb,
          abs_norm, abs_of_nonneg (hr₀ j)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hle_rj : ‖((r j : ℂ) • w) 0‖ ≤ r j := by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg (hr₀ j)]
          exact mul_le_of_le_one_right (hr₀ j) hw0.le
        exact pow_le_pow_left₀ (norm_nonneg _) hle_rj _
      exact hsum_emb.trans hbound
    have hH_eq : poweredBohrRadius p (lpUnitBall ⊤ 1) =
        ENNReal.ofReal ((((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1)) ^ (1 / p)) :=
      poweredBohrRadius_lpUnitBall_top_one hp_pos
    have hH_pos : 0 < (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1)) ^ (1 / p) := by
      have h1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
      have h2 : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
      exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
    have hr_le (j : Fin n) : r j ≤ (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1)) ^ (1 / p) := by
      have h1 := hj_le j
      rw [hH_eq, ENNReal.ofReal_le_ofReal_iff hH_pos.le] at h1
      exact h1
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq hH_eq.symm
    rw [div_le_iff₀ hn_pos]
    calc
      ∑ j : Fin n, r j ≤ ∑ _ : Fin n, (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1)) ^ (1 / p) :=
        Finset.sum_le_sum fun j _ ↦ hr_le j
      _ = (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1)) ^ (1 / p) * (n : ℝ) := by
        simp [mul_comm]
  · exact arithmeticBohrRadius_lpUnitBall_top_ge hn (one_le_two.trans hp)

private lemma antidiagonalTuple_two_one :
    Finset.Nat.antidiagonalTuple 2 1 = {![1, 0], ![0, 1]} := by
  ext α
  simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two, Finset.mem_insert,
    Finset.mem_singleton, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  omega

private lemma hasSum_ofReal_geometric_mul_rel {c q : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ ↦ ENNReal.ofReal (c * q ^ (m + 1)))
      (ENNReal.ofReal (c * (q / (1 - q)))) := by
  have h1 : HasSum (fun m : ℕ ↦ c * (q ^ m * q)) (c * ((1 - q)⁻¹ * q)) :=
    ((hasSum_geometric_of_lt_one hq0 hq1).mul_right q).mul_left c
  have h2 : HasSum (fun m : ℕ ↦ c * q ^ (m + 1)) (c * (q / (1 - q))) := by
    convert h1 using 1
    · ext m; rw [pow_succ]
    · rw [div_eq_inv_mul]
  have hts : (∑' m : ℕ, ENNReal.ofReal (c * q ^ (m + 1))) =
      ENNReal.ofReal (c * (q / (1 - q))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg hc (pow_nonneg hq0 _)) h2.summable,
      h2.tsum_eq]
  rw [← hts]
  exact CompleteLattice.summable.hasSum

private lemma sum_norm_sq_le_four_on_polydisc {n : ℕ} {h : (Fin n → ℂ) → ℂ}
    (hh : h ∈ caratheodoryClass (lpUnitBall ⊤ n)) (m : ℕ) :
    (∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1), ‖holomorphicTaylorCoeff h 0 α‖ ^ 2) ≤ 4 := by
  have hfor_t : ∀ t : ℝ, 0 < t → t < 1 →
      t ^ (2 * (m + 1)) *
        (∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1), ‖holomorphicTaylorCoeff h 0 α‖ ^ 2) ≤ 4 := by
    intro t ht0 ht1
    let R : Fin n → ℝ := fun _ ↦ t
    have hsubR : (univ.pi fun j : Fin n ↦ closedBall (0 : ℂ) (R j)) ⊆ lpUnitBall ⊤ n := by
      intro z hz; rw [lpUnitBall_top_eq_pi_ball]; intro j _
      have hj : ‖z j‖ ≤ t := by simpa [R] using hz j trivial
      exact mem_ball_zero_iff.mpr (hj.trans_lt ht1)
    have hp_bd := sum_norm_sq_holomorphicTaylorCoeff_le_four (isOpen_lpUnitBall le_top n)
      (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n) hh (fun _ ↦ ht0) hsubR
      (Nat.succ_pos m)
    have hprod_R : ∀ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
        (∏ j : Fin n, R j ^ (2 * α j)) = t ^ (2 * (m + 1)) := by
      intro α hα
      have hm_sum := Finset.Nat.mem_antidiagonalTuple.mp hα
      rw [Finset.prod_pow_eq_pow_sum]
      have hexp : (∑ j : Fin n, 2 * α j) = 2 * (m + 1) := by
        rw [← Finset.mul_sum, hm_sum]
      rw [hexp]
    rw [Finset.sum_congr rfl fun α hα ↦ by rw [hprod_R α hα],
      ← Finset.sum_mul, mul_comm] at hp_bd
    exact hp_bd
  by_contra! hgt
  let S_sum := ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1), ‖holomorphicTaylorCoeff h 0 α‖ ^ 2
  have hS_pos : 0 < S_sum := lt_trans (by positivity) hgt
  have ht_lim : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ (2 * (m + 1)) * S_sum)
      atTop (𝓝 (1 ^ (2 * (m + 1)) * S_sum)) := by
    refine Tendsto.mul_const S_sum (Tendsto.pow ?_ _)
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) =
          (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) ∘ (fun k : ℕ ↦ k + 1) := by
        ext k; simp [Function.comp_apply, Nat.cast_add]; ring
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub h0
  rw [one_pow, one_mul] at ht_lim
  obtain ⟨k, hk⟩ := (ht_lim.eventually (lt_mem_nhds hgt)).exists
  have htk0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have htk1 : 1 - 1 / ((k : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
  linarith [hfor_t (1 - 1 / ((k : ℝ) + 2)) htk0 htk1]

private lemma thm_2_2_counterexample_deg1 {f : (Fin 2 → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass (lpUnitBall 1 2)) :
    (∑ α ∈ Finset.Nat.antidiagonalTuple 2 1,
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
        ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (8 * (34 / 100 : ℝ) ^ 2) := by
  rw [antidiagonalTuple_two_one, Finset.sum_pair (by decide)]
  have hslice (j₀ : Fin 2) : ‖holomorphicTaylorCoeff f 0 (Pi.single j₀ 1)‖ ≤ 2 := by
    let g : (Fin 1 → ℂ) → ℂ := fun w ↦ f (Pi.single j₀ (w 0))
    have hmaps : MapsTo (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin 2 ↦ ℂ) j₀ (w 0))
        (lpUnitBall ⊤ 1) (lpUnitBall 1 2) := fun w hw ↦ by
      rw [lpUnitBall_top_eq_pi_ball] at hw
      have hw0 : ‖w 0‖ < 1 := mem_ball_zero_iff.mp (hw 0 trivial)
      rw [mem_lpUnitBall_one_iff, Fin.sum_univ_two]
      fin_cases j₀ <;> simpa using hw0
    let L : (Fin 1 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = j₀ then ContinuousLinearMap.proj (0 : Fin 1) else 0
    have hdiff_single : DifferentiableOn ℂ
        (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin 2 ↦ ℂ) j₀ (w 0)) (lpUnitBall ⊤ 1) := by
      have heq : (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin 2 ↦ ℂ) j₀ (w 0)) = ⇑L := by
        ext w i; by_cases hi : i = j₀
        · subst hi; simp [L]
        · simp [L, hi]
      rw [heq]; exact L.differentiable.differentiableOn
    have hg_mem : g ∈ caratheodoryClass (lpUnitBall ⊤ 1) :=
      comp_mem_caratheodoryClass hdiff_single hmaps (by simp) hf
    have h1d := norm_holomorphicTaylorCoeff_fin_one_le hg_mem le_rfl
    have hcoeff_eq : holomorphicTaylorCoeff g 0 (fun _ ↦ 1) =
        holomorphicTaylorCoeff f 0 (Pi.single j₀ 1) :=
      holomorphicTaylorCoeff_comp_single le_rfl (mem_caratheodoryClass_iff.mp hf).1 j₀ (fun _ ↦ 1)
    rwa [← hcoeff_eq]
  have h0 : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
  have h1 : (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 := by ext i; fin_cases i <;> rfl
  have hc0 : ‖holomorphicTaylorCoeff f 0 ![1, 0]‖ ≤ 2 := h0 ▸ hslice 0
  have hc1 : ‖holomorphicTaylorCoeff f 0 ![0, 1]‖ ≤ 2 := h1 ▸ hslice 1
  have hp0 : (∏ j : Fin 2, |(34 / 100 : ℝ)| ^ (![1, 0] : Fin 2 → ℕ) j) = 34 / 100 := by
    simp [Fin.prod_univ_two, abs_of_pos (by norm_num : (0 : ℝ) < 34 / 100)]
  have hp1 : (∏ j : Fin 2, |(34 / 100 : ℝ)| ^ (![0, 1] : Fin 2 → ℕ) j) = 34 / 100 := by
    simp [Fin.prod_univ_two, abs_of_pos (by norm_num : (0 : ℝ) < 34 / 100)]
  rw [hp0, hp1,
    ENNReal.ofReal_rpow_of_nonneg
      (x := ‖holomorphicTaylorCoeff f 0 ![1, 0]‖ * (34 / 100)) (p := (2 : ℝ)) (by positivity)
      zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg
      (x := ‖holomorphicTaylorCoeff f 0 ![0, 1]‖ * (34 / 100)) (p := (2 : ℝ)) (by positivity)
      zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq0 : (‖holomorphicTaylorCoeff f 0 ![1, 0]‖ * (34 / 100)) ^ (2 : ℝ) ≤
      (2 * (34 / 100)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) zero_le_two
  have hsq1 : (‖holomorphicTaylorCoeff f 0 ![0, 1]‖ * (34 / 100)) ^ (2 : ℝ) ≤
      (2 * (34 / 100)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) zero_le_two
  have hnum : (2 * (34 / 100 : ℝ)) ^ (2 : ℝ) + (2 * (34 / 100 : ℝ)) ^ (2 : ℝ) =
      8 * (34 / 100 : ℝ) ^ 2 := by norm_num
  linarith

private lemma thm_2_2_counterexample_deg_ge2 {f : (Fin 2 → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass (lpUnitBall 1 2)) (m : ℕ) :
    (∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2),
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
        ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (4 * (4624 / 10000 : ℝ) ^ (m + 2)) := by
  have hparseval_lim :
      (∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) ≤
        4 * (4 : ℝ) ^ (m + 2) := by
    have hfor_t : ∀ t : ℝ, 0 < t → t < 1 →
        t ^ (2 * (m + 2)) *
          (∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) ≤
          4 * (4 : ℝ) ^ (m + 2) := by
      intro t ht0 ht1
      let R : Fin 2 → ℝ := fun _ ↦ t / 2
      have hsubR : (univ.pi fun j : Fin 2 ↦ closedBall (0 : ℂ) (R j)) ⊆ lpUnitBall 1 2 := by
        intro z hz
        rw [mem_lpUnitBall_one_iff, Fin.sum_univ_two]
        have h0 : ‖z 0‖ ≤ t / 2 := by simpa [R] using hz 0 trivial
        have h1 : ‖z 1‖ ≤ t / 2 := by simpa [R] using hz 1 trivial
        linarith
      have hp_bd := sum_norm_sq_holomorphicTaylorCoeff_le_four (isOpen_lpUnitBall le_rfl 2)
        (isCompleteReinhardt_lpUnitBall zero_lt_one 2) hf (fun _ ↦ half_pos ht0) hsubR
        (by omega : 1 ≤ m + 2)
      have hprod_R : ∀ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2),
          (∏ j : Fin 2, R j ^ (2 * α j)) = (t / 2) ^ (2 * (m + 2)) := by
        intro α hα
        have hm_sum := Finset.Nat.mem_antidiagonalTuple.mp hα
        rw [Finset.prod_pow_eq_pow_sum]
        have hexp : (∑ j : Fin 2, 2 * α j) = 2 * (m + 2) := by
          rw [← Finset.mul_sum, hm_sum]
        rw [hexp]
      rw [Finset.sum_congr rfl fun α hα ↦ by rw [hprod_R α hα],
        ← Finset.sum_mul, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at hp_bd
      have hpow_eq : (2 : ℝ) ^ (2 * (m + 2)) = (4 : ℝ) ^ (m + 2) := by
        rw [pow_mul]; norm_num
      rw [mul_comm] at hp_bd
      simpa [hpow_eq] using hp_bd
    by_contra! hgt
    let S_sum := ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2),
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2
    have hS_pos : 0 < S_sum := lt_trans (by positivity) hgt
    have ht_lim : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ (2 * (m + 2)) * S_sum)
        atTop (𝓝 (1 ^ (2 * (m + 2)) * S_sum)) := by
      refine Tendsto.mul_const S_sum (Tendsto.pow ?_ _)
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) =
            (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) ∘ (fun k : ℕ ↦ k + 1) := by
          ext k; simp [Function.comp_apply, Nat.cast_add]; ring
        rw [heq]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub h0
    rw [one_pow, one_mul] at ht_lim
    obtain ⟨k, hk⟩ := (ht_lim.eventually (lt_mem_nhds hgt)).exists
    have htk0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have htk1 : 1 - 1 / ((k : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
    linarith [hfor_t (1 - 1 / ((k : ℝ) + 2)) htk0 htk1]
  have hterm (α : Fin 2 → ℕ) (hα : α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2)) :
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
        ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ) =
        ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * (34 / 100 : ℝ) ^ (2 * (m + 2))) := by
    have hm_sum := Finset.Nat.mem_antidiagonalTuple.mp hα
    have hprod_r : (∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j) = (34 / 100 : ℝ) ^ (m + 2) := by
      have habs : |(34 / 100 : ℝ)| = 34 / 100 := abs_of_pos (by norm_num)
      simp_rw [habs, Finset.prod_pow_eq_pow_sum, hm_sum]
    rw [hprod_r,
      ENNReal.ofReal_rpow_of_nonneg
        (x := ‖holomorphicTaylorCoeff f 0 α‖ * (34 / 100 : ℝ) ^ (m + 2)) (p := (2 : ℝ))
        (by positivity) zero_le_two]
    congr 1
    rw [Real.rpow_two, mul_pow, ← pow_mul, mul_comm (m + 2) 2]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_mul]
  calc
    (∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2), ‖holomorphicTaylorCoeff f 0 α‖ ^ 2) *
        (34 / 100 : ℝ) ^ (2 * (m + 2))
        ≤ (4 * (4 : ℝ) ^ (m + 2)) * (34 / 100 : ℝ) ^ (2 * (m + 2)) :=
          mul_le_mul_of_nonneg_right hparseval_lim (by positivity)
    _ = 4 * (4624 / 10000 : ℝ) ^ (m + 2) := by
          rw [mul_assoc]; congr 1
          rw [pow_mul (34 / 100 : ℝ) 2 (m + 2), ← mul_pow]
          norm_num

private lemma thm_2_2_counterexample_arith :
    (1 : ℝ) + (8 * (34 / 100 : ℝ) ^ 2 +
      4 * (4624 / 10000 : ℝ) * ((4624 / 10000 : ℝ) / (1 - (4624 / 10000 : ℝ)))) ≤ 4 := by
  norm_num

private lemma thm_2_2_counterexample_lhs_lt :
    poweredBohrRadius 2 (lpUnitBall 1 2) / ENNReal.ofReal ((2 : ℝ) ^ (1 / (1 : ℝ))) <
      ENNReal.ofReal (34 / 100 : ℝ) := by
  have hH2 : poweredBohrRadius 2 (lpUnitBall 1 2) =
      ENNReal.ofReal ((((2 : ℝ) ^ (2 : ℝ) - 1) / ((2 : ℝ) ^ ((2 : ℝ) + 1) - 1)) ^ (1 / (2 : ℝ))) :=
    poweredBohrRadius_lpUnitBall_of_two_le (by norm_num) le_rfl le_rfl
  rw [hH2]
  have hpow2 : ((2 : ℝ) ^ (1 / (1 : ℝ))) = 2 := by norm_num
  rw [hpow2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
  refine ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr ?_
  have hval : (((2 : ℝ) ^ (2 : ℝ) - 1) / ((2 : ℝ) ^ ((2 : ℝ) + 1) - 1)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (3 / 7) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      show (2 : ℝ) ^ ((2 : ℝ) + 1) = 8 by norm_num, Real.sqrt_eq_rpow]
    norm_num
  rw [hval, div_lt_iff₀ zero_lt_two]
  have hsq : Real.sqrt (3 / 7) < 68 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma tsum_succ_le_zero_add_ennreal (g : ℕ → ℝ≥0∞) :
    (∑' m : ℕ, g (m + 1)) ≤ g 1 + ∑' m : ℕ, g (m + 2) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  classical
  have hsub : s ⊆ insert 0 ((s.erase 0).image fun m ↦ m - 1 + 1) := by
    intro m hm; cases m with
    | zero => exact Finset.mem_insert_self 0 _
    | succ k =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k + 1, ?_, rfl⟩)
      exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, hm⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [Finset.sum_insert (by simp),
    Finset.sum_image (fun a ha b hb h ↦ by
      have ha0 := (Finset.mem_erase.mp ha).1
      have hb0 := (Finset.mem_erase.mp hb).1
      omega)]
  refine add_le_add_right ?_ _
  refine le_trans ?_ (sum_le_tsum ((s.erase 0).image fun m ↦ m - 1) (f := fun m ↦ g (m + 2)))
  rw [Finset.sum_image (fun a ha b hb h ↦ by
    have ha0 := (Finset.mem_erase.mp ha).1
    have hb0 := (Finset.mem_erase.mp hb).1
    omega)]

private lemma thm_2_2_counterexample_deg_ge2_tsum {f : (Fin 2 → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass (lpUnitBall 1 2)) :
    (∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2),
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
        ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (4 * (4624 / 10000 : ℝ) *
        ((4624 / 10000 : ℝ) / (1 - (4624 / 10000 : ℝ)))) := by
  have hgeom2 :
      HasSum (fun m : ℕ ↦ ENNReal.ofReal (4 * (4624 / 10000 : ℝ) ^ (m + 2)))
        (ENNReal.ofReal (4 * (4624 / 10000 : ℝ) *
          ((4624 / 10000 : ℝ) / (1 - (4624 / 10000 : ℝ))))) := by
    have hfun : (fun m : ℕ ↦ ENNReal.ofReal (4 * (4624 / 10000 : ℝ) ^ (m + 2))) =
        fun m : ℕ ↦ ENNReal.ofReal (4 * (4624 / 10000 : ℝ) * (4624 / 10000 : ℝ) ^ (m + 1)) := by
      ext m; rw [pow_succ', mul_assoc]
    rw [hfun]
    exact hasSum_ofReal_geometric_mul_rel (by norm_num) (by norm_num) (by norm_num)
  exact (tsum_le_tsum (thm_2_2_counterexample_deg_ge2 hf)).trans_eq hgeom2.tsum_eq

private lemma thm_2_2_counterexample_admissible {f : (Fin 2 → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass (lpUnitBall 1 2)) :
    poweredBohrSum 2 f (fun _ ↦ (34 / 100 : ℝ)) ≤ 1 := by
  rw [poweredBohrSum_le_one_iff zero_lt_two]
  have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf).2.2
  simp only [holomorphicTaylorCoeff_zero, hf0, norm_one, ENNReal.ofReal_one, ENNReal.one_rpow]
  set c_deg1 : ℝ := 8 * (34 / 100 : ℝ) ^ 2
  set c_tail : ℝ := 4 * (4624 / 10000 : ℝ) *
    ((4624 / 10000 : ℝ) / (1 - (4624 / 10000 : ℝ)))
  have hc_deg1_nonneg : 0 ≤ c_deg1 := by dsimp [c_deg1]; positivity
  have hc_tail_nonneg : 0 ≤ c_tail := by dsimp [c_tail]; positivity
  have h4 : (2 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
    norm_num
  have hsplit := tsum_succ_le_zero_add_ennreal
    (fun k : ℕ ↦ ∑ α ∈ Finset.Nat.antidiagonalTuple 2 k,
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
        ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ))
  rw [← ENNReal.ofReal_one, h4]
  calc
    ENNReal.ofReal 1 +
        (∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
            ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ))
        ≤ ENNReal.ofReal 1 +
            ((∑ α ∈ Finset.Nat.antidiagonalTuple 2 1,
                (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
                  ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ)) +
              ∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 2),
                (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
                  ∏ j : Fin 2, |(34 / 100 : ℝ)| ^ α j)) ^ (2 : ℝ)) :=
          add_le_add_right hsplit _
    _ ≤ ENNReal.ofReal 1 + (ENNReal.ofReal c_deg1 + ENNReal.ofReal c_tail) :=
          add_le_add_right
            (add_le_add (thm_2_2_counterexample_deg1 hf)
              (thm_2_2_counterexample_deg_ge2_tsum hf)) _
    _ ≤ ENNReal.ofReal 4 := by
          rw [← ENNReal.ofReal_add hc_deg1_nonneg hc_tail_nonneg,
            ← ENNReal.ofReal_add zero_le_one (add_nonneg hc_deg1_nonneg hc_tail_nonneg)]
          exact ENNReal.ofReal_le_ofReal thm_2_2_counterexample_arith

/-- **Counterexample to equality in Theorem 2.1 (`\label{Pal-Vasu-P4-thm-2.2}`) for `p > 1`:**
for `n = 2`, `p = 2`, and `q = 1`, we prove `A_2(B_{\ell^2_1}) ≥ 34/100`, whereas
`H^2_2(B_{\ell^2_1}) / 2^{1/1} = √(3/28) < 34/100`. -/
theorem thm_2_2_counterexample_p_two :
    poweredBohrRadius 2 (lpUnitBall 1 2) / ENNReal.ofReal ((2 : ℝ) ^ (1 / (1 : ℝ))) <
      arithmeticBohrRadius 2 (lpUnitBall 1 2) := by
  refine lt_of_lt_of_le thm_2_2_counterexample_lhs_lt ?_
  rw [arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def]
  have hsum_r :
      ENNReal.ofReal ((∑ _ : Fin 2, (34 / 100 : ℝ)) / (2 : ℕ)) = ENNReal.ofReal (34 / 100 : ℝ) := by
    congr 1; simp
  rw [← hsum_r]
  exact le_sSup ⟨fun _ : Fin 2 ↦ (34 / 100 : ℝ), fun _ ↦ by norm_num, rfl,
    fun _ hf ↦ thm_2_2_counterexample_admissible hf⟩

/-- Disproof on `B_{\ell^2_\infty}` at `p = 2` of the intermediate claim in the proof of
Theorem 2.1 (`AHP-Bohr-02.tex`, Section 3) that `‖u‖_1 ≤ ‖r‖_1` implies `𝔖_p(f, (|u_j|)) ≤ 1`
for all
`f ∈ ℬ(B_{\ell^2_\infty})`: `r = ![√(3/7), √(3/7)]` is admissible on `B_{\ell^2_\infty}`,
`u = ![9/10, 0]` satisfies `‖u‖_1 < ‖r‖_1`, yet `f(z) = (1 + z_0) / (1 - z_0)` violates
`𝔖_2(f, (|u_j|)) ≤ 1`. -/
theorem thm_2_2_proof_step_counterexample :
    ∃ (r : Fin 2 → ℝ) (u : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ),
      (∀ j, 0 ≤ r j) ∧
      (∀ h ∈ caratheodoryClass (lpUnitBall ⊤ 2), poweredBohrSum 2 h r ≤ 1) ∧
      (∑ j, ‖u j‖) ≤ (∑ j, r j) ∧
      f ∈ caratheodoryClass (lpUnitBall ⊤ 2) ∧
      1 < poweredBohrSum 2 f (fun j ↦ ‖u j‖) := by
  let rStar : ℝ := Real.sqrt (3 / 7)
  have hrStar_pos : 0 < rStar := Real.sqrt_pos.mpr (by norm_num)
  have hrStar_sq : rStar ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  let r : Fin 2 → ℝ := fun _ ↦ rStar
  let u : Fin 2 → ℂ := ![(9 / 10 : ℂ), 0]
  let f : (Fin 2 → ℂ) → ℂ := fun z ↦ (z 0).cayleyCaratheodoryKernel
  have hmaps0 : MapsTo (fun z : Fin 2 → ℂ ↦ z 0) (lpUnitBall ⊤ 2) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [lpUnitBall_top_eq_pi_ball] at hz; exact hz 0 trivial
  have hker_diff : DifferentiableOn ℂ cayleyCaratheodoryKernel (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyCaratheodoryKernel).1).1
  have hf_mem : f ∈ caratheodoryClass (lpUnitBall ⊤ 2) := by
    rw [mem_caratheodoryClass_iff]
    refine ⟨hker_diff.comp (by fun_prop) hmaps0,
      fun z hz ↦ isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hmaps0 hz),
      by dsimp only [f]; exact cayleyCaratheodoryKernel_zero⟩
  refine ⟨r, u, f, fun _ ↦ hrStar_pos.le, ?_, ?_, hf_mem, ?_⟩
  · intro h hh
    rw [poweredBohrSum_le_one_iff zero_lt_two]
    have hh0 : h 0 = 1 := (mem_caratheodoryClass_iff.mp hh).2.2
    simp only [holomorphicTaylorCoeff_zero, hh0, norm_one, ENNReal.ofReal_one, ENNReal.one_rpow]
    have hm_bd (m : ℕ) :
        (∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff h 0 α‖ * ∏ j, |r j| ^ α j)) ^ (2 : ℝ)) ≤
          ENNReal.ofReal (4 * (3 / 7 : ℝ) ^ (m + 1)) := by
      have hterm (α : Fin 2 → ℕ) (hα : α ∈ Finset.Nat.antidiagonalTuple 2 (m + 1)) :
          (ENNReal.ofReal (‖holomorphicTaylorCoeff h 0 α‖ * ∏ j, |r j| ^ α j)) ^ (2 : ℝ) =
            ENNReal.ofReal (‖holomorphicTaylorCoeff h 0 α‖ ^ 2 * (3 / 7 : ℝ) ^ (m + 1)) := by
        have hm_sum := Finset.Nat.mem_antidiagonalTuple.mp hα
        have hprod_r : (∏ j : Fin 2, |r j| ^ α j) = rStar ^ (m + 1) := by
          have habs : ∀ j : Fin 2, |r j| = rStar := fun _ ↦ abs_of_pos hrStar_pos
          simp_rw [habs, Finset.prod_pow_eq_pow_sum, hm_sum]
        rw [hprod_r,
          ENNReal.ofReal_rpow_of_nonneg
            (x := ‖holomorphicTaylorCoeff h 0 α‖ * rStar ^ (m + 1)) (p := (2 : ℝ))
            (by positivity) zero_le_two]
        congr 1
        rw [Real.rpow_two, mul_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul, hrStar_sq]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_norm_sq_le_four_on_polydisc hh m) (by positivity)
    rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 4 by norm_num]
    calc
      ENNReal.ofReal 1 +
          (∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 1),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff h 0 α‖ * ∏ j, |r j| ^ α j)) ^ (2 : ℝ))
          ≤ ENNReal.ofReal 1 + ENNReal.ofReal (4 * ((3 / 7 : ℝ) / (1 - 3 / 7))) :=
            add_le_add_right ((tsum_le_tsum hm_bd).trans_eq
              (hasSum_ofReal_geometric_mul_rel (by norm_num) (by norm_num) (by norm_num)).tsum_eq) _
      _ ≤ ENNReal.ofReal 4 := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [u, r, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      add_zero, Complex.norm_div, Complex.norm_ofNat]
    have h1 : (9 / 10 : ℝ) < 2 * rStar := by
      dsimp [rStar]
      have hsq : (9 / 20 : ℝ) < Real.sqrt (3 / 7) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    linarith
  · rw [← not_le, poweredBohrSum_le_one_iff zero_lt_two]
    have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf_mem).2.2
    simp only [holomorphicTaylorCoeff_zero, hf0, norm_one, ENNReal.ofReal_one, ENNReal.one_rpow]
    have hcoeff10 : holomorphicTaylorCoeff f 0 ![1, 0] = 2 := by
      have h0 : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
      rw [h0, ← holomorphicTaylorCoeff_comp_single le_top
        (mem_caratheodoryClass_iff.mp hf_mem).1 0 (fun _ ↦ 1)]
      have hg_eq : (fun w : Fin 1 → ℂ ↦ f (Pi.single 0 (w 0))) =
          fun w : Fin 1 → ℂ ↦ (w 0).cayleyCaratheodoryKernel := by
        ext w; dsimp only [f]; simp
      rw [hg_eq]
      have haux (k : ℕ) (hk : (∑ _ : Fin 1, (1 : ℕ)) = k) :
          holomorphicTaylorCoeff (fun w : Fin 1 → ℂ ↦ (w 0).cayleyCaratheodoryKernel) 0
              (fun _ ↦ 1) =
            iteratedDeriv k cayleyCaratheodoryKernel 0 / (k.factorial : ℂ) := by
        rw [holomorphicTaylorCoeff_def, hk]
        have hfilt : Finset.univ.filter
            (fun a : Fin k → Fin 1 ↦
              ∀ i : Fin 1, Fintype.card {l : Fin k // a l = i} = (fun _ : Fin 1 ↦ (1 : ℕ)) i) =
            {fun _ ↦ 0} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun _ ↦ funext fun l ↦ Fin.eq_zero (a l), fun h i ↦ ?_⟩
          subst h; fin_cases i
          rw [Fintype.card_congr ⟨fun l ↦ l.1, fun l ↦ ⟨l, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
            Fintype.card_fin]
          simp at hk; exact hk.symm
        rw [hfilt, Finset.sum_singleton]
        subst hk
        let L : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
        have hfL : (fun w : Fin 1 → ℂ ↦ (w 0).cayleyCaratheodoryKernel) =
            cayleyCaratheodoryKernel ∘ L := rfl
        rw [hfL, Fin.sum_univ_one, iteratedFDeriv_one_apply]
        have hfd : HasFDerivAt (cayleyCaratheodoryKernel ∘ L)
            ((deriv cayleyCaratheodoryKernel 0) • L) 0 := by
          have hd :
              HasDerivAt cayleyCaratheodoryKernel (deriv cayleyCaratheodoryKernel 0) (L 0) := by
            rw [map_zero L]
            exact (hker_diff.differentiableAt
              (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
          exact hd.comp_hasFDerivAt (0 : Fin 1 → ℂ) L.hasFDerivAt
        rw [hfd.fderiv, iteratedDeriv_one]; simp [L, div_eq_inv_mul]
      rw [haux 1 (by simp), iteratedDeriv_cayleyCaratheodoryKernel_zero le_rfl]
    have hmem10 : (![1, 0] : Fin 2 → ℕ) ∈ Finset.Nat.antidiagonalTuple 2 1 := by
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two]; norm_num
    have hterm_ge :
        ENNReal.ofReal (81 / 25 : ℝ) ≤
          ∑ α ∈ Finset.Nat.antidiagonalTuple 2 1,
            (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
              ∏ j, |‖u j‖| ^ α j)) ^ (2 : ℝ) := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) hmem10)
      rw [hcoeff10, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, pow_zero, mul_one, u,
        norm_ofNat, Complex.norm_div, Complex.norm_ofNat,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (by positivity) 2]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hge_tsum : ENNReal.ofReal (81 / 25 : ℝ) ≤
        ∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |‖u j‖| ^ α j)) ^ (2 : ℝ) :=
      hterm_ge.trans (le_tsum (fun k : ℕ ↦
        ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (k + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |‖u j‖| ^ α j)) ^ (2 : ℝ)) 0)
    intro hle
    have hcontra : (2 : ℝ≥0∞) ^ (2 : ℝ) < (2 : ℝ≥0∞) ^ (2 : ℝ) := by
      calc
        (2 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 4 := by norm_num
        _ < ENNReal.ofReal 1 + ENNReal.ofReal (81 / 25 : ℝ) := by
              rw [← ENNReal.ofReal_add zero_le_one (by norm_num)]
              exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_four |>.mpr (by norm_num)
        _ ≤ 1 + ∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple 2 (m + 1),
              (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |‖u j‖| ^ α j)) ^ (2 : ℝ) := by
              rw [ENNReal.ofReal_one]; exact add_le_add_right hge_tsum 1
        _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) := hle
    exact lt_irrefl _ hcontra

end Papers.arxiv_2309_15550
