module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2302_13330.ConcentrationAndODE
public import Papers.arxiv_2302_13330.Defs

import PaperLib.Probability.Martingale.Azuma
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# The Differential Equation Method

Non-asymptotic Warnke differential equation method on bounded open domains in
`ℝ × (Fin a → ℝ)`—covering both the repaired good-step form for `γ ≥ 0`
(`differential_equation_method`, `differential_equation_method_maximal`), the unconditional
`γ = 0` specialization (`differential_equation_method_zero_gamma`), and the stopping-time
boundedness corollary (`differential_equation_method_of_stopping_bound`)—under standard Lean axioms
for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `scaledState`, `domainExitTime`, `lt_domainExitTime_iff`, `domainExitTime_le_iff`,
  `isStoppingTime_domainExitTime`: scaled process trajectory and domain exit stopping time.
* `differential_equation_method`, `differential_equation_method_maximal`,
  `differential_equation_method_zero_gamma`, `differential_equation_method_of_stopping_bound`:
  non-asymptotic differential equation method.

## Source correspondence

Source file: `main.tex`:
* Section 2.3 (lines 203--239): non-asymptotic differential equation method.

## Formalization Notes

* In Theorem 2.1 (`\label{thm:differential_equation_method}`, `arXiv:2302.13330` lines
  221--230), when $\gamma > 0$, Condition (ii) (`Trend Hypothesis`) bounds the conditional
  expectation of the *untruncated* increment $Y_k(t + 1) - Y_k(t)$ while Condition (iii)
  (`Boundedness Hypothesis`) only bounds $|Y_k(t + 1) - Y_k(t)| \le \beta$ with probability
  $1 - \gamma$; see `DifferentialEquationErratum` for the explicit $\gamma > 0$ counterexample.
  Theorem 2.1 holds unconditionally when $\gamma = 0$ (`differential_equation_method_zero_gamma`)
  and holds for $\gamma \ge 0$ once the trend hypothesis is stated on good-step truncated
  increments (`differential_equation_method`) or up to an adapted boundedness stopping time
  (`differential_equation_method_of_stopping_bound`). Also, $\min\{S, L^{-1}\}$ at $L = 0$ is
  guarded as `if 0 < L then min S L⁻¹ else S`.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: The Differential Equation Method (Section 2.3, Theorem 2.1) -/

section DifferentialEquationMethod

/-- Scaled state `(t / n, Y_1(t) / n, …, Y_a(t) / n)` in `ℝ × (Fin a → ℝ)`. -/
noncomputable def scaledState {Ω : Type*} {a : ℕ} (n : ℕ) (Y : Fin a → ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : ℝ × (Fin a → ℝ) :=
  ((t : ℝ) / n, fun k ↦ Y k t ω / n)

@[simp, grind =]
theorem scaledState_apply {Ω : Type*} {a : ℕ} (n : ℕ) (Y : Fin a → ℕ → Ω → ℝ) (t : ℕ)
    (ω : Ω) :
    scaledState n Y t ω = ((t : ℝ) / n, fun k ↦ Y k t ω / n) := (rfl)

/-- Domain exit time `T_𝒟`: first `t : ℕ` (in `WithTop ℕ`) such that `scaledState n Y t ω ∉ 𝒟`,
or `⊤` if the scaled trajectory stays in `𝒟` forever. -/
noncomputable def domainExitTime {Ω : Type*} {a : ℕ} (n : ℕ) (𝒟 : Set (ℝ × (Fin a → ℝ)))
    (Y : Fin a → ℕ → Ω → ℝ) : Ω → WithTop ℕ :=
  hittingAfter (scaledState n Y) 𝒟ᶜ 0

/-- Defining equality of `domainExitTime`. -/
theorem domainExitTime_def {Ω : Type*} {a : ℕ} (n : ℕ) (𝒟 : Set (ℝ × (Fin a → ℝ)))
    (Y : Fin a → ℕ → Ω → ℝ) :
    domainExitTime n 𝒟 Y = hittingAfter (scaledState n Y) 𝒟ᶜ 0 := (rfl)

/-- Strict inequality `(t : WithTop ℕ) < domainExitTime n 𝒟 Y ω` holds iff the scaled state
remains inside `𝒟` for all rounds `s ≤ t`. -/
theorem lt_domainExitTime_iff {Ω : Type*} {a : ℕ} {n : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    {Y : Fin a → ℕ → Ω → ℝ} {t : ℕ} {ω : Ω} :
    (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω ↔
      ∀ s ≤ t, scaledState n Y s ω ∈ 𝒟 := by
  rw [lt_iff_not_ge, domainExitTime_def]
  change ¬ hittingAfter (scaledState n Y) 𝒟ᶜ 0 ω ≤ WithTop.some t ↔ _
  rw [hittingAfter_le_iff]
  simp only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_compl_iff, not_exists, not_and, not_not]

/-- Non-strict inequality `domainExitTime n 𝒟 Y ω ≤ t` holds iff the scaled state exits `𝒟` by
round `t`. -/
theorem domainExitTime_le_iff {Ω : Type*} {a : ℕ} {n : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    {Y : Fin a → ℕ → Ω → ℝ} {t : ℕ} {ω : Ω} :
    domainExitTime n 𝒟 Y ω ≤ (t : WithTop ℕ) ↔
      ∃ s ≤ t, scaledState n Y s ω ∉ 𝒟 := by
  change hittingAfter (scaledState n Y) 𝒟ᶜ 0 ω ≤ WithTop.some t ↔ _
  rw [hittingAfter_le_iff]
  simp only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_compl_iff]

/-- If `Y` is `ℱ`-adapted and `𝒟` is measurable, then `domainExitTime n 𝒟 Y` is an `ℱ`-stopping
time. -/
theorem isStoppingTime_domainExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {a : ℕ}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))} (h𝒟 : MeasurableSet 𝒟)
    {Y : Fin a → ℕ → Ω → ℝ} (hY : ∀ k : Fin a, StronglyAdapted ℱ (Y k)) :
    IsStoppingTime ℱ (domainExitTime n 𝒟 Y) := by
  intro t
  have hset : {ω | domainExitTime n 𝒟 Y ω ≤ (t : WithTop ℕ)} =
      ⋃ s ∈ Finset.range (t + 1), {ω | scaledState n Y s ω ∈ 𝒟ᶜ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, domainExitTime_le_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_compl_iff, exists_prop]
  change MeasurableSet[ℱ t] {ω | domainExitTime n 𝒟 Y ω ≤ (t : WithTop ℕ)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun s hs ↦ ?_
  have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hmeas_s : Measurable[ℱ s] (scaledState n Y s) :=
    measurable_const.prodMk
      ((@measurable_pi_iff Ω (Fin a) (fun _ ↦ ℝ) (ℱ s) _ _).mpr fun k ↦
        ((measurable_id' (α := ℝ)).div_const (n : ℝ)).comp (hY k s).measurable)
  exact ℱ.mono hs_le _ (h𝒟.compl.preimage hmeas_s)

private lemma euler_step_bound {a : ℕ} {𝒟 : Set (ℝ × (Fin a → ℝ))}
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {y₀ : Fin a → ℝ} {σ₀ L R : ℝ} {y : ℝ → Fin a → ℝ}
    (hL : 0 ≤ L) (hR1 : 1 ≤ R)
    (hF_lip : ∀ k : Fin a, ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, |F k p - F k q| ≤ L * dist p q)
    (hF_bdd : ∀ k : Fin a, ∀ p ∈ 𝒟, p.1 ∈ Set.Icc 0 σ₀ → |F k p| ≤ R)
    (hy : IsODESystemSolOn F 𝒟 y₀ σ₀ y) {t n : ℕ} (hn : 0 < n) (ht : (t + 1 : ℝ) ≤ σ₀ * n)
    {Y_t : Fin a → ℝ} {e : ℝ} (he_nn : 0 ≤ e)
    (hmem_Y : ((t : ℝ) / n, fun j ↦ Y_t j / n) ∈ 𝒟)
    (he_bd : ∀ j : Fin a, |Y_t j - y ((t : ℝ) / n) j * n| ≤ e) (k : Fin a) :
    |F k ((t : ℝ) / n, fun j ↦ Y_t j / n) -
        (n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / n) k - y ((t : ℝ) / n) k)| ≤
      L * (e + R) / n := by
  obtain ⟨_, _, hy_cont, hy_mem, hy_deriv⟩ := isODESystemSolOn_iff.mp hy
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t0 : ℝ := (t : ℝ) / n
  let t1 : ℝ := ((t + 1 : ℕ) : ℝ) / n
  have ht0_nn : 0 ≤ t0 := div_nonneg (Nat.cast_nonneg t) hn_pos.le
  have ht0_lt_t1 : t0 < t1 := by
    dsimp [t0, t1]; rw [div_lt_div_iff_of_pos_right hn_pos]; push_cast; linarith
  have ht1_le : t1 ≤ σ₀ := by
    dsimp [t1]; rw [div_le_iff₀ hn_pos]; simpa [Nat.cast_add, Nat.cast_one] using ht
  have ht1_sub_t0 : t1 - t0 = (n : ℝ)⁻¹ := by
    dsimp [t0, t1]; push_cast; field_simp [hn_pos.ne']; ring
  have hy_lip_seg : ∀ j : Fin a, ∀ u ∈ Set.Icc t0 t1,
      |y u j - y t0 j| ≤ R * (u - t0) := fun j u hu ↦ by
    have hcont : ContinuousOn (fun w ↦ y w j) (Set.Icc t0 t1) :=
      (continuous_apply j).comp_continuousOn
        (hy_cont.mono fun w hw ↦ ⟨ht0_nn.trans hw.1, hw.2.trans ht1_le⟩)
    have hderiv : ∀ w ∈ Set.Ico t0 t1,
        HasDerivWithinAt (fun v ↦ y v j) (F j (w, y w)) (Set.Ici w) w := fun w hw ↦ by
      have hw_ico : w ∈ Set.Ico 0 σ₀ := ⟨ht0_nn.trans hw.1, hw.2.trans_le ht1_le⟩
      have hd := hy_deriv w hw_ico j
      exact (hd.mono (Set.Ico_subset_Ico_left hw_ico.1)).mono_of_mem_nhdsWithin <|
        Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici w) (Iio_mem_nhds hw_ico.2))
          fun _ hs ↦ ⟨hs.1, hs.2⟩
    have hbd : ∀ w ∈ Set.Ico t0 t1, ‖F j (w, y w)‖ ≤ R := fun w hw ↦ by
      rw [Real.norm_eq_abs]
      exact hF_bdd j (w, y w) (hy_mem w ⟨ht0_nn.trans hw.1, hw.2.trans_le ht1_le⟩)
        ⟨ht0_nn.trans hw.1, hw.2.le.trans ht1_le⟩
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbd u hu
  let g : ℝ → ℝ := fun u ↦ (n : ℝ) * y u k - (n : ℝ) * u * F k (t0, fun j ↦ Y_t j / n)
  have hg_cont : ContinuousOn g (Set.Icc t0 t1) := by
    have hc : ContinuousOn (fun u ↦ y u k) (Set.Icc t0 t1) :=
      (continuous_apply k).comp_continuousOn
        (hy_cont.mono fun w hw ↦ ⟨ht0_nn.trans hw.1, hw.2.trans ht1_le⟩)
    exact (continuousOn_const.mul hc).sub
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  have hg_deriv : ∀ u ∈ Set.Ico t0 t1,
      HasDerivWithinAt g ((n : ℝ) * (F k (u, y u) - F k (t0, fun j ↦ Y_t j / n)))
        (Set.Ici u) u := fun u hu ↦ by
    have hu_ico : u ∈ Set.Ico 0 σ₀ := ⟨ht0_nn.trans hu.1, hu.2.trans_le ht1_le⟩
    have hd_y : HasDerivWithinAt (fun v ↦ y v k) (F k (u, y u)) (Set.Ici u) u :=
      ((hy_deriv u hu_ico k).mono (Set.Ico_subset_Ico_left hu_ico.1)).mono_of_mem_nhdsWithin <|
        Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici u) (Iio_mem_nhds hu_ico.2))
          fun _ hs ↦ ⟨hs.1, hs.2⟩
    have hd1 : HasDerivWithinAt (fun v ↦ (n : ℝ) * y v k) ((n : ℝ) * F k (u, y u))
        (Set.Ici u) u := hd_y.const_mul (n : ℝ)
    have hlin := ((hasDerivWithinAt_id u (Set.Ici u)).const_mul (n : ℝ)).mul_const
      (F k (t0, fun j ↦ Y_t j / n))
    rw [mul_one] at hlin
    have hd2 : HasDerivWithinAt (fun v ↦ (n : ℝ) * v * F k (t0, fun j ↦ Y_t j / n))
        ((n : ℝ) * F k (t0, fun j ↦ Y_t j / n)) (Set.Ici u) u := hlin
    have hsub := hd1.sub hd2
    rw [← mul_sub] at hsub
    exact hsub
  have hg_bd : ∀ u ∈ Set.Ico t0 t1,
      ‖(n : ℝ) * (F k (u, y u) - F k (t0, fun j ↦ Y_t j / n))‖ ≤ L * (e + R) := fun u hu ↦ by
    have hu_ico : u ∈ Set.Ico 0 σ₀ := ⟨ht0_nn.trans hu.1, hu.2.trans_le ht1_le⟩
    have hdist : dist (u, y u) (t0, fun j ↦ Y_t j / n) ≤ (e + R) / n := by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have hle1 : u - t0 ≤ (n : ℝ)⁻¹ := by linarith [hu.2, ht1_sub_t0]
        calc
          u - t0 ≤ (n : ℝ)⁻¹ := hle1
          _ = 1 / n := (one_div _).symm
          _ ≤ (e + R) / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      · rw [dist_pi_le_iff (div_nonneg (by linarith) hn_pos.le)]
        intro j
        rw [Real.dist_eq]
        have h1 : |y u j - y t0 j| ≤ R / n := by
          calc
            |y u j - y t0 j| ≤ R * (u - t0) := hy_lip_seg j u ⟨hu.1, hu.2.le⟩
            _ ≤ R * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (by linarith [hu.2, ht1_sub_t0])
              (by linarith)
            _ = R / n := by ring
        have h2 : |y t0 j - Y_t j / n| ≤ e / n := by
          have h2' : |Y_t j / n - y t0 j| ≤ e / n := by
            have hfac : Y_t j / n - y t0 j = (Y_t j - y t0 j * n) / n := by
              field_simp [hn_pos.ne']
            rw [hfac, abs_div, abs_of_pos hn_pos]
            exact div_le_div_of_nonneg_right (he_bd j) hn_pos.le
          rwa [abs_sub_comm] at h2'
        calc
          |y u j - Y_t j / n| = |(y u j - y t0 j) + (y t0 j - Y_t j / n)| := by ring_nf
          _ ≤ |y u j - y t0 j| + |y t0 j - Y_t j / n| := abs_add_le _ _
          _ ≤ R / n + e / n := add_le_add h1 h2
          _ = (e + R) / n := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
    calc
      (n : ℝ) * |F k (u, y u) - F k (t0, fun j ↦ Y_t j / n)|
        ≤ (n : ℝ) * (L * dist (u, y u) (t0, fun j ↦ Y_t j / n)) :=
          mul_le_mul_of_nonneg_left (hF_lip k _ (hy_mem u hu_ico) _ hmem_Y) hn_pos.le
      _ ≤ (n : ℝ) * (L * ((e + R) / n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hL) hn_pos.le
      _ = L * (e + R) := by field_simp [hn_pos.ne']
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hg_cont hg_deriv hg_bd t1
    ⟨ht0_lt_t1.le, le_rfl⟩
  rw [Real.norm_eq_abs, ht1_sub_t0] at hmvt
  have hg_diff : g t1 - g t0 =
      (n : ℝ) * (y t1 k - y t0 k) - F k (t0, fun j ↦ Y_t j / n) := by
    dsimp [g]
    have h1 : (n : ℝ) * t1 - (n : ℝ) * t0 = 1 := by
      rw [← mul_sub, ht1_sub_t0, mul_inv_cancel₀ hn_pos.ne']
    linear_combination -F k (t0, fun j ↦ Y_t j / n) * h1
  rw [hg_diff, abs_sub_comm] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma discrete_gronwall_bound {n : ℕ} {L R S δ lam : ℝ} (hn : 0 < n)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hS : 0 < S) (hδ : 0 ≤ δ)
    (hlam : δ * (if 0 < L then min S L⁻¹ else S) + R / n ≤ lam)
    {m : ℕ} (hm : (m : ℝ) ≤ S * n) {e : ℕ → ℝ}
    (hstep : ∀ t ≤ m, e t < 2 * lam * n +
      ∑ s ∈ Finset.range t, (δ + L * (e s + R) / n)) :
    ∀ t ≤ m, e t < 3 * lam * Real.exp (L * S) * n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases hL.eq_or_lt with rfl | hL_pos
  · intro t ht
    have hlam_ge : δ * S ≤ lam := by
      simp only [lt_irrefl, ↓reduceIte] at hlam
      linarith [div_nonneg hR hn_pos.le]
    have ht_le : (t : ℝ) ≤ S * n := (Nat.cast_le.mpr ht).trans hm
    have hlt := hstep t ht
    simp only [zero_mul, zero_div, add_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Real.exp_zero, mul_one] at hlt ⊢
    have hδt : (t : ℝ) * δ ≤ lam * n := by
      calc
        (t : ℝ) * δ ≤ (S * n) * δ := mul_le_mul_of_nonneg_right ht_le hδ
        _ = (δ * S) * n := by ring
        _ ≤ lam * n := mul_le_mul_of_nonneg_right hlam_ge hn_pos.le
    linarith
  · have hlam_ge : δ * min S L⁻¹ + R / n ≤ lam := by simpa [hL_pos] using hlam
    let C : ℝ := (δ * n + L * R) / L
    have hC_nn : 0 ≤ C := by positivity
    let U : ℕ → ℝ := fun t ↦
      2 * lam * n * Real.exp (L * t / n) + C * (Real.exp (L * t / n) - 1)
    have hlam_nn : 0 ≤ lam := le_trans (by positivity) hlam_ge
    have hU_ind : ∀ t ≤ m, e t < U t := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        have hsum_le : ∑ s ∈ Finset.range t, (δ + L * (e s + R) / n) ≤
            ∑ s ∈ Finset.range t, (δ + L * (U s + R) / n) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs_lt : s < t := Finset.mem_range.mp hs
          have h_es := (ih s hs_lt (hs_lt.le.trans ht)).le
          have : L * (e s + R) / n ≤ L * (U s + R) / n := by gcongr
          linarith
        have hU_step : ∀ k : ℕ, 2 * lam * n +
            ∑ s ∈ Finset.range k, (δ + L * (U s + R) / n) ≤ U k := by
          intro k
          induction k with
          | zero => simp [U]
          | succ k ihk =>
            rw [Finset.sum_range_succ, ← add_assoc]
            have h1 : 2 * lam * n + ∑ s ∈ Finset.range k, (δ + L * (U s + R) / n) +
                (δ + L * (U k + R) / n) ≤ U k + (δ + L * (U k + R) / n) := by linarith
            refine h1.trans ?_
            have hrewrite : U k + (δ + L * (U k + R) / n) =
                (2 * lam * n + C) * Real.exp (L * k / n) * (1 + L / n) - C := by
              dsimp [U, C]; field_simp [hL_pos.ne', hn_pos.ne']; ring
            have hU_succ : U (k + 1) =
                (2 * lam * n + C) * Real.exp (L * k / n) * Real.exp (L / n) - C := by
              dsimp [U]
              have hexp : Real.exp (L * ((k + 1 : ℕ) : ℝ) / n) =
                  Real.exp (L * k / n) * Real.exp (L / n) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hexp]; ring
            rw [hrewrite, hU_succ]
            have hfac_nn : 0 ≤ (2 * lam * n + C) * Real.exp (L * k / n) := by positivity
            have hexp_ge : 1 + L / n ≤ Real.exp (L / n) := by
              linarith [Real.add_one_le_exp (L / n)]
            linarith [mul_le_mul_of_nonneg_left hexp_ge hfac_nn]
        linarith [hstep t ht, hsum_le, hU_step t]
    intro t ht
    refine (hU_ind t ht).trans_le ?_
    have ht_le : (t : ℝ) / n ≤ S := by
      rw [div_le_iff₀ hn_pos]; exact (Nat.cast_le.mpr ht).trans hm
    have h1_sub_le_one : 1 - Real.exp (-(L * t / n)) ≤ 1 := by
      linarith [Real.exp_pos (-(L * t / n))]
    have h1_sub_le_arg : 1 - Real.exp (-(L * t / n)) ≤ L * S := by
      have h1 := Real.add_one_le_exp (-(L * t / n))
      have h2 : L * t / n ≤ L * S := by
        calc
          L * t / n = L * ((t : ℝ) / n) := by ring
          _ ≤ L * S := mul_le_mul_of_nonneg_left ht_le hL_pos.le
      linarith
    have hC_bound : C * (1 - Real.exp (-(L * t / n))) ≤ lam * n := by
      have hmin : 1 - Real.exp (-(L * t / n)) ≤ min 1 (L * S) :=
        le_min h1_sub_le_one h1_sub_le_arg
      have hterm1 : (δ * n / L) * (1 - Real.exp (-(L * t / n))) ≤ δ * min S L⁻¹ * n := by
        have hfac : (δ * n / L) * min 1 (L * S) = δ * min S L⁻¹ * n := by
          rcases le_total S L⁻¹ with hSL | hLS
          · have h1 : L * S ≤ 1 := by
              calc
                L * S ≤ L * L⁻¹ := mul_le_mul_of_nonneg_left hSL hL_pos.le
                _ = 1 := mul_inv_cancel₀ hL_pos.ne'
            rw [min_eq_right h1, min_eq_left hSL]
            field_simp [hL_pos.ne']
          · have h1 : 1 ≤ L * S := by
              calc
                1 = L * L⁻¹ := (mul_inv_cancel₀ hL_pos.ne').symm
                _ ≤ L * S := mul_le_mul_of_nonneg_left hLS hL_pos.le
            rw [min_eq_left h1, min_eq_right hLS]
            field_simp [hL_pos.ne']
        calc
          (δ * n / L) * (1 - Real.exp (-(L * t / n)))
            ≤ (δ * n / L) * min 1 (L * S) :=
              mul_le_mul_of_nonneg_left hmin (by positivity)
          _ = δ * min S L⁻¹ * n := hfac
      have hterm2 : R * (1 - Real.exp (-(L * t / n))) ≤ R := by
        nlinarith [h1_sub_le_one, hR]
      have hC_eq : C * (1 - Real.exp (-(L * t / n))) =
          (δ * n / L) * (1 - Real.exp (-(L * t / n))) + R * (1 - Real.exp (-(L * t / n))) := by
        dsimp [C]; field_simp [hL_pos.ne']
      have hlam_n : δ * min S L⁻¹ * n + R ≤ lam * n := by
        have h := mul_le_mul_of_nonneg_right hlam_ge hn_pos.le
        rw [add_mul, div_mul_cancel₀ _ hn_pos.ne'] at h
        exact h
      linarith
    have hU_eq : U t = (2 * lam * n + C * (1 - Real.exp (-(L * t / n)))) *
        Real.exp (L * t / n) := by
      dsimp [U]
      have hcancel : Real.exp (-(L * t / n)) * Real.exp (L * t / n) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [add_mul, mul_assoc C, sub_mul, one_mul, hcancel]
    rw [hU_eq]
    calc
      (2 * lam * n + C * (1 - Real.exp (-(L * t / n)))) * Real.exp (L * t / n)
        ≤ (3 * lam * n) * Real.exp (L * t / n) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ (3 * lam * n) * Real.exp (L * S) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          calc
            L * t / n = L * ((t : ℝ) / n) := by ring
            _ ≤ L * S := mul_le_mul_of_nonneg_left ht_le hL_pos.le
      _ = 3 * lam * Real.exp (L * S) * n := by ring

private lemma maximal_azuma_martingale_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (m : ℕ)
    (hD_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (D s))
    (hD_bdd : ∀ s < m, ∀ᵐ ω ∂μ, |D s ω| ≤ c)
    (hD_mean : ∀ s, μ[D s | ℱ s] =ᵐ[μ] 0) :
    μ.real {ω | ∃ t ≤ m, u ≤ |∑ s ∈ Finset.range t, D s ω|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (m : ℝ) * c ^ 2)) := by
  let M : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, D s ω
  have hD_int : ∀ s < m, Integrable (D s) μ := fun s hs ↦
    Integrable.of_bound ((hD_meas s).mono (ℱ.le (s + 1))).aestronglyMeasurable c
      ((hD_bdd s hs).mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
  let D_tr : ℕ → Ω → ℝ := fun s ω ↦ if s < m then D s ω else 0
  have hDtr_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (D_tr s) := fun s ↦ by
    by_cases hs : s < m
    · simp only [D_tr, hs, ↓reduceIte]; exact hD_meas s
    · simp only [D_tr, hs, ↓reduceIte]; exact stronglyMeasurable_const
  have hDtr_int : ∀ s, Integrable (D_tr s) μ := fun s ↦ by
    by_cases hs : s < m
    · simp only [D_tr, hs, ↓reduceIte]; exact hD_int s hs
    · simp only [D_tr, hs, ↓reduceIte]; exact integrable_zero _ _ _
  have hDtr_bdd : ∀ s < m, ∀ᵐ ω ∂μ, |D_tr s ω| ≤ c := fun s hs ↦ by
    simp only [D_tr, hs, ↓reduceIte]; exact hD_bdd s hs
  have hDtr_mean : ∀ s, μ[D_tr s | ℱ s] =ᵐ[μ] 0 := fun s ↦ by
    by_cases hs : s < m
    · simp only [D_tr, hs, ↓reduceIte]; exact hD_mean s
    · simp only [D_tr, hs, ↓reduceIte]
      have h0 : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl
      rw [h0, condExp_zero]
  let Mt : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, D_tr s ω
  have hMt_eq : ∀ t ≤ m, ∀ ω, Mt t ω = M t ω := fun t ht ω ↦
    Finset.sum_congr rfl fun s hs ↦ by
      have hsm : s < m := (Finset.mem_range.mp hs).trans_le ht
      simp [D_tr, hsm]
  have hMt_mart : Martingale Mt ℱ μ := by
    have hadp : StronglyAdapted ℱ Mt := fun t ↦ by
      have hfn : Mt t = ∑ s ∈ Finset.range t, D_tr s := by ext ω; simp [Mt]
      rw [hfn]
      exact Finset.stronglyMeasurable_sum _ fun s hs ↦
        (hDtr_meas s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
    have hint : ∀ t, Integrable (Mt t) μ := fun t ↦ by
      have hfn : Mt t = ∑ s ∈ Finset.range t, D_tr s := by ext ω; simp [Mt]
      rw [hfn]
      exact integrable_finsetSum' _ fun s _ ↦ hDtr_int s
    refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun s ↦ ?_
    have hdiff : Mt (s + 1) - Mt s = D_tr s := by
      ext ω; simp [Mt, Finset.sum_range_succ]
    rw [hdiff]
    exact hDtr_mean s
  have hone_side : ∀ {X : ℕ → Ω → ℝ}, Martingale X ℱ μ → (∀ ω, X 0 ω = 0) →
      (∀ s < m, ∀ᵐ ω ∂μ, |X (s + 1) ω - X s ω| ≤ c) →
      μ.real {ω | ∃ t ≤ m, u ≤ X t ω} ≤ Real.exp (-u ^ 2 / (2 * (m : ℝ) * c ^ 2)) := by
    intro X hX hX0 hX_bdd
    let τ : Ω → WithTop ℕ := hittingAfter X (Set.Ici u) 0
    have hτ : IsStoppingTime ℱ τ := by
      intro t
      have hset : {ω | τ ω ≤ (t : WithTop ℕ)} =
          ⋃ s ∈ Finset.range (t + 1), {ω | u ≤ X s ω} := by
        ext ω
        simp only [τ, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
          Nat.lt_succ_iff, exists_prop]
        change hittingAfter X (Set.Ici u) 0 ω ≤ WithTop.some t ↔ _
        rw [hittingAfter_le_iff]
        simp only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_Ici]
      change MeasurableSet[ℱ t] {ω | τ ω ≤ (t : WithTop ℕ)}
      rw [hset]
      refine Finset.measurableSet_biUnion _ fun s hs ↦ ?_
      have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact ℱ.mono hs_le _ (measurableSet_Ici.preimage (hX.stronglyAdapted s).measurable)
    let Xstop : ℕ → Ω → ℝ := stoppedProcess X τ
    have hXstop_adp : StronglyAdapted ℱ Xstop := hX.stronglyAdapted.stoppedProcess_of_discrete hτ
    have hXstop_sup : Supermartingale Xstop ℱ μ :=
      (hX.neg.submartingale.stoppedProcess hτ).neg.congr hXstop_adp
        (fun t ↦ Filter.Eventually.of_forall fun ω ↦ by simp [Xstop, stoppedProcess])
    have hXstop_0 : ∀ ω, Xstop 0 ω = 0 := fun ω ↦ by
      simp [Xstop, stoppedProcess, hX0]
    have hXstop_bdd : ∀ s < m, ∀ᵐ ω ∂μ, |Xstop (s + 1) ω - Xstop s ω| ≤ c := fun s hs ↦ by
      filter_upwards [hX_bdd s hs] with ω hω
      by_cases hlt : WithTop.some s < τ ω
      · have hs0 : WithTop.some s ≤ τ ω := hlt.le
        have hs1 : WithTop.some (s + 1) ≤ τ ω := by
          cases hτw : τ ω with
          | top => exact le_top
          | coe r =>
            rw [hτw] at hlt
            exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))
        have hd : Xstop (s + 1) ω - Xstop s ω = X (s + 1) ω - X s ω := by
          dsimp [Xstop]
          rw [stoppedProcess_eq_of_le hs1, stoppedProcess_eq_of_le hs0]
        rwa [hd]
      · have hle : τ ω ≤ WithTop.some s := not_lt.mp hlt
        have hle1 : τ ω ≤ WithTop.some (s + 1) :=
          hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ s))
        have hd : Xstop (s + 1) ω - Xstop s ω = 0 := by
          dsimp [Xstop]
          rw [stoppedProcess_eq_of_ge hle1, stoppedProcess_eq_of_ge hle, sub_self]
        rw [hd, abs_zero]
        exact hc
    have hsub : {ω | ∃ t ≤ m, u ≤ X t ω} ⊆ {ω | u ≤ Xstop m ω - Xstop 0 ω} := by
      intro ω ⟨t, htm, htu⟩
      simp only [Set.mem_ofPred_eq, hXstop_0, sub_zero]
      have hτ_le_t : τ ω ≤ (t : WithTop ℕ) := by
        rw [← WithTop.coe_natCast t, hittingAfter_le_iff]
        exact ⟨t, ⟨Nat.zero_le t, le_rfl⟩, htu⟩
      have hτ_le_m : τ ω ≤ (m : WithTop ℕ) := hτ_le_t.trans (WithTop.coe_le_coe.mpr htm)
      have hmem : X (τ ω).untopA ω ∈ Set.Ici u :=
        hittingAfter_mem_set ⟨t, Nat.zero_le t, htu⟩
      rw [← WithTop.coe_natCast m] at hτ_le_m
      have heq : Xstop m ω = X (τ ω).untopA ω := stoppedProcess_eq_of_ge hτ_le_m
      rw [heq]
      exact hmem
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (hXstop_sup.measureReal_sub_ge_le_exp_const hc m hXstop_bdd hu.le)
  have hpos := hone_side hMt_mart (fun _ ↦ by simp [Mt]) (fun s hs ↦ by
    filter_upwards [hDtr_bdd s hs] with ω hω
    simpa [Mt, Finset.sum_range_succ] using hω)
  have hneg := hone_side hMt_mart.neg (fun _ ↦ by simp [Mt]) (fun s hs ↦ by
    filter_upwards [hDtr_bdd s hs] with ω hω
    simpa [Mt, Finset.sum_range_succ, abs_neg] using hω)
  have hunion : {ω | ∃ t ≤ m, u ≤ |M t ω|} ⊆
      {ω | ∃ t ≤ m, u ≤ Mt t ω} ∪ {ω | ∃ t ≤ m, u ≤ (-Mt) t ω} := by
    intro ω ⟨t, htm, htu⟩
    rw [← hMt_eq t htm ω] at htu
    rcases le_total 0 (Mt t ω) with h0 | h0
    · left; exact ⟨t, htm, by rwa [abs_of_nonneg h0] at htu⟩
    · right; exact ⟨t, htm, by simpa only [Pi.neg_apply] using (abs_of_nonpos h0 ▸ htu)⟩
  calc
    μ.real {ω | ∃ t ≤ m, u ≤ |M t ω|}
      ≤ μ.real ({ω | ∃ t ≤ m, u ≤ Mt t ω} ∪ {ω | ∃ t ≤ m, u ≤ (-Mt) t ω}) :=
        measureReal_mono hunion (measure_ne_top _ _)
    _ ≤ μ.real {ω | ∃ t ≤ m, u ≤ Mt t ω} + μ.real {ω | ∃ t ≤ m, u ≤ (-Mt) t ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (2 * (m : ℝ) * c ^ 2)) +
          Real.exp (-u ^ 2 / (2 * (m : ℝ) * c ^ 2)) := add_le_add hpos hneg
    _ = 2 * Real.exp (-u ^ 2 / (2 * (m : ℝ) * c ^ 2)) := by ring

/-- **Non-asymptotic Differential Equation Method (Theorem 2.1, Warnke Lemma 9 repaired form for
`γ ≥ 0`)**: given bounded open `𝒟 ⊆ ℝ × (Fin a → ℝ)`, `L`-Lipschitz `F` bounded by `R ≥ 1` on
`𝒟` (`0 ≤ s ≤ S`), an ODE solution `y` on `[0, σ₀]` staying at `ℓ^∞`-distance `≥ 3 λ exp (L S)`
from `∂𝒟` throughout `[0, σ₀)`, adapted `Y` with initial error `≤ λ n`, an adapted stopping time
`T`, an adapted step-good family `B t ∈ ℱ (t + 1)` on which `|Y_k(t+1) - Y_k(t)| ≤ β` and whose
bad-step complement on `{t ≤ T ∧ t < T_𝒟}` is contained in `Goodᶜ` (`μ.real Goodᶜ ≤ γ`), and the
good-step trend bound `|μ[(B t).indicator (Y_k(t+1) - Y_k(t)) | ℱ t] - F_k(t/n, Y(t)/n)| ≤ δ` a.e.
on `{t ≤ T ∧ t < T_𝒟}`, with `λ ≥ δ * (if 0 < L then min S L⁻¹ else S) + R / n`, the trajectory
stays within `3 λ exp (L S) n` of `y(t / n) * n` for all `t ≤ min (T ω) ⌊σ₀ * n⌋₊` with probability
at least `1 - 2 * a * exp (-n * λ^2 / (8 * S * β^2)) - γ`. -/
theorem differential_equation_method {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a n : ℕ} (hn : 1 ≤ n)
    {𝒟 : Set (ℝ × (Fin a → ℝ))} (h𝒟_open : IsOpen 𝒟) (h𝒟_bdd : Bornology.IsBounded 𝒟)
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {L R S : ℝ}
    (hL : 0 ≤ L) (hR : 1 ≤ R) (hS : 0 < S)
    (hF_lip : ∀ k : Fin a, ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, |F k p - F k q| ≤ L * dist p q)
    (hF_bdd : ∀ k : Fin a, ∀ p ∈ 𝒟, p.1 ∈ Set.Icc 0 S → |F k p| ≤ R)
    {ℱ : Filtration ℕ mΩ} {Y : Fin a → ℕ → Ω → ℝ}
    (hY_adp : ∀ k : Fin a, StronglyAdapted ℱ (Y k))
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    {δ β γ lam : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (_hγ : 0 ≤ γ)
    (hlam : δ * (if 0 < L then min S L⁻¹ else S) + R / n ≤ lam)
    {y₀ : Fin a → ℝ} (hinit : ∀ ω, ∀ k : Fin a, |Y k 0 ω - y₀ k * n| ≤ lam * n)
    {B : ℕ → Set Ω} (hB_meas : ∀ t, MeasurableSet[ℱ (t + 1)] (B t))
    (hB_bdd : ∀ t k ω, ω ∈ B t → |Y k (t + 1) ω - Y k t ω| ≤ β)
    {Good : Set Ω} (hGood_prob : μ.real Goodᶜ ≤ γ)
    (hGood_sub : ∀ ω ∈ Good, ∀ t : ℕ,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω → ω ∈ B t)
    (htrend : ∀ t : ℕ, ∀ k : Fin a, ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
      |μ[(B t).indicator (fun ω' ↦ Y k (t + 1) ω' - Y k t ω') | ℱ t] ω -
        F k (scaledState n Y t ω)| ≤ δ)
    {σ₀ : ℝ} (hσ0 : 0 ≤ σ₀) (hσS : σ₀ ≤ S)
    {y : ℝ → Fin a → ℝ} (hy : IsODESystemSolOn F 𝒟 y₀ σ₀ y)
    (hdist : ∀ s ∈ Set.Ico 0 σ₀,
      3 * lam * Real.exp (L * S) ≤ Metric.infDist (s, y s) (frontier 𝒟)) :
    1 - 2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) - γ ≤
      μ.real {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊σ₀ * n⌋₊ →
        ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| <
          3 * lam * Real.exp (L * S) * n} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmin_nn : 0 ≤ if 0 < L then min S L⁻¹ else S := by
    split_ifs with hL_pos
    · exact le_min hS.le (inv_nonneg.mpr hL_pos.le)
    · exact hS.le
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  set m : ℕ := ⌊σ₀ * n⌋₊
  have hm_le_σ : (m : ℝ) ≤ σ₀ * n := Nat.floor_le (mul_nonneg hσ0 hn_pos.le)
  have hm_le_S : (m : ℝ) ≤ S * n := hm_le_σ.trans (mul_le_mul_of_nonneg_right hσS hn_pos.le)
  let GoodEv : Set Ω := {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ m →
    ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| < 3 * lam * Real.exp (L * S) * n}
  have hGoodEv_meas : MeasurableSet GoodEv := by
    have hrewrite : GoodEv = ⋂ t ∈ Finset.range (m + 1),
        ({ω | (t : WithTop ℕ) ≤ T ω}ᶜ ∪
          ⋂ k : Fin a, {ω | |Y k t ω - y ((t : ℝ) / n) k * n| <
            3 * lam * Real.exp (L * S) * n}) := by
      ext ω
      simp only [GoodEv, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro h t htm
        by_cases htT : (t : WithTop ℕ) ≤ T ω
        · exact Or.inr (fun k ↦ h t htT htm k)
        · exact Or.inl htT
      · intro h t htT htm k
        rcases h t htm with hnot | hall
        · exact (hnot htT).elim
        · exact hall k
    rw [hrewrite]
    refine Finset.measurableSet_biInter _ fun t _ ↦ MeasurableSet.union ?_ ?_
    · have hlt_set : {ω | (t : WithTop ℕ) ≤ T ω}ᶜ =
          ⋃ s ∈ Finset.range t, {ω | T ω ≤ (s : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion,
          Finset.mem_range]
        constructor
        · intro hlt
          cases hTw : T ω with
          | top => rw [hTw] at hlt; exact (not_top_lt hlt).elim
          | coe r =>
            rw [hTw] at hlt
            exact ⟨r, WithTop.coe_lt_coe.mp hlt, le_rfl⟩
        · rintro ⟨s, hst, hTs⟩
          exact hTs.trans_lt (WithTop.coe_lt_coe.mpr hst)
      rw [hlt_set]
      exact Finset.measurableSet_biUnion _ fun s _ ↦ ℱ.le s _ (hT s)
    · refine MeasurableSet.iInter fun k ↦ ?_
      have hm_fun : Measurable fun ω ↦ |Y k t ω - y ((t : ℝ) / n) k * n| :=
        continuous_abs.measurable.comp
          (((hY_adp k t).mono (ℱ.le t)).measurable.sub measurable_const)
      exact measurableSet_Iio.preimage hm_fun
  have hT𝒟 : IsStoppingTime ℱ (domainExitTime n 𝒟 Y) :=
    isStoppingTime_domainExitTime h𝒟_open.measurableSet hY_adp
  let Act : ℕ → Set Ω := fun s ↦
    {ω | (s : WithTop ℕ) ≤ T ω ∧ (s : WithTop ℕ) < domainExitTime n 𝒟 Y ω}
  have hAct_meas : ∀ s, MeasurableSet[ℱ s] (Act s) := fun s ↦ by
    have h1 : MeasurableSet[ℱ s] {ω | (s : WithTop ℕ) ≤ T ω} := by
      have hc : {ω | (s : WithTop ℕ) ≤ T ω} =
          (⋃ r ∈ Finset.range s, {ω | T ω ≤ (r : WithTop ℕ)})ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
          not_exists]
        constructor
        · intro hle r hrs hTr
          exact not_lt_of_ge hle (hTr.trans_lt (WithTop.coe_lt_coe.mpr hrs))
        · intro hall
          by_contra! hlt
          cases hTw : T ω with
          | top => rw [hTw] at hlt; exact not_top_lt hlt
          | coe r =>
            rw [hTw] at hlt
            exact hall r (WithTop.coe_lt_coe.mp hlt) (hTw ▸ le_rfl)
      rw [hc]
      exact (Finset.measurableSet_biUnion _ fun r hr ↦
        ℱ.mono (Finset.mem_range.mp hr).le _ (hT r)).compl
    have h2 : MeasurableSet[ℱ s] {ω | (s : WithTop ℕ) < domainExitTime n 𝒟 Y ω} := by
      have hc : {ω | (s : WithTop ℕ) < domainExitTime n 𝒟 Y ω} =
          {ω | domainExitTime n 𝒟 Y ω ≤ (s : WithTop ℕ)}ᶜ := by
        ext ω; simp [not_le]
      rw [hc]
      exact (hT𝒟 s).compl
    exact h1.inter h2
  let Z : Fin a → ℕ → Ω → ℝ := fun k s ↦
    (Act s).indicator ((B s).indicator fun ω ↦ Y k (s + 1) ω - Y k s ω)
  have hZ_meas : ∀ k s, StronglyMeasurable[ℱ (s + 1)] (Z k s) := fun k s ↦ by
    have hdiff : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ Y k (s + 1) ω - Y k s ω) :=
      (hY_adp k (s + 1)).sub ((hY_adp k s).mono (ℱ.mono (Nat.le_succ s)))
    exact (hdiff.indicator (hB_meas s)).indicator (ℱ.mono (Nat.le_succ s) _ (hAct_meas s))
  have hZ_bdd : ∀ k s ω, |Z k s ω| ≤ β := fun k s ω ↦ by
    dsimp [Z]
    by_cases hA : ω ∈ Act s
    · rw [Set.indicator_of_mem hA]
      by_cases hB : ω ∈ B s
      · rw [Set.indicator_of_mem hB]; exact hB_bdd s k ω hB
      · rw [Set.indicator_of_notMem hB, abs_zero]; exact hβ
    · rw [Set.indicator_of_notMem hA, abs_zero]; exact hβ
  have hZ_int : ∀ k s, Integrable (Z k s) μ := fun k s ↦
    Integrable.of_bound ((hZ_meas k s).mono (ℱ.le (s + 1))).aestronglyMeasurable β
      (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hZ_bdd k s ω)
  let cExp : Fin a → ℕ → Ω → ℝ := fun k s ↦ μ[Z k s | ℱ s]
  let D : Fin a → ℕ → Ω → ℝ := fun k s ω ↦ Z k s ω - cExp k s ω
  have hcExp_bdd : ∀ k s, ∀ᵐ ω ∂μ, |cExp k s ω| ≤ β := fun k s ↦ by
    have hup : Z k s ≤ᵐ[μ] fun _ ↦ β :=
      Filter.Eventually.of_forall fun ω ↦ (le_abs_self _).trans (hZ_bdd k s ω)
    have hlow : (fun _ ↦ -β) ≤ᵐ[μ] Z k s :=
      Filter.Eventually.of_forall fun ω ↦ (abs_le.mp (hZ_bdd k s ω)).1
    have hce_up := condExp_mono (m := ℱ s) (hZ_int k s) (integrable_const β) hup
    have hce_low := condExp_mono (m := ℱ s) (integrable_const (-β)) (hZ_int k s) hlow
    rw [condExp_const (ℱ.le s)] at hce_up hce_low
    filter_upwards [hce_up, hce_low] with ω hu hl
    exact abs_le.mpr ⟨hl, hu⟩
  have hD_meas : ∀ k s, StronglyMeasurable[ℱ (s + 1)] (D k s) := fun k s ↦
    (hZ_meas k s).sub ((stronglyMeasurable_condExp).mono (ℱ.mono (Nat.le_succ s)))
  have hD_bdd : ∀ k s, ∀ᵐ ω ∂μ, |D k s ω| ≤ 2 * β := fun k s ↦ by
    filter_upwards [hcExp_bdd k s] with ω hω
    calc
      |Z k s ω - cExp k s ω| ≤ |Z k s ω| + |cExp k s ω| := abs_sub _ _
      _ ≤ β + β := add_le_add (hZ_bdd k s ω) hω
      _ = 2 * β := by ring
  have hD_mean : ∀ k s, μ[D k s | ℱ s] =ᵐ[μ] 0 := fun k s ↦ by
    have hce_sub := condExp_sub (hZ_int k s) (integrable_condExp (m := ℱ s) (f := Z k s)) (ℱ s)
    have hce_id : μ[cExp k s | ℱ s] = cExp k s :=
      condExp_of_stronglyMeasurable (ℱ.le s) stronglyMeasurable_condExp
        (integrable_condExp (m := ℱ s) (f := Z k s))
    change μ[Z k s - cExp k s | ℱ s] =ᵐ[μ] 0
    filter_upwards [hce_sub] with ω hω
    simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢
    rw [hω, hce_id, sub_self]
  have hcExp_trend : ∀ k s, ∀ᵐ ω ∂μ, ω ∈ Act s →
      |cExp k s ω - F k (scaledState n Y s ω)| ≤ δ := fun k s ↦ by
    have hraw_int : Integrable ((B s).indicator fun ω' ↦ Y k (s + 1) ω' - Y k s ω') μ :=
      Integrable.of_bound
        ((((hY_adp k (s + 1)).sub ((hY_adp k s).mono (ℱ.mono (Nat.le_succ s)))).indicator
          (hB_meas s)).mono (ℱ.le (s + 1))).aestronglyMeasurable β
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          by_cases hB : ω ∈ B s
          · rw [Set.indicator_of_mem hB]; exact hB_bdd s k ω hB
          · rw [Set.indicator_of_notMem hB, abs_zero]; exact hβ)
    have hind_ce := condExp_indicator hraw_int (hAct_meas s)
    filter_upwards [hind_ce, htrend s k] with ω hce htr hA
    have h1 : cExp k s ω =
        μ[(B s).indicator (fun ω' ↦ Y k (s + 1) ω' - Y k s ω') | ℱ s] ω := by
      dsimp [cExp, Z]
      rw [hce, Set.indicator_of_mem hA]
    rw [h1]
    exact htr hA.1 hA.2
  have hae_trend_all : ∀ᵐ ω ∂μ, ∀ k : Fin a, ∀ s ∈ Finset.range m,
      ω ∈ Act s → |cExp k s ω - F k (scaledState n Y s ω)| ≤ δ := by
    rw [ae_all_iff]
    intro k
    exact (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ ↦ hcExp_trend k s
  let BadTrend : Set Ω :=
    {ω | ¬ ∀ k : Fin a, ∀ s ∈ Finset.range m, ω ∈ Act s →
      |cExp k s ω - F k (scaledState n Y s ω)| ≤ δ}
  have hBadTrend_zero : μ BadTrend = 0 := ae_iff.mp hae_trend_all
  let BadMart : Fin a → Set Ω := fun k ↦
    {ω | ∃ t ≤ m, lam * n ≤ |∑ s ∈ Finset.range t, D k s ω|}
  have hBadMart_le : ∀ k : Fin a,
      μ.real (BadMart k) ≤ 2 * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) := fun k ↦ by
    by_cases hm0 : m = 0
    · have hBm_empty : BadMart k = ∅ := by
        ext ω
        simp only [BadMart, hm0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and, not_le]
        intro t ht
        obtain rfl : t = 0 := Nat.le_zero.mp ht
        simp [mul_pos hlam_pos hn_pos]
      rw [hBm_empty, measureReal_empty]
      positivity
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have h0 := maximal_azuma_martingale_bound (c := 2 * β) (u := lam * n)
        (by linarith) (mul_pos hlam_pos hn_pos) m (hD_meas k) (fun s _ ↦ hD_bdd k s) (hD_mean k)
      refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rcases hβ.eq_or_lt with rfl | hβ_pos
      · simp
      · have hden1 : 0 < 2 * (m : ℝ) * (2 * β) ^ 2 := by positivity
        have hnum : 0 ≤ (lam * n) ^ 2 := sq_nonneg _
        have hle_den : 2 * (m : ℝ) * (2 * β) ^ 2 ≤ 8 * S * n * β ^ 2 := by
          have : (m : ℝ) ≤ S * n := hm_le_S
          nlinarith [sq_nonneg β]
        have hdiv : (lam * n) ^ 2 / (8 * S * n * β ^ 2) ≤
            (lam * n) ^ 2 / (2 * (m : ℝ) * (2 * β) ^ 2) :=
          div_le_div_of_nonneg_left hnum hden1 hle_den
        have heq : (lam * n) ^ 2 / (8 * S * n * β ^ 2) =
            (n : ℝ) * lam ^ 2 / (8 * S * β ^ 2) := by
          field_simp [hn_pos.ne', hS.ne', hβ_pos.ne']
        have h1 : -(lam * n) ^ 2 / (2 * (m : ℝ) * (2 * β) ^ 2) =
            -((lam * n) ^ 2 / (2 * (m : ℝ) * (2 * β) ^ 2)) := by ring
        have h2 : -(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2) =
            -((n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) := by ring
        linarith
  have hGood_compl_sub :
      GoodEvᶜ ⊆ Goodᶜ ∪ BadTrend ∪ ⋃ k ∈ (Finset.univ : Finset (Fin a)), BadMart k := by
    intro ω hω_bad
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ,
      not_or, not_not, not_exists] at hnot
    rcases hnot with ⟨⟨hω_good, hω_trend_not⟩, hω_mart⟩
    have hω_trend : ∀ k : Fin a, ∀ s ∈ Finset.range m, ω ∈ Act s →
        |cExp k s ω - F k (scaledState n Y s ω)| ≤ δ := by
      simpa [BadTrend] using hω_trend_not
    have hω_mart_lt : ∀ k : Fin a, ∀ t ≤ m, |∑ s ∈ Finset.range t, D k s ω| < lam * n :=
      fun k t htm ↦ lt_of_not_ge fun hge ↦ hω_mart k trivial ⟨t, htm, hge⟩
    by_cases ha0 : a = 0
    · exact hω_bad fun _ _ _ k ↦ (ha0 ▸ k).elim0
    · have _ : Nonempty (Fin a) := ⟨⟨0, Nat.pos_of_ne_zero ha0⟩⟩
      let e' : ℕ → ℝ := fun t ↦
        if (t : WithTop ℕ) ≤ T ω ∧ t ≤ m then
          Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin a ↦ |Y k t ω - y ((t : ℝ) / n) k * n|)
        else 0
      have he'_nn : ∀ t, 0 ≤ e' t := fun t ↦ by
        dsimp [e']
        split_ifs
        · exact le_trans (abs_nonneg _)
            (Finset.le_sup' (f := fun k : Fin a ↦ |Y k t ω - y ((t : ℝ) / n) k * n|)
              (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero ha0⟩))
        · exact le_rfl
      have hmain_ind : ∀ t ≤ m,
          e' t < 2 * lam * n + ∑ s ∈ Finset.range t, (δ + L * (e' s + R) / n) ∧
          ((t : WithTop ℕ) ≤ T ω → t < m → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω) := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro htm
          have hprev_lt : ∀ s < t, e' s < 3 * lam * Real.exp (L * S) * n := fun s hst ↦ by
            have hprefix : ∀ r ≤ s, e' r < 2 * lam * n +
                ∑ j ∈ Finset.range r, (δ + L * (e' j + R) / n) := fun r hrs ↦
              (ih r (hrs.trans_lt hst) (hrs.trans (hst.le.trans htm))).1
            exact discrete_gronwall_bound (Nat.pos_of_ne_zero (by omega)) hL (by linarith) hS hδ
              hlam ((Nat.cast_le.mpr (hst.le.trans htm)).trans hm_le_S) hprefix s le_rfl
          have he'_lt : e' t < 2 * lam * n + ∑ s ∈ Finset.range t, (δ + L * (e' s + R) / n) := by
            by_cases htT : (t : WithTop ℕ) ≤ T ω
            · dsimp [e']
              simp only [htT, htm, and_self, ↓reduceIte, Finset.sup'_lt_iff]
              intro k _
              have hact_prev : ∀ s ∈ Finset.range t, ω ∈ Act s := fun s hs ↦ by
                have hst : s < t := Finset.mem_range.mp hs
                have hsT : (s : WithTop ℕ) ≤ T ω :=
                  (WithTop.coe_le_coe.mpr hst.le).trans htT
                exact ⟨hsT, (ih s hst (hst.le.trans htm)).2 hsT (hst.trans_le htm)⟩
              have htel : Y k t ω - y ((t : ℝ) / n) k * n =
                  (Y k 0 ω - y₀ k * n) + (∑ s ∈ Finset.range t, D k s ω) +
                    ∑ s ∈ Finset.range t,
                      (cExp k s ω -
                        (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k)) := by
                have hsum_Z : ∑ s ∈ Finset.range t, Z k s ω = Y k t ω - Y k 0 ω := by
                  have hterm : ∀ s ∈ Finset.range t, Z k s ω = Y k (s + 1) ω - Y k s ω := by
                    intro s hs
                    have hA : ω ∈ Act s := hact_prev s hs
                    have hB : ω ∈ B s := hGood_sub ω hω_good s hA.1 hA.2
                    simp [Z, hA, hB]
                  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun s ↦ Y k s ω) t]
                have hsum_y : ∑ s ∈ Finset.range t,
                    (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k) =
                    y ((t : ℝ) / n) k * n - y₀ k * n := by
                  have hy0 : y 0 k = y₀ k := congrFun (isODESystemSolOn_iff.mp hy).2.1 k
                  have hcongr : ∑ s ∈ Finset.range t,
                      (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k) =
                      ∑ s ∈ Finset.range t,
                        (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n) :=
                    Finset.sum_congr rfl fun s _ ↦ by ring
                  rw [hcongr, Finset.sum_range_sub (fun s ↦ y ((s : ℝ) / n) k * n) t]
                  simp [hy0]
                have hsum_D : ∑ s ∈ Finset.range t, D k s ω =
                    (∑ s ∈ Finset.range t, Z k s ω) - ∑ s ∈ Finset.range t, cExp k s ω := by
                  simp only [D, Finset.sum_sub_distrib]
                rw [hsum_D, hsum_Z, Finset.sum_sub_distrib, hsum_y]
                ring
              rw [htel]
              have hterm_bd : ∀ s ∈ Finset.range t,
                  |cExp k s ω -
                      (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k)| ≤
                    δ + L * (e' s + R) / n := fun s hs ↦ by
                have hst : s < t := Finset.mem_range.mp hs
                have hsm : s < m := hst.trans_le htm
                have hA : ω ∈ Act s := hact_prev s hs
                have htr := hω_trend k s (Finset.mem_range.mpr hsm) hA
                have hs1_le : (s + 1 : ℝ) ≤ σ₀ * n := by
                  have h1 : s + 1 ≤ m := Nat.succ_le_of_lt hsm
                  exact (by exact_mod_cast h1 : (s + 1 : ℝ) ≤ (m : ℝ)).trans hm_le_σ
                have hmem_Y : scaledState n Y s ω ∈ 𝒟 :=
                  (lt_domainExitTime_iff.mp hA.2) s le_rfl
                have hbd_Y : ∀ j : Fin a, |Y j s ω - y ((s : ℝ) / n) j * n| ≤ e' s := fun j ↦ by
                  dsimp [e']
                  simp only [hA.1, hsm.le, and_self, ↓reduceIte]
                  exact Finset.le_sup' (f := fun i : Fin a ↦ |Y i s ω - y ((s : ℝ) / n) i * n|)
                    (Finset.mem_univ j)
                have heul := euler_step_bound hL hR hF_lip
                  (fun j p hp hp1 ↦ hF_bdd j p hp ⟨hp1.1, hp1.2.trans hσS⟩) hy
                  (Nat.pos_of_ne_zero (by omega)) hs1_le (he'_nn s) hmem_Y hbd_Y k
                calc
                  |cExp k s ω -
                      (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k)|
                    = |(cExp k s ω - F k (scaledState n Y s ω)) +
                        (F k (scaledState n Y s ω) -
                          (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k))| := by
                      ring_nf
                  _ ≤ |cExp k s ω - F k (scaledState n Y s ω)| +
                        |F k (scaledState n Y s ω) -
                          (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k)| :=
                      abs_add_le _ _
                  _ ≤ δ + L * (e' s + R) / n := add_le_add htr heul
              have hsum_abs :
                  |∑ s ∈ Finset.range t, (cExp k s ω -
                      (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k))| ≤
                    ∑ s ∈ Finset.range t, (δ + L * (e' s + R) / n) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
              have hinit_k := hinit ω k
              have hmart_k := hω_mart_lt k t htm
              calc
                |(Y k 0 ω - y₀ k * n) + (∑ s ∈ Finset.range t, D k s ω) +
                    ∑ s ∈ Finset.range t,
                      (cExp k s ω -
                        (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k))|
                  ≤ |(Y k 0 ω - y₀ k * n) + (∑ s ∈ Finset.range t, D k s ω)| +
                      |∑ s ∈ Finset.range t, (cExp k s ω -
                        (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k))| :=
                    abs_add_le _ _
                _ ≤ |Y k 0 ω - y₀ k * n| + |∑ s ∈ Finset.range t, D k s ω| +
                      |∑ s ∈ Finset.range t, (cExp k s ω -
                        (n : ℝ) * (y (((s + 1 : ℕ) : ℝ) / n) k - y ((s : ℝ) / n) k))| := by
                    linarith [abs_add_le (Y k 0 ω - y₀ k * n) (∑ s ∈ Finset.range t, D k s ω)]
                _ < 2 * lam * n + ∑ s ∈ Finset.range t, (δ + L * (e' s + R) / n) := by linarith
            · dsimp [e']
              rw [ite_eq_right_iff.mpr (fun h ↦ (htT h.1).elim)]
              have hsum_nn : 0 ≤ ∑ s ∈ Finset.range t, (δ + L * (e' s + R) / n) :=
                Finset.sum_nonneg fun s _ ↦ by
                  have := he'_nn s
                  positivity
              linarith [mul_pos hlam_pos hn_pos]
          refine ⟨he'_lt, fun htT htm_lt ↦ ?_⟩
          have he'_gron : e' t < 3 * lam * Real.exp (L * S) * n := by
            have hprefix : ∀ r ≤ t, e' r < 2 * lam * n +
                ∑ j ∈ Finset.range r, (δ + L * (e' j + R) / n) := fun r hrt ↦ by
              rcases hrt.eq_or_lt with rfl | hr_lt
              · exact he'_lt
              · exact (ih r hr_lt (hr_lt.le.trans htm)).1
            exact discrete_gronwall_bound (Nat.pos_of_ne_zero (by omega)) hL (by linarith) hS hδ
              hlam ((Nat.cast_le.mpr htm).trans hm_le_S) hprefix t le_rfl
          rw [lt_domainExitTime_iff]
          intro s hst
          rcases hst.eq_or_lt with hst_eq | hs_lt
          · rw [hst_eq]
            have ht_lt_σ : (t : ℝ) / n < σ₀ := by
              rw [div_lt_iff₀ hn_pos]
              have h1 : (t + 1 : ℕ) ≤ m := Nat.succ_le_of_lt htm_lt
              have h2 : (t : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
              linarith
            have hmem_y : ((t : ℝ) / n, y ((t : ℝ) / n)) ∈ 𝒟 :=
              (isODESystemSolOn_iff.mp hy).2.2.2.1 ((t : ℝ) / n)
                ⟨div_nonneg (Nat.cast_nonneg t) hn_pos.le, ht_lt_σ⟩
            have hinf_eq : Metric.infDist ((t : ℝ) / n, y ((t : ℝ) / n)) 𝒟ᶜ =
                Metric.infDist ((t : ℝ) / n, y ((t : ℝ) / n)) (frontier 𝒟) :=
              infDist_compl_eq_infDist_frontier_of_isBounded h𝒟_bdd hmem_y
            have hdist_lt : dist (scaledState n Y t ω) ((t : ℝ) / n, y ((t : ℝ) / n)) <
                Metric.infDist ((t : ℝ) / n, y ((t : ℝ) / n)) 𝒟ᶜ := by
              have hdist_le : dist (scaledState n Y t ω) ((t : ℝ) / n, y ((t : ℝ) / n)) <
                  3 * lam * Real.exp (L * S) := by
                rw [scaledState_apply, Prod.dist_eq, dist_self, max_lt_iff]
                refine ⟨by positivity, ?_⟩
                rw [dist_pi_lt_iff (by positivity)]
                intro k
                rw [Real.dist_eq]
                have hfac : Y k t ω / n - y ((t : ℝ) / n) k =
                    (Y k t ω - y ((t : ℝ) / n) k * n) / n := by field_simp [hn_pos.ne']
                rw [hfac, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
                have hle_e' : |Y k t ω - y ((t : ℝ) / n) k * n| ≤ e' t := by
                  dsimp [e']
                  simp only [htT, htm, and_self, ↓reduceIte]
                  exact Finset.le_sup' (f := fun j : Fin a ↦ |Y j t ω - y ((t : ℝ) / n) j * n|)
                    (Finset.mem_univ k)
                exact hle_e'.trans_lt he'_gron
              rw [hinf_eq]
              exact lt_of_lt_of_le hdist_le
                (hdist ((t : ℝ) / n) ⟨div_nonneg (Nat.cast_nonneg t) hn_pos.le, ht_lt_σ⟩)
            exact Metric.ball_infDist_compl_subset hdist_lt
          · have hsT : (s : WithTop ℕ) ≤ T ω :=
              (WithTop.coe_le_coe.mpr hs_lt.le).trans htT
            exact (lt_domainExitTime_iff.mp
              ((ih s hs_lt (hs_lt.le.trans htm)).2 hsT (hs_lt.trans htm_lt))) s le_rfl
      have hfinal : ∀ t ≤ m, e' t < 3 * lam * Real.exp (L * S) * n :=
        discrete_gronwall_bound (Nat.pos_of_ne_zero (by omega)) hL (by linarith) hS hδ hlam
          hm_le_S (fun t htm ↦ (hmain_ind t htm).1)
      apply hω_bad
      intro t htT htm k
      have hle_e' : |Y k t ω - y ((t : ℝ) / n) k * n| ≤ e' t := by
        dsimp [e']
        simp only [htT, htm, and_self, ↓reduceIte]
        exact Finset.le_sup' (f := fun j : Fin a ↦ |Y j t ω - y ((t : ℝ) / n) j * n|)
          (Finset.mem_univ k)
      exact hle_e'.trans_lt (hfinal t htm)
  have hcompl_le : μ.real GoodEvᶜ ≤
      2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) + γ := by
    have hbt : μ.real BadTrend = 0 := by rw [measureReal_def, hBadTrend_zero, ENNReal.toReal_zero]
    have hsum_mart : μ.real (⋃ k ∈ (Finset.univ : Finset (Fin a)), BadMart k) ≤
        2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) := by
      refine (measureReal_biUnion_finset_le Finset.univ BadMart).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ hBadMart_le k).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    linarith [measureReal_mono hGood_compl_sub (measure_ne_top μ _),
      measureReal_union_le (μ := μ) (Goodᶜ ∪ BadTrend)
        (⋃ k ∈ (Finset.univ : Finset (Fin a)), BadMart k),
      measureReal_union_le (μ := μ) Goodᶜ BadTrend, hGood_prob, hbt, hsum_mart]
  have hprob_eq := probReal_compl_eq_one_sub (μ := μ) hGoodEv_meas
  linarith

/-- **Differential Equation Method paired directly with a maximal ODE solution**
(`IsMaximalODESystemSol`): automatically derives `IsODESystemSolOn F 𝒟 y₀ σ₀ y` from the
boundary-distance separation hypothesis `3 * lam * exp (L * S) ≤ infDist (s, y s) (frontier 𝒟)`. -/
theorem differential_equation_method_maximal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a n : ℕ} (hn : 1 ≤ n)
    {𝒟 : Set (ℝ × (Fin a → ℝ))} (h𝒟_open : IsOpen 𝒟) (h𝒟_bdd : Bornology.IsBounded 𝒟)
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {L R S : ℝ}
    (hL : 0 ≤ L) (hR : 1 ≤ R) (hS : 0 < S)
    (hF_lip : ∀ k : Fin a, ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, |F k p - F k q| ≤ L * dist p q)
    (hF_bdd : ∀ k : Fin a, ∀ p ∈ 𝒟, p.1 ∈ Set.Icc 0 S → |F k p| ≤ R)
    {ℱ : Filtration ℕ mΩ} {Y : Fin a → ℕ → Ω → ℝ}
    (hY_adp : ∀ k : Fin a, StronglyAdapted ℱ (Y k))
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    {δ β γ lam : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hlam : δ * (if 0 < L then min S L⁻¹ else S) + R / n ≤ lam)
    {y₀ : Fin a → ℝ} (hinit : ∀ ω, ∀ k : Fin a, |Y k 0 ω - y₀ k * n| ≤ lam * n)
    {B : ℕ → Set Ω} (hB_meas : ∀ t, MeasurableSet[ℱ (t + 1)] (B t))
    (hB_bdd : ∀ t k ω, ω ∈ B t → |Y k (t + 1) ω - Y k t ω| ≤ β)
    {Good : Set Ω} (hGood_prob : μ.real Goodᶜ ≤ γ)
    (hGood_sub : ∀ ω ∈ Good, ∀ t : ℕ,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω → ω ∈ B t)
    (htrend : ∀ t : ℕ, ∀ k : Fin a, ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
      |μ[(B t).indicator (fun ω' ↦ Y k (t + 1) ω' - Y k t ω') | ℱ t] ω -
        F k (scaledState n Y t ω)| ≤ δ)
    {σ_max σ₀ : ℝ} (hσ0 : 0 ≤ σ₀) (hσS : σ₀ ≤ S)
    {y : ℝ → Fin a → ℝ} (hy : IsMaximalODESystemSol F 𝒟 y₀ σ_max y)
    (hdist : ∀ s ∈ Set.Ico 0 σ₀,
      3 * lam * Real.exp (L * S) ≤ Metric.infDist (s, y s) (frontier 𝒟)) :
    1 - 2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) - γ ≤
      μ.real {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊σ₀ * n⌋₊ →
        ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| <
          3 * lam * Real.exp (L * S) * n} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmin_nn : 0 ≤ if 0 < L then min S L⁻¹ else S := by
    split_ifs with hL_pos
    · exact le_min hS.le (inv_nonneg.mpr hL_pos.le)
    · exact hS.le
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  exact differential_equation_method hn h𝒟_open h𝒟_bdd hL hR hS hF_lip hF_bdd hY_adp hT
    hδ hβ hγ hlam hinit hB_meas hB_bdd hGood_prob hGood_sub htrend hσ0 hσS
    (hy.isODESystemSolOn_of_infDist_frontier_ge hσ0 (by positivity) hdist) hdist

/-- **Unconditional Differential Equation Method for `γ = 0`** (Theorem 2.1 with `γ = 0`):
when `|Y_k(t + 1) - Y_k(t)| ≤ β` holds deterministically on `{t ≤ T ∧ t < T_𝒟}`, the literal
untruncated trend hypothesis implies the exact concentration bound with probability at least
`1 - 2 * a * exp (-n * λ^2 / (8 * S * β^2))`. -/
theorem differential_equation_method_zero_gamma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a n : ℕ} (hn : 1 ≤ n)
    {𝒟 : Set (ℝ × (Fin a → ℝ))} (h𝒟_open : IsOpen 𝒟) (h𝒟_bdd : Bornology.IsBounded 𝒟)
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {L R S : ℝ}
    (hL : 0 ≤ L) (hR : 1 ≤ R) (hS : 0 < S)
    (hF_lip : ∀ k : Fin a, ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, |F k p - F k q| ≤ L * dist p q)
    (hF_bdd : ∀ k : Fin a, ∀ p ∈ 𝒟, p.1 ∈ Set.Icc 0 S → |F k p| ≤ R)
    {ℱ : Filtration ℕ mΩ} {Y : Fin a → ℕ → Ω → ℝ}
    (hY_adp : ∀ k : Fin a, StronglyAdapted ℱ (Y k))
    (hY_int : ∀ k : Fin a, ∀ t : ℕ, Integrable (Y k t) μ)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    {δ β lam : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hlam : δ * (if 0 < L then min S L⁻¹ else S) + R / n ≤ lam)
    {y₀ : Fin a → ℝ} (hinit : ∀ ω, ∀ k : Fin a, |Y k 0 ω - y₀ k * n| ≤ lam * n)
    (hbdd : ∀ t : ℕ, ∀ k : Fin a, ∀ ω : Ω,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
      |Y k (t + 1) ω - Y k t ω| ≤ β)
    (htrend : ∀ t : ℕ, ∀ k : Fin a, ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
      |μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω - F k (scaledState n Y t ω)| ≤ δ)
    {σ₀ : ℝ} (hσ0 : 0 ≤ σ₀) (hσS : σ₀ ≤ S)
    {y : ℝ → Fin a → ℝ} (hy : IsODESystemSolOn F 𝒟 y₀ σ₀ y)
    (hdist : ∀ s ∈ Set.Ico 0 σ₀,
      3 * lam * Real.exp (L * S) ≤ Metric.infDist (s, y s) (frontier 𝒟)) :
    1 - 2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) ≤
      μ.real {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊σ₀ * n⌋₊ →
        ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| <
          3 * lam * Real.exp (L * S) * n} := by
  let B : ℕ → Set Ω := fun t ↦ {ω | ∀ k : Fin a, |Y k (t + 1) ω - Y k t ω| ≤ β}
  have hB_meas : ∀ t, MeasurableSet[ℱ (t + 1)] (B t) := fun t ↦ by
    have heq : B t = ⋂ k : Fin a, {ω | |Y k (t + 1) ω - Y k t ω| ≤ β} := by ext ω; simp [B]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hm : Measurable[ℱ (t + 1)] (fun ω ↦ |Y k (t + 1) ω - Y k t ω|) :=
      continuous_abs.measurable.comp
        ((hY_adp k (t + 1)).measurable.sub
          (((hY_adp k t).mono (ℱ.mono (Nat.le_succ t))).measurable))
    exact measurableSet_Iic.preimage hm
  have hT𝒟 : IsStoppingTime ℱ (domainExitTime n 𝒟 Y) :=
    isStoppingTime_domainExitTime h𝒟_open.measurableSet hY_adp
  have htrend_B : ∀ t : ℕ, ∀ k : Fin a, ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
      |μ[(B t).indicator (fun ω' ↦ Y k (t + 1) ω' - Y k t ω') | ℱ t] ω -
        F k (scaledState n Y t ω)| ≤ δ := fun t k ↦ by
    let Act : Set Ω := {ω | (t : WithTop ℕ) ≤ T ω ∧ (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω}
    have hAct_meas : MeasurableSet[ℱ t] Act := by
      have h1 : MeasurableSet[ℱ t] {ω | (t : WithTop ℕ) ≤ T ω} := by
        have hc : {ω | (t : WithTop ℕ) ≤ T ω} =
            (⋃ r ∈ Finset.range t, {ω | T ω ≤ (r : WithTop ℕ)})ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
            not_exists]
          constructor
          · intro hle r hrs hTr
            exact not_lt_of_ge hle (hTr.trans_lt (WithTop.coe_lt_coe.mpr hrs))
          · intro hall
            by_contra! hlt
            cases hTw : T ω with
            | top => rw [hTw] at hlt; exact not_top_lt hlt
            | coe r =>
              rw [hTw] at hlt
              exact hall r (WithTop.coe_lt_coe.mp hlt) (hTw ▸ le_rfl)
        rw [hc]
        exact (Finset.measurableSet_biUnion _ fun r hr ↦
          ℱ.mono (Finset.mem_range.mp hr).le _ (hT r)).compl
      have h2 : MeasurableSet[ℱ t] {ω | (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω} := by
        have hc : {ω | (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω} =
            {ω | domainExitTime n 𝒟 Y ω ≤ (t : WithTop ℕ)}ᶜ := by
          ext ω; simp [not_le]
        rw [hc]
        exact (hT𝒟 t).compl
      exact h1.inter h2
    have hdiff_int : Integrable (fun ω' ↦ Y k (t + 1) ω' - Y k t ω') μ :=
      (hY_int k (t + 1)).sub (hY_int k t)
    have hB_int : Integrable ((B t).indicator (fun ω' ↦ Y k (t + 1) ω' - Y k t ω')) μ :=
      hdiff_int.indicator (ℱ.le (t + 1) _ (hB_meas t))
    have hind_eq : Act.indicator ((B t).indicator (fun ω' ↦ Y k (t + 1) ω' - Y k t ω')) =
        Act.indicator (fun ω' ↦ Y k (t + 1) ω' - Y k t ω') := by
      ext ω
      by_cases hA : ω ∈ Act
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA,
          Set.indicator_of_mem (fun j ↦ hbdd t j ω hA.1 hA.2)]
      · simp [hA]
    have hce1 := condExp_indicator hB_int hAct_meas
    have hce2 := condExp_indicator hdiff_int hAct_meas
    rw [hind_eq] at hce1
    filter_upwards [hce1, hce2, htrend t k] with ω h1 h2 htr htT htD
    have hA : ω ∈ Act := ⟨htT, htD⟩
    have heq : μ[(B t).indicator (fun ω' ↦ Y k (t + 1) ω' - Y k t ω') | ℱ t] ω =
        μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω := by
      have h12 := h1.symm.trans h2
      simpa [hA] using h12
    rw [heq]
    exact htr htT htD
  have hres := differential_equation_method hn h𝒟_open h𝒟_bdd hL hR hS hF_lip hF_bdd hY_adp hT
    hδ hβ le_rfl hlam hinit hB_meas (fun t k ω hB ↦ hB k) (Good := Set.univ)
    (by simp) (fun _ _ t htT htD j ↦ hbdd t j _ htT htD) htrend_B hσ0 hσS hy hdist
  simpa only [sub_zero] using hres

/-- **Stopping-time boundedness corollary**: if `T_bdd` is an adapted stopping time such that
`|Y_k(t + 1) - Y_k(t)| ≤ β` holds deterministically whenever `t < T_bdd` and `t ≤ T ∧ t < T_𝒟`,
and `μ.real {ω | T_bdd ω < min (T ω) (⌊σ₀ * n⌋₊ : WithTop ℕ)} ≤ γ`, then the untruncated trend
hypothesis up to `min T T_bdd` implies the exact `1 - 2 a exp(-n λ^2 / (8 S β^2)) - γ` bound! -/
theorem differential_equation_method_of_stopping_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a n : ℕ} (hn : 1 ≤ n)
    {𝒟 : Set (ℝ × (Fin a → ℝ))} (h𝒟_open : IsOpen 𝒟) (h𝒟_bdd : Bornology.IsBounded 𝒟)
    {F : Fin a → ℝ × (Fin a → ℝ) → ℝ} {L R S : ℝ}
    (hL : 0 ≤ L) (hR : 1 ≤ R) (hS : 0 < S)
    (hF_lip : ∀ k : Fin a, ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, |F k p - F k q| ≤ L * dist p q)
    (hF_bdd : ∀ k : Fin a, ∀ p ∈ 𝒟, p.1 ∈ Set.Icc 0 S → |F k p| ≤ R)
    {ℱ : Filtration ℕ mΩ} {Y : Fin a → ℕ → Ω → ℝ}
    (hY_adp : ∀ k : Fin a, StronglyAdapted ℱ (Y k))
    (hY_int : ∀ k : Fin a, ∀ t : ℕ, Integrable (Y k t) μ)
    {T T_bdd : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (hTbdd : IsStoppingTime ℱ T_bdd)
    {δ β γ lam : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hlam : δ * (if 0 < L then min S L⁻¹ else S) + R / n ≤ lam)
    {y₀ : Fin a → ℝ} (hinit : ∀ ω, ∀ k : Fin a, |Y k 0 ω - y₀ k * n| ≤ lam * n)
    (hbdd : ∀ t : ℕ, ∀ k : Fin a, ∀ ω : Ω,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) ≤ T_bdd ω →
      (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω → |Y k (t + 1) ω - Y k t ω| ≤ β)
    (htrend : ∀ t : ℕ, ∀ k : Fin a, ∀ᵐ ω ∂μ,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) ≤ T_bdd ω →
      (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
      |μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω - F k (scaledState n Y t ω)| ≤ δ)
    {σ₀ : ℝ} (hσ0 : 0 ≤ σ₀) (hσS : σ₀ ≤ S)
    (hTbdd_prob : μ.real {ω | T_bdd ω < min (T ω) (⌊σ₀ * n⌋₊ : WithTop ℕ)} ≤ γ)
    {y : ℝ → Fin a → ℝ} (hy : IsODESystemSolOn F 𝒟 y₀ σ₀ y)
    (hdist : ∀ s ∈ Set.Ico 0 σ₀,
      3 * lam * Real.exp (L * S) ≤ Metric.infDist (s, y s) (frontier 𝒟)) :
    1 - 2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) - γ ≤
      μ.real {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊σ₀ * n⌋₊ →
        ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| <
          3 * lam * Real.exp (L * S) * n} := by
  let T' : Ω → WithTop ℕ := fun ω ↦ min (T ω) (T_bdd ω)
  have hT' : IsStoppingTime ℱ T' := hT.min hTbdd
  have h0 := differential_equation_method_zero_gamma hn h𝒟_open h𝒟_bdd hL hR hS hF_lip hF_bdd
    hY_adp hY_int hT' hδ hβ hlam hinit
    (fun t k ω htT' htD ↦ hbdd t k ω (htT'.trans (min_le_left _ _))
      (htT'.trans (min_le_right _ _)) htD)
    (fun t k ↦ (htrend t k).mono fun ω h htT' htD ↦
      h (htT'.trans (min_le_left _ _)) (htT'.trans (min_le_right _ _)) htD)
    hσ0 hσS hy hdist
  set E1 : Set Ω := {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T' ω → t ≤ ⌊σ₀ * n⌋₊ →
    ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| < 3 * lam * Real.exp (L * S) * n}
  set E2 : Set Ω := {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊σ₀ * n⌋₊ →
    ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| < 3 * lam * Real.exp (L * S) * n}
  set Bad : Set Ω := {ω | T_bdd ω < min (T ω) (⌊σ₀ * n⌋₊ : WithTop ℕ)}
  have hsub : E1 ⊆ E2 ∪ Bad := by
    intro ω hω1
    by_cases hbad : ω ∈ Bad
    · exact Or.inr hbad
    · left
      intro t htT htm k
      have hge : min (T ω) (⌊σ₀ * n⌋₊ : WithTop ℕ) ≤ T_bdd ω := not_lt.mp hbad
      have ht_le_min : (t : WithTop ℕ) ≤ min (T ω) (⌊σ₀ * n⌋₊ : WithTop ℕ) :=
        le_min htT (WithTop.coe_le_coe.mpr htm)
      exact hω1 t (le_min htT (ht_le_min.trans hge)) htm k
  have hle : μ.real E1 ≤ μ.real E2 + μ.real Bad :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le E2 Bad)
  linarith

end DifferentialEquationMethod

end Papers.arxiv_2302_13330
