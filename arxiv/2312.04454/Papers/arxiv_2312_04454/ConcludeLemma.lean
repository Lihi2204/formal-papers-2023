module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2312_04454.PropTwoParseval
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Repaired Local Sign-Attainment Lemma for Proposition 2 (Lemma 7)

Formalization of repaired Lemma 7 (`concludelemma`, `main.tex:710-760`) from Section 6 of
Benjamin Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`),
proved under standard Lean axioms. Both Case 1 (zero-base regime `k = 0 ∧ nBase N k = 0`) and
Case 2 (fast-oscillating regime `nBase N 0 / pMax N → +∞` via two-scale second-moment
oscillation) are proved cleanly around `+γ_r = 2πr / D`.

## Main declarations

- `concludelemma`: repaired Lemma 7 (`main.tex:710-760`) producing points
  `t ∈ (γ_r - c / pMax(N), γ_r + c / pMax(N))` with `sgn(a(γ_r)) * s_Λ^{(N)}(t) ≥ κ > 0`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Complex Real Set Finset Filter

private lemma cont_sum'' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma int_sum'' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add ((hf x (Finset.mem_insert_self x s)).intervalIntegrable a b)
      ((cont_sum'' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cont_sin'' (ω : ℝ) : Continuous (fun t : ℝ ↦ Real.sin (ω * t)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private lemma cont_cos'' (ω : ℝ) : Continuous (fun t : ℝ ↦ Real.cos (ω * t)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma pt_of_moments {h g : ℝ → ℝ} {a b M_inf δ E₁ E₂ S κ₀ : ℝ}
    (hab : a < b) (hcont : Continuous h) (hg_cont : Continuous g)
    (hM_pos : 0 < M_inf) (hκ₀ : 0 < κ₀) (hδ0 : 0 ≤ δ)
    (hh_bdd : ∀ t ∈ Set.Icc a b, |h t| ≤ M_inf) (hg_bdd : ∀ t ∈ Set.Icc a b, |g t| ≤ M_inf)
    (happrox : ∀ t ∈ Set.Icc a b, |h t - g t| ≤ δ) (hg1 : |∫ t in a..b, g t| ≤ E₁)
    (hg2 : S * (b - a) - E₂ ≤ ∫ t in a..b, (g t) ^ 2) (hS : κ₀ ^ 2 / 2 ≤ S)
    (hδ : 3 * M_inf * δ ≤ κ₀ ^ 2 / 4) (hE : M_inf * E₁ + E₂ ≤ (κ₀ ^ 2 / 16) * (b - a)) :
    ∃ t ∈ Set.Icc a b, min M_inf (κ₀ ^ 2 / (16 * M_inf)) ≤ h t := by
  let κ : ℝ := min M_inf (κ₀ ^ 2 / (16 * M_inf))
  have hκ_pos : 0 ≤ κ := le_min hM_pos.le (by positivity)
  have hκ_le : κ ≤ M_inf := min_le_left _ _
  have hκM : κ * M_inf ≤ κ₀ ^ 2 / 16 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right M_inf (κ₀ ^ 2 / (16 * M_inf))) hM_pos.le
    change κ * M_inf ≤ (κ₀ ^ 2 / (16 * M_inf)) * M_inf at h
    field_simp [hM_pos.ne'] at h ⊢; linarith
  by_contra hno; push Not at hno
  have hc : ∀ c : ℝ, IntervalIntegrable (fun _ : ℝ ↦ c) MeasureTheory.volume a b := fun _ ↦
    continuous_const.intervalIntegrable a b
  have hhi : IntervalIntegrable h MeasureTheory.volume a b := hcont.intervalIntegrable a b
  have hgi : IntervalIntegrable g MeasureTheory.volume a b := hg_cont.intervalIntegrable a b
  have hh2i : IntervalIntegrable (fun t ↦ (h t) ^ 2) MeasureTheory.volume a b :=
    (hcont.pow 2).intervalIntegrable a b
  have hg2i : IntervalIntegrable (fun t ↦ (g t) ^ 2) MeasureTheory.volume a b :=
    (hg_cont.pow 2).intervalIntegrable a b
  have hh1_low : -E₁ - δ * (b - a) ≤ ∫ t in a..b, h t := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun t ↦ g t - δ) (g := h) hab.le (hgi.sub (hc δ)) hhi fun t ht ↦ by
        linarith [(abs_le.mp (happrox t ht)).1]
    rw [intervalIntegral.integral_sub hgi (hc δ), intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (b - a)] at hm; linarith [(abs_le.mp hg1).1]
  have hh2_low : (κ₀ ^ 2 / 2) * (b - a) - E₂ - 2 * M_inf * δ * (b - a) ≤
      ∫ t in a..b, (h t) ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun t ↦ (g t) ^ 2 - 2 * M_inf * δ) (g := fun t ↦ (h t) ^ 2) hab.le
      (hg2i.sub (hc _)) hh2i fun t ht ↦ by
        have hd : |g t - h t| ≤ δ := by rw [abs_sub_comm]; exact happrox t ht
        have hs : |g t + h t| ≤ 2 * M_inf :=
          le_trans (abs_add_le _ _) (by linarith [hg_bdd t ht, hh_bdd t ht])
        have hp : |(g t) ^ 2 - (h t) ^ 2| ≤ 2 * M_inf * δ := by
          rw [show (g t) ^ 2 - (h t) ^ 2 = (g t - h t) * (g t + h t) by ring, abs_mul]
          exact le_trans (mul_le_mul hd hs (abs_nonneg _) hδ0) (le_of_eq (by ring))
        linarith [(abs_le.mp hp).2]
    rw [intervalIntegral.integral_sub hg2i (hc _), intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (b - a)] at hm
    linarith [mul_le_mul_of_nonneg_right hS (sub_pos.mpr hab).le]
  have hh2_up : ∫ t in a..b, (h t) ^ 2 ≤
      (κ₀ ^ 2 / 16) * (b - a) + M_inf * E₁ + M_inf * δ * (b - a) := by
    have hli : IntervalIntegrable (fun t ↦ (M_inf - κ) * h t) MeasureTheory.volume a b :=
      (continuous_const.mul hcont).intervalIntegrable a b
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun t ↦ (h t) ^ 2) (g := fun t ↦ κ * M_inf - (M_inf - κ) * h t) hab.le
      hh2i ((hc _).sub hli) fun t ht ↦ by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hno t ht).le)
          (by linarith [(abs_le.mp (hh_bdd t ht)).1] : 0 ≤ M_inf + h t)]
    rw [intervalIntegral.integral_sub (hc _) hli, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (b - a), intervalIntegral.integral_const_mul] at hm
    have hE₁0 : 0 ≤ E₁ := le_trans (abs_nonneg _) hg1
    have hba : 0 < b - a := sub_pos.mpr hab
    have h1 : -(M_inf - κ) * ∫ t in a..b, h t ≤ M_inf * (E₁ + δ * (b - a)) := calc
      _ = (M_inf - κ) * (-∫ t in a..b, h t) := by ring
      _ ≤ (M_inf - κ) * (E₁ + δ * (b - a)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hκ_le)
      _ ≤ M_inf * (E₁ + δ * (b - a)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hκM hba.le]
  have hba : 0 < b - a := sub_pos.mpr hab
  nlinarith [mul_le_mul_of_nonneg_right hδ hba.le, mul_pos (pow_pos hκ₀ 2) hba]

private lemma case1_int_le {D C : ℕ} (hD : 0 < D) (ε : ℕ → ℤ)
    (p₁ p₂ : ℕ → ℕ) (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) (a b : ℝ) {Mε K₂ P : ℝ}
    (hMε0 : 0 ≤ Mε) (hMε : ∀ m < D, |(ε m : ℝ)| ≤ Mε) (hK₂ : 0 ≤ K₂) (hP : 1 ≤ P)
    (hcard : cluster.card ≤ 2 * C)
    (hfreq : ∀ jm ∈ cluster, |(jm.2 : ℝ) - (nBase : ℝ)| ≤ K₂ * P ∧
      |((jm.2 : ℝ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) * (D : ℝ)) -
        (nBase : ℝ)| ≤ K₂ * P)
    (hn_ge : 2 * (K₂ + 1) * P ≤ (nBase : ℝ)) :
    |∫ t in a..b, (prop2ClusterPoly D ε p₁ p₂ cluster nBase t *
        Complex.exp ((nBase : ℂ) * (t : ℂ) * Complex.I)).im| ≤
      (32 * Mε * (C : ℝ) + 1) / (nBase : ℝ) := by
  have hn_pos : 0 < (nBase : ℝ) := by nlinarith
  simp_rw [cluster_mul_exp_im]
  rw [int_sum'' cluster (fun jm t ↦ ((-2 * ε (jm.2 % D) : ℤ) : ℝ) *
    (Real.sin (jm.2 * t) - Real.sin (((jm.2 : ℤ) -
      ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D) * t)))
    fun _ _ ↦ continuous_const.mul ((cont_sin'' _).sub (cont_sin'' _))]
  have hcr : (cluster.card : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hsin_bd : ∀ ω : ℝ, (nBase : ℝ) / 2 ≤ ω →
      |∫ t in a..b, Real.sin (ω * t)| ≤ 4 / (nBase : ℝ) := fun ω hω ↦ by
    have h := (abs_int_sc_le a b (by linarith : ω ≠ 0)).1
    rw [abs_of_pos (a := ω) (by linarith)] at h
    exact le_trans h (le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hω)
      (le_of_eq (by ring)))
  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
    (le_trans (Finset.sum_le_sum (g := fun _ ↦ 16 * Mε / (nBase : ℝ)) fun jm hjm ↦ ?_) ?_)
  · rcases hfreq jm hjm with ⟨ha, hb⟩
    have hc : |((-2 * ε (jm.2 % D) : ℤ) : ℝ)| ≤ 2 * Mε := by
      push_cast; rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      linarith [hMε (jm.2 % D) (Nat.mod_lt jm.2 hD)]
    let ω2 : ℝ := (((jm.2 : ℤ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D) : ℝ)
    have hω2 : (nBase : ℝ) / 2 ≤ ω2 := by
      have hb1 := (abs_le.mp hb).1; dsimp only [ω2]
      split_ifs at hb1 ⊢ <;> (push_cast at hb1 ⊢; linarith)
    rw [intervalIntegral.integral_const_mul, abs_mul]
    have hsub : |(∫ t in a..b, Real.sin ((jm.2 : ℝ) * t) - Real.sin (ω2 * t))| ≤
        8 / (nBase : ℝ) := by
      rw [intervalIntegral.integral_sub (f := fun t ↦ Real.sin ((jm.2 : ℝ) * t))
        (g := fun t ↦ Real.sin (ω2 * t)) ((cont_sin'' _).intervalIntegrable a b)
        ((cont_sin'' _).intervalIntegrable a b)]
      linarith [abs_sub (∫ t in a..b, Real.sin ((jm.2 : ℝ) * t)) (∫ t in a..b, Real.sin (ω2 * t)),
        hsin_bd (jm.2 : ℝ) (by linarith [(abs_le.mp ha).1]), hsin_bd ω2 hω2,
        show 4 / (nBase : ℝ) + 4 / (nBase : ℝ) = 8 / (nBase : ℝ) by ring]
    exact le_trans (mul_le_mul hc hsub (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
  · rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (2 * (C : ℝ)) * (16 * Mε / (nBase : ℝ)) :=
          mul_le_mul_of_nonneg_right hcr (by positivity)
      _ ≤ _ := by
        rw [show (2 * (C : ℝ)) * (16 * Mε / (nBase : ℝ)) =
          32 * Mε * (C : ℝ) / (nBase : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

private lemma case2_pt {D C L : ℕ} (hD_pos : 0 < D) (ε : ℕ → ℤ)
    (Λ₁Heavy Λ₂Heavy : Finset ℕ) (p₁ p₂ : ℕ → ℕ) (clusters : Fin L → Finset (Fin 2 × ℕ))
    (nBase : Fin L → ℤ) (k : Fin L) {sgn Mε K₂ P u₀ κ₀ c γr γ G : ℝ}
    (hsgn_abs : |sgn| = 1) (hMε0 : 0 ≤ Mε) (hMε_bd : ∀ m < D, |(ε m : ℝ)| ≤ Mε)
    (hK₂ : 0 ≤ K₂) (hP1 : 1 ≤ P) (hu₀_pos : 0 < u₀) (hu₀_le : u₀ ≤ c / 2)
    (hκ₀_pos : 0 < κ₀) (hL_pos : 0 < L)
    (hs_cont : Continuous fun t ↦ sgn *
      (prop2ShiftSine D ε Λ₁Heavy p₁ t + prop2ShiftSine D ε Λ₂Heavy p₂ t))
    (hsΛ : ∀ t : ℝ, prop2ShiftSine D ε Λ₁Heavy p₁ t + prop2ShiftSine D ε Λ₂Heavy p₂ t =
      (∑ j : Fin L, prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t *
        Complex.exp ((nBase j : ℂ) * (t : ℂ) * Complex.I)).im)
    (hdeg : ∀ j : Fin L, (clusters j).card ≤ 2 * C ∧ ∀ jm ∈ clusters j,
      |(jm.2 : ℝ) - (nBase j : ℝ)| ≤ K₂ * P ∧
      |((jm.2 : ℝ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) * (D : ℝ)) -
        (nBase j : ℝ)| ≤ K₂ * P)
    (hγ_dist : |γ - γr| ≤ 3 * (u₀ / P) / 4)
    (hγ_ge : ∀ t ∈ Set.Icc (γ - (u₀ / P) / 4) (γ + (u₀ / P) / 4),
      κ₀ ≤ sgn * (prop2ClusterPoly D ε p₁ p₂ (clusters k) (nBase k) t).im)
    (hn_ge_G : ∀ j : Fin L, G ≤ (nBase j : ℝ))
    (hn_diff_ge : ∀ j₁ j₂ : Fin L, j₁ < j₂ → G ≤ (nBase j₂ : ℝ) - (nBase j₁ : ℝ))
    (hG_ge : (1 + (1 + 4 / u₀ + 12 * ((L : ℝ) * (1 + 16 * Mε * (C : ℝ))) * (L : ℝ) *
        (1 + 16 * Mε * (C : ℝ) * (K₂ + 1)) / κ₀ ^ 2) *
      (8 * (4 * ((L : ℝ) * (1 + 16 * Mε * (C : ℝ))) * (L : ℝ) * (1 + 16 * Mε * (C : ℝ)) +
        4 * (L : ℝ) ^ 2 * (1 + 16 * Mε * (C : ℝ)) ^ 2) / κ₀ ^ 2)) * P ≤ G) :
    ∃ t ∈ Set.Ioo (γr - c / P) (γr + c / P),
      min ((L : ℝ) * (1 + 16 * Mε * (C : ℝ)))
          (κ₀ ^ 2 / (16 * ((L : ℝ) * (1 + 16 * Mε * (C : ℝ))))) ≤
        sgn * (prop2ShiftSine D ε Λ₁Heavy p₁ t + prop2ShiftSine D ε Λ₂Heavy p₂ t) := by
  let MC : ℝ := 1 + 16 * Mε * (C : ℝ); let M_inf : ℝ := (L : ℝ) * MC
  let L₁ : ℝ := 1 + 16 * Mε * (C : ℝ) * (K₂ + 1)
  let Bω : ℝ := 1 + 4 / u₀ + 12 * M_inf * (L : ℝ) * L₁ / κ₀ ^ 2
  let Q : ℝ := 4 * M_inf * (L : ℝ) * MC + 4 * (L : ℝ) ^ 2 * MC ^ 2
  have hMC_pos : 0 < MC := by dsimp only [MC]; positivity
  have hM_inf_pos : 0 < M_inf := by dsimp only [M_inf]; positivity
  have hL₁_pos : 0 < L₁ := by dsimp only [L₁]; positivity
  have hBω_pos : 0 < Bω := by dsimp only [Bω]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hP_pos : 0 < P := by linarith
  have hG_pos : 0 < G :=
    lt_of_lt_of_le (by positivity : 0 < (1 + Bω * (8 * Q / κ₀ ^ 2)) * P) hG_ge
  let ω : ℝ := Bω * P; have hω_pos : 0 < ω := mul_pos hBω_pos hP_pos
  let aI : ℝ := γ - 1 / ω; let bI : ℝ := γ + 1 / ω
  have hab_lt : aI < bI := by dsimp only [aI, bI]; linarith [one_div_pos.mpr hω_pos]
  have hlen : bI - aI = 2 / ω := by dsimp only [aI, bI]; ring
  have hsub_Ioo : Set.Icc aI bI ⊆ Set.Ioo (γr - c / P) (γr + c / P) := fun t ht ↦ by
    have hinv_le : 1 / ω ≤ (u₀ / P) / 4 := by
      have h4u : 4 / u₀ ≤ Bω := by
        have : 0 ≤ 12 * M_inf * (L : ℝ) * L₁ / κ₀ ^ 2 := by positivity
        dsimp only [Bω]; linarith
      rw [show (u₀ / P) / 4 = 1 / ((4 / u₀) * P) by field_simp [hu₀_pos.ne', hP_pos.ne']]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h4u hP_pos.le)
    have hu_lt : u₀ / P < c / P := div_lt_div_of_pos_right (by linarith [hu₀_le]) hP_pos
    dsimp only [aI, bI] at ht
    exact ⟨by linarith [ht.1, (abs_le.mp hγ_dist).1], by linarith [ht.2, (abs_le.mp hγ_dist).2]⟩
  let uC : Fin L → ℝ := fun j ↦ sgn * (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).re
  let vC : Fin L → ℝ := fun j ↦ sgn * (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).im
  let αC : Fin L → ℝ := fun j ↦ (nBase j : ℝ)
  let gN : ℝ → ℝ := fun t ↦ ∑ j : Fin L, (uC j * Real.sin (αC j * t) + vC j * Real.cos (αC j * t))
  let hN_fn : ℝ → ℝ := fun t ↦
    sgn * (prop2ShiftSine D ε Λ₁Heavy p₁ t + prop2ShiftSine D ε Λ₂Heavy p₂ t)
  have hC_bd : ∀ j : Fin L, (∀ t, |(prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).re| +
      |(prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).im| ≤ MC) ∧
      (∀ t, |(prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).re -
          (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).re| +
        |(prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).im -
          (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).im| ≤
            L₁ * P * |t - γ|) := fun j ↦ by
    rcases cluster_re_im_bd hD_pos ε p₁ p₂ (clusters j) (nBase j)
      hMε0 hMε_bd hK₂ hP1 (hdeg j).1 (hdeg j).2 with ⟨h1, h2⟩
    exact ⟨h1, fun t ↦ h2 t γ⟩
  have hhN_rep : ∀ t, hN_fn t = ∑ j : Fin L,
      ((sgn * (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).re) * Real.sin (αC j * t) +
        (sgn * (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).im) *
          Real.cos (αC j * t)) := fun t ↦ by
    dsimp only [hN_fn, αC]; rw [hsΛ t, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (nBase j : ℂ) * (t : ℂ) * Complex.I = (((nBase j : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have htrig_le : ∀ x y θ : ℝ, |x * Real.sin θ + y * Real.cos θ| ≤ |x| + |y| := fun x y θ ↦ by
    have h1 := mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one θ)
    have h2 := mul_le_of_le_one_right (abs_nonneg y) (Real.abs_cos_le_one θ)
    rw [← abs_mul] at h1 h2; linarith [abs_add_le (x * Real.sin θ) (y * Real.cos θ)]
  have huv_bd : ∀ j, |uC j| + |vC j| ≤ MC := fun j ↦ by
    dsimp only [uC, vC]; rw [abs_mul, abs_mul, hsgn_abs, one_mul, one_mul]; exact (hC_bd j).1 γ
  have hh_bdd : ∀ t ∈ Set.Icc aI bI, |hN_fn t| ≤ M_inf := fun t _ ↦ by
    rw [hhN_rep t]; refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum (g := fun _ ↦ MC) fun j _ ↦ ?_) (by simp [M_inf]))
    refine le_trans (htrig_le _ _ _) ?_
    rw [abs_mul, abs_mul, hsgn_abs, one_mul, one_mul]; exact (hC_bd j).1 t
  have hg_bdd : ∀ t ∈ Set.Icc aI bI, |gN t| ≤ M_inf := fun t _ ↦
    le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum (g := fun _ ↦ MC)
      fun j _ ↦ le_trans (htrig_le _ _ _) (huv_bd j)) (by simp [M_inf]))
  let δ_err : ℝ := (L : ℝ) * L₁ / Bω
  have happrox : ∀ t ∈ Set.Icc aI bI, |hN_fn t - gN t| ≤ δ_err := fun t ht ↦ by
    have ht_γ : |t - γ| ≤ 1 / ω := abs_le.mpr ⟨by dsimp only [aI] at ht; linarith [ht.1],
      by dsimp only [bI] at ht; linarith [ht.2]⟩
    rw [hhN_rep t]; dsimp only [gN]; rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum (g := fun _ ↦ L₁ / Bω) fun j _ ↦ ?_)
        (by simp [δ_err, mul_div_assoc]))
    rw [show ((sgn * (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).re) *
            Real.sin (αC j * t) + (sgn * (prop2ClusterPoly D ε p₁ p₂
              (clusters j) (nBase j) t).im) * Real.cos (αC j * t)) -
        (uC j * Real.sin (αC j * t) + vC j * Real.cos (αC j * t)) =
        (sgn * ((prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).re -
          (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).re)) * Real.sin (αC j * t) +
        (sgn * ((prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).im -
          (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).im)) * Real.cos (αC j * t) by
      dsimp only [uC, vC]; ring]
    have hre_im : |sgn * ((prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).re -
          (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).re)| +
        |sgn * ((prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) t).im -
          (prop2ClusterPoly D ε p₁ p₂ (clusters j) (nBase j) γ).im)| ≤ L₁ * P * |t - γ| := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, one_mul]; exact (hC_bd j).2 t
    calc _ ≤ L₁ * P * |t - γ| := le_trans (htrig_le _ _ (αC j * t)) hre_im
      _ ≤ L₁ * P * (1 / ω) := mul_le_mul_of_nonneg_left ht_γ (by positivity)
      _ = L₁ / Bω := by dsimp only [ω]; field_simp [hP_pos.ne', hBω_pos.ne']
  rcases trig_moments uC vC αC hMC_pos.le hG_pos huv_bd hn_ge_G hn_diff_ge (a := aI) (b := bI)
    with ⟨hg1, hg2⟩
  have hS_ge : κ₀ ^ 2 / 2 ≤ ∑ j : Fin L, ((uC j) ^ 2 + (vC j) ^ 2) / 2 := by
    have hvk : κ₀ ≤ vC k := hγ_ge γ ⟨by linarith [div_pos hu₀_pos hP_pos],
      by linarith [div_pos hu₀_pos hP_pos]⟩
    exact le_trans (by nlinarith [sq_nonneg (uC k), mul_le_mul hvk hvk hκ₀_pos.le (by linarith)])
      (Finset.single_le_sum (f := fun j : Fin L ↦ ((uC j) ^ 2 + (vC j) ^ 2) / 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ k))
  have hδ_cond : 3 * M_inf * δ_err ≤ κ₀ ^ 2 / 4 := by
    have hB : 12 * M_inf * (L : ℝ) * L₁ / κ₀ ^ 2 ≤ Bω := by
      have : 0 ≤ 1 + 4 / u₀ := by positivity
      dsimp only [Bω]; linarith
    have hm := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ κ₀ ^ 2 / 4)
    rw [show (κ₀ ^ 2 / 4) * (12 * M_inf * (L : ℝ) * L₁ / κ₀ ^ 2) =
      (3 * M_inf * (L : ℝ) * L₁) * (κ₀ ^ 2 / κ₀ ^ 2) by ring,
      div_self (pow_pos hκ₀_pos 2).ne', mul_one] at hm
    dsimp only [δ_err]
    rw [show 3 * M_inf * ((L : ℝ) * L₁ / Bω) = (3 * M_inf * (L : ℝ) * L₁) / Bω by ring,
      div_le_iff₀ hBω_pos]; linarith
  have hE_cond : M_inf * (4 * (L : ℝ) * MC / G) + 4 * (L : ℝ) ^ 2 * MC ^ 2 / G ≤
      (κ₀ ^ 2 / 16) * (bI - aI) := by
    have hG_ω : (8 * Q / κ₀ ^ 2) * ω ≤ G := by
      have h1 : Bω * (8 * Q / κ₀ ^ 2) * P ≤ G :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) hP_pos.le) hG_ge
      linarith [show (8 * Q / κ₀ ^ 2) * ω = Bω * (8 * Q / κ₀ ^ 2) * P by dsimp only [ω]; ring]
    have hm := mul_le_mul_of_nonneg_left hG_ω (by positivity : 0 ≤ (κ₀ ^ 2 / 16) * (2 / ω))
    rw [show (κ₀ ^ 2 / 16) * (2 / ω) * ((8 * Q / κ₀ ^ 2) * ω) = Q * (κ₀ ^ 2 / κ₀ ^ 2) * (ω / ω) by
      ring, div_self (pow_pos hκ₀_pos 2).ne', div_self hω_pos.ne', mul_one, mul_one] at hm
    rw [hlen, show M_inf * (4 * (L : ℝ) * MC / G) + 4 * (L : ℝ) ^ 2 * MC ^ 2 / G = Q / G by
      dsimp only [Q]; ring, div_le_iff₀ hG_pos]; exact hm
  rcases pt_of_moments hab_lt hs_cont
    (cont_sum'' _ _ fun j _ ↦ (continuous_const.mul (cont_sin'' _)).add
      (continuous_const.mul (cont_cos'' _)))
    hM_inf_pos hκ₀_pos (by dsimp only [δ_err]; positivity) hh_bdd hg_bdd happrox hg1 hg2
    hS_ge hδ_cond hE_cond with ⟨t, ht, ht_ge⟩
  exact ⟨t, hsub_Ioo ht, ht_ge⟩

public section

/-- Repaired Lemma 7 (`main.tex:710-760`): local sign attainment of `s_Λ^{(N)}` on
`(γ_r - c / pMax(N), γ_r + c / pMax(N))` around `γ_r = 2πr / D` under either the zero-base
regime (`k = 0` and `nBase(N, 0) = 0`, `main.tex:724-729`) or the fast-oscillating base regime
(`nBase(N, 0) / pMax(N) → +∞`, `main.tex:732-759`). -/
theorem concludelemma {𝓝₂ : Set ℕ} {D C L : ℕ} (hD : 2 ≤ D) (ε : ℕ → ℤ)
    {Λ₁Heavy Λ₂Heavy : ℕ → Finset ℕ} {p₁ p₂ : ℕ → ℕ → ℕ} {pMax : ℕ → ℕ}
    {clusters : ℕ → Fin L → Finset (Fin 2 × ℕ)} {nBase : ℕ → Fin L → ℤ}
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (k : Fin L) (r : ℕ)
    (hpMax : ∀ N ∈ 𝓝₂, 1 ≤ pMax N)
    (hsΛ : ∀ N ∈ 𝓝₂, ∀ t : ℝ,
      prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t + prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t =
        (∑ j : Fin L,
          prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N j) (nBase N j) t *
            Complex.exp ((nBase N j : ℂ) * (t : ℂ) * Complex.I)).im)
    (hdvd : ∀ N ∈ 𝓝₂, (D : ℤ) ∣ nBase N k)
    (hdeg : ∀ N ∈ 𝓝₂, ∀ j : Fin L,
      (clusters N j).card ≤ 2 * C ∧
      ∀ jm ∈ clusters N j,
        |(jm.2 : ℝ) - (nBase N j : ℝ)| ≤ K₂ * (pMax N : ℝ) ∧
        |((jm.2 : ℝ) -
            ((if jm.1 = 0 then p₁ N jm.2 else p₂ N jm.2 : ℕ) : ℝ) * (D : ℝ)) -
          (nBase N j : ℝ)| ≤ K₂ * (pMax N : ℝ))
    (hsep : ∀ j : Fin L, (hj : j.val + 1 < L) →
      Filter.Tendsto
        (fun N ↦ ((nBase N ⟨j.val + 1, hj⟩ : ℝ) - (nBase N j : ℝ)) / (pMax N : ℝ))
        (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop)
    (hscale : (k.val = 0 ∧ ∀ N ∈ 𝓝₂, nBase N k = 0) ∨
      Filter.Tendsto (fun N ↦ (nBase N ⟨0, k.pos⟩ : ℝ) / (pMax N : ℝ))
        (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop)
    (ha_ne : prop2BaseSine D ε (2 * Real.pi * r / D) ≠ 0)
    {α : ℝ} (hα : 0 < α)
    (hamp : ∀ N ∈ 𝓝₂,
      α ≤ Real.sign (prop2BaseSine D ε (2 * Real.pi * r / D)) *
        deriv (deriv (fun t ↦
          (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N k) (nBase N k) t).im))
          (2 * Real.pi * r / D) / (pMax N : ℝ) ^ 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ κ > 0, ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₂,
      ∃ t ∈ Set.Ioo (2 * Real.pi * r / D - c / pMax N) (2 * Real.pi * r / D + c / pMax N),
        κ ≤ Real.sign (prop2BaseSine D ε (2 * Real.pi * r / D)) *
          (prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t +
            prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t) := by
  have hL_pos : 0 < L := k.pos; have hD_pos : 0 < D := by omega
  let sgn : ℝ := Real.sign (prop2BaseSine D ε (2 * Real.pi * r / D))
  have hsgn_abs : |sgn| = 1 := by
    rcases lt_or_gt_of_ne ha_ne with h | h <;>
      [simp [sgn, Real.sign_of_neg h]; simp [sgn, Real.sign_of_pos h]]
  let Mε : ℝ := ∑ m ∈ Finset.range D, |(ε m : ℝ)|
  have hMε0 : 0 ≤ Mε := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMε_bd : ∀ m < D, |(ε m : ℝ)| ≤ Mε := fun m hm ↦
    Finset.single_le_sum (f := fun x ↦ |(ε x : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr hm)
  let M₃ : ℝ := 1 + 8 * Mε * (C : ℝ) * (K₂ + 1) ^ 3
  let u₀ : ℝ := min (c / 2) (α / (2 * M₃))
  have hu₀_pos : 0 < u₀ := lt_min (by positivity) (by dsimp [M₃]; positivity)
  have hu₀_le : u₀ ≤ c / 2 := min_le_left _ _
  let κ₀ : ℝ := (α / 32) * u₀ ^ 2; have hκ₀_pos : 0 < κ₀ := by dsimp [κ₀]; positivity
  let γr : ℝ := 2 * Real.pi * (r : ℝ) / (D : ℝ)
  have hs_cont : ∀ N, Continuous (fun t ↦ sgn *
      (prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t + prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t)) :=
    fun N ↦ by
      have hc_s : ∀ (S : Finset ℕ) (pS : ℕ → ℕ), Continuous (prop2ShiftSine D ε S pS) :=
        fun S pS ↦ by
          rw [prop2ShiftSine_def]
          exact cont_sum'' S _ fun _ _ ↦ continuous_const.mul ((cont_sin'' _).sub (cont_sin'' _))
      exact continuous_const.mul ((hc_s _ _).add (hc_s _ _))
  have hsubint : ∀ N ∈ 𝓝₂, ∃ t₀ : ℝ, |t₀ - γr| ≤ 3 * (u₀ / (pMax N : ℝ)) / 4 ∧
      ∀ t ∈ Set.Icc (t₀ - (u₀ / (pMax N : ℝ)) / 4) (t₀ + (u₀ / (pMax N : ℝ)) / 4),
        κ₀ ≤ sgn * (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N k) (nBase N k) t).im :=
    fun N hN ↦ cluster_subint hD_pos ε (p₁ N) (p₂ N) (clusters N k) (nBase N k)
      r hsgn_abs hMε_bd hK₂ (Nat.one_le_cast.mpr (hpMax N hN)) hα hc (hdvd N hN) (hdeg N hN k)
      (hamp N hN)
  rcases hscale with ⟨hk0_val, hn0_zero⟩ | hn0_inf
  · have hk_eq0 : k = ⟨0, hL_pos⟩ := Fin.ext hk0_val
    have hn_pos : ∀ j : Fin L, j.val ≠ 0 →
        Filter.Tendsto (fun N ↦ (nBase N j : ℝ) / (pMax N : ℝ))
          (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop := by
      intro ⟨v, hv⟩ hv0; induction v with
      | zero => exact absurd rfl hv0
      | succ d ih =>
        have hd_lt : d < L := by omega
        by_cases hd0 : d = 0
        · subst hd0; refine Filter.tendsto_atTop.mpr fun b ↦ ?_
          filter_upwards [(hsep ⟨0, hd_lt⟩ hv).eventually_ge_atTop b,
            Filter.eventually_inf_principal.mpr
              (Filter.Eventually.of_forall fun N (hN : N ∈ 𝓝₂) ↦ hN)] with N hs hN
          have hn0 : nBase N ⟨0, hd_lt⟩ = 0 := by rw [← hk_eq0]; exact hn0_zero N hN
          simpa [hn0] using hs
        · refine Filter.tendsto_atTop.mpr fun b ↦ ?_
          filter_upwards [(hsep ⟨d, hd_lt⟩ hv).eventually_ge_atTop b,
            (ih hd_lt hd0).eventually_ge_atTop 0] with N h1 h2
          linarith [show (nBase N ⟨d + 1, hv⟩ : ℝ) / (pMax N : ℝ) = ((nBase N ⟨d + 1, hv⟩ : ℝ) -
            (nBase N ⟨d, hd_lt⟩ : ℝ)) / (pMax N : ℝ) + (nBase N ⟨d, hd_lt⟩ : ℝ) / (pMax N : ℝ)
            by ring]
    refine ⟨κ₀ / 2, by positivity, ?_⟩
    let R₁ : ℝ := 2 * (K₂ + 1) + 8 * (L : ℝ) * (32 * Mε * (C : ℝ) + 1) / (κ₀ * u₀)
    have hall : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₂,
        ∀ j : Fin L, j.val ≠ 0 → R₁ ≤ (nBase N j : ℝ) / (pMax N : ℝ) := by
      rw [Filter.eventually_all]; intro j
      by_cases hj0 : j.val = 0
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hj0 h
      · exact ((hn_pos j hj0).eventually_ge_atTop R₁).mono fun _ h _ ↦ h
    filter_upwards [hall, Filter.eventually_inf_principal.mpr
      (Filter.Eventually.of_forall fun N (hN : N ∈ 𝓝₂) ↦ hN)] with N hj_lg hN
    rcases hsubint N hN with ⟨t₀, ht₀_d, ht₀_g⟩
    let P : ℝ := (pMax N : ℝ); have hP1 : 1 ≤ P := Nat.one_le_cast.mpr (hpMax N hN)
    have hP : 0 < P := by positivity
    let δ₀ : ℝ := u₀ / P; let aI : ℝ := t₀ - δ₀ / 4; let bI : ℝ := t₀ + δ₀ / 4
    have hlen : bI - aI = δ₀ / 2 := by dsimp [aI, bI]; ring
    have hlen_p : 0 < bI - aI := by rw [hlen]; positivity
    have hsub : Set.Icc aI bI ⊆ Set.Ioo (γr - c / P) (γr + c / P) := fun t ht ↦ by
      have hu : δ₀ < c / P := div_lt_div_of_pos_right (by linarith [hu₀_le]) hP
      dsimp [aI, bI] at ht
      exact ⟨by linarith [ht.1, (abs_le.mp ht₀_d).1], by linarith [ht.2, (abs_le.mp ht₀_d).2]⟩
    by_contra hcon; push Not at hcon
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (g := fun _ : ℝ ↦ κ₀ / 2) (by linarith : aI ≤ bI) ((hs_cont N).intervalIntegrable aI bI)
      ((continuous_const : Continuous fun _ : ℝ ↦ κ₀ / 2).intervalIntegrable aI bI)
      fun t ht ↦ (hcon t (hsub ht)).le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (bI - aI)] at hle
    have hsplit : ∫ t in aI..bI, sgn * (prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t +
        prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t) = ∑ j : Fin L, ∫ t in aI..bI, sgn *
        (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N j) (nBase N j) t *
          Complex.exp ((nBase N j : ℂ) * (t : ℂ) * Complex.I)).im := by
      rw [show (fun t ↦ sgn * (prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t +
        prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t)) = fun t ↦ ∑ j : Fin L, sgn *
          (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N j) (nBase N j) t *
            Complex.exp ((nBase N j : ℂ) * (t : ℂ) * Complex.I)).im by
        ext t; rw [hsΛ N hN t, Complex.im_sum, Finset.mul_sum]]
      exact int_sum'' Finset.univ (fun j t ↦ sgn *
          (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N j) (nBase N j) t *
            Complex.exp ((nBase N j : ℂ) * (t : ℂ) * Complex.I)).im) fun j _ ↦ by
        simp_rw [cluster_mul_exp_im]
        exact continuous_const.mul (cont_sum'' _ _ fun _ _ ↦
          continuous_const.mul ((cont_sin'' _).sub (cont_sin'' _)))
    have hk0 : κ₀ * (bI - aI) ≤ ∫ t in aI..bI, sgn * (prop2ClusterPoly D ε (p₁ N) (p₂ N)
        (clusters N k) (nBase N k) t *
          Complex.exp ((nBase N k : ℂ) * (t : ℂ) * Complex.I)).im := by
      rw [show (fun t ↦ sgn * (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N k) (nBase N k) t *
        Complex.exp ((nBase N k : ℂ) * (t : ℂ) * Complex.I)).im) = fun t ↦ sgn *
          (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N k) (nBase N k) t).im by
        ext t; simp [hn0_zero N hN]]
      have hc0 : Continuous (fun t ↦ sgn * (prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N k)
          (nBase N k) t).im) := by
        simp_rw [(cluster_re_im D ε (p₁ N) (p₂ N) (clusters N k) (nBase N k) _).2]
        exact continuous_const.mul (cont_sum'' _ _ fun _ _ ↦
          continuous_const.mul ((cont_sin'' _).sub (cont_sin'' _)))
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (f := fun _ : ℝ ↦ κ₀) (by linarith)
        ((continuous_const : Continuous fun _ : ℝ ↦ κ₀).intervalIntegrable aI bI)
        (hc0.intervalIntegrable aI bI) ht₀_g
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
    rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hle
    have herase : |∑ j ∈ Finset.univ.erase k, ∫ t in aI..bI, sgn * (prop2ClusterPoly D ε (p₁ N)
        (p₂ N) (clusters N j) (nBase N j) t * Complex.exp ((nBase N j : ℂ) * (t : ℂ) *
          Complex.I)).im| ≤ (κ₀ / 4) * (bI - aI) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _)
        (le_trans (Finset.sum_le_sum
          (g := fun _ ↦ (κ₀ / (4 * (L : ℝ))) * (bI - aI)) fun j hj ↦ ?_) ?_)
      · have hnj := (le_div_iff₀ hP).mp
          (hj_lg j fun h0 ↦ Finset.ne_of_mem_erase hj (by rw [hk_eq0]; exact Fin.ext h0))
        rw [intervalIntegral.integral_const_mul, abs_mul, hsgn_abs, one_mul]
        have h1 := case1_int_le hD_pos ε (p₁ N) (p₂ N) (clusters N j) (nBase N j)
          aI bI hMε0 hMε_bd hK₂ hP1 (hdeg N hN j).1 (hdeg N hN j).2 (by
            have : 0 ≤ 8 * (L : ℝ) * (32 * Mε * (C : ℝ) + 1) / (κ₀ * u₀) := by positivity
            dsimp only [R₁] at hnj; nlinarith)
        have h2 : (8 * (L : ℝ) * (32 * Mε * (C : ℝ) + 1) / (κ₀ * u₀)) * P ≤ (nBase N j : ℝ) := by
          dsimp only [R₁] at hnj; nlinarith
        refine le_trans h1 ?_; rw [hlen]; dsimp only [δ₀]
        calc _ ≤ (32 * Mε * (C : ℝ) + 1) /
              ((8 * (L : ℝ) * (32 * Mε * (C : ℝ) + 1) / (κ₀ * u₀)) * P) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h2
          _ = (κ₀ / (4 * (L : ℝ))) * (u₀ / P / 2) := by
              have hLne : (L : ℝ) ≠ 0 := by positivity
              have hnne : 32 * Mε * (C : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hP.ne', hu₀_pos.ne', hκ₀_pos.ne', hLne, hnne]; ring
      · rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((Finset.univ.erase k).card : ℝ) * ((κ₀ / (4 * (L : ℝ))) * (bI - aI)) ≤
            (L : ℝ) * ((κ₀ / (4 * (L : ℝ))) * (bI - aI)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (Nat.cast_le.mpr Finset.card_erase_le) (by simp)) (by positivity)
        have hLne : (L : ℝ) ≠ 0 := by positivity
        linarith [show (L : ℝ) * ((κ₀ / (4 * (L : ℝ))) * (bI - aI)) = (κ₀ / 4) * (bI - aI) by
          field_simp [hLne]]
    nlinarith [(abs_le.mp herase).1, mul_pos hκ₀_pos hlen_p]
  · let gapF : ℕ → Fin L → ℝ := fun N j ↦ if hj : j.val = 0 then (nBase N j : ℝ)
      else (nBase N j : ℝ) - (nBase N ⟨j.val - 1, by omega⟩ : ℝ)
    let gapMin : ℕ → ℝ := fun N ↦ Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ (gapF N)
    have hgm : Filter.Tendsto (fun N ↦ gapMin N / (pMax N : ℝ))
        (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun b ↦ ?_
      have hall : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₂,
          ∀ j : Fin L, b ≤ gapF N j / (pMax N : ℝ) := by
        rw [Filter.eventually_all]; intro j
        by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, hL_pos⟩ from Fin.ext hj0]
          simpa [gapF] using hn0_inf.eventually_ge_atTop b
        · have hpl : j.val - 1 + 1 < L := by omega
          have hjeq : j = ⟨j.val - 1 + 1, hpl⟩ := by ext; dsimp; omega
          filter_upwards [(hsep ⟨j.val - 1, by omega⟩ hpl).eventually_ge_atTop b] with N hNl
          simp only [gapF, hj0, ↓reduceDIte]; simpa [← hjeq] using hNl
      filter_upwards [hall] with N hNa
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨k, Finset.mem_univ k⟩ (gapF N)
      dsimp [gapMin]; rw [hj₀]; exact hNa j₀
    let MC : ℝ := 1 + 16 * Mε * (C : ℝ); let M_inf : ℝ := (L : ℝ) * MC
    let L₁ : ℝ := 1 + 16 * Mε * (C : ℝ) * (K₂ + 1)
    let R₂ : ℝ := 1 + (1 + 4 / u₀ + 12 * M_inf * (L : ℝ) * L₁ / κ₀ ^ 2) *
      (8 * (4 * M_inf * (L : ℝ) * MC + 4 * (L : ℝ) ^ 2 * MC ^ 2) / κ₀ ^ 2)
    refine ⟨min M_inf (κ₀ ^ 2 / (16 * M_inf)), lt_min (by dsimp [M_inf, MC]; positivity)
      (by dsimp [M_inf, MC]; positivity), ?_⟩
    filter_upwards [hgm.eventually_ge_atTop R₂, Filter.eventually_inf_principal.mpr
      (Filter.Eventually.of_forall fun N (hN : N ∈ 𝓝₂) ↦ hN)] with N hR hN
    rcases hsubint N hN with ⟨γ, hγ_d, hγ_g⟩
    have hP1 : (1 : ℝ) ≤ (pMax N : ℝ) := Nat.one_le_cast.mpr (hpMax N hN)
    have hG_ge : R₂ * (pMax N : ℝ) ≤ gapMin N := (le_div_iff₀ (by positivity)).mp hR
    have hG0 : 0 ≤ gapMin N := le_trans (by dsimp [R₂, M_inf, MC, L₁]; positivity) hG_ge
    have hstep : ∀ d : ℕ, (hd : d + 1 < L) →
        gapMin N ≤ (nBase N ⟨d + 1, hd⟩ : ℝ) - (nBase N ⟨d, by omega⟩ : ℝ) := fun d hd ↦ by
      have h := Finset.inf'_le (gapF N) (Finset.mem_univ (⟨d + 1, hd⟩ : Fin L))
      simp only [gapF, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at h; exact h
    have hn_ge_G : ∀ j : Fin L, gapMin N ≤ (nBase N j : ℝ) := fun ⟨v, hv⟩ ↦ by
      induction v with
      | zero =>
        have h := Finset.inf'_le (gapF N) (Finset.mem_univ (⟨0, hv⟩ : Fin L))
        dsimp only [gapF, ↓reduceDIte] at h; exact h
      | succ d ih => linarith [ih (by omega), hstep d hv, hG0]
    have hn_diff : ∀ j₁ j₂ : Fin L, j₁ < j₂ →
        gapMin N ≤ (nBase N j₂ : ℝ) - (nBase N j₁ : ℝ) := by
      intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hlt; simp only [Fin.lt_def] at hlt
      have hs : ∀ d : ℕ, (hd : v₁ + d + 1 < L) →
          gapMin N ≤ (nBase N ⟨v₁ + d + 1, hd⟩ : ℝ) - (nBase N ⟨v₁, hv₁⟩ : ℝ) := fun d ↦ by
        induction d with
        | zero => intro hd; exact hstep v₁ hd
        | succ d ih =>
          intro hd; have hst := hstep (v₁ + d + 1) hd
          change gapMin N ≤ (nBase N ⟨v₁ + (d + 1) + 1, hd⟩ : ℝ) -
            (nBase N ⟨v₁ + d + 1, by omega⟩ : ℝ) at hst
          linarith [ih (by omega), hst, hG0]
      have h1 := hs (v₂ - v₁ - 1) (by omega)
      rwa [show (⟨v₁ + (v₂ - v₁ - 1) + 1, by omega⟩ : Fin L) = ⟨v₂, hv₂⟩ by ext; dsimp; omega]
        at h1
    exact case2_pt hD_pos ε (Λ₁Heavy N) (Λ₂Heavy N) (p₁ N) (p₂ N) (clusters N) (nBase N) k
      hsgn_abs hMε0 hMε_bd hK₂ hP1 hu₀_pos hu₀_le hκ₀_pos hL_pos (hs_cont N) (hsΛ N hN)
      (hdeg N hN) hγ_d hγ_g hn_ge_G hn_diff hG_ge

end

end Papers.arxiv_2312_04454
