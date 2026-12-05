module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prit Pritam Paikaray, Sanghamitra Beuria,
   Nigam Chandra Parida, "Numerical Approximation of Stochastic Volterra-Fredholm Integral
   Equation using Walsh Function", arXiv:2305.16678, https://arxiv.org/abs/2305.16678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16678.ConvergenceBounds

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 5 Convergence Analysis: Theorem 5.3 Counterexample, Repair, and Witness

This module formalizes Theorem 5.3 (`main.tex:331-485`) from Paikaray, Beuria, and Parida
(`arXiv:2305.16678`), strictly inside `namespace Papers.arxiv_2305_16678`:

* **Case-1 counterexample (`theorem_5_3_counterexample`, `README.md#formalization-notes`)**: without
  a contraction
  condition on the Fredholm kernel `k(s, t)`, Theorem 5.3 fails even on a genuine nontrivial
  filtered Brownian motion with constant deterministic data `f = 0`, `k = 1`, `k₁ = 0`, `k₂ = 0`,
  exact solution `x = 1`, and approximate solution `x_m = 0`.
* **Repaired convergence theorems (`theorem_5_3_repaired_interval`, `theorem_5_3_repaired`,
  `theorem_5_3_asymptotic`)**: adding the Fredholm–Volterra contraction condition
  `14 (β - α)² (ρ + √2 L h)² exp(14 ((ρ₁ + √2 L₁ h)² + (ρ₂ + √2 L₂ h)²)) < 1`
  (with `L²`-boundedness and measurability of the solution/approximation) closes the Fredholm
  tail via linear Gronwall iteration (`gronwall_linear_Ioc`), yielding `‖x(t) - x_m(t)‖₂² = O(h²)`
  at every non-dyadic `t ∈ (0, 1)` and in `L²([0, 1) × Ω)`.
* **Unconditional pure-Volterra corollary (`theorem_5_3_volterra`)**: when `k = 0` (`ρ = 0`,
  `L = 0`), the contraction condition holds automatically (`0 < 1`).
* **Joint non-vacuity witness (`theorem_5_3_nonvacuity_witness`)**: concrete nontrivial Brownian
  instantiation verifying every hypothesis of `theorem_5_3_repaired` and
  `theorem_5_3_asymptotic` jointly with `x = 1 ≠ 0` and `k = 1/5 ≠ 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix Set TauCeti TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2305_16678

/-! ### Case-1 Counterexample to Uncontracted Theorem 5.3 -/

/-- **Counterexample to literal Theorem 5.3 (`main.tex:331-337`, `README.md#formalization-notes`)**:
Without a contraction condition on the Fredholm kernel `k(s, t)`, Theorem 5.3 is false on a
genuine nontrivial filtered Brownian space `(Ω, ℱ, B, P)`: take `f = 0`, `k = 1`, `k₁ = 0`,
`k₂ = 0`, exact solution `x = 1`, and approximate solution `x_m = 0` (`m = 2^k`). Both
hypotheses (1) and (2) hold (`C = L = L₁ = L₂ = 0`, `ρ = σ = 1`, `ρ₁ = ρ₂ = 0`), `x` solves
`\label{Eq:Ram}`, `x_m` solves both the Walsh-approximated LSVFIE and the Section 4 algebraic
system `\label{Krishna}`, yet `‖x(t) - x_m(t)‖₂² = 1 ≠ O(h²)` for every `t ∈ [0, 1)`. -/
theorem theorem_5_3_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredPreBrownianReal ℱ B P),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      let f : ℝ → Ω → ℝ := fun _ _ ↦ 0
      let k : ℝ → ℝ → Ω → ℝ := fun _ _ _ ↦ 1
      let k₁ : ℝ → ℝ → Ω → ℝ := fun _ _ _ ↦ 0
      let k₂ : ℝ → ℝ → Ω → ℝ := fun _ _ _ ↦ 0
      let x : ℝ → Ω → ℝ := fun _ _ ↦ 1
      let x_m : ℕ → ℝ → Ω → ℝ := fun _ _ _ ↦ 0
      (∀ ω, MemLp (fun t ↦ f t ω) 2 (volume.restrict (Ico (0 : ℝ) 1)) ∧
        (∀ s t, |f s ω - f t ω| ≤ 0 * |s - t|) ∧
        (∀ s t u v, |k s t ω - k u v ω| ≤ 0 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
        (∀ s t u v, |k₁ s t ω - k₁ u v ω| ≤ 0 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
        (∀ s t u v, |k₂ s t ω - k₂ u v ω| ≤ 0 * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
        (∀ s, |x s ω| ≤ 1) ∧ (∀ s t, |k s t ω| ≤ 1) ∧
        (∀ s t, |k₁ s t ω| ≤ 0) ∧ (∀ s t, |k₂ s t ω| ≤ 0)) ∧
      IsSVFIESolution hB f k k₁ k₂ x ∧
      (∀ k_idx : ℕ, IsSVFIESolution hB
        (walshApproxProc (2 ^ k_idx) f) (walshApprox2DProc (2 ^ k_idx) k)
        (walshApprox2DProc (2 ^ k_idx) k₁) (walshApprox2DProc (2 ^ k_idx) k₂)
        (x_m k_idx)) ∧
      (∀ k_idx : ℕ, ∀ ω : Ω,
        let m : ℝ := (2 ^ k_idx : ℕ)
        let F := bpfSubintVec (2 ^ k_idx) (fun s ↦ f s ω)
        let K := bpfSubintMatrix (2 ^ k_idx) (fun u v ↦ k u v ω)
        let K₁ := bpfSubintMatrix (2 ^ k_idx) (fun u v ↦ k₁ u v ω)
        let K₂ := bpfSubintMatrix (2 ^ k_idx) (fun u v ↦ k₂ u v ω)
        let X : Fin (2 ^ k_idx) → ℝ := 0
        let H₁_hat := Matrix.diag (m • (K₁ᵀ * Matrix.diagonal X * bpfIntMatrix (2 ^ k_idx)))
        let H₂_hat := Matrix.diag
          (m • (K₂ᵀ * Matrix.diagonal X * bpfStochIntMatrix B (2 ^ k_idx) ω))
        ((1 : Matrix (Fin (2 ^ k_idx)) (Fin (2 ^ k_idx)) ℝ) - m • Kᵀ) *ᵥ X - F -
          m • H₁_hat - m • H₂_hat = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ k_idx : ℕ,
        l2Norm P (fun ω ↦ x t ω - x_m k_idx t ω) ^ 2 = 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ¬ ∃ K_err : ℝ, ∀ k_idx : ℕ,
        l2Norm P (fun ω ↦ x t ω - x_m k_idx t ω) ^ 2 ≤
          K_err * ((2 ^ k_idx : ℕ) : ℝ)⁻¹ ^ 2) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hB : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun g : ℕ → C(unitInterval, ℝ) ↦ g 0 0) h)⟩
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hB, hnt, continuous_gluedWienerProcess, ?_⟩
  intro f k k₁ k₂ x x_m
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  refine ⟨fun ω ↦ ?_, ?_, fun k_idx ↦ ?_, fun k_idx ω ↦ ?_, fun t _ k_idx ↦ ?_, ?_⟩
  · refine ⟨MemLp.zero, fun s t ↦ by simp [f], fun s t u v ↦ by simp [k],
      fun s t u v ↦ by simp [k₁], fun s t u v ↦ by simp [k₂], fun s ↦ by norm_num [x],
      fun s t ↦ by norm_num [k], fun s t ↦ by norm_num [k₁], fun s t ↦ by norm_num [k₂]⟩
  · rw [isSVFIESolution_def]
    intro t ht
    let T : ℝ≥0 := ⟨t, ht.1⟩
    have h0 := (hB.itoIntegral_zero_indist hc).ae_eq_eval T
    have hzero : (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') = 0 := by
      ext; simp [k₂]
    filter_upwards [h0] with ω hω
    have hito : hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') T ω = 0 := by
      rw [hzero, hω]; simp only [Pi.zero_apply]
    change x t ω = f t ω + (∫ s in (0 : ℝ)..1, k s t ω * x s ω) +
      (∫ s in (0 : ℝ)..t, k₁ s t ω * x s ω) +
      hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') T ω
    rw [hito]
    simp [x, f, k, k₁]
  · rw [isSVFIESolution_def]
    intro t ht
    let T : ℝ≥0 := ⟨t, ht.1⟩
    have h0 := (hB.itoIntegral_zero_indist hc).ae_eq_eval T
    have hfm : ∀ ω u, walshApprox (2 ^ k_idx) (fun s ↦ f s ω) u = 0 := fun ω u ↦ by
      rw [walshApprox_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [walshCoeff_def, f]
    have hk₁m : ∀ ω u v, walshApprox2D (2 ^ k_idx) (fun a b ↦ k₁ a b ω) u v = 0 :=
      fun ω u v ↦ by
        rw [walshApprox2D_def]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [walshCoeff2D_def, k₁]
    have hzero : (fun (s : ℝ≥0) ω' ↦
        walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' * x_m k_idx (s : ℝ) ω') = 0 := by
      ext; simp [x_m]
    filter_upwards [h0] with ω hω
    have hito : hB.itoIntegral
        (fun (s : ℝ≥0) ω' ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' * x_m k_idx (s : ℝ) ω')
        T ω = 0 := by
      rw [hzero, hω]; simp only [Pi.zero_apply]
    change x_m k_idx t ω = walshApproxProc (2 ^ k_idx) f t ω +
      (∫ s in (0 : ℝ)..1, walshApprox2DProc (2 ^ k_idx) k s t ω * x_m k_idx s ω) +
      (∫ s in (0 : ℝ)..t, walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m k_idx s ω) +
      hB.itoIntegral
        (fun (s : ℝ≥0) ω' ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' * x_m k_idx (s : ℝ) ω')
        T ω
    rw [hito]
    simp [x_m, walshApproxProc_apply, walshApprox2DProc_apply, hfm, hk₁m]
  · ext j
    simp [f, k₁, k₂, bpfSubintVec_apply]
  · simp [x, x_m, l2Norm_def]
  · intro t _ ⟨K_err, hK⟩
    obtain ⟨N, hN⟩ := exists_nat_gt K_err
    have hk := hK N
    have h1 : l2Norm stdWienerInfinitePi (fun ω ↦ x t ω - x_m N t ω) ^ 2 = 1 := by
      simp [x, x_m, l2Norm_def]
    rw [h1] at hk
    have hpow : (K_err : ℝ) < ((2 ^ N : ℕ) : ℝ) ^ 2 := by
      have h2N : (N : ℝ) < ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := N)
      have hge1 : (1 : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_two_pow (n := N)
      have hsq : ((2 ^ N : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) ^ 2 := by nlinarith
      linarith
    have hpos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) ^ 2 := by positivity
    have hlt : K_err * ((2 ^ N : ℕ) : ℝ)⁻¹ ^ 2 < 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_lt_one hpos]
      exact hpow
    linarith

private lemma fredholm_volterra_gronwall_bound
    {α β R₁ R_Fred R_Volt : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (k_idx : ℕ) (hR₁ : 0 ≤ R₁) (hR_Fred : 0 ≤ R_Fred) (hR_Volt : 0 ≤ R_Volt)
    {e : ℝ → ℝ} (he_sm : StronglyMeasurable e) (he_nn : ∀ s, 0 ≤ e s)
    (he_int_Ioo : IntegrableOn e (Ioo (0 : ℝ) 1) volume)
    (hM : ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, e t ≤ M)
    (h_pt_ineq : ∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
      t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
      e t ≤ R₁ + R_Fred * (∫ s in Ioo α β, e s) + R_Volt * (∫ s in Ioo (0 : ℝ) t, e s))
    (hq : (β - α) * R_Fred * Real.exp R_Volt < 1) :
    let q : ℝ := (β - α) * R_Fred * Real.exp R_Volt
    (∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
      t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
      e t ≤ (R₁ / (1 - q)) * Real.exp (R_Volt * t)) ∧
    (∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      e t ≤ (R₁ * Real.exp R_Volt) / (1 - q)) ∧
    (∫ t in Ico (0 : ℝ) 1, e t ≤ (R₁ * Real.exp R_Volt) / (1 - q)) := by
  intro q
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq
  obtain ⟨M₀, hM₀⟩ := hM
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ t ∈ Ico (0 : ℝ) 1, e t ≤ M := fun t ht ↦ (hM₀ t ht).trans (le_max_left M₀ 0)
  classical
  set goodSet : Set ℝ := {s : ℝ | ∀ r : ℕ, s ≠ (r : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)}
  have hgood_meas : MeasurableSet goodSet := by
    have : goodSet = ⋂ r : ℕ, ({(r : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)}ᶜ : Set ℝ) := by
      ext s; simp [goodSet]
    rw [this]
    exact MeasurableSet.iInter fun r ↦ (measurableSet_singleton _).compl
  set g : ℝ → ℝ := fun s ↦ if s ∈ goodSet then e s else 0
  have hg_sm : StronglyMeasurable g := he_sm.ite hgood_meas stronglyMeasurable_const
  have hgood_ae : ∀ᵐ s : ℝ, s ∈ goodSet := by
    change ∀ᵐ s : ℝ, ∀ r : ℕ, s ≠ (r : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)
    rw [ae_all_iff]; intro r; rw [ae_iff]; simp
  have hg_ae_eq : g =ᵐ[volume] e := by
    filter_upwards [hgood_ae] with s hs
    simp [g, hs]
  have he_int_ab : IntegrableOn e (Ioo α β) volume :=
    he_int_Ioo.mono_set (Set.Ioo_subset_Ioo hα0 hβ1)
  have hg_int_ab_eq : ∫ s in Ioo α β, g s = ∫ s in Ioo α β, e s :=
    setIntegral_congr_ae measurableSet_Ioo (hg_ae_eq.mono fun _ h _ ↦ h)
  have hg_int_0u_eq : ∀ u : ℝ, ∫ s in Ioo (0 : ℝ) u, g s = ∫ s in Ioo (0 : ℝ) u, e s :=
    fun u ↦ setIntegral_congr_ae measurableSet_Ioo (hg_ae_eq.mono fun _ h _ ↦ h)
  set I_ab : ℝ := ∫ s in Ioo α β, e s
  have hI_ab_nn : 0 ≤ I_ab := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ he_nn _
  set C₀ : ℝ := R₁ + R_Fred * I_ab
  have hC₀ : 0 ≤ C₀ := add_nonneg hR₁ (mul_nonneg hR_Fred hI_ab_nn)
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by
    dsimp [g]; split_ifs
    · exact he_nn s
    · exact le_rfl
  have hg_gronwall : ∀ u ∈ Ioc (0 : ℝ) 1, g u ≤ C₀ * Real.exp (R_Volt * u) := by
    refine ProbabilityTheory.gronwall_linear_Ioc (M := M) hC₀ hR_Volt hg_sm.aestronglyMeasurable
      (fun u _ ↦ hg_nn u) (fun u hu ↦ ?_) fun u hu ↦ ?_
    · dsimp [g]
      split_ifs with hgu
      · have hu_ne1 : u ≠ 1 := by simpa using hgu (2 ^ k_idx)
        exact hM_bd u ⟨hu.1.le, lt_of_le_of_ne hu.2 hu_ne1⟩
      · exact hM_nn
    · dsimp [g]
      split_ifs with hgu
      · have hu_ne1 : u ≠ 1 := by simpa using hgu (2 ^ k_idx)
        have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, lt_of_le_of_ne hu.2 hu_ne1⟩
        have hpow : (0 : ℝ) < ((2 ^ k_idx : ℕ) : ℝ) := by positivity
        set j : ℕ := ⌊u * ((2 ^ k_idx : ℕ) : ℝ)⌋₊
        have hj_lt : j < 2 ^ k_idx :=
          (Nat.floor_lt (mul_nonneg hu.1.le hpow.le)).mpr (by nlinarith [hu01.2])
        have hu_Ioo : u ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ))
            (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) := by
          constructor
          · have hle : (j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ) ≤ u :=
              (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hu.1.le hpow.le))
            exact lt_of_le_of_ne hle (hgu j).symm
          · rw [lt_div_iff₀ hpow, Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one (u * ((2 ^ k_idx : ℕ) : ℝ))
        have hpt := h_pt_ineq hj_lt hu_Ioo
        rw [hg_int_0u_eq u]
        exact hpt
      · have hint_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) u, g s :=
          setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hg_nn s
        exact add_nonneg hC₀ (mul_nonneg hR_Volt hint_nn)
  have hI_ab_le : I_ab ≤ (β - α) * C₀ * Real.exp R_Volt := by
    have hfin_ab : volume (Ioo α β) < ⊤ := by simp
    have hg_int_ab : IntegrableOn g (Ioo α β) volume :=
      he_int_ab.congr (ae_restrict_of_ae hg_ae_eq.symm)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ C₀ * Real.exp R_Volt) (Ioo α β) volume :=
      integrableOn_const (hs := hfin_ab.ne)
    have hmono : ∫ s in Ioo α β, g s ≤ ∫ _ in Ioo α β, C₀ * Real.exp R_Volt := by
      refine integral_mono_ae hg_int_ab hconst_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_Ioc : u ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt hα0 hu.1, le_trans hu.2.le hβ1⟩
      have hexp : Real.exp (R_Volt * u) ≤ Real.exp R_Volt :=
        Real.exp_le_exp.mpr (by nlinarith [hu_Ioc.2])
      exact (hg_gronwall u hu_Ioc).trans (mul_le_mul_of_nonneg_left hexp hC₀)
    rw [hg_int_ab_eq, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ)] at hmono
    calc I_ab ≤ (β - α) * (C₀ * Real.exp R_Volt) := hmono
      _ = (β - α) * C₀ * Real.exp R_Volt := by ring
  have hI_ab_bd : I_ab ≤ ((β - α) * R₁ * Real.exp R_Volt) / (1 - q) := by
    rw [le_div_iff₀ h1q_pos]
    have hlin : I_ab ≤ (β - α) * R₁ * Real.exp R_Volt + q * I_ab := by
      calc I_ab ≤ (β - α) * (R₁ + R_Fred * I_ab) * Real.exp R_Volt := hI_ab_le
        _ = (β - α) * R₁ * Real.exp R_Volt + ((β - α) * R_Fred * Real.exp R_Volt) * I_ab := by
            ring
        _ = (β - α) * R₁ * Real.exp R_Volt + q * I_ab := rfl
    linarith
  have hC₀_le : C₀ ≤ R₁ / (1 - q) := by
    calc C₀ = R₁ + R_Fred * I_ab := rfl
      _ ≤ R₁ + R_Fred * (((β - α) * R₁ * Real.exp R_Volt) / (1 - q)) := by gcongr
      _ = R₁ / (1 - q) := by
          have h1 : R_Fred * ((β - α) * R₁ * Real.exp R_Volt) = q * R₁ := by
            dsimp [q]; ring
          rw [mul_div_assoc', h1]
          field_simp [h1q_pos.ne']
          ring
  have h_nondyadic : ∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
      t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
      e t ≤ (R₁ / (1 - q)) * Real.exp (R_Volt * t) := by
    intro j hj t ht
    have hm_pos : (0 : ℝ) < ((2 ^ k_idx : ℕ) : ℝ) := by positivity
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
    have ht1 : t ≤ 1 := le_trans ht.2.le (by
      rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hj)
    have ht_good : t ∈ goodSet := by
      intro r hr
      have h1 : ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) < (r : ℝ) / ((2 ^ k_idx : ℕ) : ℝ) :=
        hr ▸ ht.1
      have h2 : (r : ℝ) / ((2 ^ k_idx : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ) :=
        hr ▸ ht.2
      rw [div_lt_div_iff_of_pos_right hm_pos] at h1 h2
      have hjr : j < r := by exact_mod_cast h1
      have hrj : r < j + 1 := by exact_mod_cast h2
      omega
    have hgt : g t = e t := by simp [g, ht_good]
    rw [← hgt]
    exact (hg_gronwall t ⟨ht0, ht1⟩).trans
      (mul_le_mul_of_nonneg_right hC₀_le (Real.exp_nonneg _))
  have h_ae : ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      e t ≤ (R₁ * Real.exp R_Volt) / (1 - q) := by
    filter_upwards [ae_not_dyadic_Ico k_idx, ae_restrict_mem measurableSet_Ico]
      with t ⟨j, hj, ht⟩ ht_Ico
    have hexp : Real.exp (R_Volt * t) ≤ Real.exp R_Volt :=
      Real.exp_le_exp.mpr (by nlinarith [ht_Ico.2])
    calc e t ≤ (R₁ / (1 - q)) * Real.exp (R_Volt * t) := h_nondyadic hj ht
      _ ≤ (R₁ / (1 - q)) * Real.exp R_Volt :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hR₁ h1q_pos.le)
      _ = (R₁ * Real.exp R_Volt) / (1 - q) := by ring
  refine ⟨h_nondyadic, h_ae, ?_⟩
  have hfin_Ico : volume (Ico (0 : ℝ) 1) < ⊤ := by simp
  have hlhs_int : Integrable e (volume.restrict (Ico (0 : ℝ) 1)) :=
    he_int_Ioo.congr_set_ae Ioo_ae_eq_Ico.symm
  have hconst_int : Integrable (fun _ : ℝ ↦ (R₁ * Real.exp R_Volt) / (1 - q))
      (volume.restrict (Ico (0 : ℝ) 1)) := integrableOn_const (hs := hfin_Ico.ne)
  have hmono := integral_mono_ae hlhs_int hconst_int h_ae
  simpa [Measure.real] using hmono

/-- **Repaired Theorem 5.3 on general Fredholm interval `[α, β] ⊆ [0, 1]`**:
Under the Lipschitz and bound hypotheses of Theorem 5.3, joint measurability, `L²`-boundedness of
`x - x_m`, genuine Brownian Itô integrability, and the Fredholm–Volterra contraction condition
`q := 14 (β - α)² (ρ + √2 L h)² exp(14 ((ρ₁ + √2 L₁ h)² + (ρ₂ + √2 L₂ h)²)) < 1`,
the mean-square approximation error satisfies `‖x(t) - x_m(t)‖₂² ≤ (R₁ / (1 - q)) exp(R_Volt t)`
at every non-dyadic `t ∈ (0, 1)`, hence almost everywhere and integrated on `[0, 1)`. -/
theorem theorem_5_3_repaired_interval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (k_idx : ℕ) {f x x_m : ℝ → Ω → ℝ} {k k₁ k₂ : ℝ → ℝ → Ω → ℝ}
    {C L L₁ L₂ σ ρ ρ₁ ρ₂ : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hf_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |f s ω - f t ω| ≤ C * |s - t|)
    (hk_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k s t ω - k u v ω| ≤ L * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₁_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₁ s t ω - k₁ u v ω| ≤ L₁ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₂_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₂ s t ω - k₂ u v ω| ≤ L₂ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hx_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, |x s ω| ≤ σ)
    (hk_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k s t ω| ≤ ρ)
    (hk₁_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₁ s t ω| ≤ ρ₁)
    (hk₂_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₂ s t ω| ≤ ρ₂)
    (hx_meas : StronglyMeasurable (Function.uncurry x))
    (hxm_meas : StronglyMeasurable (Function.uncurry x_m))
    (hk_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k p.1 p.2.1 p.2.2))
    (hk₁_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k₁ p.1 p.2.1 p.2.2))
    (hdiff_int : ∀ t ∈ Ico (0 : ℝ) 1, Integrable (fun ω ↦ (x t ω - x_m t ω) ^ 2) P)
    (hM : ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∫ ω, (x t ω - x_m t ω) ^ 2 ∂P ≤ M)
    (hk₂_bi : ∀ t ∈ Ico (0 : ℝ) 1,
      BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω))
    (hk₂m_bi : ∀ t ∈ Ico (0 : ℝ) 1, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_m (s : ℝ) ω))
    (hx_sol : ∀ t : ℝ, (ht : t ∈ Ico (0 : ℝ) 1) → ∀ᵐ ω ∂P,
      x t ω = f t ω + (∫ s in α..β, k s t ω * x s ω) +
        (∫ s in (0 : ℝ)..t, k₁ s t ω * x s ω) +
        hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') ⟨t, ht.1⟩ ω)
    (hxm_sol : ∀ t : ℝ, (ht : t ∈ Ico (0 : ℝ) 1) → ∀ᵐ ω ∂P,
      x_m t ω = walshApproxProc (2 ^ k_idx) f t ω +
        (∫ s in α..β, walshApprox2DProc (2 ^ k_idx) k s t ω * x_m s ω) +
        (∫ s in (0 : ℝ)..t, walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m s ω) +
        hB.itoIntegral
          (fun (s : ℝ≥0) ω' ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' * x_m (s : ℝ) ω')
          ⟨t, ht.1⟩ ω)
    (hq : 14 * (β - α) ^ 2 * (ρ + Real.sqrt 2 * L * ((2 ^ k_idx : ℕ) : ℝ)⁻¹) ^ 2 *
      Real.exp (14 * ((ρ₁ + Real.sqrt 2 * L₁ * ((2 ^ k_idx : ℕ) : ℝ)⁻¹) ^ 2 +
        (ρ₂ + Real.sqrt 2 * L₂ * ((2 ^ k_idx : ℕ) : ℝ)⁻¹) ^ 2)) < 1) :
    let h : ℝ := ((2 ^ k_idx : ℕ) : ℝ)⁻¹
    let R₁ : ℝ := 7 * (C ^ 2 + 2 * (β - α) ^ 2 * (Real.sqrt 2 * L * σ) ^ 2 +
      2 * (Real.sqrt 2 * L₁ * σ) ^ 2 + 2 * (Real.sqrt 2 * L₂ * σ) ^ 2) * h ^ 2
    let R_Volt : ℝ := 14 * ((ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂ * h) ^ 2)
    let q : ℝ := 14 * (β - α) ^ 2 * (ρ + Real.sqrt 2 * L * h) ^ 2 * Real.exp R_Volt
    (∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
      t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
      l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤ (R₁ / (1 - q)) * Real.exp (R_Volt * t)) ∧
    (∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤ (R₁ * Real.exp R_Volt) / (1 - q)) ∧
    (∫ t in Ico (0 : ℝ) 1, l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤
      (R₁ * Real.exp R_Volt) / (1 - q)) := by
  intro h R₁ R_Volt q
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hh : 0 ≤ h := by positivity
  have hR_Volt : 0 ≤ R_Volt := by positivity
  have hR₁ : 0 ≤ R₁ := by positivity
  set R_Fred : ℝ := 14 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2
  have hR_Fred : 0 ≤ R_Fred := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hαβ))
    (sq_nonneg _)
  have hq_eq : q = (β - α) * R_Fred * Real.exp R_Volt := by dsimp [q, R_Fred]; ring
  obtain ⟨M₀, hM₀⟩ := hM
  set M : ℝ := max M₀ 0
  have hM_bd : ∀ t ∈ Ico (0 : ℝ) 1, ∫ ω, (x t ω - x_m t ω) ^ 2 ∂P ≤ M :=
    fun t ht ↦ (hM₀ t ht).trans (le_max_left M₀ 0)
  set diffSq : ℝ → Ω → ℝ := fun s ω ↦ (x s ω - x_m s ω) ^ 2
  set e : ℝ → ℝ := fun s ↦ ∫ ω, diffSq s ω ∂P
  have hdiff_sm : StronglyMeasurable (Function.uncurry diffSq) := (hx_meas.sub hxm_meas).pow 2
  have he_sm : StronglyMeasurable e := hdiff_sm.integral_prod_right'
  have he_norm_sm : StronglyMeasurable (fun s ↦ ∫ ω, ‖diffSq s ω‖ ∂P) := by
    have heq : (fun s ↦ ∫ ω, ‖diffSq s ω‖ ∂P) = e := by
      ext s; simp only [e, diffSq, Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq]; exact he_sm
  have he_nn : ∀ s, 0 ≤ e s := fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hdiff_prod : Integrable (fun p : Ω × ℝ ↦ diffSq p.2 p.1)
      (P.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hsm : StronglyMeasurable (fun p : Ω × ℝ ↦ diffSq p.2 p.1) :=
      hdiff_sm.comp_measurable measurable_swap
    rw [integrable_prod_iff' hsm.aestronglyMeasurable]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        hdiff_int s (Ioo_subset_Ico_self hs), ?_⟩
    have hfin : volume (Ioo (0 : ℝ) 1) < ⊤ := by simp
    refine (integrableOn_const (C := M) (hs := hfin.ne)).mono' he_norm_sm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnonneg : 0 ≤ ∫ ω, ‖diffSq s ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    have hnorm_eq : (fun ω ↦ ‖diffSq s ω‖) = fun ω ↦ diffSq s ω := funext fun ω ↦
      Real.norm_of_nonneg (sq_nonneg _)
    rw [hnorm_eq]
    exact hM_bd s (Ioo_subset_Ico_self hs)
  have he_int_Ioo : Integrable e (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hdiff_prod.integral_prod_right
  have h_pt_ineq : ∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
      t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
      e t ≤ R₁ + R_Fred * (∫ s in Ioo α β, e s) + R_Volt * (∫ s in Ioo (0 : ℝ) t, e s) :=
    fun {_} hj {_} ht ↦ expected_error_pointwise_ineq hB hc hα0 hαβ hβ1 k_idx hC hL hL₁ hL₂
      hσ hρ hρ₁ hρ₂ hf_lip hk_lip hk₁_lip hk₂_lip hx_bd hk_bd hk₁_bd hk₂_bd hx_meas hxm_meas
      hk_meas hk₁_meas hdiff_int he_int_Ioo hdiff_prod hk₂_bi hk₂m_bi hx_sol hxm_sol hj ht
  have hbd := fredholm_volterra_gronwall_bound hα0 hαβ hβ1 k_idx hR₁ hR_Fred hR_Volt he_sm he_nn
    he_int_Ioo ⟨M, hM_bd⟩ h_pt_ineq (by simpa only [← hq_eq] using hq)
  dsimp only at hbd
  have he_eq : ∀ t : ℝ, l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 = e t :=
    fun t ↦ l2Norm_sq P (fun ω ↦ x t ω - x_m t ω)
  simpa only [he_eq, ← hq_eq] using hbd

/-- **Repaired Theorem 5.3 (`\label{Eq:Ram}`, `main.tex:331-485`)**:
On `[0, 1]`, if `x` solves `IsSVFIESolution hB f k k₁ k₂ x`, `x_m` solves `IsSVFIESolution` for
the `2^k`-term Walsh-approximated coefficients, the standard Lipschitz/bound/measurability/`L²`/Itô
hypotheses hold, and `q := 14 (ρ + √2 L h)² exp(14 ((ρ₁ + √2 L₁ h)² + (ρ₂ + √2 L₂ h)²)) < 1`,
then `‖x(t) - x_m(t)‖₂² ≤ (R₁ / (1 - q)) exp(R_Volt t)` at every non-dyadic `t ∈ (0, 1)`, hence
`a.e.` and integrated on `[0, 1)`. -/
theorem theorem_5_3_repaired {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (k_idx : ℕ) {f x x_m : ℝ → Ω → ℝ} {k k₁ k₂ : ℝ → ℝ → Ω → ℝ}
    {C L L₁ L₂ σ ρ ρ₁ ρ₂ : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hf_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |f s ω - f t ω| ≤ C * |s - t|)
    (hk_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k s t ω - k u v ω| ≤ L * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₁_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₁ s t ω - k₁ u v ω| ≤ L₁ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₂_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₂ s t ω - k₂ u v ω| ≤ L₂ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hx_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, |x s ω| ≤ σ)
    (hk_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k s t ω| ≤ ρ)
    (hk₁_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₁ s t ω| ≤ ρ₁)
    (hk₂_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₂ s t ω| ≤ ρ₂)
    (hx_meas : StronglyMeasurable (Function.uncurry x))
    (hxm_meas : StronglyMeasurable (Function.uncurry x_m))
    (hk_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k p.1 p.2.1 p.2.2))
    (hk₁_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k₁ p.1 p.2.1 p.2.2))
    (hdiff_int : ∀ t ∈ Ico (0 : ℝ) 1, Integrable (fun ω ↦ (x t ω - x_m t ω) ^ 2) P)
    (hM : ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∫ ω, (x t ω - x_m t ω) ^ 2 ∂P ≤ M)
    (hk₂_bi : ∀ t ∈ Ico (0 : ℝ) 1,
      BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω))
    (hk₂m_bi : ∀ t ∈ Ico (0 : ℝ) 1, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_m (s : ℝ) ω))
    (hx_sol : IsSVFIESolution hB f k k₁ k₂ x)
    (hxm_sol : IsSVFIESolution hB
      (walshApproxProc (2 ^ k_idx) f) (walshApprox2DProc (2 ^ k_idx) k)
      (walshApprox2DProc (2 ^ k_idx) k₁) (walshApprox2DProc (2 ^ k_idx) k₂) x_m)
    (hq : 14 * (ρ + Real.sqrt 2 * L * ((2 ^ k_idx : ℕ) : ℝ)⁻¹) ^ 2 *
      Real.exp (14 * ((ρ₁ + Real.sqrt 2 * L₁ * ((2 ^ k_idx : ℕ) : ℝ)⁻¹) ^ 2 +
        (ρ₂ + Real.sqrt 2 * L₂ * ((2 ^ k_idx : ℕ) : ℝ)⁻¹) ^ 2)) < 1) :
    let h : ℝ := ((2 ^ k_idx : ℕ) : ℝ)⁻¹
    let R₁ : ℝ := 7 * (C ^ 2 + 2 * (Real.sqrt 2 * L * σ) ^ 2 +
      2 * (Real.sqrt 2 * L₁ * σ) ^ 2 + 2 * (Real.sqrt 2 * L₂ * σ) ^ 2) * h ^ 2
    let R_Volt : ℝ := 14 * ((ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂ * h) ^ 2)
    let q : ℝ := 14 * (ρ + Real.sqrt 2 * L * h) ^ 2 * Real.exp R_Volt
    (∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
      t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
      l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤ (R₁ / (1 - q)) * Real.exp (R_Volt * t)) ∧
    (∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤ (R₁ * Real.exp R_Volt) / (1 - q)) ∧
    (∫ t in Ico (0 : ℝ) 1, l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤
      (R₁ * Real.exp R_Volt) / (1 - q)) := by
  rw [isSVFIESolution_def] at hx_sol hxm_sol
  have hres := theorem_5_3_repaired_interval hB hc (α := 0) (β := 1) le_rfl zero_le_one le_rfl
    k_idx hC hL hL₁ hL₂ hσ hρ hρ₁ hρ₂ hf_lip hk_lip hk₁_lip hk₂_lip hx_bd hk_bd hk₁_bd hk₂_bd
    hx_meas hxm_meas hk_meas hk₁_meas hdiff_int hM hk₂_bi hk₂m_bi hx_sol hxm_sol (by simpa using hq)
  simpa only [sub_zero, one_pow, mul_one, one_mul] using hres

/-- **Asymptotic `O(h²)` rate for Theorem 5.3 (`main.tex:337`)**:
under the `h = 1` Fredholm–Volterra contraction condition
`14 (ρ + √2 L)² exp(14 ((ρ₁ + √2 L₁)² + (ρ₂ + √2 L₂)²)) < 1`, there exists an explicit
constant `K_err ≥ 0` independent of `k_idx` such that `‖x(t) - x_m(k_idx, t)‖₂² ≤ K_err h²`
(`h = 2⁻ᵏ`) on non-dyadic `t`, `a.e.` on `[0, 1)`, and integrated on `[0, 1)`. -/
theorem theorem_5_3_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {f x : ℝ → Ω → ℝ} {x_seq : ℕ → ℝ → Ω → ℝ} {k k₁ k₂ : ℝ → ℝ → Ω → ℝ}
    {C L L₁ L₂ σ ρ ρ₁ ρ₂ : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hf_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |f s ω - f t ω| ≤ C * |s - t|)
    (hk_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k s t ω - k u v ω| ≤ L * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₁_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₁ s t ω - k₁ u v ω| ≤ L₁ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₂_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₂ s t ω - k₂ u v ω| ≤ L₂ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hx_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, |x s ω| ≤ σ)
    (hk_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k s t ω| ≤ ρ)
    (hk₁_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₁ s t ω| ≤ ρ₁)
    (hk₂_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₂ s t ω| ≤ ρ₂)
    (hx_meas : StronglyMeasurable (Function.uncurry x))
    (hxm_meas : ∀ k_idx : ℕ, StronglyMeasurable (Function.uncurry (x_seq k_idx)))
    (hk_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k p.1 p.2.1 p.2.2))
    (hk₁_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k₁ p.1 p.2.1 p.2.2))
    (hdiff_int : ∀ k_idx : ℕ, ∀ t ∈ Ico (0 : ℝ) 1,
      Integrable (fun ω ↦ (x t ω - x_seq k_idx t ω) ^ 2) P)
    (hM : ∀ k_idx : ℕ, ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∫ ω, (x t ω - x_seq k_idx t ω) ^ 2 ∂P ≤ M)
    (hk₂_bi : ∀ t ∈ Ico (0 : ℝ) 1,
      BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω))
    (hk₂m_bi : ∀ k_idx : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_seq k_idx (s : ℝ) ω))
    (hx_sol : IsSVFIESolution hB f k k₁ k₂ x)
    (hxm_sol : ∀ k_idx : ℕ, IsSVFIESolution hB
      (walshApproxProc (2 ^ k_idx) f) (walshApprox2DProc (2 ^ k_idx) k)
      (walshApprox2DProc (2 ^ k_idx) k₁) (walshApprox2DProc (2 ^ k_idx) k₂) (x_seq k_idx))
    (hq : 14 * (ρ + Real.sqrt 2 * L) ^ 2 *
      Real.exp (14 * ((ρ₁ + Real.sqrt 2 * L₁) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂) ^ 2)) < 1) :
    ∃ K_err : ℝ, 0 ≤ K_err ∧ ∀ k_idx : ℕ,
      (∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
        t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
        l2Norm P (fun ω ↦ x t ω - x_seq k_idx t ω) ^ 2 ≤
          K_err * ((2 ^ k_idx : ℕ) : ℝ)⁻¹ ^ 2) ∧
      (∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
        l2Norm P (fun ω ↦ x t ω - x_seq k_idx t ω) ^ 2 ≤
          K_err * ((2 ^ k_idx : ℕ) : ℝ)⁻¹ ^ 2) ∧
      (∫ t in Ico (0 : ℝ) 1, l2Norm P (fun ω ↦ x t ω - x_seq k_idx t ω) ^ 2 ≤
        K_err * ((2 ^ k_idx : ℕ) : ℝ)⁻¹ ^ 2) := by
  set R_Volt_u : ℝ := 14 * ((ρ₁ + Real.sqrt 2 * L₁) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂) ^ 2)
  set q_u : ℝ := 14 * (ρ + Real.sqrt 2 * L) ^ 2 * Real.exp R_Volt_u
  set C_lead : ℝ := 7 * (C ^ 2 + 2 * (Real.sqrt 2 * L * σ) ^ 2 +
    2 * (Real.sqrt 2 * L₁ * σ) ^ 2 + 2 * (Real.sqrt 2 * L₂ * σ) ^ 2)
  set K_err : ℝ := C_lead * Real.exp R_Volt_u / (1 - q_u)
  have h1qu : 0 < 1 - q_u := sub_pos.mpr hq
  refine ⟨K_err, by positivity, fun k_idx ↦ ?_⟩
  set h : ℝ := ((2 ^ k_idx : ℕ) : ℝ)⁻¹
  have hh_le1 : h ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow (n := k_idx))
  have hh_nn : 0 ≤ h := by positivity
  set R_Volt : ℝ := 14 * ((ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂ * h) ^ 2)
  set q : ℝ := 14 * (ρ + Real.sqrt 2 * L * h) ^ 2 * Real.exp R_Volt
  have hL₁_mul : Real.sqrt 2 * L₁ * h ≤ Real.sqrt 2 * L₁ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh_le1 (by positivity)
  have hL₂_mul : Real.sqrt 2 * L₂ * h ≤ Real.sqrt 2 * L₂ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh_le1 (by positivity)
  have hL_mul : Real.sqrt 2 * L * h ≤ Real.sqrt 2 * L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh_le1 (by positivity)
  have hRV_le : R_Volt ≤ R_Volt_u := by dsimp [R_Volt, R_Volt_u]; gcongr
  have hq_le : q ≤ q_u := by
    dsimp [q, q_u]
    gcongr
  have hq_lt : q < 1 := lt_of_le_of_lt hq_le hq
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hres := theorem_5_3_repaired hB hc k_idx hC hL hL₁ hL₂ hσ hρ hρ₁ hρ₂ hf_lip hk_lip hk₁_lip
    hk₂_lip hx_bd hk_bd hk₁_bd hk₂_bd hx_meas (hxm_meas k_idx) hk_meas hk₁_meas
    (hdiff_int k_idx) (hM k_idx) hk₂_bi (hk₂m_bi k_idx) hx_sol (hxm_sol k_idx) hq_lt
  dsimp only at hres
  have hmono_coef : (C_lead * h ^ 2 * Real.exp R_Volt) / (1 - q) ≤ K_err * h ^ 2 := by
    rw [show K_err * h ^ 2 = (C_lead * h ^ 2 * Real.exp R_Volt_u) / (1 - q_u) by
      dsimp [K_err]; ring]
    exact div_le_div₀ (by positivity) (by gcongr) h1qu (by linarith)
  have hC_eq : 7 * (C ^ 2 + 2 * (Real.sqrt 2 * L * σ) ^ 2 +
      2 * (Real.sqrt 2 * L₁ * σ) ^ 2 + 2 * (Real.sqrt 2 * L₂ * σ) ^ 2) * h ^ 2 = C_lead * h ^ 2 :=
    rfl
  refine ⟨fun {j} hj {t} ht ↦ ?_, ?_, ?_⟩
  · have ht1 : t ≤ 1 := le_trans ht.2.le (by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hj)
    have h1 := hres.1 hj ht
    rw [hC_eq] at h1
    have hexp : Real.exp (R_Volt * t) ≤ Real.exp R_Volt :=
      Real.exp_le_exp.mpr (by nlinarith [ht1])
    calc l2Norm P (fun ω ↦ x t ω - x_seq k_idx t ω) ^ 2
        ≤ (C_lead * h ^ 2 / (1 - q)) * Real.exp (R_Volt * t) := h1
      _ ≤ (C_lead * h ^ 2 * Real.exp R_Volt) / (1 - q) := by
          rw [div_mul_eq_mul_div]; gcongr
      _ ≤ K_err * h ^ 2 := hmono_coef
  · filter_upwards [hres.2.1] with t ht
    rw [hC_eq] at ht
    exact ht.trans hmono_coef
  · have h3 := hres.2.2
    rw [hC_eq] at h3
    exact h3.trans hmono_coef

/-- **Unconditional Pure-Volterra Corollary (`k = 0`)**:
when the Fredholm kernel vanishes identically (`k = 0`, `L = 0`, `ρ = 0`), the contraction
parameter vanishes (`q = 0 < 1`) and the Volterra error bound holds unconditionally without any
smallness hypothesis. -/
theorem theorem_5_3_volterra {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (k_idx : ℕ) {f x x_m : ℝ → Ω → ℝ} {k₁ k₂ : ℝ → ℝ → Ω → ℝ}
    {C L₁ L₂ σ ρ₁ ρ₂ : ℝ}
    (hC : 0 ≤ C) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hσ : 0 ≤ σ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hf_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |f s ω - f t ω| ≤ C * |s - t|)
    (hk₁_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₁ s t ω - k₁ u v ω| ≤ L₁ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₂_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₂ s t ω - k₂ u v ω| ≤ L₂ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hx_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, |x s ω| ≤ σ)
    (hk₁_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₁ s t ω| ≤ ρ₁)
    (hk₂_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₂ s t ω| ≤ ρ₂)
    (hx_meas : StronglyMeasurable (Function.uncurry x))
    (hxm_meas : StronglyMeasurable (Function.uncurry x_m))
    (hk₁_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k₁ p.1 p.2.1 p.2.2))
    (hdiff_int : ∀ t ∈ Ico (0 : ℝ) 1, Integrable (fun ω ↦ (x t ω - x_m t ω) ^ 2) P)
    (hM : ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∫ ω, (x t ω - x_m t ω) ^ 2 ∂P ≤ M)
    (hk₂_bi : ∀ t ∈ Ico (0 : ℝ) 1,
      BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω))
    (hk₂m_bi : ∀ t ∈ Ico (0 : ℝ) 1, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_m (s : ℝ) ω))
    (hx_sol : IsSVFIESolution hB f (fun _ _ _ ↦ 0) k₁ k₂ x)
    (hxm_sol : IsSVFIESolution hB
      (walshApproxProc (2 ^ k_idx) f) (walshApprox2DProc (2 ^ k_idx) (fun _ _ _ ↦ 0))
      (walshApprox2DProc (2 ^ k_idx) k₁) (walshApprox2DProc (2 ^ k_idx) k₂) x_m) :
    let h : ℝ := ((2 ^ k_idx : ℕ) : ℝ)⁻¹
    let R₁ : ℝ := 7 * (C ^ 2 + 2 * (Real.sqrt 2 * L₁ * σ) ^ 2 +
      2 * (Real.sqrt 2 * L₂ * σ) ^ 2) * h ^ 2
    let R_Volt : ℝ := 14 * ((ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂ * h) ^ 2)
    (∀ {j : ℕ}, j < 2 ^ k_idx → ∀ {t : ℝ},
      t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)) →
      l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤ R₁ * Real.exp (R_Volt * t)) ∧
    (∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤ R₁ * Real.exp R_Volt) ∧
    (∫ t in Ico (0 : ℝ) 1, l2Norm P (fun ω ↦ x t ω - x_m t ω) ^ 2 ≤ R₁ * Real.exp R_Volt) := by
  have hres := theorem_5_3_repaired hB hc k_idx hC le_rfl hL₁ hL₂ hσ le_rfl hρ₁ hρ₂
    hf_lip (.of_forall fun _ _ _ _ _ _ _ _ ↦ by simp) hk₁_lip hk₂_lip hx_bd
    (.of_forall fun _ _ _ _ _ ↦ by norm_num) hk₁_bd hk₂_bd
    hx_meas hxm_meas stronglyMeasurable_const hk₁_meas hdiff_int hM hk₂_bi hk₂m_bi hx_sol hxm_sol
    (by norm_num)
  simpa using hres

/-- **Joint Non-Vacuity Witness for `theorem_5_3_repaired` and `theorem_5_3_asymptotic`**:
on the genuine filtered Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi,
Filtration.natural gluedWienerProcess, gluedWienerProcess)` with `f = 4/5`, `k = 1/5`, `k₁ = 0`,
`k₂ = 0`, and non-zero solution `x = 1`, `x_m = 1` (`σ = 1`, `ρ = 1/5`, `q = 14/25 < 1`), every
hypothesis of `theorem_5_3_repaired` and `theorem_5_3_asymptotic` holds simultaneously. -/
theorem theorem_5_3_nonvacuity_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredPreBrownianReal ℱ B P)
      (f x : ℝ → Ω → ℝ) (x_seq : ℕ → ℝ → Ω → ℝ) (k k₁ k₂ : ℝ → ℝ → Ω → ℝ)
      (C L L₁ L₂ σ ρ ρ₁ ρ₂ : ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      x ≠ 0 ∧ k ≠ 0 ∧ 0 < σ ∧ 0 < ρ ∧
      0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 ≤ σ ∧ 0 ≤ ρ ∧ 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s ω - f t ω| ≤ C * |s - t|) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        |k s t ω - k u v ω| ≤ L * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        |k₁ s t ω - k₁ u v ω| ≤ L₁ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        |k₂ s t ω - k₂ u v ω| ≤ L₂ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2)) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, |x s ω| ≤ σ) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k s t ω| ≤ ρ) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₁ s t ω| ≤ ρ₁) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₂ s t ω| ≤ ρ₂) ∧
      StronglyMeasurable (Function.uncurry x) ∧
      (∀ k_idx : ℕ, StronglyMeasurable (Function.uncurry (x_seq k_idx))) ∧
      StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k p.1 p.2.1 p.2.2) ∧
      StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k₁ p.1 p.2.1 p.2.2) ∧
      (∀ k_idx : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, Integrable (fun ω ↦ (x t ω - x_seq k_idx t ω) ^ 2) P) ∧
      (∀ k_idx : ℕ, ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∫ ω, (x t ω - x_seq k_idx t ω) ^ 2 ∂P ≤ M) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω)) ∧
      (∀ k_idx : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, BrownianIntegrable ℱ P
        (fun (s : ℝ≥0) ω ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_seq k_idx (s : ℝ) ω)) ∧
      IsSVFIESolution hB f k k₁ k₂ x ∧
      (∀ k_idx : ℕ, IsSVFIESolution hB
        (walshApproxProc (2 ^ k_idx) f) (walshApprox2DProc (2 ^ k_idx) k)
        (walshApprox2DProc (2 ^ k_idx) k₁) (walshApprox2DProc (2 ^ k_idx) k₂) (x_seq k_idx)) ∧
      14 * (ρ + Real.sqrt 2 * L) ^ 2 *
        Real.exp (14 * ((ρ₁ + Real.sqrt 2 * L₁) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂) ^ 2)) < 1 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hB : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun g : ℕ → C(unitInterval, ℝ) ↦ g 0 0) h)⟩
  let f : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ ↦ 4 / 5
  let x : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ ↦ 1
  let x_seq : ℕ → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ _ ↦ 1
  let k : ℝ → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ _ ↦ 1 / 5
  let k₁ : ℝ → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ _ ↦ 0
  let k₂ : ℝ → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ _ ↦ 0
  have hconst_w : ∀ (c : ℝ) (k_idx : ℕ) (t : ℝ),
      walshApprox (2 ^ k_idx) (fun _ ↦ c) t = c := fun c k_idx t ↦ by
    have hm0 : 0 < 2 ^ k_idx := by positivity
    rw [walshApprox_def, Finset.sum_eq_single 0]
    · have h0 : walshCoeff (fun _ ↦ c) 0 = c := by
        simp [walshCoeff_def, walsh_zero]
      rw [h0, walsh_zero, mul_one]
    · intro i _ hi0
      have hw : walshCoeff (fun _ ↦ c) i = 0 := by
        rw [walshCoeff_def]
        have hcongr : (fun s ↦ c * walsh i s) = fun s ↦ c * (walsh 0 s * walsh i s) := by
          ext s; simp [walsh_zero]
        rw [hcongr, intervalIntegral.integral_const_mul, integral_walsh_mul_walsh]
        simp [Ne.symm hi0]
      rw [hw, zero_mul]
    · intro hmem; exact absurd (Finset.mem_range.mpr hm0) hmem
  have hconst_w2 : ∀ (c : ℝ) (k_idx : ℕ) (s t : ℝ),
      walshApprox2D (2 ^ k_idx) (fun _ _ ↦ c) s t = c := fun c k_idx s t ↦ by
    have hm0 : 0 < 2 ^ k_idx := by positivity
    rw [walshApprox2D_def, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · have h00 : walshCoeff2D (fun _ _ ↦ c) 0 0 = c := by
          simp [walshCoeff2D_def, walsh_zero]
        rw [h00, walsh_zero, walsh_zero, mul_one, mul_one]
      · intro j _ hj0
        have hw : walshCoeff2D (fun _ _ ↦ c) 0 j = 0 := by
          rw [walshCoeff2D_def]
          have hcongr : (fun u ↦ ∫ v in (0 : ℝ)..1, c * walsh 0 u * walsh j v) =
              fun _ ↦ c * ∫ v in (0 : ℝ)..1, walsh 0 v * walsh j v := by
            ext u
            simp only [walsh_zero, mul_one, one_mul, intervalIntegral.integral_const_mul]
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
            integral_walsh_mul_walsh]
          simp [Ne.symm hj0]
        simp [hw]
      · intro hmem; exact absurd (Finset.mem_range.mpr hm0) hmem
    · intro i _ hi0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hw : walshCoeff2D (fun _ _ ↦ c) i j = 0 := by
        rw [walshCoeff2D_def]
        have hcongr : (fun u ↦ ∫ v in (0 : ℝ)..1, c * walsh i u * walsh j v) =
            fun u ↦ (walsh 0 u * walsh i u) * (c * ∫ v in (0 : ℝ)..1, walsh j v) := by
          ext u
          simp only [walsh_zero, one_mul]
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hcongr, intervalIntegral.integral_mul_const, integral_walsh_mul_walsh]
        simp [Ne.symm hi0]
      simp [hw]
    · intro hmem; exact absurd (Finset.mem_range.mpr hm0) hmem
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hB, f, x, x_seq, k, k₁, k₂, 0, 0, 0, 0, 1, 1 / 5, 0, 0,
    hnt, continuous_gluedWienerProcess, ?_, ?_, by norm_num, by norm_num, le_rfl, le_rfl,
    le_rfl, le_rfl, zero_le_one, by norm_num, le_rfl, le_rfl,
    .of_forall fun _ _ _ _ _ ↦ by simp [f],
    .of_forall fun _ _ _ _ _ _ _ _ _ ↦ by simp [k],
    .of_forall fun _ _ _ _ _ _ _ _ _ ↦ by simp [k₁],
    .of_forall fun _ _ _ _ _ _ _ _ _ ↦ by simp [k₂],
    .of_forall fun _ _ _ ↦ by norm_num [x],
    .of_forall fun _ _ _ _ _ ↦ by norm_num [k],
    .of_forall fun _ _ _ _ _ ↦ by norm_num [k₁],
    .of_forall fun _ _ _ _ _ ↦ by norm_num [k₂],
    stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const, stronglyMeasurable_const,
    stronglyMeasurable_const,
    fun _ _ _ ↦ by
      simp only [x, x_seq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact integrable_const 0,
    fun _ ↦ ⟨0, fun _ _ ↦ by simp [x, x_seq]⟩,
    fun t _ ↦ by
      have hzero : (fun (s : ℝ≥0) ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω) = fun _ _ ↦ 0 := by
        ext; simp [k₂]
      rw [hzero]
      exact (brownianIntegrable_const_iff (ℱ := ℱ) (P := stdWienerInfinitePi)
        (ξ := fun _ ↦ (0 : ℝ))).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
    fun k_idx t _ ↦ by
      have hk₂m : (fun (s : ℝ≥0) ω ↦
          walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_seq k_idx (s : ℝ) ω) =
          fun _ _ ↦ 0 := by
        ext s ω
        simp only [walshApprox2DProc_apply, k₂, hconst_w2, zero_mul]
      rw [hk₂m]
      exact (brownianIntegrable_const_iff (ℱ := ℱ) (P := stdWienerInfinitePi)
        (ξ := fun _ ↦ (0 : ℝ))).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
    ?_, fun k_idx ↦ ?_, by norm_num⟩
  · intro h0
    have := congrFun (congrFun h0 0) 0
    norm_num [x] at this
  · intro h0
    have := congrFun (congrFun (congrFun h0 0) 0) 0
    norm_num [k] at this
  · rw [isSVFIESolution_def]
    intro t ht
    let T : ℝ≥0 := ⟨t, ht.1⟩
    have h0 := (hB.itoIntegral_zero_indist hc).ae_eq_eval T
    have hzero : (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') = 0 := by
      ext; simp [k₂]
    filter_upwards [h0] with ω hω
    have hito : hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') T ω = 0 := by
      rw [hzero, hω]; simp only [Pi.zero_apply]
    change x t ω = f t ω + (∫ s in (0 : ℝ)..1, k s t ω * x s ω) +
      (∫ s in (0 : ℝ)..t, k₁ s t ω * x s ω) +
      hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') T ω
    rw [hito]
    simp only [x, f, k, k₁]
    norm_num
  · rw [isSVFIESolution_def]
    intro t ht
    let T : ℝ≥0 := ⟨t, ht.1⟩
    have h0 := (hB.itoIntegral_zero_indist hc).ae_eq_eval T
    have hzero : (fun (s : ℝ≥0) ω' ↦
        walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' * x_seq k_idx (s : ℝ) ω') = 0 := by
      ext s ω'; simp [walshApprox2DProc_apply, k₂, hconst_w2]
    filter_upwards [h0] with ω hω
    have hito : hB.itoIntegral
        (fun (s : ℝ≥0) ω' ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' *
          x_seq k_idx (s : ℝ) ω') T ω = 0 := by
      rw [hzero, hω]; simp only [Pi.zero_apply]
    change x_seq k_idx t ω = walshApproxProc (2 ^ k_idx) f t ω +
      (∫ s in (0 : ℝ)..1, walshApprox2DProc (2 ^ k_idx) k s t ω * x_seq k_idx s ω) +
      (∫ s in (0 : ℝ)..t, walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_seq k_idx s ω) +
      hB.itoIntegral
        (fun (s : ℝ≥0) ω' ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' *
          x_seq k_idx (s : ℝ) ω') T ω
    rw [hito]
    simp only [walshApproxProc_apply, walshApprox2DProc_apply, x_seq, f, k, k₁,
      hconst_w, hconst_w2]
    norm_num

end Papers.arxiv_2305_16678

end
