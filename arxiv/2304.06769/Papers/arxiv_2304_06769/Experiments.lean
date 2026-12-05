module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "A Multi-Battery Model for the Aggregate Flexibility of Heterogeneous Electric
   Vehicles", arXiv:2304.06769 (v1), https://arxiv.org/abs/2304.06769. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06769.ExactRecovery

/-!
# Simulated EV Charging Requirements, Peak Load Minimization, and Intended-Domain Witnesses

This module formalizes Section V (Experiments) of `arXiv:2304.06769v1`
and provides a concrete heterogeneous intended-domain non-vacuity witness:

1. **Section V-A (Simulating EV Charging Requirements)**:
   - Workplace EV charging power limits $\overline{u}_i(t) = R_i \cdot \mathds{1}\{t \in \{a_i,
     \dots, d_i\}\}$ and $\underline{u}_i(t) = 0$ (`evPowerUpper`, `evPowerLower`,
     Eqs.–).
   - Cumulative energy limits
     $\overline{x}_i(t) = \min(E_i, \delta R_i (t - a_i)) \cdot \mathds{1}\{t \ge a_i\}$ and
     $\underline{x}_i(t) = \max(0, E_i - \delta R_i (d_i - t)) \cdot \mathds{1}\{t \in \{a_i,
     \dots, d_i\}\} + E_i \cdot \mathds{1}\{t > d_i\}$
     (`evEnergyUpper`, `evEnergyLower`, Eqs.–).
   - Virtual-battery right-hand side `evChargingRhs` and flexibility set
     `evChargingFlexibilitySet`.
   - Admissible parameter regime from Table I (`\label{tab:data_gen}`: $\delta > 0$,
     $a_i \le d_i$, $R_i \ge 0$, $0 \le E_i \le \delta R_i (d_i - a_i)$), explicit constant-rate
     charging profile `evFlatChargingProfile`, and proof that `evChargingFlexibilitySet` is always
     nonempty under Table I parameter bounds (`evFlatChargingProfile_mem_evChargingFlexibilitySet`,
     `evChargingFlexibilitySet_nonempty`) and delivers exact total energy $E_i$ by the deadline.
2. **Section V-B (Peak Load Minimization)**:
   - Aggregate peak-shaving optimal value $J^* := \min\{\|u\|_\infty \mid u \in \mathbb{U}\}$ and
     multi-battery optimal value $J(K) := \min\{\|u\|_\infty \mid u \in \mathbb{B}(K)\}$
     (`optimalPeakLoad`), attainment of the minimum on nonempty compact flexibility sets
     (`exists_mem_norm_eq_optimalPeakLoad`), and suboptimality gap
     $\mathrm{gap}(K) = 100 \times (J(K) - J^*) / J^*$ (`peakLoadSuboptimalityGap`).
   - Inner-approximation monotonicity $J^* \le J(K)$ (`optimalPeakLoad_le_of_subset`),
     nonnegativity $\mathrm{gap}(K) \ge 0$ (`peakLoadSuboptimalityGap_nonneg`), and zero gap under
     exact multi-battery recovery (`peakLoadSuboptimalityGap_eq_zero_of_eq`).
3. **Intended-Domain Joint Non-Vacuity Witness**:
   - Concrete heterogeneous three-EV, two-cluster workplace charging population ($N = 3$, $K = 2$,
     $T = 3$, $\delta = 2/3$ hr from Table I `\label{tab:data_gen}`, non-singleton cluster
     $\mathcal{C}_0 = \{0, 1\}$, singleton cluster $\mathcal{C}_1 = \{2\}$, heterogeneous arrival
     times, charging rates, and energy demands), verifying that all hypotheses of Proposition 2,
     Theorem 4, Theorem 5, Eq. (24), Section IV-C disaggregation, and Section V peak load
     minimization (`0 < 19/2 ≤ optimalPeakLoad`) hold jointly
     (`exists_intendedDomain_multiBattery_witness`).

## Main declarations

- `Papers.arxiv_2304_06769.evPowerUpper`, `Papers.arxiv_2304_06769.evPowerLower`,
  `Papers.arxiv_2304_06769.evEnergyUpper`, `Papers.arxiv_2304_06769.evEnergyLower`,
  `Papers.arxiv_2304_06769.evChargingRhs`,
  `Papers.arxiv_2304_06769.evChargingFlexibilitySet`,
  `Papers.arxiv_2304_06769.evFlatChargingProfile`,
  `Papers.arxiv_2304_06769.evFlatChargingProfile_mem_evChargingFlexibilitySet`,
  `Papers.arxiv_2304_06769.evChargingFlexibilitySet_nonempty`
- `Papers.arxiv_2304_06769.optimalPeakLoad`,
  `Papers.arxiv_2304_06769.exists_mem_norm_eq_optimalPeakLoad`,
  `Papers.arxiv_2304_06769.peakLoadSuboptimalityGap`,
  `Papers.arxiv_2304_06769.optimalPeakLoad_le_of_subset`,
  `Papers.arxiv_2304_06769.peakLoadSuboptimalityGap_nonneg`,
  `Papers.arxiv_2304_06769.peakLoadSuboptimalityGap_eq_zero_of_eq`
- `Papers.arxiv_2304_06769.exists_intendedDomain_multiBattery_witness`

## Source correspondence

- `Experiments.tex`: Section V,
  Section V-A (Eqs. `\label{eq:u_upper}`–`\label{eq:x_lower}`, Table I `\label{tab:data_gen}`),
  and Section V-B (Peak Load Minimization, lines 51–98, Figures `\label{fig:disagg}` and
  `\label{fig:optval}`).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2304_06769

/-! ### 1. Section V-A: Simulating EV Charging Requirements -/

section SimulatedCharging

/-- Upper power limit $\overline{u}_i(t) = R_i \cdot \mathds{1}\{t \in \{a_i, \dots, d_i\}\}$
for $t = 0, \dots, T-1$ (Eq. (27)). -/
noncomputable def evPowerUpper {T : ℕ} (a d : Fin T) (R : ℝ) (t : Fin T) : ℝ :=
  R * Set.indicator (Set.Icc a d) (fun _ ↦ (1 : ℝ)) t

/-- Lower power limit $\underline{u}_i(t) = 0$ for $t = 0, \dots, T-1$
(Eq. (28)). -/
def evPowerLower {T : ℕ} (_t : Fin T) : ℝ :=
  0

/-- Upper cumulative energy limit
$\overline{x}_i(t) = \min(E_i, \delta R_i (t - a_i)) \cdot \mathds{1}\{t \ge a_i\}$
for $t = k + 1 \in \{1, \dots, T\}$ (Eq. (29)). -/
noncomputable def evEnergyUpper {T : ℕ} (δ : ℝ) (a : Fin T) (R E : ℝ) (k : Fin T) : ℝ :=
  let t : ℕ := k.val + 1
  min E (δ * R * ((t : ℝ) - (a.val : ℝ))) *
    Set.indicator (Set.Ici a.val) (fun _ ↦ (1 : ℝ)) t

/-- Lower cumulative energy limit
$\underline{x}_i(t) = \max(0, E_i - \delta R_i (d_i - t)) \cdot \mathds{1}\{t \in \{a_i, \dots,
d_i\}\} + E_i \cdot \mathds{1}\{t > d_i\}$
for $t = k + 1 \in \{1, \dots, T\}$ (Eq. (30)). -/
noncomputable def evEnergyLower {T : ℕ} (δ : ℝ) (a d : Fin T) (R E : ℝ) (k : Fin T) : ℝ :=
  let t : ℕ := k.val + 1
  max 0 (E - δ * R * ((d.val : ℝ) - (t : ℝ))) *
      Set.indicator (Set.Icc a.val d.val) (fun _ ↦ (1 : ℝ)) t +
    E * Set.indicator (Set.Ioi d.val) (fun _ ↦ (1 : ℝ)) t

/-- Virtual-battery right-hand side vector
$h_i = (\overline{x}_i, -\underline{x}_i, \overline{u}_i, -\underline{u}_i) \in \mathbb{R}^{4T}$
encoding the workplace EV charging requirements of Eqs. (27)–(30). -/
noncomputable def evChargingRhs {T : ℕ} (δ : ℝ) (a d : Fin T) (R E : ℝ) :
    Fin 4 × Fin T → ℝ :=
  batteryRhs (evEnergyUpper δ a R E) (evEnergyLower δ a d R E)
    (evPowerUpper a d R) evPowerLower

/-- Individual EV flexibility set $\mathbb{U}_i = \{u \in \mathbb{R}^T \mid H u \le h_i\}$
for workplace EV charging requirements Eqs. (27)–(30). -/
noncomputable def evChargingFlexibilitySet {T : ℕ} (δ : ℝ) (a d : Fin T) (R E : ℝ) :
    Set (Fin T → ℝ) :=
  flexibilityPolytope δ (evChargingRhs δ a d R E)

lemma evPowerUpper_def {T : ℕ} (a d : Fin T) (R : ℝ) (t : Fin T) :
    evPowerUpper a d R t = R * Set.indicator (Set.Icc a d) (fun _ ↦ (1 : ℝ)) t := by
  rfl

@[simp, grind =]
lemma evPowerLower_apply {T : ℕ} (t : Fin T) :
    evPowerLower t = 0 := by
  rfl

lemma evEnergyUpper_def {T : ℕ} (δ : ℝ) (a : Fin T) (R E : ℝ) (k : Fin T) :
    evEnergyUpper δ a R E k =
      min E (δ * R * (((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ))) *
        Set.indicator (Set.Ici a.val) (fun _ ↦ (1 : ℝ)) (k.val + 1) := by
  rfl

lemma evEnergyLower_def {T : ℕ} (δ : ℝ) (a d : Fin T) (R E : ℝ) (k : Fin T) :
    evEnergyLower δ a d R E k =
      max 0 (E - δ * R * ((d.val : ℝ) - ((k.val + 1 : ℕ) : ℝ))) *
          Set.indicator (Set.Icc a.val d.val) (fun _ ↦ (1 : ℝ)) (k.val + 1) +
        E * Set.indicator (Set.Ioi d.val) (fun _ ↦ (1 : ℝ)) (k.val + 1) := by
  rfl

lemma evChargingRhs_def {T : ℕ} (δ : ℝ) (a d : Fin T) (R E : ℝ) :
    evChargingRhs δ a d R E =
      batteryRhs (evEnergyUpper δ a R E) (evEnergyLower δ a d R E)
        (evPowerUpper a d R) evPowerLower := by
  rfl

lemma evChargingFlexibilitySet_def {T : ℕ} (δ : ℝ) (a d : Fin T) (R E : ℝ) :
    evChargingFlexibilitySet δ a d R E =
      flexibilityPolytope δ (evChargingRhs δ a d R E) := by
  rfl

/-- Constant-rate charging profile over the active window $\{a_i, \dots, d_i - 1\}$:
$u(s) = \frac{E_i}{\delta (d_i - a_i)}$ for $a_i \le s < d_i$ and $0$ otherwise. -/
noncomputable def evFlatChargingProfile {T : ℕ} (δ : ℝ) (a d : Fin T) (E : ℝ) :
    Fin T → ℝ :=
  fun s ↦
    if a.val ≤ s.val ∧ s.val < d.val then
      E / (δ * ((d.val : ℝ) - (a.val : ℝ)))
    else 0

lemma evFlatChargingProfile_def {T : ℕ} (δ : ℝ) (a d : Fin T) (E : ℝ) (s : Fin T) :
    evFlatChargingProfile δ a d E s =
      if a.val ≤ s.val ∧ s.val < d.val then
        E / (δ * ((d.val : ℝ) - (a.val : ℝ)))
      else 0 := by
  rfl

/-- Count of indices `s : Fin T` satisfying `s ≤ k`, `a.val ≤ s.val`, and `s.val < d.val`. -/
private lemma card_active_periods_eq {T : ℕ} (a d k : Fin T) (had : a ≤ d) :
    ((Finset.univ.filter (fun s : Fin T ↦
      s ≤ k ∧ (a.val ≤ s.val ∧ s.val < d.val))).card : ℝ) =
      if k.val + 1 ≤ a.val then 0
      else if k.val + 1 ≤ d.val then ((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ)
      else (d.val : ℝ) - (a.val : ℝ) := by
  have had_val : a.val ≤ d.val := Fin.le_def.mp had
  let S : Finset (Fin T) :=
    Finset.univ.filter (fun s : Fin T ↦ s ≤ k ∧ (a.val ≤ s.val ∧ s.val < d.val))
  have hbij : S.card = (Finset.Ico a.val (min (k.val + 1) d.val)).card := by
    refine Finset.card_bij (fun (s : Fin T) _ ↦ s.val) ?_ ?_ ?_
    · intro s hs
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Finset.mem_Ico, lt_min_iff] at hs ⊢
      omega
    · intro s₁ _ s₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ico, lt_min_iff] at hm
      have hmT : m < T := by omega
      refine ⟨⟨m, hmT⟩, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
  rw [hbij, Nat.card_Ico]
  split_ifs with h1 h2
  · have hsub : min (k.val + 1) d.val - a.val = 0 := by omega
    simp [hsub]
  · have hmin : min (k.val + 1) d.val = k.val + 1 := Nat.min_eq_left h2
    have hle : a.val ≤ k.val + 1 := by omega
    rw [hmin, Nat.cast_sub hle]
  · have hmin : min (k.val + 1) d.val = d.val := Nat.min_eq_right (by omega)
    rw [hmin, Nat.cast_sub had_val]

/-- Cumulative energy of `evFlatChargingProfile δ a d E` at time step `k : Fin T`
($t = k.val + 1 \in \{1, \dots, T\}$) when $\delta \ne 0$ and $a < d$. -/
theorem cumulEnergyMatrix_mulVec_evFlatChargingProfile {T : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    {a d : Fin T} (had : a < d) (E : ℝ) (k : Fin T) :
    (cumulEnergyMatrix T δ *ᵥ evFlatChargingProfile δ a d E) k =
      if k.val + 1 ≤ a.val then 0
      else if k.val + 1 ≤ d.val then
        E * (((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ)) / ((d.val : ℝ) - (a.val : ℝ))
      else E := by
  have had_lt : (a.val : ℝ) < (d.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp had)
  have hda_ne : (d.val : ℝ) - (a.val : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt had_lt)
  simp only [mulVec, dotProduct, cumulEnergyMatrix_apply, evFlatChargingProfile_def]
  have hterm : ∀ s : Fin T,
      (if s ≤ k then δ else 0) *
        (if a.val ≤ s.val ∧ s.val < d.val then E / (δ * ((d.val : ℝ) - (a.val : ℝ))) else 0) =
      if s ≤ k ∧ (a.val ≤ s.val ∧ s.val < d.val) then
        E / ((d.val : ℝ) - (a.val : ℝ))
      else 0 := by
    intro s
    by_cases h1 : s ≤ k <;> by_cases h2 : a.val ≤ s.val ∧ s.val < d.val <;>
      simp only [h1, h2, ↓reduceIte, true_and, false_and, mul_zero, zero_mul]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hδ]
  simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    card_active_periods_eq a d k (le_of_lt had)]
  split_ifs with h1 h2
  · ring
  · ring
  · simp [mul_div_cancel₀ E hda_ne]

/-- **Feasibility of `evFlatChargingProfile` under Table I parameter bounds
(`Experiments.tex`, Section V-A and Table I `\label{tab:data_gen}`).**
Whenever $\delta > 0$, $a_i \le d_i$, $R_i \ge 0$, and $0 \le E_i \le \delta R_i (d_i - a_i)$,
the constant-rate charging profile `evFlatChargingProfile δ a d E` belongs to the EV flexibility
set `evChargingFlexibilitySet δ a d R E`. -/
theorem evFlatChargingProfile_mem_evChargingFlexibilitySet {T : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {a d : Fin T} (had : a ≤ d) {R E : ℝ} (hR : 0 ≤ R) (hE_nonneg : 0 ≤ E)
    (hE_le : E ≤ δ * R * ((d.val : ℝ) - (a.val : ℝ))) :
    evFlatChargingProfile δ a d E ∈ evChargingFlexibilitySet δ a d R E := by
  rw [evChargingFlexibilitySet_def, evChargingRhs_def, mem_flexibilityPolytope_batteryRhs_iff]
  rcases eq_or_lt_of_le had with rfl | had_lt
  · have hE0 : E = 0 := by
      have : E ≤ 0 := by simpa using hE_le
      linarith
    have hu0 : evFlatChargingProfile δ a a E = 0 := by
      ext s
      simp [evFlatChargingProfile_def, hE0]
    rw [hu0, mulVec_zero]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ le_rfl, fun s ↦ ?_⟩
    · simp only [Pi.zero_apply, evEnergyLower_def, hE0, zero_sub, zero_mul, add_zero]
      by_cases hk : k.val + 1 ∈ Set.Icc a.val a.val
      · rw [Set.indicator_of_mem hk, mul_one]
        rw [Set.mem_Icc] at hk
        have hka : k.val + 1 = a.val := by omega
        simp [hka]
      · rw [Set.indicator_of_notMem hk, mul_zero]
    · simp only [Pi.zero_apply, evEnergyUpper_def, hE0]
      by_cases hk : k.val + 1 ∈ Set.Ici a.val
      · rw [Set.indicator_of_mem hk, mul_one]
        rw [Set.mem_Ici] at hk
        have hta : 0 ≤ ((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr hk)
        exact le_min le_rfl (by positivity)
      · rw [Set.indicator_of_notMem hk, mul_zero]
    · simp only [Pi.zero_apply, evPowerUpper_def]
      exact mul_nonneg hR (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  · have had_real : 0 < (d.val : ℝ) - (a.val : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp had_lt))
    have hdenom : 0 < δ * ((d.val : ℝ) - (a.val : ℝ)) := mul_pos hδ had_real
    have hrate_le : E / (δ * ((d.val : ℝ) - (a.val : ℝ))) ≤ R := by
      rw [div_le_iff₀ hdenom]
      linarith
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [cumulEnergyMatrix_mulVec_evFlatChargingProfile (ne_of_gt hδ) had_lt E k,
        evEnergyLower_def]
      split_ifs with h1 h2
      · rcases eq_or_lt_of_le h1 with h_eq | h_lt
        · have hmem : k.val + 1 ∈ Set.Icc a.val d.val := by
            rw [Set.mem_Icc]
            have : a.val < d.val := Fin.lt_def.mp had_lt
            omega
          have hnot : k.val + 1 ∉ Set.Ioi d.val := by
            rw [Set.mem_Ioi]
            have : a.val < d.val := Fin.lt_def.mp had_lt
            omega
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, mul_one, mul_zero, add_zero,
            max_le_iff]
          refine ⟨le_rfl, ?_⟩
          have hcast : ((k.val + 1 : ℕ) : ℝ) = (a.val : ℝ) := by exact_mod_cast h_eq
          rw [hcast]
          linarith
        · have hnot1 : k.val + 1 ∉ Set.Icc a.val d.val := by
            rw [Set.mem_Icc]
            omega
          have hnot2 : k.val + 1 ∉ Set.Ioi d.val := by
            rw [Set.mem_Ioi]
            have : a.val < d.val := Fin.lt_def.mp had_lt
            omega
          simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      · have hmem : k.val + 1 ∈ Set.Icc a.val d.val := by
          rw [Set.mem_Icc]
          omega
        have hnot : k.val + 1 ∉ Set.Ioi d.val := by
          rw [Set.mem_Ioi]
          omega
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, mul_one, mul_zero, add_zero,
          max_le_iff]
        have hta : 0 ≤ ((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
        have hdt : 0 ≤ (d.val : ℝ) - ((k.val + 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr h2)
        refine ⟨by positivity, ?_⟩
        have hident :
            E * (((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ)) / ((d.val : ℝ) - (a.val : ℝ)) =
              E - E / ((d.val : ℝ) - (a.val : ℝ)) * ((d.val : ℝ) - ((k.val + 1 : ℕ) : ℝ)) := by
          have hne : (d.val : ℝ) - (a.val : ℝ) ≠ 0 := ne_of_gt had_real
          field_simp [hne]
          ring
        rw [hident]
        have hEr : E / ((d.val : ℝ) - (a.val : ℝ)) ≤ δ * R :=
          (div_le_iff₀ had_real).mpr (by linarith)
        nlinarith
      · have hnot : k.val + 1 ∉ Set.Icc a.val d.val := by
          rw [Set.mem_Icc]
          omega
        have hmem : k.val + 1 ∈ Set.Ioi d.val := by
          rw [Set.mem_Ioi]
          omega
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
    · rw [cumulEnergyMatrix_mulVec_evFlatChargingProfile (ne_of_gt hδ) had_lt E k,
        evEnergyUpper_def]
      split_ifs with h1 h2
      · rcases eq_or_lt_of_le h1 with h_eq | h_lt
        · have hmem : k.val + 1 ∈ Set.Ici a.val := by
            rw [Set.mem_Ici]
            omega
          have hcast : ((k.val + 1 : ℕ) : ℝ) = (a.val : ℝ) := by exact_mod_cast h_eq
          rw [Set.indicator_of_mem hmem, mul_one, hcast, sub_self, mul_zero,
            min_eq_right hE_nonneg]
        · have hnot : k.val + 1 ∉ Set.Ici a.val := by
            rw [Set.mem_Ici]
            omega
          simp [Set.indicator_of_notMem hnot]
      · have hmem : k.val + 1 ∈ Set.Ici a.val := by
          rw [Set.mem_Ici]
          omega
        rw [Set.indicator_of_mem hmem, mul_one, le_min_iff]
        have hta : 0 ≤ ((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
        have htd : ((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ) ≤ (d.val : ℝ) - (a.val : ℝ) :=
          sub_le_sub_right (Nat.cast_le.mpr h2) _
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ had_real]
          nlinarith
        · rw [div_le_iff₀ had_real]
          nlinarith
      · have hmem : k.val + 1 ∈ Set.Ici a.val := by
          rw [Set.mem_Ici]
          have : a.val < d.val := Fin.lt_def.mp had_lt
          omega
        rw [Set.indicator_of_mem hmem, mul_one, le_min_iff]
        have htd : (d.val : ℝ) - (a.val : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) - (a.val : ℝ) :=
          sub_le_sub_right (Nat.cast_le.mpr (by omega)) _
        refine ⟨le_rfl, ?_⟩
        nlinarith [mul_nonneg (le_of_lt hδ) hR]
    · simp only [evPowerLower_apply, evFlatChargingProfile_def]
      split_ifs
      · positivity
      · exact le_rfl
    · simp only [evFlatChargingProfile_def, evPowerUpper_def]
      split_ifs with hs
      · have hmem : s ∈ Set.Icc a d := by
          rw [Set.mem_Icc, Fin.le_def, Fin.le_def]
          omega
        rw [Set.indicator_of_mem hmem, mul_one]
        exact hrate_le
      · exact mul_nonneg hR (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- **Nonemptiness of simulated EV flexibility sets (`Experiments.tex`, Section V-A and Table I).**
For any parameters satisfying the Table I admissibility bounds ($\delta > 0$, $a_i \le d_i$,
$R_i \ge 0$, and $0 \le E_i \le \delta R_i (d_i - a_i)$), the EV flexibility set
`evChargingFlexibilitySet δ a d R E` is nonempty. -/
theorem evChargingFlexibilitySet_nonempty {T : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {a d : Fin T} (had : a ≤ d) {R E : ℝ} (hR : 0 ≤ R) (hE_nonneg : 0 ≤ E)
    (hE_le : E ≤ δ * R * ((d.val : ℝ) - (a.val : ℝ))) :
    (evChargingFlexibilitySet δ a d R E).Nonempty :=
  ⟨evFlatChargingProfile δ a d E,
    evFlatChargingProfile_mem_evChargingFlexibilitySet hδ had hR hE_nonneg hE_le⟩

/-- **Deadline energy completion property (`Experiments.tex`, line 27).**
Every admissible charging profile $u \in \mathrm{evChargingFlexibilitySet}\ \delta\ a\ d\ R\ E$
with $a \le d$ delivers the exact desired total energy $(L u)_k = E$ at every time step
$t = k + 1 > d$. -/
theorem cumulEnergy_eq_desired_of_mem_evChargingFlexibilitySet {T : ℕ} {δ : ℝ}
    {a d : Fin T} (had : a ≤ d) {R E : ℝ}
    {u : Fin T → ℝ} (hu : u ∈ evChargingFlexibilitySet δ a d R E)
    {k : Fin T} (hk : d.val < k.val + 1) :
    (cumulEnergyMatrix T δ *ᵥ u) k = E := by
  rw [evChargingFlexibilitySet_def, evChargingRhs_def,
    mem_flexibilityPolytope_batteryRhs_iff] at hu
  have hlow := hu.1 k
  have hhigh := hu.2.1 k
  rw [evEnergyLower_def] at hlow
  rw [evEnergyUpper_def] at hhigh
  have hnot_Icc : k.val + 1 ∉ Set.Icc a.val d.val := by
    rw [Set.mem_Icc]
    omega
  have hmem_Ioi : k.val + 1 ∈ Set.Ioi d.val := hk
  rw [Set.indicator_of_notMem hnot_Icc, Set.indicator_of_mem hmem_Ioi, mul_zero, zero_add,
    mul_one] at hlow
  have had_val : a.val ≤ d.val := Fin.le_def.mp had
  have hmem_Ici : k.val + 1 ∈ Set.Ici a.val := by
    rw [Set.mem_Ici]
    omega
  rw [Set.indicator_of_mem hmem_Ici, mul_one] at hhigh
  have hle_E : (cumulEnergyMatrix T δ *ᵥ u) k ≤ E := le_trans hhigh (min_le_left _ _)
  linarith

end SimulatedCharging

/-! ### 2. Section V-B: Peak Load Minimization -/

section PeakLoadMinimization

/-- Optimal value $J^* := \min\{\|u\|_\infty \mid u \in \mathcal{S}\}$ of the aggregate peak load
minimization problem over a flexibility set $\mathcal{S} \subseteq \mathbb{R}^T$
(`Experiments.tex`, lines 66–81), where the ambient norm `‖u‖` on `Fin T → ℝ` is the
$\ell_\infty$ peak norm $\|u\|_\infty = \max_{t \in \mathcal{T}} |u(t)|$. -/
noncomputable def optimalPeakLoad {T : ℕ} (S : Set (Fin T → ℝ)) : ℝ :=
  sInf (norm '' S)

/-- Suboptimality gap (in percent) incurred by solving the peak load minimization problem over a
multi-battery inner approximation $\mathbb{B}(K)$ relative to the aggregate flexibility set
$\mathbb{U}$ (`Experiments.tex`, line 79):
$$\mathrm{gap}(K) = 100 \times \left(\frac{J(K) - J^*}{J^*}\right).$$ -/
noncomputable def peakLoadSuboptimalityGap {T : ℕ}
    (U BK : Set (Fin T → ℝ)) : ℝ :=
  100 * ((optimalPeakLoad BK - optimalPeakLoad U) / optimalPeakLoad U)

lemma optimalPeakLoad_def {T : ℕ} (S : Set (Fin T → ℝ)) :
    optimalPeakLoad S = sInf (norm '' S) := by
  rfl

lemma peakLoadSuboptimalityGap_def {T : ℕ} (U BK : Set (Fin T → ℝ)) :
    peakLoadSuboptimalityGap U BK =
      100 * ((optimalPeakLoad BK - optimalPeakLoad U) / optimalPeakLoad U) := by
  rfl

/-- Nonnegativity of the optimal peak load $J^* \ge 0$. -/
theorem optimalPeakLoad_nonneg {T : ℕ} (S : Set (Fin T → ℝ)) :
    0 ≤ optimalPeakLoad S :=
  Real.sInf_nonneg fun _ ⟨u, _, hu⟩ ↦ hu ▸ norm_nonneg u

/-- For any feasible charging profile $u \in \mathcal{S}$, the optimal peak load satisfies
$\mathrm{optimalPeakLoad}(\mathcal{S}) \le \|u\|_\infty$. -/
theorem optimalPeakLoad_le_norm {T : ℕ} {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∈ S) :
    optimalPeakLoad S ≤ ‖u‖ :=
  csInf_le ⟨0, fun _ ⟨v, _, hv⟩ ↦ hv ▸ norm_nonneg v⟩ ⟨u, hu, rfl⟩

/-- On any nonempty compact flexibility set $\mathcal{S} \subseteq \mathbb{R}^T$ (such as
$\mathbb{U}$ or $\mathbb{B}(K)$), the minimum peak load $\mathrm{optimalPeakLoad}(\mathcal{S})$ is
attained at some optimal profile $u^* \in \mathcal{S}$. -/
theorem exists_mem_norm_eq_optimalPeakLoad {T : ℕ} {S : Set (Fin T → ℝ)}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    ∃ uStar ∈ S, ‖uStar‖ = optimalPeakLoad S ∧ ∀ u ∈ S, ‖uStar‖ ≤ ‖u‖ := by
  obtain ⟨uStar, huStar, hmin⟩ :=
    hS_comp.exists_isMinOn hS_ne continuous_norm.continuousOn
  refine ⟨uStar, huStar, le_antisymm ?_ (optimalPeakLoad_le_norm huStar),
    fun u hu ↦ hmin hu⟩
  exact le_csInf (hS_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu)

/-- **Inner-approximation monotonicity of peak load (`Experiments.tex`, Section V-B).**
For any nonempty inner approximation $\mathbb{B}(K) \subseteq \mathbb{U}$, the optimal peak loads
satisfy $J^* \le J(K)$. -/
theorem optimalPeakLoad_le_of_subset {T : ℕ} {U BK : Set (Fin T → ℝ)}
    (hBK_ne : BK.Nonempty) (hsub : BK ⊆ U) :
    optimalPeakLoad U ≤ optimalPeakLoad BK :=
  csInf_le_csInf ⟨0, fun _ ⟨v, _, hv⟩ ↦ hv ▸ norm_nonneg v⟩ (hBK_ne.image _)
    (Set.image_mono hsub)

/-- **Nonnegativity of the peak load suboptimality gap (`Experiments.tex`, line 79).**
For any nonempty inner approximation $\mathbb{B}(K) \subseteq \mathbb{U}$ with $J^* > 0$,
$\mathrm{gap}(K) \ge 0$. -/
theorem peakLoadSuboptimalityGap_nonneg {T : ℕ} {U BK : Set (Fin T → ℝ)}
    (hBK_ne : BK.Nonempty) (hsub : BK ⊆ U) (hJ_pos : 0 < optimalPeakLoad U) :
    0 ≤ peakLoadSuboptimalityGap U BK := by
  rw [peakLoadSuboptimalityGap_def]
  have hle : optimalPeakLoad U ≤ optimalPeakLoad BK :=
    optimalPeakLoad_le_of_subset hBK_ne hsub
  have hdiff : 0 ≤ optimalPeakLoad BK - optimalPeakLoad U := sub_nonneg.mpr hle
  positivity

/-- When $\mathbb{B}(K) = \mathbb{U}$ (as in the homothetic case of Section IV-B, line 112), the
suboptimality gap vanishes: $\mathrm{gap}(K) = 0$. -/
@[simp]
theorem peakLoadSuboptimalityGap_eq_zero_of_eq {T : ℕ} {U BK : Set (Fin T → ℝ)}
    (h : BK = U) :
    peakLoadSuboptimalityGap U BK = 0 := by
  simp [peakLoadSuboptimalityGap_def, h]

end PeakLoadMinimization

/-! ### 3. Heterogeneous Intended-Domain Joint Non-Vacuity Witness -/

section IntendedDomainWitness

/-- **Joint intended-domain non-vacuity theorem.**
There exists a concrete heterogeneous three-EV, two-cluster workplace charging population
($N = 3$, $K = 2$, $T = 3$, period length $\delta = 2/3$ hr from Table I `\label{tab:data_gen}`)
with $\mathcal{C}_0 = \{0, 1\}$, $\mathcal{C}_1 = \{2\}$, heterogeneous arrival times
$a = (0, 0, 1)$, positive heterogeneous charging rates $R = (9, 12, 10)$, and positive
heterogeneous energy demands $E = (6, 8, 5)$ such that:
1. All three individual EV flexibility sets $\mathbb{U}_i$ satisfy Table I parameter bounds and
   are nonempty, compact, and convex.
2. Both cluster centroid base sets $\mathbb{B}_k$ are nonempty and satisfy Eq. (11).
3. The tuple $(\gamma, \Gamma, \mu, \sigma, \Lambda)$ is feasible for Eq. (24)
   (`IsConvexProgramFeasible`), satisfies all hypotheses of Proposition 2, Theorem 4, and
   Theorem 5 simultaneously, and achieves exact multi-battery recovery
   $\mathbb{B} = \mathbb{U}$ with Hausdorff upper bound $0$.
4. The optimal aggregate peak load is strictly positive ($0 < 19/2 \le J^*$), the optimal peak
   profile $u^* \in \mathbb{B}$ is attained and disaggregates via Eq. (26) into individually
   feasible EV profiles $u_i \in \mathbb{U}_i$ summing to $u^*$, and $0 \le \mathrm{gap}(K) = 0$. -/
theorem exists_intendedDomain_multiBattery_witness :
    ∃ (δ : ℝ) (a d : Fin 3 → Fin 3) (R E : Fin 3 → ℝ)
      (C : Fin 2 → Finset (Fin 3))
      (γ : Fin 3 → Fin 3 → ℝ) (Γ : Fin 2 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (μVec : Fin 2 → Fin 3 → ℝ) (σ : Fin 2 → ℝ)
      (Λ : Fin 2 → Fin 3 → Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ),
      δ = 2 / 3 ∧
      (∀ k : Fin 2, (C k).Nonempty) ∧
      (Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) ∧
      Finset.univ.biUnion C = Finset.univ ∧
      (∃ i j : Fin 3, a i ≠ a j) ∧
      (∃ i j : Fin 3, R i ≠ R j) ∧
      (∃ i j : Fin 3, E i ≠ E j) ∧
      (∀ i : Fin 3, a i < d i ∧ 0 < R i ∧ 0 < E i ∧
        E i ≤ δ * R i * (((d i).val : ℝ) - ((a i).val : ℝ))) ∧
      (let h := fun i : Fin 3 ↦ evChargingRhs δ (a i) (d i) (R i) (E i)
       let b := fun k : Fin 2 ↦ clusterCentroidRhs (C k) h
       (∀ i : Fin 3, (flexibilityPolytope δ (h i)).Nonempty) ∧
       (∀ k : Fin 2, (flexibilityPolytope δ (b k)).Nonempty) ∧
       IsConvexProgramFeasible δ h b γ Γ μVec σ Λ ∧
       IsFeasibleMultiBattery δ h b (∑ k : Fin 2, μVec k) σ ∧
       Metric.hausdorffDist (multiBatterySet δ b (∑ k : Fin 2, μVec k) σ)
         (aggregateFlexibilitySet δ h) = 0 ∧
       0 < optimalPeakLoad (aggregateFlexibilitySet δ h) ∧
       19 / 2 ≤ optimalPeakLoad (aggregateFlexibilitySet δ h) ∧
       0 ≤ peakLoadSuboptimalityGap (aggregateFlexibilitySet δ h)
         (multiBatterySet δ b (∑ k : Fin 2, μVec k) σ) ∧
       peakLoadSuboptimalityGap (aggregateFlexibilitySet δ h)
         (multiBatterySet δ b (∑ k : Fin 2, μVec k) σ) = 0 ∧
       ∃ uStar ∈ multiBatterySet δ b (∑ k : Fin 2, μVec k) σ,
         ‖uStar‖ = optimalPeakLoad (multiBatterySet δ b (∑ k : Fin 2, μVec k) σ) ∧
         ∃ uTilde : Fin 2 → Fin 3 → ℝ,
           (∀ k : Fin 2, uTilde k ∈ flexibilityPolytope δ (b k)) ∧
           (∀ i : Fin 3, disaggregateProfile (γ i) (fun k ↦ Γ k i) uTilde ∈
             flexibilityPolytope δ (h i)) ∧
           (∑ i : Fin 3, disaggregateProfile (γ i) (fun k ↦ Γ k i) uTilde) = uStar) := by
  classical
  let δ : ℝ := 2 / 3
  let a : Fin 3 → Fin 3 := ![0, 0, 1]
  let d : Fin 3 → Fin 3 := ![2, 2, 2]
  let R : Fin 3 → ℝ := ![9, 12, 10]
  let E : Fin 3 → ℝ := ![6, 8, 5]
  let C : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0, 1} else {2}
  let h : Fin 3 → Fin 4 × Fin 3 → ℝ :=
    fun i ↦ evChargingRhs δ (a i) (d i) (R i) (E i)
  let b : Fin 2 → Fin 4 × Fin 3 → ℝ :=
    fun k ↦ clusterCentroidRhs (C k) h
  let γ : Fin 3 → Fin 3 → ℝ := 0
  let β : Fin 3 → ℝ := ![6 / 7, 8 / 7, 1]
  let μVec : Fin 2 → Fin 3 → ℝ := fun k ↦ ∑ i ∈ C k, γ i
  let σ : Fin 2 → ℝ := fun k ↦ ∑ i ∈ C k, β i
  let Γ : Fin 2 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun k i ↦ if i ∈ C k then β i • (1 : Matrix (Fin 3) (Fin 3) ℝ) else 0
  let Λ : Fin 2 → Fin 3 → Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
    fun k i ↦ if i ∈ C k then β i • (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ) else 0
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hCk_ne : ∀ k : Fin 2, (C k).Nonempty := by
    intro k
    fin_cases k <;> simp [C]
  have hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂) := by
    intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all [C]
  have hC_cover : Finset.univ.biUnion C = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    fin_cases i
    · exact ⟨0, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
    · exact ⟨1, by simp [C]⟩
  have hparam : ∀ i : Fin 3, a i < d i ∧ 0 < R i ∧ 0 < E i ∧
      E i ≤ δ * R i * (((d i).val : ℝ) - ((a i).val : ℝ)) := by
    intro i
    fin_cases i <;>
      refine ⟨by decide, by norm_num [R], by norm_num [E], ?_⟩ <;>
      · simp [δ, R, E, d, a]
        norm_num
  have hUne : ∀ i : Fin 3, (flexibilityPolytope δ (h i)).Nonempty := by
    intro i
    obtain ⟨had, hRi, hEi, hEle⟩ := hparam i
    exact evChargingFlexibilitySet_nonempty hδ_pos (le_of_lt had)
      (le_of_lt hRi) (le_of_lt hEi) hEle
  have hBne : ∀ k : Fin 2, (flexibilityPolytope δ (b k)).Nonempty :=
    fun k ↦ clusterBaseSet_nonempty (C k) (fun i _ ↦ hUne i)
  have h1_scale : h 1 = (4 / 3 : ℝ) • h 0 := by
    ext ⟨p, t⟩
    fin_cases p <;> fin_cases t <;>
      simp [h, evChargingRhs_def, evEnergyUpper_def, evEnergyLower_def, evPowerUpper_def,
        a, d, R, E, δ] <;>
      norm_num
  have hb0_eq : b 0 = (7 / 6 : ℝ) • h 0 := by
    ext p
    simp only [b, clusterCentroidRhs_apply, C, ↓reduceIte]
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
    have h1p : h 1 p = (4 / 3 : ℝ) * h 0 p := congrFun h1_scale p
    simp only [Pi.smul_apply, smul_eq_mul, h1p]
    norm_num
    ring
  have hb1_eq : b 1 = h 2 := by
    ext p
    simp [b, clusterCentroidRhs_apply, C]
  have hβ_nonneg : ∀ i : Fin 3, 0 ≤ β i := by
    intro i
    fin_cases i <;> norm_num [β]
  have hhom : ∀ k : Fin 2, ∀ i ∈ C k,
      h i = batteryMatrix 3 δ *ᵥ γ i + β i • clusterCentroidRhs (C k) h := by
    intro k i hik
    have hγ0 : batteryMatrix 3 δ *ᵥ γ i = 0 := by simp [γ]
    rw [hγ0, zero_add]
    fin_cases k
    · have hi01 : i = 0 ∨ i = 1 := by simpa [C] using hik
      rcases hi01 with rfl | rfl
      · ext p
        have hb0p : b 0 p = (7 / 6 : ℝ) * h 0 p := congrFun hb0_eq p
        change h 0 p = β 0 * b 0 p
        rw [hb0p]
        simp only [β, Matrix.cons_val_zero]
        ring
      · ext p
        have hb0p : b 0 p = (7 / 6 : ℝ) * h 0 p := congrFun hb0_eq p
        have h1p : h 1 p = (4 / 3 : ℝ) * h 0 p := congrFun h1_scale p
        change h 1 p = β 1 * b 0 p
        rw [hb0p, h1p]
        simp [β]
        ring
    · have hi2 : i = 2 := by simpa [C] using hik
      subst hi2
      ext p
      change h 2 p = β 2 * b 1 p
      rw [congrFun hb1_eq p]
      simp [β]
  let NQ : Seminorm ℝ (Fin 4 × Fin 3 → ℝ) := normSeminorm ℝ (Fin 4 × Fin 3 → ℝ)
  have hNQ : NQ.IsDefinite := Seminorm.isDefinite_normSeminorm ℝ (Fin 4 × Fin 3 → ℝ)
  have hrec := homothetic_cluster_exact_recovery NQ hNQ δ C h γ β hUne hCk_ne hC_disj hC_cover
    hβ_nonneg hhom
  dsimp only at hrec
  have hfeas : IsConvexProgramFeasible δ h b γ Γ μVec σ Λ := by
    simpa [b, μVec, σ, Γ, Λ] using hrec.1
  have hset_eq : multiBatterySet δ b (∑ k : Fin 2, μVec k) σ = aggregateFlexibilitySet δ h := by
    simpa [b, μVec, σ] using hrec.2.2
  have hmb : IsFeasibleMultiBattery δ h b (∑ k : Fin 2, μVec k) σ :=
    isFeasibleMultiBattery_of_isConvexProgramFeasible hfeas
  have hhaus_zero :
      Metric.hausdorffDist (multiBatterySet δ b (∑ k : Fin 2, μVec k) σ)
        (aggregateFlexibilitySet δ h) = 0 := by
    rw [hset_eq, Metric.hausdorffDist_self_zero]
  have hU_lb : (19 / 2 : ℝ) ≤ optimalPeakLoad (aggregateFlexibilitySet δ h) := by
    refine le_csInf ((aggregateFlexibilitySet_nonempty hUne).image norm) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases mem_aggregateFlexibilitySet_iff.mp hu with ⟨f, hf, hsum_f⟩
    have hE : ∀ i : Fin 3, (cumulEnergyMatrix 3 δ *ᵥ f i) 2 = E i := fun i ↦
      cumulEnergy_eq_desired_of_mem_evChargingFlexibilitySet (le_of_lt (hparam i).1) (hf i)
        (by fin_cases i <;> decide)
    have hsum_fi : ∀ i : Fin 3, δ * (f i 0 + f i 1 + f i 2) = E i := by
      intro i
      have hi := hE i
      simp only [mulVec, dotProduct, cumulEnergyMatrix_apply, Fin.sum_univ_three] at hi
      have h02 : (0 : Fin 3) ≤ 2 := by decide
      have h12 : (1 : Fin 3) ≤ 2 := by decide
      have h22 : (2 : Fin 3) ≤ 2 := by decide
      simp only [h02, h12, h22, ↓reduceIte] at hi
      linarith
    have hu_sum : u 0 + u 1 + u 2 = 57 / 2 := by
      have htot :
          δ * (u 0 + u 1 + u 2) = E 0 + E 1 + E 2 := by
        have hc0 : u 0 = f 0 0 + f 1 0 + f 2 0 := by
          simpa [Fin.sum_univ_three] using (congrFun hsum_f 0).symm
        have hc1 : u 1 = f 0 1 + f 1 1 + f 2 1 := by
          simpa [Fin.sum_univ_three] using (congrFun hsum_f 1).symm
        have hc2 : u 2 = f 0 2 + f 1 2 + f 2 2 := by
          simpa [Fin.sum_univ_three] using (congrFun hsum_f 2).symm
        have hs0 := hsum_fi 0
        have hs1 := hsum_fi 1
        have hs2 := hsum_fi 2
        rw [hc0, hc1, hc2]
        linarith
      have hE_sum : E 0 + E 1 + E 2 = 19 := by norm_num [E]
      rw [hE_sum] at htot
      dsimp [δ] at htot
      linarith
    have hle0 : u 0 ≤ ‖u‖ :=
      le_trans (le_abs_self (u 0)) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0)
    have hle1 : u 1 ≤ ‖u‖ :=
      le_trans (le_abs_self (u 1)) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1)
    have hle2 : u 2 ≤ ‖u‖ :=
      le_trans (le_abs_self (u 2)) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 2)
    linarith
  have hU_pos : 0 < optimalPeakLoad (aggregateFlexibilitySet δ h) :=
    lt_of_lt_of_le (by norm_num) hU_lb
  have hgap_nonneg :
      0 ≤ peakLoadSuboptimalityGap (aggregateFlexibilitySet δ h)
        (multiBatterySet δ b (∑ k : Fin 2, μVec k) σ) :=
    peakLoadSuboptimalityGap_nonneg (multiBatterySet_nonempty hBne _ σ)
      (isFeasibleMultiBattery_iff.mp hmb).2 hU_pos
  have hgap_zero :
      peakLoadSuboptimalityGap (aggregateFlexibilitySet δ h)
        (multiBatterySet δ b (∑ k : Fin 2, μVec k) σ) = 0 :=
    peakLoadSuboptimalityGap_eq_zero_of_eq hset_eq
  obtain ⟨uStar, huStar_mem, huStar_norm, _⟩ :=
    exists_mem_norm_eq_optimalPeakLoad (isCompact_multiBatterySet δ b _ σ)
      (multiBatterySet_nonempty hBne _ σ)
  obtain ⟨uTilde, huTilde_mem, hdisagg_mem, hdisagg_sum⟩ :=
    exists_disaggregation_of_isConvexProgramFeasible hfeas huStar_mem
  refine ⟨δ, a, d, R, E, C, γ, Γ, μVec, σ, Λ, rfl, hCk_ne, hC_disj, hC_cover,
    ⟨0, 2, by decide⟩, ⟨0, 1, by norm_num [R]⟩, ⟨0, 1, by norm_num [E]⟩,
    hparam, hUne, hBne, hfeas, hmb, hhaus_zero, hU_pos, hU_lb, hgap_nonneg, hgap_zero,
    uStar, huStar_mem, huStar_norm, uTilde, huTilde_mem, hdisagg_mem, hdisagg_sum⟩

end IntendedDomainWitness

end Papers.arxiv_2304_06769
