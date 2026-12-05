module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Universality of almost periodic orbits in certain composite functions", arXiv:2310.00290
   (v1), https://arxiv.org/abs/2310.00290. Original paper copyright (c) 2025 the author(s),
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2310_00290.BohrAlmostPeriodic
public import Papers.arxiv_2310_00290.Discretization

/-!
# Conditional Existence of Limiting Almost Periodic Orbits

This module formalizes the least-common-multiple period construction, transient-time re-selection,
periodicity and supremum reduction lemmas, step-difference estimates, and the conditional
convergence theorem constructing a continuous Bohr almost periodic limit `ap` from discrete
approximating orbits `approxOrbit` under the summable step-error condition in Chikara Nakayama
and Tsuyoshi Yoneda, *Universality of almost periodic orbits in certain composite functions*
(`arXiv:2310.00290v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2310_00290.lcmPeriod`, `Papers.arxiv_2310_00290.lcmPeriod_def`,
  `Papers.arxiv_2310_00290.lcmPeriod_pos`, `Papers.arxiv_2310_00290.dvd_lcmPeriod_left`,
  `Papers.arxiv_2310_00290.dvd_lcmPeriod_right`: least common multiple of periods `L K` and
  `L K'` and divisibility/positivity lemmas.
- `Papers.arxiv_2310_00290.exists_reselected_transient_times`,
  `Papers.arxiv_2310_00290.exists_periodic_reselected_approxOrbit`: inductive re-selection of
  monotone transient times `T` satisfying the consecutive divisibility condition
  `L (K j) ∣ T (j + 1) - T j` while preserving eventual periodicity of `approxOrbit`.
- `Papers.arxiv_2310_00290.periodic_shift_add_eq_of_dvd`,
  `Papers.arxiv_2310_00290.shifted_sub_periodic_lcm`,
  `Papers.arxiv_2310_00290.exists_le_lcm_norm_sub_eq`,
  `Papers.arxiv_2310_00290.sSup_range_norm_sub_eq_sSup_Iic_lcm`: divisibility shift identity and
  supremum reduction of periodic differences onto `[0, Nat.lcm L_next L_j]`.
- `Papers.arxiv_2310_00290.convergenceStepTerm`,
  `Papers.arxiv_2310_00290.convergenceStepTerm_def`,
  `Papers.arxiv_2310_00290.convergenceStepTerm_nonneg`,
  `Papers.arxiv_2310_00290.norm_approxOrbit_shift_sub_le`,
  `Papers.arxiv_2310_00290.norm_compositeOrbit_sub_approxOrbit_shift_le`: step-difference and
  tail-error bounds for `approxOrbit` and `compositeOrbit`.
- `Papers.arxiv_2310_00290.exists_almostPeriodicVec_tendsto_sup_compositeOrbit`,
  `Papers.arxiv_2310_00290.exists_almostPeriodicVec_tendsto_of_tsum_lt`,
  `Papers.arxiv_2310_00290.exists_almostPeriodicOrbit_tendsto_sup_compositeOrbit`: constructive
  Fejér trigonometric interpolation proof of the limiting Bohr almost periodic function and
  discrete orbit.
- `Papers.arxiv_2310_00290.almostPeriodicOrbits_nonvacuity_dim_two`: concrete two-dimensional
  nonlinear benchmark with Lipschitz constant `2 > 1` jointly satisfying all hypotheses of the
  conditional convergence theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.00290v1`, lines 191–213
and 528–598):

- Lines 192–199: `Papers.arxiv_2310_00290.lcmPeriod`,
  `Papers.arxiv_2310_00290.exists_reselected_transient_times`.
- Lines 200–204 (Eq. (4)): `Papers.arxiv_2310_00290.convergenceStepTerm`.
- Lines 530–569: `Papers.arxiv_2310_00290.periodic_shift_add_eq_of_dvd`,
  `Papers.arxiv_2310_00290.shifted_sub_periodic_lcm`,
  `Papers.arxiv_2310_00290.exists_le_lcm_norm_sub_eq`,
  `Papers.arxiv_2310_00290.sSup_range_norm_sub_eq_sSup_Iic_lcm`,
  `Papers.arxiv_2310_00290.norm_approxOrbit_shift_sub_le`.
- Lines 576–598 (Theorem 2, Eq. (5)):
  `Papers.arxiv_2310_00290.norm_compositeOrbit_sub_approxOrbit_shift_le`,
  `Papers.arxiv_2310_00290.exists_almostPeriodicVec_tendsto_sup_compositeOrbit`,
  `Papers.arxiv_2310_00290.exists_almostPeriodicVec_tendsto_of_tsum_lt`,
  `Papers.arxiv_2310_00290.exists_almostPeriodicOrbit_tendsto_sup_compositeOrbit`.
-/

public section

namespace Papers.arxiv_2310_00290

/-! ### 1. Period Least Common Multiple and Transient Time Re-selection -/

/-- Least common multiple of the periods `L K` and `L K'`. -/
def lcmPeriod (L : ℕ → ℕ) (K K' : ℕ) : ℕ :=
  Nat.lcm (L K) (L K')

/-- Definitional equality for `lcmPeriod`. -/
theorem lcmPeriod_def (L : ℕ → ℕ) (K K' : ℕ) :
    lcmPeriod L K K' = Nat.lcm (L K) (L K') := by
  rfl

/-- If `L K` and `L K'` are positive, then `lcmPeriod L K K'` is positive. -/
theorem lcmPeriod_pos {L : ℕ → ℕ} {K K' : ℕ} (hK : 0 < L K) (hK' : 0 < L K') :
    0 < lcmPeriod L K K' :=
  Nat.lcm_pos hK hK'

/-- `L K` divides `lcmPeriod L K K'`. -/
theorem dvd_lcmPeriod_left (L : ℕ → ℕ) (K K' : ℕ) :
    L K ∣ lcmPeriod L K K' :=
  Nat.dvd_lcm_left (L K) (L K')

/-- `L K'` divides `lcmPeriod L K K'`. -/
theorem dvd_lcmPeriod_right (L : ℕ → ℕ) (K K' : ℕ) :
    L K' ∣ lcmPeriod L K K' :=
  Nat.dvd_lcm_right (L K) (L K')

private noncomputable def reselectTransientAux (K L T₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => T₀ (K 0)
  | j + 1 => reselectTransientAux K L T₀ j + L (K j) * (T₀ (K (j + 1)) + 1)

/-- Given sequences `K`, periods `L` with `1 ≤ L (K j)`, and initial transient times `T₀` with
`1 ≤ T₀ (K j)`, there exists a monotone re-selected sequence `T : ℕ → ℕ` dominating `T₀ ∘ K`
such that `L (K j)` divides `T (j + 1) - T j` for every `j`. -/
theorem exists_reselected_transient_times (K L T₀ : ℕ → ℕ)
    (hL : ∀ j : ℕ, 1 ≤ L (K j)) (hT₀ : ∀ j : ℕ, 1 ≤ T₀ (K j)) :
    ∃ T : ℕ → ℕ,
      (∀ j : ℕ, T₀ (K j) ≤ T j) ∧
      (∀ j : ℕ, 1 ≤ T j) ∧
      Monotone T ∧
      (∀ j : ℕ, L (K j) ∣ T (j + 1) - T j) := by
  let T : ℕ → ℕ := reselectTransientAux K L T₀
  have hdom : ∀ j : ℕ, T₀ (K j) ≤ T j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j =>
      have hLj : 1 ≤ L (K j) := hL j
      have hmul : T₀ (K (j + 1)) + 1 ≤ L (K j) * (T₀ (K (j + 1)) + 1) :=
        Nat.le_mul_of_pos_left _ hLj
      change T₀ (K (j + 1)) ≤ T j + L (K j) * (T₀ (K (j + 1)) + 1)
      omega
  have hT_pos : ∀ j : ℕ, 1 ≤ T j := fun j ↦ (hT₀ j).trans (hdom j)
  have hT_mono : Monotone T := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    change T j ≤ T j + L (K j) * (T₀ (K (j + 1)) + 1)
    exact Nat.le_add_right _ _
  have hdvd : ∀ j : ℕ, L (K j) ∣ T (j + 1) - T j := by
    intro j
    refine ⟨T₀ (K (j + 1)) + 1, ?_⟩
    change T j + L (K j) * (T₀ (K (j + 1)) + 1) - T j = L (K j) * (T₀ (K (j + 1)) + 1)
    exact Nat.add_sub_cancel_left _ _
  exact ⟨T, hdom, hT_pos, hT_mono, hdvd⟩

/-- For any self-map `Φ`, initial point `y₀`, and index sequence `K : ℕ → ℕ`, there exist period
and re-selected transient sequences `L` and `T` such that `approxOrbit Φ y₀ (K j)` is
`L (K j)`-periodic for `t ≥ T j`, `T` is monotone with `1 ≤ T j`, and
`L (K j) ∣ T (j + 1) - T j`. -/
theorem exists_periodic_reselected_approxOrbit {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ → ℕ) :
    ∃ L T : ℕ → ℕ,
      (∀ j : ℕ, 1 ≤ L (K j)) ∧
      (∀ j : ℕ, 1 ≤ T j) ∧
      Monotone T ∧
      (∀ j : ℕ, L (K j) ∣ T (j + 1) - T j) ∧
      (∀ j : ℕ, ∀ t ≥ T j,
        approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t) := by
  classical
  let hper_spec := fun k : ℕ ↦ exists_periodic_approxOrbit Φ y₀ k
  let T₀ : ℕ → ℕ := fun k ↦ (hper_spec k).choose
  let L : ℕ → ℕ := fun k ↦ (hper_spec k).choose_spec.choose
  have hL : ∀ j : ℕ, 1 ≤ L (K j) := fun j ↦ (hper_spec (K j)).choose_spec.choose_spec.2.1
  have hT₀ : ∀ j : ℕ, 1 ≤ T₀ (K j) := fun j ↦ (hper_spec (K j)).choose_spec.choose_spec.1
  obtain ⟨T, hdom, hT_pos, hT_mono, hdvd⟩ := exists_reselected_transient_times K L T₀ hL hT₀
  refine ⟨L, T, hL, hT_pos, hT_mono, hdvd, ?_⟩
  intro j t ht
  exact (hper_spec (K j)).choose_spec.choose_spec.2.2 t ((hdom j).trans ht)

/-! ### 2. Periodicity Reductions and Step-Difference Bounds -/

private theorem periodic_add_mul {α : Type*} {u : ℕ → α} {T L : ℕ}
    (hper : ∀ t ≥ T, u (t + L) = u t) {t : ℕ} (ht : T ≤ t) (k : ℕ) :
    u (t + L * k) = u t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hper _ (le_trans ht (Nat.le_add_right _ _)), ih]

/-- If `u` is `L_j`-periodic for `t ≥ T_j`, `T_j ≤ T_next`, and `L_j ∣ T_next - T_j`, then
`u (t + T_next) = u (t + T_j)` for every `t : ℕ`. -/
theorem periodic_shift_add_eq_of_dvd {α : Type*} {u : ℕ → α} {T_j T_next L_j : ℕ}
    (hper : ∀ t ≥ T_j, u (t + L_j) = u t) (hT : T_j ≤ T_next) (hdvd : L_j ∣ T_next - T_j)
    (t : ℕ) :
    u (t + T_next) = u (t + T_j) := by
  obtain ⟨k, hk⟩ := hdvd
  have hT_eq : T_next = T_j + L_j * k := by omega
  rw [hT_eq, ← Nat.add_assoc]
  exact periodic_add_mul hper (Nat.le_add_left T_j t) k

/-- If `u_next` is `L_next`-periodic for `t ≥ T_next` and `u_curr` is `L_j`-periodic for
`t ≥ T_j`, then the shifted difference `t ↦ u_next (t + T_next) - u_curr (t + T_j)` is periodic
on `ℕ` with period `Nat.lcm L_next L_j`. -/
theorem shifted_sub_periodic_lcm {d : ℕ} {u_next u_curr : ℕ → EuclideanSpace ℝ (Fin d)}
    {T_next T_j L_next L_j : ℕ}
    (hnext : ∀ t ≥ T_next, u_next (t + L_next) = u_next t)
    (hcurr : ∀ t ≥ T_j, u_curr (t + L_j) = u_curr t)
    (t : ℕ) :
    u_next (t + Nat.lcm L_next L_j + T_next) - u_curr (t + Nat.lcm L_next L_j + T_j) =
      u_next (t + T_next) - u_curr (t + T_j) := by
  obtain ⟨q₁, hq₁⟩ := Nat.dvd_lcm_left L_next L_j
  obtain ⟨q₂, hq₂⟩ := Nat.dvd_lcm_right L_next L_j
  have h1 : u_next (t + Nat.lcm L_next L_j + T_next) = u_next (t + T_next) := by
    rw [show t + Nat.lcm L_next L_j + T_next = t + T_next + L_next * q₁ by omega]
    exact periodic_add_mul hnext (Nat.le_add_left T_next t) q₁
  have h2 : u_curr (t + Nat.lcm L_next L_j + T_j) = u_curr (t + T_j) := by
    rw [show t + Nat.lcm L_next L_j + T_j = t + T_j + L_j * q₂ by omega]
    exact periodic_add_mul hcurr (Nat.le_add_left T_j t) q₂
  rw [h1, h2]

private theorem periodic_nat_mod_eq {α : Type*} {L : ℕ} {g : ℕ → α}
    (hper : ∀ t : ℕ, g (t + L) = g t) (t : ℕ) :
    g (t % L) = g t := by
  have hadd : ∀ q r : ℕ, g (r + L * q) = g r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih r]
  simpa only [Nat.mod_add_div t L] using (hadd (t / L) (t % L)).symm

/-- Every difference norm `‖u_next (t + T_next) - u_curr (t + T_j)‖` is realized at some index
`s ≤ Nat.lcm L_next L_j` as `‖u_next (s + T_next) - u_curr (s + T_next)‖`. -/
theorem exists_le_lcm_norm_sub_eq {d : ℕ} {u_next u_curr : ℕ → EuclideanSpace ℝ (Fin d)}
    {T_next T_j L_next L_j : ℕ}
    (hL_next : 1 ≤ L_next) (hL_j : 1 ≤ L_j)
    (hnext : ∀ t ≥ T_next, u_next (t + L_next) = u_next t)
    (hcurr : ∀ t ≥ T_j, u_curr (t + L_j) = u_curr t)
    (hT : T_j ≤ T_next) (hdvd : L_j ∣ T_next - T_j) (t : ℕ) :
    ∃ s ≤ Nat.lcm L_next L_j,
      ‖u_next (t + T_next) - u_curr (t + T_j)‖ =
        ‖u_next (s + T_next) - u_curr (s + T_next)‖ := by
  have hL_pos : 0 < Nat.lcm L_next L_j := Nat.lcm_pos hL_next hL_j
  let g : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ u_next (n + T_next) - u_curr (n + T_j)
  have hg_per : ∀ n : ℕ, g (n + Nat.lcm L_next L_j) = g n :=
    shifted_sub_periodic_lcm hnext hcurr
  refine ⟨t % Nat.lcm L_next L_j, (Nat.mod_lt t hL_pos).le, ?_⟩
  have hmod : g t = g (t % Nat.lcm L_next L_j) := (periodic_nat_mod_eq hg_per t).symm
  have hshift : u_curr (t % Nat.lcm L_next L_j + T_j) =
      u_curr (t % Nat.lcm L_next L_j + T_next) :=
    (periodic_shift_add_eq_of_dvd hcurr hT hdvd _).symm
  change ‖g t‖ = _
  rw [hmod]
  dsimp only [g]
  rw [hshift]

/-- Supremum reduction: the supremum over `t : ℕ` of `‖u_next (t + T_next) - u_curr (t + T_j)‖`
equals the supremum of `‖u_next (t + T_next) - u_curr (t + T_next)‖` over
`t ∈ Set.Iic (Nat.lcm L_next L_j)`. -/
theorem sSup_range_norm_sub_eq_sSup_Iic_lcm {d : ℕ}
    {u_next u_curr : ℕ → EuclideanSpace ℝ (Fin d)}
    {T_next T_j L_next L_j : ℕ}
    (hL_next : 1 ≤ L_next) (hL_j : 1 ≤ L_j)
    (hnext : ∀ t ≥ T_next, u_next (t + L_next) = u_next t)
    (hcurr : ∀ t ≥ T_j, u_curr (t + L_j) = u_curr t)
    (hT : T_j ≤ T_next) (hdvd : L_j ∣ T_next - T_j) :
    sSup (Set.range fun t : ℕ ↦ ‖u_next (t + T_next) - u_curr (t + T_j)‖) =
      sSup ((fun t : ℕ ↦ ‖u_next (t + T_next) - u_curr (t + T_next)‖) ''
        Set.Iic (Nat.lcm L_next L_j)) := by
  congr 1
  ext r
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, hs, heq⟩ := exists_le_lcm_norm_sub_eq hL_next hL_j hnext hcurr hT hdvd t
    exact ⟨s, hs, heq.symm⟩
  · rintro ⟨s, _, rfl⟩
    refine ⟨s, ?_⟩
    dsimp only
    rw [periodic_shift_add_eq_of_dvd hcurr hT hdvd s]

/-- Step-error series term
`(2 * T (j + 1) + 2 * lcmPeriod L (K (j + 1)) (K j) + 1) *
  γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) / K j`. -/
noncomputable def convergenceStepTerm (γ : ℝ) (K L T : ℕ → ℕ) (j : ℕ) : ℝ :=
  (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
    γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) / (K j : ℝ)

/-- Definitional equality for `convergenceStepTerm`. -/
theorem convergenceStepTerm_def (γ : ℝ) (K L T : ℕ → ℕ) (j : ℕ) :
    convergenceStepTerm γ K L T j =
      (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
        γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) / (K j : ℝ) := by
  rfl

/-- Every `convergenceStepTerm` is nonnegative when `0 ≤ γ`. -/
theorem convergenceStepTerm_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (K L T : ℕ → ℕ) (j : ℕ) :
    0 ≤ convergenceStepTerm γ K L T j := by
  rw [convergenceStepTerm_def]
  positivity

/-- Step-difference estimate comparing `approxOrbit Φ y₀ (K (j + 1)) (t + T (j + 1))` and
`approxOrbit Φ y₀ (K j) (t + T j)` uniformly in `t : ℕ`. -/
theorem norm_approxOrbit_shift_sub_le {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {K L T : ℕ → ℕ}
    (hK : StrictMono K) (hK₀ : 1 ≤ K 0)
    {j : ℕ}
    (hL_curr : 1 ≤ L (K j)) (hL_next : 1 ≤ L (K (j + 1)))
    (hT : T j ≤ T (j + 1)) (hdvd : L (K j) ∣ T (j + 1) - T j)
    (hper_curr : ∀ t ≥ T j, approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t)
    (hper_next : ∀ t ≥ T (j + 1),
      approxOrbit Φ y₀ (K (j + 1)) (t + L (K (j + 1))) = approxOrbit Φ y₀ (K (j + 1)) t)
    (t : ℕ) :
    ‖approxOrbit Φ y₀ (K (j + 1)) (t + T (j + 1)) - approxOrbit Φ y₀ (K j) (t + T j)‖ ≤
      2 * Real.sqrt d * convergenceStepTerm γ K L T j := by
  obtain ⟨s, hs, hred⟩ :=
    exists_le_lcm_norm_sub_eq hL_next hL_curr hper_next hper_curr hT hdvd t
  rw [hred]
  have hs' : s ≤ lcmPeriod L (K (j + 1)) (K j) := by
    simpa only [lcmPeriod_def] using hs
  have hKj_pos : 0 < K j := lt_of_lt_of_le Nat.zero_lt_one (hK₀.trans (hK.monotone (Nat.zero_le j)))
  have hK_lt : K j < K (j + 1) := hK (Nat.lt_succ_self j)
  have hKnext_pos : 0 < K (j + 1) := hKj_pos.trans hK_lt
  have htri :
      ‖approxOrbit Φ y₀ (K (j + 1)) (s + T (j + 1)) - approxOrbit Φ y₀ (K j) (s + T (j + 1))‖ ≤
        ‖approxOrbit Φ y₀ (K (j + 1)) (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖ +
          ‖approxOrbit Φ y₀ (K j) (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖ := by
    calc
      ‖approxOrbit Φ y₀ (K (j + 1)) (s + T (j + 1)) - approxOrbit Φ y₀ (K j) (s + T (j + 1))‖
        ≤ ‖approxOrbit Φ y₀ (K (j + 1)) (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖ +
            ‖compositeOrbit Φ y₀ (s + T (j + 1)) - approxOrbit Φ y₀ (K j) (s + T (j + 1))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖approxOrbit Φ y₀ (K (j + 1)) (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖ +
            ‖approxOrbit Φ y₀ (K j) (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖ := by
          rw [norm_sub_rev (compositeOrbit Φ y₀ (s + T (j + 1)))]
  have hbound_at : ∀ {K' : ℕ}, 0 < K' →
      ‖approxOrbit Φ y₀ K' (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖ ≤
        (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
          γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) * (Real.sqrt d / (K' : ℝ)) := by
    intro K' hK'
    have h1 := norm_approxOrbit_sub_compositeOrbit_le hΦ hy₀ hγ hLip hK' (s + T (j + 1))
    have h2 := errorFactor_mul_pow_le_two_mul_add_one hγ (s + T (j + 1))
    have hK_nn : 0 ≤ Real.sqrt d / (K' : ℝ) := by positivity
    have h3 : (2 * ((s + T (j + 1) : ℕ) : ℝ) + 1) * γ ^ (s + T (j + 1)) ≤
        (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
          γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) := by
      have hlin : 2 * ((s + T (j + 1) : ℕ) : ℝ) + 1 ≤
          2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1 := by
        have hs_real : (s : ℝ) ≤ (lcmPeriod L (K (j + 1)) (K j) : ℝ) := by exact_mod_cast hs'
        rw [Nat.cast_add]
        linarith
      have hpow : γ ^ (s + T (j + 1)) ≤ γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) :=
        pow_le_pow_right₀ hγ.le (by omega)
      have hlin_nn : 0 ≤ 2 * ((s + T (j + 1) : ℕ) : ℝ) + 1 := by positivity
      have hpow_nn : 0 ≤ γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) :=
        pow_nonneg (zero_lt_one.trans hγ).le _
      exact mul_le_mul hlin hpow (pow_nonneg (zero_lt_one.trans hγ).le _) (by positivity)
    calc
      ‖approxOrbit Φ y₀ K' (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖
        ≤ errorFactor γ (s + T (j + 1)) * γ ^ (s + T (j + 1)) * (Real.sqrt d / (K' : ℝ)) := h1
      _ ≤ (2 * ((s + T (j + 1) : ℕ) : ℝ) + 1) * γ ^ (s + T (j + 1)) *
            (Real.sqrt d / (K' : ℝ)) := mul_le_mul_of_nonneg_right h2 hK_nn
      _ ≤ (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
            γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) *
            (Real.sqrt d / (K' : ℝ)) := mul_le_mul_of_nonneg_right h3 hK_nn
  have hb1 := hbound_at hKnext_pos
  have hb2 := hbound_at hKj_pos
  have hdiv_le : Real.sqrt d / (K (j + 1) : ℝ) ≤ Real.sqrt d / (K j : ℝ) := by
    have hKj_r : (0 : ℝ) < (K j : ℝ) := Nat.cast_pos.mpr hKj_pos
    have hK_le_r : (K j : ℝ) ≤ (K (j + 1) : ℝ) := by exact_mod_cast hK_lt.le
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg d) hKj_r hK_le_r
  have hb1' :
      ‖approxOrbit Φ y₀ (K (j + 1)) (s + T (j + 1)) - compositeOrbit Φ y₀ (s + T (j + 1))‖ ≤
        (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
          γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) * (Real.sqrt d / (K j : ℝ)) := by
    have hfac_nn :
        0 ≤ (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
          γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) := by
      have hγ0 : 0 ≤ γ := (zero_lt_one.trans hγ).le
      positivity
    exact hb1.trans (mul_le_mul_of_nonneg_left hdiv_le hfac_nn)
  calc
    ‖approxOrbit Φ y₀ (K (j + 1)) (s + T (j + 1)) - approxOrbit Φ y₀ (K j) (s + T (j + 1))‖
      ≤ 2 * ((2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
          γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) * (Real.sqrt d / (K j : ℝ))) := by
        linarith
    _ = 2 * Real.sqrt d * convergenceStepTerm γ K L T j := by
        rw [convergenceStepTerm_def]
        ring

/-- Tail discretization error at step `j` on `0 ≤ t ≤ lcmPeriod L (K (j + 1)) (K j)`:
`‖compositeOrbit Φ y₀ (t + T j) - approxOrbit Φ y₀ (K j) (t + T j)‖ ≤
  Real.sqrt d * convergenceStepTerm γ K L T j`. -/
theorem norm_compositeOrbit_sub_approxOrbit_shift_le {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {K L T : ℕ → ℕ}
    {j : ℕ} (hK_pos : 0 < K j) (hT : T j ≤ T (j + 1))
    {t : ℕ} (ht : t ≤ lcmPeriod L (K (j + 1)) (K j)) :
    ‖compositeOrbit Φ y₀ (t + T j) - approxOrbit Φ y₀ (K j) (t + T j)‖ ≤
      Real.sqrt d * convergenceStepTerm γ K L T j := by
  rw [norm_sub_rev]
  have h1 := norm_approxOrbit_sub_compositeOrbit_le hΦ hy₀ hγ hLip hK_pos (t + T j)
  have h2 := errorFactor_mul_pow_le_two_mul_add_one hγ (t + T j)
  have hK_nn : 0 ≤ Real.sqrt d / (K j : ℝ) := by positivity
  have h3 : (2 * ((t + T j : ℕ) : ℝ) + 1) * γ ^ (t + T j) ≤
      (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
        γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) := by
    have hlin : 2 * ((t + T j : ℕ) : ℝ) + 1 ≤
        2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1 := by
      have ht_r : (t : ℝ) ≤ (lcmPeriod L (K (j + 1)) (K j) : ℝ) := by exact_mod_cast ht
      have hT_r : (T j : ℝ) ≤ (T (j + 1) : ℝ) := by exact_mod_cast hT
      rw [Nat.cast_add]
      linarith
    have hpow : γ ^ (t + T j) ≤ γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) :=
      pow_le_pow_right₀ hγ.le (by omega)
    exact mul_le_mul hlin hpow (pow_nonneg (zero_lt_one.trans hγ).le _) (by positivity)
  calc
    ‖approxOrbit Φ y₀ (K j) (t + T j) - compositeOrbit Φ y₀ (t + T j)‖
      ≤ errorFactor γ (t + T j) * γ ^ (t + T j) * (Real.sqrt d / (K j : ℝ)) := h1
    _ ≤ (2 * ((t + T j : ℕ) : ℝ) + 1) * γ ^ (t + T j) * (Real.sqrt d / (K j : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 hK_nn
    _ ≤ (2 * (T (j + 1) : ℝ) + 2 * (lcmPeriod L (K (j + 1)) (K j) : ℝ) + 1) *
          γ ^ (T (j + 1) + lcmPeriod L (K (j + 1)) (K j)) * (Real.sqrt d / (K j : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 hK_nn
    _ = Real.sqrt d * convergenceStepTerm γ K L T j := by
        rw [convergenceStepTerm_def]
        ring

/-! ### 3. Conditional Existence of a Limiting Almost Periodic Orbit -/

private lemma exists_almostPeriodicVec_of_periodic_seq {d : ℕ}
    (f : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (P_per : ℕ → ℕ)
    (hP_pos : ∀ j : ℕ, 1 ≤ P_per j)
    (hf_per : ∀ j t : ℕ, f j (t + P_per j) = f j t)
    {b : ℕ → ℝ} (hb_nonneg : ∀ j : ℕ, 0 ≤ b j) (hb_sum : Summable b)
    (hdiff : ∀ j t : ℕ, ‖f (j + 1) t - f j t‖ ≤ b j) :
    ∃ ap : ℝ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicVec ap ∧
      (∀ j t : ℕ, ‖f j t - ap (t : ℝ)‖ ≤ ∑' k : ℕ, b (k + j)) ∧
      Filter.Tendsto
        (fun j : ℕ ↦ sSup (Set.range fun t : ℕ ↦ ‖f j t - ap (t : ℝ)‖))
        Filter.atTop (nhds 0) := by
  let L_lcm : ℕ → ℕ := fun j ↦ Nat.lcm (P_per (j + 1)) (P_per j)
  have hL_pos : ∀ j : ℕ, 0 < L_lcm j := fun j ↦ Nat.lcm_pos (hP_pos (j + 1)) (hP_pos j)
  let d_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) := fun j t ↦ f (j + 1) t - f j t
  have hd_per : ∀ j t : ℕ, d_step j (t + L_lcm j) = d_step j t := by
    intro j t
    dsimp only [d_step, L_lcm]
    obtain ⟨q₁, hq₁⟩ := Nat.dvd_lcm_left (P_per (j + 1)) (P_per j)
    obtain ⟨q₂, hq₂⟩ := Nat.dvd_lcm_right (P_per (j + 1)) (P_per j)
    have h1 : f (j + 1) (t + Nat.lcm (P_per (j + 1)) (P_per j)) = f (j + 1) t := by
      rw [hq₁]
      exact periodic_add_mul (fun n _ ↦ hf_per (j + 1) n) (Nat.zero_le t) q₁
    have h2 : f j (t + Nat.lcm (P_per (j + 1)) (P_per j)) = f j t := by
      rw [hq₂]
      exact periodic_add_mul (fun n _ ↦ hf_per j n) (Nat.zero_le t) q₂
    rw [h1, h2]
  let Q₀ : ℝ → EuclideanSpace ℝ (Fin d) := fejerInterpVec (P_per 0) (f 0)
  let Q : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun j x ↦ fejerInterpVec (L_lcm j) (d_step j) x
  let P : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun n x ↦ Q₀ x + ∑ j ∈ Finset.range n, Q j x
  let ap : ℝ → EuclideanSpace ℝ (Fin d) := fun x ↦ Q₀ x + ∑' j : ℕ, Q j x
  have hP_ap : ∀ n : ℕ, IsAlmostPeriodicVec (P n) := by
    intro n
    refine (isAlmostPeriodicVec_fejerInterpVec (P_per 0) (f 0)).add ?_
    exact IsAlmostPeriodicVec.sum (Finset.range n) fun j _ ↦
      isAlmostPeriodicVec_fejerInterpVec (L_lcm j) (d_step j)
  have hQ_bound : ∀ j : ℕ, ∀ x : ℝ, ‖Q j x‖ ≤ b j := by
    intro j x
    exact norm_fejerInterpVec_le (hL_pos j) (d_step j) (fun s _ ↦ hdiff j s) x
  have hQ_summable : ∀ x : ℝ, Summable (fun j : ℕ ↦ Q j x) := fun x ↦
    Summable.of_norm_bounded hb_sum (fun j ↦ hQ_bound j x)
  have hP_nat : ∀ n t : ℕ, P n (t : ℝ) = f n t := by
    intro n t
    have hQ₀_nat : Q₀ (t : ℝ) = f 0 t :=
      fejerInterpVec_nat (hP_pos 0) (hf_per 0) t
    have hQ_nat : ∀ j : ℕ, Q j (t : ℝ) = f (j + 1) t - f j t := fun j ↦
      fejerInterpVec_nat (hL_pos j) (hd_per j) t
    dsimp only [P]
    rw [hQ₀_nat]
    simp_rw [hQ_nat]
    rw [Finset.sum_range_sub (fun j ↦ f j t) n]
    abel
  have htail_bound : ∀ n : ℕ, ∀ x : ℝ, ‖ap x - P n x‖ ≤ ∑' k : ℕ, b (k + n) := by
    intro n x
    have hsum_split := (hQ_summable x).sum_add_tsum_nat_add n
    have hdiff_eq : ap x - P n x = ∑' k : ℕ, Q (k + n) x := by
      dsimp only [ap, P]
      rw [← hsum_split]
      abel
    rw [hdiff_eq]
    have hQ_shift_sum : Summable (fun k : ℕ ↦ Q (k + n) x) :=
      (hQ_summable x).comp_injective (add_left_injective n)
    have hb_shift_sum : Summable (fun k : ℕ ↦ b (k + n)) :=
      hb_sum.comp_injective (add_left_injective n)
    calc
      ‖∑' k : ℕ, Q (k + n) x‖
        ≤ ∑' k : ℕ, ‖Q (k + n) x‖ := norm_tsum_le_tsum_norm hQ_shift_sum.norm
      _ ≤ ∑' k : ℕ, b (k + n) :=
        hQ_shift_sum.norm.tsum_le_tsum (fun k ↦ hQ_bound (k + n) x) hb_shift_sum
  have htail_tend : Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℕ, b (k + n)) Filter.atTop (nhds 0) := by
    have hsum_eq : ∀ n : ℕ, ∑' k : ℕ, b (k + n) = (∑' j : ℕ, b j) - ∑ j ∈ Finset.range n, b j := by
      intro n
      have hs := hb_sum.sum_add_tsum_nat_add n
      linarith
    simp_rw [hsum_eq]
    have ht : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, b j)
        Filter.atTop (nhds (∑' j : ℕ, b j)) :=
      hb_sum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, b j)).sub ht
  have hap_ap : IsAlmostPeriodicVec ap := by
    refine IsAlmostPeriodicVec.of_uniform_approx fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_tend ε hε
    have hN_lt : ∑' k : ℕ, b (k + N) < ε := by
      have hN_nonneg : 0 ≤ ∑' k : ℕ, b (k + N) := tsum_nonneg fun k ↦ hb_nonneg (k + N)
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hN_nonneg] using hN N le_rfl
    refine ⟨P N, hP_ap N, fun x ↦ (htail_bound N x).trans_lt hN_lt⟩
  have hnat_bound : ∀ j t : ℕ, ‖f j t - ap (t : ℝ)‖ ≤ ∑' k : ℕ, b (k + j) := by
    intro j t
    rw [← hP_nat j t, norm_sub_rev]
    exact htail_bound j (t : ℝ)
  have hsup_tend : Filter.Tendsto
      (fun j : ℕ ↦ sSup (Set.range fun t : ℕ ↦ ‖f j t - ap (t : ℝ)‖))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_tend ?_ ?_
    · intro j
      have hbdd : BddAbove (Set.range fun t : ℕ ↦ ‖f j t - ap (t : ℝ)‖) :=
        ⟨∑' k : ℕ, b (k + j), Set.forall_mem_range.mpr fun t ↦ hnat_bound j t⟩
      exact le_trans (norm_nonneg _) (le_csSup hbdd (Set.mem_range_self 0))
    · intro j
      exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun t ↦ hnat_bound j t)
  exact ⟨ap, hap_ap, hnat_bound, hsup_tend⟩

private lemma exists_almostPeriodicVec_compositeOrbit_aux {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {K L T : ℕ → ℕ}
    (hK : StrictMono K) (hK₀ : 1 ≤ K 0)
    (hL : ∀ j : ℕ, 1 ≤ L (K j))
    (hT : Monotone T)
    (hdvd : ∀ j : ℕ, L (K j) ∣ T (j + 1) - T j)
    (hper : ∀ j : ℕ, ∀ t ≥ T j,
      approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t)
    (hsum : Summable (convergenceStepTerm γ K L T)) :
    ∃ ap : ℝ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicVec ap ∧
      (∀ j t : ℕ, ‖approxOrbit Φ y₀ (K j) (t + T j) - ap (t : ℝ)‖ ≤
        2 * Real.sqrt d * ∑' k : ℕ, convergenceStepTerm γ K L T (k + j)) ∧
      Filter.Tendsto
        (fun j : ℕ ↦ sSup (Set.range fun t : ℕ ↦ ‖approxOrbit Φ y₀ (K j) (t + T j) - ap (t : ℝ)‖))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun j : ℕ ↦
          sSup ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
            Set.Iic (lcmPeriod L (K (j + 1)) (K j))))
        Filter.atTop (nhds 0) := by
  let f : ℕ → ℕ → EuclideanSpace ℝ (Fin d) := fun j t ↦ approxOrbit Φ y₀ (K j) (t + T j)
  let P_per : ℕ → ℕ := fun j ↦ L (K j)
  have hf_per : ∀ j t : ℕ, f j (t + P_per j) = f j t := by
    intro j t
    dsimp only [f, P_per]
    rw [show t + L (K j) + T j = t + T j + L (K j) by omega]
    exact hper j (t + T j) (Nat.le_add_left (T j) t)
  let b : ℕ → ℝ := fun j ↦ 2 * Real.sqrt d * convergenceStepTerm γ K L T j
  have hγ0 : 0 ≤ γ := (zero_lt_one.trans hγ).le
  have hb_nonneg : ∀ j : ℕ, 0 ≤ b j := fun j ↦
    mul_nonneg (by positivity) (convergenceStepTerm_nonneg hγ0 K L T j)
  have hb_sum : Summable b := hsum.mul_left (2 * Real.sqrt d)
  have hdiff : ∀ j t : ℕ, ‖f (j + 1) t - f j t‖ ≤ b j := fun j t ↦
    norm_approxOrbit_shift_sub_le hΦ hy₀ hγ hLip hK hK₀ (hL j) (hL (j + 1))
      (hT (Nat.le_succ j)) (hdvd j) (hper j) (hper (j + 1)) t
  obtain ⟨ap, hap_ap, hnat_bound, hsup_approx_tend⟩ :=
    exists_almostPeriodicVec_of_periodic_seq f P_per hL hf_per hb_nonneg hb_sum hdiff
  have hnat_bound' : ∀ j t : ℕ, ‖approxOrbit Φ y₀ (K j) (t + T j) - ap (t : ℝ)‖ ≤
      2 * Real.sqrt d * ∑' k : ℕ, convergenceStepTerm γ K L T (k + j) := by
    intro j t
    have h1 := hnat_bound j t
    have htsum : ∑' k : ℕ, b (k + j) =
        2 * Real.sqrt d * ∑' k : ℕ, convergenceStepTerm γ K L T (k + j) := by
      dsimp only [b]
      exact tsum_mul_left
    exact h1.trans_eq htsum
  have htail_err_tend :
      Filter.Tendsto (fun j : ℕ ↦ Real.sqrt d * convergenceStepTerm γ K L T j)
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hsum.tendsto_atTop_zero.const_mul (Real.sqrt d)
  have htail_sum_tend :
      Filter.Tendsto (fun j : ℕ ↦ ∑' k : ℕ, b (k + j)) Filter.atTop (nhds 0) := by
    have hsum_eq : ∀ j : ℕ, ∑' k : ℕ, b (k + j) = (∑' m : ℕ, b m) - ∑ m ∈ Finset.range j, b m := by
      intro j
      have hs := hb_sum.sum_add_tsum_nat_add j
      linarith
    simp_rw [hsum_eq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' m : ℕ, b m)).sub hb_sum.hasSum.tendsto_sum_nat
  have hrhs_tend :
      Filter.Tendsto
        (fun j : ℕ ↦ Real.sqrt d * convergenceStepTerm γ K L T j + ∑' k : ℕ, b (k + j))
        Filter.atTop (nhds 0) := by
    simpa only [add_zero] using htail_err_tend.add htail_sum_tend
  have hcomp_tend :
      Filter.Tendsto
        (fun j : ℕ ↦
          sSup ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
            Set.Iic (lcmPeriod L (K (j + 1)) (K j))))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend ?_ ?_
    · intro j
      have hbdd : BddAbove ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
          Set.Iic (lcmPeriod L (K (j + 1)) (K j))) :=
        (Set.finite_Iic (lcmPeriod L (K (j + 1)) (K j))).image _ |>.bddAbove
      have h0_mem : ‖compositeOrbit Φ y₀ (0 + T j) - ap ((0 : ℕ) : ℝ)‖ ∈
          (fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
            Set.Iic (lcmPeriod L (K (j + 1)) (K j)) :=
        ⟨0, Nat.zero_le _, rfl⟩
      exact le_trans (norm_nonneg _) (le_csSup hbdd h0_mem)
    · intro j
      have hne : ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
          Set.Iic (lcmPeriod L (K (j + 1)) (K j))).Nonempty :=
        ⟨_, ⟨0, Nat.zero_le _, rfl⟩⟩
      refine csSup_le hne ?_
      rintro _ ⟨t, ht, rfl⟩
      have hKj_pos : 0 < K j :=
        lt_of_lt_of_le Nat.zero_lt_one (hK₀.trans (hK.monotone (Nat.zero_le j)))
      have h1 := norm_compositeOrbit_sub_approxOrbit_shift_le hΦ hy₀ hγ hLip hKj_pos
        (hT (Nat.le_succ j)) ht
      have h2 := hnat_bound j t
      have htri := norm_sub_le_norm_sub_add_norm_sub (compositeOrbit Φ y₀ (t + T j))
        (approxOrbit Φ y₀ (K j) (t + T j)) (ap (t : ℝ))
      exact htri.trans (add_le_add h1 h2)
  exact ⟨ap, hap_ap, hnat_bound', hsup_approx_tend, hcomp_tend⟩

/-- Conditional convergence theorem: if `Φ : [-1, 1]^d → [-1, 1]^d` is `γ`-Lipschitz (`γ > 1`),
`y₀ ∈ [-1, 1]^d`, `K : ℕ → ℕ` is strictly increasing with `1 ≤ K 0`, each `approxOrbit Φ y₀ (K j)`
is `L (K j)`-periodic for `t ≥ T j` (`1 ≤ L (K j)`), `T` is monotone with
`L (K j) ∣ T (j + 1) - T j`, and `convergenceStepTerm γ K L T` is summable, then there exists a
vector-valued Bohr almost periodic function `ap : ℝ → EuclideanSpace ℝ (Fin d)` such that
`approxOrbit Φ y₀ (K j) (t + T j)` converges uniformly in `t : ℕ` to `ap t` and
`sSup ((fun t ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap t‖) '' Set.Iic (lcmPeriod L (K (j + 1)) (K j)))`
tends to `0` as `j → ∞`. -/
theorem exists_almostPeriodicVec_tendsto_sup_compositeOrbit {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {K L T : ℕ → ℕ}
    (hK : StrictMono K) (hK₀ : 1 ≤ K 0)
    (hL : ∀ j : ℕ, 1 ≤ L (K j))
    (hT : Monotone T)
    (hdvd : ∀ j : ℕ, L (K j) ∣ T (j + 1) - T j)
    (hper : ∀ j : ℕ, ∀ t ≥ T j,
      approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t)
    (hsum : Summable (convergenceStepTerm γ K L T)) :
    ∃ ap : ℝ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicVec ap ∧
      Filter.Tendsto
        (fun j : ℕ ↦ sSup (Set.range fun t : ℕ ↦ ‖approxOrbit Φ y₀ (K j) (t + T j) - ap (t : ℝ)‖))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun j : ℕ ↦
          sSup ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
            Set.Iic (lcmPeriod L (K (j + 1)) (K j))))
        Filter.atTop (nhds 0) := by
  obtain ⟨ap, hap_ap, _, hsup_approx_tend, hcomp_tend⟩ :=
    exists_almostPeriodicVec_compositeOrbit_aux
      hΦ hy₀ hγ hLip hK hK₀ hL hT hdvd hper hsum
  exact ⟨ap, hap_ap, hsup_approx_tend, hcomp_tend⟩

/-- Finite-sum bound form of the conditional convergence theorem: given `Summable` step terms
whose total sum is strictly bounded by `C_star`, there exists a vector-valued Bohr almost periodic
limit `ap` obeying the uniform `2 * Real.sqrt d * C_star` bound along `approxOrbit Φ y₀ (K j)`
and the asymptotic `sSup` convergence on `[0, lcmPeriod L (K (j + 1)) (K j)]`. -/
theorem exists_almostPeriodicVec_tendsto_of_tsum_lt {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {K L T : ℕ → ℕ}
    (hK : StrictMono K) (hK₀ : 1 ≤ K 0)
    (hL : ∀ j : ℕ, 1 ≤ L (K j))
    (hT : Monotone T)
    (hdvd : ∀ j : ℕ, L (K j) ∣ T (j + 1) - T j)
    (hper : ∀ j : ℕ, ∀ t ≥ T j,
      approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t)
    {C_star : ℝ}
    (hsum : Summable (convergenceStepTerm γ K L T))
    (hC_star : ∑' j : ℕ, convergenceStepTerm γ K L T j < C_star) :
    ∃ ap : ℝ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicVec ap ∧
      (∀ j t : ℕ,
        ‖approxOrbit Φ y₀ (K j) (t + T j) - ap (t : ℝ)‖ ≤ 2 * Real.sqrt d * C_star) ∧
      Filter.Tendsto
        (fun j : ℕ ↦
          sSup ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
            Set.Iic (lcmPeriod L (K (j + 1)) (K j))))
        Filter.atTop (nhds 0) := by
  obtain ⟨ap, hap_ap, hnat_bound, _, hcomp_tend⟩ :=
    exists_almostPeriodicVec_compositeOrbit_aux
      hΦ hy₀ hγ hLip hK hK₀ hL hT hdvd hper hsum
  have hγ0 : 0 ≤ γ := (zero_lt_one.trans hγ).le
  refine ⟨ap, hap_ap, fun j t ↦ ?_, hcomp_tend⟩
  have hsplit := hsum.sum_add_tsum_nat_add j
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range j, convergenceStepTerm γ K L T m :=
    Finset.sum_nonneg fun m _ ↦ convergenceStepTerm_nonneg hγ0 K L T m
  have htail_le : ∑' k : ℕ, convergenceStepTerm γ K L T (k + j) ≤
      ∑' m : ℕ, convergenceStepTerm γ K L T m := by linarith
  have hbound_le : 2 * Real.sqrt d * ∑' k : ℕ, convergenceStepTerm γ K L T (k + j) ≤
      2 * Real.sqrt d * C_star :=
    mul_le_mul_of_nonneg_left (htail_le.trans hC_star.le) (by positivity)
  exact (hnat_bound j t).trans hbound_le

/-- Discrete `IsAlmostPeriodicOrbit` corollary of the conditional convergence theorem:
under the same hypotheses, there exists a discrete almost periodic orbit
`ap : ℕ → EuclideanSpace ℝ (Fin d)` to which `approxOrbit Φ y₀ (K j) (t + T j)` converges
uniformly on `ℕ` and `compositeOrbit Φ y₀ (t + T j)` converges uniformly on
`[0, lcmPeriod L (K (j + 1)) (K j)]`. -/
theorem exists_almostPeriodicOrbit_tendsto_sup_compositeOrbit {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d)
    {γ : ℝ} (hγ : 1 < γ)
    (hLip : ∀ W ∈ hypercube d, ∀ W' ∈ hypercube d, ‖Φ W - Φ W'‖ ≤ γ * ‖W - W'‖)
    {K L T : ℕ → ℕ}
    (hK : StrictMono K) (hK₀ : 1 ≤ K 0)
    (hL : ∀ j : ℕ, 1 ≤ L (K j))
    (hT : Monotone T)
    (hdvd : ∀ j : ℕ, L (K j) ∣ T (j + 1) - T j)
    (hper : ∀ j : ℕ, ∀ t ≥ T j,
      approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t)
    (hsum : Summable (convergenceStepTerm γ K L T)) :
    ∃ ap : ℕ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicOrbit ap ∧
      Filter.Tendsto
        (fun j : ℕ ↦ sSup (Set.range fun t : ℕ ↦ ‖approxOrbit Φ y₀ (K j) (t + T j) - ap t‖))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun j : ℕ ↦
          sSup ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap t‖) ''
            Set.Iic (lcmPeriod L (K (j + 1)) (K j))))
        Filter.atTop (nhds 0) := by
  obtain ⟨f, hf_ap, hsup_approx_tend, hcomp_tend⟩ :=
    exists_almostPeriodicVec_tendsto_sup_compositeOrbit
      hΦ hy₀ hγ hLip hK hK₀ hL hT hdvd hper hsum
  exact ⟨fun t : ℕ ↦ f (t : ℝ), hf_ap.isAlmostPeriodicOrbit, hsup_approx_tend, hcomp_tend⟩

/-! ### 4. Concrete Two-Dimensional Intended-Domain Non-Vacuity Check -/

private lemma nonvacuity_dim_two_quad_orbit :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ w i ^ 2 - 1)
    let p₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1]
    p₀ ≠ p₁ ∧
      Set.MapsTo Φ (hypercube 2) (hypercube 2) ∧
      p₀ ∈ hypercube 2 ∧
      (∀ W ∈ hypercube 2, ∀ W' ∈ hypercube 2, ‖Φ W - Φ W'‖ ≤ 2 * ‖W - W'‖) ∧
      (∀ t : ℕ, compositeOrbit Φ p₀ t = if Even t then p₀ else p₁) := by
  intro Φ p₀ p₁
  have hp₀_ne : p₀ ≠ p₁ := by
    intro heq
    have h0 : p₀ 0 = p₁ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [p₀, p₁] at h0
  have hPhi_apply : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2, Φ w i = w i ^ 2 - 1 :=
    fun _ _ ↦ rfl
  have hΦ : Set.MapsTo Φ (hypercube 2) (hypercube 2) := by
    intro w hw
    rw [mem_hypercube_iff] at hw ⊢
    intro i
    have hwi := hw i
    rw [Set.mem_Icc] at hwi
    have hsq : w i ^ 2 ≤ 1 := by nlinarith [hwi.1, hwi.2]
    have hsq0 : 0 ≤ w i ^ 2 := sq_nonneg (w i)
    rw [Set.mem_Icc, hPhi_apply]
    constructor <;> linarith
  have hp₀ : p₀ ∈ hypercube 2 := by
    rw [mem_hypercube_iff]
    intro i
    fin_cases i <;> simp [p₀]
  have hLip : ∀ W ∈ hypercube 2, ∀ W' ∈ hypercube 2, ‖Φ W - Φ W'‖ ≤ 2 * ‖W - W'‖ := by
    intro W hW W' hW'
    rw [mem_hypercube_iff] at hW hW'
    have hnorm : ‖Φ W - Φ W'‖ ^ 2 ≤ (2 * ‖W - W'‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habsW : |W i| ≤ 1 := abs_le.mpr (hW i)
      have habsW' : |W' i| ≤ 1 := abs_le.mpr (hW' i)
      have hsum_abs : |W i + W' i| ≤ 2 := (abs_add_le (W i) (W' i)).trans (by linarith)
      have hdiff_eq : (Φ W - Φ W') i = (W i + W' i) * (W i - W' i) := by
        simp only [PiLp.sub_apply, Φ]
        change (W i ^ 2 - 1) - (W' i ^ 2 - 1) = (W i + W' i) * (W i - W' i)
        ring
      have hcoord : |(Φ W - Φ W') i| ≤ 2 * |W i - W' i| := by
        rw [hdiff_eq, abs_mul]
        exact mul_le_mul_of_nonneg_right hsum_abs (abs_nonneg _)
      have hsq : |(Φ W - Φ W') i| ^ 2 ≤ (2 * |W i - W' i|) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg ((Φ W - Φ W') i)]) hcoord
      calc
        ((Φ W - Φ W') i) ^ 2 = |(Φ W - Φ W') i| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |W i - W' i|) ^ 2 := hsq
        _ = (2 : ℝ) ^ 2 * ((W - W') i) ^ 2 := by simp [mul_pow, sq_abs]
    exact le_of_sq_le_sq hnorm (mul_nonneg zero_le_two (norm_nonneg _))
  have hΦp₀ : Φ p₀ = p₁ := by
    ext i
    fin_cases i <;> simp [Φ, p₀, p₁]
  have hΦp₁ : Φ p₁ = p₀ := by
    ext i
    fin_cases i <;> simp [Φ, p₀, p₁]
  have hcomp_even : ∀ t : ℕ, compositeOrbit Φ p₀ t = if Even t then p₀ else p₁ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [compositeOrbit_succ, ih]
      by_cases ht : Even t
      · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
        simp [ht, ht1, hΦp₀]
      · have ht1 : Even (t + 1) := by simpa [Nat.even_add_one] using ht
        simp [ht, ht1, hΦp₁]
  exact ⟨hp₀_ne, hΦ, hp₀, hLip, hcomp_even⟩

private lemma nonvacuity_dim_two_quad_approx :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ w i ^ 2 - 1)
    let p₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1]
    ∀ j t : ℕ, approxOrbit Φ p₀ (2 ^ (j + 1)) t = if Even t then p₀ else p₁ := by
  intro Φ p₀ p₁ j
  obtain ⟨hp₀_ne, _, _, _, hcomp_even⟩ := nonvacuity_dim_two_quad_orbit
  set K_j := 2 ^ (j + 1)
  have hk_pos : 0 < K_j := Nat.pow_pos (by norm_num)
  have hgrid_m1 : (-1 : ℝ) ∈ gridFinset K_j :=
    mem_gridFinset_iff.mpr ⟨0, Nat.zero_le _, gridPoint_zero K_j⟩
  have hgrid_0 : (0 : ℝ) ∈ gridFinset K_j := by
    refine mem_gridFinset_iff.mpr ⟨2 ^ j, Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j), ?_⟩
    rw [gridPoint_def]
    have hk_eq : (K_j : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
      dsimp only [K_j]
      rw [pow_succ']
      push_cast
      ring
    have hpow_ne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hk_eq]
    field_simp [hpow_ne]
    norm_num
  have hp₀_grid : p₀ ∈ gridCube 2 K_j := by
    rw [mem_gridCube_iff]
    intro i
    fin_cases i <;> simp [p₀, hgrid_m1, hgrid_0]
  have hp₁_grid : p₁ ∈ gridCube 2 K_j := by
    rw [mem_gridCube_iff]
    intro i
    fin_cases i <;> simp [p₁, hgrid_m1, hgrid_0]
  have hdisc_p₀ : discretizeVec K_j p₀ = p₀ := by
    have hle := norm_sub_discretizeVec_le_of_mem_gridCube hk_pos
      (gridCube_subset_hypercube hk_pos hp₀_grid) hp₀_grid
    rw [sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm
  have hdisc_p₁ : discretizeVec K_j p₁ = p₁ := by
    have hle := norm_sub_discretizeVec_le_of_mem_gridCube hk_pos
      (gridCube_subset_hypercube hk_pos hp₁_grid) hp₁_grid
    rw [sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm
  have hdisc_even : ∀ t : ℕ, discretizedOrbit Φ p₀ K_j t = if Even t then p₀ else p₁ := by
    intro t
    rw [discretizedOrbit_def, hcomp_even t]
    split_ifs <;> [exact hdisc_p₀; exact hdisc_p₁]
  have hnext_p₀ : nextPattern Φ p₀ K_j p₀ = p₁ := by
    let := Classical.propDecidable
    have hex₀ : ∃ t : ℕ, discretizedOrbit Φ p₀ K_j t = p₀ := ⟨0, by simp [hdisc_even 0]⟩
    rw [nextPattern_def]
    dsimp only
    rw [dite_eq_left hex₀]
    have hfind : Nat.find hex₀ = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_le (by simp [hdisc_even 0]))
    rw [hfind, hdisc_even 1]
    simp
  have hnext_p₁ : nextPattern Φ p₀ K_j p₁ = p₀ := by
    let := Classical.propDecidable
    have hex₁ : ∃ t : ℕ, discretizedOrbit Φ p₀ K_j t = p₁ := ⟨1, by simp [hdisc_even 1]⟩
    rw [nextPattern_def]
    dsimp only
    rw [dite_eq_left hex₁]
    have hfind : Nat.find hex₁ = 1 := by
      refine le_antisymm (Nat.find_le (by simp [hdisc_even 1])) ?_
      refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hm0 ↦ ?_)
      have hspec := Nat.find_spec hex₁
      rw [hm0, hdisc_even 0, ite_eq_left ⟨0, rfl⟩] at hspec
      exact hp₀_ne hspec
    rw [hfind, hdisc_even 2]
    simp
  intro t
  induction t with
  | zero => simp [approxOrbit_zero, hdisc_even 0]
  | succ t ih =>
    rw [approxOrbit_succ, ih]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp [ht, ht1, hnext_p₀]
    · have ht1 : Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp [ht, ht1, hnext_p₁]

/-- Concrete intended-domain non-vacuity check in dimension `d = 2` with Lipschitz constant
`γ = 2 > 1`: the nonlinear map `W ↦ (W 0 ^ 2 - 1, W 1 ^ 2 - 1)` on `hypercube 2` starting from
`y₀ = (-1, 0)` with `K j = 2 ^ (j + 1)`, `L _ = 2`, and `T _ = 1` jointly satisfies all
hypotheses of the conditional convergence theorem (strict monotonicity of `K`, transient-time
monotonicity and divisibility, periodicity, and the summable convergence condition `< 57`),
producing a non-constant limiting Bohr almost periodic function `ap`. -/
theorem almostPeriodicOrbits_nonvacuity_dim_two :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ w i ^ 2 - 1)
    let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]
    let K : ℕ → ℕ := fun j ↦ 2 ^ (j + 1)
    let L : ℕ → ℕ := fun _ ↦ 2
    let T : ℕ → ℕ := fun _ ↦ 1
    Set.MapsTo Φ (hypercube 2) (hypercube 2) ∧
      y₀ ∈ hypercube 2 ∧
      (1 : ℝ) < 2 ∧
      (∀ W ∈ hypercube 2, ∀ W' ∈ hypercube 2, ‖Φ W - Φ W'‖ ≤ 2 * ‖W - W'‖) ∧
      StrictMono K ∧
      1 ≤ K 0 ∧
      (∀ j : ℕ, 1 ≤ L (K j)) ∧
      Monotone T ∧
      (∀ j : ℕ, L (K j) ∣ T (j + 1) - T j) ∧
      (∀ j : ℕ, ∀ t ≥ T j,
        approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t) ∧
      Summable (convergenceStepTerm 2 K L T) ∧
      (∑' j : ℕ, convergenceStepTerm 2 K L T j < 57) ∧
      ∃ ap : ℝ → EuclideanSpace ℝ (Fin 2),
        IsAlmostPeriodicVec ap ∧
        ap (0 : ℝ) ≠ ap (1 : ℝ) ∧
        (∀ j t : ℕ,
          ‖approxOrbit Φ y₀ (K j) (t + T j) - ap (t : ℝ)‖ ≤ 2 * Real.sqrt 2 * 57) ∧
        Filter.Tendsto
          (fun j : ℕ ↦
            sSup ((fun t : ℕ ↦ ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖) ''
              Set.Iic (lcmPeriod L (K (j + 1)) (K j))))
          Filter.atTop (nhds 0) := by
  intro Φ y₀ K L T
  let p₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1]
  obtain ⟨hp₀_ne, hΦ, hy₀, hLip, hcomp_even⟩ := nonvacuity_dim_two_quad_orbit
  have happrox_even := nonvacuity_dim_two_quad_approx
  have hγ : (1 : ℝ) < 2 := by norm_num
  have hK : StrictMono K := fun a b hab ↦ Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hK₀ : 1 ≤ K 0 := by norm_num [K]
  have hL : ∀ j : ℕ, 1 ≤ L (K j) := fun _ ↦ by norm_num [L]
  have hT : Monotone T := monotone_const
  have hdvd : ∀ j : ℕ, L (K j) ∣ T (j + 1) - T j := fun _ ↦ by simp [T]
  have hper : ∀ j : ℕ, ∀ t ≥ T j,
      approxOrbit Φ y₀ (K j) (t + L (K j)) = approxOrbit Φ y₀ (K j) t := by
    intro j t _
    dsimp only [L]
    rw [happrox_even j (t + 2), happrox_even j t]
    have hev : Even (t + 2) ↔ Even t := by simp [Nat.even_add]
    simp [hev]
  have hterm_eq : ∀ j : ℕ, convergenceStepTerm 2 K L T j = 28 * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [convergenceStepTerm_def]
    have hlcm : lcmPeriod L (K (j + 1)) (K j) = 2 := by
      rw [lcmPeriod_def]
      simp [L]
    rw [hlcm]
    have hKj_eq : ((K j : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
      dsimp only [K]
      rw [pow_succ']
      push_cast
      ring
    rw [hKj_eq]
    dsimp only [T]
    push_cast
    ring_nf
    norm_num
  have hgeom : Summable (fun j : ℕ ↦ 28 * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 28
  have hsum : Summable (convergenceStepTerm 2 K L T) :=
    hgeom.congr fun j ↦ (hterm_eq j).symm
  have hC_star : ∑' j : ℕ, convergenceStepTerm 2 K L T j < 57 := by
    simp_rw [hterm_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨ap, hap_ap, hap_bound, hcomp_tend⟩ :=
    exists_almostPeriodicVec_tendsto_of_tsum_lt
      hΦ hy₀ hγ hLip hK hK₀ hL hT hdvd hper hsum hC_star
  have hap_ne : ap (0 : ℝ) ≠ ap (1 : ℝ) := by
    have hsup_ge : ∀ t : ℕ, t ≤ 2 → ∀ j : ℕ,
        ‖compositeOrbit Φ y₀ (t + T j) - ap (t : ℝ)‖ ≤
          sSup ((fun s : ℕ ↦ ‖compositeOrbit Φ y₀ (s + T j) - ap (s : ℝ)‖) ''
            Set.Iic (lcmPeriod L (K (j + 1)) (K j))) := by
      intro t ht j
      have hlcm : lcmPeriod L (K (j + 1)) (K j) = 2 := by
        rw [lcmPeriod_def]
        simp [L]
      have hbdd : BddAbove ((fun s : ℕ ↦ ‖compositeOrbit Φ y₀ (s + T j) - ap (s : ℝ)‖) ''
          Set.Iic (lcmPeriod L (K (j + 1)) (K j))) :=
        (Set.finite_Iic (lcmPeriod L (K (j + 1)) (K j))).image _ |>.bddAbove
      exact le_csSup hbdd ⟨t, hlcm ▸ ht, rfl⟩
    have hap0 : ap (0 : ℝ) = p₁ := by
      have hle0 : ‖p₁ - ap (0 : ℝ)‖ ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hcomp_tend
          (Filter.Eventually.of_forall ?_)
        intro j
        have hcomp1 : compositeOrbit Φ y₀ (0 + T j) = p₁ := by
          change compositeOrbit Φ y₀ (0 + 1) = p₁
          rw [hcomp_even 1]
          simp [p₁]
        have hle := hsup_ge 0 (Nat.zero_le 2) j
        rw [hcomp1] at hle
        simpa only [Nat.cast_zero] using hle
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle0)).symm
    have hap1 : ap (1 : ℝ) = y₀ := by
      have hle0 : ‖y₀ - ap (1 : ℝ)‖ ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hcomp_tend
          (Filter.Eventually.of_forall ?_)
        intro j
        have hcomp2 : compositeOrbit Φ y₀ (1 + T j) = y₀ := by
          change compositeOrbit Φ y₀ (1 + 1) = y₀
          rw [hcomp_even 2]
          simp [y₀]
        have hle := hsup_ge 1 (by decide) j
        rw [hcomp2] at hle
        simpa only [Nat.cast_one] using hle
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle0)).symm
    rw [hap0, hap1]
    exact hp₀_ne.symm
  exact ⟨hΦ, hy₀, hγ, hLip, hK, hK₀, hL, hT, hdvd, hper, hsum, hC_star,
    ap, hap_ap, hap_ne, hap_bound, hcomp_tend⟩

end Papers.arxiv_2310_00290
