module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.GraphKernelBounds

import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Potential-Theoretic Lower Bound for the Graph (`arXiv:2312.13800`, Section 5)

This module completes Section 5 of Kern–Pleschberger (`arXiv:2312.13800v2`) under standard Lean
axioms, establishing the almost-sure Euclidean Hausdorff dimension lower bounds for the perturbed
graph `graphOn (fun t ↦ X t ω + f t) T` of an isotropic `α`-stable Lévy process (`α ∈ (0, 2]`)
plus a bounded Borel drift `f`, together with a compiling genuine-carrier counterexample showing
that the spatial kernel bounds of `eq:Kernel_delta` fail whenever `β > d + 1` and `α ∈ (0, 2)`.

## Main declarations

- `thm_graph_energy_estimates_ennreal_of_le_one`, `thm_graph_energy_estimates_of_le_one`:
  almost-sure lower bound `parabolicHausdorffDim d 1 (graphOn f T) ≤ dimH (graphOn (X · + f) T)`
  (and its `.toReal` counterpart) for `α ∈ (0, 1]` and all `d : ℕ`.
- `thm_graph_energy_estimates_ennreal_of_one_le`, `thm_graph_energy_estimates_of_one_le`:
  almost-sure lower bound
  `min φ_α ((1 / α) * φ_α + (1 - 1 / α) * d) ≤ dimH (graphOn (X · + f) T)` (and `.toReal` form)
  for `α ∈ [1, 2]` and `[NeZero d]`.
- `thm_graph_energy_estimates`: combined Section 5 main lower-bound theorem across both regimes
  `α ∈ (0, 1]` and `α ∈ [1, 2]` for arbitrary Borel `T ⊆ [0, ∞)` (requiring no temporal
  boundedness on `T`).
- `exists_stableTimeOneDensity_ge_norm_rpow`, `not_exists_graphDiffKernel_delta_bound_of_gt`,
  `canonicalStableProcess_kernel_estimate_counterexample`: Blumenthal–Getoor polynomial tail lower
  bound `p_1(x) ≥ c₀ ‖x‖^{-d - α}` (`α ∈ (0, 2)`) and genuine-carrier counterexample demonstrating
  that `graphDiffKernel` blows up as `τ ↓ 0` along `0 < τ ≤ min ‖δ‖ (‖δ‖ ^ α)` whenever
  `β > d + 1`.
- `canonicalStableProcess_graphOn_lower_bound_witness`: intended-domain non-vacuity witness on
  `canonicalStableProcess d α`.

## Source correspondence

- `\label{le:EnergyEstimates}`:
  `thm_graph_energy_estimates_ennreal_of_le_one`, `thm_graph_energy_estimates_of_le_one`,
  `thm_graph_energy_estimates_ennreal_of_one_le`, `thm_graph_energy_estimates_of_one_le`,
  `thm_graph_energy_estimates`.
- `\label{le:kernel_estimate}` (`\label{eq:Kernel_delta}` sharpness / errata counterexample):
  `exists_stableTimeOneDensity_ge_norm_rpow`, `not_exists_graphDiffKernel_delta_bound_of_gt`,
  `canonicalStableProcess_kernel_estimate_counterexample`.

## Formalization Notes

- In `\label{le:kernel_estimate}`, the spatial upper bounds omit the
  hypothesis `β ≤ d + 1`. For `α ∈ (0, 2)` and any `β > d + 1`, `graphDiffKernel P X β (τ, δ)` is
  at least `c * τ ^ (d + 1 - β) * ‖δ‖ ^ (-d - α) → +∞` as `τ ↓ 0`, refuting any finite upper bound
  depending only on `δ` (`not_exists_graphDiffKernel_delta_bound_of_gt`,
  `canonicalStableProcess_kernel_estimate_counterexample`). Every test exponent `β` in
  `\label{le:EnergyEstimates}` satisfies `β < d + 1`, so the dimension theorem holds unchanged.
-/

public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Dyadic Parabolic Shell Summation and Finite Converted Energy -/

/-- Dyadic grid-tiling energy bound: if a Borel probability measure `μ` satisfies
`μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C₀ * c ^ ρ)` for all `c ∈ (0, 1]`,
then for any exponent `0 ≤ η < ρ`, the double integral over pairs `(p, q)` with
`0 < |p.fst - q.fst| ≤ 1` and `‖p.snd - q.snd‖ ≤ 1` of the dyadic shell kernel
`max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)` is finite. -/
private lemma lintegral_dyadic_parabolic_shell_lt_top {d : ℕ} {α ρ η C₀ : ℝ}
    (hα : 0 < α) (hη0 : 0 ≤ η) (hηρ : η < ρ) (hC₀ : 0 < C₀)
    {μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (hFrost : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
      μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C₀ * c ^ ρ)) :
    (∫⁻ p, ∫⁻ q in {q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        0 < |p.fst - q.fst| ∧ |p.fst - q.fst| ≤ 1 ∧ ‖p.snd - q.snd‖ ≤ 1},
        ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ∂μ ∂μ) < ⊤ := by
  let R (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    {q | 0 < |p.fst - q.fst| ∧ |p.fst - q.fst| ≤ 1 ∧ ‖p.snd - q.snd‖ ≤ 1}
  let Shell (k : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    {q | (2 : ℝ) ^ (-(k + 1 : ℤ)) < max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ∧
      |p.fst - q.fst| ≤ (2 : ℝ) ^ (-(k : ℤ)) ∧
      ‖p.snd - q.snd‖ ≤ ((2 : ℝ) ^ (-(k : ℤ))) ^ (1 / α)}
  have hcov : ∀ p, R p ⊆ ⋃ k : ℕ, Shell k p := by
    intro p q ⟨hτ0, hτ1, hδ1⟩
    set m : ℝ := max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α)
    have hm_pos : 0 < m := hτ0.trans_le (le_max_left _ _)
    have hm_le1 : m ≤ 1 := max_le hτ1 (Real.rpow_le_one (norm_nonneg _) hδ1 hα.le)
    have hex : ∃ n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) < m := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (m⁻¹) one_lt_two
      refine ⟨n, ?_⟩
      rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        inv_lt_comm₀ (pow_pos zero_lt_two _) hm_pos]
      exact hn.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
    classical
    let k := Nat.find hex
    have hlo : (2 : ℝ) ^ (-(k + 1 : ℤ)) < m := Nat.find_spec hex
    have hhi : m ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      cases hk : k with
      | zero => simpa using hm_le1
      | succ n =>
        have h1 := le_of_not_gt (Nat.find_min hex (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) hk.symm))
        have hcast : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by omega
        rwa [← hcast]
    have hδ_le : ‖p.snd - q.snd‖ ≤ ((2 : ℝ) ^ (-(k : ℤ))) ^ (1 / α) := by
      have h1 : ‖p.snd - q.snd‖ ^ α ≤ (2 : ℝ) ^ (-(k : ℤ)) := (le_max_right _ _).trans hhi
      have h2 :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (by positivity : 0 ≤ 1 / α)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hα.ne', Real.rpow_one] at h2
    exact mem_iUnion.mpr ⟨k, hlo, (le_max_left _ _).trans hhi, hδ_le⟩
  have hcell_le : ∀ (k : ℕ) (z : ℤ × (Fin d → ℤ)),
      μ (anisoGridCell d ((2 : ℝ) ^ (-(k : ℤ))) (((2 : ℝ) ^ (-(k : ℤ))) ^ (1 / α)) z) ≤
        ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (-(k : ℤ))) ^ ρ) := fun k z ↦ by
    set c : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    have hc : c ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp [c]; rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩
    have hsub : anisoGridCell d c (c ^ (1 / α)) z ⊆
        alphaParabolicCylinder d α ((z.1 : ℝ) * c) c
          (WithLp.toLp 2 fun j : Fin d ↦ (z.2 j : ℝ) * c ^ (1 / α)) := fun q hq ↦ by
      rw [mem_anisoGridCell_iff] at hq
      rw [mem_alphaParabolicCylinder_iff]
      refine ⟨⟨hq.1.1, ?_⟩, fun j ↦ ?_⟩
      · have h2 : ((z.1 : ℝ) + 1) * c = (z.1 : ℝ) * c + c := by ring
        exact hq.1.2.le.trans_eq h2
      · change (z.2 j : ℝ) * c ^ (1 / α) ≤ q.snd j ∧
          q.snd j ≤ (z.2 j : ℝ) * c ^ (1 / α) + c ^ (1 / α)
        exact ⟨(hq.2 j).1, by linarith [(hq.2 j).2]⟩
    exact (measure_mono hsub).trans (hFrost _ _ hc)
  have hshell_meas : ∀ (k : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      μ (Shell k p) ≤ ENNReal.ofReal ((5 : ℝ) ^ (1 + d) * C₀ * ((2 : ℝ) ^ (-(k : ℤ))) ^ ρ) := by
    intro k p
    set c : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    have hc_pos : 0 < c := by positivity
    have hcs_pos : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc_pos _
    have hp_mem : p ∈ ⋃ z : ℤ × (Fin d → ℤ), anisoGridCell d c (c ^ (1 / α)) z := by
      rw [iUnion_anisoGridCell_eq_univ hc_pos hcs_pos]; exact mem_univ p
    obtain ⟨z₀, hz₀⟩ := mem_iUnion.mp hp_mem
    obtain ⟨S, hScard, hSmem⟩ := card_anisoGridCell_near_le hc_pos hcs_pos
      (R_t := 1) (R_x := 1) zero_le_one zero_le_one z₀
    have hsub : Shell k p ⊆ ⋃ z ∈ S, anisoGridCell d c (c ^ (1 / α)) z := by
      intro q hq
      have hq_mem : q ∈ ⋃ z : ℤ × (Fin d → ℤ), anisoGridCell d c (c ^ (1 / α)) z := by
        rw [iUnion_anisoGridCell_eq_univ hc_pos hcs_pos]; exact mem_univ q
      obtain ⟨z, hz⟩ := mem_iUnion.mp hq_mem
      refine mem_iUnion₂.mpr ⟨z, hSmem z ⟨p, hz₀, q, hz, ?_, ?_⟩, hz⟩
      · simpa [c, one_mul] using hq.2.1
      · simpa [c, one_mul] using hq.2.2
    calc μ (Shell k p)
        ≤ μ (⋃ z ∈ S, anisoGridCell d c (c ^ (1 / α)) z) := measure_mono hsub
      _ ≤ ∑ z ∈ S, μ (anisoGridCell d c (c ^ (1 / α)) z) := measure_biUnion_finset_le S _
      _ ≤ ∑ _z ∈ S, ENNReal.ofReal (C₀ * c ^ ρ) := Finset.sum_le_sum fun z _ ↦ hcell_le k z
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (C₀ * c ^ ρ) := by simp
      _ ≤ ((5 ^ (1 + d) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C₀ * c ^ ρ) := by
          gcongr
          have hcard' : S.card ≤ 5 ^ (1 + d) := by
            have hceil : Nat.ceil (1 : ℝ) = 1 := by norm_num
            rw [hceil] at hScard
            simpa [pow_add, pow_one] using hScard
          exact_mod_cast hcard'
      _ = ENNReal.ofReal ((5 : ℝ) ^ (1 + d) * C₀ * c ^ ρ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
  have h1sub : 0 < 1 - (2 : ℝ) ^ (η - ρ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hηρ))
  set B : ℝ := (2 : ℝ) ^ η * (5 : ℝ) ^ (1 + d) * C₀ * (1 - (2 : ℝ) ^ (η - ρ))⁻¹
  have hinner : ∀ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
      (∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ∂μ) ≤
        ENNReal.ofReal B := fun p ↦ by
    have hterm : ∀ k : ℕ,
        (∫⁻ q in Shell k p,
          ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ∂μ) ≤
          ENNReal.ofReal ((2 : ℝ) ^ η * (5 : ℝ) ^ (1 + d) * C₀) *
            (ENNReal.ofReal ((2 : ℝ) ^ (η - ρ))) ^ k := fun k ↦ by
      have hS_m : MeasurableSet (Shell k p) := by
        have hm1 : Measurable (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ |p.fst - q.fst|) :=
          (continuous_const.sub (WithLp.continuous_fst 2 ℝ _)).abs.measurable
        have hm2 : Measurable (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
            ‖p.snd - q.snd‖) :=
          (continuous_const.sub (WithLp.continuous_snd 2 ℝ _)).norm.measurable
        exact (measurableSet_lt measurable_const (hm1.max (hm2.pow_const α))).inter
          ((measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const))
      have hpt : ∀ q ∈ Shell k p,
          ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ≤
            ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-η)) := fun q hq ↦
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hq.1.le
          (neg_nonpos.mpr hη0))
      calc ∫⁻ q in Shell k p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ∂μ
          ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-η)) * μ (Shell k p) :=
            (setLIntegral_mono' hS_m hpt).trans_eq (setLIntegral_const _ _)
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ (-η)) *
              ENNReal.ofReal ((5 : ℝ) ^ (1 + d) * C₀ * ((2 : ℝ) ^ (-(k : ℤ))) ^ ρ) := by
            gcongr; exact hshell_meas k p
        _ = ENNReal.ofReal ((2 : ℝ) ^ η * (5 : ℝ) ^ (1 + d) * C₀) *
              (ENNReal.ofReal ((2 : ℝ) ^ (η - ρ))) ^ k := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]; congr 1
            rw [show (2 : ℝ) ^ (-(k + 1 : ℤ)) = (2 : ℝ) ^ (-((k : ℝ) + 1)) from by
                rw [← Real.rpow_intCast]; push_cast; rfl,
              show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℝ)) from by
                rw [← Real.rpow_intCast]; push_cast; rfl,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ (η - ρ)) k, ← Real.rpow_mul zero_le_two]
            calc (2 : ℝ) ^ (-((k : ℝ) + 1) * -η) *
                  ((5 : ℝ) ^ (1 + d) * C₀ * (2 : ℝ) ^ (-(k : ℝ) * ρ))
                = (5 : ℝ) ^ (1 + d) * C₀ *
                    ((2 : ℝ) ^ (-((k : ℝ) + 1) * -η) * (2 : ℝ) ^ (-(k : ℝ) * ρ)) := by ring
              _ = (5 : ℝ) ^ (1 + d) * C₀ * (2 : ℝ) ^ (η + (η - ρ) * (k : ℝ)) := by
                  rw [← Real.rpow_add zero_lt_two]; congr 2; ring
              _ = (2 : ℝ) ^ η * (5 : ℝ) ^ (1 + d) * C₀ * (2 : ℝ) ^ ((η - ρ) * (k : ℝ)) := by
                  rw [Real.rpow_add zero_lt_two]; ring
    calc ∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ∂μ
        ≤ ∑' k : ℕ, ∫⁻ q in Shell k p,
            ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ∂μ :=
          (lintegral_mono_set (hcov p)).trans (lintegral_iUnion_le _ _)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ η * (5 : ℝ) ^ (1 + d) * C₀) *
            (ENNReal.ofReal ((2 : ℝ) ^ (η - ρ))) ^ k := tsum_le_tsum hterm
      _ = ENNReal.ofReal ((2 : ℝ) ^ η * (5 : ℝ) ^ (1 + d) * C₀) *
            (1 - ENNReal.ofReal ((2 : ℝ) ^ (η - ρ)))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
            ← ENNReal.ofReal_inv_of_pos h1sub, ← ENNReal.ofReal_mul (by positivity)]
  calc (∫⁻ p, ∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α) ^ (-η)) ∂μ ∂μ)
      ≤ ∫⁻ _p, ENNReal.ofReal B ∂μ := lintegral_mono hinner
    _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Helper converting a uniform kernel bound on `0 < |τ| ≤ 1`, `‖δ‖ ≤ 1` in terms of
`max |τ| (‖δ‖ ^ α') ^ (-η)` into finite `diffKernelEnergy` for a parabolic Frostman measure on
`graphOn f T`, handling `|τ| > 1` directly via `graphDiffKernel ≤ |τ| ^ (-β) ≤ 1`. -/
private lemma diffKernelEnergy_lt_top_of_parabolic_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2)
    {μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (hμ : μ (graphOn f T)ᶜ = 0)
    {β α' ρ η C₀ K₀ : ℝ} (hβ0 : 0 ≤ β) (hα' : 0 < α') (hρ : 0 < ρ) (hη0 : 0 ≤ η) (hηρ : η < ρ)
    (hC₀ : 0 < C₀) (hK₀ : 0 < K₀)
    (hFrost : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
      μ (alphaParabolicCylinder d α' t c x) ≤ ENNReal.ofReal (C₀ * c ^ ρ))
    (hKer : ∀ (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)), 0 < |τ| → |τ| ≤ 1 → ‖δ‖ ≤ 1 →
      graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
        ENNReal.ofReal (K₀ * max |τ| (‖δ‖ ^ α') ^ (-η))) :
    diffKernelEnergy μ (graphDiffKernel P X β) < ⊤ := by
  have hsing : ∀ r : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)), μ {r} = 0 := fun r ↦ by
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (C₀ * c ^ ρ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((Real.continuous_rpow_const hρ.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      have h1 : Tendsto (fun c : ℝ ↦ C₀ * c ^ ρ) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hρ.ne'] using h0.const_mul C₀
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    obtain ⟨c, hc_lt, hc_mem⟩ :=
      ((htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).and
        (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hr_mem : r ∈ alphaParabolicCylinder d α' r.fst c r.snd := by
      rw [mem_alphaParabolicCylinder_iff]
      refine ⟨⟨le_rfl, ?_⟩, fun j ↦ ⟨le_rfl, ?_⟩⟩
      · change r.fst ≤ r.fst + c; linarith [hc_mem.1]
      · change r.snd j ≤ r.snd j + c ^ (1 / α')
        linarith [Real.rpow_nonneg hc_mem.1.le (1 / α')]
    exact (measure_mono (singleton_subset_iff.mpr hr_mem)).trans
      ((hFrost r.fst r.snd hc_mem).trans hc_lt.le)
  have hG_ae : ∀ᵐ p ∂μ, p ∈ graphOn f T := ae_iff.mpr hμ
  let R (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    {q | 0 < |p.fst - q.fst| ∧ |p.fst - q.fst| ≤ 1 ∧ ‖p.snd - q.snd‖ ≤ 1}
  have hfar : ∀ {τ : ℝ} (δ : EuclideanSpace ℝ (Fin d)), 1 < |τ| →
      graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤ 1 := fun {τ} δ hτ1 ↦ by
    have hτ0 : 0 < |τ| := zero_lt_one.trans hτ1
    have hpt : ∀ ω, edist (WithLp.toLp 2 (τ, Real.sign τ • X |τ| ω + δ)) 0 ^ (-β) ≤
        ENNReal.ofReal |τ| ^ (-β) := fun ω ↦ by
      rw [edist_dist, dist_zero_right, ENNReal.rpow_neg, ENNReal.rpow_neg]
      refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hβ0)
      rw [WithLp.prod_norm_eq_of_L2]
      exact (Real.sqrt_sq (abs_nonneg τ)).symm.trans_le
        (Real.sqrt_le_sqrt (by simp [Real.norm_eq_abs, sq_abs]))
    calc graphDiffKernel P X β (WithLp.toLp 2 (τ, δ))
        ≤ ∫⁻ _ω, ENNReal.ofReal |τ| ^ (-β) ∂P := by
          rw [graphDiffKernel_apply]; exact lintegral_mono hpt
      _ = ENNReal.ofReal (|τ| ^ (-β)) := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_rpow_of_pos hτ0]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal
          (Real.rpow_le_one_of_one_le_of_nonpos hτ1.le (neg_nonpos.mpr hβ0))
      _ = 1 := ENNReal.ofReal_one
  have hinner_le : ∀ p ∈ graphOn f T,
      (∫⁻ q, graphDiffKernel P X β (p - q) ∂μ) ≤
        1 + ENNReal.ofReal K₀ *
          ∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η)) ∂μ := by
    intro p hp
    have hR_m : MeasurableSet (R p) := by
      have hm1 : Measurable (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ |p.fst - q.fst|) :=
        (continuous_const.sub (WithLp.continuous_fst 2 ℝ _)).abs.measurable
      have hm2 : Measurable (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ ‖p.snd - q.snd‖) :=
        (continuous_const.sub (WithLp.continuous_snd 2 ℝ _)).norm.measurable
      exact (measurableSet_lt measurable_const hm1).inter
        ((measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const))
    have hqp_ae : ∀ᵐ q ∂μ, q ∈ graphOn f T ∧ q ≠ p :=
      hG_ae.and (compl_mem_ae_iff.mpr (hsing p))
    have hdom : ∀ᵐ q ∂μ, graphDiffKernel P X β (p - q) ≤
        1 + (R p).indicator
          (fun q ↦ ENNReal.ofReal K₀ *
            ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η))) q := by
      filter_upwards [hqp_ae] with q ⟨hq, hne⟩
      obtain ⟨htp, hsnd_p⟩ := mem_graphOn_iff.mp hp
      obtain ⟨htq, hsnd_q⟩ := mem_graphOn_iff.mp hq
      have hfst_ne : p.fst ≠ q.fst := fun heq ↦ hne (by
        apply WithLp.ofLp_injective 2
        refine Prod.ext heq.symm ?_
        change q.snd = p.snd
        rw [← hsnd_q, ← hsnd_p, heq])
      have hτ0 : 0 < |p.fst - q.fst| := abs_pos.mpr (sub_ne_zero.mpr hfst_ne)
      have hδ1 : ‖p.snd - q.snd‖ ≤ 1 := by
        rw [← hsnd_p, ← hsnd_q, ← dist_eq_norm]
        calc dist (f p.fst) (f q.fst)
            ≤ dist (f p.fst) x₀ + dist x₀ (f q.fst) := dist_triangle _ _ _
          _ = dist (f p.fst) x₀ + dist (f q.fst) x₀ := by rw [dist_comm x₀]
          _ ≤ 1 / 2 + 1 / 2 := add_le_add (hf_bd p.fst htp) (hf_bd q.fst htq)
          _ = 1 := by norm_num
      have hsub_lp : p - q = WithLp.toLp 2 (p.fst - q.fst, p.snd - q.snd) := by
        apply WithLp.ofLp_injective 2; exact Prod.ext rfl rfl
      rw [hsub_lp]
      rcases le_or_gt |p.fst - q.fst| 1 with hτ1 | hτ1
      · have hqR : q ∈ R p := ⟨hτ0, hτ1, hδ1⟩
        rw [indicator_of_mem hqR, ← ENNReal.ofReal_mul hK₀.le]
        exact (hKer _ _ hτ0 hτ1 hδ1).trans le_add_self
      · exact (hfar _ hτ1).trans le_self_add
    have hm_ind : Measurable (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal K₀ *
          ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η))) := by
      have hm1 : Measurable (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ |p.fst - q.fst|) :=
        (continuous_const.sub (WithLp.continuous_fst 2 ℝ _)).abs.measurable
      have hm2 : Measurable (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ ‖p.snd - q.snd‖) :=
        (continuous_const.sub (WithLp.continuous_snd 2 ℝ _)).norm.measurable
      exact measurable_const.mul (((hm1.max (hm2.pow_const α')).pow_const (-η)).ennreal_ofReal)
    calc ∫⁻ q, graphDiffKernel P X β (p - q) ∂μ
        ≤ ∫⁻ q, (1 + (R p).indicator
            (fun q ↦ ENNReal.ofReal K₀ *
              ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η))) q) ∂μ :=
          lintegral_mono_ae hdom
      _ = (∫⁻ _q, (1 : ℝ≥0∞) ∂μ) +
            ∫⁻ q, (R p).indicator
              (fun q ↦ ENNReal.ofReal K₀ *
                ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η))) q ∂μ :=
          lintegral_add_left measurable_const _
      _ = 1 + ENNReal.ofReal K₀ *
            ∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η)) ∂μ := by
          rw [lintegral_const, measure_univ, mul_one, lintegral_indicator hR_m,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hshell_lt := lintegral_dyadic_parabolic_shell_lt_top hα' hη0 hηρ hC₀ hFrost
  have hm_outer : Measurable (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η)) ∂μ) := by
    let F (pq : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
      if 0 < |pq.1.fst - pq.2.fst| ∧ |pq.1.fst - pq.2.fst| ≤ 1 ∧ ‖pq.1.snd - pq.2.snd‖ ≤ 1 then
        ENNReal.ofReal (max |pq.1.fst - pq.2.fst| (‖pq.1.snd - pq.2.snd‖ ^ α') ^ (-η))
      else 0
    have hm1 : Measurable (fun pq : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ |pq.1.fst - pq.2.fst|) :=
      ((WithLp.continuous_fst 2 ℝ _).comp continuous_fst |>.sub
        ((WithLp.continuous_fst 2 ℝ _).comp continuous_snd)).abs.measurable
    have hm2 : Measurable (fun pq : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ ‖pq.1.snd - pq.2.snd‖) :=
      ((WithLp.continuous_snd 2 ℝ _).comp continuous_fst |>.sub
        ((WithLp.continuous_snd 2 ℝ _).comp continuous_snd)).norm.measurable
    have hS : MeasurableSet {pq : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        0 < |pq.1.fst - pq.2.fst| ∧ |pq.1.fst - pq.2.fst| ≤ 1 ∧ ‖pq.1.snd - pq.2.snd‖ ≤ 1} :=
      (measurableSet_lt measurable_const hm1).inter
        ((measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const))
    have hF_m : Measurable F :=
      Measurable.ite hS (((hm1.max (hm2.pow_const α')).pow_const (-η)).ennreal_ofReal)
        measurable_const
    have hF_eq : (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        ∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η)) ∂μ) =
        fun p ↦ ∫⁻ q, F (p, q) ∂μ := by
      ext p
      have hR_m : MeasurableSet (R p) := hS.preimage (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator hR_m]
      refine lintegral_congr fun q ↦ ?_
      by_cases hq : q ∈ R p
      · dsimp only [F]
        rw [indicator_of_mem hq]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hq h).symm
      · dsimp only [F]
        rw [indicator_of_notMem hq]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hq).symm
    rw [hF_eq]
    exact hF_m.lintegral_prod_right'
  rw [diffKernelEnergy_apply]
  calc ∫⁻ p, ∫⁻ q, graphDiffKernel P X β (p - q) ∂μ ∂μ
      ≤ ∫⁻ p, (1 + ENNReal.ofReal K₀ *
          ∫⁻ q in R p, ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η)) ∂μ) ∂μ :=
        lintegral_mono_ae (hG_ae.mono hinner_le)
    _ = 1 + ENNReal.ofReal K₀ *
          ∫⁻ p, ∫⁻ q in R p,
            ENNReal.ofReal (max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α') ^ (-η)) ∂μ ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hm_outer]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hshell_lt⟩

/-! ### Main Graph Hausdorff Dimension Lower Bounds -/

private lemma exists_rat_btwn_ne {a b : ℝ} (hab : a < b) (x : ℝ) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ≠ x := by
  obtain ⟨q₁, haq₁, hq₁b⟩ := exists_rat_btwn hab
  by_cases hqx : (q₁ : ℝ) = x
  · obtain ⟨q₂, haq₂, hq₂q₁⟩ := exists_rat_btwn haq₁
    exact ⟨q₂, haq₂, hq₂q₁.trans hq₁b, by linarith⟩
  · exact ⟨q₁, haq₁, hq₁b, hqx⟩

/-- Extended-real almost-sure graph Hausdorff dimension lower bound in the regime `α ∈ (0, 1]`,
valid for every spatial dimension `d : ℕ` (including `d = 0`). -/
theorem thm_graph_energy_estimates_ennreal_of_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      parabolicHausdorffDim d 1 (graphOn f T) ≤ dimH (graphOn (fun t ↦ X t ω + f t) T) := by
  have hP := hX.isLevyProcess.isProbabilityMeasure
  rcases eq_or_ne d 0 with rfl | hd
  · refine ae_of_all P fun ω ↦ ?_
    have heq : graphOn (fun t ↦ X t ω + f t) T = graphOn f T := by
      ext p
      simp only [mem_graphOn_iff]
      exact ⟨fun ⟨ht, _⟩ ↦ ⟨ht, Subsingleton.elim _ _⟩,
        fun ⟨ht, _⟩ ↦ ⟨ht, Subsingleton.elim _ _⟩⟩
    rw [heq, parabolicHausdorffDim_one_eq_dimH]
  · have : NeZero d := ⟨hd⟩
    let L : ℝ≥0∞ := parabolicHausdorffDim d 1 (graphOn f T)
    have hL_le : L ≤ ENNReal.ofReal ((d : ℝ) + 1) := by
      dsimp [L]
      rw [parabolicHausdorffDim_one_eq_dimH,
        ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, add_comm]
      exact dimH_graphOn_le_one_add_dim d f T
    have hrat : ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < L →
        ∀ᵐ ω ∂P, ENNReal.ofReal (q : ℝ) ≤ dimH (graphOn (fun t ↦ X t ω + f t) T) := by
      intro q hq0 hqL
      let β : ℝ := q
      have hβ_le : β ≤ (d : ℝ) + 1 :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hqL.le.trans hL_le)
      obtain ⟨g, hβg, hgL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hqL
      have hg_pos : 0 < (g : ℝ) :=
        NNReal.coe_pos.mpr (ENNReal.coe_pos.mp ((ENNReal.ofReal_pos.mpr hq0).trans hβg))
      have hβg_real : β < (g : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff hg_pos).mp (by rwa [ENNReal.ofReal_coe_nnreal])
      have hg_dim : ENNReal.ofReal (g : ℝ) < L := by rwa [ENNReal.ofReal_coe_nnreal]
      obtain ⟨μ, C₀, hprob, hμG, hC₀, hFrost⟩ :=
        exists_parabolicFrostmanMeasure_of_dim_lt zero_lt_one
          (analyticSet_graphOn_of_measurable hf hT) hg_dim
      have hFrost1 : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
          μ (alphaParabolicCylinder d 1 t c x) ≤ ENNReal.ofReal (C₀ * c ^ (g : ℝ)) := by
        intro t x c hc
        simpa using hFrost t x hc
      obtain ⟨hK_tau, _, _, hK_del, _, _⟩ := lemma_kernel_estimate_graph hX hq0.le
      obtain ⟨C₃, hC₃, hC₃_bd⟩ := hK_del hα1 hβ_le
      set K₀ : ℝ := max 1 C₃
      have hK₀ : 0 < K₀ := lt_max_of_lt_left zero_lt_one
      have hKer : ∀ (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)), 0 < |τ| → |τ| ≤ 1 → ‖δ‖ ≤ 1 →
          graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
            ENNReal.ofReal (K₀ * max |τ| (‖δ‖ ^ (1 : ℝ)) ^ (-β)) := by
        intro τ δ hτ0 _ hδ1
        rw [Real.rpow_one]
        rcases le_total ‖δ‖ |τ| with hδτ | hτδ
        · rw [max_eq_left hδτ]
          refine (hK_tau τ δ hτ0).trans (ENNReal.ofReal_le_ofReal ?_)
          simpa using mul_le_mul_of_nonneg_right (le_max_left 1 C₃)
            (Real.rpow_nonneg hτ0.le (-β))
        · rw [max_eq_right hτδ]
          exact (hC₃_bd τ δ hτ0 hτδ hδ1).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right 1 C₃)
              (Real.rpow_nonneg (norm_nonneg δ) (-β))))
      have hE := @diffKernelEnergy_lt_top_of_parabolic_bound _ _ d P hP X f x₀ T hf_bd
        μ hprob hμG β 1 (g : ℝ) β C₀ K₀ hq0.le zero_lt_one hg_pos hq0.le hβg_real hC₀ hK₀
        hFrost1 hKer
      exact ((@lemma_converted_kernel_graph _ _ d P X α C hX f hf T hT hT0 μ hprob hμG β).2 hE).2
    have hae_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < L →
        ENNReal.ofReal (q : ℝ) ≤ dimH (graphOn (fun t ↦ X t ω + f t) T) :=
      ae_all_iff.mpr fun q ↦ by
        by_cases hq : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < L
        · exact (hrat q hq.1 hq.2).mono fun _ h _ _ ↦ h
        · exact ae_of_all P fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hq
    filter_upwards [hae_all] with ω hω
    by_contra! hlt
    obtain ⟨g₁, hdim_g₁, hg₁_L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    obtain ⟨g₂, hg₁g₂, hg₂_L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg₁_L
    obtain ⟨q, hqg₁, hqg₂⟩ :=
      exists_rat_btwn (show (g₁ : ℝ) < (g₂ : ℝ) from by exact_mod_cast hg₁g₂)
    have hq_pos : 0 < (q : ℝ) := g₁.coe_nonneg.trans_lt hqg₁
    have hqL : ENNReal.ofReal (q : ℝ) < L :=
      ((ENNReal.ofReal_lt_ofReal_iff (hq_pos.le.trans_lt hqg₂)).mpr hqg₂).trans
        (ENNReal.ofReal_coe_nnreal.trans_lt hg₂_L)
    have hdim_q : dimH (graphOn (fun t ↦ X t ω + f t) T) < ENNReal.ofReal (q : ℝ) :=
      hdim_g₁.trans (ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hqg₁)
    exact not_lt_of_ge (hω q hq_pos hqL) hdim_q

/-- Real-valued almost-sure graph Hausdorff dimension lower bound in the regime `α ∈ (0, 1]`,
valid for every spatial dimension `d : ℕ`. -/
theorem thm_graph_energy_estimates_of_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      (parabolicHausdorffDim d 1 (graphOn f T)).toReal ≤
        (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal := by
  have hd_ne_top : (1 + d : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top d⟩
  filter_upwards [thm_graph_energy_estimates_ennreal_of_le_one hX hα1 hf hT hT0 hf_bd] with ω hω
  have hdim_ne_top : dimH (graphOn (fun t ↦ X t ω + f t) T) ≠ ⊤ :=
    ((dimH_graphOn_le_one_add_dim d (fun t ↦ X t ω + f t) T).trans_lt hd_ne_top.lt_top).ne
  exact ENNReal.toReal_mono hdim_ne_top hω

/-- Extended-real almost-sure graph Hausdorff dimension lower bound in the regime `α ∈ [1, 2]`
for `d ≥ 1` (`[NeZero d]`). -/
theorem thm_graph_energy_estimates_ennreal_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      min (parabolicHausdorffDim d α (graphOn f T))
        (ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α (graphOn f T) +
          ENNReal.ofReal ((1 - 1 / α) * d)) ≤
        dimH (graphOn (fun t ↦ X t ω + f t) T) := by
  have hP := hX.isLevyProcess.isProbabilityMeasure
  have hα0 := hX.alpha_pos
  have h1α_pos : 0 < 1 / α := one_div_pos.mpr hα0
  have h1sub_nn : 0 ≤ (1 - 1 / α) * (d : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hα1 hα0.le)) (Nat.cast_nonneg d)
  let φ : ℝ≥0∞ := parabolicHausdorffDim d α (graphOn f T)
  have hφ_ne_top : φ ≠ ⊤ := parabolicHausdorffDim_ne_top hα0 (graphOn f T)
  let L : ℝ≥0∞ := min φ (ENNReal.ofReal (1 / α) * φ + ENNReal.ofReal ((1 - 1 / α) * d))
  have hL_le_top : L ≤ ENNReal.ofReal ((d : ℝ) + 1) := by
    have hφ_le : φ ≤ ENNReal.ofReal ((d : ℝ) + α) := by
      have h1 := parabolicHausdorffDim_le_dimH_add_of_one_le hα1 (graphOn f T)
      have h2 : dimH (graphOn f T) ≤ ENNReal.ofReal ((d : ℝ) + 1) := by
        simpa [ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, add_comm] using
          dimH_graphOn_le_one_add_dim d f T
      refine h1.trans ((add_le_add_left h2 _).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr hα1)]
      congr 1; ring
    refine inf_le_right.trans ?_
    calc ENNReal.ofReal (1 / α) * φ + ENNReal.ofReal ((1 - 1 / α) * d)
        ≤ ENNReal.ofReal (1 / α) * ENNReal.ofReal ((d : ℝ) + α) +
            ENNReal.ofReal ((1 - 1 / α) * d) := by gcongr
      _ = ENNReal.ofReal ((d : ℝ) + 1) := by
          rw [← ENNReal.ofReal_mul h1α_pos.le, ← ENNReal.ofReal_add (by positivity) h1sub_nn]
          congr 1; field_simp [hα0.ne']; ring
  have hrat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≠ d → ENNReal.ofReal (q : ℝ) < L →
      ∀ᵐ ω ∂P, ENNReal.ofReal (q : ℝ) ≤ dimH (graphOn (fun t ↦ X t ω + f t) T) := by
    intro q hq0 hqd hqL
    let β : ℝ := q
    have hβ_le : β ≤ (d : ℝ) + 1 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hqL.le.trans hL_le_top)
    obtain ⟨_, hK_tau_lt, hK_tau_gt, _, hK_del_lt, hK_del_gt⟩ :=
      lemma_kernel_estimate_graph hX hq0.le
    rcases lt_or_gt_of_ne hqd with hβd | hβd
    · -- Subcritical case `β < d`: use `β < φ`, `η = β / α`
      have hβ_φ : ENNReal.ofReal β < φ := hqL.trans_le inf_le_left
      obtain ⟨g, hβg, hgφ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ_φ
      have hg_pos : 0 < (g : ℝ) :=
        NNReal.coe_pos.mpr (ENNReal.coe_pos.mp ((ENNReal.ofReal_pos.mpr hq0).trans hβg))
      have hβg_real : β < (g : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff hg_pos).mp (by rwa [ENNReal.ofReal_coe_nnreal])
      have hg_dim : ENNReal.ofReal (g : ℝ) < φ := by rwa [ENNReal.ofReal_coe_nnreal]
      obtain ⟨μ, C₀, hprob, hμG, hC₀, hFrost⟩ :=
        exists_parabolicFrostmanMeasure_of_dim_lt hα0
          (analyticSet_graphOn_of_measurable hf hT) hg_dim
      have hFrostα : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
          μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C₀ * c ^ ((g : ℝ) / α)) := by
        intro t x c hc
        simpa [max_eq_left hα1] using hFrost t x hc
      obtain ⟨C₁, hC₁, hC₁_bd⟩ := hK_tau_lt hβd
      obtain ⟨C₄, hC₄, hC₄_bd⟩ := hK_del_lt hα1 hβd
      set K₀ : ℝ := max C₁ C₄
      have hK₀ : 0 < K₀ := lt_max_of_lt_left hC₁
      have hKer : ∀ (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)), 0 < |τ| → |τ| ≤ 1 → ‖δ‖ ≤ 1 →
          graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
            ENNReal.ofReal (K₀ * max |τ| (‖δ‖ ^ α) ^ (-(β / α))) := by
        intro τ δ hτ0 hτ1 hδ1
        rcases le_total (‖δ‖ ^ α) |τ| with hδτ | hτδ
        · rw [max_eq_left hδτ, show -(β / α) = -β / α by ring]
          exact (hC₁_bd τ δ hτ0 hτ1).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left C₁ C₄) (Real.rpow_nonneg hτ0.le _)))
        · have hδ_pos : 0 < ‖δ‖ := by
            by_contra h0
            have h0' : ‖δ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg δ)
            rw [h0', Real.zero_rpow hα0.ne'] at hτδ; linarith
          rw [max_eq_right hτδ, ← Real.rpow_mul hδ_pos.le,
            show α * -(β / α) = -β by field_simp [hα0.ne']]
          exact (hC₄_bd τ δ hτ0 hτδ hδ1).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right C₁ C₄) (Real.rpow_nonneg hδ_pos.le _)))
      have hE := @diffKernelEnergy_lt_top_of_parabolic_bound _ _ d P hP X f x₀ T hf_bd
        μ hprob hμG β α ((g : ℝ) / α) (β / α) C₀ K₀ hq0.le hα0 (div_pos hg_pos hα0)
        (div_nonneg hq0.le hα0.le) (div_lt_div_of_pos_right hβg_real hα0) hC₀ hK₀ hFrostα hKer
      exact ((@lemma_converted_kernel_graph _ _ d P X α C hX f hf T hT hT0 μ hprob hμG β).2 hE).2
    · -- Supercritical case `d < β ≤ d + 1`: use `α * (β - (1 - 1/α)d) < φ`,
      -- `η = β - (1 - 1 / α) * d`
      have hβ_lin : ENNReal.ofReal β <
          ENNReal.ofReal (1 / α) * φ + ENNReal.ofReal ((1 - 1 / α) * d) :=
        hqL.trans_le inf_le_right
      have hφ_real_gt : α * (β - (1 - 1 / α) * (d : ℝ)) < φ.toReal := by
        have hlt_real : β < (1 / α) * φ.toReal + (1 - 1 / α) * (d : ℝ) := by
          have hrhs_ne : ENNReal.ofReal (1 / α) * φ + ENNReal.ofReal ((1 - 1 / α) * d) ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top,
              ENNReal.ofReal_ne_top⟩
          have htr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hrhs_ne).mpr hβ_lin
          rwa [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top) ENNReal.ofReal_ne_top,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α_pos.le,
            ENNReal.toReal_ofReal h1sub_nn] at htr
        have hsub : β - (1 - 1 / α) * (d : ℝ) < (1 / α) * φ.toReal := by linarith
        calc α * (β - (1 - 1 / α) * (d : ℝ)) < α * ((1 / α) * φ.toReal) :=
              mul_lt_mul_of_pos_left hsub hα0
          _ = φ.toReal := by field_simp [hα0.ne']
      set η : ℝ := β - (1 - 1 / α) * (d : ℝ)
      have hη_pos : 0 < η := by
        dsimp [η]
        have h1 : (1 - 1 / α) * (d : ℝ) ≤ (d : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg d) (by linarith)
        linarith
      set γ : ℝ := (α * η + φ.toReal) / 2
      have hγ_gt : α * η < γ := by dsimp [γ]; linarith
      have hγ_lt : γ < φ.toReal := by dsimp [γ]; linarith
      have hγ_pos : 0 < γ := (mul_pos hα0 hη_pos).trans hγ_gt
      have hφ_pos : 0 < φ.toReal := hγ_pos.trans hγ_lt
      have hγ_dim : ENNReal.ofReal γ < φ := by
        rw [← ENNReal.ofReal_toReal hφ_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hφ_pos).mpr hγ_lt
      obtain ⟨μ, C₀, hprob, hμG, hC₀, hFrost⟩ :=
        exists_parabolicFrostmanMeasure_of_dim_lt hα0
          (analyticSet_graphOn_of_measurable hf hT) hγ_dim
      have hFrostα : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
          μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C₀ * c ^ (γ / α)) := by
        intro t x c hc
        simpa [max_eq_left hα1] using hFrost t x hc
      obtain ⟨C₂, hC₂, hC₂_bd⟩ := hK_tau_gt hβd
      obtain ⟨C₅, hC₅, hC₅_bd⟩ := hK_del_gt hα1 hβd hβ_le
      set K₀ : ℝ := max C₂ C₅
      have hK₀ : 0 < K₀ := lt_max_of_lt_left hC₂
      have hKer : ∀ (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)), 0 < |τ| → |τ| ≤ 1 → ‖δ‖ ≤ 1 →
          graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
            ENNReal.ofReal (K₀ * max |τ| (‖δ‖ ^ α) ^ (-η)) := by
        intro τ δ hτ0 hτ1 hδ1
        rcases le_total (‖δ‖ ^ α) |τ| with hδτ | hτδ
        · rw [max_eq_left hδτ, show -η = (1 - 1 / α) * (d : ℝ) - β by dsimp [η]; ring]
          exact (hC₂_bd τ δ hτ0 hτ1).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left C₂ C₅) (Real.rpow_nonneg hτ0.le _)))
        · have hδ_pos : 0 < ‖δ‖ := by
            by_contra h0
            have h0' : ‖δ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg δ)
            rw [h0', Real.zero_rpow hα0.ne'] at hτδ; linarith
          rw [max_eq_right hτδ, ← Real.rpow_mul hδ_pos.le,
            show α * -η = (α - 1) * (d : ℝ) - α * β by dsimp [η]; field_simp [hα0.ne']; ring]
          exact (hC₅_bd τ δ hτ0 hτδ hδ1).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right C₂ C₅) (Real.rpow_nonneg hδ_pos.le _)))
      have hη_lt_ρ : η < γ / α := (lt_div_iff₀ hα0).mpr (by linarith [mul_comm η α])
      have hE := @diffKernelEnergy_lt_top_of_parabolic_bound _ _ d P hP X f x₀ T hf_bd
        μ hprob hμG β α (γ / α) η C₀ K₀ hq0.le hα0 (div_pos hγ_pos hα0)
        hη_pos.le hη_lt_ρ hC₀ hK₀ hFrostα hKer
      exact ((@lemma_converted_kernel_graph _ _ d P X α C hX f hf T hT hT0 μ hprob hμG β).2 hE).2
  have hae_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≠ d → ENNReal.ofReal (q : ℝ) < L →
      ENNReal.ofReal (q : ℝ) ≤ dimH (graphOn (fun t ↦ X t ω + f t) T) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) ≠ d ∧ ENNReal.ofReal (q : ℝ) < L
      · exact (hrat q hq.1 hq.2.1 hq.2.2).mono fun _ h _ _ _ ↦ h
      · exact ae_of_all P fun _ h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hq
  filter_upwards [hae_all] with ω hω
  by_contra! hlt
  obtain ⟨g₁, hdim_g₁, hg₁_L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨g₂, hg₁g₂, hg₂_L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg₁_L
  obtain ⟨q, hqg₁, hqg₂, hqd⟩ :=
    exists_rat_btwn_ne (show (g₁ : ℝ) < (g₂ : ℝ) from by exact_mod_cast hg₁g₂) (d : ℝ)
  have hq_pos : 0 < (q : ℝ) := g₁.coe_nonneg.trans_lt hqg₁
  have hqL : ENNReal.ofReal (q : ℝ) < L :=
    ((ENNReal.ofReal_lt_ofReal_iff (hq_pos.le.trans_lt hqg₂)).mpr hqg₂).trans
      (ENNReal.ofReal_coe_nnreal.trans_lt hg₂_L)
  have hdim_q : dimH (graphOn (fun t ↦ X t ω + f t) T) < ENNReal.ofReal (q : ℝ) :=
    hdim_g₁.trans (ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hqg₁)
  exact not_lt_of_ge (hω q hq_pos hqd hqL) hdim_q

/-- Real-valued almost-sure graph Hausdorff dimension lower bound in the regime `α ∈ [1, 2]`
for `d ≥ 1` (`[NeZero d]`). -/
theorem thm_graph_energy_estimates_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      min (parabolicHausdorffDim d α (graphOn f T)).toReal
        ((1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d) ≤
        (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal := by
  have hα0 := hX.alpha_pos
  have h1α_nn : 0 ≤ 1 / α := one_div_nonneg.mpr hα0.le
  have h1sub_nn : 0 ≤ (1 - 1 / α) * (d : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hα1 hα0.le)) (Nat.cast_nonneg d)
  have hφ_ne_top : parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hα0 (graphOn f T)
  have hrhs_ne_top : ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α (graphOn f T) +
      ENNReal.ofReal ((1 - 1 / α) * d) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top,
      ENNReal.ofReal_ne_top⟩
  have hd_ne_top : (1 + d : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top d⟩
  filter_upwards [thm_graph_energy_estimates_ennreal_of_one_le hX hα1 hf hT hT0 hf_bd] with ω hω
  have hdim_ne_top : dimH (graphOn (fun t ↦ X t ω + f t) T) ≠ ⊤ :=
    ((dimH_graphOn_le_one_add_dim d (fun t ↦ X t ω + f t) T).trans_lt hd_ne_top.lt_top).ne
  have hmono := ENNReal.toReal_mono hdim_ne_top hω
  rwa [ENNReal.toReal_inf hφ_ne_top hrhs_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α_nn, ENNReal.toReal_ofReal h1sub_nn] at hmono

/-- **Graph Hausdorff dimension lower bound via potential theory**: for a Borel set `T ⊆ [0, ∞)`,
an isotropic `α`-stable Lévy process `X` in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`,
`α ∈ (0, 2]`), and a Borel measurable drift `f` with `∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2`:
- if `α ≤ 1`, then almost surely
  `parabolicHausdorffDim d 1 (graphOn f T) ≤ dimH (graphOn (fun t ↦ X t ω + f t) T)`;
- if `1 ≤ α`, then almost surely
  `min φ_α ((1 / α) * φ_α + (1 - 1 / α) * d) ≤ (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal`
  where `φ_α = (parabolicHausdorffDim d α (graphOn f T)).toReal`. -/
theorem thm_graph_energy_estimates {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    (α ≤ 1 → ∀ᵐ ω ∂P,
      parabolicHausdorffDim d 1 (graphOn f T) ≤ dimH (graphOn (fun t ↦ X t ω + f t) T)) ∧
    (1 ≤ α → ∀ᵐ ω ∂P,
      min (parabolicHausdorffDim d α (graphOn f T)).toReal
        ((1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d) ≤
        (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal) :=
  ⟨fun hα1 ↦ thm_graph_energy_estimates_ennreal_of_le_one hX hα1 hf hT hT0 hf_bd,
    fun hα1 ↦ thm_graph_energy_estimates_of_one_le hX hα1 hf hT hT0 hf_bd⟩

/-! ### Blumenthal–Getoor Tail Lower Bound and Errata Counterexample for `β > d + 1` -/

private lemma stableSubDensity_tail_le_aux {α C s : ℝ} (hα0 : 0 < α) (hαlt : α < 2) (hC : 0 < C)
    (hs : 0 < s) :
    ∫ S in Ioi s, stableSubDensity α C S ≤ 2 * C * s ^ (-α / 2) := by
  have he_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hint_exp : IntegrableOn (fun S : ℝ ↦ Real.exp (-(s⁻¹ * S)) * stableSubDensity α C S)
      (Ioi 0) volume := by
    refine (integrableOn_stableSubDensity α C).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity α C)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with S (hS : 0 < S)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α C S))]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg α C S)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hint_one_sub : IntegrableOn
      (fun S : ℝ ↦ (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S) (Ioi 0) volume := by
    rw [show (fun S : ℝ ↦ (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S) =
        fun S ↦ stableSubDensity α C S - Real.exp (-(s⁻¹ * S)) * stableSubDensity α C S by
          ext S; ring]
    exact (integrableOn_stableSubDensity α C).sub hint_exp
  have h1 : (1 / 2 : ℝ) * ∫ S in Ioi s, stableSubDensity α C S ≤
      ∫ S in Ioi s, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (((integrableOn_stableSubDensity α C).mono_set (Ioi_subset_Ioi hs.le)).const_mul _)
      (hint_one_sub.mono_set (Ioi_subset_Ioi hs.le)) measurableSet_Ioi fun S (hS : s < S) ↦ ?_
    have hge1 : 1 ≤ s⁻¹ * S := by rw [mul_comm, ← div_eq_mul_inv, one_le_div hs]; linarith
    exact mul_le_mul_of_nonneg_right
      (by linarith [(Real.exp_le_exp.mpr (neg_le_neg hge1)).trans he_neg1])
      (stableSubDensity_nonneg α C S)
  have h2 : ∫ S in Ioi s, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S ≤
      ∫ S in Ioi 0, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S :=
    setIntegral_mono_set hint_one_sub
      (ae_restrict_of_forall_mem measurableSet_Ioi fun S (hS : 0 < S) ↦
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
          (stableSubDensity_nonneg α C S))
      (Filter.Eventually.of_forall fun S hS ↦ hs.trans hS)
  have h3 : ∫ S in Ioi 0, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S =
      1 - Real.exp (-(C * s ^ (-α / 2))) := by
    rw [show (fun S : ℝ ↦ (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S) =
        fun S ↦ stableSubDensity α C S - Real.exp (-(s⁻¹ * S)) * stableSubDensity α C S by
          ext S; ring,
      integral_sub (integrableOn_stableSubDensity α C) hint_exp,
      setIntegral_stableSubDensity_Ioi hα0 hαlt hC,
      laplace_stableSubDensity hα0 hαlt hC (inv_nonneg.mpr hs.le),
      Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_div]
  have h4 : 1 - Real.exp (-(C * s ^ (-α / 2))) ≤ C * s ^ (-α / 2) := by
    linarith [Real.add_one_le_exp (-(C * s ^ (-α / 2)))]
  linarith

private lemma lintegral_Ioc_mul_stableSubDensity_le {α C a : ℝ}
    (hα0 : 0 < α) (hαlt : α < 2) (hC : 0 < C) (ha : 0 < a) :
    ∫⁻ u in Ioc 0 a, ENNReal.ofReal (u * stableSubDensity α C u) ≤
      ENNReal.ofReal (4 * C * (1 - (2 : ℝ) ^ (-(1 - α / 2)))⁻¹ * a ^ (1 - α / 2)) := by
  have h1α : 0 < 1 - α / 2 := by linarith
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-(1 - α / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr h1α))
  let S (k : ℕ) : Set ℝ := Ioc (a * (2 : ℝ) ^ (-(k + 1 : ℤ))) (a * (2 : ℝ) ^ (-(k : ℤ)))
  have hcov : Ioc (0 : ℝ) a ⊆ ⋃ k : ℕ, S k := by
    intro u ⟨hu0, hua⟩
    have hex : ∃ n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) < u / a := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / u) one_lt_two
      refine ⟨n, ?_⟩
      rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        inv_lt_comm₀ (pow_pos zero_lt_two _) (div_pos hu0 ha), inv_div]
      exact hn.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
    classical
    let k := Nat.find hex
    have hlo : a * (2 : ℝ) ^ (-(k + 1 : ℤ)) < u := by
      have := (lt_div_iff₀ ha).mp (Nat.find_spec hex); linarith
    have hhi : u ≤ a * (2 : ℝ) ^ (-(k : ℤ)) := by
      cases hk : k with
      | zero => simpa using hua
      | succ n =>
        have h1 : u / a ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) :=
          le_of_not_gt (Nat.find_min hex (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) hk.symm))
        have h2 := (div_le_iff₀ ha).mp h1
        have hcast : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by omega
        rw [hcast] at h2; linarith
    exact mem_iUnion.mpr ⟨k, hlo, hhi⟩
  have hshell : ∀ k : ℕ, ∫⁻ u in S k, ENNReal.ofReal (u * stableSubDensity α C u) ≤
      ENNReal.ofReal (2 * C * (2 : ℝ) ^ (α / 2) * a ^ (1 - α / 2)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α / 2)))) ^ k := fun k ↦ by
    set u_lo : ℝ := a * (2 : ℝ) ^ (-(k + 1 : ℤ))
    set u_hi : ℝ := a * (2 : ℝ) ^ (-(k : ℤ))
    have hlo_pos : 0 < u_lo := by dsimp [u_lo]; positivity
    have htail : ∫⁻ u in S k, ENNReal.ofReal (stableSubDensity α C u) ≤
        ENNReal.ofReal (2 * C * u_lo ^ (-α / 2)) := by
      calc ∫⁻ u in S k, ENNReal.ofReal (stableSubDensity α C u)
          ≤ ∫⁻ u in Ioi u_lo, ENNReal.ofReal (stableSubDensity α C u) :=
            lintegral_mono_set Ioc_subset_Ioi_self
        _ = ENNReal.ofReal (∫ u in Ioi u_lo, stableSubDensity α C u) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrableOn_stableSubDensity α C).mono_set (Ioi_subset_Ioi hlo_pos.le))
              (ae_restrict_of_forall_mem measurableSet_Ioi
                fun u _ ↦ stableSubDensity_nonneg α C u)).symm
        _ ≤ ENNReal.ofReal (2 * C * u_lo ^ (-α / 2)) :=
            ENNReal.ofReal_le_ofReal (stableSubDensity_tail_le_aux hα0 hαlt hC hlo_pos)
    calc ∫⁻ u in S k, ENNReal.ofReal (u * stableSubDensity α C u)
        ≤ ∫⁻ u in S k, ENNReal.ofReal u_hi * ENNReal.ofReal (stableSubDensity α C u) :=
          setLIntegral_mono' measurableSet_Ioc fun u hu ↦ by
            rw [ENNReal.ofReal_mul (hlo_pos.trans hu.1).le]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hu.2) _
      _ = ENNReal.ofReal u_hi * ∫⁻ u in S k, ENNReal.ofReal (stableSubDensity α C u) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal u_hi * ENNReal.ofReal (2 * C * u_lo ^ (-α / 2)) := by gcongr
      _ = ENNReal.ofReal (2 * C * (2 : ℝ) ^ (α / 2) * a ^ (1 - α / 2)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α / 2)))) ^ k := by
          rw [← ENNReal.ofReal_mul (by dsimp [u_hi]; positivity),
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [u_hi, u_lo]
          rw [show (2 : ℝ) ^ (-(k + 1 : ℤ)) = (2 : ℝ) ^ (-((k : ℝ) + 1)) from by
              rw [← Real.rpow_intCast]; push_cast; rfl,
            show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℝ)) from by
              rw [← Real.rpow_intCast]; push_cast; rfl,
            Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - α / 2))) k, ← Real.rpow_mul zero_le_two]
          calc a * (2 : ℝ) ^ (-(k : ℝ)) *
                (2 * C * (a ^ (-α / 2) * (2 : ℝ) ^ (-((k : ℝ) + 1) * (-α / 2))))
              = 2 * C * (a ^ (1 : ℝ) * a ^ (-α / 2)) *
                  ((2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-((k : ℝ) + 1) * (-α / 2))) := by
                rw [Real.rpow_one]; ring
            _ = 2 * C * a ^ (1 - α / 2) *
                  (2 : ℝ) ^ (α / 2 + -(1 - α / 2) * (k : ℝ)) := by
                rw [← Real.rpow_add ha, ← Real.rpow_add zero_lt_two, sub_eq_add_neg, neg_div]
                congr 2; ring
            _ = 2 * C * (2 : ℝ) ^ (α / 2) * a ^ (1 - α / 2) *
                  (2 : ℝ) ^ (-(1 - α / 2) * (k : ℝ)) := by
                rw [Real.rpow_add zero_lt_two]; ring
  calc ∫⁻ u in Ioc 0 a, ENNReal.ofReal (u * stableSubDensity α C u)
      ≤ ∑' k : ℕ, ∫⁻ u in S k, ENNReal.ofReal (u * stableSubDensity α C u) :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * C * (2 : ℝ) ^ (α / 2) * a ^ (1 - α / 2)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α / 2)))) ^ k := tsum_le_tsum hshell
    _ = ENNReal.ofReal (2 * C * (2 : ℝ) ^ (α / 2) * a ^ (1 - α / 2)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α / 2))))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ ENNReal.ofReal (2 * C * (2 : ℝ) * a ^ (1 - α / 2)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α / 2))))⁻¹ := by
        gcongr
        exact Real.rpow_le_self_of_one_le one_le_two (by linarith)
    _ = ENNReal.ofReal (4 * C * (1 - (2 : ℝ) ^ (-(1 - α / 2)))⁻¹ * a ^ (1 - α / 2)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
          ← ENNReal.ofReal_inv_of_pos h1sub, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Blumenthal–Getoor polynomial tail lower bound**: for every `d : ℕ`, `α ∈ (0, 2)`, and
`C > 0`, there exist `c₀ > 0` and `R₀ > 0` such that
`c₀ * ‖x‖ ^ (-(d : ℝ) - α) ≤ stableTimeOneDensity d α C x` whenever `R₀ ≤ ‖x‖`. -/
theorem exists_stableTimeOneDensity_ge_norm_rpow (d : ℕ) {α C : ℝ}
    (hα0 : 0 < α) (hαlt : α < 2) (hC : 0 < C) :
    ∃ c₀ > 0, ∃ R₀ > 0, ∀ x : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖x‖ →
      c₀ * ‖x‖ ^ (-(d : ℝ) - α) ≤ stableTimeOneDensity d α C x := by
  have h1α : 0 < 1 - α / 2 := by linarith
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-(1 - α / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr h1α))
  set B₁ : ℝ := 4 * C * (1 - (2 : ℝ) ^ (-(1 - α / 2)))⁻¹
  have hB₁_pos : 0 < B₁ := by dsimp [B₁]; positivity
  set ε : ℝ := (C / (8 * B₁)) ^ (1 / (1 - α / 2))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  let R_min : ℝ := max 1 ((C + 1) ^ (1 / α))
  have hR_min_pos : 0 < R_min := lt_max_of_lt_left zero_lt_one
  set M_up : ℝ := (2 * C / (C / 8)) ^ (2 / α)
  have hM_up_pos : 0 < M_up := Real.rpow_pos_of_pos (by positivity) _
  set c₀ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * M_up ^ (-(d : ℝ) / 2) *
    Real.exp (-1 / (4 * ε)) * (C / 8)
  refine ⟨c₀, by dsimp [c₀]; positivity, R_min, hR_min_pos, fun x hx ↦ ?_⟩
  set r : ℝ := ‖x‖
  have hr_ge1 : 1 ≤ r := (le_max_left _ _).trans hx
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  have hr_geC : (C + 1) ^ (1 / α) ≤ r := (le_max_right _ _).trans hx
  have hz_le1 : C * r ^ (-α) ≤ 1 := by
    have hrα : C + 1 ≤ r ^ α := by
      have h1 := Real.rpow_le_rpow (by positivity) hr_geC hα0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hr_pos.le]
    exact (mul_inv_le_iff₀ (by positivity)).mpr (by linarith)
  have hz_pos : 0 < C * r ^ (-α) := mul_pos hC (Real.rpow_pos_of_pos hr_pos _)
  -- Step 1: Laplace transform lower bound `(C / 2) * r ^ (-α) ≤ ∫_{Ioi 0} (1 - exp(-r⁻² u)) f(u)`
  have hint_exp : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-((r ^ (-2 : ℝ)) * u)) * stableSubDensity α C u) (Ioi 0) volume := by
    refine (integrableOn_stableSubDensity α C).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity α C)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α C u))]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg α C u)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hlap_eq : ∫ u in Ioi 0,
      (1 - Real.exp (-((r ^ (-2 : ℝ)) * u))) * stableSubDensity α C u =
      1 - Real.exp (-(C * r ^ (-α))) := by
    rw [show (fun u : ℝ ↦ (1 - Real.exp (-((r ^ (-2 : ℝ)) * u))) * stableSubDensity α C u) =
        fun u ↦ stableSubDensity α C u -
          Real.exp (-((r ^ (-2 : ℝ)) * u)) * stableSubDensity α C u by ext u; ring,
      integral_sub (integrableOn_stableSubDensity α C) hint_exp,
      setIntegral_stableSubDensity_Ioi hα0 hαlt hC,
      laplace_stableSubDensity hα0 hαlt hC (Real.rpow_nonneg hr_pos.le _),
      ← Real.rpow_mul hr_pos.le, show (-2 : ℝ) * (α / 2) = -α by ring]
  have h1_sub_exp : (C / 2) * r ^ (-α) ≤ 1 - Real.exp (-(C * r ^ (-α))) := by
    set z : ℝ := C * r ^ (-α)
    have hexp_ge : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have hexp_neg_le : Real.exp (-z) ≤ (1 + z)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp_ge
    have hfrac : z / 2 ≤ 1 - (1 + z)⁻¹ := by
      have hne : 1 + z ≠ 0 := by positivity
      rw [le_sub_iff_add_le]
      have hmul : z / 2 * (1 + z) + 1 ≤ 1 * (1 + z) := by
        have hsq : 0 ≤ z := hz_pos.le
        nlinarith [hz_le1]
      calc z / 2 + (1 + z)⁻¹ = (z / 2 * (1 + z) + 1) / (1 + z) := by field_simp [hne]
        _ ≤ (1 * (1 + z)) / (1 + z) := div_le_div_of_nonneg_right hmul (by positivity)
        _ = 1 := by field_simp [hne]
    dsimp [z] at hfrac hexp_neg_le; linarith
  -- Step 2: Split `(0, ∞) = (0, ε r²] ∪ (ε r², M_up r²] ∪ (M_up r², ∞)`
  let gL (u : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ((1 - Real.exp (-((r ^ (-2 : ℝ)) * u))) * stableSubDensity α C u)
  have hint_one_sub : IntegrableOn
      (fun u : ℝ ↦ (1 - Real.exp (-((r ^ (-2 : ℝ)) * u))) * stableSubDensity α C u)
      (Ioi 0) volume := by
    rw [show (fun u : ℝ ↦ (1 - Real.exp (-((r ^ (-2 : ℝ)) * u))) * stableSubDensity α C u) =
        fun u ↦ stableSubDensity α C u -
          Real.exp (-((r ^ (-2 : ℝ)) * u)) * stableSubDensity α C u by ext u; ring]
    exact (integrableOn_stableSubDensity α C).sub hint_exp
  have htot_ge : ENNReal.ofReal ((C / 2) * r ^ (-α)) ≤ ∫⁻ u in Ioi 0, gL u := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_one_sub
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
          (stableSubDensity_nonneg α C u)), hlap_eq]
    exact ENNReal.ofReal_le_ofReal h1_sub_exp
  have hsmall_le : ∫⁻ u in Ioc 0 (ε * r ^ 2), gL u ≤ ENNReal.ofReal ((C / 8) * r ^ (-α)) := by
    have hpt : ∀ u ∈ Ioc (0 : ℝ) (ε * r ^ 2),
        gL u ≤ ENNReal.ofReal (r ^ (-2 : ℝ)) * ENNReal.ofReal (u * stableSubDensity α C u) :=
      fun u hu ↦ by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1e : 1 - Real.exp (-((r ^ (-2 : ℝ)) * u)) ≤ r ^ (-2 : ℝ) * u := by
          linarith [Real.add_one_le_exp (-((r ^ (-2 : ℝ)) * u))]
        exact (mul_le_mul_of_nonneg_right h1e (stableSubDensity_nonneg α C u)).trans_eq (by ring)
    have hε_pow : B₁ * ε ^ (1 - α / 2) = C / 8 := by
      dsimp [ε]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
      field_simp [hB₁_pos.ne']
    calc ∫⁻ u in Ioc 0 (ε * r ^ 2), gL u
        ≤ ENNReal.ofReal (r ^ (-2 : ℝ)) *
            ∫⁻ u in Ioc 0 (ε * r ^ 2), ENNReal.ofReal (u * stableSubDensity α C u) :=
          (setLIntegral_mono' measurableSet_Ioc hpt).trans_eq
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (r ^ (-2 : ℝ)) *
            ENNReal.ofReal (B₁ * (ε * r ^ 2) ^ (1 - α / 2)) := by
          gcongr
          exact lintegral_Ioc_mul_stableSubDensity_le hα0 hαlt hC (by positivity)
      _ = ENNReal.ofReal ((C / 8) * r ^ (-α)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [Real.mul_rpow hε_pos.le (sq_nonneg r), ← Real.rpow_two r,
            ← Real.rpow_mul hr_pos.le]
          calc r ^ (-2 : ℝ) * (B₁ * (ε ^ (1 - α / 2) * r ^ (2 * (1 - α / 2))))
              = (B₁ * ε ^ (1 - α / 2)) * (r ^ (-2 : ℝ) * r ^ (2 * (1 - α / 2))) := by ring
            _ = (C / 8) * r ^ (-α) := by
                rw [hε_pow, ← Real.rpow_add hr_pos]; congr 2; ring
  have hlarge_le : ∫⁻ u in Ioi (M_up * r ^ 2), gL u ≤ ENNReal.ofReal ((C / 8) * r ^ (-α)) := by
    have hM_pow : 2 * C * M_up ^ (-α / 2) = C / 8 := by
      dsimp [M_up]
      rw [← Real.rpow_mul (by positivity),
        show (2 / α) * (-α / 2) = -1 by field_simp [hα0.ne'], Real.rpow_neg_one]
      field_simp [hC.ne']
    have hpt : ∀ u ∈ Ioi (M_up * r ^ 2), gL u ≤ ENNReal.ofReal (stableSubDensity α C u) :=
      fun u _ ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (stableSubDensity_nonneg α C u)
          (by linarith [Real.exp_pos (-((r ^ (-2 : ℝ)) * u))]))
    calc ∫⁻ u in Ioi (M_up * r ^ 2), gL u
        ≤ ∫⁻ u in Ioi (M_up * r ^ 2), ENNReal.ofReal (stableSubDensity α C u) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (∫ u in Ioi (M_up * r ^ 2), stableSubDensity α C u) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_stableSubDensity α C).mono_set (Ioi_subset_Ioi (by positivity)))
            (ae_restrict_of_forall_mem measurableSet_Ioi
              fun u _ ↦ stableSubDensity_nonneg α C u)).symm
      _ ≤ ENNReal.ofReal (2 * C * (M_up * r ^ 2) ^ (-α / 2)) :=
          ENNReal.ofReal_le_ofReal (stableSubDensity_tail_le_aux hα0 hαlt hC (by positivity))
      _ = ENNReal.ofReal ((C / 8) * r ^ (-α)) := by
          congr 1
          rw [Real.mul_rpow hM_up_pos.le (sq_nonneg r), ← Real.rpow_two r,
            ← Real.rpow_mul hr_pos.le, show (2 : ℝ) * (-α / 2) = -α by ring, ← mul_assoc, hM_pow]
  -- Deduce `∫_{Ioc (ε r²) (M_up r²)} stableSubDensity α C u ≥ (C / 8) * r ^ (-α)`
  have hcov_Ioi : Ioi (0 : ℝ) ⊆ Ioc 0 (ε * r ^ 2) ∪
      (Ioc (ε * r ^ 2) (M_up * r ^ 2) ∪ Ioi (M_up * r ^ 2)) := by
    intro u (hu : 0 < u)
    by_cases h1 : u ≤ ε * r ^ 2
    · exact Or.inl ⟨hu, h1⟩
    · by_cases h2 : u ≤ M_up * r ^ 2
      · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
      · exact Or.inr (Or.inr (not_le.mp h2))
  have hmid_gL : ENNReal.ofReal ((C / 8) * r ^ (-α)) ≤
      ∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2), ENNReal.ofReal (stableSubDensity α C u) := by
    have hle_tot : ∫⁻ u in Ioi 0, gL u ≤
        (∫⁻ u in Ioc 0 (ε * r ^ 2), gL u) +
        ((∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2), gL u) + ∫⁻ u in Ioi (M_up * r ^ 2), gL u) :=
      (lintegral_mono_set hcov_Ioi).trans ((lintegral_union_le _ _ _).trans
        (add_le_add_right (lintegral_union_le _ _ _) _))
    have hmid_dom : ∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2), gL u ≤
        ∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2), ENNReal.ofReal (stableSubDensity α C u) :=
      setLIntegral_mono' measurableSet_Ioc fun u _ ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (stableSubDensity_nonneg α C u)
          (by linarith [Real.exp_pos (-((r ^ (-2 : ℝ)) * u))]))
    have hfin_mid : ∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2),
        ENNReal.ofReal (stableSubDensity α C u) < ⊤ :=
      ((lintegral_mono_set (show Ioc (ε * r ^ 2) (M_up * r ^ 2) ⊆ Ioi 0 from
        fun u hu ↦ (mul_pos hε_pos (sq_pos_of_pos hr_pos)).trans hu.1)).trans_eq
        ((ofReal_integral_eq_lintegral_ofReal (integrableOn_stableSubDensity α C)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
            stableSubDensity_nonneg α C u)).symm)).trans_lt ENNReal.ofReal_lt_top
    have hsum : ENNReal.ofReal ((C / 2) * r ^ (-α)) ≤
        ENNReal.ofReal ((C / 8) * r ^ (-α)) +
        (ENNReal.ofReal ((∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2),
          ENNReal.ofReal (stableSubDensity α C u)).toReal) +
        ENNReal.ofReal ((C / 8) * r ^ (-α))) := by
      rw [ENNReal.ofReal_toReal hfin_mid.ne]
      exact htot_ge.trans (hle_tot.trans (add_le_add hsmall_le (add_le_add hmid_dom hlarge_le)))
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
    have hge : (C / 8) * r ^ (-α) ≤ (∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2),
        ENNReal.ofReal (stableSubDensity α C u)).toReal := by linarith
    exact (ENNReal.ofReal_le_ofReal hge).trans_eq (ENNReal.ofReal_toReal hfin_mid.ne)
  -- Step 3: Lower bound `stableTimeOneDensity d α C x` over `u ∈ Ioc (ε r²) (M_up r²)`
  have hint_ker : IntegrableOn
      (fun u : ℝ ↦ gaussianWholeSpaceKernel (2 * u) 0 x * stableSubDensity α C u) (Ioi 0) volume :=
    Integrable.of_integral_ne_zero (by
      rw [← isotropicStableKernel_of_lt_two hαlt hC]
      exact (isotropicStableKernel_pos hα0 hαlt.le hC 0 x).ne')
  have hker_lintegral : ENNReal.ofReal (stableTimeOneDensity d α C x) =
      ∫⁻ u in Ioi 0,
        ENNReal.ofReal (gaussianWholeSpaceKernel (2 * u) 0 x * stableSubDensity α C u) := by
    rw [stableTimeOneDensity_of_lt_two hαlt, isotropicStableKernel_of_lt_two hαlt hC,
      ofReal_integral_eq_lintegral_ofReal hint_ker (ae_restrict_of_forall_mem measurableSet_Ioi
        fun u _ ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
          (stableSubDensity_nonneg α C u))]
  have hgauss_ge : ∀ u ∈ Ioc (ε * r ^ 2) (M_up * r ^ 2),
      ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * M_up ^ (-(d : ℝ) / 2) *
        Real.exp (-1 / (4 * ε)) * r ^ (-(d : ℝ))) *
        ENNReal.ofReal (stableSubDensity α C u) ≤
      ENNReal.ofReal (gaussianWholeSpaceKernel (2 * u) 0 x * stableSubDensity α C u) := by
    intro u ⟨hu_lo, hu_hi⟩
    have hu_pos : 0 < u := (mul_pos hε_pos (sq_pos_of_pos hr_pos)).trans hu_lo
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg α C u))
    rw [gaussianWholeSpaceKernel_of_pos (by positivity), zero_sub, TauCeti.heatKernel_neg,
      TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * (2 * u / 2) = 4 * Real.pi * u by ring,
      show -‖x‖ ^ 2 / (4 * (2 * u / 2)) = -(r ^ 2 / (4 * u)) by dsimp [r]; ring,
      Real.mul_rpow (by positivity) hu_pos.le]
    have hu_rpow : (M_up * r ^ 2) ^ (-(d : ℝ) / 2) ≤ u ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hu_pos hu_hi
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
    have hu_rpow_eq : (M_up * r ^ 2) ^ (-(d : ℝ) / 2) = M_up ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) := by
      rw [Real.mul_rpow hM_up_pos.le (sq_nonneg r), ← Real.rpow_two r, ← Real.rpow_mul hr_pos.le]
      congr 2; ring
    have hexp_ge : Real.exp (-1 / (4 * ε)) ≤ Real.exp (-(r ^ 2 / (4 * u))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : r ^ 2 / (4 * u) ≤ 1 / (4 * ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hu_lo]
      have hneg : -(1 / (4 * ε)) ≤ -(r ^ 2 / (4 * u)) := neg_le_neg hdiv
      rwa [show -(1 / (4 * ε)) = -1 / (4 * ε) by ring] at hneg
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * M_up ^ (-(d : ℝ) / 2) *
          Real.exp (-1 / (4 * ε)) * r ^ (-(d : ℝ))
        = (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((M_up * r ^ 2) ^ (-(d : ℝ) / 2)) *
            Real.exp (-1 / (4 * ε)) := by rw [hu_rpow_eq]; ring
      _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) *
            Real.exp (-(r ^ 2 / (4 * u))) := by
          gcongr
  have hfin_ineq : ENNReal.ofReal (c₀ * r ^ (-(d : ℝ) - α)) ≤
      ENNReal.ofReal (stableTimeOneDensity d α C x) := by
    rw [hker_lintegral]
    have hsub_Ioi : Ioc (ε * r ^ 2) (M_up * r ^ 2) ⊆ Ioi 0 :=
      fun u hu ↦ (mul_pos hε_pos (sq_pos_of_pos hr_pos)).trans hu.1
    calc ENNReal.ofReal (c₀ * r ^ (-(d : ℝ) - α))
        = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * M_up ^ (-(d : ℝ) / 2) *
            Real.exp (-1 / (4 * ε)) * r ^ (-(d : ℝ))) *
            ENNReal.ofReal ((C / 8) * r ^ (-α)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [c₀]
          have hr_add : r ^ (-(d : ℝ) - α) = r ^ (-(d : ℝ)) * r ^ (-α) := by
            rw [← Real.rpow_add hr_pos]; rfl
          rw [hr_add]; ring
      _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * M_up ^ (-(d : ℝ) / 2) *
            Real.exp (-1 / (4 * ε)) * r ^ (-(d : ℝ))) *
            ∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2), ENNReal.ofReal (stableSubDensity α C u) := by
          gcongr
      _ = ∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2),
            ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * M_up ^ (-(d : ℝ) / 2) *
              Real.exp (-1 / (4 * ε)) * r ^ (-(d : ℝ))) *
              ENNReal.ofReal (stableSubDensity α C u) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ u in Ioc (ε * r ^ 2) (M_up * r ^ 2),
            ENNReal.ofReal (gaussianWholeSpaceKernel (2 * u) 0 x * stableSubDensity α C u) :=
          setLIntegral_mono' measurableSet_Ioc hgauss_ge
      _ ≤ ∫⁻ u in Ioi 0,
            ENNReal.ofReal (gaussianWholeSpaceKernel (2 * u) 0 x * stableSubDensity α C u) :=
          lintegral_mono_set hsub_Ioi
  exact (ENNReal.ofReal_le_ofReal_iff (stableTimeOneDensity_nonneg d α C x)).mp hfin_ineq

private lemma volume_ball_ge_cube {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (((2 / √(d : ℝ)) ^ d) * r ^ d) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  set a : ℝ := r / √(d : ℝ)
  have ha_pos : 0 < a := div_pos hr (Real.sqrt_pos.mpr hd_pos)
  have hsub : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Icc (-a) a) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    rw [← Real.sqrt_sq hr.le]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin d, ‖x j‖ ^ 2
        ≤ ∑ _j : Fin d, a ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj : |x j| ≤ a := abs_le.mpr (hx j (mem_univ j))
          rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq.mpr (by rwa [abs_of_pos ha_pos])
      _ = (d : ℝ) * a ^ 2 := by simp
      _ = r ^ 2 := by
          dsimp [a]; rw [div_pow, Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  calc ENNReal.ofReal (((2 / √(d : ℝ)) ^ d) * r ^ d)
      = ENNReal.ofReal ((2 * a) ^ d) := by
        congr 1; dsimp [a]; rw [← mul_pow]; congr 1; ring
    _ = ∏ _j : Fin d, ENNReal.ofReal (2 * a) := by
        rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]
    _ = volume (Set.univ.pi fun _ : Fin d ↦ Icc (-a) a) := by
        rw [volume_pi_pi]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [Real.volume_Icc]; congr 1; ring
    _ = volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Icc (-a) a)) :=
        (hmp.measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet).symm
    _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := measure_mono hsub

/-- **Kernel spatial-bound counterexample for `β > d + 1`**: for any `[NeZero d]`, `α ∈ (0, 2)`,
isotropic `α`-stable Lévy process `X` in `EuclideanSpace ℝ (Fin d)`, exponent `(d : ℝ) + 1 < β`,
and nonzero `δ`, for every `B : ℝ` there exists `τ ∈ Ioc 0 (min ‖δ‖ (‖δ‖ ^ α))` such that
`ENNReal.ofReal B < graphDiffKernel P X β (WithLp.toLp 2 (τ, δ))`. In particular, no finite
quantity depending only on `δ` can bound `graphDiffKernel` on `0 < |τ| ≤ ‖δ‖` (`α ≤ 1`) or
`0 < |τ| ≤ ‖δ‖ ^ α` (`1 ≤ α`). -/
theorem not_exists_graphDiffKernel_delta_bound_of_gt {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C β : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hαlt : α < 2) (hβ : (d : ℝ) + 1 < β)
    {δ : EuclideanSpace ℝ (Fin d)} (hδ0 : 0 < ‖δ‖) (B : ℝ) :
    ∃ τ ∈ Ioc 0 (min ‖δ‖ (‖δ‖ ^ α)),
      ENNReal.ofReal B < graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) := by
  have hα0 := hX.alpha_pos; have hC := hX.scale_pos
  have hβ0 : 0 < β := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨c₀, hc₀, R₀, hR₀, hp_ge⟩ := exists_stableTimeOneDensity_ge_norm_rpow d hα0 hαlt hC
  -- For `0 < τ ≤ min ‖δ‖ (‖δ‖ ^ α)` with `|τ|^(-1/α) ‖δ‖ ≥ 2 R₀` and `τ ≤ ‖δ‖ / 2`,
  -- every `x` with `‖x + δt‖ ≤ rτ` satisfies `R₀ ≤ ‖x‖ ≤ (3 / 2) * |τ|^(-1/α) * ‖δ‖`.
  set τ_max : ℝ := min (min ‖δ‖ (‖δ‖ ^ α)) (min (‖δ‖ / 2) ((‖δ‖ / (2 * R₀)) ^ α))
  have hτ_max_pos : 0 < τ_max := by
    dsimp [τ_max]
    refine lt_min (lt_min hδ0 (Real.rpow_pos_of_pos hδ0 _))
      (lt_min (half_pos hδ0) (Real.rpow_pos_of_pos (by positivity) _))
  -- Lower bound constant `A₀ > 0` such that for `0 < τ ≤ τ_max`,
  -- `graphDiffKernel P X β (τ, δ) ≥ ENNReal.ofReal (A₀ * τ ^ ((d : ℝ) + 1 - β))`
  set A₀ : ℝ := c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * (2 : ℝ) ^ (-β / 2) *
    ((2 / √(d : ℝ)) ^ d) * ‖δ‖ ^ (-(d : ℝ) - α)
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
  have hker_ge : ∀ τ ∈ Ioc 0 τ_max,
      ENNReal.ofReal (A₀ * τ ^ ((d : ℝ) + 1 - β)) ≤
        graphDiffKernel P X β (WithLp.toLp 2 (τ, δ)) := by
    intro τ ⟨hτ_pos, hτ_le⟩
    have habs : |τ| = τ := abs_of_pos hτ_pos
    have hτ_pos' : 0 < |τ| := by rw [habs]; exact hτ_pos
    rw [graphDiffKernel_eq_rescaled hX β hτ_pos' δ]
    set rτ : ℝ := τ ^ (1 - 1 / α)
    set rδ : ℝ := τ ^ (-(1 / α)) * ‖δ‖
    set δt : EuclideanSpace ℝ (Fin d) := τ ^ (-(1 / α)) • δ
    have hrτ_pos : 0 < rτ := Real.rpow_pos_of_pos hτ_pos _
    have hrδ_pos : 0 < rδ := mul_pos (Real.rpow_pos_of_pos hτ_pos _) hδ0
    have hτ_half : τ ≤ ‖δ‖ / 2 := hτ_le.trans (( min_le_right _ _).trans (min_le_left _ _))
    have hτ_R0 : τ ≤ (‖δ‖ / (2 * R₀)) ^ α :=
      hτ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrτ_le_half : rτ ≤ rδ / 2 := by
      dsimp [rτ, rδ]
      have h1 : τ ^ (1 - 1 / α) = τ * τ ^ (-(1 / α)) := by
        calc τ ^ (1 - 1 / α) = τ ^ (1 + -(1 / α)) := by rw [sub_eq_add_neg]
          _ = τ ^ (1 : ℝ) * τ ^ (-(1 / α)) := Real.rpow_add hτ_pos _ _
          _ = τ * τ ^ (-(1 / α)) := by rw [Real.rpow_one]
      rw [h1]; nlinarith [Real.rpow_pos_of_pos hτ_pos (-(1 / α)), hτ_half]
    have hR0_le_half : R₀ ≤ rδ / 2 := by
      have h1 := Real.rpow_le_rpow hτ_pos.le hτ_R0 (one_div_nonneg.mpr hα0.le)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
      have h2 : 2 * R₀ * τ ^ (1 / α) ≤ ‖δ‖ := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * R₀)).mp h1; linarith
      dsimp [rδ]
      rw [Real.rpow_neg hτ_pos.le]
      have h3 : 2 * R₀ ≤ ‖δ‖ / τ ^ (1 / α) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hτ_pos _)).mpr h2
      have h4 : 2 * R₀ ≤ (τ ^ (1 / α))⁻¹ * ‖δ‖ := by rwa [div_eq_inv_mul] at h3
      linarith
    -- Integrate over the ball `D = {x | ‖x + δt‖ ≤ rτ}`
    let D : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x + δt‖ ≤ rτ}
    have hD_m : MeasurableSet D :=
      measurableSet_le (continuous_id.add continuous_const).norm.measurable measurable_const
    have hsign1 : Real.sign τ = 1 := Real.sign_of_pos hτ_pos
    have hτ_div : τ / |τ| ^ (1 / α) = rτ := by
      rw [habs, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
      dsimp [rτ]
      calc τ * τ ^ (-(1 / α)) = τ ^ (1 : ℝ) * τ ^ (-(1 / α)) := by rw [Real.rpow_one]
        _ = τ ^ (1 + -(1 / α)) := (Real.rpow_add hτ_pos _ _).symm
        _ = τ ^ (1 - 1 / α) := by rw [← sub_eq_add_neg]
    have hpt_D : ∀ x ∈ D,
        ENNReal.ofReal ((2 : ℝ) ^ (-β / 2) * rτ ^ (-β) *
          (c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * rδ ^ (-(d : ℝ) - α))) ≤
          edist (WithLp.toLp 2 (τ / |τ| ^ (1 / α),
            Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) *
          ENNReal.ofReal (stableTimeOneDensity d α C x) := by
      intro x hx
      have hx_le : ‖x + δt‖ ≤ rτ := hx
      have hδt_norm : ‖δt‖ = rδ := by
        dsimp [δt, rδ]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le _)]
      have hx_lo : R₀ ≤ ‖x‖ := by
        have htri := norm_add_le (x + δt) (-x)
        rw [add_neg_cancel_comm, hδt_norm, norm_neg] at htri
        linarith
      have hx_hi : ‖x‖ ≤ (3 / 2 : ℝ) * rδ := by
        have htri := norm_add_le (x + δt) (-δt)
        rw [add_neg_cancel_right, norm_neg, hδt_norm] at htri
        linarith
      have hp_x : c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * rδ ^ (-(d : ℝ) - α) ≤
          stableTimeOneDensity d α C x := by
        calc c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * rδ ^ (-(d : ℝ) - α)
            = c₀ * ((3 / 2 : ℝ) * rδ) ^ (-(d : ℝ) - α) := by
              rw [Real.mul_rpow (by positivity) hrδ_pos.le]; ring
          _ ≤ c₀ * ‖x‖ ^ (-(d : ℝ) - α) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (hR₀.trans_le hx_lo) hx_hi (by linarith)) hc₀.le
          _ ≤ stableTimeOneDensity d α C x := hp_ge x hx_lo
      have hed_x : ENNReal.ofReal ((2 : ℝ) ^ (-β / 2) * rτ ^ (-β)) ≤
          edist (WithLp.toLp 2 (τ / |τ| ^ (1 / α),
            Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) := by
        rw [hτ_div, hsign1, one_smul, habs]
        change ENNReal.ofReal ((2 : ℝ) ^ (-β / 2) * rτ ^ (-β)) ≤
          edist (WithLp.toLp 2 (rτ, x + δt)) 0 ^ (-β)
        have hnorm_pos : 0 < ‖WithLp.toLp 2 (rτ, x + δt)‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          exact Real.sqrt_pos.mpr
            (add_pos_of_pos_of_nonneg (by simp [sq_pos_of_pos hrτ_pos]) (sq_nonneg _))
        have hnorm_le : ‖WithLp.toLp 2 (rτ, x + δt)‖ ≤ √2 * rτ := by
          rw [WithLp.prod_norm_eq_of_L2, ← Real.sqrt_sq hrτ_pos.le, ← Real.sqrt_mul zero_le_two]
          refine Real.sqrt_le_sqrt ?_
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
          have hsq : ‖x + δt‖ ^ 2 ≤ rτ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (x + δt)]) hx_le
          rw [Real.sq_sqrt (sq_nonneg rτ)]
          linarith
        rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_pos hnorm_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (2 : ℝ) ^ (-β / 2) * rτ ^ (-β)
            = (√2 * rτ) ^ (-β) := by
              rw [Real.mul_rpow (Real.sqrt_nonneg 2) hrτ_pos.le,
                Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
              congr 2; ring
          _ ≤ ‖WithLp.toLp 2 (rτ, x + δt)‖ ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (neg_nonpos.mpr hβ0.le)
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' hed_x (ENNReal.ofReal_le_ofReal hp_x)
    have hvol_D : ENNReal.ofReal (((2 / √(d : ℝ)) ^ d) * rτ ^ d) ≤ volume D := by
      have htrans : volume D = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rτ) := by
        rw [← setLIntegral_one (μ := volume), ← setLIntegral_one (μ := volume),
          ← lintegral_indicator hD_m,
          ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        have htr := lintegral_add_right_eq_self (μ := volume)
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rτ).indicator (fun _ ↦ (1 : ℝ≥0∞)) y)
          δt
        refine (lintegral_congr fun x ↦ ?_).trans htr
        by_cases hx : ‖x + δt‖ ≤ rτ
        · have hy : x + δt ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rτ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx
          rw [indicator_of_mem hx, indicator_of_mem hy]
        · have hy : x + δt ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rτ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx
          rw [indicator_of_notMem hx, indicator_of_notMem hy]
      rw [htrans]
      exact volume_ball_ge_cube hrτ_pos
    calc ENNReal.ofReal (A₀ * τ ^ ((d : ℝ) + 1 - β))
        = ENNReal.ofReal (|τ| ^ (-β / α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-β / 2) * rτ ^ (-β) *
              (c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * rδ ^ (-(d : ℝ) - α))) *
              ENNReal.ofReal (((2 / √(d : ℝ)) ^ d) * rτ ^ d)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [habs]
          dsimp [A₀, rτ, rδ]
          rw [Real.mul_rpow (by positivity) hδ0.le, ← Real.rpow_mul hτ_pos.le,
            ← Real.rpow_mul hτ_pos.le, ← Real.rpow_natCast (τ ^ (1 - 1 / α)) d,
            ← Real.rpow_mul hτ_pos.le]
          have hpow_combine : τ ^ (-β / α) * (τ ^ ((1 - 1 / α) * -β) *
              (τ ^ (-(1 / α) * (-(d : ℝ) - α)) * τ ^ ((1 - 1 / α) * (d : ℝ)))) =
              τ ^ ((d : ℝ) + 1 - β) := by
            rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]
            congr 1; field_simp [hα0.ne']; ring
          calc c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * (2 : ℝ) ^ (-β / 2) *
                (2 / √(d : ℝ)) ^ d * ‖δ‖ ^ (-(d : ℝ) - α) * τ ^ ((d : ℝ) + 1 - β)
              = c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * (2 : ℝ) ^ (-β / 2) *
                  (2 / √(d : ℝ)) ^ d * ‖δ‖ ^ (-(d : ℝ) - α) *
                  (τ ^ (-β / α) * (τ ^ ((1 - 1 / α) * -β) *
                    (τ ^ (-(1 / α) * (-(d : ℝ) - α)) * τ ^ ((1 - 1 / α) * (d : ℝ))))) := by
                rw [hpow_combine]
            _ = _ := by ring
      _ ≤ ENNReal.ofReal (|τ| ^ (-β / α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-β / 2) * rτ ^ (-β) *
              (c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * rδ ^ (-(d : ℝ) - α))) * volume D) := by
          gcongr
      _ = ENNReal.ofReal (|τ| ^ (-β / α)) *
            ∫⁻ _x in D, ENNReal.ofReal ((2 : ℝ) ^ (-β / 2) * rτ ^ (-β) *
              (c₀ * (3 / 2 : ℝ) ^ (-(d : ℝ) - α) * rδ ^ (-(d : ℝ) - α))) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (|τ| ^ (-β / α)) *
            ∫⁻ x in D, edist (WithLp.toLp 2 (τ / |τ| ^ (1 / α),
              Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) *
              ENNReal.ofReal (stableTimeOneDensity d α C x) :=
          mul_le_mul_right (setLIntegral_mono' hD_m hpt_D) _
      _ ≤ ENNReal.ofReal (|τ| ^ (-β / α)) *
            ∫⁻ x, edist (WithLp.toLp 2 (τ / |τ| ^ (1 / α),
              Real.sign τ • x + |τ| ^ (-(1 / α)) • δ)) 0 ^ (-β) *
              ENNReal.ofReal (stableTimeOneDensity d α C x) :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  -- Since `d + 1 - β < 0`, choose `τ ∈ (0, τ_max]` so small that `A₀ * τ ^ (d + 1 - β) > max B 1`
  set γ : ℝ := β - ((d : ℝ) + 1)
  have hγ_pos : 0 < γ := sub_pos.mpr hβ
  set M_target : ℝ := max B 1 + 1
  have hM_pos : 0 < M_target := by dsimp [M_target]; positivity
  set τ₀ : ℝ := min τ_max ((A₀ / M_target) ^ (1 / γ))
  have hτ₀_pos : 0 < τ₀ := lt_min hτ_max_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hτ₀_mem : τ₀ ∈ Ioc 0 (min ‖δ‖ (‖δ‖ ^ α)) :=
    ⟨hτ₀_pos, (min_le_left _ _).trans (min_le_left _ _)⟩
  refine ⟨τ₀, hτ₀_mem, ?_⟩
  have hgt_B : B < A₀ * τ₀ ^ ((d : ℝ) + 1 - β) := by
    have hτ₀_le : τ₀ ≤ (A₀ / M_target) ^ (1 / γ) := min_le_right _ _
    have hpow_ge : ((A₀ / M_target) ^ (1 / γ)) ^ (-γ) ≤ τ₀ ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hτ₀_pos hτ₀_le (neg_nonpos.mpr hγ_pos.le)
    have hpow_eq : A₀ * ((A₀ / M_target) ^ (1 / γ)) ^ (-γ) = M_target := by
      rw [← Real.rpow_mul (by positivity),
        show (1 / γ) * (-γ) = -1 by field_simp [hγ_pos.ne'], Real.rpow_neg_one]
      field_simp [hA₀_pos.ne', hM_pos.ne']
    have hge_M : M_target ≤ A₀ * τ₀ ^ ((d : ℝ) + 1 - β) := by
      rw [show (d : ℝ) + 1 - β = -γ by dsimp [γ]; ring]
      exact hpow_eq.symm.trans_le (mul_le_mul_of_nonneg_left hpow_ge hA₀_pos.le)
    have hBM : B < M_target := by dsimp [M_target]; linarith [le_max_left B 1]
    exact hBM.trans_le hge_M
  have hpos_rhs : 0 < A₀ * τ₀ ^ ((d : ℝ) + 1 - β) :=
    mul_pos hA₀_pos (Real.rpow_pos_of_pos hτ₀_pos _)
  exact ((ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hgt_B).trans_le
    (hker_ge τ₀ ⟨hτ₀_pos, min_le_left _ _⟩)

/-- Concrete genuine-carrier counterexample on `canonicalStableProcess d α` (`0 < α < 2`,
`[NeZero d]`), refuting the unguarded `(eq:Kernel_delta)` bound for `β > d + 1`. -/
theorem canonicalStableProcess_kernel_estimate_counterexample (d : ℕ) [NeZero d]
    {α β : ℝ} (hα0 : 0 < α) (hαlt : α < 2) (hβ : (d : ℝ) + 1 < β) :
    let δ₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 / 2)
    0 < ‖δ₀‖ ∧ ‖δ₀‖ ≤ 1 ∧
      ¬ ∃ B : ℝ, ∀ τ ∈ Ioc 0 (min ‖δ₀‖ (‖δ₀‖ ^ α)),
        graphDiffKernel (stablePathMeasure d α 0) (canonicalStableProcess d α) β
          (WithLp.toLp 2 (τ, δ₀)) ≤ ENNReal.ofReal B := by
  intro δ₀
  have hnorm : ‖δ₀‖ = 1 / 2 := by
    dsimp [δ₀]; rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hδ0 : 0 < ‖δ₀‖ := by rw [hnorm]; norm_num
  have hδ1 : ‖δ₀‖ ≤ 1 := by rw [hnorm]; norm_num
  refine ⟨hδ0, hδ1, ?_⟩
  rintro ⟨B, hB⟩
  have hX := isIsotropicStableLevyProcess_canonicalStableProcess (d := d) hα0 hαlt.le
  obtain ⟨τ, hτ_mem, hgt⟩ := not_exists_graphDiffKernel_delta_bound_of_gt hX hαlt hβ hδ0 B
  exact not_lt_of_ge (hB τ hτ_mem) hgt

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity check on `canonicalStableProcess d α` (`[NeZero d]`, `α ∈ (0, 2]`) over `T = [0, 1]`
with zero drift `f = 0`, confirming that all hypotheses of `thm_graph_energy_estimates` are
jointly inhabited on a genuine probability space. -/
theorem canonicalStableProcess_graphOn_lower_bound_witness (d : ℕ) [NeZero d] {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    let f0 : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
    IsProbabilityMeasure (stablePathMeasure d α 0) ∧
    (α ≤ 1 → ∀ᵐ ω ∂(stablePathMeasure d α 0),
      parabolicHausdorffDim d 1 (graphOn f0 (Icc 0 1)) ≤
        dimH (graphOn (fun t ↦ canonicalStableProcess d α t ω + f0 t) (Icc 0 1))) ∧
    (1 ≤ α → ∀ᵐ ω ∂(stablePathMeasure d α 0),
      min (parabolicHausdorffDim d α (graphOn f0 (Icc 0 1))).toReal
        ((1 / α) * (parabolicHausdorffDim d α (graphOn f0 (Icc 0 1))).toReal + (1 - 1 / α) * d) ≤
        (dimH (graphOn (fun t ↦ canonicalStableProcess d α t ω + f0 t) (Icc 0 1))).toReal) := by
  intro f0
  have hX := isIsotropicStableLevyProcess_canonicalStableProcess (d := d) hα0 hα2
  have hT : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hT0 : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hf_bd : ∀ t ∈ Icc (0 : ℝ) 1, dist (f0 t) (0 : EuclideanSpace ℝ (Fin d)) ≤ 1 / 2 := by
    intro _ _; simp [f0]
  have hmain := thm_graph_energy_estimates hX measurable_const hT hT0 hf_bd
  exact ⟨hX.isLevyProcess.isProbabilityMeasure, hmain.1, hmain.2⟩

end Papers.arxiv_2312_13800
