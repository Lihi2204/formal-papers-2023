module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanrui Pang, Siming Liu, Rong Liu, "Orbits
   of charged particles with an azimuthal initial velocity in a dipole magnetic field",
   arXiv:2302.07075 (v1), https://arxiv.org/abs/2302.07075. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07075.DipoleDynamics
public import Papers.arxiv_2302_07075.OpenPeriodicOrbits

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Vacuity Witnesses and Global Equatorial Escape Counterexample

Constructs concrete non-static periodic and Størmer open-orbit trajectories under standard Lean
axioms:

* `harmonicPlanarSystem`, `harmonicOrbit_symmetric_open_periodic`: explicit non-static symmetric
  open periodic orbit `(z(t), \rho(t)) = (\cos t, 1)` of minimum positive period `2\pi` for a
  planar harmonic oscillator, witnessing joint satisfiability of `SecondOrderPlanarSystem`,
  `IsTrajectory`, `IsOpenOrbit`, `IsMinPosPeriod`, `IsOpenPeriodicOrbit`, and
  `IsSymmetricOpenPeriodicOrbit`.
* `stormer_radial_threshold_witness`: global Størmer open orbit `(z(t), \rho(t))` launched from
  rest at `(0, 3)` (energy `H_0 = 2/81`), proved via iterative Picard–Lindelöf extension and
  energy conservation, witnessing non-vacuity of `stormer_radial_threshold_counterexample`,
  `\dot{r}(0) = 0`, `\dot{r}(t) > 0` for `t > 0`, and `\dot{r}(t) < 0` with `r(t) > (4 H_0)^{-1/3}`
  for all `t < 0`.

## Source correspondence

* `apssamp.tex`, Section III (`\label{proof}`): `harmonicPlanarSystem`,
  `harmonicOrbit_symmetric_open_periodic`.
* `apssamp.tex`, Section IV (`\label{results}`, line 505): `stormer_radial_threshold_witness`.

## Formalization notes

* `stormer_radial_threshold_witness`: exhibits an actual global Størmer open orbit with
  `(z(0), \rho(0)) = (0, 3)` where `r(t) \ge 3 > (4 H_0)^{-1/3}` for all `t`, `\dot{r}(0) = 0`,
  and `\dot{r}(t) < 0` for all `t < 0` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2302_07075

open scoped Topology

/-! ### Non-Vacuity of Symmetric Open Periodic Orbits (Harmonic Oscillator Witness) -/

/-- Planar harmonic oscillator system `\ddot{z} = -z`, `\ddot{\rho} = -(\rho - 1)` on
`\mathbb{R}^2`, satisfying equatorial reflection symmetry. -/
def harmonicPlanarSystem : SecondOrderPlanarSystem where
  f := fun z _ ↦ -z
  g := fun _ ρ ↦ -(ρ - 1)
  domain := Set.univ
  domain_open := isOpen_univ
  domain_symm := fun _ ↦ Set.mem_univ _
  f_contDiff := contDiff_fst.neg.contDiffOn
  g_contDiff := (contDiff_snd.sub contDiff_const).neg.contDiffOn
  f_odd := fun _ ↦ rfl
  g_even := fun _ ↦ rfl

@[simp]
lemma harmonicPlanarSystem_f (z ρ : ℝ) : harmonicPlanarSystem.f z ρ = -z := by
  unfold harmonicPlanarSystem; rfl

@[simp]
lemma harmonicPlanarSystem_g (z ρ : ℝ) : harmonicPlanarSystem.g z ρ = -(ρ - 1) := by
  unfold harmonicPlanarSystem; rfl

@[simp]
lemma harmonicPlanarSystem_domain : harmonicPlanarSystem.domain = Set.univ := by
  unfold harmonicPlanarSystem; rfl

/-- The trajectory `(z(t), \rho(t)) = (\cos t, 1)` is a non-static symmetric open periodic orbit
of `harmonicPlanarSystem` with minimum positive period `2\pi`. -/
theorem harmonicOrbit_symmetric_open_periodic :
    harmonicPlanarSystem.IsSymmetricOpenPeriodicOrbit
      (fun t : ℝ ↦ Real.cos t) (fun _ : ℝ ↦ (1 : ℝ)) (2 * Real.pi) := by
  have hdz : deriv (fun t : ℝ ↦ Real.cos t) = fun t : ℝ ↦ -Real.sin t :=
    funext fun t ↦ (Real.hasDerivAt_cos t).deriv
  have hdρ : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) :=
    funext fun t ↦ deriv_const t (1 : ℝ)
  have htraj : harmonicPlanarSystem.IsTrajectory
      (fun t : ℝ ↦ Real.cos t) (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine SecondOrderPlanarSystem.IsTrajectory.mk ?_ ?_ ?_ ?_ (fun _ ↦ Set.mem_univ _)
    · intro t
      rw [hdz]
      exact Real.hasDerivAt_cos t
    · intro t
      rw [hdρ]
      exact hasDerivAt_const t (1 : ℝ)
    · intro t
      rw [hdz, harmonicPlanarSystem_f]
      exact (Real.hasDerivAt_sin t).neg
    · intro t
      rw [hdρ, harmonicPlanarSystem_g, sub_self, neg_zero]
      exact hasDerivAt_const t (0 : ℝ)
  have hopen : harmonicPlanarSystem.IsOpenOrbit
      (fun t : ℝ ↦ Real.cos t) (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (harmonicPlanarSystem.isOpenOrbit_iff _ _).mpr ⟨htraj, ?_, ?_⟩
    · rw [hdz]
      dsimp only
      rw [Real.sin_zero, neg_zero]
    · rw [hdρ]
  have hper_z : Function.Periodic (fun t : ℝ ↦ Real.cos t) (2 * Real.pi) :=
    fun t ↦ Real.cos_add_two_pi t
  have hper_ρ : Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) (2 * Real.pi) := fun _ ↦ rfl
  have hmin : IsMinPosPeriod (fun t : ℝ ↦ Real.cos t) (fun _ : ℝ ↦ (1 : ℝ)) (2 * Real.pi) := by
    refine (isMinPosPeriod_iff _ _ _).mpr ⟨by positivity, hper_z, hper_ρ, ?_⟩
    intro T' hT' hz' _
    have hcos : Real.cos T' = 1 := by
      have h1 := hz' 0
      dsimp only at h1
      rw [zero_add, Real.cos_zero] at h1
      exact h1
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff T').mp hcos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra hle
      push Not at hle
      have hnonpos : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
      linarith
    have hnz : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have hn_int : (1 : ℤ) ≤ n := by omega
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_int
    nlinarith [Real.pi_pos]
  refine (harmonicPlanarSystem.isSymmetricOpenPeriodicOrbit_iff _ _ _).mpr
    ⟨(harmonicPlanarSystem.isOpenPeriodicOrbit_iff _ _ _).mpr ⟨hopen, hmin⟩, ?_, rfl⟩
  have hhalf : (2 * Real.pi) / 2 = Real.pi := by ring
  rw [hhalf, Real.cos_zero, Real.cos_pi, neg_neg]

/-! ### Global Equatorial Størmer Orbit Witness from `(0, 3)` -/

private noncomputable def radialField (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, stormerForceRho 0 x.1)

private lemma stormerForceRho_zero_eq {ρ : ℝ} (hρ : 0 < ρ) :
    stormerForceRho 0 ρ = (1 / ρ ^ 2 - 2 / ρ ^ 3) * (1 / ρ - 1 / ρ ^ 2) := by
  rw [stormerForceRho_def]
  have h3 : ((0 : ℝ) ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) = ρ ^ 3 := by
    rw [zero_pow (by norm_num), zero_add, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  have h5 : ((0 : ℝ) ^ 2 + ρ ^ 2) ^ ((5 : ℝ) / 2) = ρ ^ 5 := by
    rw [zero_pow (by norm_num), zero_add, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  rw [h3, h5]
  field_simp [hρ.ne']
  ring

private lemma radialField_norm_le_one {x : ℝ × ℝ} (hx₁ : 9 / 4 ≤ x.1) (hx₂ : |x.2| ≤ 1) :
    ‖radialField x‖ ≤ 1 := by
  have hρ_pos : 0 < x.1 := by linarith
  rw [radialField, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  refine ⟨hx₂, ?_⟩
  rw [stormerForceRho_zero_eq hρ_pos]
  have hu_pos : 0 < 1 / x.1 := one_div_pos.mpr hρ_pos
  have hu_le : 1 / x.1 ≤ 4 / 9 := by rw [div_le_div_iff₀ hρ_pos (by norm_num)]; linarith
  have hu2_pos : 0 < 1 / x.1 ^ 2 := one_div_pos.mpr (pow_pos hρ_pos 2)
  have hu2_le : 1 / x.1 ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hρ_pos 2)]; nlinarith
  have hu3_pos : 0 < 2 / x.1 ^ 3 := div_pos (by norm_num) (pow_pos hρ_pos 3)
  have hu3_le : 2 / x.1 ^ 3 ≤ 1 := by rw [div_le_one (pow_pos hρ_pos 3)]; nlinarith
  have ha : |1 / x.1 ^ 2 - 2 / x.1 ^ 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |1 / x.1 - 1 / x.1 ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul]
  calc |1 / x.1 ^ 2 - 2 / x.1 ^ 3| * |1 / x.1 - 1 / x.1 ^ 2| ≤ 1 * 1 :=
        mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma stormerForceRho_zero_lipschitz {ρ₁ ρ₂ : ℝ} (h₁ : 9 / 4 ≤ ρ₁) (h₂ : 9 / 4 ≤ ρ₂) :
    |stormerForceRho 0 ρ₁ - stormerForceRho 0 ρ₂| ≤ 25 * |ρ₁ - ρ₂| := by
  have hρ₁ : 0 < ρ₁ := by linarith
  have hρ₂ : 0 < ρ₂ := by linarith
  rw [stormerForceRho_zero_eq hρ₁, stormerForceRho_zero_eq hρ₂]
  set u := 1 / ρ₁
  set v := 1 / ρ₂
  have hu_nonneg : 0 ≤ u := (one_div_pos.mpr hρ₁).le
  have hv_nonneg : 0 ≤ v := (one_div_pos.mpr hρ₂).le
  have hu_le : u ≤ 1 := by dsimp [u]; rw [div_le_one hρ₁]; linarith
  have hv_le : v ≤ 1 := by dsimp [v]; rw [div_le_one hρ₂]; linarith
  have huv_eq :
      (1 / ρ₁ ^ 2 - 2 / ρ₁ ^ 3) * (1 / ρ₁ - 1 / ρ₁ ^ 2) -
          (1 / ρ₂ ^ 2 - 2 / ρ₂ ^ 3) * (1 / ρ₂ - 1 / ρ₂ ^ 2) =
        (u - v) * ((u ^ 2 + u * v + v ^ 2) -
          3 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) +
          2 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)) := by
    dsimp [u, v]
    ring
  rw [huv_eq, abs_mul]
  have hsum2 : |u ^ 2 + u * v + v ^ 2| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu_nonneg hu_le
    have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv_nonneg hv_le
    have huv : u * v ≤ 1 := by nlinarith
    linarith
  have hsum3 : |3 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)| ≤ 12 := by
    rw [abs_of_nonneg (by positivity)]
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu_nonneg hu_le
    have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv_nonneg hv_le
    have h1 : u ^ 3 ≤ 1 := pow_le_one₀ hu_nonneg hu_le
    have h2 : u ^ 2 * v ≤ 1 := by nlinarith
    have h3 : u * v ^ 2 ≤ 1 := by nlinarith
    have h4 : v ^ 3 ≤ 1 := pow_le_one₀ hv_nonneg hv_le
    linarith
  have hsum4 : |2 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)| ≤ 10 := by
    rw [abs_of_nonneg (by positivity)]
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu_nonneg hu_le
    have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv_nonneg hv_le
    have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu_nonneg hu_le
    have hv3 : v ^ 3 ≤ 1 := pow_le_one₀ hv_nonneg hv_le
    have h1 : u ^ 4 ≤ 1 := pow_le_one₀ hu_nonneg hu_le
    have h2 : u ^ 3 * v ≤ 1 := by nlinarith
    have h3 : u ^ 2 * v ^ 2 ≤ 1 := by nlinarith
    have h4 : u * v ^ 3 ≤ 1 := by nlinarith
    have h5 : v ^ 4 ≤ 1 := pow_le_one₀ hv_nonneg hv_le
    linarith
  have hcoef : |(u ^ 2 + u * v + v ^ 2) -
      3 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) +
      2 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)| ≤ 25 := by
    have h1 := abs_add_le ((u ^ 2 + u * v + v ^ 2) - 3 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3))
      (2 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4))
    have h2 := abs_sub_le (u ^ 2 + u * v + v ^ 2) 0
      (3 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3))
    rw [sub_zero, zero_sub, abs_neg] at h2
    linarith
  have huv_diff : |u - v| ≤ |ρ₁ - ρ₂| := by
    have heq : u - v = (ρ₂ - ρ₁) / (ρ₁ * ρ₂) := by dsimp [u, v]; field_simp [hρ₁.ne', hρ₂.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hρ₁ hρ₂)]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  calc |u - v| * |(u ^ 2 + u * v + v ^ 2) - 3 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) +
          2 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4)|
      ≤ |ρ₁ - ρ₂| * 25 := mul_le_mul huv_diff hcoef (abs_nonneg _) (by norm_num)
    _ = 25 * |ρ₁ - ρ₂| := by ring

private lemma closedBall_coords {x x₀ : ℝ × ℝ} {r : ℝ} (hx : x ∈ Metric.closedBall x₀ r) :
    |x.1 - x₀.1| ≤ r ∧ |x.2 - x₀.2| ≤ r := by
  have h1 := mem_closedBall_iff_norm.mp hx
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    Prod.fst_sub, Prod.snd_sub] at h1
  exact h1

private lemma radialField_lipschitzOn {x₀ : ℝ × ℝ} (hx₁ : 3 ≤ x₀.1) :
    LipschitzOnWith 25 radialField (Metric.closedBall x₀ (3 / 4)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hxc := closedBall_coords hx
  have hyc := closedBall_coords hy
  have hx1 : 9 / 4 ≤ x.1 := by linarith [(abs_le.mp hxc.1).1]
  have hy1 : 9 / 4 ≤ y.1 := by linarith [(abs_le.mp hyc.1).1]
  have h1 : |x.1 - y.1| ≤ dist x y := le_max_left _ _
  have h2 : |x.2 - y.2| ≤ dist x y := le_max_right _ _
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |x.2 - y.2| |stormerForceRho 0 x.1 - stormerForceRho 0 y.1| ≤ 25 * dist x y
  refine max_le (by linarith [dist_nonneg (x := x) (y := y)]) ?_
  exact (stormerForceRho_zero_lipschitz hx1 hy1).trans (by gcongr)

private lemma radialStep_exists (x₀ : ℝ × ℝ) (hx₁ : 3 ≤ x₀.1) (hx₂ : |x₀.2| ≤ 2 / 9)
    (hE₀ : stormerHamiltonian 0 x₀.1 0 x₀.2 = 2 / 81) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt α (radialField (α t)) (Set.Icc 0 (1 / 2)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        3 ≤ (α t).1 ∧ |(α t).2| ≤ 2 / 9 ∧
          stormerHamiltonian 0 (α t).1 0 (α t).2 = 2 / 81) := by
  have hb : ∀ x ∈ Metric.closedBall x₀ (3 / 4), ‖radialField x‖ ≤ ((1 : NNReal) : ℝ) := by
    intro x hx
    have hxc := closedBall_coords hx
    have h1 : 9 / 4 ≤ x.1 := by linarith [(abs_le.mp hxc.1).1]
    have h2 : |x.2| ≤ 1 := by
      have ha := abs_le.mp hxc.2
      have hb2 := abs_le.mp hx₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact radialField_norm_le_one h1 h2
  have hl : LipschitzOnWith 25 radialField (Metric.closedBall x₀ (3 / 4)) :=
    radialField_lipschitzOn hx₁
  have hm : ((1 : NNReal) : ℝ) * max (1 / 2 - (0 : ℝ)) (0 - 0) ≤
      ((⟨3 / 4, by norm_num⟩ : NNReal) : ℝ) - ((0 : NNReal) : ℝ) := by norm_num
  have hpl : IsPicardLindelof (fun _ ↦ radialField) (tmin := 0) (tmax := 1 / 2)
      ⟨0, by norm_num, by norm_num⟩ x₀ ⟨3 / 4, by norm_num⟩ 0 1 25 :=
    IsPicardLindelof.of_time_independent hb hl hm
  obtain ⟨α, hα0, hαderiv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hαcont : ContinuousOn α (Set.Icc 0 (1 / 2)) :=
    HasDerivWithinAt.continuousOn hαderiv
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), α t ∈ Metric.closedBall x₀ (3 / 4) := by
    by_contra hnot
    push Not at hnot
    set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (1 / 2) | 3 / 4 < dist (α t) x₀}
    obtain ⟨tbad, htbad_mem, htbad_dist⟩ := hnot
    have hbad_gt : 3 / 4 < dist (α tbad) x₀ :=
      lt_of_not_ge (Metric.mem_closedBall.not.mp htbad_dist)
    have hS_ne : S.Nonempty := ⟨tbad, htbad_mem, hbad_gt⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    set ts : ℝ := sInf S
    have hts_mem : ts ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨le_csInf hS_ne fun _ ht ↦ ht.1.1,
       (csInf_le hS_bdd ⟨htbad_mem, hbad_gt⟩).trans htbad_mem.2⟩
    have hts_ge_half : 3 / 4 ≤ dist (α ts) x₀ := by
      by_contra hlt
      push Not at hlt
      have hcont_at : ContinuousWithinAt (fun t ↦ dist (α t) x₀) (Set.Icc 0 (1 / 2)) ts :=
        (hαcont ts hts_mem).dist continuousWithinAt_const
      have hev : ∀ᶠ t in nhdsWithin ts (Set.Icc 0 (1 / 2)), dist (α t) x₀ < 3 / 4 :=
        hcont_at.tendsto (Iio_mem_nhds hlt)
      obtain ⟨U, hU, hltU⟩ := Filter.eventually_iff_exists_mem.mp hev
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      have hts_plus : ts + δ / 2 ≤ sInf S := by
        apply le_csInf hS_ne
        intro t ht
        by_contra hlt_t
        push Not at hlt_t
        have hts_le : ts ≤ t := csInf_le hS_bdd ht
        have hmem_t : t ∈ Metric.ball ts δ ∩ Set.Icc 0 (1 / 2) := by
          refine ⟨Metric.mem_ball.mpr ?_, ht.1⟩
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts_le)]
          linarith
        have hlt_dist := hltU t (hsub hmem_t)
        linarith [ht.2]
      linarith [half_pos hδ]
    have hts_pos : 0 < ts := by
      rcases eq_or_lt_of_le hts_mem.1 with heq | hpos
      · exfalso
        rw [← heq, hα0, dist_self] at hts_ge_half
        linarith
      · exact hpos
    have hball_ts : ∀ t ∈ Set.Icc (0 : ℝ) ts, dist (α t) x₀ ≤ 3 / 4 := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt_ts
      · have hle_pre : ∀ s ∈ Set.Ico (0 : ℝ) ts, dist (α s) x₀ ≤ 3 / 4 := by
          intro s hs
          by_contra hgt
          push Not at hgt
          have hle := csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hts_mem.2⟩, hgt⟩
          linarith [hs.2]
        have hcont_within :
            ContinuousWithinAt (fun s ↦ dist (α s) x₀) (Set.Ico 0 ts) ts :=
          ContinuousWithinAt.mono ((hαcont ts hts_mem).dist continuousWithinAt_const)
            (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hts_mem.2))
        have hmem_cl : ts ∈ closure (Set.Ico (0 : ℝ) ts) := by
          rw [closure_Ico hts_pos.ne]
          exact Set.right_mem_Icc.mpr hts_pos.le
        have hne : (𝓝[Set.Ico (0 : ℝ) ts] ts).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
        exact le_of_tendsto hcont_within.tendsto
          (eventually_nhdsWithin_of_forall fun s hs ↦ hle_pre s hs)
      · by_contra hgt
        push Not at hgt
        have hle := csInf_le hS_bdd ⟨⟨ht.1, hlt_ts.le.trans hts_mem.2⟩, hgt⟩
        linarith
    have hbound : ‖α ts - α 0‖ ≤ 1 * ‖ts - 0‖ := by
      refine (convex_Icc (0 : ℝ) ts).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t (ht : t ∈ Set.Icc (0 : ℝ) ts) ↦
          (hαderiv t ⟨ht.1, ht.2.trans hts_mem.2⟩).mono (Set.Icc_subset_Icc_right hts_mem.2))
        (fun t ht ↦ hb (α t) (Metric.mem_closedBall.mpr (hball_ts t ht)))
        (Set.left_mem_Icc.mpr hts_pos.le) (Set.right_mem_Icc.mpr hts_pos.le)
    rw [hα0, ← dist_eq_norm, Real.norm_eq_abs, sub_zero, abs_of_pos hts_pos] at hbound
    linarith [hts_mem.2]
  have hE_const : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      stormerHamiltonian 0 (α t).1 0 (α t).2 = 2 / 81 := by
    let E : ℝ → ℝ := fun t ↦ stormerHamiltonian 0 (α t).1 0 (α t).2
    have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt E 0 (Set.Icc 0 (1 / 2)) t := by
      intro t ht
      have hxc := closedBall_coords (hball t ht)
      have hρ_gt : 0 < (α t).1 := by linarith [(abs_le.mp hxc.1).1]
      have hd1 : HasDerivWithinAt (fun s ↦ (α s).1) (α t).2 (Set.Icc 0 (1 / 2)) t :=
        (hαderiv t ht).fst
      have hd2 : HasDerivWithinAt (fun s ↦ (α s).2) (stormerForceRho 0 (α t).1)
          (Set.Icc 0 (1 / 2)) t :=
        (hαderiv t ht).snd
      have hkin : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + (α s).2 ^ 2))
          ((α t).2 * stormerForceRho 0 (α t).1) (Set.Icc 0 (1 / 2)) t := by
        convert ((hd2.pow 2).const_add ((0 : ℝ) ^ 2)).const_mul (1 / 2 : ℝ) using 1
        simp only [Nat.cast_ofNat]
        ring
      have hpot : HasDerivWithinAt (fun s ↦ stormerPotential 0 (α s).1)
          (-((α t).2 * stormerForceRho 0 (α t).1)) (Set.Icc 0 (1 / 2)) t := by
        have hcomp :=
          (hasDerivAt_stormerPotential_rho (z := 0) hρ_gt.ne').comp_hasDerivWithinAt t hd1
        have hmul :
            -stormerForceRho 0 (α t).1 * (α t).2 =
              -((α t).2 * stormerForceRho 0 (α t).1) := by
          ring
        rwa [hmul] at hcomp
      have hfun : E = fun s ↦
          (1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + (α s).2 ^ 2) + stormerPotential 0 (α s).1 := by
        ext s; change stormerHamiltonian 0 (α s).1 0 (α s).2 = _; rw [stormerHamiltonian_def]
      rw [hfun]
      convert hkin.add hpot using 1
      ring
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [hα0]; exact hE₀
    · have hslope := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) hpos
        (HasDerivWithinAt.continuousOn fun x hx ↦
          (hE_deriv x ⟨hx.1, hx.2.trans ht.2⟩).mono (Set.Icc_subset_Icc_right ht.2))
        (fun x hx ↦ ((hE_deriv x ⟨hx.1.le, hx.2.le.trans ht.2⟩).mono
          (Set.Icc_subset_Icc_right ht.2)).hasDerivAt
          (Icc_mem_nhds hx.1 hx.2))
      obtain ⟨c, _, hc⟩ := hslope
      have hc' : (E t - E 0) / (t - 0) = 0 := hc.symm
      rw [div_eq_iff (sub_ne_zero.mpr hpos.ne')] at hc'
      have hEt : E t = E 0 := by linarith
      change stormerHamiltonian 0 (α t).1 0 (α t).2 = 2 / 81
      change stormerHamiltonian 0 (α t).1 0 (α t).2 =
        stormerHamiltonian 0 (α 0).1 0 (α 0).2 at hEt
      rw [hEt, hα0]
      exact hE₀
  refine ⟨α, hα0, hαderiv, fun t ht ↦ ?_⟩
  have hEt := hE_const t ht
  have hxc := closedBall_coords (hball t ht)
  have hρ_94 : 9 / 4 ≤ (α t).1 := by linarith [(abs_le.mp hxc.1).1]
  have hρ_pos : 0 < (α t).1 := by linarith
  have hV_nonneg : 0 ≤ stormerPotential 0 (α t).1 := stormerPotential_nonneg 0 (α t).1
  have hp_sq : (α t).2 ^ 2 ≤ 4 / 81 := by rw [stormerHamiltonian_def] at hEt; linarith
  have hp_abs : |(α t).2| ≤ 2 / 9 := by
    have h1 : |(α t).2| ^ 2 ≤ (2 / 9 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    exact (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2
  have hρ_ge3 : 3 ≤ (α t).1 := by
    by_contra hlt
    push Not at hlt
    have hV_gt : 2 / 81 < stormerPotential 0 (α t).1 := by
      rw [stormerPotential_equatorial_eq hρ_pos]
      set ρ := (α t).1
      have hfac : 1 / ρ - 1 / ρ ^ 2 - 2 / 9 = ((3 - ρ) * (2 * ρ - 3)) / (9 * ρ ^ 2) := by
        field_simp [hρ_pos.ne']; ring
      have hnum : 0 < (3 - ρ) * (2 * ρ - 3) := mul_pos (by linarith) (by linarith)
      have hden : 0 < 9 * ρ ^ 2 := by positivity
      have hdiff : 2 / 9 < 1 / ρ - 1 / ρ ^ 2 := by
        have := div_pos hnum hden
        linarith
      nlinarith
    rw [stormerHamiltonian_def] at hEt
    have hkin : 0 ≤ (1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + (α t).2 ^ 2) := by positivity
    linarith
  exact ⟨hρ_ge3, hp_abs, hEt⟩

private structure RadialStep where
  x : ℝ × ℝ
  α : ℝ → ℝ × ℝ
  hx₁ : 3 ≤ x.1
  hx₂ : |x.2| ≤ 2 / 9
  hE : stormerHamiltonian 0 x.1 0 x.2 = 2 / 81
  hα0 : α 0 = x
  hαderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
    HasDerivWithinAt α (radialField (α t)) (Set.Icc 0 (1 / 2)) t
  hαinv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
    3 ≤ (α t).1 ∧ |(α t).2| ≤ 2 / 9 ∧ stormerHamiltonian 0 (α t).1 0 (α t).2 = 2 / 81

private noncomputable def buildRadialSteps : ℕ → RadialStep
  | 0 =>
    let hE₀ : stormerHamiltonian 0 3 0 0 = 2 / 81 := by
      rw [stormerHamiltonian_def, stormerPotential_equatorial_eq (by norm_num)]; norm_num
    let s := Classical.indefiniteDescription _ (radialStep_exists (3, 0) le_rfl (by norm_num) hE₀)
    ⟨(3, 0), s.1, le_rfl, by norm_num, hE₀, s.2.1, s.2.2.1, s.2.2.2⟩
  | n + 1 =>
    let prev := buildRadialSteps n
    let xnext := prev.α (1 / 2)
    let hx := prev.hαinv (1 / 2) ⟨by norm_num, le_rfl⟩
    let s := Classical.indefiniteDescription _ (radialStep_exists xnext hx.1 hx.2.1 hx.2.2)
    ⟨xnext, s.1, hx.1, hx.2.1, hx.2.2, s.2.1, s.2.2.1, s.2.2.2⟩

/-- Existential non-vacuity and global counterexample for `apssamp.tex` Section IV (line 505):
there exists a genuine global Størmer open orbit `(z, \rho)` starting at `(z(0), \rho(0)) = (0, 3)`
with energy `H_0 = 2/81`, satisfying `r(t) \ge 3 > (4 H_0)^{-1/3}` for every `t \in \mathbb{R}`,
yet `\dot{r}(0) = 0` and `\dot{r}(t) < 0` for all `t < 0` (while `\dot{r}(t) > 0` for all
`t > 0`). -/
theorem stormer_radial_threshold_witness :
    ∃ z ρ : ℝ → ℝ, stormerSystem.IsOpenOrbit z ρ ∧ z 0 = 0 ∧ ρ 0 = 3 ∧
      let H₀ := stormerHamiltonian 0 3 0 0
      let r := fun t : ℝ ↦ Real.sqrt (z t ^ 2 + ρ t ^ 2)
      0 < H₀ ∧ (∀ t : ℝ, (4 * H₀) ^ (-(1 : ℝ) / 3) < r t) ∧
        deriv r 0 = 0 ∧ (∀ t : ℝ, t < 0 → deriv r t < 0) ∧ (∀ t : ℝ, 0 < t → 0 < deriv r t) := by
  have hinit_H : stormerHamiltonian 0 3 0 0 = 2 / 81 := by
    rw [stormerHamiltonian_def, stormerPotential_equatorial_eq (by norm_num)]
    norm_num
  let Γ : ℕ → ℝ → ℝ × ℝ := fun n ↦ (buildRadialSteps n).α
  have hΓ_init : ∀ n : ℕ, Γ (n + 1) 0 = Γ n (1 / 2) := fun n ↦ (buildRadialSteps (n + 1)).hα0
  have hΓ_deriv : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (Γ n) (radialField (Γ n t)) (Set.Icc 0 (1 / 2)) t :=
    fun n ↦ (buildRadialSteps n).hαderiv
  have hΓ_inv : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      3 ≤ (Γ n t).1 ∧ |(Γ n t).2| ≤ 2 / 9 ∧
        stormerHamiltonian 0 (Γ n t).1 0 (Γ n t).2 = 2 / 81 :=
    fun n ↦ (buildRadialSteps n).hαinv
  let posFlow : ℝ → ℝ × ℝ := fun t ↦ Γ ⌊2 * t⌋₊ (t - (⌊2 * t⌋₊ : ℝ) / 2)
  have hpos_zero : posFlow 0 = (3, 0) := by
    dsimp [posFlow]
    simp only [mul_zero, Nat.floor_zero, Nat.cast_zero, zero_div, sub_zero]
    exact (buildRadialSteps 0).hα0
  have hpos_on : ∀ m : ℕ, ∀ t ∈ Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2),
      posFlow t = Γ m (t - (m : ℝ) / 2) := by
    intro m t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊2 * (((m : ℝ) + 1) / 2)⌋₊ = m + 1 := by
        have h2 : 2 * (((m : ℝ) + 1) / 2) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h2, Nat.floor_natCast]
      dsimp [posFlow]
      rw [hfl]
      have hsub : ((m : ℝ) + 1) / 2 - ((m + 1 : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
      have hsub' : ((m : ℝ) + 1) / 2 - (m : ℝ) / 2 = 1 / 2 := by ring
      rw [hsub, hsub', hΓ_init m]
    · have hfl : ⌊2 * t⌋₊ = m := by
        rw [Nat.floor_eq_iff (by linarith [ht.1, show (0 : ℝ) ≤ m from Nat.cast_nonneg m])]
        exact ⟨by linarith [ht.1], by linarith⟩
      dsimp [posFlow]
      rw [hfl]
  have hpos_deriv_within : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt posFlow (radialField (posFlow t)) (Set.Ici 0) t := by
    intro t ht
    set m : ℕ := ⌊2 * t⌋₊
    have ht_nonneg : (0 : ℝ) ≤ t := ht
    have hm_le : (m : ℝ) / 2 ≤ t := by
      have := Nat.floor_le (show 0 ≤ 2 * t by linarith)
      linarith
    have hm_lt : t < ((m : ℝ) + 1) / 2 := by
      have := Nat.lt_floor_add_one (2 * t)
      linarith
    have hshift : HasDerivWithinAt (fun s ↦ Γ m (s - (m : ℝ) / 2))
        (radialField (Γ m (t - (m : ℝ) / 2))) (Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) t := by
      have hmaps : Set.MapsTo (fun s : ℝ ↦ s - (m : ℝ) / 2)
          (Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) (Set.Icc 0 (1 / 2)) := fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ s - (m : ℝ) / 2) 1
          (Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) t :=
        ((hasDerivAt_id t).sub_const ((m : ℝ) / 2)).hasDerivWithinAt
      have ht_sub : t - (m : ℝ) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hd_g := (hΓ_deriv m (t - (m : ℝ) / 2) ht_sub).scomp t hd_sub hmaps
      change HasDerivWithinAt (fun s ↦ Γ m (s - (m : ℝ) / 2))
        ((1 : ℝ) • radialField (Γ m (t - (m : ℝ) / 2)))
        (Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) t at hd_g
      rwa [one_smul] at hd_g
    have hcongr : HasDerivWithinAt posFlow (radialField (posFlow t))
        (Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) t := by
      refine (hshift.congr (fun s hs ↦ hpos_on m s hs)
        (hpos_on m t ⟨hm_le, hm_lt.le⟩)).congr_deriv ?_
      rw [hpos_on m t ⟨hm_le, hm_lt.le⟩]
    rcases eq_or_lt_of_le hm_le with heq | hm_lt_left
    · cases hm_eq : m with
      | zero =>
        have ht0 : t = 0 := by rw [← heq, hm_eq]; simp
        subst ht0
        have hmem_nhds : Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2) ∈ 𝓝[≥] (0 : ℝ) := by
          rw [hm_eq]; norm_num; exact Icc_mem_nhdsGE (by norm_num)
        exact hcongr.mono_of_mem_nhdsWithin hmem_nhds
      | succ k =>
        have hright : HasDerivWithinAt posFlow (radialField (posFlow t)) (Set.Ici t) t := by
          have hmem_nhds : Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2) ∈ 𝓝[≥] t := by
            rw [← heq]
            exact Icc_mem_nhdsGE (by linarith)
          exact hcongr.mono_of_mem_nhdsWithin hmem_nhds
        have ht_eq : t = ((k : ℝ) + 1) / 2 := by rw [← heq, hm_eq]; push_cast; ring
        have hshift_left : HasDerivWithinAt (fun s ↦ Γ k (s - (k : ℝ) / 2))
            (radialField (Γ k (t - (k : ℝ) / 2)))
            (Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) t := by
          have hmaps : Set.MapsTo (fun s : ℝ ↦ s - (k : ℝ) / 2)
              (Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) (Set.Icc 0 (1 / 2)) := fun s hs ↦
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ s - (k : ℝ) / 2) 1
              (Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) t :=
            ((hasDerivAt_id t).sub_const ((k : ℝ) / 2)).hasDerivWithinAt
          have ht_sub : t - (k : ℝ) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
            rw [ht_eq]; constructor <;> linarith
          have hd_g := (hΓ_deriv k (t - (k : ℝ) / 2) ht_sub).scomp t hd_sub hmaps
          change HasDerivWithinAt (fun s ↦ Γ k (s - (k : ℝ) / 2))
            ((1 : ℝ) • radialField (Γ k (t - (k : ℝ) / 2)))
            (Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) t at hd_g
          rwa [one_smul] at hd_g
        have hleft_icc : HasDerivWithinAt posFlow (radialField (posFlow t))
            (Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) t := by
          have ht_in : t ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2) := by
            rw [ht_eq]; exact ⟨by linarith, le_rfl⟩
          refine (hshift_left.congr (fun s hs ↦ hpos_on k s hs)
            (hpos_on k t ht_in)).congr_deriv ?_
          rw [hpos_on k t ht_in]
        have hleft : HasDerivWithinAt posFlow (radialField (posFlow t)) (Set.Iic t) t := by
          have hmem_nhds : Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2) ∈ 𝓝[≤] t := by
            rw [ht_eq]; exact Icc_mem_nhdsLE (by linarith)
          exact hleft_icc.mono_of_mem_nhdsWithin hmem_nhds
        have hfull : HasDerivAt posFlow (radialField (posFlow t)) t := by
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
          exact hleft.union hright
        exact hfull.hasDerivWithinAt
    · have hmem : Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2) ∈ 𝓝 t :=
        Icc_mem_nhds hm_lt_left hm_lt
      exact (hcongr.hasDerivAt hmem).hasDerivWithinAt
  have hpos_ge3 : ∀ t ∈ Set.Ici (0 : ℝ), 3 ≤ (posFlow t).1 := by
    intro t ht
    set m : ℕ := ⌊2 * t⌋₊
    have ht_nonneg : (0 : ℝ) ≤ t := ht
    have hm_le : (m : ℝ) / 2 ≤ t := by
      have := Nat.floor_le (show 0 ≤ 2 * t by linarith); linarith
    have hm_lt : t < ((m : ℝ) + 1) / 2 := by
      have := Nat.lt_floor_add_one (2 * t); linarith
    exact (hΓ_inv m (t - (m : ℝ) / 2) ⟨by linarith, by linarith⟩).1
  let ρ : ℝ → ℝ := fun t ↦ (posFlow |t|).1
  let vρ : ℝ → ℝ := fun t ↦ if 0 ≤ t then (posFlow t).2 else -(posFlow (-t)).2
  have hρ_deriv : ∀ t : ℝ, HasDerivAt ρ (vρ t) t := by
    intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hneg_mem : -t ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hlt
      have hd1 : HasDerivWithinAt (fun s ↦ (posFlow s).1) (posFlow (-t)).2 (Set.Ici 0) (-t) :=
        (hpos_deriv_within (-t) hneg_mem.le).fst
      have hd_pos : HasDerivAt (fun s ↦ (posFlow s).1) (posFlow (-t)).2 (-t) :=
        hd1.hasDerivAt (Ici_mem_nhds hneg_mem)
      have hcomp : HasDerivAt (fun s ↦ (posFlow (-s)).1) (-(posFlow (-t)).2) t := by
        have h1 := hd_pos.comp t (hasDerivAt_id t).neg
        change HasDerivAt (fun s ↦ (posFlow (-s)).1) ((posFlow (-t)).2 * -1) t at h1
        rwa [mul_neg, mul_one] at h1
      have hcongr : (fun s ↦ (posFlow (-s)).1) =ᶠ[𝓝 t] ρ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        dsimp [ρ]; rw [abs_of_neg hs]
      have hv : vρ t = -(posFlow (-t)).2 := by dsimp [vρ]; split_ifs with h <;> [linarith; rfl]
      rw [hv]
      exact hcomp.congr_of_eventuallyEq hcongr.symm
    · have hright : HasDerivWithinAt ρ (vρ 0) (Set.Ici 0) 0 := by
        have hv : vρ 0 = (posFlow 0).2 := by
          dsimp [vρ]; split_ifs with h <;> [rfl; exact absurd le_rfl h]
        rw [hv]
        have hd0 : HasDerivWithinAt (fun s ↦ (posFlow s).1) (posFlow 0).2 (Set.Ici 0) 0 :=
          (hpos_deriv_within 0 le_rfl).fst
        exact hd0.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs ↦ by
          dsimp [ρ]; rw [abs_of_nonneg hs]) (by simp [ρ])
      have hleft : HasDerivWithinAt ρ (vρ 0) (Set.Iic 0) 0 := by
        have hv : vρ 0 = 0 := by
          dsimp [vρ]; split_ifs with h <;> [rw [hpos_zero]; exact absurd le_rfl h]
        have hmaps : Set.MapsTo (fun s : ℝ ↦ -s) (Set.Iic 0) (Set.Ici 0) :=
          fun s hs ↦ neg_nonneg.mpr hs
        have hd0_at : HasDerivWithinAt (fun s ↦ (posFlow s).1) (posFlow 0).2 (Set.Ici 0) 0 :=
          (hpos_deriv_within 0 le_rfl).fst
        have hd0 : HasDerivWithinAt (fun s ↦ (posFlow s).1) (posFlow 0).2 (Set.Ici 0) (-0) := by
          rw [neg_zero]; exact hd0_at
        have hd_neg :
            HasDerivWithinAt (fun s ↦ (posFlow (-s)).1) (-(posFlow 0).2) (Set.Iic 0) 0 := by
          have h1 := hd0.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt) hmaps
          change HasDerivWithinAt (fun s ↦ (posFlow (-s)).1)
            ((posFlow 0).2 * -1) (Set.Iic 0) 0 at h1
          rwa [mul_neg, mul_one] at h1
        have hcongr : HasDerivWithinAt ρ (-(posFlow 0).2) (Set.Iic 0) 0 :=
          hd_neg.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs ↦ by
            dsimp [ρ]; rw [abs_of_nonpos hs]) (by simp [ρ])
        have hzero : -(posFlow 0).2 = 0 := by rw [hpos_zero]; norm_num
        rw [hzero] at hcongr
        rwa [hv]
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact hleft.union hright
    · have hd1 : HasDerivWithinAt (fun s ↦ (posFlow s).1) (posFlow t).2 (Set.Ici 0) t :=
        (hpos_deriv_within t hgt.le).fst
      have hd_pos : HasDerivAt (fun s ↦ (posFlow s).1) (posFlow t).2 t :=
        hd1.hasDerivAt (Ici_mem_nhds hgt)
      have hcongr : (fun s ↦ (posFlow s).1) =ᶠ[𝓝 t] ρ := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        dsimp [ρ]; rw [abs_of_pos hs]
      have hv : vρ t = (posFlow t).2 := by dsimp [vρ]; split_ifs with h <;> [rfl; linarith]
      rw [hv]
      exact hd_pos.congr_of_eventuallyEq hcongr.symm
  have hderiv_ρ_eq : deriv ρ = vρ := funext fun t ↦ (hρ_deriv t).deriv
  have hvρ_deriv : ∀ t : ℝ, HasDerivAt vρ (stormerForceRho 0 (ρ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hneg_mem : -t ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hlt
      have hd2 : HasDerivWithinAt (fun s ↦ (posFlow s).2)
          (stormerForceRho 0 (posFlow (-t)).1) (Set.Ici 0) (-t) :=
        (hpos_deriv_within (-t) hneg_mem.le).snd
      have hd_pos : HasDerivAt (fun s ↦ (posFlow s).2) (stormerForceRho 0 (posFlow (-t)).1) (-t) :=
        hd2.hasDerivAt (Ici_mem_nhds hneg_mem)
      have hcomp : HasDerivAt (fun s ↦ -(posFlow (-s)).2)
          (stormerForceRho 0 (posFlow (-t)).1) t := by
        have h1 := (hd_pos.comp t (hasDerivAt_id t).neg).neg
        change HasDerivAt (fun s ↦ -(posFlow (-s)).2)
          (-(stormerForceRho 0 (posFlow (-t)).1 * -1)) t at h1
        rwa [mul_neg, mul_one, neg_neg] at h1
      have hcongr : (fun s ↦ -(posFlow (-s)).2) =ᶠ[𝓝 t] vρ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hns : ¬ (0 : ℝ) ≤ s := not_le.mpr hs
        simp [vρ, hns]
      have heq : (posFlow (-t)).1 = ρ t := by dsimp [ρ]; rw [abs_of_neg hlt]
      rw [← heq]
      exact hcomp.congr_of_eventuallyEq hcongr.symm
    · have hright : HasDerivWithinAt vρ (stormerForceRho 0 (ρ 0)) (Set.Ici 0) 0 := by
        have hd : HasDerivWithinAt (fun s ↦ (posFlow s).2)
            (stormerForceRho 0 (posFlow 0).1) (Set.Ici 0) 0 :=
          (hpos_deriv_within 0 le_rfl).snd
        have heq : (posFlow 0).1 = ρ 0 := by simp [ρ]
        rw [heq] at hd
        exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs ↦ by
          have hs0 : (0 : ℝ) ≤ s := hs
          simp [vρ, hs0])
          (by simp [vρ])
      have hleft : HasDerivWithinAt vρ (stormerForceRho 0 (ρ 0)) (Set.Iic 0) 0 := by
        have hmaps : Set.MapsTo (fun s : ℝ ↦ -s) (Set.Iic 0) (Set.Ici 0) :=
          fun s hs ↦ neg_nonneg.mpr hs
        have hd2_at : HasDerivWithinAt (fun s ↦ (posFlow s).2)
            (stormerForceRho 0 (posFlow 0).1) (Set.Ici 0) 0 :=
          (hpos_deriv_within 0 le_rfl).snd
        have hd2 : HasDerivWithinAt (fun s ↦ (posFlow s).2)
            (stormerForceRho 0 (posFlow 0).1) (Set.Ici 0) (-0) := by
          rw [neg_zero]; exact hd2_at
        have hd := hd2.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt) hmaps
        have hd_neg : HasDerivWithinAt (fun s ↦ -(posFlow (-s)).2)
            (stormerForceRho 0 (posFlow 0).1) (Set.Iic 0) 0 := by
          have h1 := hd.neg
          change HasDerivWithinAt (fun s ↦ -(posFlow (-s)).2)
            (-(stormerForceRho 0 (posFlow 0).1 * -1)) (Set.Iic 0) 0 at h1
          rwa [mul_neg, mul_one, neg_neg] at h1
        have heq : (posFlow 0).1 = ρ 0 := by simp [ρ]
        rw [heq] at hd_neg
        exact hd_neg.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hs_lt
          · simp [vρ, hpos_zero]
          · have hns : ¬ (0 : ℝ) ≤ s := not_le.mpr hs_lt
            simp [vρ, hns])
          (by simp [vρ, hpos_zero])
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact hleft.union hright
    · have hd2 : HasDerivWithinAt (fun s ↦ (posFlow s).2)
          (stormerForceRho 0 (posFlow t).1) (Set.Ici 0) t :=
        (hpos_deriv_within t hgt.le).snd
      have hd_pos : HasDerivAt (fun s ↦ (posFlow s).2) (stormerForceRho 0 (posFlow t).1) t :=
        hd2.hasDerivAt (Ici_mem_nhds hgt)
      have hcongr : (fun s ↦ (posFlow s).2) =ᶠ[𝓝 t] vρ := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        have hs0 : (0 : ℝ) ≤ s := hs.le
        simp [vρ, hs0]
      have heq : (posFlow t).1 = ρ t := by dsimp [ρ]; rw [abs_of_pos hgt]
      rw [← heq]
      exact hd_pos.congr_of_eventuallyEq hcongr.symm
  have htraj : stormerSystem.IsTrajectory (fun _ : ℝ ↦ (0 : ℝ)) ρ := by
    refine SecondOrderPlanarSystem.IsTrajectory.mk ?_ ?_ ?_ ?_ ?_
    · intro t
      rw [deriv_const]
      exact hasDerivAt_const t (0 : ℝ)
    · intro t
      rw [hderiv_ρ_eq]
      exact hρ_deriv t
    · intro t
      have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun s ↦ deriv_const s 0
      rw [hd0, stormerSystem_f, stormerForceZ_def]
      simp only [mul_zero, zero_mul, neg_zero, zero_div]
      exact hasDerivAt_const t (0 : ℝ)
    · intro t
      rw [hderiv_ρ_eq, stormerSystem_g]
      exact hvρ_deriv t
    · intro t
      rw [stormerSystem_domain, mem_stormerDomain_iff]
      have h3 : 3 ≤ ρ t := hpos_ge3 |t| (abs_nonneg t)
      linarith
  have hopen : stormerSystem.IsOpenOrbit (fun _ : ℝ ↦ (0 : ℝ)) ρ := by
    refine (stormerSystem.isOpenOrbit_iff _ _).mpr ⟨htraj, deriv_const 0 (0 : ℝ), ?_⟩
    rw [hderiv_ρ_eq]
    dsimp [vρ]
    split_ifs with h <;> [rw [hpos_zero]; exact absurd le_rfl h]
  have hρ0 : ρ 0 = 3 := by dsimp [ρ]; rw [abs_zero, hpos_zero]
  have hE : ∀ t : ℝ,
      stormerHamiltonian 0 (ρ t) (deriv (fun _ ↦ (0 : ℝ)) t) (deriv ρ t) = 2 / 81 := by
    intro t
    rw [stormerHamiltonian_const htraj t, deriv_const, hρ0, hopen.deriv_rho_zero]
    exact hinit_H
  have h4H_lt3 : (4 * (2 / 81 : ℝ)) ^ (-(1 : ℝ) / 3) < 3 := by
    have hpow : ((4 * (2 / 81 : ℝ)) ^ (-(1 : ℝ) / 3)) ^ 3 = 81 / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have hcube := pow_le_pow_left₀ (by norm_num) hle 3
    linarith
  have h2H_le3 : (2 * (2 / 81 : ℝ)) ^ (-(1 : ℝ) / 3) ≤ 3 := by
    have hpow : ((2 * (2 / 81 : ℝ)) ^ (-(1 : ℝ) / 3)) ^ 3 = 81 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hlt
    push Not at hlt
    have hcube : (3 : ℝ) ^ 3 < ((2 * (2 / 81 : ℝ)) ^ (-(1 : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hdr0 : deriv (fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) 0 = 0 :=
    (stormer_radial_threshold_counterexample).2.2 htraj rfl hρ0 (deriv_const 0 0)
      hopen.deriv_rho_zero
  have hr_eq : (fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) = ρ := by
    ext s
    have h3 : 3 ≤ ρ s := hpos_ge3 |s| (abs_nonneg s)
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by linarith)]
  have hesc := stormer_radial_escape htraj hE (by norm_num)
    (by rw [congrFun hr_eq 0, hρ0]; exact h2H_le3) (by rw [hdr0])
  refine ⟨fun _ ↦ 0, ρ, hopen, rfl, hρ0, ?_, ?_, hdr0, ?_, hesc.1⟩
  · rw [hinit_H]; norm_num
  · intro t
    have h3 : 3 ≤ ρ t := hpos_ge3 |t| (abs_nonneg t)
    dsimp only
    rw [hinit_H, show Real.sqrt ((0 : ℝ) ^ 2 + ρ t ^ 2) = ρ t from congrFun hr_eq t]
    linarith
  · intro t ht
    have hneg_pos : 0 < -t := neg_pos.mpr ht
    have hpos_r := hesc.1 (-t) hneg_pos
    have hd_reflect :
        deriv (fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) t =
          -deriv (fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) (-t) := by
      have hr_diff : DifferentiableAt ℝ (fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) (-t) := by
        rw [hr_eq]
        exact htraj.differentiable_rho (-t)
      have hd := (hr_diff.hasDerivAt.comp t (hasDerivAt_id t).neg).deriv
      have hfun : ((fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) ∘ (fun s : ℝ ↦ -s)) =
          fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2) := by
        ext s; simp [hopen.even_rho s]
      have hcomp : ((fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) ∘ Neg.neg) =
          ((fun s : ℝ ↦ Real.sqrt ((0 : ℝ) ^ 2 + ρ s ^ 2)) ∘ (fun s : ℝ ↦ -s)) := rfl
      rw [hcomp, hfun] at hd
      linarith
    rw [hd_reflect]
    linarith

end Papers.arxiv_2302_07075
