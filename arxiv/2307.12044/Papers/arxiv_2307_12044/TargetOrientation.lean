module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2307_12044.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Target-Oriented Angular Switching and Directional Functional (`arXiv:2307.12044`)

Formalization of target-oriented angular hysteresis switching rates, the directional swarming
functional `G[f]`, open/closed-ball integral equivalence on `ℝ^d × ℝ^d`, specialization to the
model forces (`selfPropulsion`, `attractionForce`, `alignmentForce`), and geometric witnesses
matching the two switching regimes illustrated in Figure 1 of Giacomo Albi and Federica
Ferrarese, *Kinetic description of swarming dynamics with topological interaction and transient
leaders* (`AF_arxiv.tex`, `arXiv:2307.12044`).

## Main declarations

- `targetAlignmentCos`, `targetAlignmentCos_eq_inner_div`, `abs_targetAlignmentCos_le_one`,
  `targetAlignmentCos_mem_Icc`, `targetAlignmentCos_eq_one_of_pos_smul`,
  `targetAlignmentCos_eq_neg_one_of_neg_smul`.
- `targetRateFL`, `targetRateLF`, `targetRateLF_eq_zero_of_targetRateFL_eq_one`,
  `targetRateFL_eq_zero_of_targetRateLF_eq_one`,
  `targetRateFL_eq_zero_and_targetRateLF_eq_zero_of_mem_Ico`, `targetRate_hysteresis_witness`.
- `directionalAttraction`, `directionalAlignment`, `directionalFunctional`,
  `swarmDirectionalFunctional`, `setIntegral_closedBall_prod_eq_ball`,
  `directionalFunctional_eq_ball`.
- `figConfigurations_follower_witness`, `figConfigurations_leader_witness`: 2D geometric
  configurations matching Figure 1 (`fig:configurations`).

## Source correspondence (`AF_arxiv.tex`, `arXiv:2307.12044`)

- Lines 384–424 (`eq:rates_opt`, `eq:alpha`, `eq:G_test1`) and line 1137: `targetAlignmentCos`,
  `targetRateFL`, `targetRateLF`, `directionalFunctional`, `swarmDirectionalFunctional`,
  `setIntegral_closedBall_prod_eq_ball`.
- Lines 425–529 (`fig:configurations`): `figConfigurations_follower_witness` (`λ = 0` obtuse
  angle) and `figConfigurations_leader_witness` (`λ = 1` acute angle).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

section TargetOrientedRates
variable {d : ℕ}

/-- Cosine of the unoriented angle between `xBar - x` and `dir`. -/
noncomputable def targetAlignmentCos (xBar x dir : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.cos (InnerProductGeometry.angle (xBar - x) dir)

section TargetAlignmentAPI
variable (xBar x dir : EuclideanSpace ℝ (Fin d))

/-- Unfolding lemma for `targetAlignmentCos`. -/
theorem targetAlignmentCos_def :
    targetAlignmentCos xBar x dir = Real.cos (InnerProductGeometry.angle (xBar - x) dir) := by
  rfl

/-- Expression of `targetAlignmentCos` as normalized inner product. -/
theorem targetAlignmentCos_eq_inner_div :
    targetAlignmentCos xBar x dir = ⟪xBar - x, dir⟫ / (‖xBar - x‖ * ‖dir‖) := by
  rw [targetAlignmentCos_def, InnerProductGeometry.cos_angle]

/-- The alignment cosine has absolute value at most `1`. -/
theorem abs_targetAlignmentCos_le_one : |targetAlignmentCos xBar x dir| ≤ 1 := by
  rw [targetAlignmentCos_def]; exact Real.abs_cos_le_one _

/-- The alignment cosine always lies in `[-1, 1]`. -/
theorem targetAlignmentCos_mem_Icc : targetAlignmentCos xBar x dir ∈ Set.Icc (-1) 1 := by
  rw [targetAlignmentCos_def]; exact Real.cos_mem_Icc _

@[simp, grind =] theorem targetAlignmentCos_neg_dir :
    targetAlignmentCos xBar x (-dir) = -targetAlignmentCos xBar x dir := by
  rw [targetAlignmentCos_def, targetAlignmentCos_def,
    InnerProductGeometry.angle_neg_right, Real.cos_pi_sub]
end TargetAlignmentAPI

@[simp, grind =] theorem targetAlignmentCos_self (x dir : EuclideanSpace ℝ (Fin d)) :
    targetAlignmentCos x x dir = 0 := by simp [targetAlignmentCos_def]

@[simp, grind =] theorem targetAlignmentCos_zero_dir (xBar x : EuclideanSpace ℝ (Fin d)) :
    targetAlignmentCos xBar x 0 = 0 := by simp [targetAlignmentCos_def]

/-- Positive scalar alignment (`dir = c • (xBar - x)`, `c > 0`, `xBar ≠ x`) yields `1`. -/
theorem targetAlignmentCos_eq_one_of_pos_smul {xBar x dir : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hx : xBar ≠ x) (hc : 0 < c) (hdir : dir = c • (xBar - x)) :
    targetAlignmentCos xBar x dir = 1 := by
  rw [targetAlignmentCos_def, hdir, InnerProductGeometry.angle_smul_right_of_pos _ _ hc,
    InnerProductGeometry.angle_self (sub_ne_zero.mpr hx), Real.cos_zero]

/-- Opposite scalar alignment (`dir = c • (xBar - x)`, `c < 0`, `xBar ≠ x`) yields `-1`. -/
theorem targetAlignmentCos_eq_neg_one_of_neg_smul {xBar x dir : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hx : xBar ≠ x) (hc : c < 0) (hdir : dir = c • (xBar - x)) :
    targetAlignmentCos xBar x dir = -1 := by
  rw [targetAlignmentCos_def, hdir, InnerProductGeometry.angle_smul_right_of_neg _ _ hc,
    InnerProductGeometry.angle_self_neg_of_ne_zero (sub_ne_zero.mpr hx), Real.cos_pi]

/-- Target-oriented follower-to-leader switching rate with upper threshold `αBar`. -/
noncomputable def targetRateFL (αBar α : ℝ) : ℝ := if α < αBar then 0 else 1

/-- Target-oriented leader-to-follower switching rate with lower threshold `αUnder`. -/
noncomputable def targetRateLF (αUnder α : ℝ) : ℝ := if αUnder ≤ α then 0 else 1

/-- Unfolding lemma for `targetRateFL`. -/
theorem targetRateFL_def (αBar α : ℝ) : targetRateFL αBar α = if α < αBar then 0 else 1 := by
  rfl

/-- Unfolding lemma for `targetRateLF`. -/
theorem targetRateLF_def (αUnder α : ℝ) : targetRateLF αUnder α = if αUnder ≤ α then 0 else 1 := by
  rfl

@[simp, grind =] theorem targetRateFL_of_lt {αBar α : ℝ} (h : α < αBar) :
    targetRateFL αBar α = 0 := by simp [targetRateFL_def, h]

@[simp, grind =] theorem targetRateFL_of_le {αBar α : ℝ} (h : αBar ≤ α) :
    targetRateFL αBar α = 1 := by simp [targetRateFL_def, not_lt.mpr h]

@[simp, grind =] theorem targetRateLF_of_le {αUnder α : ℝ} (h : αUnder ≤ α) :
    targetRateLF αUnder α = 0 := by simp [targetRateLF_def, h]

@[simp, grind =] theorem targetRateLF_of_lt {αUnder α : ℝ} (h : α < αUnder) :
    targetRateLF αUnder α = 1 := by simp [targetRateLF_def, not_le.mpr h]

/-- `targetRateFL` takes values in `[0, 1]`. -/
theorem targetRateFL_mem_Icc (αBar α : ℝ) : targetRateFL αBar α ∈ Set.Icc 0 1 := by
  by_cases h : α < αBar <;> simp [targetRateFL_def, h]

/-- `targetRateLF` takes values in `[0, 1]`. -/
theorem targetRateLF_mem_Icc (αUnder α : ℝ) : targetRateLF αUnder α ∈ Set.Icc 0 1 := by
  by_cases h : αUnder ≤ α <;> simp [targetRateLF_def, h]

/-- Hysteresis exclusion: for `αUnder ≤ αBar`, `targetRateFL = 1` implies `targetRateLF = 0`. -/
theorem targetRateLF_eq_zero_of_targetRateFL_eq_one {αUnder αBar α : ℝ}
    (hα : αUnder ≤ αBar) (hFL : targetRateFL αBar α = 1) : targetRateLF αUnder α = 0 := by
  by_cases hlt : α < αBar
  · simp [hlt] at hFL
  · exact targetRateLF_of_le (hα.trans (not_lt.mp hlt))

/-- Hysteresis exclusion: for `αUnder ≤ αBar`, `targetRateLF = 1` implies `targetRateFL = 0`. -/
theorem targetRateFL_eq_zero_of_targetRateLF_eq_one {αUnder αBar α : ℝ}
    (hα : αUnder ≤ αBar) (hLF : targetRateLF αUnder α = 1) : targetRateFL αBar α = 0 := by
  by_cases hle : αUnder ≤ α
  · simp [hle] at hLF
  · exact targetRateFL_of_lt ((not_le.mp hle).trans_le hα)

/-- Hysteresis dead-zone: in `αUnder ≤ α < αBar`, both switching rates vanish. -/
theorem targetRateFL_eq_zero_and_targetRateLF_eq_zero_of_mem_Ico {αUnder αBar α : ℝ}
    (h1 : αUnder ≤ α) (h2 : α < αBar) : targetRateFL αBar α = 0 ∧ targetRateLF αUnder α = 0 :=
  ⟨targetRateFL_of_lt h2, targetRateLF_of_le h1⟩

/-- Hysteresis dead-zone witness for thresholds `αBar = 0.7`, `αUnder = 0.3` at `α = 0.5`. -/
theorem targetRate_hysteresis_witness :
    targetRateFL (0.7 : ℝ) (0.5 : ℝ) = 0 ∧ targetRateLF (0.3 : ℝ) (0.5 : ℝ) = 0 :=
  targetRateFL_eq_zero_and_targetRateLF_eq_zero_of_mem_Ico (by norm_num) (by norm_num)

section DirectionalFunctional
variable (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (Aatt Aali : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (rStar : ℝ) (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)

/-- Average attraction contribution over the topological ball of radius `rStar` around `x`. -/
noncomputable def directionalAttraction (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∫ p in Metric.closedBall x rStar ×ˢ Set.univ, h p • Aatt x p.1

/-- Average velocity-alignment contribution over the topological ball of radius `rStar`. -/
noncomputable def directionalAlignment (x v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∫ p in Metric.closedBall x rStar ×ˢ Set.univ, h p • Aali v p.2

/-- Directional functional combining `S(v)` with attraction and alignment over the ball. -/
noncomputable def directionalFunctional (x v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  S v - directionalAttraction Aatt rStar h x - directionalAlignment Aali rStar h x v

/-- Unfolding lemma for `directionalAttraction`. -/
theorem directionalAttraction_def (x : EuclideanSpace ℝ (Fin d)) :
    directionalAttraction Aatt rStar h x =
      ∫ p in Metric.closedBall x rStar ×ˢ Set.univ, h p • Aatt x p.1 := by rfl

/-- Unfolding lemma for `directionalAlignment`. -/
theorem directionalAlignment_def (x v : EuclideanSpace ℝ (Fin d)) :
    directionalAlignment Aali rStar h x v =
      ∫ p in Metric.closedBall x rStar ×ˢ Set.univ, h p • Aali v p.2 := by rfl

/-- Unfolding lemma for `directionalFunctional`. -/
theorem directionalFunctional_def (x v : EuclideanSpace ℝ (Fin d)) :
    directionalFunctional S Aatt Aali rStar h x v =
      S v - directionalAttraction Aatt rStar h x - directionalAlignment Aali rStar h x v := by rfl
end DirectionalFunctional

/-- Specialization of `directionalFunctional` to the swarming model forces
`selfPropulsion`, `attractionForce`, and `alignmentForce` from `SwarmParams` (eq. 3.19). -/
noncomputable def swarmDirectionalFunctional {nSrc : ℕ} (P : SwarmParams d nSrc) (rStar : ℝ)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  directionalFunctional (selfPropulsion P.cV P.s) (attractionForce P.cAtt)
    (alignmentForce P.cAli) rStar h x v

/-- Unfolding lemma for `swarmDirectionalFunctional`. -/
theorem swarmDirectionalFunctional_def {nSrc : ℕ} (P : SwarmParams d nSrc) (rStar : ℝ)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    swarmDirectionalFunctional P rStar h x v =
      selfPropulsion P.cV P.s v -
        (∫ p in Metric.closedBall x rStar ×ˢ Set.univ, h p • attractionForce P.cAtt x p.1) -
        (∫ p in Metric.closedBall x rStar ×ˢ Set.univ, h p • alignmentForce P.cAli v p.2) := by
  rfl

/-- For `1 ≤ d`, open and closed ball product integrals coincide with respect to volume. -/
theorem setIntegral_closedBall_prod_eq_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) (rStar : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → E) :
    ∫ p in Metric.closedBall x rStar ×ˢ Set.univ, F p =
      ∫ p in Metric.ball x rStar ×ˢ Set.univ, F p := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdiff : (Metric.closedBall x rStar ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) \
      (Metric.ball x rStar ×ˢ Set.univ) = Metric.sphere x rStar ×ˢ Set.univ := by
    ext p; simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true,
      Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, not_lt, le_antisymm_iff]
  have hvol : volume ((Metric.closedBall x rStar ×ˢ (Set.univ :
      Set (EuclideanSpace ℝ (Fin d)))) \ (Metric.ball x rStar ×ˢ Set.univ)) = 0 := by
    rw [hdiff, Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_sphere volume x rStar,
      zero_mul]
  exact setIntegral_congr_set <| ae_eq_set.2 ⟨hvol, by
    simp [Set.sdiff_eq_empty.mpr (Set.prod_mono Metric.ball_subset_closedBall Set.Subset.rfl)]⟩

/-- Equivalence of `directionalFunctional` with its open-ball integral for `1 ≤ d`. -/
theorem directionalFunctional_eq_ball (hd : 1 ≤ d)
    (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Aatt Aali : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rStar : ℝ) (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    directionalFunctional S Aatt Aali rStar h x v =
      S v - (∫ p in Metric.ball x rStar ×ˢ Set.univ, h p • Aatt x p.1) -
        (∫ p in Metric.ball x rStar ×ˢ Set.univ, h p • Aali v p.2) := by
  rw [directionalFunctional_def, directionalAttraction_def, directionalAlignment_def,
    setIntegral_closedBall_prod_eq_ball hd, setIntegral_closedBall_prod_eq_ball hd]

/-! ### Geometric configurations from Figure 1 (`fig:configurations`) -/

/-- Left panel of Figure 1 (`λ = 0`): when `G` makes an obtuse angle with `xBar - x` (so
`cos ∠ < 0.3`), the agent switches to or stays in follower status (`π_{L→F} = 1`, `π_{F→L} = 0`).
-/
theorem figConfigurations_follower_witness :
    let xBar : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[4, 2]
    let gDir : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
    let α := targetAlignmentCos xBar x gDir
    α < 0.3 ∧ targetRateLF 0.3 α = 1 ∧ targetRateFL 0.7 α = 0 := by
  intro xBar x gDir α
  have hdot : ⟪xBar - x, gDir⟫ = -10 := by
    simp only [xBar, x, gDir, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, PiLp.sub_apply]
    norm_num
  have hcos : α = -10 / (‖xBar - x‖ * ‖gDir‖) := by
    rw [show α = targetAlignmentCos xBar x gDir from rfl, targetAlignmentCos_eq_inner_div, hdot]
  have hneg : α < 0 := by
    rw [hcos]
    have hx : xBar - x ≠ 0 := by
      intro h0
      have hfst := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      simp [xBar, x] at hfst
    have hg : gDir ≠ 0 := by
      intro h0
      have hfst := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      simp [gDir] at hfst
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hg))
  have hlt : α < 0.3 := hneg.trans (by norm_num)
  exact ⟨hlt, targetRateLF_of_lt hlt, targetRateFL_of_lt (hlt.trans (by norm_num))⟩

/-- Right panel of Figure 1 (`λ = 1`): when `G` is closely aligned with `xBar - x` (so
`0.7 ≤ cos ∠`), the agent switches to or stays in leader status (`π_{F→L} = 1`, `π_{L→F} = 0`).
-/
theorem figConfigurations_leader_witness :
    let xBar : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[4, 2]
    let gDir : EuclideanSpace ℝ (Fin 2) := !₂[-4, -1]
    let α := targetAlignmentCos xBar x gDir
    0.7 ≤ α ∧ targetRateFL 0.7 α = 1 ∧ targetRateLF 0.3 α = 0 := by
  intro xBar x gDir α
  have hdot : ⟪xBar - x, gDir⟫ = 18 := by
    simp only [xBar, x, gDir, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, PiLp.sub_apply]
    norm_num
  have hnx : ‖xBar - x‖ ^ 2 = 20 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [xBar, x, Fin.sum_univ_two]
    norm_num
  have hng : ‖gDir‖ ^ 2 = 17 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [gDir, Fin.sum_univ_two]
    norm_num
  have hprod_pos : 0 < ‖xBar - x‖ * ‖gDir‖ := by
    have hx : 0 < ‖xBar - x‖ := by nlinarith [norm_nonneg (xBar - x)]
    have hg : 0 < ‖gDir‖ := by nlinarith [norm_nonneg gDir]
    exact mul_pos hx hg
  have hprod_le : ‖xBar - x‖ * ‖gDir‖ ≤ 20 := by
    nlinarith [mul_nonneg (norm_nonneg (xBar - x)) (norm_nonneg gDir), hnx, hng,
      show (‖xBar - x‖ * ‖gDir‖) ^ 2 = ‖xBar - x‖ ^ 2 * ‖gDir‖ ^ 2 by ring]
  have hcos : α = 18 / (‖xBar - x‖ * ‖gDir‖) := by
    rw [show α = targetAlignmentCos xBar x gDir from rfl, targetAlignmentCos_eq_inner_div, hdot]
  have hge : (0.7 : ℝ) ≤ α := by
    rw [hcos, le_div_iff₀ hprod_pos]
    linarith
  exact ⟨hge, targetRateFL_of_le hge, targetRateLF_of_le (le_trans (by norm_num) hge)⟩

end TargetOrientedRates

end Papers.arxiv_2307_12044
