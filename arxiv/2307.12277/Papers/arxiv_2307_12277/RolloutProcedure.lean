module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12277.BestFitDecreasing
public import Papers.arxiv_2307_12277.FixedPointBounds
public import Papers.arxiv_2307_12277.SafetyConstraints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# End-to-End Rollout Scheduling Procedure (Algorithm 3) and Slot Safety Margins

Formalizes the remaining end-to-end statements of Kin Cheong Sou and Henrik Sandberg, *Resilient
Scheduling of Control Software Updates in Radial Power Distribution Systems* (`arXiv:2307.12277v1`),
under standard Lean axioms:

- **Zero-floor (`νFloor = 0`) bridges** (`slotVoltageSetOn_zero_floor`,
  `slotCurrentSetOn_zero_floor`, `slotNuLowerOn_zero_floor`, `slotNuUpperOn_zero_floor`,
  `slotEllUpperOn_zero_floor`, `nuLowerOn_zero_floor`, `ellUpperOn_zero_floor`), together with the
  direct unconstrained versions of Proposition 1 (`\label{thm:fixed_point}`: `fpIter_bounds`,
  `fpIter_sq_bounds`) and Section V-B (`\label{subsec:bound_quality}`:
  `online_bound_error_sandwich`).
- **Section V-C worst-case slot safety margins (`\label{opt:vi_bounds_I}`, `main.tex` L714–723)**:
  `slotVoltageMarginLowerOn`, `slotVoltageMarginUpperOn`, `slotCurrentMarginUpperOn` (and
  zero-floor versions `slotVoltageMarginLower`, `slotVoltageMarginUpper`,
  `slotCurrentMarginUpper`), with nonnegativity guarantees from `hbMat *ᵥ indicatorVec I ≤ hbVec`.
- **Algorithm 3 (`\label{alg:procedure_summary}`, `main.tex` L640–652)**:
  `algorithm3_procedure_summary_of_bounds`, `algorithm3_procedure_summary_of_isPostFixedVI`, and
  `algorithm3_procedure_summary_zero_floor`, assembling the end-to-end pipeline from Algorithm 1
  universal bounds through stacked `(H, b)`, Algorithm 2 best-fit-decreasing (`bfdRun`), continuous
  half-open and closed guard-gap schedules, per-slot nonlinear DistFlow grid-code safety, and
  nonnegative Section V-C slot safety margins.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix Optimization

/-! ### 1. Zero-Floor (`νFloor = 0`) Bridges and Paper-Notation Corollaries -/

/-- At `νFloor = 0`, `slotVoltageSetOn` coincides identically with `slotVoltageSet`. -/
@[simp]
theorem slotVoltageSetOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C 0 I n =
      slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n := by
  ext νn
  rw [mem_slotVoltageSetOn_iff, mem_slotVoltageSet_iff]
  simp only [Pi.zero_apply]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun _ ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩

/-- At `νFloor = 0`, `slotCurrentSetOn` coincides identically with `slotCurrentSet`. -/
@[simp]
theorem slotCurrentSetOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C 0 I n =
      slotCurrentSet T v₀ r x pL qL pGNom qGNom C I n := by
  ext ln
  rw [mem_slotCurrentSetOn_iff, mem_slotCurrentSet_iff]
  simp only [Pi.zero_apply]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun _ ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩

/-- At `νFloor = 0`, `slotNuLowerOn` equals `slotNuLower`. -/
theorem slotNuLowerOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotNuLowerOn T v₀ r x pL qL pGNom qGNom C 0 I n =
      slotNuLower T v₀ r x pL qL pGNom qGNom C I n := by
  rw [slotNuLowerOn_apply, slotVoltageSetOn_zero_floor, slotNuLower_apply]

/-- At `νFloor = 0`, `slotNuUpperOn` equals `slotNuUpper`. -/
theorem slotNuUpperOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotNuUpperOn T v₀ r x pL qL pGNom qGNom C 0 I n =
      slotNuUpper T v₀ r x pL qL pGNom qGNom C I n := by
  rw [slotNuUpperOn_apply, slotVoltageSetOn_zero_floor, slotNuUpper_apply]

/-- At `νFloor = 0`, `slotEllUpperOn` equals `slotEllUpper`. -/
theorem slotEllUpperOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotEllUpperOn T v₀ r x pL qL pGNom qGNom C 0 I n =
      slotEllUpper T v₀ r x pL qL pGNom qGNom C I n := by
  rw [slotEllUpperOn_apply, slotCurrentSetOn_zero_floor, slotEllUpper_apply]

/-- At `νFloor = 0`, `nuLowerOn` equals `nuLower`. -/
theorem nuLowerOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) (n : Fin N) :
    nuLowerOn T v₀ r x pL qL C 0 n = nuLower T v₀ r x pL qL C n := by
  rw [nuLowerOn_apply, slotNuLowerOn_zero_floor, nuLower_apply]

/-- At `νFloor = 0`, `ellUpperOn` equals `ellUpper`. -/
theorem ellUpperOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) (n : Fin N) :
    ellUpperOn T v₀ r x pL qL C 0 n = ellUpper T v₀ r x pL qL C n := by
  rw [ellUpperOn_apply, slotEllUpperOn_zero_floor, ellUpper_apply]

/-- **Proposition 1** in direct positive-voltage paper notation
(`nuLower`, `ellUpper`): for every iteration `k ≥ 0` whose preceding voltage iterates are strictly
positive, Algorithm 1 maintains `v^k ≤ √(nuLower)` and `√(ellUpper) ≤ i^k`. -/
theorem fpIter_bounds {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C vInit iInit : Fin N → ℝ}
    (hne : ∃ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ ∧
        (∀ m, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvInit : ∀ n, vInit n ≤ Real.sqrt (nuLower T v₀ r x pL qL C n))
    (hiInit : ∀ n, Real.sqrt (ellUpper T v₀ r x pL qL C n) ≤ iInit n)
    (k : ℕ) (hv_pos : ∀ j < k, ∀ n, 0 < (fpIter T v₀ r x pL qL C vInit iInit j).1 n) :
    (∀ n, (fpIter T v₀ r x pL qL C vInit iInit k).1 n ≤
        Real.sqrt (nuLower T v₀ r x pL qL C n)) ∧
      (∀ n, Real.sqrt (ellUpper T v₀ r x pL qL C n) ≤
        (fpIter T v₀ r x pL qL C vInit iInit k).2 n) := by
  rcases hne with ⟨p, q, P, Q, ν, l, hpq, hν, hrad⟩
  simpa only [nuLowerOn_zero_floor, ellUpperOn_zero_floor] using
    fpIter_bounds_on T hv₀ hr hx (νFloor := 0)
      ⟨p, q, P, Q, ν, l, hpq, fun m ↦ ⟨hν m, (hν m).le⟩, hrad⟩
      (by simpa only [nuLowerOn_zero_floor] using hvInit)
      (by simpa only [ellUpperOn_zero_floor] using hiInit) k hv_pos

/-- Squared-quantity corollary `(v^k)^2 ≤ nuLower` and `ellUpper ≤ (i^k)^2` of Proposition 1. -/
theorem fpIter_sq_bounds {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C vInit iInit : Fin N → ℝ}
    (hne : ∃ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ ∧
        (∀ m, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvInit : ∀ n, vInit n ≤ Real.sqrt (nuLower T v₀ r x pL qL C n))
    (hiInit : ∀ n, Real.sqrt (ellUpper T v₀ r x pL qL C n) ≤ iInit n)
    (k : ℕ) (hv_pos : ∀ j < k, ∀ n, 0 < (fpIter T v₀ r x pL qL C vInit iInit j).1 n)
    {n : Fin N} (hvk_nn : 0 ≤ (fpIter T v₀ r x pL qL C vInit iInit k).1 n) :
    ((fpIter T v₀ r x pL qL C vInit iInit k).1 n) ^ 2 ≤ nuLower T v₀ r x pL qL C n ∧
      ellUpper T v₀ r x pL qL C n ≤ ((fpIter T v₀ r x pL qL C vInit iInit k).2 n) ^ 2 := by
  rcases hne with ⟨p, q, P, Q, ν, l, hpq, hν, hrad⟩
  simpa only [nuLowerOn_zero_floor, ellUpperOn_zero_floor] using
    fpIter_sq_bounds_on T hv₀ hr hx (νFloor := 0)
      ⟨p, q, P, Q, ν, l, hpq, fun m ↦ ⟨hν m, (hν m).le⟩, hrad⟩
      (by simpa only [nuLowerOn_zero_floor] using hvInit)
      (by simpa only [ellUpperOn_zero_floor] using hiInit) k hv_pos hvk_nn

/-- Section V-B online bound-quality sandwich in direct paper notation (`nuLower`, `ellUpper`). -/
theorem online_bound_error_sandwich {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C p q P Q ν l vHatL iHatU : Fin N → ℝ}
    (hpq : (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ)
    (hν : ∀ m, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    {n : Fin N}
    (hvHat : (vHatL n) ^ 2 ≤ nuLower T v₀ r x pL qL C n)
    (hiHat : ellUpper T v₀ r x pL qL C n ≤ (iHatU n) ^ 2) :
    (0 ≤ nuLower T v₀ r x pL qL C n - (vHatL n) ^ 2 ∧
        nuLower T v₀ r x pL qL C n - (vHatL n) ^ 2 ≤ ν n - (vHatL n) ^ 2) ∧
      (0 ≤ (iHatU n) ^ 2 - ellUpper T v₀ r x pL qL C n ∧
        (iHatU n) ^ 2 - ellUpper T v₀ r x pL qL C n ≤ (iHatU n) ^ 2 - l n) := by
  simpa only [nuLowerOn_zero_floor, ellUpperOn_zero_floor] using
    online_bound_error_sandwich_on (νFloor := 0) hv₀ hr hx hpq (fun m ↦ ⟨hν m, (hν m).le⟩) hrad
      (by simpa only [nuLowerOn_zero_floor] using hvHat)
      (by simpa only [ellUpperOn_zero_floor] using hiHat)

/-! ### 2. Nominal Slot Nonemptiness and Section V-C Slot Margins -/

/-- Any nominal operating-regime DistFlow solution witnesses nonemptiness of both
`slotVoltageSetOn` and `slotCurrentSetOn` for every update subset `I` and bus/line `n`. -/
theorem slotVoltageSetOn_and_slotCurrentSetOn_nonempty_of_nominal {N : ℕ}
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL pGNom qGNom C νFloor PNom QNom νNom lNom : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom)
    (hνNom : ∀ m, 0 < νNom m ∧ νFloor m ≤ νNom m)
    (hradNom : IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) PNom QNom νNom lNom)
    (I : Finset (Fin N)) (n : Fin N) :
    (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n).Nonempty ∧
      (slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n).Nonempty :=
  ⟨⟨νNom n, mem_slotVoltageSetOn_iff.mpr
      ⟨pGNom - pL, qGNom - qL, PNom, QNom, νNom, lNom,
        nominal_mem_failureInjectionSet hnom I, hνNom, hradNom, rfl⟩⟩,
   ⟨lNom n, mem_slotCurrentSetOn_iff.mpr
      ⟨pGNom - pL, qGNom - qL, PNom, QNom, νNom, lNom,
        nominal_mem_failureInjectionSet hnom I, hνNom, hradNom, rfl⟩⟩⟩

/-- Operating-regime Section V-C lower voltage margin `ν^L_n(I) - \underline{ν}_n`. -/
noncomputable def slotVoltageMarginLowerOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor νMin : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  slotNuLowerOn T v₀ r x pL qL pGNom qGNom C νFloor I n - νMin n

/-- Coordinate evaluation of `slotVoltageMarginLowerOn`. -/
@[simp]
theorem slotVoltageMarginLowerOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor νMin : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotVoltageMarginLowerOn T v₀ r x pL qL pGNom qGNom C νFloor νMin I n =
      slotNuLowerOn T v₀ r x pL qL pGNom qGNom C νFloor I n - νMin n := by rfl

/-- Operating-regime Section V-C upper voltage margin `\overline{ν}_n - ν^U_n(I)`. -/
noncomputable def slotVoltageMarginUpperOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor νMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  νMax n - slotNuUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n

/-- Coordinate evaluation of `slotVoltageMarginUpperOn`. -/
@[simp]
theorem slotVoltageMarginUpperOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor νMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotVoltageMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor νMax I n =
      νMax n - slotNuUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n := by rfl

/-- Operating-regime Section V-C upper current margin `\overline{ℓ}_n - ℓ^U_n(I)`. -/
noncomputable def slotCurrentMarginUpperOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor lMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  lMax n - slotEllUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n

/-- Coordinate evaluation of `slotCurrentMarginUpperOn`. -/
@[simp]
theorem slotCurrentMarginUpperOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor lMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotCurrentMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor lMax I n =
      lMax n - slotEllUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n := by rfl

/-- Unconstrained positive-voltage Section V-C lower voltage margin `ν^L_n(I) - \underline{ν}_n`. -/
noncomputable def slotVoltageMarginLower {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νMin : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  slotNuLower T v₀ r x pL qL pGNom qGNom C I n - νMin n

/-- Unconstrained positive-voltage Section V-C upper voltage margin `\overline{ν}_n - ν^U_n(I)`. -/
noncomputable def slotVoltageMarginUpper {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  νMax n - slotNuUpper T v₀ r x pL qL pGNom qGNom C I n

/-- Unconstrained positive-voltage Section V-C upper current margin `\overline{ℓ}_n - ℓ^U_n(I)`. -/
noncomputable def slotCurrentMarginUpper {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C lMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  lMax n - slotEllUpper T v₀ r x pL qL pGNom qGNom C I n

/-- At `νFloor = 0`, `slotVoltageMarginLowerOn` equals `slotVoltageMarginLower`. -/
theorem slotVoltageMarginLowerOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νMin : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotVoltageMarginLowerOn T v₀ r x pL qL pGNom qGNom C 0 νMin I n =
      slotVoltageMarginLower T v₀ r x pL qL pGNom qGNom C νMin I n := by
  rw [slotVoltageMarginLowerOn_apply, slotNuLowerOn_zero_floor, slotVoltageMarginLower]

/-- At `νFloor = 0`, `slotVoltageMarginUpperOn` equals `slotVoltageMarginUpper`. -/
theorem slotVoltageMarginUpperOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotVoltageMarginUpperOn T v₀ r x pL qL pGNom qGNom C 0 νMax I n =
      slotVoltageMarginUpper T v₀ r x pL qL pGNom qGNom C νMax I n := by
  rw [slotVoltageMarginUpperOn_apply, slotNuUpperOn_zero_floor, slotVoltageMarginUpper]

/-- At `νFloor = 0`, `slotCurrentMarginUpperOn` equals `slotCurrentMarginUpper`. -/
theorem slotCurrentMarginUpperOn_zero_floor {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C lMax : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotCurrentMarginUpperOn T v₀ r x pL qL pGNom qGNom C 0 lMax I n =
      slotCurrentMarginUpper T v₀ r x pL qL pGNom qGNom C lMax I n := by
  rw [slotCurrentMarginUpperOn_apply, slotEllUpperOn_zero_floor, slotCurrentMarginUpper]

/-- Per-slot safety and nonnegative Section V-C margin theorem: if `(vHatL, iHatU)` certify the
universal operating-regime bounds `(nuLowerOn, ellUpperOn)` and `hbMat *ᵥ indicatorVec I ≤ hbVec`,
then every operating-regime DistFlow solution under `failureInjectionSet ... I` satisfies
`IsGridCodeSafe νMin νMax lMax ν l`, and all three worst-case slot margins are nonnegative whenever
the slot feasible set is nonempty. -/
theorem slot_safety_and_margins_of_hbMat_mulVec_le_hbVec {N N' N'' : ℕ}
    (hN' : 4 ≤ N') (hN'' : 4 ≤ N'') {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x vHatL iHatU pL qL pGNom qGNom C νFloor νMin νMax lMax : Fin N → ℝ}
    {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k) (hlMax : ∀ n, 0 ≤ lMax n)
    (hnom : IsInverterFeasible C pGNom qGNom)
    (hvHat_pos : ∀ m, 0 < vHatL m)
    (hvHat : ∀ m, vHatL m ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor m))
    (hiHat : ∀ m, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iHatU m)
    (hHb : hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec I ≤
      hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax) :
    (∀ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I →
      (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) →
      IsRadialDistFlow T v₀ r x p q P Q ν l →
      IsGridCodeSafe νMin νMax lMax ν l) ∧
    (∀ n : Fin N,
      (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n).Nonempty →
      0 ≤ slotVoltageMarginLowerOn T v₀ r x pL qL pGNom qGNom C νFloor νMin I n ∧
        0 ≤ slotVoltageMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor νMax I n) ∧
    (∀ n : Fin N,
      (slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n).Nonempty →
      0 ≤ slotCurrentMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor lMax I n) := by
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hr k).le
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  have hsafe : ∀ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I →
      (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) →
      IsRadialDistFlow T v₀ r x p q P Q ν l →
      IsGridCodeSafe νMin νMax lMax ν l := fun p q P Q ν l hpq hν hrad ↦ by
    have hpq0 : (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ :=
      mem_failureInjectionSet_univ_iff.mpr (mem_failureInjectionSet_univ_iff.mp
        (failureInjectionSet_mono hnom (Finset.subset_univ _) hpq))
    refine isGridCodeSafe_of_hbMat_mulVec_le_hbVec hN' hN'' hv₀ hr0 hx0 hlMax hvHat_pos
      hHb hpq (fun m ↦ (hν m).1) hrad fun m ↦ ⟨?_, ?_⟩
    · have h1 : nuLowerOn T v₀ r x pL qL C νFloor m ≤ ν m := by
        rw [nuLowerOn_apply]
        exact slotNuLowerOn_le_of_isRadialDistFlow hpq0 hν hrad m
      exact (hvHat m).trans (Real.sqrt_le_sqrt h1)
    · have hl1 : l m ≤ ellUpperOn T v₀ r x pL qL C νFloor m := by
        rw [ellUpperOn_apply]
        exact le_slotEllUpperOn_of_isRadialDistFlow hv₀ hr hx hpq0 hν hrad m
      exact (Real.sqrt_le_sqrt hl1).trans (hiHat m)
  refine ⟨hsafe, fun n hne_v ↦ ⟨?_, ?_⟩, fun n hne_l ↦ ?_⟩
  · rw [slotVoltageMarginLowerOn_apply, slotNuLowerOn_apply, sub_nonneg]
    refine le_csInf hne_v fun _ hmem ↦ ?_
    rcases mem_slotVoltageSetOn_iff.mp hmem with ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
    exact ((isVoltageBounded_iff νMin νMax ν).mp
      (isGridCodeSafe_iff.mp (hsafe p q P Q ν l hpq hν hrad)).1 n).1
  · rw [slotVoltageMarginUpperOn_apply, slotNuUpperOn_apply, sub_nonneg]
    refine csSup_le hne_v fun _ hmem ↦ ?_
    rcases mem_slotVoltageSetOn_iff.mp hmem with ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
    exact ((isVoltageBounded_iff νMin νMax ν).mp
      (isGridCodeSafe_iff.mp (hsafe p q P Q ν l hpq hν hrad)).1 n).2
  · rw [slotCurrentMarginUpperOn_apply, slotEllUpperOn_apply, sub_nonneg]
    refine csSup_le hne_l fun _ hmem ↦ ?_
    rcases mem_slotCurrentSetOn_iff.mp hmem with ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
    exact ((isGridCodeSafe_iff.mp (hsafe p q P Q ν l hpq hν hrad)).2 n).2

/-! ### 3. Algorithm 3 End-to-End Rollout Safety Theorems -/

/-- **Algorithm 3** end-to-end safety theorem given certified
Algorithm 1 universal operating-regime bounds `(vHatL, iHatU)`:
1. `bfdRun H b` computes a feasible vector bin packing `bfdBins H b` using `numUsed ≤ N` slots;
2. `slottedSchedule` is continuously feasible (`IsContinuousRolloutFeasible`) with makespan at most
   `(numUsed - 1) * Δτ` (and `slottedScheduleGap` is feasible under closed fault windows for any
   `δ > 0`);
3. every time slot `j` guarantees `IsGridCodeSafe` for all operating-regime nonlinear DistFlow
   solutions under `failureInjectionSet ... (bfdBins H b j)` and nonnegative Section V-C margins;
4. when `0 < C` everywhere, the un-guarded loop `bfdRawRun H b` coincides with `bfdRun H b` and all
   `bfdUpdateSize H i` are nonnegative. -/
theorem algorithm3_procedure_summary_of_bounds {N N' N'' : ℕ}
    (hN' : 4 ≤ N') (hN'' : 4 ≤ N'') (T : RadialTreeTopology N) {v₀ : ℝ}
    {r x vHatL iHatU pL qL pGNom qGNom C νFloor νMin νMax lMax : Fin N → ℝ}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k) (hlMax : ∀ n, 0 ≤ lMax n)
    (hnom : IsInverterFeasible C pGNom qGNom)
    (hvHat_pos : ∀ m, 0 < vHatL m)
    (hiHat_nn : ∀ m, 0 ≤ iHatU m)
    (hvHat : ∀ m, vHatL m ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor m))
    (hiHat : ∀ m, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iHatU m)
    (hb : 0 ≤ hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax)
    (hsing : IsSingletonFeasible
      (hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C)
      (hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax)) :
    let H := hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C
    let b := hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax
    IsVectorBinPackingFeasible H b (bfdBins H b) ∧
    (bfdRun H b).numUsed ≤ N ∧
    (∀ i : Fin N, 0 ≤ bfdUpdateSize H i) ∧
    ((∀ i : Fin N, 0 < C i) → bfdRawRun H b = bfdRun H b) ∧
    (∀ {Δτ : ℝ}, 0 < Δτ →
      IsContinuousRolloutFeasible H b Δτ
        (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hsing).1) ∧
      rolloutMakespan (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hsing).1) ≤
        (((bfdRun H b).numUsed - 1 : ℕ) : ℝ) * Δτ ∧
      ∀ j : Fin (bfdRun H b).numUsed,
        activeUpdates Δτ (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hsing).1)
          ((j : ℕ) * Δτ) = bfdBins H b j) ∧
    (∀ {Δτ δ : ℝ}, 0 < Δτ → 0 < δ →
      IsContinuousRolloutFeasibleClosed H b Δτ
        (slottedScheduleGap Δτ δ (bfdRun_isVectorBinPackingFeasible hsing).1)) ∧
    (∀ j : Fin (bfdRun H b).numUsed,
      (∀ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C (bfdBins H b j) →
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) →
        IsRadialDistFlow T v₀ r x p q P Q ν l →
        IsGridCodeSafe νMin νMax lMax ν l) ∧
      (∀ n : Fin N,
        (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor (bfdBins H b j) n).Nonempty →
        0 ≤ slotVoltageMarginLowerOn T v₀ r x pL qL pGNom qGNom C νFloor νMin
          (bfdBins H b j) n ∧
        0 ≤ slotVoltageMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor νMax
          (bfdBins H b j) n) ∧
      (∀ n : Fin N,
        (slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor (bfdBins H b j) n).Nonempty →
        0 ≤ slotCurrentMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor lMax
          (bfdBins H b j) n)) := by
  intro H b
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hr k).le
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  have hv0 : ∀ m, 0 ≤ vHatL m := fun m ↦ (hvHat_pos m).le
  have hpack : IsVectorBinPackingFeasible H b (bfdBins H b) :=
    bfdRun_isVectorBinPackingFeasible hsing
  refine ⟨hpack, bfdRun_numUsed_le H b, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ bfdUpdateSize_hbMat_nonneg (by omega) (by omega) T hnom hr0 hx0 hv0 hiHat_nn i
  · intro hC
    exact bfdRawRun_hbMat_eq_bfdRun N' N'' T b hnom (fun i ↦ Or.inl (hr i)) hC hr0 hx0 hv0
      hiHat_nn
  · intro Δτ hΔ
    have hcont := slottedSchedule_isContinuousRolloutFeasible hΔ hb hpack
    exact ⟨hcont.2.1, hcont.2.2, hcont.1⟩
  · intro Δτ δ hΔ hδ
    exact slottedScheduleGap_isContinuousRolloutFeasibleClosed hΔ hδ hb hpack
  · intro j
    exact slot_safety_and_margins_of_hbMat_mulVec_le_hbVec hN' hN'' hv₀ hr hx hlMax hnom
      hvHat_pos hvHat hiHat (hpack.2 j)

/-- **Algorithm 3** coupled directly with Algorithm 1 (`fpIter`)
under post-fixed initialization `IsPostFixedVI` and a nominal operating-regime DistFlow solution
`(PNom, QNom, νNom, lNom)`. All slot nonemptiness conditions follow automatically from the nominal
solution, and any finite stopping step `k : ℕ` yields safe universal bounds `(v^k, i^k)`. -/
theorem algorithm3_procedure_summary_of_isPostFixedVI {N N' N'' : ℕ}
    (hN' : 4 ≤ N') (hN'' : 4 ≤ N'') (T : RadialTreeTopology N) {v₀ : ℝ}
    {r x pL qL pGNom qGNom C νFloor vInit iInit νMin νMax lMax : Fin N → ℝ}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k) (hlMax : ∀ n, 0 ≤ lMax n)
    (hnom : IsInverterFeasible C pGNom qGNom)
    {PNom QNom νNom lNom : Fin N → ℝ}
    (hνNom : ∀ m, 0 < νNom m ∧ νFloor m ≤ νNom m)
    (hradNom : IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) PNom QNom νNom lNom)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit)
    (hvInit : ∀ m, vInit m ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor m))
    (hiInit : ∀ m, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iInit m)
    (k : ℕ)
    (hb : 0 ≤ hbVec N' N'' T v₀ r x
      (fpIter T v₀ r x pL qL C vInit iInit k).1
      (fpIter T v₀ r x pL qL C vInit iInit k).2 pL qL pGNom qGNom νMin νMax lMax)
    (hsing : IsSingletonFeasible
      (hbMat N' N'' T r x
        (fpIter T v₀ r x pL qL C vInit iInit k).1
        (fpIter T v₀ r x pL qL C vInit iInit k).2 pL qL pGNom qGNom C)
      (hbVec N' N'' T v₀ r x
        (fpIter T v₀ r x pL qL C vInit iInit k).1
        (fpIter T v₀ r x pL qL C vInit iInit k).2 pL qL pGNom qGNom νMin νMax lMax)) :
    let vi := fpIter T v₀ r x pL qL C vInit iInit k
    let H := hbMat N' N'' T r x vi.1 vi.2 pL qL pGNom qGNom C
    let b := hbVec N' N'' T v₀ r x vi.1 vi.2 pL qL pGNom qGNom νMin νMax lMax
    IsVectorBinPackingFeasible H b (bfdBins H b) ∧
    (∀ {Δτ δ : ℝ}, 0 < Δτ → 0 < δ →
      IsContinuousRolloutFeasible H b Δτ
        (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hsing).1) ∧
      rolloutMakespan (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hsing).1) ≤
        (((bfdRun H b).numUsed - 1 : ℕ) : ℝ) * Δτ ∧
      IsContinuousRolloutFeasibleClosed H b Δτ
        (slottedScheduleGap Δτ δ (bfdRun_isVectorBinPackingFeasible hsing).1)) ∧
    (∀ j : Fin (bfdRun H b).numUsed,
      (∀ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C (bfdBins H b j) →
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) →
        IsRadialDistFlow T v₀ r x p q P Q ν l → IsGridCodeSafe νMin νMax lMax ν l) ∧
      (∀ n : Fin N,
        0 ≤ slotVoltageMarginLowerOn T v₀ r x pL qL pGNom qGNom C νFloor νMin
          (bfdBins H b j) n ∧
        0 ≤ slotVoltageMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor νMax
          (bfdBins H b j) n ∧
        0 ≤ slotCurrentMarginUpperOn T v₀ r x pL qL pGNom qGNom C νFloor lMax
          (bfdBins H b j) n)) := by
  intro vi H b
  have hr0 : ∀ m, 0 ≤ r m := fun m ↦ (hr m).le
  have hx0 : ∀ m, 0 ≤ x m := fun m ↦ (hx m).le
  have hC : ∀ m, 0 ≤ C m := fun m ↦ hnom.nonneg_capacity m
  have hpqNom_univ : (pGNom - pL, qGNom - qL) ∈ failureInjectionSet pL qL 0 0 C Finset.univ :=
    mem_failureInjectionSet_univ_iff.mpr ⟨pGNom, qGNom, rfl, rfl, hnom⟩
  have hne_univ : ∃ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ ∧
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l :=
    ⟨pGNom - pL, qGNom - qL, PNom, QNom, νNom, lNom, hpqNom_univ, hνNom, hradNom⟩
  have hv_pos_all : ∀ j m, 0 < (fpIter T v₀ r x pL qL C vInit iInit j).1 m := fun j m ↦
    (fpIter_fst_pos_and_le_lossless hr0 hx0 hC hpost j m).1
  obtain ⟨hvHat, hiHat⟩ :=
    fpIter_bounds_on T hv₀ hr hx hne_univ hvInit hiInit k (fun j _ m ↦ hv_pos_all j m)
  have hiHat_nn : ∀ m, 0 ≤ vi.2 m := fun m ↦ (Real.sqrt_nonneg _).trans (hiHat m)
  have halg := algorithm3_procedure_summary_of_bounds hN' hN'' T hv₀ hr hx hlMax hnom
    (hv_pos_all k) hiHat_nn hvHat hiHat hb hsing
  refine ⟨halg.1, fun hΔ hδ ↦ ⟨(halg.2.2.2.2.1 hΔ).1, (halg.2.2.2.2.1 hΔ).2.1,
    halg.2.2.2.2.2.1 hΔ hδ⟩, fun j ↦ ⟨(halg.2.2.2.2.2.2 j).1, fun n ↦ ?_⟩⟩
  obtain ⟨hne_v, hne_l⟩ :=
    slotVoltageSetOn_and_slotCurrentSetOn_nonempty_of_nominal hnom hνNom hradNom (bfdBins H b j) n
  have hvu := (halg.2.2.2.2.2.2 j).2.1 n hne_v
  have hiu := (halg.2.2.2.2.2.2 j).2.2 n hne_l
  exact ⟨hvu.1, hvu.2, hiu⟩

/-- Zero-floor (`νFloor = 0`) specialization of Algorithm 3 in unconstrained positive-voltage
paper notation (`nuLower`, `ellUpper`, `slotVoltageMarginLower`, `slotVoltageMarginUpper`,
`slotCurrentMarginUpper`). -/
theorem algorithm3_procedure_summary_zero_floor {N N' N'' : ℕ}
    (hN' : 4 ≤ N') (hN'' : 4 ≤ N'') (T : RadialTreeTopology N) {v₀ : ℝ}
    {r x pL qL pGNom qGNom C vInit iInit νMin νMax lMax : Fin N → ℝ}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k) (hlMax : ∀ n, 0 ≤ lMax n)
    (hnom : IsInverterFeasible C pGNom qGNom)
    {PNom QNom νNom lNom : Fin N → ℝ}
    (hνNom : ∀ m, 0 < νNom m)
    (hradNom : IsRadialDistFlow T v₀ r x (pGNom - pL) (qGNom - qL) PNom QNom νNom lNom)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit)
    (hvInit : ∀ m, vInit m ≤ Real.sqrt (nuLower T v₀ r x pL qL C m))
    (hiInit : ∀ m, Real.sqrt (ellUpper T v₀ r x pL qL C m) ≤ iInit m)
    (k : ℕ)
    (hb : 0 ≤ hbVec N' N'' T v₀ r x
      (fpIter T v₀ r x pL qL C vInit iInit k).1
      (fpIter T v₀ r x pL qL C vInit iInit k).2 pL qL pGNom qGNom νMin νMax lMax)
    (hsing : IsSingletonFeasible
      (hbMat N' N'' T r x
        (fpIter T v₀ r x pL qL C vInit iInit k).1
        (fpIter T v₀ r x pL qL C vInit iInit k).2 pL qL pGNom qGNom C)
      (hbVec N' N'' T v₀ r x
        (fpIter T v₀ r x pL qL C vInit iInit k).1
        (fpIter T v₀ r x pL qL C vInit iInit k).2 pL qL pGNom qGNom νMin νMax lMax)) :
    let vi := fpIter T v₀ r x pL qL C vInit iInit k
    let H := hbMat N' N'' T r x vi.1 vi.2 pL qL pGNom qGNom C
    let b := hbVec N' N'' T v₀ r x vi.1 vi.2 pL qL pGNom qGNom νMin νMax lMax
    IsVectorBinPackingFeasible H b (bfdBins H b) ∧
    (∀ j : Fin (bfdRun H b).numUsed,
      (∀ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C (bfdBins H b j) →
        (∀ m, 0 < ν m) → IsRadialDistFlow T v₀ r x p q P Q ν l →
        IsGridCodeSafe νMin νMax lMax ν l) ∧
      (∀ n : Fin N,
        0 ≤ slotVoltageMarginLower T v₀ r x pL qL pGNom qGNom C νMin (bfdBins H b j) n ∧
        0 ≤ slotVoltageMarginUpper T v₀ r x pL qL pGNom qGNom C νMax (bfdBins H b j) n ∧
        0 ≤ slotCurrentMarginUpper T v₀ r x pL qL pGNom qGNom C lMax (bfdBins H b j) n)) ∧
    (∀ {Δτ : ℝ} {δ : ℝ}, 0 < Δτ → 0 < δ →
      IsContinuousRolloutFeasible H b Δτ
        (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hsing).1) ∧
      rolloutMakespan (slottedSchedule Δτ (bfdRun_isVectorBinPackingFeasible hsing).1) ≤
        (((bfdRun H b).numUsed - 1 : ℕ) : ℝ) * Δτ ∧
      IsContinuousRolloutFeasibleClosed H b Δτ
        (slottedScheduleGap Δτ δ (bfdRun_isVectorBinPackingFeasible hsing).1)) := by
  intro vi H b
  have halg := algorithm3_procedure_summary_of_isPostFixedVI hN' hN'' T hv₀ hr hx hlMax hnom
    (νFloor := 0) (fun m ↦ ⟨hνNom m, (hνNom m).le⟩) hradNom hpost
    (by simpa only [nuLowerOn_zero_floor] using hvInit)
    (by simpa only [ellUpperOn_zero_floor] using hiInit) k hb hsing
  refine ⟨halg.1, fun j ↦ ⟨fun p q P Q ν l hpq hν hrad ↦
    (halg.2.2 j).1 p q P Q ν l hpq (fun m ↦ ⟨hν m, (hν m).le⟩) hrad, fun n ↦ ?_⟩, halg.2.1⟩
  simpa only [slotVoltageMarginLowerOn_zero_floor, slotVoltageMarginUpperOn_zero_floor,
    slotCurrentMarginUpperOn_zero_floor] using (halg.2.2 j).2 n

end Papers.arxiv_2307_12277
