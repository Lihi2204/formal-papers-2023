module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Gabor Orosz, Aaron D.
   Ames, "On the Safety of Connected Cruise Control: Analysis and Synthesis with Control Barrier
   Functions", arXiv:2309.00074 (v1), https://arxiv.org/abs/2309.00074. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Connected Cruise Control State Space, Dynamics, Safety Measures, and Parameters

Core definitions and definitional API lemmas for Section II of Molnar, Orosz, and Ames, *"On the
Safety of Connected Cruise Control: Analysis and Synthesis with Control Barrier Functions"*
(`arXiv:2309.00074v1`), formalized under standard Lean axioms:

1. **State space and coordinates**: `CCCState := EuclideanSpace ℝ (Fin 3)`, constructor
   `mkCCCState`, coordinate accessors `stateDist`, `stateVel`, `stateLeadVel`, and extensionality.
2. **Parameters, feedback gains, and car-following dynamics**: `CCCParams`, `CCCGains`, range and
   speed policies `rangePolicyV`, `speedPolicyW`, autonomous and exogenous time-varying nominal
   controllers `cccDesiredLaw` / `cccDesiredLawTime` with Lipschitz constant `cccDesiredLawLip`,
   and affine control system `cccDrift` / `cccDriftTime`, `cccInputVec`, `cccSystemField` /
   `cccSystemFieldTime`.
3. **Safety indicators and safe sets**: distance (`distBarrier`, `distSafeSet`), time headway
   (`headwayBarrier`, `headwaySafeSet`), and time to conflict (`ttcBarrier`, `ttcSafeSet`).
4. **Stability conditions and concrete parameter sets**: `IsPlantStable`, `IsStringStable`,
   `tableIParams`, `tableIGainsP`, and `tableIGainsQ`.

## Source correspondence

- Compiled source: `2023_cdc.tex` (Section II,
  `arXiv:2309.00074v1`):
  - Eq. (1): `CCCState`, `stateDist`, `stateVel`, `stateLeadVel`,
    `cccDrift`, `cccDriftTime`, `cccInputVec`, `cccSystemField`, `cccSystemFieldTime`.
  - Eqs. (2)–(3): `rangePolicyV`, `speedPolicyW`,
    `cccDesiredLaw`, `cccDesiredLawTime`, `cccDesiredLawLip`.
  - Eqs. (4)–(6):
    `distBarrier`, `distSafeSet`, `headwayBarrier`, `headwaySafeSet`, `ttcBarrier`, `ttcSafeSet`.
  - Fig. 4: `IsPlantStable`, `IsStringStable`.
  - Table I: `CCCParams`, `CCCGains`, `tableIParams`,
    `tableIGainsP`, `tableIGainsQ`.

## Formalization Notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2309_00074

/-! ## 1. State Space, Coordinate Accessors, and Parameters -/

section StateAndParams

/-- Longitudinal car-following state $x = [D, v, v_{\mathrm{L}}]^\top \in \mathbb{R}^3$. -/
abbrev CCCState : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a `CCCState` from headway distance `D`, ego speed `v`, and lead speed `vL`. -/
noncomputable def mkCCCState (D v vL : ℝ) : CCCState :=
  WithLp.toLp 2 ![D, v, vL]

theorem mkCCCState_def (D v vL : ℝ) : mkCCCState D v vL = WithLp.toLp 2 ![D, v, vL] := by rfl

/-- Inter-vehicle distance coordinate `D = x 0`. -/
def stateDist (x : CCCState) : ℝ := x 0

/-- Ego vehicle speed coordinate `v = x 1`. -/
def stateVel (x : CCCState) : ℝ := x 1

/-- Lead vehicle speed coordinate `vL = x 2`. -/
def stateLeadVel (x : CCCState) : ℝ := x 2

theorem stateDist_def : stateDist = fun x : CCCState ↦ x 0 := by rfl

theorem stateVel_def : stateVel = fun x : CCCState ↦ x 1 := by rfl

theorem stateLeadVel_def : stateLeadVel = fun x : CCCState ↦ x 2 := by rfl

@[simp, grind =]
theorem mkCCCState_apply_zero (D v vL : ℝ) : mkCCCState D v vL 0 = D := by rfl

@[simp, grind =]
theorem mkCCCState_apply_one (D v vL : ℝ) : mkCCCState D v vL 1 = v := by rfl

@[simp, grind =]
theorem mkCCCState_apply_two (D v vL : ℝ) : mkCCCState D v vL 2 = vL := by rfl

@[simp, grind =]
theorem stateDist_apply (x : CCCState) : stateDist x = x 0 := by rfl

@[simp, grind =]
theorem stateVel_apply (x : CCCState) : stateVel x = x 1 := by rfl

@[simp, grind =]
theorem stateLeadVel_apply (x : CCCState) : stateLeadVel x = x 2 := by rfl

@[grind =]
theorem stateDist_mk (D v vL : ℝ) : stateDist (mkCCCState D v vL) = D := by rfl

@[grind =]
theorem stateVel_mk (D v vL : ℝ) : stateVel (mkCCCState D v vL) = v := by rfl

@[grind =]
theorem stateLeadVel_mk (D v vL : ℝ) : stateLeadVel (mkCCCState D v vL) = vL := by rfl

theorem cccState_ext {x y : CCCState} (h0 : stateDist x = stateDist y)
    (h1 : stateVel x = stateVel y) (h2 : stateLeadVel x = stateLeadVel y) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem stateDist_add (x y : CCCState) : stateDist (x + y) = stateDist x + stateDist y := by rfl
theorem stateVel_add (x y : CCCState) : stateVel (x + y) = stateVel x + stateVel y := by rfl
theorem stateLeadVel_add (x y : CCCState) :
    stateLeadVel (x + y) = stateLeadVel x + stateLeadVel y := by rfl

theorem stateDist_smul (c : ℝ) (x : CCCState) : stateDist (c • x) = c * stateDist x := by rfl
theorem stateVel_smul (c : ℝ) (x : CCCState) : stateVel (c • x) = c * stateVel x := by rfl
theorem stateLeadVel_smul (c : ℝ) (x : CCCState) :
    stateLeadVel (c • x) = c * stateLeadVel x := by rfl

/-- Physical and safety-measure parameters for longitudinal connected cruise control. -/
structure CCCParams where
  /-- Standstill spacing `D_st` (m). -/
  dSt : ℝ
  /-- Range-policy slope `κ > 0` (1/s). -/
  kappa : ℝ
  /-- Speed limit `v_max` (m/s). -/
  vMax : ℝ
  /-- Safe minimum distance `D_sf` (m). -/
  dSf : ℝ
  /-- Safe time headway `T_h > 0` (s). -/
  th : ℝ
  /-- Safe time to conflict `T_c > 0` (s). -/
  ttc : ℝ
  /-- Positivity of range-policy gradient `κ`. -/
  kappa_pos : 0 < kappa
  /-- Positivity of time headway `T_h`. -/
  th_pos : 0 < th
  /-- Positivity of time to conflict `T_c`. -/
  ttc_pos : 0 < ttc

/-- Connected cruise control feedback gains `(A, B, C)`. -/
structure CCCGains where
  /-- Distance-error feedback gain `A` (1/s). -/
  A : ℝ
  /-- Speed-error feedback gain `B` (1/s). -/
  B : ℝ
  /-- Lead-acceleration feedback gain `C` (1). -/
  C : ℝ

end StateAndParams

/-! ## 2. Policies, Nominal Controller, and Car-Following Vector Field -/

section Dynamics

/-- Range policy $V(D) = \min\{\kappa (D - D_{\mathrm{st}}), v_{\mathrm{max}}\}$. -/
def rangePolicyV (P : CCCParams) (D : ℝ) : ℝ :=
  min (P.kappa * (D - P.dSt)) P.vMax

theorem rangePolicyV_def (P : CCCParams) :
    rangePolicyV P = fun D : ℝ ↦ min (P.kappa * (D - P.dSt)) P.vMax := by rfl

@[simp, grind =]
theorem rangePolicyV_apply (P : CCCParams) (D : ℝ) :
    rangePolicyV P D = min (P.kappa * (D - P.dSt)) P.vMax := by rfl

/-- Speed policy $W(v_{\mathrm{L}}) = \min\{v_{\mathrm{L}}, v_{\mathrm{max}}\}$. -/
def speedPolicyW (P : CCCParams) (vL : ℝ) : ℝ :=
  min vL P.vMax

theorem speedPolicyW_def (P : CCCParams) :
    speedPolicyW P = fun vL : ℝ ↦ min vL P.vMax := by rfl

@[simp, grind =]
theorem speedPolicyW_apply (P : CCCParams) (vL : ℝ) :
    speedPolicyW P vL = min vL P.vMax := by rfl

/-- Nominal CCC controller $k_{\mathrm{d}}(x) = A(V(D) - v) + B(W(v_{\mathrm{L}}) - v) +
C a_{\mathrm{L}}(v_{\mathrm{L}})$. -/
def cccDesiredLaw (P : CCCParams) (G : CCCGains) (aL : ℝ → ℝ) (x : CCCState) : ℝ :=
  G.A * (rangePolicyV P (stateDist x) - stateVel x) +
    G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) +
    G.C * aL (stateLeadVel x)

theorem cccDesiredLaw_def (P : CCCParams) (G : CCCGains) (aL : ℝ → ℝ) :
    cccDesiredLaw P G aL = fun x : CCCState ↦
      G.A * (rangePolicyV P (stateDist x) - stateVel x) +
        G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) +
        G.C * aL (stateLeadVel x) := by rfl

@[simp, grind =]
theorem cccDesiredLaw_apply (P : CCCParams) (G : CCCGains) (aL : ℝ → ℝ) (x : CCCState) :
    cccDesiredLaw P G aL x =
      G.A * (rangePolicyV P (stateDist x) - stateVel x) +
        G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) +
        G.C * aL (stateLeadVel x) := by rfl

/-- Nonnegativity of the Lipschitz constant of `cccDesiredLaw`. -/
theorem cccDesiredLaw_lip_nonneg (P : CCCParams) (G : CCCGains) (KaL : ℝ≥0) :
    0 ≤ |G.A| * P.kappa + |G.A| + |G.B| + |G.B| + |G.C| * (KaL : ℝ) := by
  have h1 : 0 ≤ |G.A| * P.kappa := mul_nonneg (abs_nonneg _) P.kappa_pos.le
  have h2 : 0 ≤ |G.C| * (KaL : ℝ) := mul_nonneg (abs_nonneg _) KaL.coe_nonneg
  linarith [abs_nonneg G.A, abs_nonneg G.B]

/-- Global Lipschitz constant of `cccDesiredLaw P G aL` as an `ℝ≥0`. -/
noncomputable def cccDesiredLawLip (P : CCCParams) (G : CCCGains) (KaL : ℝ≥0) : ℝ≥0 :=
  ⟨|G.A| * P.kappa + |G.A| + |G.B| + |G.B| + |G.C| * (KaL : ℝ),
    cccDesiredLaw_lip_nonneg P G KaL⟩

theorem cccDesiredLawLip_def (P : CCCParams) (G : CCCGains) (KaL : ℝ≥0) :
    cccDesiredLawLip P G KaL =
      ⟨|G.A| * P.kappa + |G.A| + |G.B| + |G.B| + |G.C| * (KaL : ℝ),
        cccDesiredLaw_lip_nonneg P G KaL⟩ := by rfl

@[simp, grind =]
theorem coe_cccDesiredLawLip (P : CCCParams) (G : CCCGains) (KaL : ℝ≥0) :
    (cccDesiredLawLip P G KaL : ℝ) =
      |G.A| * P.kappa + |G.A| + |G.B| + |G.B| + |G.C| * (KaL : ℝ) := by rfl

/-- Drift vector field $f(x) = [v_{\mathrm{L}} - v,\ -p(v),\ a_{\mathrm{L}}(v_{\mathrm{L}})]^\top$
of the car-following dynamics. -/
noncomputable def cccDrift (p : ℝ → ℝ) (aL : ℝ → ℝ) (x : CCCState) : CCCState :=
  mkCCCState (stateLeadVel x - stateVel x) (-p (stateVel x)) (aL (stateLeadVel x))

theorem cccDrift_def (p : ℝ → ℝ) (aL : ℝ → ℝ) (x : CCCState) :
    cccDrift p aL x =
      mkCCCState (stateLeadVel x - stateVel x) (-p (stateVel x)) (aL (stateLeadVel x)) := by rfl

@[simp, grind =]
theorem cccDrift_apply_zero (p aL : ℝ → ℝ) (x : CCCState) :
    cccDrift p aL x 0 = stateLeadVel x - stateVel x := by rfl

@[simp, grind =]
theorem cccDrift_apply_one (p aL : ℝ → ℝ) (x : CCCState) :
    cccDrift p aL x 1 = -p (stateVel x) := by rfl

@[simp, grind =]
theorem cccDrift_apply_two (p aL : ℝ → ℝ) (x : CCCState) :
    cccDrift p aL x 2 = aL (stateLeadVel x) := by rfl

@[grind =]
theorem stateDist_cccDrift (p aL : ℝ → ℝ) (x : CCCState) :
    stateDist (cccDrift p aL x) = stateLeadVel x - stateVel x := by rfl

@[grind =]
theorem stateVel_cccDrift (p aL : ℝ → ℝ) (x : CCCState) :
    stateVel (cccDrift p aL x) = -p (stateVel x) := by rfl

@[grind =]
theorem stateLeadVel_cccDrift (p aL : ℝ → ℝ) (x : CCCState) :
    stateLeadVel (cccDrift p aL x) = aL (stateLeadVel x) := by rfl

/-- Control input vector $g(x) = [0, 1, 0]^\top$ of the car-following dynamics. -/
noncomputable def cccInputVec (_ : CCCState) : CCCState :=
  mkCCCState 0 1 0

theorem cccInputVec_def (x : CCCState) : cccInputVec x = mkCCCState 0 1 0 := by rfl

@[simp, grind =]
theorem cccInputVec_apply_zero (x : CCCState) : cccInputVec x 0 = 0 := by rfl

@[simp, grind =]
theorem cccInputVec_apply_one (x : CCCState) : cccInputVec x 1 = 1 := by rfl

@[simp, grind =]
theorem cccInputVec_apply_two (x : CCCState) : cccInputVec x 2 = 0 := by rfl

@[grind =]
theorem stateDist_cccInputVec (x : CCCState) : stateDist (cccInputVec x) = 0 := by rfl

@[grind =]
theorem stateVel_cccInputVec (x : CCCState) : stateVel (cccInputVec x) = 1 := by rfl

@[grind =]
theorem stateLeadVel_cccInputVec (x : CCCState) : stateLeadVel (cccInputVec x) = 0 := by rfl

/-- Open-loop car-following vector field `cccDrift p aL x + u • cccInputVec x`. -/
noncomputable def cccSystemField (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) : CCCState :=
  cccDrift p aL x + u • cccInputVec x

theorem cccSystemField_def (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    cccSystemField p aL x u = cccDrift p aL x + u • cccInputVec x := by rfl

@[simp, grind =]
theorem cccSystemField_apply (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    cccSystemField p aL x u = cccDrift p aL x + u • cccInputVec x := by rfl

@[grind =]
theorem stateDist_cccSystemField (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    stateDist (cccSystemField p aL x u) = stateLeadVel x - stateVel x := by
  change (cccDrift p aL x).ofLp 0 + u * (cccInputVec x).ofLp 0 = stateLeadVel x - stateVel x
  rw [← stateDist_apply, ← stateDist_apply, stateDist_cccDrift, stateDist_cccInputVec]
  ring

@[grind =]
theorem stateVel_cccSystemField (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    stateVel (cccSystemField p aL x u) = u - p (stateVel x) := by
  change (cccDrift p aL x).ofLp 1 + u * (cccInputVec x).ofLp 1 = u - p (stateVel x)
  rw [← stateVel_apply, ← stateVel_apply, stateVel_cccDrift, stateVel_cccInputVec]
  ring

@[grind =]
theorem stateLeadVel_cccSystemField (p aL : ℝ → ℝ) (x : CCCState) (u : ℝ) :
    stateLeadVel (cccSystemField p aL x u) = aL (stateLeadVel x) := by
  change (cccDrift p aL x).ofLp 2 + u * (cccInputVec x).ofLp 2 = aL (stateLeadVel x)
  rw [← stateLeadVel_apply, ← stateLeadVel_apply, stateLeadVel_cccDrift, stateLeadVel_cccInputVec]
  ring

/-- Nominal CCC controller with exogenous time-varying lead acceleration `aL : ℝ → ℝ`:
$k_{\mathrm{d}}(t, x) = A(V(D) - v) + B(W(v_{\mathrm{L}}) - v) + C a_{\mathrm{L}}(t)$. -/
def cccDesiredLawTime (P : CCCParams) (G : CCCGains) (aL : ℝ → ℝ) (t : ℝ) (x : CCCState) : ℝ :=
  G.A * (rangePolicyV P (stateDist x) - stateVel x) +
    G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) +
    G.C * aL t

theorem cccDesiredLawTime_def (P : CCCParams) (G : CCCGains) (aL : ℝ → ℝ) :
    cccDesiredLawTime P G aL = fun t : ℝ ↦ fun x : CCCState ↦
      G.A * (rangePolicyV P (stateDist x) - stateVel x) +
        G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) +
        G.C * aL t := by rfl

@[simp, grind =]
theorem cccDesiredLawTime_apply (P : CCCParams) (G : CCCGains) (aL : ℝ → ℝ) (t : ℝ)
    (x : CCCState) :
    cccDesiredLawTime P G aL t x =
      G.A * (rangePolicyV P (stateDist x) - stateVel x) +
        G.B * (speedPolicyW P (stateLeadVel x) - stateVel x) +
        G.C * aL t := by rfl

theorem cccDesiredLawTime_eq_cccDesiredLaw_const (P : CCCParams) (G : CCCGains) (aL : ℝ → ℝ)
    (t : ℝ) (x : CCCState) :
    cccDesiredLawTime P G aL t x = cccDesiredLaw P G (fun _ ↦ aL t) x := by rfl

/-- Time-varying drift vector field
$f(t, x) = [v_{\mathrm{L}} - v,\ -p(v),\ a_{\mathrm{L}}(t)]^\top$
for exogenous lead-vehicle acceleration `aL : ℝ → ℝ`. -/
noncomputable def cccDriftTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) : CCCState :=
  mkCCCState (stateLeadVel x - stateVel x) (-p (stateVel x)) (aL t)

theorem cccDriftTime_def (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    cccDriftTime p aL t x =
      mkCCCState (stateLeadVel x - stateVel x) (-p (stateVel x)) (aL t) := by rfl

@[simp, grind =]
theorem cccDriftTime_apply_zero (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    cccDriftTime p aL t x 0 = stateLeadVel x - stateVel x := by rfl

@[simp, grind =]
theorem cccDriftTime_apply_one (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    cccDriftTime p aL t x 1 = -p (stateVel x) := by rfl

@[simp, grind =]
theorem cccDriftTime_apply_two (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    cccDriftTime p aL t x 2 = aL t := by rfl

@[grind =]
theorem stateDist_cccDriftTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    stateDist (cccDriftTime p aL t x) = stateLeadVel x - stateVel x := by rfl

@[grind =]
theorem stateVel_cccDriftTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    stateVel (cccDriftTime p aL t x) = -p (stateVel x) := by rfl

@[grind =]
theorem stateLeadVel_cccDriftTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    stateLeadVel (cccDriftTime p aL t x) = aL t := by rfl

theorem cccDriftTime_eq_cccDrift_const (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) :
    cccDriftTime p aL t x = cccDrift p (fun _ ↦ aL t) x := by rfl

/-- Open-loop car-following vector field with exogenous time-varying lead acceleration `aL(t)`:
`cccDriftTime p aL t x + u • cccInputVec x`. -/
noncomputable def cccSystemFieldTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) (u : ℝ) : CCCState :=
  cccDriftTime p aL t x + u • cccInputVec x

theorem cccSystemFieldTime_def (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) (u : ℝ) :
    cccSystemFieldTime p aL t x u = cccDriftTime p aL t x + u • cccInputVec x := by rfl

@[simp, grind =]
theorem cccSystemFieldTime_apply (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) (u : ℝ) :
    cccSystemFieldTime p aL t x u = cccDriftTime p aL t x + u • cccInputVec x := by rfl

@[grind =]
theorem stateDist_cccSystemFieldTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) (u : ℝ) :
    stateDist (cccSystemFieldTime p aL t x u) = stateLeadVel x - stateVel x := by
  change (cccDriftTime p aL t x).ofLp 0 + u * (cccInputVec x).ofLp 0 = stateLeadVel x - stateVel x
  rw [← stateDist_apply, ← stateDist_apply, stateDist_cccDriftTime, stateDist_cccInputVec]
  ring

@[grind =]
theorem stateVel_cccSystemFieldTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) (u : ℝ) :
    stateVel (cccSystemFieldTime p aL t x u) = u - p (stateVel x) := by
  change (cccDriftTime p aL t x).ofLp 1 + u * (cccInputVec x).ofLp 1 = u - p (stateVel x)
  rw [← stateVel_apply, ← stateVel_apply, stateVel_cccDriftTime, stateVel_cccInputVec]
  ring

@[grind =]
theorem stateLeadVel_cccSystemFieldTime (p aL : ℝ → ℝ) (t : ℝ) (x : CCCState) (u : ℝ) :
    stateLeadVel (cccSystemFieldTime p aL t x u) = aL t := by
  change (cccDriftTime p aL t x).ofLp 2 + u * (cccInputVec x).ofLp 2 = aL t
  rw [← stateLeadVel_apply, ← stateLeadVel_apply, stateLeadVel_cccDriftTime,
    stateLeadVel_cccInputVec]
  ring

end Dynamics

/-! ## 3. Safety Indicators and Safe Sets -/

section SafetyMeasures

/-- Distance safety indicator $h_{\mathrm{D}}(x) = D - D_{\mathrm{sf}}$. -/
def distBarrier (P : CCCParams) (x : CCCState) : ℝ :=
  stateDist x - P.dSf

/-- Distance safe set $\mathcal{S}_{\mathrm{D}} = \{x \in \mathbb{R}^3 : D \geq D_{\mathrm{sf}}\}$.
-/
def distSafeSet (P : CCCParams) : Set CCCState :=
  {x : CCCState | P.dSf ≤ stateDist x}

theorem distBarrier_def (P : CCCParams) :
    distBarrier P = fun x : CCCState ↦ stateDist x - P.dSf := by rfl

theorem distSafeSet_def (P : CCCParams) :
    distSafeSet P = {x : CCCState | P.dSf ≤ stateDist x} := by rfl

@[simp, grind =]
theorem distBarrier_apply (P : CCCParams) (x : CCCState) :
    distBarrier P x = stateDist x - P.dSf := by rfl

@[simp, grind =]
theorem mem_distSafeSet_iff (P : CCCParams) (x : CCCState) :
    x ∈ distSafeSet P ↔ P.dSf ≤ stateDist x := by rfl

theorem mem_distSafeSet_iff_nonneg (P : CCCParams) (x : CCCState) :
    x ∈ distSafeSet P ↔ 0 ≤ distBarrier P x := by
  simp only [mem_distSafeSet_iff P, distBarrier_apply P, sub_nonneg]

/-- Time-headway safety indicator $h_{\mathrm{TH}}(x) = (D - D_{\mathrm{sf}}) / T_{\mathrm{h}} - v$.
-/
noncomputable def headwayBarrier (P : CCCParams) (x : CCCState) : ℝ :=
  (stateDist x - P.dSf) / P.th - stateVel x

/-- Time-headway safe set $\mathcal{S}_{\mathrm{TH}} = \{x \in \mathbb{R}^3 : D \geq
D_{\mathrm{sf}} + T_{\mathrm{h}} v\}$. -/
def headwaySafeSet (P : CCCParams) : Set CCCState :=
  {x : CCCState | P.dSf + P.th * stateVel x ≤ stateDist x}

theorem headwayBarrier_def (P : CCCParams) :
    headwayBarrier P = fun x : CCCState ↦ (stateDist x - P.dSf) / P.th - stateVel x := by rfl

theorem headwaySafeSet_def (P : CCCParams) :
    headwaySafeSet P = {x : CCCState | P.dSf + P.th * stateVel x ≤ stateDist x} := by rfl

@[simp, grind =]
theorem headwayBarrier_apply (P : CCCParams) (x : CCCState) :
    headwayBarrier P x = (stateDist x - P.dSf) / P.th - stateVel x := by rfl

@[simp, grind =]
theorem mem_headwaySafeSet_iff (P : CCCParams) (x : CCCState) :
    x ∈ headwaySafeSet P ↔ P.dSf + P.th * stateVel x ≤ stateDist x := by rfl

theorem mem_headwaySafeSet_iff_nonneg (P : CCCParams) (x : CCCState) :
    x ∈ headwaySafeSet P ↔ 0 ≤ headwayBarrier P x := by
  rw [mem_headwaySafeSet_iff, headwayBarrier_apply, sub_nonneg, le_div_iff₀ P.th_pos]
  constructor <;> intro h <;> linarith

/-- Time-to-conflict safety indicator $h_{\mathrm{TTC}}(x) =
(D - D_{\mathrm{sf}}) / T_{\mathrm{c}} + v_{\mathrm{L}} - v$. -/
noncomputable def ttcBarrier (P : CCCParams) (x : CCCState) : ℝ :=
  (stateDist x - P.dSf) / P.ttc + stateLeadVel x - stateVel x

/-- Time-to-conflict safe set $\mathcal{S}_{\mathrm{TTC}} = \{x \in \mathbb{R}^3 : D \geq
D_{\mathrm{sf}} + T_{\mathrm{c}}(v - v_{\mathrm{L}})\}$. -/
def ttcSafeSet (P : CCCParams) : Set CCCState :=
  {x : CCCState | P.dSf + P.ttc * (stateVel x - stateLeadVel x) ≤ stateDist x}

theorem ttcBarrier_def (P : CCCParams) :
    ttcBarrier P = fun x : CCCState ↦
      (stateDist x - P.dSf) / P.ttc + stateLeadVel x - stateVel x := by rfl

theorem ttcSafeSet_def (P : CCCParams) :
    ttcSafeSet P = {x : CCCState | P.dSf + P.ttc * (stateVel x - stateLeadVel x) ≤ stateDist x} :=
  by rfl

@[simp, grind =]
theorem ttcBarrier_apply (P : CCCParams) (x : CCCState) :
    ttcBarrier P x = (stateDist x - P.dSf) / P.ttc + stateLeadVel x - stateVel x := by rfl

@[simp, grind =]
theorem mem_ttcSafeSet_iff (P : CCCParams) (x : CCCState) :
    x ∈ ttcSafeSet P ↔ P.dSf + P.ttc * (stateVel x - stateLeadVel x) ≤ stateDist x := by rfl

theorem mem_ttcSafeSet_iff_nonneg (P : CCCParams) (x : CCCState) :
    x ∈ ttcSafeSet P ↔ 0 ≤ ttcBarrier P x := by
  rw [mem_ttcSafeSet_iff, ttcBarrier_apply]
  have hiff : 0 ≤ (stateDist x - P.dSf) / P.ttc + stateLeadVel x - stateVel x ↔
      stateVel x - stateLeadVel x ≤ (stateDist x - P.dSf) / P.ttc := by
    constructor <;> intro h <;> linarith
  rw [hiff, le_div_iff₀ P.ttc_pos]
  constructor <;> intro h <;> linarith

end SafetyMeasures

/-! ## 4. Stability Conditions and Concrete Parameter Sets -/

section StabilityAndTableI

/-- Plant stability condition: `0 ≤ A` and `-B ≤ A` (equivalently `0 ≤ A + B`). -/
def IsPlantStable (G : CCCGains) : Prop :=
  0 ≤ G.A ∧ -G.B ≤ G.A

theorem isPlantStable_def (G : CCCGains) : IsPlantStable G = (0 ≤ G.A ∧ -G.B ≤ G.A) := by rfl

@[simp, grind =]
theorem isPlantStable_iff {G : CCCGains} : IsPlantStable G ↔ 0 ≤ G.A ∧ -G.B ≤ G.A := by rfl

/-- String stability condition: `0 ≤ A`, `2 * ((1 - C) * κ - B) ≤ A`, and `C ≤ 1`. -/
def IsStringStable (P : CCCParams) (G : CCCGains) : Prop :=
  0 ≤ G.A ∧ 2 * ((1 - G.C) * P.kappa - G.B) ≤ G.A ∧ G.C ≤ 1

theorem isStringStable_def (P : CCCParams) (G : CCCGains) :
    IsStringStable P G = (0 ≤ G.A ∧ 2 * ((1 - G.C) * P.kappa - G.B) ≤ G.A ∧ G.C ≤ 1) := by rfl

@[simp, grind =]
theorem isStringStable_iff {P : CCCParams} {G : CCCGains} :
    IsStringStable P G ↔ 0 ≤ G.A ∧ 2 * ((1 - G.C) * P.kappa - G.B) ≤ G.A ∧ G.C ≤ 1 := by
  rfl

/-- Concrete nominal CCC parameters: `D_st = 5`, `κ = 0.6`, `v_max = 15`, `D_sf = 1`,
`T_h = 1.67`, `T_c = 1.67`. -/
noncomputable def tableIParams : CCCParams where
  dSt := 5
  kappa := 3 / 5
  vMax := 15
  dSf := 1
  th := 167 / 100
  ttc := 167 / 100
  kappa_pos := by norm_num
  th_pos := by norm_num
  ttc_pos := by norm_num

/-- Concrete safe CCC gains (point P): `(A, B, C) = (0.4, 0.6, 0)`. -/
noncomputable def tableIGainsP : CCCGains where
  A := 2 / 5
  B := 3 / 5
  C := 0

/-- Concrete unsafe CCC gains (point Q): `(A, B, C) = (0.4, 0.3, 0)`. -/
noncomputable def tableIGainsQ : CCCGains where
  A := 2 / 5
  B := 3 / 10
  C := 0

@[simp, grind =] theorem tableIParams_dSt : tableIParams.dSt = 5 := by rfl
@[simp, grind =] theorem tableIParams_kappa : tableIParams.kappa = 3 / 5 := by rfl
@[simp, grind =] theorem tableIParams_vMax : tableIParams.vMax = 15 := by rfl
@[simp, grind =] theorem tableIParams_dSf : tableIParams.dSf = 1 := by rfl
@[simp, grind =] theorem tableIParams_th : tableIParams.th = 167 / 100 := by rfl
@[simp, grind =] theorem tableIParams_ttc : tableIParams.ttc = 167 / 100 := by rfl

@[simp, grind =] theorem tableIGainsP_A : tableIGainsP.A = 2 / 5 := by rfl
@[simp, grind =] theorem tableIGainsP_B : tableIGainsP.B = 3 / 5 := by rfl
@[simp, grind =] theorem tableIGainsP_C : tableIGainsP.C = 0 := by rfl

@[simp, grind =] theorem tableIGainsQ_A : tableIGainsQ.A = 2 / 5 := by rfl
@[simp, grind =] theorem tableIGainsQ_B : tableIGainsQ.B = 3 / 10 := by rfl
@[simp, grind =] theorem tableIGainsQ_C : tableIGainsQ.C = 0 := by rfl

end StabilityAndTableI

end Papers.arxiv_2309_00074
