module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v1), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08540.Examples

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Case-Study Models: Residential Building and Centrifugal Compressor

This module formalizes Sections 4.3 and 4.4 of Zagorowska, Falugi, O'Dwyer, and Kerrigan,
*Automatic scenario generation for efficient solution of robust optimal control problems*
(`arXiv:2303.08540v1`, DOI `10.1002/rnc.7038`), under standard Lean axioms:

1. **Single-zone residential building model (Section 4.3)**: three-state linear thermal dynamics
   with multiplicative matrix uncertainties $\delta_{i,j}, \eta_j$, initial-state uncertainties
   $d^{\mathrm{wall}}, d^{\mathrm{corr}} \in [-0.5, 0.5]$, day/night disturbance scaling, smooth
   control saturation, and comfort bounds packaged as `buildingProblem` (`buildingCaseA`,
   `buildingCaseB`) satisfying `IsC1Problem` and `IsCompactUncertainty`.
2. **Centrifugal compressor model (Section 4.4)**: quadratic pressure-ratio map `compressorMap`,
   smooth torque and recycle-valve saturations, five-state nonlinear ODE `compressorODE` proved
   $C^1$ on the open positive-pressure-drop operating region
   $\{p_s < p_{\mathrm{in}} \land p_{\mathrm{out}} < p_d \land p_s < p_d\}$, and the
   9-dimensional uncertainty hypercube with $2^9 = 512$ extreme parameter vertices.

## Source correspondence

Anchored to `mainArxiv.tex` (`arXiv:2303.08540v1`):
- Section 4.3 (`\eqref{eq:BuildingSimple}`–`\eqref{eq:SmoothSaturation}`, Table 1
  `\label{tbl:Uncertainties}`): `buildingA`, `buildingB`, `buildingW`, `buildingDistScale`,
  `buildingSat`, `buildingProblem`, `buildingCaseA`, `buildingCaseB`,
  `buildingProblem_isC1Problem`, `buildingProblem_isCompactUncertainty`,
  `buildingCaseA_isC1_and_compact`, `buildingCaseB_isC1_and_compact`.
- Section 4.4 (`\label{sec:Compressors}`, `\eqref{eq:CompressorSystemCortinovisMultipleRecycle}`–
  `\eqref{eqn:mass-flows}`, `\eqref{eq:CompressorObjective}`,
  `\eqref{eqn:CompressorConstraints}`): `compressorMap`, `compressorMapNominalCoeff`,
  `contDiff_compressorMap`, `compressorRecycleSat`, `compressorTorqueSat`,
  `CompressorParameters`, `compressorNominalParams`, `compressorOperatingRegion`, `compressorODE`,
  `contDiffOn_compressorODE`, `compressorUncertaintyBox`, `compressorExtremeVertices`,
  `card_compressorExtremeVertices`, `compressorDesiredFlow`, `compressorHorizon`,
  `compressorStageIntegrand`, `compressorStageIntegrand_def`,
  `contDiff_compressorStageIntegrand`, `compressorStateConstraints`,
  `compressorStateConstraints_def`, `contDiff_compressorStateConstraints`,
  `compressorStateConstraints_nonpos_iff`.
-/

public section

namespace Papers.arxiv_2303_08540

open Set
open scoped BigOperators

/-! ### 1. Single-Zone Residential Building Case-Study Model -/

section BuildingModel

/-- Nominal state-transition matrix $A \in \mathbb{R}^{3 \times 3}$ of the building model. -/
def buildingA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0.8511 | ⟨0, _⟩, ⟨1, _⟩ => 0.0541 | ⟨0, _⟩, ⟨2, _⟩ => 0.0707
    | ⟨1, _⟩, ⟨0, _⟩ => 0.1293 | ⟨1, _⟩, ⟨1, _⟩ => 0.8635 | ⟨1, _⟩, ⟨2, _⟩ => 0.0055
    | ⟨2, _⟩, ⟨0, _⟩ => 0.0989 | ⟨2, _⟩, ⟨1, _⟩ => 0.0032 | ⟨2, _⟩, ⟨2, _⟩ => 0.7541

/-- Nominal input vector $B = 10^{-3} [3.5, 0.3, 0.2]^{\mathsf{T}}$ of the building model. -/
def buildingB : Fin 3 → ℝ
  | ⟨0, _⟩ => 0.0035 | ⟨1, _⟩ => 0.0003 | ⟨2, _⟩ => 0.0002

/-- Nominal disturbance matrix $W \in \mathbb{R}^{3 \times 3}$ (entries scaled by $10^{-3}$). -/
def buildingW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0.022217  | ⟨0, _⟩, ⟨1, _⟩ => 0.0017912 | ⟨0, _⟩, ⟨2, _⟩ => 0.0422123
    | ⟨1, _⟩, ⟨0, _⟩ => 0.0015376 | ⟨1, _⟩, ⟨1, _⟩ => 0.0006944 | ⟨1, _⟩, ⟨2, _⟩ => 0.00229214
    | ⟨2, _⟩, ⟨0, _⟩ => 0.1031813 | ⟨2, _⟩, ⟨1, _⟩ => 0.0001032 | ⟨2, _⟩, ⟨2, _⟩ => 0.1960444

/-- Daytime indicator for the 48-hour building horizon (15-min steps, 48-step day/night blocks). -/
def buildingIsDay (k : ℕ) : Bool := (k / 48) % 2 == 0
/-- Lower indoor temperature comfort bound: $23^{\circ}\mathrm{C}$ day, $17^{\circ}\mathrm{C}$
night. -/
def buildingTMin (k : ℕ) : ℝ := if buildingIsDay k then 23 else 17
/-- Upper indoor temperature comfort bound $T_{\max} = 26^{\circ}\mathrm{C}$. -/
def buildingTMax : ℝ := 26

/-- Affine map scaling $w \in [0, 1]^3$ onto the physical daytime box
$[4, 6] \times [4, 6] \times [6, 8]$ or nighttime box $[0, 2] \times \{0\} \times [2, 4]$. -/
def buildingDistScale (k : ℕ) (w : Vec 3) : Vec 3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    if buildingIsDay k then
      match j with | ⟨0, _⟩ => 4 + 2 * w 0 | ⟨1, _⟩ => 4 + 2 * w 1 | ⟨2, _⟩ => 6 + 2 * w 2
    else
      match j with | ⟨0, _⟩ => 2 * w 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2 + 2 * w 2

/-- During daytime steps, `buildingDistScale k` maps $[0, 1]^3$ into
$[4, 6] \times [4, 6] \times [6, 8]$. -/
theorem buildingDistScale_mem_day {k : ℕ} (hk : buildingIsDay k = true) {w : Vec 3}
    (hw : ∀ j : Fin 3, w j ∈ Set.Icc (0 : ℝ) 1) :
    buildingDistScale k w 0 ∈ Set.Icc (4 : ℝ) 6 ∧
      buildingDistScale k w 1 ∈ Set.Icc (4 : ℝ) 6 ∧
      buildingDistScale k w 2 ∈ Set.Icc (6 : ℝ) 8 := by
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [buildingDistScale, hk, ↓reduceIte] <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- During nighttime steps, `buildingDistScale k` maps $[0, 1]^3$ into
$[0, 2] \times \{0\} \times [2, 4]$. -/
theorem buildingDistScale_mem_night {k : ℕ} (hk : buildingIsDay k = false) {w : Vec 3}
    (hw : ∀ j : Fin 3, w j ∈ Set.Icc (0 : ℝ) 1) :
    buildingDistScale k w 0 ∈ Set.Icc (0 : ℝ) 2 ∧
      buildingDistScale k w 1 = 0 ∧
      buildingDistScale k w 2 ∈ Set.Icc (2 : ℝ) 4 := by
  have h0 := hw 0; have h2 := hw 2
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩ <;>
    simp only [buildingDistScale, hk, Bool.false_eq_true, ↓reduceIte] <;>
    linarith [h0.1, h0.2, h2.1, h2.2]

/-- Smooth heating/cooling control saturation with
$(\beta_0, \beta_1, \beta_2, \beta_3) = (-5030, 2.937, 0.003, 1207)$. -/
noncomputable def buildingSat (u : ℝ) : ℝ := smoothSat (-5030) 2.937 0.003 1207 u
/-- Definitional unfolding of `buildingSat`. -/
theorem buildingSat_def (u : ℝ) : buildingSat u = smoothSat (-5030) 2.937 0.003 1207 u := by
  unfold buildingSat; rfl
/-- `buildingSat` is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_buildingSat : ContDiff ℝ 1 buildingSat :=
  contDiff_smoothSat (-5030) (by norm_num : (0 : ℝ) < 2.937) 0.003 1207
/-- Strict range bounds for `buildingSat` on $\mathbb{R}$. -/
theorem buildingSat_mem_Ioo (u : ℝ) :
    -5030 / 2.937 + 1207 < buildingSat u ∧ buildingSat u < 1207 :=
  smoothSat_mem_Ioo_of_neg (by norm_num) (by norm_num) 0.003 1207 u

/-- Perturbed state matrix $A(d)$ with entries $a_{i,j} \delta_{i,j}$ ($d_0, \dots, d_8$). -/
def buildingParamA (d : Vec 14) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ buildingA i j * d ⟨3 * i.1 + j.1, by omega⟩
/-- Perturbed building input vector $B(d)$ with entries $b_i \eta_i$ ($d_9, d_{10}, d_{11}$). -/
def buildingParamB (d : Vec 14) (i : Fin 3) : ℝ := buildingB i * d ⟨9 + i.1, by omega⟩
/-- Nominal initial temperature vector $x_0 = [25, 24, 24]^{\mathsf{T}}\,^{\circ}\mathrm{C}$. -/
def buildingInitState : Vec 3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦ match i with | ⟨0, _⟩ => 25 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 24
/-- Effective state at stage $k$: adds initial uncertainties $(0, d^{\mathrm{wall}},
d^{\mathrm{corr}}) = (0, d_{12}, d_{13})$ at $k = 0$, and returns $x_k$ for $k \ge 1$. -/
def buildingEffState (k : ℕ) (x : Vec 3) (d : Vec 14) : Vec 3 :=
  if k = 0 then
    WithLp.toLp 2 fun i : Fin 3 ↦
      match i with | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 1 + d 12 | ⟨2, _⟩ => x 2 + d 13
  else x

/-- One-step parametrically uncertain discrete-time building transition
$x_{k+1} = A(d) x_k^{\mathrm{eff}} + B(d) u_k^{\mathrm{sat}} + W w_k^{\mathrm{phys}}$. -/
noncomputable def buildingDynamics (k : ℕ) (x : Vec 3) (u : Vec 1) (w : Vec 3) (d : Vec 14) :
    Vec 3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    (∑ j : Fin 3, buildingParamA d i j * buildingEffState k x d j) +
      buildingParamB d i * buildingSat (u 0) +
      ∑ j : Fin 3, buildingW i j * buildingDistScale k w j

/-- Lower bounds for the 14 building parameters (`lo` for $\delta_{i,j}, \eta_j$; $-0.5$ for
$d^{\mathrm{wall}}, d^{\mathrm{corr}}$). -/
def buildingParamLo (lo : ℝ) (i : Fin 14) : ℝ := if i.1 < 12 then lo else -0.5
/-- Upper bounds for the 14 building parameters (`hi` for $\delta_{i,j}, \eta_j$; $0.5$ for
$d^{\mathrm{wall}}, d^{\mathrm{corr}}$). -/
def buildingParamHi (hi : ℝ) (i : Fin 14) : ℝ := if i.1 < 12 then hi else 0.5

/-- Single-zone building robust optimal control problem over horizon $N$ with parametric multiplier
range $[\mathrm{lo}, \mathrm{hi}]$, affine temperature feedback $u_k = K x_k^{\mathrm{temp}} + q_k$,
control-effort objective $\frac{1}{N} \sum_{k=0}^{N-1} u_k^2$, and comfort bounds
$T_{\min}(k) \le x_k^{\mathrm{temp}} \le T_{\max}$. -/
noncomputable def buildingProblem (N : ℕ) (lo hi : ℝ) :
    RobustControlProblem N 3 1 3 14 1 1 2 where
  initState := buildingInitState
  dynamics k x u w d := buildingDynamics k.1 x u w d
  policy k xh qh r := scalarVec (r 0 * xh (Fin.last k.1) 0 + qh (Fin.last k.1) 0)
  terminalCost _ _ _ := 0
  stageCost _ _ u _ _ := (u 0) ^ 2 / (N : ℝ)
  stageConstraint k x _ _ _ :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then buildingTMin k.1 - x 0 else x 0 - buildingTMax
  distSet := {w : Vec 3 | ∀ j : Fin 3, w j ∈ Set.Icc (0 : ℝ) 1}
  constDistSet :=
    {d : Vec 14 | ∀ i : Fin 14, d i ∈ Set.Icc (buildingParamLo lo i) (buildingParamHi hi i)}

/-- Building Case A ($N = 192$, 48 hours, $\delta_{i,j}, \eta_j \in [0.98, 1.02]$). -/
noncomputable def buildingCaseA : RobustControlProblem 192 3 1 3 14 1 1 2 :=
  buildingProblem 192 0.98 1.02
/-- Definitional unfolding of `buildingCaseA`. -/
theorem buildingCaseA_def : buildingCaseA = buildingProblem 192 0.98 1.02 := by
  unfold buildingCaseA; rfl
/-- Building Case B ($N = 192$, 48 hours, $\delta_{i,j}, \eta_j \in [0.96, 1.03]$). -/
noncomputable def buildingCaseB : RobustControlProblem 192 3 1 3 14 1 1 2 :=
  buildingProblem 192 0.96 1.03
/-- Definitional unfolding of `buildingCaseB`. -/
theorem buildingCaseB_def : buildingCaseB = buildingProblem 192 0.96 1.03 := by
  unfold buildingCaseB; rfl

/-- `buildingProblem N lo hi` satisfies `IsC1Problem` for every horizon $N$ and `lo, hi`. -/
theorem buildingProblem_isC1Problem (N : ℕ) (lo hi : ℝ) :
    (buildingProblem N lo hi).IsC1Problem where
  contDiff_dynamics k := contDiff_piLp' 2 fun i ↦ by
    have heff : ∀ j : Fin 3, ContDiff ℝ 1
        (fun v : StageInput 3 1 3 14 ↦ buildingEffState k.1 v.x v.d j) := fun j ↦ by
      by_cases hk0 : k.1 = 0
      · fin_cases j <;> simp only [buildingEffState, hk0, ↓reduceIte]
        · exact contDiff_stageX_coord 0
        · exact (contDiff_stageX_coord 1).add (contDiff_stageD_coord 12)
        · exact (contDiff_stageX_coord 2).add (contDiff_stageD_coord 13)
      · simp only [buildingEffState, hk0, ↓reduceIte]; exact contDiff_stageX_coord j
    have hdist : ∀ j : Fin 3, ContDiff ℝ 1
        (fun v : StageInput 3 1 3 14 ↦ buildingDistScale k.1 v.w j) := fun j ↦ by
      cases hday : buildingIsDay k.1
      · fin_cases j <;> simp only [buildingDistScale, hday, Bool.false_eq_true, ↓reduceIte]
        · exact contDiff_const.mul (contDiff_stageW_coord 0)
        · exact contDiff_const
        · exact contDiff_const.add (contDiff_const.mul (contDiff_stageW_coord 2))
      · fin_cases j <;> simp only [buildingDistScale, hday, ↓reduceIte]
        · exact contDiff_const.add (contDiff_const.mul (contDiff_stageW_coord 0))
        · exact contDiff_const.add (contDiff_const.mul (contDiff_stageW_coord 1))
        · exact contDiff_const.add (contDiff_const.mul (contDiff_stageW_coord 2))
    have hA : ContDiff ℝ 1 (fun v : StageInput 3 1 3 14 ↦
        ∑ j : Fin 3, buildingParamA v.d i j * buildingEffState k.1 v.x v.d j) :=
      ContDiff.sum fun j _ ↦
        (contDiff_const.mul (contDiff_stageD_coord ⟨3 * i.1 + j.1, by omega⟩)).mul (heff j)
    have hB : ContDiff ℝ 1 (fun v : StageInput 3 1 3 14 ↦
        buildingParamB v.d i * buildingSat (v.u 0)) :=
      (contDiff_const.mul (contDiff_stageD_coord ⟨9 + i.1, by omega⟩)).mul
        (contDiff_buildingSat.comp (contDiff_stageU_coord 0))
    have hW : ContDiff ℝ 1 (fun v : StageInput 3 1 3 14 ↦
        ∑ j : Fin 3, buildingW i j * buildingDistScale k.1 v.w j) :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul (hdist j)
    exact (hA.add hB).add hW
  contDiff_policy k := contDiff_piLp' 2 fun _ ↦ by
    dsimp only [buildingProblem]
    simp only [scalarVec_apply]
    exact ((contDiff_policyR_coord 0).mul (contDiff_policyX_last 0)).add (contDiff_policyQ_last 0)
  contDiff_terminalCost := contDiff_const
  contDiff_stageCost _ := ((contDiff_stageU_coord 0).pow 2).div_const (N : ℝ)
  contDiff_stageConstraint k := contDiff_piLp' 2 fun i ↦ by
    fin_cases i
    · exact contDiff_const.sub (contDiff_stageX_coord 0)
    · exact (contDiff_stageX_coord 0).sub contDiff_const

/-- `buildingProblem N lo hi` satisfies `IsCompactUncertainty` whenever `lo ≤ hi`. -/
theorem buildingProblem_isCompactUncertainty (N : ℕ) {lo hi : ℝ} (h : lo ≤ hi) :
    (buildingProblem N lo hi).IsCompactUncertainty where
  distSet_nonempty := nonempty_vecBox (lo := fun _ ↦ (0 : ℝ)) (hi := fun _ ↦ (1 : ℝ))
    fun _ ↦ by norm_num
  isCompact_distSet := isCompact_vecBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
  constDistSet_nonempty := nonempty_vecBox fun i ↦ by
    by_cases hi12 : i.1 < 12
    · simp [buildingParamLo, buildingParamHi, hi12, h]
    · simp [buildingParamLo, buildingParamHi, hi12]; norm_num
  isCompact_constDistSet := isCompact_vecBox (buildingParamLo lo) (buildingParamHi hi)

/-- Building Case A satisfies both `IsC1Problem` and `IsCompactUncertainty`. -/
theorem buildingCaseA_isC1_and_compact :
    buildingCaseA.IsC1Problem ∧ buildingCaseA.IsCompactUncertainty :=
  ⟨buildingProblem_isC1Problem 192 0.98 1.02,
    buildingProblem_isCompactUncertainty 192 (by norm_num)⟩
/-- Building Case B satisfies both `IsC1Problem` and `IsCompactUncertainty`. -/
theorem buildingCaseB_isC1_and_compact :
    buildingCaseB.IsC1Problem ∧ buildingCaseB.IsCompactUncertainty :=
  ⟨buildingProblem_isC1Problem 192 0.96 1.03,
    buildingProblem_isCompactUncertainty 192 (by norm_num)⟩

end BuildingModel

/-! ### 2. Centrifugal Compressor Case-Study Model -/

section CompressorModel

/-- Quadratic centrifugal compressor pressure-ratio map
$\Pi(m, \omega) = \alpha_0 + \alpha_1 m + \alpha_2 \omega + \alpha_3 m \omega + \alpha_4 m^2 +
\alpha_5 \omega^2$. -/
def compressorMap (α : Fin 6 → ℝ) (m ω : ℝ) : ℝ :=
  α 0 + α 1 * m + α 2 * ω + α 3 * m * ω + α 4 * m ^ 2 + α 5 * ω ^ 2
/-- Definitional unfolding of `compressorMap`. -/
theorem compressorMap_def (α : Fin 6 → ℝ) (m ω : ℝ) :
    compressorMap α m ω =
      α 0 + α 1 * m + α 2 * ω + α 3 * m * ω + α 4 * m ^ 2 + α 5 * ω ^ 2 := by
  unfold compressorMap; rfl

/-- Nominal polynomial coefficients of the compressor pressure-ratio map. -/
def compressorMapNominalCoeff : Fin 6 → ℝ
  | ⟨0, _⟩ => 2.691   | ⟨1, _⟩ => -0.014  | ⟨2, _⟩ => -0.041
  | ⟨3, _⟩ => 0.0009  | ⟨4, _⟩ => 0.0002  | ⟨5, _⟩ => 0.00002

/-- `compressorMap α` is jointly $C^1$ on $\mathbb{R} \times \mathbb{R}$ for every `α`. -/
theorem contDiff_compressorMap (α : Fin 6 → ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ compressorMap α p.1 p.2) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ α 0 + α 1 * p.1 + α 2 * p.2) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).add (contDiff_const.mul contDiff_snd)
  exact (((h1.add ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).add
    (contDiff_const.mul (contDiff_fst.pow 2))).add (contDiff_const.mul (contDiff_snd.pow 2)))

/-- Smooth saturation for recycle valve command $u_{\mathrm{rec}} \in [0, 1]$. -/
noncomputable def compressorRecycleSat (u : ℝ) : ℝ := smoothSat 0.072 0.071 5.279 (-0.001) u
/-- Definitional unfolding of `compressorRecycleSat`. -/
theorem compressorRecycleSat_def (u : ℝ) :
    compressorRecycleSat u = smoothSat 0.072 0.071 5.279 (-0.001) u := by
  unfold compressorRecycleSat; rfl
/-- Smooth saturation for shaft torque $\tau \in [0, 1000]\,\mathrm{Nm}$. -/
noncomputable def compressorTorqueSat (τ : ℝ) : ℝ := smoothSat 73.324 0.072 0.005 0 τ
/-- Definitional unfolding of `compressorTorqueSat`. -/
theorem compressorTorqueSat_def (τ : ℝ) :
    compressorTorqueSat τ = smoothSat 73.324 0.072 0.005 0 τ := by
  unfold compressorTorqueSat; rfl
/-- `compressorRecycleSat` is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_compressorRecycleSat : ContDiff ℝ 1 compressorRecycleSat :=
  contDiff_smoothSat 0.072 (by norm_num : (0 : ℝ) < 0.071) 5.279 (-0.001)
/-- Strict open-interval range bounds for `compressorRecycleSat`. -/
theorem compressorRecycleSat_mem_Ioo (u : ℝ) :
    -0.001 < compressorRecycleSat u ∧ compressorRecycleSat u < 0.072 / 0.071 + (-0.001) :=
  smoothSat_mem_Ioo_of_pos (by norm_num) (by norm_num) 5.279 (-0.001) u
/-- `compressorTorqueSat` is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_compressorTorqueSat : ContDiff ℝ 1 compressorTorqueSat :=
  contDiff_smoothSat 73.324 (by norm_num : (0 : ℝ) < 0.072) 0.005 0
/-- Strict open-interval range bounds for `compressorTorqueSat`. -/
theorem compressorTorqueSat_mem_Ioo (τ : ℝ) :
    0 < compressorTorqueSat τ ∧ compressorTorqueSat τ < 73.324 / 0.072 := by
  rw [compressorTorqueSat_def]
  simpa using smoothSat_mem_Ioo_of_pos (by norm_num) (by norm_num) 0.005 0 τ

/-- Physical geometry, valve, external-pressure, and map parameters for the five-state centrifugal
compressor ODE, with strict positivity guards on all dividing denominators. -/
@[ext]
structure CompressorParameters where
  /-- Speed of sound $a_{01}$. -/
  a01 : ℝ
  /-- Suction plenum volume $V_s > 0$. -/
  volS : ℝ
  /-- Discharge plenum volume $V_d > 0$. -/
  volD : ℝ
  /-- Compressor duct cross-sectional area $A_1$. -/
  area1 : ℝ
  /-- Compressor duct length $L_c > 0$. -/
  lenC : ℝ
  /-- Shaft rotational inertia $J > 0$. -/
  inertia : ℝ
  /-- Recycle valve time constant $\tau_r > 0$. -/
  tauR : ℝ
  /-- Inlet valve orifice area $A_{\mathrm{in}}$. -/
  areaIn : ℝ
  /-- Outlet valve orifice area $A_{\mathrm{out}}$. -/
  areaOut : ℝ
  /-- Recycle valve orifice area $A_{\mathrm{rec}}$. -/
  areaRec : ℝ
  /-- External inlet pressure $p_{\mathrm{in}}$. -/
  presIn : ℝ
  /-- External outlet pressure $p_{\mathrm{out}}$. -/
  presOut : ℝ
  /-- Inlet valve gain $k_{\mathrm{in}}$. -/
  gainIn : ℝ
  /-- Outlet valve gain $k_{\mathrm{out}}$. -/
  gainOut : ℝ
  /-- Recycle valve gain $k_{\mathrm{rec}}$. -/
  gainRec : ℝ
  /-- Pressure-ratio map polynomial coefficients $(\alpha_0, \dots, \alpha_5)$. -/
  α : Fin 6 → ℝ
  /-- Positivity guard $V_s > 0$. -/
  hVolS : 0 < volS
  /-- Positivity guard $V_d > 0$. -/
  hVolD : 0 < volD
  /-- Positivity guard $L_c > 0$. -/
  hLenC : 0 < lenC
  /-- Positivity guard $J > 0$. -/
  hInertia : 0 < inertia
  /-- Positivity guard $\tau_r > 0$. -/
  hTauR : 0 < tauR

/-- Non-degenerate physical witness of `CompressorParameters` with nominal map coefficients. -/
def compressorNominalParams : CompressorParameters where
  a01 := 340; volS := 2; volD := 2; area1 := 0.05; lenC := 1.5; inertia := 10; tauR := 0.5
  areaIn := 0.1; areaOut := 0.1; areaRec := 0.05; presIn := 1.2; presOut := 2.0
  gainIn := 1; gainOut := 1; gainRec := 1; α := compressorMapNominalCoeff
  hVolS := by norm_num
  hVolD := by norm_num
  hLenC := by norm_num
  hInertia := by norm_num
  hTauR := by norm_num

/-- Inlet mass flow $m_{\mathrm{in}} = 0.4 k_{\mathrm{in}} A_{\mathrm{in}} \sqrt{p_{\mathrm{in}}
- p_s}$. -/
noncomputable def compressorInletFlow (p : CompressorParameters) (p_s : ℝ) : ℝ :=
  0.4 * p.gainIn * p.areaIn * Real.sqrt (p.presIn - p_s)
/-- Outlet mass flow $m_{\mathrm{out}} = 0.8 k_{\mathrm{out}} A_{\mathrm{out}} \sqrt{p_d -
p_{\mathrm{out}}}$. -/
noncomputable def compressorOutletFlow (p : CompressorParameters) (p_d : ℝ) : ℝ :=
  0.8 * p.gainOut * p.areaOut * Real.sqrt (p_d - p.presOut)
/-- Recycle valve mass flow setpoint $m_{\mathrm{SP}} = k_{\mathrm{rec}} u_{\mathrm{rec}}
A_{\mathrm{rec}} \sqrt{p_d - p_s}$. -/
noncomputable def compressorRecycleFlow (p : CompressorParameters) (u_rec p_s p_d : ℝ) : ℝ :=
  p.gainRec * u_rec * p.areaRec * Real.sqrt (p_d - p_s)

/-- Physical positive-pressure-drop operating region
$\{x = (p_s, p_d, m, \omega, m_r) \mid p_s < p_{\mathrm{in}} \land p_{\mathrm{out}} < p_d \land
p_s < p_d\}$. -/
def compressorOperatingRegion (p : CompressorParameters) : Set (Vec 5) :=
  {x : Vec 5 | x 0 < p.presIn ∧ p.presOut < x 1 ∧ x 0 < x 1}
/-- Definitional unfolding of `compressorOperatingRegion`. -/
theorem compressorOperatingRegion_def (p : CompressorParameters) :
    compressorOperatingRegion p =
      {x : Vec 5 | x 0 < p.presIn ∧ p.presOut < x 1 ∧ x 0 < x 1} := by
  unfold compressorOperatingRegion; rfl
/-- Membership characterization for `compressorOperatingRegion`. -/
@[simp, grind =]
theorem mem_compressorOperatingRegion_iff {p : CompressorParameters} {x : Vec 5} :
    x ∈ compressorOperatingRegion p ↔ x 0 < p.presIn ∧ p.presOut < x 1 ∧ x 0 < x 1 := by
  unfold compressorOperatingRegion; rfl

/-- `compressorOperatingRegion p` is nonempty for every parameter configuration `p`. -/
theorem compressorOperatingRegion_nonempty (p : CompressorParameters) :
    (compressorOperatingRegion p).Nonempty := by
  refine ⟨WithLp.toLp 2 fun i : Fin 5 ↦ match i with
    | ⟨0, _⟩ => min p.presIn p.presOut - 1 | ⟨1, _⟩ => max p.presIn p.presOut + 1
    | ⟨2, _⟩ => 100 | ⟨3, _⟩ => 700 | ⟨4, _⟩ => 0, ?_⟩
  rw [mem_compressorOperatingRegion_iff]
  change min p.presIn p.presOut - 1 < p.presIn ∧ p.presOut < max p.presIn p.presOut + 1 ∧
    min p.presIn p.presOut - 1 < max p.presIn p.presOut + 1
  exact ⟨by linarith [min_le_left p.presIn p.presOut],
    by linarith [le_max_right p.presIn p.presOut],
    by linarith [min_le_left p.presIn p.presOut, le_max_left p.presIn p.presOut]⟩

/-- `compressorOperatingRegion p` is an open subset of `Vec 5`. -/
theorem isOpen_compressorOperatingRegion (p : CompressorParameters) :
    IsOpen (compressorOperatingRegion p) := by
  have h0 : Continuous (fun x : Vec 5 ↦ x 0) :=
    (contDiff_piLp_apply 2 (i := (0 : Fin 5)) (𝕜 := ℝ) (n := 1)).continuous
  have h1 : Continuous (fun x : Vec 5 ↦ x 1) :=
    (contDiff_piLp_apply 2 (i := (1 : Fin 5)) (𝕜 := ℝ) (n := 1)).continuous
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h0 h1))

/-- Five-state nonlinear centrifugal compressor ODE vector field
$(\dot{p}_s, \dot{p}_d, \dot{m}, \dot{\omega}, \dot{m}_r)$ on `Vec 5`. -/
noncomputable def compressorODE (p : CompressorParameters) (τ τ_c u_rec : ℝ) (x : Vec 5) : Vec 5 :=
  WithLp.toLp 2 fun i : Fin 5 ↦ match i with
    | ⟨0, _⟩ => (p.a01 ^ 2 / p.volS) * (compressorInletFlow p (x 0) - x 2 + x 4)
    | ⟨1, _⟩ => (p.a01 ^ 2 / p.volD) * (x 2 - compressorOutletFlow p (x 1) - x 4)
    | ⟨2, _⟩ => (p.area1 / p.lenC) * (compressorMap p.α (x 2) (x 3) * x 0 - x 1)
    | ⟨3, _⟩ => (1 / p.inertia) * (τ - τ_c)
    | ⟨4, _⟩ => (1 / p.tauR) * (compressorRecycleFlow p u_rec (x 0) (x 1) - x 4)

/-- The five-state compressor ODE vector field `compressorODE` is $C^1$ on the physical
positive-pressure-drop operating region `compressorOperatingRegion p`. -/
theorem contDiffOn_compressorODE (p : CompressorParameters) (τ τ_c u_rec : ℝ) :
    ContDiffOn ℝ 1 (compressorODE p τ τ_c u_rec) (compressorOperatingRegion p) := by
  let S := compressorOperatingRegion p
  have hcoord : ∀ i : Fin 5, ContDiffOn ℝ 1 (fun x : Vec 5 ↦ x i) S :=
    fun i ↦ contDiffOn_piLp_apply 2 (i := i)
  refine contDiffOn_piLp' 2 fun i ↦ ?_
  fin_cases i
  · have hsqrt : ContDiffOn ℝ 1 (fun x : Vec 5 ↦ Real.sqrt (p.presIn - x 0)) S :=
      (contDiffOn_const.sub (hcoord 0)).sqrt fun x hx ↦ sub_ne_zero.2 hx.1.ne'
    exact contDiffOn_const.mul (((contDiffOn_const.mul hsqrt).sub (hcoord 2)).add (hcoord 4))
  · have hsqrt : ContDiffOn ℝ 1 (fun x : Vec 5 ↦ Real.sqrt (x 1 - p.presOut)) S :=
      ((hcoord 1).sub contDiffOn_const).sqrt fun x hx ↦ sub_ne_zero.2 hx.2.1.ne'
    exact contDiffOn_const.mul (((hcoord 2).sub (contDiffOn_const.mul hsqrt)).sub (hcoord 4))
  · have hmap : ContDiffOn ℝ 1 (fun x : Vec 5 ↦ compressorMap p.α (x 2) (x 3)) S :=
      (contDiff_compressorMap p.α).comp_contDiffOn ((hcoord 2).prodMk (hcoord 3))
    exact contDiffOn_const.mul ((hmap.mul (hcoord 0)).sub (hcoord 1))
  · exact contDiffOn_const
  · have hsqrt : ContDiffOn ℝ 1 (fun x : Vec 5 ↦ Real.sqrt (x 1 - x 0)) S :=
      ((hcoord 1).sub (hcoord 0)).sqrt fun x hx ↦ sub_ne_zero.2 hx.2.2.ne'
    exact contDiffOn_const.mul ((contDiffOn_const.mul hsqrt).sub (hcoord 4))

/-- Multiplicative uncertainty bounds for the 9 uncertain compressor parameters: $\pm 5\%$ on the
three valve gains ($i < 3$) and $\pm 2\%$ on the six pressure-ratio coefficients ($3 \le i < 9$). -/
def compressorParamBounds (i : Fin 9) : ℝ × ℝ := if i.1 < 3 then (0.95, 1.05) else (0.98, 1.02)

/-- Compact 9-dimensional multiplicative parametric uncertainty hypercube. -/
def compressorUncertaintyBox : Set (Vec 9) :=
  {d | ∀ i : Fin 9, d i ∈ Set.Icc (compressorParamBounds i).1 (compressorParamBounds i).2}
/-- Definitional unfolding of `compressorUncertaintyBox`. -/
theorem compressorUncertaintyBox_def :
    compressorUncertaintyBox =
      {d | ∀ i : Fin 9, d i ∈ Set.Icc (compressorParamBounds i).1 (compressorParamBounds i).2} := by
  unfold compressorUncertaintyBox; rfl
/-- `compressorUncertaintyBox` is compact in `Vec 9`. -/
theorem compressorUncertaintyBox_isCompact : IsCompact compressorUncertaintyBox :=
  isCompact_vecBox (fun i ↦ (compressorParamBounds i).1) (fun i ↦ (compressorParamBounds i).2)
/-- `compressorUncertaintyBox` is nonempty. -/
theorem compressorUncertaintyBox_nonempty : compressorUncertaintyBox.Nonempty :=
  nonempty_vecBox fun i ↦ by by_cases h : i.1 < 3 <;> simp [compressorParamBounds, h] <;> norm_num

/-- Map a Boolean corner choice `b : Fin 9 → Bool` to the corresponding extreme vertex. -/
def compressorExtremeVertex (b : Fin 9 → Bool) : Vec 9 :=
  WithLp.toLp 2 fun i : Fin 9 ↦
    if b i then (compressorParamBounds i).2 else (compressorParamBounds i).1

/-- Different corner choices yield distinct extreme vertices of `compressorUncertaintyBox`. -/
theorem compressorExtremeVertex_injective : Function.Injective compressorExtremeVertex := by
  intro b₁ b₂ h; funext i
  have hi := congrArg (fun v : Vec 9 ↦ v i) h
  change (if b₁ i then (compressorParamBounds i).2 else (compressorParamBounds i).1) =
    (if b₂ i then (compressorParamBounds i).2 else (compressorParamBounds i).1) at hi
  have hlt : (compressorParamBounds i).1 < (compressorParamBounds i).2 := by
    by_cases h3 : i.1 < 3 <;> simp [compressorParamBounds, h3] <;> norm_num
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [hb₁, hb₂] at hi ⊢ <;> linarith

/-- Every extreme vertex belongs to `compressorUncertaintyBox`. -/
theorem compressorExtremeVertex_mem_box (b : Fin 9 → Bool) :
    compressorExtremeVertex b ∈ compressorUncertaintyBox := by
  intro i
  have hle : (compressorParamBounds i).1 ≤ (compressorParamBounds i).2 := by
    by_cases h3 : i.1 < 3 <;> simp [compressorParamBounds, h3] <;> norm_num
  cases hb : b i <;> simp [compressorExtremeVertex, hb, hle]

/-- The finite set of all $2^9 = 512$ extreme parameter vertices of `compressorUncertaintyBox`. -/
noncomputable def compressorExtremeVertices : Finset (Vec 9) :=
  Finset.univ.image compressorExtremeVertex
/-- Definitional unfolding of `compressorExtremeVertices`. -/
theorem compressorExtremeVertices_def :
    compressorExtremeVertices = Finset.univ.image compressorExtremeVertex := by
  unfold compressorExtremeVertices; rfl

/-- Considering all extreme realizations of the 9 uncertain compressor parameters yields
$2^9 = 512$ distinct scenarios. -/
theorem card_compressorExtremeVertices :
    compressorExtremeVertices.card = 2 ^ 9 ∧ compressorExtremeVertices.card = 512 := by
  have hcard : compressorExtremeVertices.card = 2 ^ 9 := by
    rw [compressorExtremeVertices,
      Finset.card_image_of_injective _ compressorExtremeVertex_injective,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact ⟨hcard, by rw [hcard]; norm_num⟩

/-- Desired compressor mass flow $m_d = 100\,\mathrm{kg\,s^{-1}}$ for the optimal control
objective. -/
def compressorDesiredFlow : ℝ := 100
/-- Continuous-time optimal control horizon $t_f = 100\,\mathrm{s}$ for the compressor model. -/
def compressorHorizon : ℝ := 100

/-- Stage integrand $100 m_r^2 + 0.1 \omega^2 + 1000 (m - m_d)^2$ of the compressor optimal
control objective on state $x = (p_s, p_d, m, \omega, m_r) \in \mathbb{R}^5$. -/
def compressorStageIntegrand (x : Vec 5) : ℝ :=
  100 * (x 4) ^ 2 + 0.1 * (x 3) ^ 2 + 1000 * (x 2 - compressorDesiredFlow) ^ 2
/-- Definitional unfolding of `compressorStageIntegrand`. -/
theorem compressorStageIntegrand_def (x : Vec 5) :
    compressorStageIntegrand x =
      100 * (x 4) ^ 2 + 0.1 * (x 3) ^ 2 + 1000 * (x 2 - compressorDesiredFlow) ^ 2 := by
  unfold compressorStageIntegrand; rfl

/-- `compressorStageIntegrand` is $C^1$ on $\mathbb{R}^5$. -/
theorem contDiff_compressorStageIntegrand : ContDiff ℝ 1 compressorStageIntegrand := by
  have hcoord : ∀ i : Fin 5, ContDiff ℝ 1 (fun x : Vec 5 ↦ x i) :=
    fun i ↦ contDiff_piLp_apply 2 (i := i)
  exact ((contDiff_const.mul ((hcoord 4).pow 2)).add
    (contDiff_const.mul ((hcoord 3).pow 2))).add
    (contDiff_const.mul (((hcoord 2).sub contDiff_const).pow 2))

/-- Flow and speed inequality constraints $65 \le m \le 105$ and $550 \le \omega \le 876$ written
in standard nonpositive form $g(x) \le 0$ for $x = (p_s, p_d, m, \omega, m_r) \in \mathbb{R}^5$. -/
def compressorStateConstraints (x : Vec 5) : Vec 4 :=
  WithLp.toLp 2 fun i : Fin 4 ↦ match i with
    | ⟨0, _⟩ => 65 - x 2
    | ⟨1, _⟩ => x 2 - 105
    | ⟨2, _⟩ => 550 - x 3
    | ⟨3, _⟩ => x 3 - 876
/-- Definitional unfolding of `compressorStateConstraints`. -/
theorem compressorStateConstraints_def (x : Vec 5) :
    compressorStateConstraints x = WithLp.toLp 2 fun i : Fin 4 ↦ match i with
      | ⟨0, _⟩ => 65 - x 2
      | ⟨1, _⟩ => x 2 - 105
      | ⟨2, _⟩ => 550 - x 3
      | ⟨3, _⟩ => x 3 - 876 := by
  unfold compressorStateConstraints; rfl

/-- `compressorStateConstraints` is $C^1$ on $\mathbb{R}^5$. -/
theorem contDiff_compressorStateConstraints : ContDiff ℝ 1 compressorStateConstraints := by
  have hcoord : ∀ i : Fin 5, ContDiff ℝ 1 (fun x : Vec 5 ↦ x i) :=
    fun i ↦ contDiff_piLp_apply 2 (i := i)
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact contDiff_const.sub (hcoord 2)
  · exact (hcoord 2).sub contDiff_const
  · exact contDiff_const.sub (hcoord 3)
  · exact (hcoord 3).sub contDiff_const

/-- Coordinate-wise nonpositivity of `compressorStateConstraints x` is equivalent to the flow
bounds $m \in [65, 105]$ and shaft speed bounds $\omega \in [550, 876]$. -/
theorem compressorStateConstraints_nonpos_iff (x : Vec 5) :
    (∀ i : Fin 4, compressorStateConstraints x i ≤ 0) ↔
      x 2 ∈ Set.Icc (65 : ℝ) 105 ∧ x 3 ∈ Set.Icc (550 : ℝ) 876 := by
  refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have h0 := h 0; change 65 - x 2 ≤ 0 at h0; linarith
  · have h1 := h 1; change x 2 - 105 ≤ 0 at h1; linarith
  · have h2 := h 2; change 550 - x 3 ≤ 0 at h2; linarith
  · have h3 := h 3; change x 3 - 876 ≤ 0 at h3; linarith
  · rintro ⟨⟨hm1, hm2⟩, ⟨hw1, hw2⟩⟩ i
    fin_cases i
    · change 65 - x 2 ≤ 0; linarith
    · change x 2 - 105 ≤ 0; linarith
    · change 550 - x 3 ≤ 0; linarith
    · change x 3 - 876 ≤ 0; linarith

end CompressorModel

end Papers.arxiv_2303_08540
