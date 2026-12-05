module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.Basic
public import Papers.arxiv_2302_01758.EllipticIntegral
public import Papers.arxiv_2302_01758.MontgomeryPhase

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Tennis Racket Effect Curve $\mathcal{C}_{a,b}$ and Boundary Curve $\mathcal{S}_b$

This module formalizes the geometric setup, Lemma 1, and Proposition 3 of
Section 5 of G. J. Gutierrez Guillen, E. Aldo Arroyo, P. Mardesic, and
D. Sugny, *Signatures of physical constraints in rotating rigid bodies* (`arXiv:2302.01758v1`):

* The boundary curve $\mathcal{S}_b = \{(c, \varepsilon) \mid c = -b\sin^2\varepsilon\}$ where
  $\cos\theta = 0$ (`inBoundaryS`, `boundaryCurveSet`).
* The reduced-phase-space transit time `treTrajectoryTime` and branch condition
  `treBranchCondition` across all branches $n \in \mathbb{N}$, defining the TRE curve
  $\mathcal{C}_{a,b}$ (`inTreCurve`, `treCurveSet`).
* **Proposition 3**: unique TRE on the separatrix $c = 0$
  (`exists_unique_tre_on_separatrix`, `separatrixTreDefect`), and existence/uniqueness of a
  perfect TRE $\varepsilon = 0$ if and only if $\mathcal{J}(a,b) < 2$ (`exists_perfect_tre_iff`,
  `perfectTreParam`).
* **Lemma 1** (`treCurve_is_graph`): $\mathcal{C}_{a,b}$ is the graph of a single-valued twist
  defect function $c \mapsto \varepsilon(c)$ (`treDefect`), defined for all $c \in (-b, 0]$ and
  for $c \in (0, c_0)$ when $\mathcal{J}(a,b) < 2$ (or all $c \in (0, a)$ when
  $\mathcal{J}(a,b) \ge 2$).

## Main declarations

* `Papers.arxiv_2302_01758.inBoundaryS`, `Papers.arxiv_2302_01758.boundaryCurveSet`: boundary
  curve $\mathcal{S}_b$.
* `Papers.arxiv_2302_01758.treTrajectoryTime`, `Papers.arxiv_2302_01758.treBranchCondition`,
  `Papers.arxiv_2302_01758.inTreCurve`, `Papers.arxiv_2302_01758.treCurveSet`: reduced-phase
  transit time and TRE curve $\mathcal{C}_{a,b}$.
* `Papers.arxiv_2302_01758.exists_unique_tre_on_separatrix`,
  `Papers.arxiv_2302_01758.exists_perfect_tre_iff`: Proposition 3.
* `Papers.arxiv_2302_01758.treCurve_is_graph`, `Papers.arxiv_2302_01758.treDefect`: Lemma 1
  and the graph function $\varepsilon(c)$.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`), Section 5, lines 304–417, Lemma 1 and Proposition 3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology

/-! ### Trigonometric helper lemmas -/

theorem sin_sq_strictMonoOn_Icc :
    StrictMonoOn (fun ε : ℝ ↦ sin ε ^ 2) (Icc 0 (π / 2)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have h1 : 0 ≤ sin ε₁ :=
    sin_nonneg_of_nonneg_of_le_pi hε₁.1 (by linarith [hε₁.2, Real.pi_pos])
  have hs : sin ε₁ < sin ε₂ :=
    Real.strictMonoOn_sin ⟨by linarith [hε₁.1, Real.pi_pos], hε₁.2⟩
      ⟨by linarith [hε₂.1, Real.pi_pos], hε₂.2⟩ hlt
  nlinarith

private lemma sin_sq_injOn_Icc :
    InjOn (fun ε : ℝ ↦ sin ε ^ 2) (Icc 0 (π / 2)) :=
  sin_sq_strictMonoOn_Icc.injOn

theorem oscTurningAngle_neg_mul {b u : ℝ} (hb : 0 < b) (hu0 : 0 < u) (hu1 : u < 1) :
    oscTurningAngle b (-b * u) = arcsin √u := by
  have hc_lo : -b < -b * u := by nlinarith
  have hc_hi : -b * u < 0 := by nlinarith
  have hmem1 := oscTurningAngle_mem_Ioo hb hc_lo hc_hi
  have hmem2 : arcsin √u ∈ Ioo 0 (π / 2) :=
    ⟨arcsin_pos.2 (Real.sqrt_pos.2 hu0),
      arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' zero_lt_one).2 (by simpa using hu1))⟩
  refine sin_sq_injOn_Icc ⟨hmem1.1.le, hmem1.2.le⟩ ⟨hmem2.1.le, hmem2.2.le⟩ ?_
  dsimp only
  rw [sin_sq_oscTurningAngle hb hc_lo hc_hi,
    sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu1.le),
    Real.sq_sqrt hu0.le]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp

/-! ### Boundary curve $\mathcal{S}_b$ -/

/-- The boundary curve relation $c = -b \sin^2\varepsilon$ defining $\mathcal{S}_b$, where
$\cos\theta$ vanishes and changes sign along reduced-phase-space trajectories. -/
def inBoundaryS (b c ε : ℝ) : Prop :=
  c = -b * sin ε ^ 2

/-- Definitional expansion of `inBoundaryS`. -/
theorem inBoundaryS_def (b c ε : ℝ) :
    inBoundaryS b c ε = (c = -b * sin ε ^ 2) :=
  rfl

/-- The boundary curve $\mathcal{S}_b = \{(c, \varepsilon) \mid c = -b\sin^2\varepsilon\}$. -/
def boundaryCurveSet (b : ℝ) : Set (ℝ × ℝ) :=
  {p | inBoundaryS b p.1 p.2}

/-- Definitional expansion of `boundaryCurveSet`. -/
theorem boundaryCurveSet_def (b : ℝ) :
    boundaryCurveSet b = {p | inBoundaryS b p.1 p.2} :=
  rfl

@[simp]
theorem mem_boundaryCurveSet {b : ℝ} {p : ℝ × ℝ} :
    p ∈ boundaryCurveSet b ↔ inBoundaryS b p.1 p.2 :=
  Iff.rfl

/-- Characterization of $\mathcal{S}_b$ in terms of $u = \sin^2\varepsilon$:
$(c, \varepsilon) \in \mathcal{S}_b \iff c = -b u$. -/
theorem inBoundaryS_iff_neg_mul {b c ε u : ℝ} (hu : u = sin ε ^ 2) :
    inBoundaryS b c ε ↔ c = -b * u := by
  rw [inBoundaryS_def, hu]

/-- Characterization of $\mathcal{S}_b$ at $\varepsilon = \arcsin\sqrt{u}$ for $u \in [0, 1]$. -/
theorem inBoundaryS_arcsin_sqrt_iff {b c u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    inBoundaryS b c (arcsin √u) ↔ c = -b * u := by
  refine inBoundaryS_iff_neg_mul ?_
  rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu1),
    Real.sq_sqrt hu0]

/-! ### Trajectory transit time, branch conditions, and the TRE curve $\mathcal{C}_{a,b}$ -/

/-- Elapsed $\phi$-time from $\psi_i = -\pi/2 + \varepsilon$ to $\psi_f = \pi/2 - \varepsilon$
along branch $n \in \mathbb{N}$ (representing $n$ intersections with $\mathcal{S}_b$, unifying
Eqs. (18), (25)–(26), and Eqs. (39)–(42) of Appendix B):
$$\Delta\phi_n(a, b, c, \varepsilon)
  = 2 n F_{a,b}(c, -c/b) + (-1)^n \cdot 2 I_{a,b}(c, \varepsilon).$$ -/
noncomputable def treTrajectoryTime (a b : ℝ) (n : ℕ) (c ε : ℝ) : ℝ :=
  2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) +
    (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c ε)

/-- Definitional expansion of `treTrajectoryTime`. -/
theorem treTrajectoryTime_def (a b : ℝ) (n : ℕ) (c ε : ℝ) :
    treTrajectoryTime a b n c ε =
      2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) +
        (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c ε) :=
  rfl

@[simp]
theorem treTrajectoryTime_zero (a b c ε : ℝ) :
    treTrajectoryTime a b 0 c ε = 2 * halfTreIntegral a b c ε := by
  rw [treTrajectoryTime_def]
  simp

theorem treTrajectoryTime_one (a b c ε : ℝ) :
    treTrajectoryTime a b 1 c ε =
      2 * incompleteEllipticF a b c (-c / b) - 2 * halfTreIntegral a b c ε := by
  rw [treTrajectoryTime_def]
  ring

/-- Branch selection condition on $c \in (-b, 0)$ ensuring that branch $n \in \mathbb{N}$ can
attain total $\phi$-variation $2\pi$ for $\varepsilon \in [\varepsilon^*, \pi - \varepsilon^*]$:
for $n = 0$, $2\pi \le F_{a,b}(c, -c/b)$; for $n \ge 1$,
$(2n - 1) F_{a,b}(c, -c/b) \le 2\pi \le (2n + 1) F_{a,b}(c, -c/b)$. -/
def treBranchCondition (a b : ℝ) (n : ℕ) (c : ℝ) : Prop :=
  if n = 0 then 2 * π ≤ incompleteEllipticF a b c (-c / b)
  else (2 * (n : ℝ) - 1) * incompleteEllipticF a b c (-c / b) ≤ 2 * π ∧
    2 * π ≤ (2 * (n : ℝ) + 1) * incompleteEllipticF a b c (-c / b)

/-- Definitional expansion of `treBranchCondition`. -/
theorem treBranchCondition_def (a b : ℝ) (n : ℕ) (c : ℝ) :
    treBranchCondition a b n c =
      if n = 0 then 2 * π ≤ incompleteEllipticF a b c (-c / b)
      else (2 * (n : ℝ) - 1) * incompleteEllipticF a b c (-c / b) ≤ 2 * π ∧
        2 * π ≤ (2 * (n : ℝ) + 1) * incompleteEllipticF a b c (-c / b) :=
  rfl

theorem treBranchCondition_zero (a b c : ℝ) :
    treBranchCondition a b 0 c ↔ 2 * π ≤ incompleteEllipticF a b c (-c / b) := by
  rw [treBranchCondition_def]
  simp

theorem treBranchCondition_of_ne_zero {a b c : ℝ} {n : ℕ} (hn : n ≠ 0) :
    treBranchCondition a b n c ↔
      (2 * (n : ℝ) - 1) * incompleteEllipticF a b c (-c / b) ≤ 2 * π ∧
        2 * π ≤ (2 * (n : ℝ) + 1) * incompleteEllipticF a b c (-c / b) := by
  rw [treBranchCondition_def, ite_eq_right_iff.2 (fun h ↦ absurd h hn)]

/-- The Tennis Racket Effect curve relation $(c, \varepsilon) \in \mathcal{C}_{a,b}$:
* for $c \ge 0$: $c \in [0, a)$, $\varepsilon \in [0, \pi/2)$, and
  $2 I_{a,b}(c, \varepsilon) = 2\pi$;
* for $c < 0$: $c \in (-b, 0)$, $\varepsilon \in [\varepsilon^*, \pi - \varepsilon^*]$, and there
  exists $n \in \mathbb{N}$ satisfying `treBranchCondition a b n c` and
  `treTrajectoryTime a b n c ε = 2 * π`. -/
def inTreCurve (a b c ε : ℝ) : Prop :=
  if 0 ≤ c then
    c ∈ Ico 0 a ∧ ε ∈ Ico 0 (π / 2) ∧ 2 * halfTreIntegral a b c ε = 2 * π
  else
    c ∈ Ioo (-b) 0 ∧ ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) ∧
      ∃ n : ℕ, treBranchCondition a b n c ∧ treTrajectoryTime a b n c ε = 2 * π

/-- Definitional expansion of `inTreCurve`. -/
theorem inTreCurve_def (a b c ε : ℝ) :
    inTreCurve a b c ε =
      if 0 ≤ c then
        c ∈ Ico 0 a ∧ ε ∈ Ico 0 (π / 2) ∧ 2 * halfTreIntegral a b c ε = 2 * π
      else
        c ∈ Ioo (-b) 0 ∧ ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) ∧
          ∃ n : ℕ, treBranchCondition a b n c ∧ treTrajectoryTime a b n c ε = 2 * π :=
  rfl

/-- The Tennis Racket Effect curve $\mathcal{C}_{a,b} \subset \mathbb{R}^2$. -/
def treCurveSet (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | inTreCurve a b p.1 p.2}

/-- Definitional expansion of `treCurveSet`. -/
theorem treCurveSet_def (a b : ℝ) :
    treCurveSet a b = {p | inTreCurve a b p.1 p.2} :=
  rfl

@[simp]
theorem mem_treCurveSet {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ treCurveSet a b ↔ inTreCurve a b p.1 p.2 :=
  Iff.rfl

theorem inTreCurve_of_nonneg {a b c ε : ℝ} (hc0 : 0 ≤ c) :
    inTreCurve a b c ε ↔
      c ∈ Ico 0 a ∧ ε ∈ Ico 0 (π / 2) ∧ 2 * halfTreIntegral a b c ε = 2 * π := by
  rw [inTreCurve_def, ite_eq_left_iff.2 (fun h ↦ absurd hc0 h)]

theorem inTreCurve_of_neg {a b c ε : ℝ} (hc0 : c < 0) :
    inTreCurve a b c ε ↔
      c ∈ Ioo (-b) 0 ∧ ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) ∧
        ∃ n : ℕ, treBranchCondition a b n c ∧ treTrajectoryTime a b n c ε = 2 * π := by
  rw [inTreCurve_def, ite_eq_right_iff.2 (fun h ↦ absurd hc0 (not_lt.2 h))]

/-- Any point $(c, \varepsilon) \in \mathcal{C}_{a,b}$ (for $b > 0$) has
$\varepsilon \in [0, \pi]$. -/
theorem inTreCurve_mem_Icc {a b c ε : ℝ} (hb : 0 < b) (h : inTreCurve a b c ε) :
    ε ∈ Icc 0 π := by
  by_cases hc : 0 ≤ c
  · obtain ⟨_, hε, _⟩ := (inTreCurve_of_nonneg hc).1 h
    exact ⟨hε.1, by linarith [hε.2, Real.pi_pos]⟩
  · push Not at hc
    obtain ⟨hc_mem, hε, _⟩ := (inTreCurve_of_neg hc).1 h
    have hturn := oscTurningAngle_mem_Ioo hb hc_mem.1 hc_mem.2
    exact ⟨hturn.1.le.trans hε.1, hε.2.trans (by linarith [hturn.1])⟩

/-- Reflection symmetry $I_{a,b}(c, \pi - \varepsilon) = -I_{a,b}(c, \varepsilon)$. -/
theorem halfTreIntegral_pi_sub (a b c ε : ℝ) :
    halfTreIntegral a b c (π - ε) = -halfTreIntegral a b c ε := by
  rw [halfTreIntegral_def, halfTreIntegral_def]
  have hlim : π / 2 - (π - ε) = -(π / 2 - ε) := by ring
  rw [hlim]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := trigIntegrand a b c) (a := 0) (b := π / 2 - ε)
  simp only [neg_zero, trigIntegrand_neg] at hcomp
  rw [intervalIntegral.integral_symm 0 (-(π / 2 - ε))] at hcomp
  linarith

/-- Reflection symmetry of `treTrajectoryTime` across $\varepsilon = \pi / 2$. -/
theorem treTrajectoryTime_pi_sub (a b : ℝ) (n : ℕ) (c ε : ℝ) :
    treTrajectoryTime a b n c (π - ε) =
      2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) -
        (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c ε) := by
  rw [treTrajectoryTime_def, halfTreIntegral_pi_sub]
  ring

/-! ### Monotonicity, continuity, and uniqueness on $\mathcal{C}_{a,b}$ (Lemma 1) -/

private lemma trigIntegrand_pos_of_nonneg {a b c ψ : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc : 0 ≤ c) (hψ0 : -(π / 2) < ψ) (hψ1 : ψ < π / 2) :
    0 < trigIntegrand a b c ψ := by
  rw [trigIntegrand_def]
  have hcos_pos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨hψ0, hψ1⟩
  have hcos_sq_pos : 0 < cos ψ ^ 2 := sq_pos_of_pos hcos_pos
  have hnum : 0 < 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
  have hab : 0 < a + b * cos ψ ^ 2 := by positivity
  have hcb : 0 < c + b * cos ψ ^ 2 := by positivity
  positivity

private lemma trigIntegrand_pos_of_neg {a b c ψ : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc_lo : -b < c) (hc_hi : c < 0)
    (hψ0 : -(π / 2 - oscTurningAngle b c) < ψ) (hψ1 : ψ < π / 2 - oscTurningAngle b c) :
    0 < trigIntegrand a b c ψ := by
  rw [trigIntegrand_def]
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  set L := π / 2 - oscTurningAngle b c
  have hL_pos : 0 < L := sub_pos.2 hturn.2
  have hL_lt : L < π / 2 := sub_lt_self _ hturn.1
  have habs : |ψ| < L := abs_lt.2 ⟨hψ0, hψ1⟩
  have hcosψ : cos L < cos |ψ| :=
    Real.strictAntiOn_cos ⟨abs_nonneg ψ, by linarith [Real.pi_pos]⟩
      ⟨hL_pos.le, by linarith [Real.pi_pos]⟩ habs
  rw [cos_abs] at hcosψ
  have hcosL_pos : 0 < cos L := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL_lt⟩
  have hcos_sq : cos L ^ 2 < cos ψ ^ 2 := by nlinarith
  have hcos_sq_L : b * cos L ^ 2 = -c := by
    rw [cos_sq_oscTurningAngle_sub hb0 hc_lo hc_hi]
    field_simp
  have hcb : 0 < c + b * cos ψ ^ 2 := by nlinarith
  have hnum : 0 < 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
  have hab : 0 < a + b * cos ψ ^ 2 := by positivity
  positivity

private lemma continuousOn_trigIntegrand_of_nonneg {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hc : 0 ≤ c) :
    ContinuousOn (trigIntegrand a b c) (Ioo (-(π / 2)) (π / 2)) := by
  have hfn : trigIntegrand a b c = fun ψ ↦
      (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
    funext fun ψ ↦ trigIntegrand_def a b c ψ
  rw [hfn]
  refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun ψ hψ ↦ ?_
  have hcos_pos : 0 < cos ψ := cos_pos_of_mem_Ioo hψ
  have hab : 0 < a + b * cos ψ ^ 2 := by positivity
  have hcb : 0 < c + b * cos ψ ^ 2 := by positivity
  exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'

private lemma continuousOn_trigIntegrand_of_neg {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    ContinuousOn (trigIntegrand a b c)
      (Ioo (-(π / 2 - oscTurningAngle b c)) (π / 2 - oscTurningAngle b c)) := by
  have hfn : trigIntegrand a b c = fun ψ ↦
      (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
    funext fun ψ ↦ trigIntegrand_def a b c ψ
  rw [hfn]
  refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun ψ hψ ↦ ?_
  have hpos := trigIntegrand_pos_of_neg ha hb0 hb1 hc_lo hc_hi hψ.1 hψ.2
  rw [trigIntegrand_def] at hpos
  intro hzero
  rw [hzero, div_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma strictAntiOn_halfTreIntegral_of_nonneg {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc : 0 ≤ c) :
    StrictAntiOn (halfTreIntegral a b c) (Ioc 0 (π / 2)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  rw [halfTreIntegral_def, halfTreIntegral_def]
  have hL₂_pos : 0 ≤ π / 2 - ε₂ := sub_nonneg.2 hε₂.2
  have hL_lt : π / 2 - ε₂ < π / 2 - ε₁ := by linarith
  have hL₁_lt : π / 2 - ε₁ < π / 2 := sub_lt_self _ hε₁.1
  have hsub : Icc (0 : ℝ) (π / 2 - ε₁) ⊆ Ioo (-(π / 2)) (π / 2) := fun ψ hψ ↦
    ⟨by linarith [hψ.1, Real.pi_pos], hψ.2.trans_lt hL₁_lt⟩
  have hcont : ContinuousOn (trigIntegrand a b c) (Icc 0 (π / 2 - ε₁)) :=
    (continuousOn_trigIntegrand_of_nonneg ha hb0 hc).mono hsub
  have hint1 : IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - ε₁) :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - ε₂) :=
    hint1.mono_set (by
      rw [uIcc_of_le hL₂_pos, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hL_lt.le)
  have hint12 : IntervalIntegrable (trigIntegrand a b c) volume (π / 2 - ε₂) (π / 2 - ε₁) :=
    hint1.mono_set (by
      rw [uIcc_of_le hL_lt.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left hL₂_pos)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint2 hint12
  have hpos : 0 < ∫ ψ in (π / 2 - ε₂)..(π / 2 - ε₁), trigIntegrand a b c ψ := by
    refine intervalIntegral.integral_pos hL_lt (hcont.mono (Icc_subset_Icc_left hL₂_pos))
      (fun ψ hψ ↦ ?_) ⟨π / 2 - ε₂, ⟨le_rfl, hL_lt.le⟩, ?_⟩
    · exact (trigIntegrand_pos_of_nonneg ha hb0 hb1 hc
        (by linarith [hψ.1, hL₂_pos, Real.pi_pos]) (hψ.2.trans_lt hL₁_lt)).le
    · exact trigIntegrand_pos_of_nonneg ha hb0 hb1 hc
        (by linarith [hL₂_pos, Real.pi_pos]) (hL_lt.trans hL₁_lt)
  linarith

theorem strictAntiOn_halfTreIntegral_of_neg {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    StrictAntiOn (halfTreIntegral a b c) (Icc (oscTurningAngle b c) (π / 2)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  rw [halfTreIntegral_def, halfTreIntegral_def]
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  set L := π / 2 - oscTurningAngle b c
  have hL_pos : 0 < L := sub_pos.2 hturn.2
  have hL₂_pos : 0 ≤ π / 2 - ε₂ := sub_nonneg.2 hε₂.2
  have hL_lt : π / 2 - ε₂ < π / 2 - ε₁ := by linarith
  have hL₁_le : π / 2 - ε₁ ≤ L := sub_le_sub_left hε₁.1 _
  have hintL : IntervalIntegrable (trigIntegrand a b c) volume 0 L :=
    intervalIntegrable_trigIntegrand_osc ha hb0 hb1 hc_lo hc_hi
  have hint1 : IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - ε₁) :=
    hintL.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hL_pos.le]
      exact Icc_subset_Icc_right hL₁_le)
  have hint2 : IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - ε₂) :=
    hint1.mono_set (by
      rw [uIcc_of_le hL₂_pos, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hL_lt.le)
  have hint12 : IntervalIntegrable (trigIntegrand a b c) volume (π / 2 - ε₂) (π / 2 - ε₁) :=
    hint1.mono_set (by
      rw [uIcc_of_le hL_lt.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left hL₂_pos)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint2 hint12
  have hL_def : L = π / 2 - oscTurningAngle b c := rfl
  obtain ⟨pmid, hp1, hp2⟩ := exists_between hL_lt
  have hsub_mid : Icc (π / 2 - ε₂) pmid ⊆ Ioo (-L) L := fun ψ hψ ↦
    ⟨by linarith [hψ.1, hL₂_pos, hL_pos, hL_def], by linarith [hψ.2, hp2, hL₁_le, hL_def]⟩
  have hcont_mid : ContinuousOn (trigIntegrand a b c) (Icc (π / 2 - ε₂) pmid) :=
    (continuousOn_trigIntegrand_of_neg ha hb0 hb1 hc_lo hc_hi).mono hsub_mid
  have hint_a : IntervalIntegrable (trigIntegrand a b c) volume (π / 2 - ε₂) pmid :=
    hint12.mono_set (by
      rw [uIcc_of_le hp1.le, uIcc_of_le hL_lt.le]
      exact Icc_subset_Icc_right hp2.le)
  have hint_b : IntervalIntegrable (trigIntegrand a b c) volume pmid (π / 2 - ε₁) :=
    hint12.mono_set (by
      rw [uIcc_of_le hp2.le, uIcc_of_le hL_lt.le]
      exact Icc_subset_Icc_left hp1.le)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
  have hpos_a : 0 < ∫ ψ in (π / 2 - ε₂)..pmid, trigIntegrand a b c ψ := by
    refine intervalIntegral.integral_pos hp1 hcont_mid (fun ψ hψ ↦ ?_)
      ⟨π / 2 - ε₂, ⟨le_rfl, hp1.le⟩, ?_⟩
    · exact (trigIntegrand_pos_of_neg ha hb0 hb1 hc_lo hc_hi
        (by linarith [hψ.1, hL₂_pos, hL_pos, hL_def])
        (by linarith [hψ.2, hp2, hL₁_le, hL_def])).le
    · exact trigIntegrand_pos_of_neg ha hb0 hb1 hc_lo hc_hi
        (by linarith [hL₂_pos, hL_pos, hL_def])
        (by linarith [hp1, hp2, hL₁_le, hL_def])
  have hnonneg_b : 0 ≤ ∫ ψ in pmid..(π / 2 - ε₁), trigIntegrand a b c ψ := by
    refine intervalIntegral.integral_nonneg hp2.le fun ψ hψ ↦ ?_
    by_cases hEq : ψ = L
    · rw [hEq]
      have hcos_sq_L : b * cos L ^ 2 = -c := by
        rw [cos_sq_oscTurningAngle_sub hb0 hc_lo hc_hi]
        field_simp
      rw [trigIntegrand_def]
      have hzero : c + b * cos L ^ 2 = 0 := by linarith
      rw [hzero, mul_zero, Real.sqrt_zero, div_zero]
    · exact (trigIntegrand_pos_of_neg ha hb0 hb1 hc_lo hc_hi
        (by linarith [hψ.1, hp1, hL₂_pos, hL_pos, hL_def])
        (lt_of_le_of_ne (hψ.2.trans hL₁_le) hEq)).le
  linarith

private lemma strictAntiOn_halfTreIntegral_osc_Icc {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    StrictAntiOn (halfTreIntegral a b c)
      (Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) := by
  have hanti := strictAntiOn_halfTreIntegral_of_neg ha hb0 hb1 hc_lo hc_hi
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hzero : halfTreIntegral a b c (π / 2) = 0 := by
    rw [halfTreIntegral_def, sub_self, intervalIntegral.integral_same]
  intro ε₁ hε₁ ε₂ hε₂ hlt
  rcases le_total ε₂ (π / 2) with h2 | h2
  · exact hanti ⟨hε₁.1, hlt.le.trans h2⟩ ⟨hε₂.1, h2⟩ hlt
  · rcases le_total (π / 2) ε₁ with h1 | h1
    · have h1' : π - ε₂ ∈ Icc (oscTurningAngle b c) (π / 2) := ⟨by linarith [hε₂.2], by linarith⟩
      have h2' : π - ε₁ ∈ Icc (oscTurningAngle b c) (π / 2) := ⟨by linarith [hε₁.2], by linarith⟩
      have hlt' : π - ε₂ < π - ε₁ := by linarith
      have hm := hanti h1' h2' hlt'
      rw [halfTreIntegral_pi_sub, halfTreIntegral_pi_sub] at hm
      linarith
    · rcases eq_or_lt_of_le h1 with rfl | h1lt
      · have h2' : π - ε₂ ∈ Icc (oscTurningAngle b c) (π / 2) :=
          ⟨by linarith [hε₂.2], by linarith⟩
        have hm2 := hanti h2' ⟨hturn.2.le, le_rfl⟩ (by linarith)
        rw [halfTreIntegral_pi_sub, hzero] at hm2
        linarith
      · have hm1 : halfTreIntegral a b c (π / 2) < halfTreIntegral a b c ε₁ :=
          hanti ⟨hε₁.1, h1⟩ ⟨hturn.2.le, le_rfl⟩ h1lt
        rcases eq_or_lt_of_le h2 with rfl | h2lt
        · exact hm1
        · have h2' : π - ε₂ ∈ Icc (oscTurningAngle b c) (π / 2) :=
            ⟨by linarith [hε₂.2], by linarith⟩
          have hm2 := hanti h2' ⟨hturn.2.le, le_rfl⟩ (by linarith)
          rw [halfTreIntegral_pi_sub, hzero] at hm2
          linarith

private lemma continuousOn_primitive_Icc_of_intervalIntegrable {f : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hx : x ∈ Icc a b) :
    ContinuousOn (fun y ↦ ∫ t in x..y, f t) (Icc a b) := by
  have hioc : MeasureTheory.IntegrableOn f (Ioc a b) volume := by
    simpa [uIoc_of_le hab] using hf.1
  have hprim_a : ContinuousOn (fun y ↦ ∫ t in Icc a y, f t) (Icc a b) :=
    intervalIntegral.continuousOn_primitive_Icc
      (hioc.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm)
  have heq : EqOn (fun y ↦ ∫ t in x..y, f t)
      (fun y ↦ (∫ t in Icc a y, f t) - ∫ t in a..x, f t) (Icc a b) := by
    intro y hy
    dsimp only
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hab]
        exact Icc_subset_Icc_right hx.2))
      (hf.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hx) (uIcc_of_le hab ▸ hy)))
    have h2 : ∫ t in a..y, f t = ∫ t in Icc a y, f t := by
      rw [intervalIntegral.integral_of_le hy.1,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
    linarith
  exact (hprim_a.sub continuousOn_const).congr heq

private lemma continuousOn_halfTreIntegral_osc_Icc {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    ContinuousOn (halfTreIntegral a b c)
      (Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  set L := π / 2 - oscTurningAngle b c
  have hL_pos : 0 < L := sub_pos.2 hturn.2
  have hint_pos := intervalIntegrable_trigIntegrand_osc ha hb0 hb1 hc_lo hc_hi
  have hint_neg := intervalIntegrable_trigIntegrand_osc_neg ha hb0 hb1 hc_lo hc_hi
  have hint_all : IntervalIntegrable (trigIntegrand a b c) volume (-L) L := by
    have hneg_eq : -(π / 2) + oscTurningAngle b c = -L := by unfold L; ring
    rw [hneg_eq] at hint_neg
    exact hint_neg.trans hint_pos
  have hprim : ContinuousOn (fun x ↦ ∫ ψ in (0 : ℝ)..x, trigIntegrand a b c ψ) (Icc (-L) L) :=
    continuousOn_primitive_Icc_of_intervalIntegrable (by linarith) hint_all
      ⟨by linarith, hL_pos.le⟩
  have hmaps : MapsTo (fun ε : ℝ ↦ π / 2 - ε)
      (Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) (Icc (-L) L) := by
    intro ε hε
    exact ⟨by unfold L; linarith [hε.2], by unfold L; linarith [hε.1]⟩
  have heq : EqOn (halfTreIntegral a b c)
      ((fun x ↦ ∫ ψ in (0 : ℝ)..x, trigIntegrand a b c ψ) ∘ fun ε ↦ π / 2 - ε)
      (Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) := fun ε _ ↦ halfTreIntegral_def a b c ε
  exact (hprim.comp (by fun_prop) hmaps).congr heq

theorem halfTreIntegral_oscTurningAngle {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hc_lo : -b < c) (hc_hi : c < 0) :
    2 * halfTreIntegral a b c (oscTurningAngle b c) = incompleteEllipticF a b c (-c / b) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  rw [two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c hturn.1.le hturn.2.le,
    sin_sq_oscTurningAngle hb0 hc_lo hc_hi]

theorem incompleteEllipticF_osc_pos {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc_lo : -b < c) (hc_hi : c < 0) :
    0 < incompleteEllipticF a b c (-c / b) := by
  have hosc := montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc_lo hc_hi
  have hb : b ≠ 0 := hb0.ne'
  have hu0 : 0 < -c / b := div_pos (neg_pos.2 hc_hi) hb0
  have hu1 : -c / b < 1 := (div_lt_one hb0).2 (by linarith)
  have hceq : -b * (-c / b) = c := by field_simp
  have hbnd := (incompleteEllipticF_diag_bounds ha hb0 hu0 hu1).1
  rw [hceq, diagWeight_one a b] at hbnd
  have hpos : 0 < π * geometricConstI a b :=
    mul_pos Real.pi_pos (geometricConstI_pos ha hb0 hb1)
  linarith

/-- Endpoint values and range bounds of `treTrajectoryTime a b n c` on
$[\varepsilon^*, \pi - \varepsilon^*]$ for $c \in (-b, 0)$. -/
theorem treTrajectoryTime_mem_Icc {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc_lo : -b < c) (hc_hi : c < 0)
    (hε : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) (n : ℕ) :
    treTrajectoryTime a b n c ε ∈
      Icc ((2 * (n : ℝ) - 1) * incompleteEllipticF a b c (-c / b))
          ((2 * (n : ℝ) + 1) * incompleteEllipticF a b c (-c / b)) := by
  have hanti := strictAntiOn_halfTreIntegral_osc_Icc ha hb0 hb1 hc_lo hc_hi
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hlo_mem : oscTurningAngle b c ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨le_rfl, by linarith [hturn.2]⟩
  have hhi_mem : π - oscTurningAngle b c ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨by linarith [hturn.2], le_rfl⟩
  have h1 : halfTreIntegral a b c (π - oscTurningAngle b c) ≤ halfTreIntegral a b c ε :=
    hanti.antitoneOn hε hhi_mem hε.2
  have h2 : halfTreIntegral a b c ε ≤ halfTreIntegral a b c (oscTurningAngle b c) :=
    hanti.antitoneOn hlo_mem hε hε.1
  rw [halfTreIntegral_pi_sub] at h1
  have hT := halfTreIntegral_oscTurningAngle ha hb0 hc_lo hc_hi
  set T := incompleteEllipticF a b c (-c / b)
  have hmid : -T ≤ 2 * halfTreIntegral a b c ε ∧ 2 * halfTreIntegral a b c ε ≤ T :=
    ⟨by linarith, by linarith⟩
  rw [treTrajectoryTime_def]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow, one_mul]
    exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
  · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow]
    exact ⟨by linarith [hmid.2], by linarith [hmid.1]⟩

/-- For every $c \in (-b, 0)$, there exists a branch index $n \in \mathbb{N}$ satisfying
`treBranchCondition a b n c`. -/
theorem exists_treBranchCondition {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc_lo : -b < c) (hc_hi : c < 0) :
    ∃ n : ℕ, treBranchCondition a b n c := by
  set T := incompleteEllipticF a b c (-c / b)
  have hT : 0 < T := incompleteEllipticF_osc_pos ha hb0 hb1 hc_lo hc_hi
  by_cases h0 : 2 * π ≤ T
  · exact ⟨0, (treBranchCondition_zero a b c).2 h0⟩
  · push Not at h0
    set x := (2 * π / T + 1) / 2
    have hx_ge : (1 : ℝ) ≤ x := by
      have : 1 < 2 * π / T := (one_lt_div hT).2 h0
      unfold x
      linarith
    set n := ⌊x⌋₊
    have hn_ge : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx_ge)
    have hn_ne : n ≠ 0 := by omega
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hn_gt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    refine ⟨n, (treBranchCondition_of_ne_zero hn_ne).2 ⟨?_, ?_⟩⟩
    · have h1 : 2 * (n : ℝ) - 1 ≤ 2 * π / T := by unfold x at hn_le; linarith
      calc (2 * (n : ℝ) - 1) * T ≤ (2 * π / T) * T := mul_le_mul_of_nonneg_right h1 hT.le
        _ = 2 * π := div_mul_cancel₀ _ hT.ne'
    · have h2 : 2 * π / T ≤ 2 * (n : ℝ) + 1 := by unfold x at hn_gt; linarith
      calc 2 * π = (2 * π / T) * T := (div_mul_cancel₀ _ hT.ne').symm
        _ ≤ (2 * (n : ℝ) + 1) * T := mul_le_mul_of_nonneg_right h2 hT.le

/-- On any active branch $n \in \mathbb{N}$ for $c \in (-b, 0)$, there exists a unique
$\varepsilon \in [\varepsilon^*, \pi - \varepsilon^*]$ with
`treTrajectoryTime a b n c ε = 2 * π`. -/
theorem exists_unique_treTrajectoryTime_of_branch {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) {n : ℕ}
    (hbr : treBranchCondition a b n c) :
    ∃! ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c),
      treTrajectoryTime a b n c ε = 2 * π := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hle_ends : oscTurningAngle b c ≤ π - oscTurningAngle b c := by linarith [hturn.2]
  have hcont_h := continuousOn_halfTreIntegral_osc_Icc ha hb0 hb1 hc_lo hc_hi
  have hanti_h := strictAntiOn_halfTreIntegral_osc_Icc ha hb0 hb1 hc_lo hc_hi
  have hcont : ContinuousOn (treTrajectoryTime a b n c)
      (Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) := by
    have hfn : treTrajectoryTime a b n c = fun ε ↦
        2 * (n : ℝ) * incompleteEllipticF a b c (-c / b) +
          (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c ε) :=
      funext fun ε ↦ treTrajectoryTime_def a b n c ε
    rw [hfn]
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul hcont_h))
  have hT_eq := halfTreIntegral_oscTurningAngle ha hb0 hc_lo hc_hi
  set T := incompleteEllipticF a b c (-c / b)
  have hT : 0 < T := incompleteEllipticF_osc_pos ha hb0 hb1 hc_lo hc_hi
  have hval_lo : treTrajectoryTime a b n c (oscTurningAngle b c) =
      (2 * (n : ℝ) + (-1 : ℝ) ^ n) * T := by
    rw [treTrajectoryTime_def,
      show (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c (oscTurningAngle b c)) =
        (-1 : ℝ) ^ n * T by rw [hT_eq]]
    ring
  have hval_hi : treTrajectoryTime a b n c (π - oscTurningAngle b c) =
      (2 * (n : ℝ) - (-1 : ℝ) ^ n) * T := by
    rw [treTrajectoryTime_pi_sub,
      show (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c (oscTurningAngle b c)) =
        (-1 : ℝ) ^ n * T by rw [hT_eq]]
    ring
  have hinj : InjOn (treTrajectoryTime a b n c)
      (Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) := by
    intro ε₁ hε₁ ε₂ hε₂ heq
    rw [treTrajectoryTime_def, treTrajectoryTime_def] at heq
    have hpow_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hheq : halfTreIntegral a b c ε₁ = halfTreIntegral a b c ε₂ := by
      have : (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c ε₁) =
          (-1 : ℝ) ^ n * (2 * halfTreIntegral a b c ε₂) := by linarith
      have : 2 * halfTreIntegral a b c ε₁ = 2 * halfTreIntegral a b c ε₂ :=
        mul_left_cancel₀ hpow_ne this
      linarith
    exact hanti_h.injOn hε₁ hε₂ hheq
  have hex : ∃ ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c),
      treTrajectoryTime a b n c ε = 2 * π := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [hpow] at hval_lo hval_hi
      have hhi_le : (2 * ((k + k : ℕ) : ℝ) - 1) * T ≤ 2 * π := by
        rcases eq_or_ne (k + k) 0 with hk0 | hk0
        · rw [hk0]
          simp only [Nat.cast_zero, mul_zero, zero_sub, neg_one_mul]
          linarith [Real.pi_pos]
        · exact ((treBranchCondition_of_ne_zero hk0).1 hbr).1
      have hlo_ge : 2 * π ≤ (2 * ((k + k : ℕ) : ℝ) + 1) * T := by
        rcases eq_or_ne (k + k) 0 with hk0 | hk0
        · rw [hk0] at hbr ⊢
          simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
          exact (treBranchCondition_zero a b c).1 hbr
        · exact ((treBranchCondition_of_ne_zero hk0).1 hbr).2
      have hmem2pi : 2 * π ∈ Icc (treTrajectoryTime a b (k + k) c (π - oscTurningAngle b c))
          (treTrajectoryTime a b (k + k) c (oscTurningAngle b c)) := by
        rw [hval_hi, hval_lo]
        exact ⟨hhi_le, hlo_ge⟩
      exact intermediate_value_Icc' hle_ends hcont hmem2pi
    · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow] at hval_lo hval_hi
      have hn_ne : 2 * k + 1 ≠ 0 := by omega
      obtain ⟨hlo_le, hhi_ge⟩ := (treBranchCondition_of_ne_zero hn_ne).1 hbr
      have hmem2pi : 2 * π ∈ Icc (treTrajectoryTime a b (2 * k + 1) c (oscTurningAngle b c))
          (treTrajectoryTime a b (2 * k + 1) c (π - oscTurningAngle b c)) := by
        rw [hval_lo, hval_hi]
        exact ⟨by linarith, by linarith⟩
      exact intermediate_value_Icc hle_ends hcont hmem2pi
  obtain ⟨ε₀, hε₀, heq₀⟩ := hex
  exact ⟨ε₀, ⟨hε₀, heq₀⟩, fun ε hε ↦ hinj hε.1 hε₀ (hε.2.trans heq₀.symm)⟩

/-- Helper: integrability of `algIntegrand a b 0` on `(0, 1)`. -/
private lemma intervalIntegrable_algIntegrand_zero {a b u : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    IntervalIntegrable (algIntegrand a b 0) volume u 1 := by
  have h := intervalIntegrable_algIntegrand_diag ha hb0 hu0 hu1
  refine h.mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hfn : algIntegrand a b 0 = fun x ↦
        (1 - b * x) / √(x * (1 - x) * (a + b * x) * (0 + b * x)) :=
      funext fun x ↦ algIntegrand_def a b 0 x
    rw [hfn]
    fun_prop
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
    dsimp only
    rw [uIoc_of_le hu1.le] at hx
    by_cases hx1 : x = 1
    · subst hx1
      simp [algIntegrand_def]
    · have hx0 : 0 < x := hu0.trans hx.1
      have h1x : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hx1)
      have hxu : 0 < -b * u + b * x := by nlinarith [hx.1]
      have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2]
      rw [algIntegrand_def, algIntegrand_def, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_left hnum (by positivity) (Real.sqrt_le_sqrt ?_)
      have h1 : -b * u + b * x = b * (x - u) := by ring
      have h2 : 0 + b * x = b * x := zero_add _
      rw [h1, h2]
      have h3 : x - u ≤ x := by linarith [hu0]
      have h4 : 0 ≤ x * (1 - x) * (a + b * x) * b := by positivity
      calc x * (1 - x) * (a + b * x) * (b * (x - u))
          = (x * (1 - x) * (a + b * x) * b) * (x - u) := by ring
        _ ≤ (x * (1 - x) * (a + b * x) * b) * x := mul_le_mul_of_nonneg_left h3 h4
        _ = x * (1 - x) * (a + b * x) * (b * x) := by ring

theorem tendsto_incompleteEllipticF_zero_nhdsGT_zero {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) :
    Tendsto (fun u ↦ incompleteEllipticF a b 0 u) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set c0 := (1 - b / 2) / √(b * (a + b / 2))
  have hc0 : 0 < c0 := by
    have : 0 < 1 - b / 2 := by linarith
    positivity
  have hlim0 : Tendsto (fun u ↦ c0 * Real.log ((1 / 2) / u)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop hc0 ?_
    refine Real.tendsto_log_atTop.comp ?_
    refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) ?_
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero
  filter_upwards [hlim0.eventually (eventually_ge_atTop M),
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4) : Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] 0)] with u hM hu
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := by linarith [hu.2]
  have hintM : IntervalIntegrable (algIntegrand a b 0) volume u 1 :=
    intervalIntegrable_algIntegrand_zero ha hb0 hb1 hu0 hu1
  have hintSub : IntervalIntegrable (algIntegrand a b 0) volume u (1 / 2) :=
    hintM.mono_set (by
      rw [uIcc_of_le (by linarith [hu.2]), uIcc_of_le hu1.le]
      exact Icc_subset_Icc_right (by norm_num))
  have hintLog : IntervalIntegrable (fun x ↦ c0 * x⁻¹) volume u (1 / 2) :=
    ((continuousOn_id.inv₀ (fun x hx ↦ by
      rw [uIcc_of_le (by linarith [hu.2])] at hx
      exact (hu0.trans_le hx.1).ne')).const_mul c0).intervalIntegrable
  have hnonneg_top : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, algIntegrand a b 0 x := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
    rw [algIntegrand_def]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx.2
    have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2]
    positivity
  have hmono_log : ∫ x in u..(1 / 2 : ℝ), c0 * x⁻¹ ≤
      ∫ x in u..(1 / 2 : ℝ), algIntegrand a b 0 x := by
    rw [intervalIntegral.integral_of_le (by linarith [hu.2]),
      intervalIntegral.integral_of_le (by linarith [hu.2])]
    refine MeasureTheory.setIntegral_mono_on hintLog.1 hintSub.1
      measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := hu0.trans hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    rw [algIntegrand_def]
    have hnum_le : 1 - b / 2 ≤ 1 - b * x := by nlinarith [hx.2]
    have hden_pos : 0 < √(x * (1 - x) * (a + b * x) * (0 + b * x)) := by positivity
    have hden_le : √(x * (1 - x) * (a + b * x) * (0 + b * x)) ≤ √(b * (a + b / 2)) * x := by
      conv_rhs => rw [← Real.sqrt_sq hx0.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (1 - x) * (a + b * x) ≤ 1 * (a + b / 2) := by
        have : a + b * x ≤ a + b / 2 := by linarith [hx.2]
        nlinarith [hx.1]
      calc x * (1 - x) * (a + b * x) * (0 + b * x)
          = b * ((1 - x) * (a + b * x)) * x ^ 2 := by ring
        _ ≤ b * (1 * (a + b / 2)) * x ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hb0.le) (sq_nonneg x)
        _ = b * (a + b / 2) * x ^ 2 := by ring
    calc c0 * x⁻¹ = (1 - b / 2) / (√(b * (a + b / 2)) * x) := by
          unfold c0
          rw [div_mul_eq_div_div, ← div_eq_mul_inv]
      _ ≤ (1 - b * x) / √(x * (1 - x) * (a + b * x) * (0 + b * x)) :=
          div_le_div₀ (by linarith) hnum_le hden_pos hden_le
  have hlog_eq : ∫ x in u..(1 / 2 : ℝ), c0 * x⁻¹ = c0 * Real.log ((1 / 2) / u) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu0 (by norm_num)]
  rw [incompleteEllipticF_eq_integral_algIntegrand ha hb0,
    ← intervalIntegral.integral_add_adjacent_intervals hintSub
      (hintM.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le hu1.le]
        exact Icc_subset_Icc_left (by linarith [hu.2])))]
  linarith

/-- **Lemma 1 (uniqueness part)**: For $(a, b) \in (0, \infty) \times (0, 1)$, at most one
$\varepsilon \in \mathbb{R}$ satisfies $(c, \varepsilon) \in \mathcal{C}_{a,b}$. -/
theorem treCurve_unique_of_mem_Icc {a b c ε₁ ε₂ : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (h1 : inTreCurve a b c ε₁) (h2 : inTreCurve a b c ε₂) :
    ε₁ = ε₂ := by
  by_cases hc : 0 ≤ c
  · obtain ⟨_, hε₁, heq₁⟩ := (inTreCurve_of_nonneg hc).1 h1
    obtain ⟨_, hε₂, heq₂⟩ := (inTreCurve_of_nonneg hc).1 h2
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hanti := strictAntiOn_halfTreIntegral_of_nonneg ha hb0 hb1 le_rfl
      have hpos_eps : ∀ {ε : ℝ}, ε ∈ Ico 0 (π / 2) → 2 * halfTreIntegral a b 0 ε = 2 * π →
          0 < ε := by
        intro ε hε heq
        rcases eq_or_lt_of_le hε.1 with rfl | hpos
        · exfalso
          rw [halfTreIntegral_def, sub_zero] at heq
          have hnotint : ¬ IntervalIntegrable (trigIntegrand a b 0) volume 0 (π / 2) := by
            intro hint
            have hbnd : ∀ u ∈ Ioo (0 : ℝ) 1,
                incompleteEllipticF a b 0 u ≤
                  2 * ∫ ψ in (0 : ℝ)..(π / 2), trigIntegrand a b 0 ψ := by
              intro u hu
              have hεu : arcsin √u ∈ Ioo 0 (π / 2) :=
                ⟨arcsin_pos.2 (Real.sqrt_pos.2 hu.1),
                  arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' (by norm_num)).2 (by simpa using hu.2))⟩
              have hu_eq : sin (arcsin √u) ^ 2 = u := by
                rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu.2.le),
                  Real.sq_sqrt hu.1.le]
              rw [← hu_eq,
                ← two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 0 hεu.1.le hεu.2.le,
                halfTreIntegral_def]
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              exact intervalIntegral.integral_mono_interval (f := trigIntegrand a b 0)
                le_rfl (sub_nonneg.2 hεu.2.le) (sub_le_self _ hεu.1.le)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun ψ hψ ↦ by
                  by_cases hEq : ψ = π / 2
                  · rw [hEq, trigIntegrand_def, cos_pi_div_two]
                    simp
                  · exact (trigIntegrand_pos_of_nonneg ha hb0 hb1 le_rfl
                      (by linarith [hψ.1, Real.pi_pos]) (lt_of_le_of_ne hψ.2 hEq)).le) hint
            have hlim := tendsto_incompleteEllipticF_zero_nhdsGT_zero ha hb0 hb1
            have hev := (hlim.eventually (eventually_gt_atTop
              (2 * ∫ ψ in (0 : ℝ)..(π / 2), trigIntegrand a b 0 ψ))).and
              (Ioo_mem_nhdsGT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0)
            obtain ⟨u, hgt, hu⟩ := hev.exists
            linarith [hbnd u hu]
          rw [intervalIntegral.integral_undef hnotint, mul_zero] at heq
          linarith [Real.pi_pos]
        · exact hpos
      exact hanti.injOn ⟨hpos_eps hε₁ heq₁, hε₁.2.le⟩ ⟨hpos_eps hε₂ heq₂, hε₂.2.le⟩ (by linarith)
    · have hanti_pos : StrictAntiOn (halfTreIntegral a b c) (Ico 0 (π / 2)) := by
        intro e₁ he₁ e₂ he₂ hlt
        rw [halfTreIntegral_def, halfTreIntegral_def]
        have hcont_c := continuous_trigIntegrand_of_pos ha hb0 hc_pos
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont_c.intervalIntegrable (μ := volume) 0 (π / 2 - e₂))
          (hcont_c.intervalIntegrable (μ := volume) (π / 2 - e₂) (π / 2 - e₁))
        have hpos_rem : 0 < ∫ ψ in (π / 2 - e₂)..(π / 2 - e₁), trigIntegrand a b c ψ := by
          refine intervalIntegral.integral_pos (by linarith) hcont_c.continuousOn
            (fun ψ _ ↦ ?_) ⟨π / 2 - e₂, ⟨le_rfl, by linarith⟩, ?_⟩
          · rw [trigIntegrand_def]
            have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
            have hab : 0 < a + b * cos ψ ^ 2 := by positivity
            have hcb : 0 < c + b * cos ψ ^ 2 := by positivity
            positivity
          · rw [trigIntegrand_def]
            have hnum : 0 < 1 - b * cos (π / 2 - e₂) ^ 2 := by
              nlinarith [cos_sq_le_one (π / 2 - e₂)]
            have hab : 0 < a + b * cos (π / 2 - e₂) ^ 2 := by positivity
            have hcb : 0 < c + b * cos (π / 2 - e₂) ^ 2 := by positivity
            positivity
        linarith
      exact hanti_pos.injOn hε₁ hε₂ (by linarith)
  · push Not at hc
    obtain ⟨hc_mem, hε₁, n₁, hbr₁, heq₁⟩ := (inTreCurve_of_neg hc).1 h1
    obtain ⟨_, hε₂, n₂, hbr₂, heq₂⟩ := (inTreCurve_of_neg hc).1 h2
    have hT := incompleteEllipticF_osc_pos ha hb0 hb1 hc_mem.1 hc_mem.2
    set T := incompleteEllipticF a b c (-c / b)
    have hanti := strictAntiOn_halfTreIntegral_osc_Icc ha hb0 hb1 hc_mem.1 hc_mem.2
    have hT_half := halfTreIntegral_oscTurningAngle ha hb0 hc_mem.1 hc_mem.2
    by_cases hn : n₁ = n₂
    · subst hn
      rw [treTrajectoryTime_def] at heq₁ heq₂
      have hpow_ne : (-1 : ℝ) ^ n₁ ≠ 0 := pow_ne_zero n₁ (by norm_num)
      have hheq : halfTreIntegral a b c ε₁ = halfTreIntegral a b c ε₂ := by
        have : (-1 : ℝ) ^ n₁ * (2 * halfTreIntegral a b c ε₁) =
            (-1 : ℝ) ^ n₁ * (2 * halfTreIntegral a b c ε₂) := by linarith
        have : 2 * halfTreIntegral a b c ε₁ = 2 * halfTreIntegral a b c ε₂ :=
          mul_left_cancel₀ hpow_ne this
        linarith
      exact hanti.injOn hε₁ hε₂ hheq
    · have hcross : ∀ {m₁ m₂ : ℕ} {e₁ e₂ : ℝ},
          m₁ < m₂ →
          e₁ ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) →
          e₂ ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) →
          treBranchCondition a b m₁ c → treBranchCondition a b m₂ c →
          treTrajectoryTime a b m₁ c e₁ = 2 * π →
          treTrajectoryTime a b m₂ c e₂ = 2 * π →
          e₁ = e₂ := by
        intro m₁ m₂ e₁ e₂ hlt he₁ he₂ hbm₁ hbm₂ ht₁ ht₂
        have hm2_ne : m₂ ≠ 0 := by omega
        obtain ⟨hm2_lo, _⟩ := (treBranchCondition_of_ne_zero hm2_ne).1 hbm₂
        have hm1_hi : 2 * π ≤ (2 * (m₁ : ℝ) + 1) * T := by
          rcases eq_or_ne m₁ 0 with rfl | hm1_ne
          · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
            exact (treBranchCondition_zero a b c).1 hbm₁
          · exact ((treBranchCondition_of_ne_zero hm1_ne).1 hbm₁).2
        have hstep : m₂ = m₁ + 1 ∧ (2 * (m₁ : ℝ) + 1) * T = 2 * π := by
          have hm_le : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
          have h1 : (2 * (m₁ : ℝ) + 1) * T ≤ (2 * (m₂ : ℝ) - 1) * T :=
            mul_le_mul_of_nonneg_right (by linarith) hT.le
          have heqT : (2 * (m₁ : ℝ) + 1) * T = (2 * (m₂ : ℝ) - 1) * T := by linarith
          have hm_eq : (m₂ : ℝ) = (m₁ : ℝ) + 1 := by
            have := mul_right_cancel₀ hT.ne' heqT
            linarith
          have hm_nat : m₂ = m₁ + 1 := by exact_mod_cast hm_eq
          exact ⟨hm_nat, by linarith⟩
        obtain ⟨rfl, hTval⟩ := hstep
        dsimp only [T] at hTval
        have hturn := oscTurningAngle_mem_Ioo hb0 hc_mem.1 hc_mem.2
        have hlo_mem : oscTurningAngle b c ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
          ⟨le_rfl, by linarith [hturn.2]⟩
        have hhi_mem :
            π - oscTurningAngle b c ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
          ⟨by linarith [hturn.2], le_rfl⟩
        rcases Nat.even_or_odd m₁ with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hpow1 : (-1 : ℝ) ^ (k + k) = 1 := by
            rw [← two_mul, pow_mul]
            norm_num
          have hpow2 : (-1 : ℝ) ^ (k + k + 1) = -1 := by
            rw [pow_add, hpow1]
            norm_num
          rw [treTrajectoryTime_def, hpow1] at ht₁
          rw [treTrajectoryTime_def, hpow2] at ht₂
          push_cast at ht₁ ht₂ hTval
          have he1_val : halfTreIntegral a b c e₁ =
              halfTreIntegral a b c (oscTurningAngle b c) := by
            linarith
          have he2_val : halfTreIntegral a b c e₂ =
              halfTreIntegral a b c (oscTurningAngle b c) := by
            linarith
          exact (hanti.injOn he₁ hlo_mem he1_val).trans (hanti.injOn he₂ hlo_mem he2_val).symm
        · have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
            rw [pow_add, pow_mul]
            norm_num
          have hpow2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
            rw [pow_add, hpow1]
            norm_num
          rw [treTrajectoryTime_def, hpow1] at ht₁
          rw [treTrajectoryTime_def, hpow2] at ht₂
          push_cast at ht₁ ht₂ hTval
          have he1_val : halfTreIntegral a b c e₁ =
              halfTreIntegral a b c (π - oscTurningAngle b c) := by
            rw [halfTreIntegral_pi_sub]
            linarith
          have he2_val : halfTreIntegral a b c e₂ =
              halfTreIntegral a b c (π - oscTurningAngle b c) := by
            rw [halfTreIntegral_pi_sub]
            linarith
          exact (hanti.injOn he₁ hhi_mem he1_val).trans (hanti.injOn he₂ hhi_mem he2_val).symm
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact hcross hlt hε₁ hε₂ hbr₁ hbr₂ heq₁ heq₂
      · exact (hcross hgt hε₂ hε₁ hbr₂ hbr₁ heq₂ heq₁).symm

/-- Existence and uniqueness of $(c, \varepsilon) \in \mathcal{C}_{a,b}$ for every
$c \in (-b, 0)$. -/
theorem exists_unique_inTreCurve_of_mem_Ioo_neg {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    ∃! ε : ℝ, inTreCurve a b c ε := by
  obtain ⟨n, hbr⟩ := exists_treBranchCondition ha hb0 hb1 hc_lo hc_hi
  obtain ⟨ε₀, ⟨hε₀, heq₀⟩, _⟩ :=
    exists_unique_treTrajectoryTime_of_branch ha hb0 hb1 hc_lo hc_hi hbr
  refine ⟨ε₀, (inTreCurve_of_neg hc_hi).2 ⟨⟨hc_lo, hc_hi⟩, hε₀, n, hbr, heq₀⟩, fun ε hε ↦ ?_⟩
  exact treCurve_unique_of_mem_Icc ha hb0 hb1 hε
    ((inTreCurve_of_neg hc_hi).2 ⟨⟨hc_lo, hc_hi⟩, hε₀, n, hbr, heq₀⟩)

/-! ### Proposition 3: TRE on the separatrix and perfect TRE -/

/-- **Proposition 3 (`\label{prop.perf}`, part 1)**: For $(a, b) \in (0, \infty) \times (0, 1)$,
there exists a unique $u_0 \in (0, 1)$ with $F_{a,b}(0, u_0) = 2\pi$, and equivalently a unique
$\varepsilon_0 \in (0, \pi/2)$ such that $(0, \varepsilon_0) \in \mathcal{C}_{a,b}$ (a TRE on the
separatrix $c = 0$). -/
theorem exists_unique_tre_on_separatrix {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    (∃! u₀ ∈ Ioo 0 1, incompleteEllipticF a b 0 u₀ = 2 * π) ∧
      (∃! ε₀ ∈ Ioo 0 (π / 2), inTreCurve a b 0 ε₀) := by
  have hanti : StrictAntiOn (fun u ↦ incompleteEllipticF a b 0 u) (Ioc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp only
    rw [incompleteEllipticF_eq_integral_algIntegrand ha hb0,
      incompleteEllipticF_eq_integral_algIntegrand ha hb0]
    have hint1 : IntervalIntegrable (algIntegrand a b 0) volume u₁ 1 :=
      intervalIntegrable_algIntegrand_zero ha hb0 hb1 hu₁.1 (hlt.trans_le hu₂.2)
    have hint12 : IntervalIntegrable (algIntegrand a b 0) volume u₁ u₂ :=
      hint1.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le (hlt.trans_le hu₂.2).le]
        exact Icc_subset_Icc_right hu₂.2)
    have hint2 : IntervalIntegrable (algIntegrand a b 0) volume u₂ 1 :=
      hint1.mono_set (by
        rw [uIcc_of_le hu₂.2, uIcc_of_le (hlt.trans_le hu₂.2).le]
        exact Icc_subset_Icc_left hlt.le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint12 hint2
    obtain ⟨xmid, hxm1, hxm2⟩ := exists_between hlt
    obtain ⟨xmid2, hxm2a, hxm2b⟩ := exists_between hxm2
    have hcont_mid : ContinuousOn (algIntegrand a b 0) (Icc xmid xmid2) := by
      have hfn : algIntegrand a b 0 = fun x ↦
          (1 - b * x) / √(x * (1 - x) * (a + b * x) * (0 + b * x)) :=
        funext fun x ↦ algIntegrand_def a b 0 x
      rw [hfn]
      refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun x hx ↦ ?_
      have hx0 : 0 < x := (hu₁.1.trans hxm1).trans_le hx.1
      have h1x : 0 < 1 - x := by linarith [hx.2, hxm2b, hu₂.2]
      exact (Real.sqrt_pos.2 (by positivity)).ne'
    have hint_a : IntervalIntegrable (algIntegrand a b 0) volume u₁ xmid :=
      hint12.mono_set (by
        rw [uIcc_of_le hxm1.le, uIcc_of_le hlt.le]
        exact Icc_subset_Icc_right (hxm2a.trans hxm2b).le)
    have hint_bc : IntervalIntegrable (algIntegrand a b 0) volume xmid u₂ :=
      hint12.mono_set (by
        rw [uIcc_of_le hxm2.le, uIcc_of_le hlt.le]
        exact Icc_subset_Icc_left hxm1.le)
    have hint_b : IntervalIntegrable (algIntegrand a b 0) volume xmid xmid2 :=
      hint_bc.mono_set (by
        rw [uIcc_of_le hxm2a.le, uIcc_of_le hxm2.le]
        exact Icc_subset_Icc_right hxm2b.le)
    have hint_c : IntervalIntegrable (algIntegrand a b 0) volume xmid2 u₂ :=
      hint_bc.mono_set (by
        rw [uIcc_of_le hxm2b.le, uIcc_of_le hxm2.le]
        exact Icc_subset_Icc_left hxm2a.le)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_a hint_bc
    have hsplit3 := intervalIntegral.integral_add_adjacent_intervals hint_b hint_c
    have hnonneg_a : 0 ≤ ∫ x in u₁..xmid, algIntegrand a b 0 x := by
      refine intervalIntegral.integral_nonneg hxm1.le fun x hx ↦ ?_
      rw [algIntegrand_def]
      have hx0 : 0 < x := hu₁.1.trans_le hx.1
      have h1x : 0 ≤ 1 - x := by linarith [hx.2, hxm2, hu₂.2]
      have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2, hxm2, hu₂.2]
      positivity
    have hnonneg_c : 0 ≤ ∫ x in xmid2..u₂, algIntegrand a b 0 x := by
      refine intervalIntegral.integral_nonneg hxm2b.le fun x hx ↦ ?_
      rw [algIntegrand_def]
      have hx0 : 0 < x := ((hu₁.1.trans hxm1).trans hxm2a).trans_le hx.1
      have h1x : 0 ≤ 1 - x := by linarith [hx.2, hu₂.2]
      have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2, hu₂.2]
      positivity
    have hpos_b : 0 < ∫ x in xmid..xmid2, algIntegrand a b 0 x := by
      refine intervalIntegral.integral_pos hxm2a hcont_mid (fun x hx ↦ ?_)
        ⟨xmid, ⟨le_rfl, hxm2a.le⟩, ?_⟩
      · rw [algIntegrand_def]
        have hx0 : 0 < x := (hu₁.1.trans hxm1).trans hx.1
        have h1x : 0 < 1 - x := by linarith [hx.2, hxm2b, hu₂.2]
        have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2, hxm2b, hu₂.2]
        positivity
      · rw [algIntegrand_def]
        have hx0 : 0 < xmid := hu₁.1.trans hxm1
        have h1x : 0 < 1 - xmid := by linarith [hxm2a, hxm2b, hu₂.2]
        have hnum : 0 < 1 - b * xmid := by nlinarith [hxm2a, hxm2b, hu₂.2]
        positivity
    linarith
  have hlim := tendsto_incompleteEllipticF_zero_nhdsGT_zero ha hb0 hb1
  have hev := (hlim.eventually (eventually_gt_atTop (2 * π))).and
    (Ioo_mem_nhdsGT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0)
  obtain ⟨ulo, hgt_lo, hulo⟩ := hev.exists
  have hcont_u : ContinuousOn (fun u ↦ incompleteEllipticF a b 0 u) (Icc ulo 1) := by
    have hint_lo : IntervalIntegrable (algIntegrand a b 0) volume ulo 1 :=
      intervalIntegrable_algIntegrand_zero ha hb0 hb1 hulo.1 hulo.2
    have heq : EqOn (fun u ↦ incompleteEllipticF a b 0 u)
        (fun u ↦ (∫ x in ulo..1, algIntegrand a b 0 x) - ∫ x in ulo..u, algIntegrand a b 0 x)
        (Icc ulo 1) := by
      intro u hu
      dsimp only
      rw [incompleteEllipticF_eq_integral_algIntegrand ha hb0]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_lo.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le hulo.2.le]
          exact Icc_subset_Icc_right hu.2))
        (hint_lo.mono_set (by
          rw [uIcc_of_le hu.2, uIcc_of_le hulo.2.le]
          exact Icc_subset_Icc_left hu.1))
      linarith
    have hprim : ContinuousOn (fun u ↦ ∫ x in ulo..u, algIntegrand a b 0 x) (Icc ulo 1) :=
      continuousOn_primitive_Icc_of_intervalIntegrable hulo.2.le hint_lo ⟨le_rfl, hulo.2.le⟩
    exact (continuousOn_const.sub hprim).congr heq
  have hval_one : incompleteEllipticF a b 0 1 = 0 := by
    rw [incompleteEllipticF_def, intervalIntegral.integral_same, mul_zero]
  have hivt := intermediate_value_Icc' hulo.2.le hcont_u ⟨by linarith [Real.pi_pos], hgt_lo.le⟩
  obtain ⟨u₀, hu₀_icc, heq_u₀⟩ := hivt
  dsimp only at heq_u₀
  have hu₀_pos : 0 < u₀ := hulo.1.trans_le hu₀_icc.1
  have hu₀_lt1 : u₀ < 1 := lt_of_le_of_ne hu₀_icc.2 (by rintro rfl; linarith [Real.pi_pos])
  have hu₀_uniq : ∀ u, (u ∈ Ioo (0 : ℝ) 1 ∧ incompleteEllipticF a b 0 u = 2 * π) → u = u₀ := by
    rintro u ⟨hu, heq⟩
    exact hanti.injOn ⟨hu.1, hu.2.le⟩ ⟨hu₀_pos, hu₀_lt1.le⟩ (heq.trans heq_u₀.symm)
  set ε₀ := arcsin √u₀
  have hε₀ : ε₀ ∈ Ioo 0 (π / 2) :=
    ⟨arcsin_pos.2 (Real.sqrt_pos.2 hu₀_pos),
      arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' (by norm_num)).2 (by simpa using hu₀_lt1))⟩
  have hsin_ε₀ : sin ε₀ ^ 2 = u₀ := by
    unfold ε₀
    rw [sin_arcsin (by linarith [Real.sqrt_nonneg u₀]) (Real.sqrt_le_one.2 hu₀_lt1.le),
      Real.sq_sqrt hu₀_pos.le]
  have htre₀ : inTreCurve a b 0 ε₀ := by
    refine (inTreCurve_of_nonneg le_rfl).2 ⟨⟨le_rfl, ha⟩, ⟨hε₀.1.le, hε₀.2⟩, ?_⟩
    rw [two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 0 hε₀.1.le hε₀.2.le,
      hsin_ε₀, heq_u₀]
  refine ⟨⟨u₀, ⟨⟨hu₀_pos, hu₀_lt1⟩, heq_u₀⟩, hu₀_uniq⟩, ⟨ε₀, ⟨hε₀, htre₀⟩, fun ε hε ↦ ?_⟩⟩
  exact treCurve_unique_of_mem_Icc ha hb0 hb1 hε.2 htre₀

/-- The unique twist defect $\varepsilon_0(a,b) \in (0, \pi/2)$ on the separatrix $c = 0$. -/
noncomputable def separatrixTreDefect (a b : ℝ) : ℝ :=
  Classical.epsilon fun ε ↦ ε ∈ Ioo 0 (π / 2) ∧ inTreCurve a b 0 ε

/-- Definitional expansion of `separatrixTreDefect`. -/
theorem separatrixTreDefect_def (a b : ℝ) :
    separatrixTreDefect a b =
      Classical.epsilon fun ε ↦ ε ∈ Ioo 0 (π / 2) ∧ inTreCurve a b 0 ε :=
  rfl

theorem separatrixTreDefect_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    separatrixTreDefect a b ∈ Ioo 0 (π / 2) := by
  obtain ⟨_, ⟨ε₀, hε₀, _⟩⟩ := exists_unique_tre_on_separatrix ha hb0 hb1
  rw [separatrixTreDefect_def]
  exact (Classical.epsilon_spec (p := fun ε ↦ ε ∈ Ioo 0 (π / 2) ∧ inTreCurve a b 0 ε) ⟨ε₀, hε₀⟩).1

theorem inTreCurve_zero_separatrixTreDefect {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    inTreCurve a b 0 (separatrixTreDefect a b) := by
  obtain ⟨_, ⟨ε₀, hε₀, _⟩⟩ := exists_unique_tre_on_separatrix ha hb0 hb1
  rw [separatrixTreDefect_def]
  exact (Classical.epsilon_spec (p := fun ε ↦ ε ∈ Ioo 0 (π / 2) ∧ inTreCurve a b 0 ε) ⟨ε₀, hε₀⟩).2

private lemma continuousOn_montgomeryPhaseRot_Ioo {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) :
    ContinuousOn (montgomeryPhaseRot a b) (Ioo 0 a) := by
  intro c₀ hc₀
  have hc₀0 : 0 < c₀ := hc₀.1
  have hca₀ : 0 < a - c₀ := sub_pos.2 hc₀.2
  obtain ⟨δ, hδ0, hδlo, hδhi⟩ : ∃ δ > 0, δ < c₀ ∧ c₀ + δ < a := by
    refine ⟨min (c₀ / 2) ((a - c₀) / 2), by positivity, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · have := min_le_right (c₀ / 2) ((a - c₀) / 2)
      linarith
  have hnhds : Ioo δ (c₀ + δ) ∈ 𝓝 c₀ := Ioo_mem_nhds hδlo (by linarith)
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ 1 / √(a * δ)) volume 0 (π / 2) :=
    intervalIntegrable_const
  have hlim : Tendsto (montgomeryPhaseRot a b) (𝓝 c₀) (𝓝 (montgomeryPhaseRot a b c₀)) := by
    have hfn : montgomeryPhaseRot a b =
        fun c ↦ 4 * ∫ ψ in (0 : ℝ)..(π / 2), trigIntegrand a b c ψ :=
      funext fun c ↦ montgomeryPhaseRot_def a b c
    rw [hfn]
    refine Tendsto.const_mul 4 ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 1 / √(a * δ)) ?_ ?_ hdom ?_
    · filter_upwards [hnhds] with c hc
      exact (continuous_trigIntegrand_of_pos ha hb0 (hδ0.trans hc.1)).aestronglyMeasurable
    · filter_upwards [hnhds] with c hc
      refine Filter.Eventually.of_forall fun ψ _ ↦ ?_
      simp_rw [trigIntegrand_def]
      have hc0 : 0 < c := hδ0.trans hc.1
      have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
      have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
      have hcb_pos : 0 < c + b * cos ψ ^ 2 := by positivity
      have hnum_nonneg : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
      have hnum_le : 1 - b * cos ψ ^ 2 ≤ 1 := by nlinarith
      have hden_pos : 0 < √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
      refine div_le_div₀ zero_le_one hnum_le (by positivity) (Real.sqrt_le_sqrt ?_)
      nlinarith [hc.1]
    · refine Filter.Eventually.of_forall fun ψ _ ↦ ?_
      simp_rw [trigIntegrand_def]
      have hcos : 0 ≤ cos ψ ^ 2 := sq_nonneg _
      have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
      have hcb_pos : 0 < c₀ + b * cos ψ ^ 2 := by positivity
      have hden_pos : 0 < √((a + b * cos ψ ^ 2) * (c₀ + b * cos ψ ^ 2)) := by positivity
      have hcont_den : Continuous (fun c : ℝ ↦ √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2))) := by
        fun_prop
      exact tendsto_const_nhds.div (hcont_den.tendsto c₀) hden_pos.ne'
  exact ContinuousAt.continuousWithinAt (f := montgomeryPhaseRot a b) hlim

private lemma tendsto_montgomeryPhaseRot_nhdsGT_zero {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) :
    Tendsto (montgomeryPhaseRot a b) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set K := (4 * (1 - b) / √((a + b) * (1 + b)))
  have hK : 0 < K := by
    have : 0 < 1 - b := by linarith
    positivity
  have hlim0 : Tendsto (fun c : ℝ ↦ K * Real.log (1 / √c)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop hK ?_
    refine Real.tendsto_log_atTop.comp ?_
    have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with c hc
            exact Real.sqrt_pos.2 hc⟩
    simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsq
  filter_upwards [hlim0.eventually (eventually_ge_atTop M),
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4) : Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] 0)] with c hM hc
  have hc0 : 0 < c := hc.1
  have hsq_pos : 0 < √c := Real.sqrt_pos.2 hc0
  have hsq_lt : √c < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [hc.2]
  have hpi2 : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  have hlo_ge : 0 < π / 2 - 1 := by linarith
  have hsub_le : π / 2 - 1 ≤ π / 2 - √c := by linarith
  have hcont_c := continuous_trigIntegrand_of_pos ha hb0 hc0
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_c.intervalIntegrable (μ := volume) 0 (π / 2 - 1))
    (hcont_c.intervalIntegrable (μ := volume) (π / 2 - 1) (π / 2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_c.intervalIntegrable (μ := volume) (π / 2 - 1) (π / 2 - √c))
    (hcont_c.intervalIntegrable (μ := volume) (π / 2 - √c) (π / 2))
  have hnn1 : 0 ≤ ∫ ψ in (0 : ℝ)..(π / 2 - 1), trigIntegrand a b c ψ :=
    intervalIntegral.integral_nonneg hlo_ge.le fun ψ hψ ↦
      (trigIntegrand_pos_of_nonneg ha hb0 hb1 hc0.le
        (by linarith [hψ.1, Real.pi_pos]) (by linarith [hψ.2])).le
  have hnn3 : 0 ≤ ∫ ψ in (π / 2 - √c)..(π / 2), trigIntegrand a b c ψ := by
    refine intervalIntegral.integral_nonneg (by linarith [hsq_pos]) fun ψ hψ ↦ ?_
    by_cases hEq : ψ = π / 2
    · rw [hEq, trigIntegrand_def, cos_pi_div_two]
      simp
    · exact (trigIntegrand_pos_of_nonneg ha hb0 hb1 hc0.le
        (by linarith [hψ.1, hsq_lt, Real.pi_pos]) (lt_of_le_of_ne hψ.2 hEq)).le
  have hmono : ∫ ψ in (π / 2 - 1)..(π / 2 - √c),
      ((1 - b) / √((a + b) * (1 + b))) * (π / 2 - ψ)⁻¹ ≤
      ∫ ψ in (π / 2 - 1)..(π / 2 - √c), trigIntegrand a b c ψ := by
    refine intervalIntegral.integral_mono_on hsub_le
      (((continuousOn_const.sub continuousOn_id).inv₀ (fun ψ hψ ↦ by
        rw [uIcc_of_le hsub_le] at hψ
        dsimp at *
        linarith [hψ.2, hsq_pos])).const_mul _).intervalIntegrable
      (hcont_c.intervalIntegrable _ _) fun ψ hψ ↦ ?_
    have hψ_pos : 0 < π / 2 - ψ := by linarith [hψ.2, hsq_pos]
    have hψ_le1 : π / 2 - ψ ≤ 1 := by linarith [hψ.1]
    have hcos_eq : cos ψ = sin (π / 2 - ψ) := (Real.sin_pi_div_two_sub ψ).symm
    have hcos_le : cos ψ ≤ π / 2 - ψ := by
      rw [hcos_eq]
      exact Real.sin_le hψ_pos.le
    have hcos_nonneg : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc
      ⟨by linarith [hψ.1, hlo_ge, Real.pi_pos], by linarith [hψ.2, hsq_pos]⟩
    have hcos_sq : cos ψ ^ 2 ≤ (π / 2 - ψ) ^ 2 := by nlinarith
    have hcos_sq_le1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
    have hc_le_sq : c ≤ (π / 2 - ψ) ^ 2 := by
      have h1 : √c ≤ π / 2 - ψ := by linarith [hψ.2]
      have h2 : √c ^ 2 ≤ (π / 2 - ψ) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hc0.le] at h2
    rw [trigIntegrand_def]
    have hnum_le : 1 - b ≤ 1 - b * cos ψ ^ 2 := by nlinarith
    have hden_pos : 0 < √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) := by positivity
    have hden_le : √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) ≤
        √((a + b) * (1 + b)) * (π / 2 - ψ) := by
      conv_rhs => rw [← Real.sqrt_sq hψ_pos.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : a + b * cos ψ ^ 2 ≤ a + b := by nlinarith
      have h2 : c + b * cos ψ ^ 2 ≤ (1 + b) * (π / 2 - ψ) ^ 2 := by nlinarith
      have h3 : 0 ≤ a + b * cos ψ ^ 2 := by positivity
      have h4 : 0 ≤ c + b * cos ψ ^ 2 := by positivity
      calc (a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)
          ≤ (a + b) * ((1 + b) * (π / 2 - ψ) ^ 2) := mul_le_mul h1 h2 h4 (by positivity)
        _ = (a + b) * (1 + b) * (π / 2 - ψ) ^ 2 := by ring
    calc ((1 - b) / √((a + b) * (1 + b))) * (π / 2 - ψ)⁻¹
        = (1 - b) / (√((a + b) * (1 + b)) * (π / 2 - ψ)) := by
          rw [div_mul_eq_div_div, ← div_eq_mul_inv]
      _ ≤ (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
          div_le_div₀ (by linarith) hnum_le hden_pos hden_le
  have hlog_val : ∫ ψ in (π / 2 - 1)..(π / 2 - √c),
      ((1 - b) / √((a + b) * (1 + b))) * (π / 2 - ψ)⁻¹ =
      ((1 - b) / √((a + b) * (1 + b))) * Real.log (1 / √c) := by
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t⁻¹) (π / 2)
      (a := π / 2 - 1) (b := π / 2 - √c)
    have h1 : π / 2 - (π / 2 - √c) = √c := by ring
    have h2 : π / 2 - (π / 2 - 1) = 1 := by ring
    rw [h1, h2, integral_inv_of_pos hsq_pos zero_lt_one] at hcomp
    rw [hcomp]
  rw [montgomeryPhaseRot_def]
  have hK_eq : K * Real.log (1 / √c) =
      4 * (((1 - b) / √((a + b) * (1 + b))) * Real.log (1 / √c)) := by
    unfold K
    ring
  linarith [hM, hK_eq, hlog_val, hmono, hsplit1, hsplit2, hnn1, hnn3]

private lemma two_pi_mul_geometricConstJ_le_montgomeryPhaseRot {a b c : ℝ} (ha : 0 < a)
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hca : c < a) :
    2 * π * geometricConstJ a b ≤ montgomeryPhaseRot a b c := by
  have hlim := tendsto_montgomeryPhaseRot_nhdsLT ha hb0 hb1
  have hanti := strictAntiOn_montgomeryPhaseRot ha hb0 hb1
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hca] with x hx
  exact (hanti hc0 (hc0.trans hx.1) hx.1).le

/-- **Proposition 3 (`\label{prop.perf}`, part 2)**: For $(a, b) \in (0, \infty) \times (0, 1)$,
a perfect TRE ($\varepsilon = 0$) occurs for some $c_0 \in (-b, a)$ if and only if
$\mathcal{J}(a,b) < 2$, in which case $c_0 \in (0, a)$ is unique. -/
theorem exists_perfect_tre_iff {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    ((∃ c₀ ∈ Ioo (-b) a, inTreCurve a b c₀ 0) ↔ geometricConstJ a b < 2) ∧
      (geometricConstJ a b < 2 → ∃! c₀ ∈ Ioo 0 a, inTreCurve a b c₀ 0) := by
  have hno_neg : ∀ c, c < 0 → ¬ inTreCurve a b c 0 := by
    intro c hc h
    obtain ⟨hc_mem, hε, _⟩ := (inTreCurve_of_neg hc).1 h
    have hturn := oscTurningAngle_mem_Ioo hb0 hc_mem.1 hc_mem.2
    linarith [hε.1, hturn.1]
  have hno_zero : ¬ inTreCurve a b 0 0 := by
    intro h
    have hsep := inTreCurve_zero_separatrixTreDefect ha hb0 hb1
    have hmem := separatrixTreDefect_mem_Ioo ha hb0 hb1
    have heq := treCurve_unique_of_mem_Icc ha hb0 hb1 h hsep
    linarith [hmem.1]
  have hpos_iff : ∀ c ∈ Ioo 0 a, inTreCurve a b c 0 ↔ montgomeryPhaseRot a b c = 4 * π := by
    intro c hc
    rw [inTreCurve_of_nonneg hc.1.le, montgomeryPhaseRot_def, halfTreIntegral_def, sub_zero]
    refine ⟨fun ⟨_, _, heq⟩ ↦ by linarith,
      fun heq ↦ ⟨⟨hc.1.le, hc.2⟩, ⟨le_rfl, Real.pi_div_two_pos⟩, by linarith⟩⟩
  have hanti := strictAntiOn_montgomeryPhaseRot ha hb0 hb1
  have hlim_a := tendsto_montgomeryPhaseRot_nhdsLT ha hb0 hb1
  have hcont_rot := continuousOn_montgomeryPhaseRot_Ioo ha hb0 hb1
  have hlim_zero := tendsto_montgomeryPhaseRot_nhdsGT_zero ha hb0 hb1
  have huniq_of_lt : geometricConstJ a b < 2 → ∃! c₀ ∈ Ioo 0 a, inTreCurve a b c₀ 0 := by
    intro hJ
    have hJpi : 2 * π * geometricConstJ a b < 4 * π := by nlinarith [Real.pi_pos]
    have hev_lo := (hlim_zero.eventually (eventually_gt_atTop (4 * π))).and (Ioo_mem_nhdsGT ha)
    obtain ⟨clo, hgt_lo, hclo⟩ := hev_lo.exists
    have hev_hi := (hlim_a.eventually (eventually_lt_nhds hJpi)).and (Ioo_mem_nhdsLT hclo.2)
    obtain ⟨chi, hlt_hi, hchi⟩ := hev_hi.exists
    have hivt := intermediate_value_Icc' hchi.1.le
      (hcont_rot.mono (Icc_subset_Ioo hclo.1 hchi.2)) ⟨hlt_hi.le, hgt_lo.le⟩
    obtain ⟨c₀, hc₀_icc, heq_c₀⟩ := hivt
    have hc₀_mem : c₀ ∈ Ioo 0 a := ⟨hclo.1.trans_le hc₀_icc.1, hc₀_icc.2.trans_lt hchi.2⟩
    refine ⟨c₀, ⟨hc₀_mem, (hpos_iff c₀ hc₀_mem).2 heq_c₀⟩, ?_⟩
    rintro c ⟨hc_mem, hc_tre⟩
    exact hanti.injOn hc_mem.1 hc₀_mem.1 (((hpos_iff c hc_mem).1 hc_tre).trans heq_c₀.symm)
  refine ⟨⟨?_, fun hJ ↦ ?_⟩, huniq_of_lt⟩
  · rintro ⟨c₀, hc₀, htre⟩
    have hc₀_pos : 0 < c₀ := by
      rcases lt_trichotomy c₀ 0 with hlt | rfl | hgt
      · exact absurd htre (hno_neg c₀ hlt)
      · exact absurd htre hno_zero
      · exact hgt
    have hrot : montgomeryPhaseRot a b c₀ = 4 * π := (hpos_iff c₀ ⟨hc₀_pos, hc₀.2⟩).1 htre
    obtain ⟨c₁, hc₁_gt, hc₁_lt⟩ := exists_between hc₀.2
    have hlt_rot : montgomeryPhaseRot a b c₁ < montgomeryPhaseRot a b c₀ :=
      hanti hc₀_pos (hc₀_pos.trans hc₁_gt) hc₁_gt
    have hge_J := two_pi_mul_geometricConstJ_le_montgomeryPhaseRot ha hb0 hb1
      (hc₀_pos.trans hc₁_gt) hc₁_lt
    have hpi : 0 < 2 * π := by positivity
    nlinarith
  · obtain ⟨c₀, ⟨hc₀, htre⟩, _⟩ := huniq_of_lt hJ
    exact ⟨c₀, ⟨by linarith [hc₀.1], hc₀.2⟩, htre⟩

/-- The unique energy parameter $c_0(a,b) \in (0, a)$ yielding a perfect TRE ($\varepsilon = 0$)
when $\mathcal{J}(a,b) < 2$. -/
noncomputable def perfectTreParam (a b : ℝ) : ℝ :=
  Classical.epsilon fun c ↦ c ∈ Ioo 0 a ∧ inTreCurve a b c 0

/-- Definitional expansion of `perfectTreParam`. -/
theorem perfectTreParam_def (a b : ℝ) :
    perfectTreParam a b = Classical.epsilon fun c ↦ c ∈ Ioo 0 a ∧ inTreCurve a b c 0 :=
  rfl

theorem perfectTreParam_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hJ : geometricConstJ a b < 2) :
    perfectTreParam a b ∈ Ioo 0 a := by
  obtain ⟨c₀, hc₀, _⟩ := (exists_perfect_tre_iff ha hb0 hb1).2 hJ
  rw [perfectTreParam_def]
  exact (Classical.epsilon_spec (p := fun c ↦ c ∈ Ioo 0 a ∧ inTreCurve a b c 0) ⟨c₀, hc₀⟩).1

theorem inTreCurve_perfectTreParam_zero {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hJ : geometricConstJ a b < 2) :
    inTreCurve a b (perfectTreParam a b) 0 := by
  obtain ⟨c₀, hc₀, _⟩ := (exists_perfect_tre_iff ha hb0 hb1).2 hJ
  rw [perfectTreParam_def]
  exact (Classical.epsilon_spec (p := fun c ↦ c ∈ Ioo 0 a ∧ inTreCurve a b c 0) ⟨c₀, hc₀⟩).2

/-- Existence and uniqueness of $(c, \varepsilon) \in \mathcal{C}_{a,b}$ for $c \in (0, a)$
whenever $4\pi \le \Delta\phi_{\mathrm{rot}}(a,b,c)$. -/
theorem exists_unique_inTreCurve_of_four_pi_le_rot {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_pos : 0 < c) (hc_lt : c < a) (hrot : 4 * π ≤ montgomeryPhaseRot a b c) :
    ∃! ε : ℝ, inTreCurve a b c ε := by
  have hcont_all := continuous_trigIntegrand_of_pos ha hb0 hc_pos
  have hprim : ContinuousOn (fun x ↦ ∫ ψ in (0 : ℝ)..x, trigIntegrand a b c ψ) (Icc 0 (π / 2)) :=
    continuousOn_primitive_Icc_of_intervalIntegrable Real.pi_div_two_pos.le
      (hcont_all.intervalIntegrable 0 (π / 2)) ⟨le_rfl, Real.pi_div_two_pos.le⟩
  have hcont : ContinuousOn (fun ε ↦ 2 * halfTreIntegral a b c ε) (Icc 0 (π / 2)) := by
    have heq : EqOn (fun ε ↦ 2 * halfTreIntegral a b c ε)
        ((fun x ↦ 2 * ∫ ψ in (0 : ℝ)..x, trigIntegrand a b c ψ) ∘ fun ε ↦ π / 2 - ε)
        (Icc 0 (π / 2)) := fun ε _ ↦ by
      dsimp only [Function.comp_apply]
      rw [halfTreIntegral_def]
    have hmaps : MapsTo (fun ε : ℝ ↦ π / 2 - ε) (Icc 0 (π / 2)) (Icc 0 (π / 2)) := fun ε hε ↦
      ⟨by linarith [hε.2], by linarith [hε.1]⟩
    exact ((continuousOn_const.mul hprim).comp (by fun_prop) hmaps).congr heq
  have hval0 : 2 * halfTreIntegral a b c 0 = montgomeryPhaseRot a b c / 2 := by
    rw [halfTreIntegral_def, montgomeryPhaseRot_def, sub_zero]
    ring
  have hval_hi : 2 * halfTreIntegral a b c (π / 2) = 0 := by
    rw [halfTreIntegral_def, sub_self, intervalIntegral.integral_same, mul_zero]
  have hmem2pi : 2 * π ∈ Icc ((fun ε ↦ 2 * halfTreIntegral a b c ε) (π / 2))
      ((fun ε ↦ 2 * halfTreIntegral a b c ε) 0) := by
    dsimp only
    rw [hval0, hval_hi]
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨ε₀, hε₀_icc, heq_ε₀⟩ := intermediate_value_Icc' Real.pi_div_two_pos.le hcont hmem2pi
  dsimp only at heq_ε₀
  have hε₀_lt : ε₀ < π / 2 := lt_of_le_of_ne hε₀_icc.2 (by rintro rfl; linarith [Real.pi_pos])
  have htre₀ : inTreCurve a b c ε₀ :=
    (inTreCurve_of_nonneg hc_pos.le).2 ⟨⟨hc_pos.le, hc_lt⟩, ⟨hε₀_icc.1, hε₀_lt⟩, heq_ε₀⟩
  exact ⟨ε₀, htre₀, fun ε hε ↦ treCurve_unique_of_mem_Icc ha hb0 hb1 hε htre₀⟩

theorem exists_unique_inTreCurve_of_lt_perfectTreParam {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hJ : geometricConstJ a b < 2) (hc_pos : 0 < c)
    (hc_lt : c < perfectTreParam a b) :
    ∃! ε : ℝ, inTreCurve a b c ε := by
  have hc0_mem := perfectTreParam_mem_Ioo ha hb0 hb1 hJ
  have hrot0 : montgomeryPhaseRot a b (perfectTreParam a b) = 4 * π := by
    have h := (inTreCurve_of_nonneg hc0_mem.1.le).1 (inTreCurve_perfectTreParam_zero ha hb0 hb1 hJ)
    rw [montgomeryPhaseRot_def]
    rw [halfTreIntegral_def, sub_zero] at h
    linarith [h.2.2]
  have hanti := strictAntiOn_montgomeryPhaseRot ha hb0 hb1
  have hrot_gt := hanti hc_pos hc0_mem.1 hc_lt
  exact exists_unique_inTreCurve_of_four_pi_le_rot ha hb0 hb1 hc_pos (hc_lt.trans hc0_mem.2)
    (by linarith)

/-! ### Lemma 1: $\mathcal{C}_{a,b}$ as the graph of $c \mapsto \varepsilon(c)$ -/

/-- **Lemma 1**: For $(a, b) \in (0, \infty) \times (0, 1)$:
1. For every $c \in (-b, a)$, at most one $\varepsilon \in [0, \pi]$ satisfies
   $(c, \varepsilon) \in \mathcal{C}_{a,b}$.
2. For every $c \in (-b, 0]$, there exists a unique $\varepsilon$ with
   $(c, \varepsilon) \in \mathcal{C}_{a,b}$.
3. For $c \in (0, a)$, there exists a unique $\varepsilon$ with
   $(c, \varepsilon) \in \mathcal{C}_{a,b}$ whenever $\mathcal{J}(a,b) < 2$ and
   $c < c_0(a,b)$, or whenever $\mathcal{J}(a,b) \ge 2$. -/
theorem treCurve_is_graph {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    (∀ c ∈ Ioo (-b) a, ∀ ε₁ ∈ Icc 0 π, ∀ ε₂ ∈ Icc 0 π,
      inTreCurve a b c ε₁ → inTreCurve a b c ε₂ → ε₁ = ε₂) ∧
    (∀ c ∈ Ioc (-b) 0, ∃! ε, inTreCurve a b c ε) ∧
    (geometricConstJ a b < 2 → ∀ c ∈ Ioo 0 (perfectTreParam a b), ∃! ε, inTreCurve a b c ε) ∧
    (2 ≤ geometricConstJ a b → ∀ c ∈ Ioo 0 a, ∃! ε, inTreCurve a b c ε) := by
  refine ⟨fun c _ ε₁ _ ε₂ _ h1 h2 ↦ treCurve_unique_of_mem_Icc ha hb0 hb1 h1 h2,
    fun c hc ↦ ?_,
    fun hJ c hc ↦ exists_unique_inTreCurve_of_lt_perfectTreParam ha hb0 hb1 hJ hc.1 hc.2,
    fun hJ c hc ↦ ?_⟩
  · rcases lt_or_eq_of_le hc.2 with hlt | rfl
    · exact exists_unique_inTreCurve_of_mem_Ioo_neg ha hb0 hb1 hc.1 hlt
    · exact ⟨separatrixTreDefect a b, inTreCurve_zero_separatrixTreDefect ha hb0 hb1,
        fun ε hε ↦ treCurve_unique_of_mem_Icc ha hb0 hb1 hε
          (inTreCurve_zero_separatrixTreDefect ha hb0 hb1)⟩
  · have hge := two_pi_mul_geometricConstJ_le_montgomeryPhaseRot ha hb0 hb1 hc.1 hc.2
    have hpi : 0 < 2 * π := by positivity
    exact exists_unique_inTreCurve_of_four_pi_le_rot ha hb0 hb1 hc.1 hc.2 (by nlinarith)

/-- The twist defect function $\varepsilon(c)$ representing $\mathcal{C}_{a,b}$ as a graph
$c \mapsto \varepsilon(c)$. -/
noncomputable def treDefect (a b c : ℝ) : ℝ :=
  Classical.epsilon fun ε ↦ ε ∈ Icc 0 π ∧ inTreCurve a b c ε

/-- Definitional expansion of `treDefect`. -/
theorem treDefect_def (a b c : ℝ) :
    treDefect a b c = Classical.epsilon fun ε ↦ ε ∈ Icc 0 π ∧ inTreCurve a b c ε :=
  rfl

/-- Graph characterization: whenever $(c, \varepsilon_0) \in \mathcal{C}_{a,b}$ exists,
$(c, \varepsilon) \in \mathcal{C}_{a,b}$ holds if and only if $\varepsilon = \varepsilon(c)$. -/
theorem inTreCurve_iff_eq_treDefect {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hex : ∃ ε₀, inTreCurve a b c ε₀) :
    inTreCurve a b c ε ↔ ε = treDefect a b c := by
  obtain ⟨ε₀, hε₀⟩ := hex
  have hex' : ∃ ε', ε' ∈ Icc 0 π ∧ inTreCurve a b c ε' :=
    ⟨ε₀, inTreCurve_mem_Icc hb0 hε₀, hε₀⟩
  have hspec :=
    (Classical.epsilon_spec (p := fun ε' ↦ ε' ∈ Icc 0 π ∧ inTreCurve a b c ε') hex').2
  rw [← treDefect_def] at hspec
  exact ⟨fun h ↦ treCurve_unique_of_mem_Icc ha hb0 hb1 h hspec, fun h ↦ h ▸ hspec⟩

/-- On $(-b, 0]$, $(c, \varepsilon) \in \mathcal{C}_{a,b}$ if and only if
$\varepsilon = \varepsilon(c)$. -/
theorem inTreCurve_iff_eq_treDefect_of_mem_Ioc {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc : c ∈ Ioc (-b) 0) :
    inTreCurve a b c ε ↔ ε = treDefect a b c := by
  obtain ⟨ε₀, hε₀, _⟩ := (treCurve_is_graph ha hb0 hb1).2.1 c hc
  exact inTreCurve_iff_eq_treDefect ha hb0 hb1 ⟨ε₀, hε₀⟩

end Papers.arxiv_2302_01758
