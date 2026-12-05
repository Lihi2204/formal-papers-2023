module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.EnhancedRelaxation
public import Papers.arxiv_2305_09934.DiscretePhaseHull
import Mathlib.Analysis.Matrix.Order

/-!
# Phase-Quantized Radar Waveform Design and Enhanced Semidefinite Relaxations

This module formalizes the phase-quantized radar waveform design problem with peak-to-average
power ratio bound $\gamma$ and $M$-ary uniform discrete phase alphabet $\mathcal{A}^M$, together
with its simplified enhanced semidefinite relaxation (omitting redundant McCormick inequalities
when $M \ge 3$), its classical semidefinite relaxation, unconditional upper boundedness, supremum
relaxation chain, direct equivalence with the generic `(ECSDP)` formulation, and a concrete
non-degenerate 3-element waveform witness at $\gamma = 6 / 5$ and $M = 3$.

## Main declarations

- **Radar waveform problem `(23)`**:
  `Papers.arxiv_2305_09934.IsRadarWaveformFeasible`,
  `Papers.arxiv_2305_09934.isRadarWaveformFeasible_def`,
  `Papers.arxiv_2305_09934.isRadarWaveformFeasible_iff`,
  `Papers.arxiv_2305_09934.radarWaveformFeasibleSet`,
  `Papers.arxiv_2305_09934.radarWaveformFeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_radarWaveformFeasibleSet_iff`,
  `Papers.arxiv_2305_09934.radarWaveformObjValues`,
  `Papers.arxiv_2305_09934.radarWaveformObjValues_def`,
  `Papers.arxiv_2305_09934.mem_radarWaveformObjValues_iff`.
- **Enhanced and classical semidefinite relaxations `(24)`**:
  `Papers.arxiv_2305_09934.IsRadarECSDPFeasible`,
  `Papers.arxiv_2305_09934.isRadarECSDPFeasible_def`,
  `Papers.arxiv_2305_09934.isRadarECSDPFeasible_iff`,
  `Papers.arxiv_2305_09934.radarECSDPFeasibleSet`,
  `Papers.arxiv_2305_09934.radarECSDPFeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_radarECSDPFeasibleSet_iff`,
  `Papers.arxiv_2305_09934.radarECSDPObjValues`,
  `Papers.arxiv_2305_09934.radarECSDPObjValues_def`,
  `Papers.arxiv_2305_09934.mem_radarECSDPObjValues_iff`,
  `Papers.arxiv_2305_09934.IsRadarCSDPFeasible`,
  `Papers.arxiv_2305_09934.isRadarCSDPFeasible_def`,
  `Papers.arxiv_2305_09934.isRadarCSDPFeasible_iff`,
  `Papers.arxiv_2305_09934.radarCSDPFeasibleSet`,
  `Papers.arxiv_2305_09934.radarCSDPFeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_radarCSDPFeasibleSet_iff`,
  `Papers.arxiv_2305_09934.radarCSDPObjValues`,
  `Papers.arxiv_2305_09934.radarCSDPObjValues_def`,
  `Papers.arxiv_2305_09934.mem_radarCSDPObjValues_iff`.
- **Relaxation hierarchy, McCormick redundancy, and `(ECSDP)` bridge**:
  `Papers.arxiv_2305_09934.isRadarECSDPFeasible_of_isRadarWaveformFeasible`,
  `Papers.arxiv_2305_09934.isRadarCSDPFeasible_of_isRadarECSDPFeasible`,
  `Papers.arxiv_2305_09934.radarWaveformObjValues_subset_radarECSDPObjValues`,
  `Papers.arxiv_2305_09934.radarECSDPObjValues_subset_radarCSDPObjValues`,
  `Papers.arxiv_2305_09934.bddAbove_radarCSDPObjValues`,
  `Papers.arxiv_2305_09934.sSup_radar_relaxation_chain`,
  `Papers.arxiv_2305_09934.isRadarECSDPFeasible_iff_with_mccormick`,
  `Papers.arxiv_2305_09934.exists_isRadarECSDPFeasible_iff_exists_isECSDPFeasible`,
  `Papers.arxiv_2305_09934.radarECSDPObjValues_eq_ecsdpObjValues`.
- **Concrete 3-element benchmark witness**:
  `Papers.arxiv_2305_09934.radarBenchmarkWaveform`,
  `Papers.arxiv_2305_09934.isRadarWaveformFeasible_radarBenchmarkWaveform`,
  `Papers.arxiv_2305_09934.radarWaveformObjValues_three_nonempty`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- Section 5.1, Eq. `\label{radar}` (lines 710–721): `IsRadarWaveformFeasible`,
  `radarWaveformFeasibleSet`, `radarWaveformObjValues`.
- Section 5.1, Eq. `\label{ECSDPradar}` and Case 1 simplification (lines 722–733, 738):
  `IsRadarECSDPFeasible`, `radarECSDPFeasibleSet`, `radarECSDPObjValues`, `IsRadarCSDPFeasible`,
  `radarCSDPFeasibleSet`, `radarCSDPObjValues`, `isRadarECSDPFeasible_of_isRadarWaveformFeasible`,
  `isRadarCSDPFeasible_of_isRadarECSDPFeasible`,
  `radarWaveformObjValues_subset_radarECSDPObjValues`,
  `radarECSDPObjValues_subset_radarCSDPObjValues`, `bddAbove_radarCSDPObjValues`,
  `sSup_radar_relaxation_chain`, `isRadarECSDPFeasible_iff_with_mccormick`,
  `exists_isRadarECSDPFeasible_iff_exists_isECSDPFeasible`, `radarECSDPObjValues_eq_ecsdpObjValues`,
  `radarBenchmarkWaveform`, `isRadarWaveformFeasible_radarBenchmarkWaveform`,
  `radarWaveformObjValues_three_nonempty`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Private polar, phase-hull, and trace helpers -/

section Helpers

private lemma norm_ofReal_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma vecMulVec_apply_mem_convexHull_gSet_uniformPhaseSet {n M : ℕ} (hM : 0 < M)
    {x : Fin n → ℂ} (hx : ∀ i : Fin n, phaseMem (x i) (uniformPhaseSet M)) (i j : Fin n) :
    (Matrix.vecMulVec x (star x)) i j ∈ convexHull ℝ (gSet (uniformPhaseSet M)
      ((Matrix.vecMulVec (fun a ↦ ‖x a‖) (fun a ↦ ‖x a‖)) i j)) := by
  have hne : (uniformPhaseSet M).Nonempty := uniformPhaseSet_nonempty hM
  obtain ⟨θ, hθ, hz_eq⟩ := (phaseMem_iff_exists_polar hne).mp
    (phaseMem_mul_star_uniformPhaseSet hM (hx i) (hx j))
  have hr : 0 ≤ ‖x i‖ * ‖x j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnorm : ‖x i * star (x j)‖ = ‖x i‖ * ‖x j‖ := by rw [norm_mul, norm_star]
  refine subset_convexHull ℝ _ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  rw [gSet_eq_polar hne hr]
  exact ⟨θ, hθ, by rwa [← hnorm]⟩

private lemma nonneg_of_mem_convexHull_gSet {A : Set ℝ} {r : ℝ} {z : ℂ}
    (hz : z ∈ convexHull ℝ (gSet A r)) : 0 ≤ r := by
  by_contra hr_neg
  push Not at hr_neg
  have hempty : gSet A r = ∅ := by
    ext w
    simp only [gSet_def, hr_neg.ne, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hnorm _; linarith [norm_nonneg w]
  rw [hempty, convexHull_empty] at hz
  exact hz

private lemma polar_mem_uniformPhaseSet {M : ℕ} (k : ℕ) (hk : k < M) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : θ = (k : ℝ) / (M : ℝ) * (2 * Real.pi)) :
    phaseMem ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (uniformPhaseSet M) := by
  rw [phaseMem_iff_exists_polar (uniformPhaseSet_nonempty (Nat.zero_lt_of_lt hk))]
  have hmem : θ ∈ uniformPhaseSet M := by rw [uniformPhaseSet_def]; exact ⟨k, hk, hθ⟩
  exact ⟨θ, hmem, by rw [norm_ofReal_mul_exp hr]⟩

private lemma frobInner_one {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    frobInner 1 X = X.trace.re := by
  rw [frobInner_def, Matrix.conjTranspose_one, one_mul]

private lemma frobInner_neg_one {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    frobInner (-1) X = -X.trace.re := by
  rw [frobInner_def, Matrix.conjTranspose_neg, Matrix.conjTranspose_one, neg_mul, one_mul,
    Matrix.trace_neg, Complex.neg_re]

end Helpers

/-! ### Phase-quantized radar waveform design and relaxations -/

section RadarWaveform

/-- Feasibility predicate for the `n`-element phase-quantized radar waveform design problem with
total energy `n`, per-element peak-to-average power bound `γ`, and `M`-ary uniform discrete phase
constraints. -/
def IsRadarWaveformFeasible {n : ℕ} (γ : ℝ) (M : ℕ) (x : Fin n → ℂ) : Prop :=
  (∑ i : Fin n, ‖x i‖ ^ 2 = (n : ℝ)) ∧ (∀ i : Fin n, ‖x i‖ ^ 2 ≤ γ) ∧
    (∀ i : Fin n, phaseMem (x i) (uniformPhaseSet M))

/-- Definitional equality for `Papers.arxiv_2305_09934.IsRadarWaveformFeasible`. -/
lemma isRadarWaveformFeasible_def {n : ℕ} (γ : ℝ) (M : ℕ) (x : Fin n → ℂ) :
    IsRadarWaveformFeasible γ M x = ((∑ i : Fin n, ‖x i‖ ^ 2 = (n : ℝ)) ∧
      (∀ i : Fin n, ‖x i‖ ^ 2 ≤ γ) ∧ (∀ i : Fin n, phaseMem (x i) (uniformPhaseSet M))) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsRadarWaveformFeasible`. -/
@[simp, grind =]
lemma isRadarWaveformFeasible_iff {n : ℕ} {γ : ℝ} {M : ℕ} {x : Fin n → ℂ} :
    IsRadarWaveformFeasible γ M x ↔ (∑ i : Fin n, ‖x i‖ ^ 2 = (n : ℝ)) ∧
      (∀ i : Fin n, ‖x i‖ ^ 2 ≤ γ) ∧ (∀ i : Fin n, phaseMem (x i) (uniformPhaseSet M)) := by rfl

/-- Feasible set of the phase-quantized radar waveform design problem. -/
def radarWaveformFeasibleSet {n : ℕ} (γ : ℝ) (M : ℕ) : Set (Fin n → ℂ) :=
  {x | IsRadarWaveformFeasible γ M x}

/-- Definitional equality for `Papers.arxiv_2305_09934.radarWaveformFeasibleSet`. -/
lemma radarWaveformFeasibleSet_def {n : ℕ} (γ : ℝ) (M : ℕ) :
    radarWaveformFeasibleSet (n := n) γ M = {x | IsRadarWaveformFeasible γ M x} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.radarWaveformFeasibleSet`. -/
@[simp, grind =]
lemma mem_radarWaveformFeasibleSet_iff {n : ℕ} {γ : ℝ} {M : ℕ} {x : Fin n → ℂ} :
    x ∈ radarWaveformFeasibleSet γ M ↔ IsRadarWaveformFeasible γ M x := by rfl

/-- Set of quadratic objective values `quadForm Q x` achieved on `radarWaveformFeasibleSet γ M`. -/
noncomputable def radarWaveformObjValues {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (γ : ℝ) (M : ℕ) : Set ℝ := quadForm Q '' radarWaveformFeasibleSet γ M

/-- Definitional equality for `Papers.arxiv_2305_09934.radarWaveformObjValues`. -/
lemma radarWaveformObjValues_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) (M : ℕ) :
    radarWaveformObjValues Q γ M = quadForm Q '' radarWaveformFeasibleSet γ M := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.radarWaveformObjValues`. -/
@[simp, grind =]
lemma mem_radarWaveformObjValues_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ} {M : ℕ} {v : ℝ} : v ∈ radarWaveformObjValues Q γ M ↔
      ∃ x ∈ radarWaveformFeasibleSet γ M, quadForm Q x = v := by rfl

/-- Feasibility predicate for the simplified enhanced semidefinite relaxation of the
phase-quantized radar waveform design problem on index-pair set `E`. -/
def IsRadarECSDPFeasible {n : ℕ} (γ : ℝ) (M : ℕ) (E : Set (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (X.trace.re = (n : ℝ)) ∧ (∀ i : Fin n, (X i i).re = R i i ∧ R i i ≤ γ) ∧
    (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (uniformPhaseSet M) (R p.1 p.2))) ∧
    X.PosSemidef ∧ R.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsRadarECSDPFeasible`. -/
lemma isRadarECSDPFeasible_def {n : ℕ} (γ : ℝ) (M : ℕ) (E : Set (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsRadarECSDPFeasible γ M E X R = ((X.trace.re = (n : ℝ)) ∧
      (∀ i : Fin n, (X i i).re = R i i ∧ R i i ≤ γ) ∧
      (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (uniformPhaseSet M) (R p.1 p.2))) ∧
      X.PosSemidef ∧ R.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsRadarECSDPFeasible`. -/
@[simp, grind =]
lemma isRadarECSDPFeasible_iff {n : ℕ} {γ : ℝ} {M : ℕ} {E : Set (Fin n × Fin n)}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsRadarECSDPFeasible γ M E X R ↔ (X.trace.re = (n : ℝ)) ∧
      (∀ i : Fin n, (X i i).re = R i i ∧ R i i ≤ γ) ∧
      (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (uniformPhaseSet M) (R p.1 p.2))) ∧
      X.PosSemidef ∧ R.PosSemidef := by rfl

/-- Feasible set of matrix pairs `(X, R)` for the radar enhanced semidefinite relaxation. -/
def radarECSDPFeasibleSet {n : ℕ} (γ : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) :
    Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ) :=
  {XR | IsRadarECSDPFeasible γ M E XR.1 XR.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.radarECSDPFeasibleSet`. -/
lemma radarECSDPFeasibleSet_def {n : ℕ} (γ : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) :
    radarECSDPFeasibleSet γ M E = {XR | IsRadarECSDPFeasible γ M E XR.1 XR.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.radarECSDPFeasibleSet`. -/
@[simp, grind =]
lemma mem_radarECSDPFeasibleSet_iff {n : ℕ} {γ : ℝ} {M : ℕ}
    {E : Set (Fin n × Fin n)} {XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ} :
    XR ∈ radarECSDPFeasibleSet γ M E ↔ IsRadarECSDPFeasible γ M E XR.1 XR.2 := by rfl

/-- Set of Frobenius objective values `frobInner Q X` achieved on `radarECSDPFeasibleSet γ M E`. -/
noncomputable def radarECSDPObjValues {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (γ : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) : Set ℝ :=
  (fun XR ↦ frobInner Q XR.1) '' radarECSDPFeasibleSet γ M E

/-- Definitional equality for `Papers.arxiv_2305_09934.radarECSDPObjValues`. -/
lemma radarECSDPObjValues_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (γ : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) : radarECSDPObjValues Q γ M E =
      (fun XR ↦ frobInner Q XR.1) '' radarECSDPFeasibleSet γ M E := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.radarECSDPObjValues`. -/
@[simp, grind =]
lemma mem_radarECSDPObjValues_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ} {M : ℕ} {E : Set (Fin n × Fin n)} {v : ℝ} : v ∈ radarECSDPObjValues Q γ M E ↔
      ∃ XR ∈ radarECSDPFeasibleSet γ M E, frobInner Q XR.1 = v := by rfl

/-- Feasibility predicate for the classical semidefinite relaxation of the radar waveform design
problem obtained by dropping the discrete phase-hull constraints. -/
def IsRadarCSDPFeasible {n : ℕ} (γ : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (X.trace.re = (n : ℝ)) ∧ (∀ i : Fin n, (X i i).re ≤ γ) ∧ X.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsRadarCSDPFeasible`. -/
lemma isRadarCSDPFeasible_def {n : ℕ} (γ : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    IsRadarCSDPFeasible γ X =
      ((X.trace.re = (n : ℝ)) ∧ (∀ i : Fin n, (X i i).re ≤ γ) ∧ X.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsRadarCSDPFeasible`. -/
@[simp, grind =]
lemma isRadarCSDPFeasible_iff {n : ℕ} {γ : ℝ} {X : Matrix (Fin n) (Fin n) ℂ} :
    IsRadarCSDPFeasible γ X ↔
      (X.trace.re = (n : ℝ)) ∧ (∀ i : Fin n, (X i i).re ≤ γ) ∧ X.PosSemidef := by rfl

/-- Feasible set of the classical semidefinite relaxation for radar waveform design. -/
def radarCSDPFeasibleSet {n : ℕ} (γ : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | IsRadarCSDPFeasible γ X}

/-- Definitional equality for `Papers.arxiv_2305_09934.radarCSDPFeasibleSet`. -/
lemma radarCSDPFeasibleSet_def {n : ℕ} (γ : ℝ) :
    radarCSDPFeasibleSet (n := n) γ = {X | IsRadarCSDPFeasible γ X} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.radarCSDPFeasibleSet`. -/
@[simp, grind =]
lemma mem_radarCSDPFeasibleSet_iff {n : ℕ} {γ : ℝ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ radarCSDPFeasibleSet γ ↔ IsRadarCSDPFeasible γ X := by rfl

/-- Set of Frobenius objective values `frobInner Q X` achieved on `radarCSDPFeasibleSet γ`. -/
noncomputable def radarCSDPObjValues {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) : Set ℝ :=
  frobInner Q '' radarCSDPFeasibleSet γ

/-- Definitional equality for `Papers.arxiv_2305_09934.radarCSDPObjValues`. -/
lemma radarCSDPObjValues_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) :
    radarCSDPObjValues Q γ = frobInner Q '' radarCSDPFeasibleSet γ := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.radarCSDPObjValues`. -/
@[simp, grind =]
lemma mem_radarCSDPObjValues_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ} {v : ℝ} :
    v ∈ radarCSDPObjValues Q γ ↔ ∃ X ∈ radarCSDPFeasibleSet γ, frobInner Q X = v := by rfl

/-! ### Relaxation hierarchy, McCormick redundancy, and `(ECSDP)` bridge -/

/-- For `0 < M`, lifting any feasible radar waveform `x` to the rank-one outer products
`X = x xᴴ` and `R = r rᵀ` with `r i = ‖x i‖` produces a feasible solution of the radar enhanced
semidefinite relaxation on every index-pair set `E`. -/
theorem isRadarECSDPFeasible_of_isRadarWaveformFeasible {n : ℕ} {γ : ℝ} {M : ℕ}
    (hM : 0 < M) (E : Set (Fin n × Fin n)) {x : Fin n → ℂ}
    (hx : IsRadarWaveformFeasible γ M x) :
    IsRadarECSDPFeasible γ M E
      (Matrix.vecMulVec x (star x)) (Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)) := by
  rw [isRadarWaveformFeasible_iff] at hx
  rcases hx with ⟨hsum, hpeak, hphase⟩
  rw [isRadarECSDPFeasible_iff]
  refine ⟨by rw [re_trace_vecMulVec_star, hsum], fun i ↦ ?_,
    fun p _ ↦ vecMulVec_apply_mem_convexHull_gSet_uniformPhaseSet hM hphase p.1 p.2,
    posSemidef_vecMulVec_star x, posSemidef_vecMulVec_self_real _⟩
  rw [re_vecMulVec_star_diag, Matrix.vecMulVec_apply, ← sq]
  exact ⟨rfl, hpeak i⟩

/-- Projecting any feasible pair `(X, R)` of the radar enhanced semidefinite relaxation onto `X`
yields a feasible solution of the classical radar semidefinite relaxation. -/
theorem isRadarCSDPFeasible_of_isRadarECSDPFeasible {n : ℕ} {γ : ℝ} {M : ℕ}
    {E : Set (Fin n × Fin n)} {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (h : IsRadarECSDPFeasible γ M E X R) :
    IsRadarCSDPFeasible γ X := by
  rw [isRadarECSDPFeasible_iff] at h
  rcases h with ⟨htr, hdiag, _, hX, _⟩
  rw [isRadarCSDPFeasible_iff]
  exact ⟨htr, fun i ↦ (hdiag i).1.trans_le (hdiag i).2, hX⟩

/-- When `Q` is Hermitian and `0 < M`, the objective values of the radar waveform design problem
are contained in those of its enhanced semidefinite relaxation. -/
theorem radarWaveformObjValues_subset_radarECSDPObjValues {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) (γ : ℝ) {M : ℕ} (hM : 0 < M)
    (E : Set (Fin n × Fin n)) :
    radarWaveformObjValues Q γ M ⊆ radarECSDPObjValues Q γ M E := by
  rintro v ⟨x, hx, rfl⟩
  rw [mem_radarECSDPObjValues_iff]
  exact ⟨(Matrix.vecMulVec x (star x), Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)),
    isRadarECSDPFeasible_of_isRadarWaveformFeasible hM E hx, frobInner_vecMulVec_star hQ x⟩

/-- The objective values of the radar enhanced semidefinite relaxation are contained in those of
the classical radar semidefinite relaxation. -/
theorem radarECSDPObjValues_subset_radarCSDPObjValues {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) :
    radarECSDPObjValues Q γ M E ⊆ radarCSDPObjValues Q γ := by
  rintro v ⟨⟨X, R⟩, hXR, rfl⟩
  exact ⟨X, isRadarCSDPFeasible_of_isRadarECSDPFeasible hXR, rfl⟩

/-- Unconditional upper boundedness of `radarCSDPObjValues Q γ` for every complex matrix `Q` and
peak-to-average bound `γ`, via the `2 × 2` positive-semidefinite principal minor bound on `X`. -/
theorem bddAbove_radarCSDPObjValues {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) :
    BddAbove (radarCSDPObjValues Q γ) := by
  refine ⟨(∑ i : Fin n, ∑ j : Fin n, ‖Qᴴ i j‖) * max 0 γ, ?_⟩
  rintro v ⟨X, hX, rfl⟩
  rw [mem_radarCSDPFeasibleSet_iff, isRadarCSDPFeasible_iff] at hX
  exact frobInner_le_of_posSemidef_of_re_diag_le Q hX.2.2 hX.2.1

/-- Supremum relaxation chain for phase-quantized radar waveform design: when `Q` is Hermitian,
`0 < M`, and the radar waveform problem is feasible, the optimal value of the waveform design
problem is bounded above by the enhanced semidefinite relaxation, which is in turn bounded above
by the classical semidefinite relaxation. -/
theorem sSup_radar_relaxation_chain {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) {γ : ℝ} {M : ℕ} (hM : 0 < M) (E : Set (Fin n × Fin n))
    (hne : (radarWaveformObjValues Q γ M).Nonempty) :
    sSup (radarWaveformObjValues Q γ M) ≤ sSup (radarECSDPObjValues Q γ M E) ∧
      sSup (radarECSDPObjValues Q γ M E) ≤ sSup (radarCSDPObjValues Q γ) := by
  have hsub₁ := radarWaveformObjValues_subset_radarECSDPObjValues hQ γ hM E
  have hsub₂ := radarECSDPObjValues_subset_radarCSDPObjValues Q γ M E
  have hbdd_csdp := bddAbove_radarCSDPObjValues Q γ
  exact ⟨csSup_le_csSup (hbdd_csdp.mono hsub₂) hne hsub₁,
    csSup_le_csSup hbdd_csdp (hne.mono hsub₁) hsub₂⟩

/-- For `3 ≤ M` and `0 ≤ γ`, adjoining the lower and upper McCormick linear inequalities on
`[0, √γ]` for all `p ∈ E` leaves the feasible `X`-projection of the radar enhanced semidefinite
relaxation unchanged. -/
theorem isRadarECSDPFeasible_iff_with_mccormick {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {M : ℕ}
    (hM : 3 ≤ M) (E : Set (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℂ) :
    (∃ R : Matrix (Fin n) (Fin n) ℝ, IsRadarECSDPFeasible γ M E X R) ↔
      ∃ R : Matrix (Fin n) (Fin n) ℝ, IsRadarECSDPFeasible γ M E X R ∧
        ∀ p ∈ E,
          mccormickLowerIneq 0 (Real.sqrt γ) 0 (Real.sqrt γ) (R p.1 p.1) (R p.2 p.2) (R p.1 p.2) ∧
          mccormickUpperIneq 0 (Real.sqrt γ) 0 (Real.sqrt γ)
            (R p.1 p.1) (R p.2 p.2) (R p.1 p.2) := by
  constructor
  · rintro ⟨R, hXR⟩
    rw [isRadarECSDPFeasible_iff] at hXR
    rcases hXR with ⟨htr, hdiag, hg, hX, hR⟩
    have hl : ∀ _ : Fin n, 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ Real.sqrt γ :=
      fun _ ↦ ⟨le_rfl, Real.sqrt_nonneg γ⟩
    have hdiag' : ∀ i : Fin n,
        (0 : ℝ) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (Real.sqrt γ) ^ 2 := fun i ↦ by
      rw [zero_pow two_ne_zero, Real.sq_sqrt hγ]
      exact ⟨(re_diag_nonneg_of_posSemidef hX i).trans_eq (hdiag i).1, (hdiag i).1.symm,
        (hdiag i).1.trans_le (hdiag i).2⟩
    obtain ⟨hdiag_out, _, hle_out, _, hmc_out, hpsd_out⟩ :=
      diagSqrtOuter_properties hl hdiag' hX hR
    refine ⟨diagSqrtOuter X, ?_, fun p _ ↦ hmc_out p.1 p.2⟩
    rw [isRadarECSDPFeasible_iff]
    refine ⟨htr, fun i ↦ ⟨(hdiag_out i).2.1.symm, ?_⟩, fun p hp ↦ ?_, hX, hpsd_out⟩
    · exact (hdiag_out i).2.1.trans_le ((hdiag_out i).2.2.trans_eq (Real.sq_sqrt hγ))
    · exact convexHull_gSet_mono (fun _ hs ↦ zero_mem_convexHull_gSet_uniformPhaseSet hM hs)
        (nonneg_of_mem_convexHull_gSet (hg p hp)) (hle_out p.1 p.2) (hg p hp)
  · rintro ⟨R, hXR, _⟩
    exact ⟨R, hXR⟩

/-- Formal Case 1 equivalence connecting the simplified radar enhanced semidefinite relaxation
`(24)` (`IsRadarECSDPFeasible`) directly to the generic `(ECSDP)` formulation (`IsECSDPFeasible`)
with trace-equality constraints `![1, -1]` and `![(n : ℝ), -(n : ℝ)]`, modulus bounds `[0, √γ]`,
and uniform `M`-ary phase alphabet `uniformPhaseSet M` for `0 ≤ γ` and `3 ≤ M`. -/
theorem exists_isRadarECSDPFeasible_iff_exists_isECSDPFeasible {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {M : ℕ} (hM : 3 ≤ M) (E : Set (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℂ) :
    (∃ R : Matrix (Fin n) (Fin n) ℝ, IsRadarECSDPFeasible γ M E X R) ↔
      ∃ R : Matrix (Fin n) (Fin n) ℝ,
        IsECSDPFeasible ![1, -1] ![(n : ℝ), -(n : ℝ)] (fun _ ↦ 0) (fun _ ↦ Real.sqrt γ) E
          (fun _ _ ↦ uniformPhaseSet M) X R := by
  rw [isRadarECSDPFeasible_iff_with_mccormick hγ hM E X]
  refine exists_congr fun R ↦ ?_
  rw [isRadarECSDPFeasible_iff, isECSDPFeasible_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, frobInner_one, frobInner_neg_one,
    zero_pow two_ne_zero, Real.sq_sqrt hγ]
  constructor
  · rintro ⟨⟨htr, hdiag, hg, hX, hR⟩, hmc⟩
    refine ⟨⟨by linarith, by linarith⟩, fun i ↦ ?_, hg, hmc, hX, hR⟩
    exact ⟨(re_diag_nonneg_of_posSemidef hX i).trans_eq (hdiag i).1, (hdiag i).1.symm,
      (hdiag i).1.trans_le (hdiag i).2⟩
  · rintro ⟨⟨htr1, htr2⟩, hdiag, hg, hmc, hX, hR⟩
    refine ⟨⟨by linarith, fun i ↦ ?_, hg, hX, hR⟩, hmc⟩
    exact ⟨(hdiag i).2.1.symm, (hdiag i).2.1.trans_le (hdiag i).2.2⟩

/-- For `0 ≤ γ` and `3 ≤ M`, the objective-value set `radarECSDPObjValues Q γ M E` coincides with
the generic `(ECSDP)` objective-value set `ecsdpObjValues` on the trace-equality encoding
`![1, -1]`, `![(n : ℝ), -(n : ℝ)]`, modulus interval `[0, √γ]`, and `uniformPhaseSet M`. -/
theorem radarECSDPObjValues_eq_ecsdpObjValues {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    {γ : ℝ} (hγ : 0 ≤ γ) {M : ℕ} (hM : 3 ≤ M) (E : Set (Fin n × Fin n)) :
    radarECSDPObjValues Q γ M E =
      ecsdpObjValues Q ![1, -1] ![(n : ℝ), -(n : ℝ)] (fun _ ↦ 0) (fun _ ↦ Real.sqrt γ) E
        (fun _ _ ↦ uniformPhaseSet M) := by
  rw [radarECSDPObjValues_def, radarECSDPFeasibleSet_def, ecsdpObjValues_def, ecsdpFeasibleSet_def]
  exact image_frobInner_fst_eq Q (exists_isRadarECSDPFeasible_iff_exists_isECSDPFeasible hγ hM E)

/-! ### Concrete 3-element benchmark witness -/

/-- Concrete 3-element radar waveform witness for `M = 3` and peak-to-average bound `γ = 6 / 5`
with non-uniform squared moduli `11 / 10, 9 / 10, 1` and all three ternary phases
`0, 2π / 3, 4π / 3`. -/
noncomputable def radarBenchmarkWaveform : Fin 3 → ℂ :=
  ![((Real.sqrt (11 / 10) : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I),
    ((Real.sqrt (9 / 10) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I),
    ((1 : ℝ) : ℂ) * Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)]

/-- Feasibility and non-degeneracy of `radarBenchmarkWaveform` at `γ = 6 / 5` and `M = 3`,
including strictly non-real complex phase and strict interiority above unit modulus. -/
theorem isRadarWaveformFeasible_radarBenchmarkWaveform :
    IsRadarWaveformFeasible (6 / 5) 3 radarBenchmarkWaveform ∧
      1 < ‖radarBenchmarkWaveform 0‖ ^ 2 ∧ (radarBenchmarkWaveform 1).im ≠ 0 := by
  have hnorm0 : ‖radarBenchmarkWaveform 0‖ ^ 2 = 11 / 10 := by
    change ‖((Real.sqrt (11 / 10) : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = _
    rw [norm_ofReal_mul_exp (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hnorm1 : ‖radarBenchmarkWaveform 1‖ ^ 2 = 9 / 10 := by
    change ‖((Real.sqrt (9 / 10) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = _
    rw [norm_ofReal_mul_exp (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hnorm2 : ‖radarBenchmarkWaveform 2‖ ^ 2 = 1 := by
    change ‖((1 : ℝ) : ℂ) * Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1
    rw [norm_ofReal_mul_exp zero_le_one, one_pow]
  refine ⟨?_, by linarith, ?_⟩
  · rw [isRadarWaveformFeasible_iff]
    refine ⟨by rw [Fin.sum_univ_three, hnorm0, hnorm1, hnorm2]; norm_num, ?_, ?_⟩
    · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact polar_mem_uniformPhaseSet 0 (by norm_num) (Real.sqrt_nonneg _) (by ring)
      · exact polar_mem_uniformPhaseSet 1 (by norm_num) (Real.sqrt_nonneg _) (by ring)
      · exact polar_mem_uniformPhaseSet 2 (by norm_num) zero_le_one (by ring)
  · change (((Real.sqrt (9 / 10) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)).im ≠ 0
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero]
    exact (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))).ne'

/-- For every `3 × 3` matrix `Q`, the radar waveform objective value set at `γ = 6 / 5` and `M = 3`
is nonempty, witnessed by `radarBenchmarkWaveform`. -/
theorem radarWaveformObjValues_three_nonempty (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    (radarWaveformObjValues Q (6 / 5) 3).Nonempty :=
  ⟨quadForm Q radarBenchmarkWaveform, radarBenchmarkWaveform,
    isRadarWaveformFeasible_radarBenchmarkWaveform.1, rfl⟩

end RadarWaveform

end Papers.arxiv_2305_09934
