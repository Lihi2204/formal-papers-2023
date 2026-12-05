module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Song Bo, Bernard T. Agyeman, Xunyuan Yin,
and Jinfeng Liu, "Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness", arXiv:2305.15602 (v1),
https://arxiv.org/abs/2305.15602. Original paper copyright (c) 2023 Song Bo, Bernard T. Agyeman,
Xunyuan Yin, and Jinfeng Liu, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_15602.Defs
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Tactic.Linarith

/-!
# MILP Safety Filter and Big-$M$ Reformulation (`arXiv:2305.15602v1`, Section 4)

Formalization of Section 4 (`Main_v4.tex`, Eqs. (14)–(21) and line 351) of Bo, Agyeman, Yin, and
Liu, *"Control invariant set enhanced safe reinforcement learning: improved sampling efficiency,
guaranteed stability and robustness"* (`arXiv:2305.15602v1`), proved under standard Lean axioms:

1. **Worst-disturbance chance maximization (`\label{eqn:opt_concept}`, Eq. (14))**:
   `worstCaseViolationProb`, Dirac-measure supremum bridge `worstCaseViolationProb_eq_dirac_sSup`,
   exact $0/1$ characterizations, and zero-violation measure transfer.
2. **Polytopic max-violation program (`\label{eqn:opt_max}`, Eq. (15))**: `polytopeResidual`,
   `polytopeMaxViolation`, `maxViolationAt`, `maxViolationOptimalValue`, continuity, and
   compactness attainment.
3. **Big-$M$ MILP reformulation (`\label{eqn:opt_milp}`–`\label{eqn:opt_milp_5}`, Eqs. (16)–(21))**:
   `IsMILPFeasible`, `milpOptimalValue`, equivalence `milpOptimalValue_eq_maxViolationOptimalValue`,
   attainment `exists_milp_optimal_solution_of_isCompact`, small-$M$ sharpness, and
   `worstDisturbance_notMem_polytopicSet_of_pos`.
4. **Affine-disturbance MILP linearity & reciprocal counterexample (`Main_v4.tex:351`)**:
   `milpConstraint_affine_of_affine_disturbance` (including $u_k^2 w_k$) and refutation
   `not_affine_reciprocal_disturbance_witness` ($w \mapsto 1 / w$ is not affine on $[1, 3]$).
-/

public section

namespace Papers.arxiv_2305_15602

open scoped Matrix

/-! ### 1. Worst-Disturbance Chance Maximization (`\label{eqn:opt_concept}`, Eq. (14)) -/

section ChanceMaximization

open MeasureTheory

/-- Conceptual worst-disturbance violation probability (`\label{eqn:opt_concept}`): supremum over
`w ∈ W_set` of the Dirac violation probability `1_{f x u w ∉ R_r}`. -/
noncomputable def worstCaseViolationProb {X U W : Type*} (f : X → U → W → X) (R_r : Set X)
    (W_set : Set W) (x : X) (u : U) : ℝ :=
  by classical exact sSup ((fun w ↦ if f x u w ∈ R_r then (0 : ℝ) else 1) '' W_set)

/-- Definitional equality for `Papers.«arxiv-2305.15602».worstCaseViolationProb`. -/
theorem worstCaseViolationProb_def {X U W : Type*} (f : X → U → W → X) (R_r : Set X)
    (W_set : Set W) (x : X) (u : U) :
    worstCaseViolationProb f R_r W_set x u =
      by classical exact sSup ((fun w ↦ if f x u w ∈ R_r then (0 : ℝ) else 1) '' W_set) := by
  unfold worstCaseViolationProb; rfl

private lemma ite_zero_one_eq_zero {P : Prop} [Decidable P] (h : P) :
    (if P then (0 : ℝ) else 1) = 0 := by simp [h]

private lemma ite_zero_one_eq_one {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then (0 : ℝ) else 1) = 1 := by simp [h]

private lemma bddAbove_worstCaseViolationProb_image {X U W : Type*} (f : X → U → W → X)
    (R_r : Set X) (W_set : Set W) (x : X) (u : U) :
    BddAbove ((fun w ↦ by classical exact if f x u w ∈ R_r then (0 : ℝ) else 1) '' W_set) := by
  classical
  refine ⟨1, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  dsimp only; split_ifs <;> norm_num

/-- `Papers.«arxiv-2305.15602».worstCaseViolationProb` vanishes if and only if `f x u w ∈ R_r`
for every `w ∈ W_set` (whenever `W_set.Nonempty`). -/
theorem worstCaseViolationProb_eq_zero_iff {X U W : Type*} {f : X → U → W → X} {R_r : Set X}
    {W_set : Set W} (hW : W_set.Nonempty) (x : X) (u : U) :
    worstCaseViolationProb f R_r W_set x u = 0 ↔ ∀ w ∈ W_set, f x u w ∈ R_r := by
  classical
  rw [worstCaseViolationProb_def]
  constructor
  · intro hzero w hw
    have hle : (if f x u w ∈ R_r then (0 : ℝ) else 1) ≤ 0 :=
      (le_csSup (bddAbove_worstCaseViolationProb_image f R_r W_set x u) ⟨w, hw, rfl⟩).trans_eq
        hzero
    by_contra hnmem
    rw [ite_zero_one_eq_one hnmem] at hle; norm_num at hle
  · intro hall
    refine le_antisymm ?_ ?_
    · refine csSup_le (hW.image _) ?_
      rintro _ ⟨w, hw, rfl⟩; exact le_of_eq (ite_zero_one_eq_zero (hall w hw))
    · obtain ⟨w₀, hw₀⟩ := hW
      exact (ite_zero_one_eq_zero (hall w₀ hw₀)).symm.trans_le
        (le_csSup (bddAbove_worstCaseViolationProb_image f R_r W_set x u) ⟨w₀, hw₀, rfl⟩)

/-- `Papers.«arxiv-2305.15602».worstCaseViolationProb` equals `1` if and only if there exists
`w ∈ W_set` with `f x u w ∉ R_r` (`\label{eqn:opt_concept}`). -/
theorem worstCaseViolationProb_eq_one_iff {X U W : Type*} {f : X → U → W → X} {R_r : Set X}
    {W_set : Set W} (hW : W_set.Nonempty) (x : X) (u : U) :
    worstCaseViolationProb f R_r W_set x u = 1 ↔ ∃ w ∈ W_set, f x u w ∉ R_r := by
  classical
  rw [worstCaseViolationProb_def]
  constructor
  · intro hone; by_contra hno; push Not at hno
    have hzero : worstCaseViolationProb f R_r W_set x u = 0 :=
      (worstCaseViolationProb_eq_zero_iff hW x u).mpr hno
    rw [worstCaseViolationProb_def] at hzero; linarith
  · rintro ⟨w₁, hw₁, hnmem⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hW.image _) ?_
      rintro _ ⟨w, _, rfl⟩; dsimp only; split_ifs <;> norm_num
    · exact (ite_zero_one_eq_one hnmem).symm.trans_le
        (le_csSup (bddAbove_worstCaseViolationProb_image f R_r W_set x u) ⟨w₁, hw₁, rfl⟩)

/-- Whenever `Papers.«arxiv-2305.15602».worstCaseViolationProb` is `0`, any probability measure `μ`
concentrated on `W_set` (`μ W_setᶜ = 0`) assigns probability `0` to `{w | f x u w ∉ R_r}`. -/
theorem measure_violation_eq_zero_of_worstCaseViolationProb_eq_zero {X U W : Type*}
    [MeasurableSpace W] {f : X → U → W → X} {R_r : Set X} {W_set : Set W} (hW : W_set.Nonempty)
    {μ : Measure W} (hsupp : μ W_setᶜ = 0) {x : X} {u : U}
    (hzero : worstCaseViolationProb f R_r W_set x u = 0) :
    μ {w | f x u w ∉ R_r} = 0 := by
  have hall : ∀ w ∈ W_set, f x u w ∈ R_r := (worstCaseViolationProb_eq_zero_iff hW x u).mp hzero
  exact measure_mono_null (show {w | f x u w ∉ R_r} ⊆ W_setᶜ from fun w hw hwW ↦ hw (hall w hwW))
    hsupp

/-- Direct measure-theoretic bridge for Eq. (14) (`\label{eqn:opt_concept}`): when singletons in
`W` are measurable, `worstCaseViolationProb` equals the supremum over `w ∈ W_set` of the Dirac
probability `(Measure.dirac w {w' | f x u w' ∉ R_r}).toReal`. -/
theorem worstCaseViolationProb_eq_dirac_sSup {X U W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] (f : X → U → W → X) (R_r : Set X) (W_set : Set W)
    (x : X) (u : U) :
    worstCaseViolationProb f R_r W_set x u =
      sSup ((fun w ↦ (Measure.dirac w {w' | f x u w' ∉ R_r}).toReal) '' W_set) := by
  classical
  have hpt : ∀ w : W, (Measure.dirac w {w' | f x u w' ∉ R_r}).toReal =
      if f x u w ∈ R_r then (0 : ℝ) else 1 := by
    intro w; rw [Measure.dirac_apply]; by_cases hmem : f x u w ∈ R_r <;> simp [hmem]
  rw [worstCaseViolationProb_def]; congr 1; ext y; simp only [Set.mem_image, hpt]

end ChanceMaximization

/-! ### 2. Polytopic Max-Violation Program (`\label{eqn:opt_max}`, Eq. (15)) -/

section PolytopicMaxViolation

/-- Coordinatewise affine constraint residual `(A *ᵥ x) i - b i` (`\label{eqn:polytope}`). -/
def polytopeResidual {c n : ℕ} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (x : Fin n → ℝ) (i : Fin c) : ℝ :=
  (A *ᵥ x) i - b i

/-- Definitional equality for `Papers.«arxiv-2305.15602».polytopeResidual`. -/
theorem polytopeResidual_def {c n : ℕ} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (x : Fin n → ℝ) (i : Fin c) :
    polytopeResidual A b x i = (A *ᵥ x) i - b i := by
  unfold polytopeResidual; rfl

/-- Scalar max-violation `max_i ((A *ᵥ x) i - b i)` of a state `x` relative to
`polytopicSet A b`. -/
noncomputable def polytopeMaxViolation {c n : ℕ} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sSup (Set.range (polytopeResidual A b x))

/-- Definitional equality for `Papers.«arxiv-2305.15602».polytopeMaxViolation`. -/
theorem polytopeMaxViolation_def {c n : ℕ} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (x : Fin n → ℝ) :
    polytopeMaxViolation A b x = sSup (Set.range (polytopeResidual A b x)) := by
  unfold polytopeMaxViolation; rfl

/-- Every coordinate residual is bounded above by
`Papers.«arxiv-2305.15602».polytopeMaxViolation`. -/
theorem polytopeResidual_le_polytopeMaxViolation {c n : ℕ} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (x : Fin n → ℝ) (i : Fin c) :
    polytopeResidual A b x i ≤ polytopeMaxViolation A b x := by
  rw [polytopeMaxViolation_def]
  exact le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self i)

/-- For `c ≥ 1` (`[NeZero c]`), `polytopeMaxViolation A b x ≤ t` if and only if every coordinate
residual is at most `t`. -/
theorem polytopeMaxViolation_le_iff {c n : ℕ} [NeZero c] (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    polytopeMaxViolation A b x ≤ t ↔ ∀ i : Fin c, polytopeResidual A b x i ≤ t := by
  rw [polytopeMaxViolation_def, csSup_le_iff (Set.toFinite _).bddAbove (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- For `c ≥ 1` (`[NeZero c]`), some constraint index `i : Fin c` attains
`Papers.«arxiv-2305.15602».polytopeMaxViolation A b x`. -/
theorem exists_index_polytopeMaxViolation_eq {c n : ℕ} [NeZero c]
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ) (x : Fin n → ℝ) :
    ∃ i : Fin c, polytopeResidual A b x i = polytopeMaxViolation A b x := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (polytopeResidual A b x) Finset.univ_nonempty
  refine ⟨i, le_antisymm (polytopeResidual_le_polytopeMaxViolation A b x i) ?_⟩
  rw [polytopeMaxViolation_le_iff]
  exact fun j ↦ hi j (Finset.mem_univ j)

/-- For `c ≥ 1`, `polytopeMaxViolation A b x ≤ 0` if and only if `x ∈ polytopicSet A b`. -/
theorem polytopeMaxViolation_le_zero_iff {c n : ℕ} [NeZero c] (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (x : Fin n → ℝ) :
    polytopeMaxViolation A b x ≤ 0 ↔ x ∈ polytopicSet A b := by
  rw [polytopeMaxViolation_le_iff, mem_polytopicSet_coord_iff]
  rfl

/-- For `c ≥ 1`, `0 < polytopeMaxViolation A b x` if and only if `x ∉ polytopicSet A b`. -/
theorem zero_lt_polytopeMaxViolation_iff {c n : ℕ} [NeZero c] (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (x : Fin n → ℝ) :
    0 < polytopeMaxViolation A b x ↔ x ∉ polytopicSet A b := by
  rw [← not_le, polytopeMaxViolation_le_zero_iff]

/-- For `c ≥ 1`, `polytopeMaxViolation A b x` equals the finite `Finset.sup'` over `Finset.univ`. -/
theorem polytopeMaxViolation_eq_sup' {c n : ℕ} [NeZero c] (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (x : Fin n → ℝ) :
    polytopeMaxViolation A b x =
      Finset.univ.sup' Finset.univ_nonempty (polytopeResidual A b x) := by
  refine le_antisymm ?_ ?_
  · rw [polytopeMaxViolation_le_iff]
    exact fun i ↦ Finset.le_sup' (polytopeResidual A b x) (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      polytopeResidual_le_polytopeMaxViolation A b x i

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α] {s : Finset β}
    (hs : s.Nonempty) {g : β → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun : (fun x ↦ (Finset.cons a t ha).sup'
        ⟨a, Finset.mem_cons_self a t⟩ (fun i ↦ g i x)) =
        fun x ↦ max (g a x) (t.sup' ht (fun i ↦ g i x)) := by
      ext x
      exact Finset.sup'_cons ht (fun i ↦ g i x)
    rw [hfun]
    exact (hg a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- Continuity of `Papers.«arxiv-2305.15602».polytopeMaxViolation A b` for `c ≥ 1`. -/
theorem continuous_polytopeMaxViolation {c n : ℕ} [NeZero c] (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) :
    Continuous (polytopeMaxViolation A b) := by
  have heq : polytopeMaxViolation A b =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ polytopeResidual A b x i) := by
    ext x
    exact polytopeMaxViolation_eq_sup' A b x
  rw [heq]
  refine continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ ?_
  have hres : (fun x : Fin n → ℝ ↦ polytopeResidual A b x i) =
      fun x ↦ (∑ j : Fin n, A i j * x j) - b i := rfl
  rw [hres]
  fun_prop

/-- Disturbance-dependent polytopic max-violation `max_i (A_i f(x, u, w) - b_i)`
(`\label{eqn:opt_max}`). -/
noncomputable def maxViolationAt {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : U) (w : Fin n → ℝ) : ℝ :=
  polytopeMaxViolation A b (f x u w)

/-- Definitional equality for `Papers.«arxiv-2305.15602».maxViolationAt`. -/
theorem maxViolationAt_def {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : U) (w : Fin n → ℝ) :
    maxViolationAt A b f x u w = polytopeMaxViolation A b (f x u w) := by
  unfold maxViolationAt; rfl

/-- Worst-disturbance polytopic max-violation optimal value $J^*_{\max}$ (`\label{eqn:opt_max}`). -/
noncomputable def maxViolationOptimalValue {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ))
    (W_set : Set (Fin n → ℝ)) (x : Fin n → ℝ) (u : U) : ℝ :=
  sSup ((maxViolationAt A b f x u) '' W_set)

/-- Definitional equality for `Papers.«arxiv-2305.15602».maxViolationOptimalValue`. -/
theorem maxViolationOptimalValue_def {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ))
    (W_set : Set (Fin n → ℝ)) (x : Fin n → ℝ) (u : U) :
    maxViolationOptimalValue A b f W_set x u = sSup ((maxViolationAt A b f x u) '' W_set) := by
  unfold maxViolationOptimalValue; rfl

/-- Compactness of `W_set` and continuity of `w ↦ f x u w` imply boundedness above of the
max-violation image on `W_set`. -/
theorem bddAbove_maxViolationAt_image_of_isCompact {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {W_set : Set (Fin n → ℝ)}
    (hc : IsCompact W_set) {x : Fin n → ℝ} {u : U} (hf : Continuous (f x u)) :
    BddAbove ((maxViolationAt A b f x u) '' W_set) :=
  hc.bddAbove_image ((continuous_polytopeMaxViolation A b).comp hf).continuousOn

/-- Compactness attainment of a worst-case disturbance $w^* \in W_{\text{set}}$ achieving
`maxViolationOptimalValue`. -/
theorem exists_worst_disturbance_of_isCompact {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {W_set : Set (Fin n → ℝ)}
    (hc : IsCompact W_set) (hW : W_set.Nonempty) {x : Fin n → ℝ} {u : U}
    (hf : Continuous (f x u)) :
    ∃ w ∈ W_set, maxViolationAt A b f x u w = maxViolationOptimalValue A b f W_set x u := by
  have hcont : Continuous (maxViolationAt A b f x u) :=
    (continuous_polytopeMaxViolation A b).comp hf
  obtain ⟨w, hwW, hwmax⟩ := hc.exists_isMaxOn hW hcont.continuousOn
  refine ⟨w, hwW, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_maxViolationAt_image_of_isCompact A b hc hf) ⟨w, hwW, rfl⟩
  · refine csSup_le (hW.image _) ?_
    rintro _ ⟨w', hw', rfl⟩
    exact hwmax hw'

/-- Under `c ≥ 1`, `W_set.Nonempty`, and boundedness above, `maxViolationOptimalValue ≤ 0` if and
only if `f x u w ∈ polytopicSet A b` for every `w ∈ W_set`. -/
theorem maxViolationOptimalValue_le_zero_iff {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {W_set : Set (Fin n → ℝ)}
    (hW : W_set.Nonempty) {x : Fin n → ℝ} {u : U}
    (hbdd : BddAbove ((maxViolationAt A b f x u) '' W_set)) :
    maxViolationOptimalValue A b f W_set x u ≤ 0 ↔ ∀ w ∈ W_set, f x u w ∈ polytopicSet A b := by
  rw [maxViolationOptimalValue_def, csSup_le_iff hbdd (hW.image _)]
  simp only [Set.forall_mem_image, maxViolationAt_def, polytopeMaxViolation_le_zero_iff]

/-- Under `c ≥ 1`, `W_set.Nonempty`, and boundedness above, `0 < maxViolationOptimalValue` if and
only if there exists `w ∈ W_set` with `f x u w ∉ polytopicSet A b`. -/
theorem zero_lt_maxViolationOptimalValue_iff {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {W_set : Set (Fin n → ℝ)}
    (hW : W_set.Nonempty) {x : Fin n → ℝ} {u : U}
    (hbdd : BddAbove ((maxViolationAt A b f x u) '' W_set)) :
    0 < maxViolationOptimalValue A b f W_set x u ↔ ∃ w ∈ W_set, f x u w ∉ polytopicSet A b := by
  rw [← not_le, maxViolationOptimalValue_le_zero_iff A b hW hbdd]
  push Not
  rfl

end PolytopicMaxViolation

/-! ### 3. Big-$M$ MILP Reformulation (`\label{eqn:opt_milp}`–`\label{eqn:opt_milp_5}`) -/

section BigMMILP

/-- Feasibility predicate for the Big-$M$ mixed-integer linear program
(`\label{eqn:opt_milp}`–`\label{eqn:opt_milp_5}`). -/
def IsMILPFeasible {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ))
    (M : ℝ) (x : Fin n → ℝ) (u : U) (z : ℝ) (y : Fin c → ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ i : Fin c, z ≤ polytopeResidual A b (f x u w) i + M * y i) ∧
    (∑ i : Fin c, y i = (c : ℝ) - 1) ∧
    (∀ i : Fin c, Optimization.IsBinary (y i)) ∧
    w ∈ W_set

/-- Definitional equality for `Papers.«arxiv-2305.15602».IsMILPFeasible`. -/
theorem isMILPFeasible_def {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ))
    (M : ℝ) (x : Fin n → ℝ) (u : U) (z : ℝ) (y : Fin c → ℝ) (w : Fin n → ℝ) :
    IsMILPFeasible A b f W_set M x u z y w =
      ((∀ i : Fin c, z ≤ polytopeResidual A b (f x u w) i + M * y i) ∧
        (∑ i : Fin c, y i = (c : ℝ) - 1) ∧
        (∀ i : Fin c, Optimization.IsBinary (y i)) ∧
        w ∈ W_set) := by
  unfold IsMILPFeasible; rfl

/-- Optimal value $J^*_{\mathrm{MILP}}$ of the Big-$M$ MILP (`\label{eqn:opt_milp}`). -/
noncomputable def milpOptimalValue {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ))
    (W_set : Set (Fin n → ℝ)) (M : ℝ) (x : Fin n → ℝ) (u : U) : ℝ :=
  sSup {z : ℝ | ∃ (y : Fin c → ℝ) (w : Fin n → ℝ), IsMILPFeasible A b f W_set M x u z y w}

/-- Definitional equality for `Papers.«arxiv-2305.15602».milpOptimalValue`. -/
theorem milpOptimalValue_def {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ))
    (M : ℝ) (x : Fin n → ℝ) (u : U) :
    milpOptimalValue A b f W_set M x u =
      sSup {z : ℝ | ∃ (y : Fin c → ℝ) (w : Fin n → ℝ), IsMILPFeasible A b f W_set M x u z y w} := by
  unfold milpOptimalValue; rfl

/-- **Active-constraint characterization (`\label{eqn:opt_milp_2}`)**: a binary vector
`y : Fin c → ℝ` satisfies $\sum_{i=1}^c y_i = c - 1$ if and only if there is a unique active
index $i_0 : \mathrm{Fin}\;c$ with $y_{i_0} = 0$ and $y_i = 1$ for all $i \ne i_0$. -/
theorem binary_sum_eq_sub_one_iff {c : ℕ} (y : Fin c → ℝ) :
    ((∀ i : Fin c, Optimization.IsBinary (y i)) ∧ ∑ i : Fin c, y i = (c : ℝ) - 1) ↔
      ∃ i₀ : Fin c, ∀ i : Fin c, y i = if i = i₀ then 0 else 1 := by
  classical
  constructor
  · rintro ⟨hbin, hsum⟩
    let S₀ : Finset (Fin c) := Finset.univ.filter (fun i ↦ y i = 0)
    have hy_eq : ∀ i : Fin c, y i = 1 - if y i = 0 then (1 : ℝ) else 0 := by
      intro i
      rcases (Optimization.isBinary_iff (y i)).mp (hbin i) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsum_eq : ∑ i : Fin c, y i = (c : ℝ) - (S₀.card : ℝ) := by
      calc
        ∑ i : Fin c, y i = ∑ i : Fin c, (1 - if y i = 0 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hy_eq i
        _ = (∑ _i : Fin c, (1 : ℝ)) - ∑ i : Fin c, (if y i = 0 then (1 : ℝ) else 0) :=
          Finset.sum_sub_distrib _ _
        _ = (c : ℝ) - (S₀.card : ℝ) := by
          simp [S₀, Finset.sum_boole]
    have hcard_real : (S₀.card : ℝ) = 1 := by linarith
    have hcard : S₀.card = 1 := by exact_mod_cast hcard_real
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i₀, fun i ↦ ?_⟩
    by_cases hii₀ : i = i₀
    · subst hii₀
      have hmem : i ∈ S₀ := by simp [hi₀]
      simpa [S₀] using hmem
    · have hnmem : i ∉ S₀ := by simp [hi₀, hii₀]
      have hne : y i ≠ 0 := by simpa [S₀] using hnmem
      split_ifs
      exact (hbin i).eq_one_of_ne_zero hne
  · rintro ⟨i₀, hy⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hy i]
      split_ifs
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_one
    · have hy_sub : ∀ i : Fin c, y i = 1 - if i = i₀ then (1 : ℝ) else 0 := by
        intro i
        rw [hy i]
        split_ifs <;> norm_num
      calc
        ∑ i : Fin c, y i = ∑ i : Fin c, (1 - if i = i₀ then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hy_sub i
        _ = (∑ _i : Fin c, (1 : ℝ)) - ∑ i : Fin c, (if i = i₀ then (1 : ℝ) else 0) :=
          Finset.sum_sub_distrib _ _
        _ = (c : ℝ) - 1 := by simp

/-- For `[NeZero c]` and `W_set.Nonempty`, the MILP feasible `z`-set is nonempty for every `M`. -/
theorem milp_z_set_nonempty {c n : ℕ} [NeZero c] {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ))
    {W_set : Set (Fin n → ℝ)} (hW : W_set.Nonempty) (M : ℝ) (x : Fin n → ℝ) (u : U) :
    {z : ℝ | ∃ (y : Fin c → ℝ) (w : Fin n → ℝ),
      IsMILPFeasible A b f W_set M x u z y w}.Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hW
  let i₀ : Fin c := ⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩
  let y : Fin c → ℝ := fun i ↦ if i = i₀ then 0 else 1
  let z : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ polytopeResidual A b (f x u w₀) i + M * y i)
  refine ⟨z, y, w₀, fun i ↦ Finset.inf'_le _ (Finset.mem_univ i), ?_, ?_, hw₀⟩
  · exact ((binary_sum_eq_sub_one_iff y).mpr ⟨i₀, fun _ ↦ rfl⟩).2
  · exact ((binary_sum_eq_sub_one_iff y).mpr ⟨i₀, fun _ ↦ rfl⟩).1

private lemma milpFeasible_le_maxViolationOptimalValue {c n : ℕ} {U : Type*}
    {A : Matrix (Fin c) (Fin n) ℝ} {b : Fin c → ℝ}
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {W_set : Set (Fin n → ℝ)}
    {M : ℝ} {x : Fin n → ℝ} {u : U}
    (hbdd : BddAbove ((maxViolationAt A b f x u) '' W_set))
    {z : ℝ} {y : Fin c → ℝ} {w : Fin n → ℝ}
    (hfeas : IsMILPFeasible A b f W_set M x u z y w) :
    z ≤ maxViolationOptimalValue A b f W_set x u := by
  rcases hfeas with ⟨hz, hsum, hbin, hw⟩
  obtain ⟨i₀, hy⟩ := (binary_sum_eq_sub_one_iff y).mp ⟨hbin, hsum⟩
  have hzi₀ : z ≤ polytopeResidual A b (f x u w) i₀ := by
    have h0 := hz i₀
    rw [hy i₀] at h0
    simp only [↓reduceIte, mul_zero, add_zero] at h0
    exact h0
  exact hzi₀.trans ((polytopeResidual_le_polytopeMaxViolation A b (f x u w) i₀).trans
    (le_csSup hbdd ⟨w, hw, rfl⟩))

private lemma isMILPFeasible_at_maxViolation {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) (W_set : Set (Fin n → ℝ))
    (M : ℝ) (x : Fin n → ℝ) (u : U) {w : Fin n → ℝ} (hw : w ∈ W_set)
    (hMw : ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M) :
    ∃ y : Fin c → ℝ, IsMILPFeasible A b f W_set M x u (maxViolationAt A b f x u w) y w := by
  obtain ⟨i₀, hi₀⟩ := exists_index_polytopeMaxViolation_eq A b (f x u w)
  let y : Fin c → ℝ := fun i ↦ if i = i₀ then 0 else 1
  have hy_props := (binary_sum_eq_sub_one_iff y).mpr ⟨i₀, fun _ ↦ rfl⟩
  refine ⟨y, fun i ↦ ?_, hy_props.2, hy_props.1, hw⟩
  rw [maxViolationAt_def, ← hi₀]
  by_cases hii₀ : i = i₀
  · simp [y, hii₀]
  · simp only [y, hii₀, ↓reduceIte, mul_one]; linarith [hMw i₀ i]

/-- **Unconditional upper bound**: for any `M : ℝ`, every MILP-feasible `z` is at most
`maxViolationOptimalValue`, so `milpOptimalValue ≤ maxViolationOptimalValue`. -/
theorem milpOptimalValue_le_maxViolationOptimalValue {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) {W_set : Set (Fin n → ℝ)}
    (hW : W_set.Nonempty) (M : ℝ) (x : Fin n → ℝ) (u : U)
    (hbdd : BddAbove ((maxViolationAt A b f x u) '' W_set)) :
    milpOptimalValue A b f W_set M x u ≤ maxViolationOptimalValue A b f W_set x u := by
  rw [milpOptimalValue_def]
  refine csSup_le (milp_z_set_nonempty A b f hW M x u) ?_
  rintro z ⟨y, w, hfeas⟩
  exact milpFeasible_le_maxViolationOptimalValue hbdd hfeas

/-- **Exact MILP Equivalence (`\label{eqn:opt_max}` = `\label{eqn:opt_milp}`)**: when `c ≥ 1`
(`[NeZero c]`), `W_set.Nonempty`, `maxViolationAt` is bounded above on `W_set`, and `M`
dominates the pairwise residual spread `polytopeResidual ... i - polytopeResidual ... j ≤ M` on
`W_set`, `milpOptimalValue` equals `maxViolationOptimalValue`. -/
theorem milpOptimalValue_eq_maxViolationOptimalValue {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) {W_set : Set (Fin n → ℝ)}
    (hW : W_set.Nonempty) {M : ℝ} (x : Fin n → ℝ) (u : U)
    (hbdd : BddAbove ((maxViolationAt A b f x u) '' W_set))
    (hM : ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M) :
    milpOptimalValue A b f W_set M x u = maxViolationOptimalValue A b f W_set x u := by
  refine le_antisymm (milpOptimalValue_le_maxViolationOptimalValue A b f hW M x u hbdd) ?_
  have hbdd_milp : BddAbove
      {z : ℝ | ∃ (y : Fin c → ℝ) (w : Fin n → ℝ), IsMILPFeasible A b f W_set M x u z y w} :=
    ⟨maxViolationOptimalValue A b f W_set x u, by
      rintro z ⟨y, w, hfeas⟩; exact milpFeasible_le_maxViolationOptimalValue hbdd hfeas⟩
  rw [maxViolationOptimalValue_def]
  refine csSup_le (hW.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨y, hfeas⟩ := isMILPFeasible_at_maxViolation A b f W_set M x u hw (hM w hw)
  rw [milpOptimalValue_def]
  exact le_csSup hbdd_milp ⟨y, w, hfeas⟩

/-- **MILP safety certification (`\label{eqn:opt_milp}`)**: under the Big-$M$ spread condition,
`milpOptimalValue ≤ 0` if and only if `f x u w ∈ polytopicSet A b` for every `w ∈ W_set`. -/
theorem milpOptimalValue_le_zero_iff_forall_mem_polytopicSet {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) {W_set : Set (Fin n → ℝ)}
    (hW : W_set.Nonempty) {M : ℝ} (x : Fin n → ℝ) (u : U)
    (hbdd : BddAbove ((maxViolationAt A b f x u) '' W_set))
    (hM : ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M) :
    milpOptimalValue A b f W_set M x u ≤ 0 ↔ ∀ w ∈ W_set, f x u w ∈ polytopicSet A b := by
  rw [milpOptimalValue_eq_maxViolationOptimalValue A b f hW x u hbdd hM,
    maxViolationOptimalValue_le_zero_iff A b hW hbdd]

/-- **MILP violation detection (`\label{eqn:opt_milp}`)**: under the Big-$M$ spread condition,
`0 < milpOptimalValue` if and only if some disturbance `w ∈ W_set` drives `f x u w` outside
`polytopicSet A b`. -/
theorem zero_lt_milpOptimalValue_iff_exists_notMem_polytopicSet {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)) {W_set : Set (Fin n → ℝ)}
    (hW : W_set.Nonempty) {M : ℝ} (x : Fin n → ℝ) (u : U)
    (hbdd : BddAbove ((maxViolationAt A b f x u) '' W_set))
    (hM : ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M) :
    0 < milpOptimalValue A b f W_set M x u ↔ ∃ w ∈ W_set, f x u w ∉ polytopicSet A b := by
  rw [milpOptimalValue_eq_maxViolationOptimalValue A b f hW x u hbdd hM,
    zero_lt_maxViolationOptimalValue_iff A b hW hbdd]

/-- **Sharpness of the Big-$M$ spread bound**: when $M = 1 > 0$ is smaller than the residual
spread ($1 - (-10) = 11$), `milpOptimalValue` equals `-9 ≤ 0` even though
`f x u 0 ∉ polytopicSet A b` (`maxViolationOptimalValue = 1 > 0`). -/
theorem exists_milp_undercount_of_small_M :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      f 0 0 0 ∉ polytopicSet A b ∧ maxViolationOptimalValue A b f {0} 0 0 = 1 ∧
      milpOptimalValue A b f {0} 1 0 0 = -9 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 9
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ _ ↦ 1
  have hres0 : polytopeResidual A b (f 0 0 0) 0 = 1 := by
    simp [polytopeResidual_def, A, b, f, Matrix.mulVec, dotProduct]
  have hres1 : polytopeResidual A b (f 0 0 0) 1 = -10 := by
    simp [polytopeResidual_def, A, b, f, Matrix.mulVec, dotProduct]; norm_num
  have hmax : maxViolationAt A b f 0 0 0 = 1 := by
    rw [maxViolationAt_def]
    refine le_antisymm ?_ ((hres0 ▸ polytopeResidual_le_polytopeMaxViolation A b (f 0 0 0) 0))
    rw [polytopeMaxViolation_le_iff]
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [hres0, hres1]
  have hmax_opt : maxViolationOptimalValue A b f {0} 0 0 = 1 := by
    rw [maxViolationOptimalValue_def, Set.image_singleton, hmax, csSup_singleton]
  have hnmem : f 0 0 0 ∉ polytopicSet A b := by
    rw [← zero_lt_polytopeMaxViolation_iff, ← maxViolationAt_def, hmax]; norm_num
  have hmilp : milpOptimalValue A b f {0} 1 0 0 = -9 := by
    rw [milpOptimalValue_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (milp_z_set_nonempty A b f ⟨0, Set.mem_singleton 0⟩ 1 0 0) ?_
      rintro z ⟨y, w, hz, hsum, hbin, hw⟩
      rw [Set.mem_singleton_iff.mp hw] at hz
      obtain ⟨i₀, hy⟩ := (binary_sum_eq_sub_one_iff y).mp ⟨hbin, hsum⟩
      fin_cases i₀
      · have h1 := hz 1; have hy1 : y 1 = 1 := by simp [hy]
        rw [hy1, hres1] at h1; linarith
      · have h1 := hz 1; have hy1 : y 1 = 0 := by simp [hy]
        rw [hy1, hres1] at h1; linarith
    · let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
      have hy_props := (binary_sum_eq_sub_one_iff y).mpr ⟨0, fun _ ↦ rfl⟩
      have hfeas : IsMILPFeasible A b f {0} 1 0 0 (-9) y 0 := by
        refine ⟨fun i ↦ ?_, hy_props.2, hy_props.1, Set.mem_singleton 0⟩
        fin_cases i
        · simp [y, hres0]; norm_num
        · simp [y, hres1]; norm_num
      have hbdd : BddAbove
          {z : ℝ | ∃ (y : Fin 2 → ℝ) (w : Fin 1 → ℝ), IsMILPFeasible A b f {0} 1 0 0 z y w} :=
        ⟨1, by
          rintro z ⟨y, w, hz, hsum, hbin, hw⟩
          rw [Set.mem_singleton_iff.mp hw] at hz
          obtain ⟨i₀, hy⟩ := (binary_sum_eq_sub_one_iff y).mp ⟨hbin, hsum⟩
          fin_cases i₀
          · have h0 := hz 0; have hy0 : y 0 = 0 := by simp [hy]
            rw [hy0, hres0] at h0; linarith
          · have h1 := hz 1; have hy1 : y 1 = 0 := by simp [hy]
            rw [hy1, hres1] at h1; linarith⟩
      exact le_csSup hbdd ⟨y, 0, hfeas⟩
  exact ⟨A, b, f, hnmem, hmax_opt, hmilp⟩

/-- **MILP optimal solution attainment**: under `[NeZero c]`, compactness and nonemptiness of
`W_set`, continuity of `f x u`, and the Big-$M$ spread condition, the MILP optimum is attained by
a feasible triple `(zStar, yStar, wStar)` whose disturbance `wStar` achieves the same optimal
max-violation value. -/
theorem exists_milp_optimal_solution_of_isCompact {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {W_set : Set (Fin n → ℝ)}
    (hc : IsCompact W_set) (hW : W_set.Nonempty) {M : ℝ} {x : Fin n → ℝ} {u : U}
    (hf : Continuous (f x u))
    (hM : ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M) :
    ∃ (zStar : ℝ) (yStar : Fin c → ℝ) (wStar : Fin n → ℝ),
      IsMILPFeasible A b f W_set M x u zStar yStar wStar ∧
      zStar = milpOptimalValue A b f W_set M x u ∧
      maxViolationAt A b f x u wStar = milpOptimalValue A b f W_set M x u := by
  have hbdd := bddAbove_maxViolationAt_image_of_isCompact A b hc hf
  obtain ⟨wStar, hwStar, hwmax⟩ := exists_worst_disturbance_of_isCompact A b hc hW hf
  have heq := milpOptimalValue_eq_maxViolationOptimalValue A b f hW x u hbdd hM
  obtain ⟨yStar, hfeas⟩ := isMILPFeasible_at_maxViolation A b f W_set M x u hwStar (hM wStar hwStar)
  exact ⟨maxViolationAt A b f x u wStar, yStar, wStar, hfeas, hwmax.trans heq.symm,
    hwmax.trans heq.symm⟩

/-- Worst-case disturbance selector returning an element `w ∈ W_set` maximizing
`maxViolationAt A b f x u w` (used in `\label{eqn:opt_milp_4}` for retraining data collection
when `J^* > 0`). -/
noncomputable def worstDisturbance {c n : ℕ} {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) (f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ))
    (W_set : Set (Fin n → ℝ)) (x : Fin n → ℝ) (u : U) : Fin n → ℝ := by
  classical
  exact if h : ∃ w ∈ W_set,
      maxViolationAt A b f x u w = maxViolationOptimalValue A b f W_set x u then
    Classical.choose h
  else 0

/-- When `[NeZero c]`, `IsCompact W_set`, `W_set.Nonempty`, and `Continuous (f x u)`,
`Papers.«arxiv-2305.15602».worstDisturbance` belongs to `W_set` and achieves
`maxViolationOptimalValue` (see
`Papers.«arxiv-2305.15602».worstDisturbance_notMem_polytopicSet_of_pos` for violation
certification under `0 < milpOptimalValue`). -/
theorem worstDisturbance_spec {c n : ℕ} [NeZero c] {U : Type*} (A : Matrix (Fin c) (Fin n) ℝ)
    (b : Fin c → ℝ) {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)}
    {W_set : Set (Fin n → ℝ)} (hc : IsCompact W_set) (hW : W_set.Nonempty)
    {x : Fin n → ℝ} {u : U} (hf : Continuous (f x u)) :
    worstDisturbance A b f W_set x u ∈ W_set ∧
      maxViolationAt A b f x u (worstDisturbance A b f W_set x u) =
        maxViolationOptimalValue A b f W_set x u := by
  classical
  have hex := exists_worst_disturbance_of_isCompact A b hc hW hf
  rw [worstDisturbance]; split_ifs; exact Classical.choose_spec hex

/-- Under `[NeZero c]`, compactness and nonemptiness of `W_set`, continuity of `f x u`, and the
Big-$M$ spread condition, if `0 < milpOptimalValue A b f W_set M x u`, then
`worstDisturbance A b f W_set x u` drives `f x u` outside `polytopicSet A b` with strictly
positive `maxViolationAt`. -/
theorem worstDisturbance_notMem_polytopicSet_of_pos {c n : ℕ} [NeZero c] {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} {W_set : Set (Fin n → ℝ)}
    (hc : IsCompact W_set) (hW : W_set.Nonempty) {M : ℝ} {x : Fin n → ℝ} {u : U}
    (hf : Continuous (f x u))
    (hM : ∀ w ∈ W_set, ∀ i j : Fin c,
      polytopeResidual A b (f x u w) i - polytopeResidual A b (f x u w) j ≤ M)
    (hpos : 0 < milpOptimalValue A b f W_set M x u) :
    f x u (worstDisturbance A b f W_set x u) ∉ polytopicSet A b ∧
      0 < maxViolationAt A b f x u (worstDisturbance A b f W_set x u) := by
  have hbdd := bddAbove_maxViolationAt_image_of_isCompact A b hc hf
  have heq := milpOptimalValue_eq_maxViolationOptimalValue A b f hW x u hbdd hM
  have hspec := (worstDisturbance_spec A b hc hW hf).2
  have hmax_pos : 0 < maxViolationAt A b f x u (worstDisturbance A b f W_set x u) := by
    rw [hspec, ← heq]; exact hpos
  refine ⟨?_, hmax_pos⟩
  rw [← zero_lt_polytopeMaxViolation_iff A b, ← maxViolationAt_def]
  exact hmax_pos

end BigMMILP

/-! ### 4. Affine-Disturbance MILP Linearity and Reciprocal Counterexample (`Main_v4.tex:351`) -/

section AffineMILPLinearity

/-- **Affine-disturbance MILP linearity (`Main_v4.tex:351`)**: whenever the next-state map
`w ↦ f x u w` is affine (`f x u w = c₀ + L w` for `L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)`), every
Big-$M$ constraint residual `polytopeResidual A b (f x u w) i + M * y i - z` is represented by
an explicit `AffineMap ℝ ((Fin c → ℝ) × (Fin n → ℝ) × ℝ) ℝ`. -/
theorem milpConstraint_affine_of_affine_disturbance {c n : ℕ} {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} (M : ℝ) (x : Fin n → ℝ) (u : U)
    (c₀ : Fin n → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hf : ∀ w, f x u w = c₀ + L w) :
    ∃ g : Fin c → ((Fin c → ℝ) × (Fin n → ℝ) × ℝ) →ᵃ[ℝ] ℝ,
      ∀ i y w z, g i (y, w, z) = polytopeResidual A b (f x u w) i + M * y i - z := by
  refine ⟨fun i ↦
      { toFun := fun p ↦ (A *ᵥ L p.2.1) i + M * p.1 i - p.2.2 + ((A *ᵥ c₀) i - b i)
        linear :=
          { toFun := fun p ↦ (A *ᵥ L p.2.1) i + M * p.1 i - p.2.2
            map_add' := fun p q ↦ by
              simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Matrix.mulVec_add]
              ring
            map_smul' := fun r p ↦ by
              simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul,
                Matrix.mulVec_smul, RingHom.id_apply]
              ring }
        map_vadd' := fun v p ↦ by
          simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
            Matrix.mulVec_add, LinearMap.coe_mk, AddHom.coe_mk]
          ring },
      fun i y w z ↦ ?_⟩
  simp only [AffineMap.coe_mk]
  rw [polytopeResidual_def, hf w, Matrix.mulVec_add, Pi.add_apply]
  ring

/-- **Multiplicative scalar-square example (`Main_v4.tex:351`)**: for fixed control scalar `u₀`,
dynamics `f x u w = c₀ + (u₀ ^ 2) • w` have linear disturbance dependence and therefore yield
affine Big-$M$ MILP constraints in `(y, w, z)`. -/
theorem milpConstraint_affine_of_sq_smul_disturbance {c n : ℕ} {U : Type*}
    (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ)
    {f : (Fin n → ℝ) → U → (Fin n → ℝ) → (Fin n → ℝ)} (M : ℝ) (x : Fin n → ℝ) (u : U)
    (c₀ : Fin n → ℝ) (u₀ : ℝ) (hf : ∀ w, f x u w = c₀ + (u₀ ^ 2) • w) :
    ∃ g : Fin c → ((Fin c → ℝ) × (Fin n → ℝ) × ℝ) →ᵃ[ℝ] ℝ,
      ∀ i y w z, g i (y, w, z) = polytopeResidual A b (f x u w) i + M * y i - z :=
  milpConstraint_affine_of_affine_disturbance A b M x u c₀ ((u₀ ^ 2) • LinearMap.id) fun w ↦ by
    simpa using hf w

/-- General reciprocal counterexample (`Main_v4.tex:351`): for any nonzero `x₀ : ℝ`, the map
`w ↦ x₀ / w` fails to coincide with any `AffineMap ℝ ℝ ℝ` on `[1, 3]`. -/
theorem not_affine_div_disturbance {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ L : ℝ →ᵃ[ℝ] ℝ, ∀ w ∈ Set.Icc (1 : ℝ) 3, L w = x₀ / w := by
  rintro ⟨L, hL⟩
  have h1 : L 1 = x₀ / 1 := hL 1 (by norm_num)
  have h2 : L 2 = x₀ / 2 := hL 2 (by norm_num)
  have h3 : L 3 = x₀ / 3 := hL 3 (by norm_num)
  have hline : AffineMap.lineMap (1 : ℝ) 3 (1 / 2 : ℝ) = 2 := by
    rw [AffineMap.lineMap_apply_module]; norm_num
  have happly := L.apply_lineMap (1 : ℝ) 3 (1 / 2 : ℝ)
  rw [hline, h2, AffineMap.lineMap_apply_module, h1, h3] at happly
  simp only [smul_eq_mul] at happly
  exact hx₀ (by linarith)

/-- **Refutation of the reciprocal linearity remark (`Main_v4.tex:351`)**: contrary to the
claim that `x_k / w_k` preserves MILP linearity in `w_k`, for `x_k = 1 ≠ 0` the reciprocal map
`w ↦ 1 / w` on `[1, 3]` does not agree with any `AffineMap ℝ ℝ ℝ`. -/
theorem not_affine_reciprocal_disturbance_witness :
    ¬ ∃ L : ℝ →ᵃ[ℝ] ℝ, ∀ w ∈ Set.Icc (1 : ℝ) 3, L w = 1 / w :=
  not_affine_div_disturbance one_ne_zero

end AffineMILPLinearity

end Papers.arxiv_2305_15602
