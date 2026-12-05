module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander J. Zaslavski, "Global Convergence of Algorithms Based on Unions of Nonexpansive Maps",
arXiv:2304.09537, https://arxiv.org/abs/2304.09537. Source paper dedicated to the public domain
under CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without
warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Paracontraction
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2304_09537.KrasnoselskiiMann
import Papers.arxiv_2304_09537.MetricIteration

/-!
# Intended-Domain Non-Vacuity Witnesses in Euclidean Plane

This module instantiates every standing hypothesis and main theorem of `arXiv:2304.09537` on a
concrete, non-degenerate system in the Euclidean plane $E = \mathbb{R}^2$:

- An unbounded closed convex half-plane $C = \{x \in \mathbb{R}^2 \mid x_0 \ge 0\}$ anchored at
  $\theta = (0, 0)$, satisfying the compact-closed-ball hypothesis (A1) while failing global
  compactness.
- Two distinct continuous paracontracting self-maps $T_0(x_0, x_1) = (\frac{1}{2} x_0, x_1)$ and
  $T_1(x_0, x_1) = (x_0, \frac{1}{2} x_1)$ with distinct fixed-point sets intersecting at
  $\overline{F}(T) = \{(0, 0)\}$.
- A genuinely non-constant, set-valued upper semicontinuous selector $\phi$ satisfying (A3) for
  which the weak fixed-point locus strictly contains the strong common fixed-point locus
  ($\overline{F}(T) \subsetneq F(T)$).
- Concrete trajectories verifying the full hypotheses and conclusions of `lemma_3_1`, `theorem_2_1`,
  `theorem_2_2`, `theorem_6_1`, and `theorem_6_2`, converging to $(0, -1) \in F(T) \setminus
  \overline{F}(T)$.

## Main declarations

- `Papers.arxiv_2304_09537.exHalfPlane`, `Papers.arxiv_2304_09537.exHalfPlane_def`,
  `Papers.arxiv_2304_09537.mem_exHalfPlane_iff`, `Papers.arxiv_2304_09537.isClosed_exHalfPlane`,
  `Papers.arxiv_2304_09537.convex_exHalfPlane`,
  `Papers.arxiv_2304_09537.isCompact_closedBall_exHalfPlane`
- `Papers.arxiv_2304_09537.exProj0`, `Papers.arxiv_2304_09537.exProj0_def`,
  `Papers.arxiv_2304_09537.exProj0_apply_zero`, `Papers.arxiv_2304_09537.exProj0_apply_one`,
  `Papers.arxiv_2304_09537.exProj1`, `Papers.arxiv_2304_09537.exProj1_def`,
  `Papers.arxiv_2304_09537.exProj1_apply_zero`, `Papers.arxiv_2304_09537.exProj1_apply_one`
- `Papers.arxiv_2304_09537.exOp`, `Papers.arxiv_2304_09537.exOp_def`,
  `Papers.arxiv_2304_09537.exOp_zero_eq`, `Papers.arxiv_2304_09537.exOp_one_eq`,
  `Papers.arxiv_2304_09537.exOp_zero_apply_zero`, `Papers.arxiv_2304_09537.exOp_zero_apply_one`,
  `Papers.arxiv_2304_09537.exOp_one_apply_zero`, `Papers.arxiv_2304_09537.exOp_one_apply_one`,
  `Papers.arxiv_2304_09537.exOp_zero_ne_one`, `Papers.arxiv_2304_09537.mapsTo_exOp`,
  `Papers.arxiv_2304_09537.continuousOn_exOp`,
  `Papers.arxiv_2304_09537.isParacontractingOn_exOp`,
  `Papers.arxiv_2304_09537.commonFixedPointsOn_exOp`
- `Papers.arxiv_2304_09537.exSelector`, `Papers.arxiv_2304_09537.exSelector_def`,
  `Papers.arxiv_2304_09537.exSelector_of_lt`, `Papers.arxiv_2304_09537.exSelector_of_gt`,
  `Papers.arxiv_2304_09537.exSelector_of_eq`, `Papers.arxiv_2304_09537.nonempty_exSelector`,
  `Papers.arxiv_2304_09537.isSelectorUpperSemicontinuousOn_exSelector`,
  `Papers.arxiv_2304_09537.exSelector_nonconst`,
  `Papers.arxiv_2304_09537.strict_commonFixedPointsOn_ssubset_unionFixedPointsOn`
- `Papers.arxiv_2304_09537.exSeq`, `Papers.arxiv_2304_09537.exSeq_def`,
  `Papers.arxiv_2304_09537.exSeq_apply_zero`, `Papers.arxiv_2304_09537.exSeq_apply_one`,
  `Papers.arxiv_2304_09537.exKMSeq`, `Papers.arxiv_2304_09537.exKMSeq_def`,
  `Papers.arxiv_2304_09537.exKMSeq_apply_zero`, `Papers.arxiv_2304_09537.exKMSeq_apply_one`
- `Papers.arxiv_2304_09537.exists_intended_witness_lemma_3_1`,
  `Papers.arxiv_2304_09537.exists_intended_witness_metric_iteration`,
  `Papers.arxiv_2304_09537.exists_intended_witness_km_iteration`

## Source correspondence

- Companion non-vacuity and intended-domain verification for `lemma_3_1`, `theorem_2_1`,
  `theorem_2_2`, `theorem_6_1`, and `theorem_6_2` of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09537

open Filter Set Topology

/-- The closed convex half-plane $C = \{x \in \mathbb{R}^2 \mid 0 \le x_0\}$. -/
def exHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}

/-- Definitional equality for `exHalfPlane`. -/
theorem exHalfPlane_def :
    exHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := by rfl

/-- Membership characterization for `exHalfPlane`. -/
@[simp, grind =]
theorem mem_exHalfPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exHalfPlane ↔ 0 ≤ x 0 := Iff.rfl

/-- The half-plane $C$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_exHalfPlane : IsClosed exHalfPlane := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  exact isClosed_Ici.preimage hcont

/-- The half-plane $C$ is convex in $\mathbb{R}^2$. -/
theorem convex_exHalfPlane : Convex ℝ exHalfPlane := by
  intro x hx y hy a b ha hb _
  rw [mem_exHalfPlane_iff] at hx hy ⊢
  change 0 ≤ a * x 0 + b * y 0
  positivity

/-- Closed-ball intersections $\overline{B}(0, R) \cap C$ with the half-plane $C$ are compact for
every $R \in \mathbb{R}$ (in particular verifying Assumption (A1) for all $R > 0$). -/
theorem isCompact_closedBall_exHalfPlane (R : ℝ) :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ exHalfPlane) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).inter_right isClosed_exHalfPlane

/-- Orthogonal projection $(x_0, x_1) \mapsto (0, x_1)$ onto the vertical axis in
$\mathbb{R}^2$. -/
def exProj0 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else x 1)

/-- Definitional equality for `exProj0`. -/
theorem exProj0_def (x : EuclideanSpace ℝ (Fin 2)) :
    exProj0 x = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else x 1) := by rfl

/-- Orthogonal projection $(x_0, x_1) \mapsto (x_0, 0)$ onto the horizontal axis in
$\mathbb{R}^2$. -/
def exProj1 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0)

/-- Definitional equality for `exProj1`. -/
theorem exProj1_def (x : EuclideanSpace ℝ (Fin 2)) :
    exProj1 x = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0) := by rfl

/-- First coordinate of `exProj0 x`. -/
@[simp]
theorem exProj0_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : exProj0 x 0 = 0 := by rfl

/-- Second coordinate of `exProj0 x`. -/
@[simp]
theorem exProj0_apply_one (x : EuclideanSpace ℝ (Fin 2)) : exProj0 x 1 = x 1 := by rfl

/-- First coordinate of `exProj1 x`. -/
@[simp]
theorem exProj1_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : exProj1 x 0 = x 0 := by rfl

/-- Second coordinate of `exProj1 x`. -/
@[simp]
theorem exProj1_apply_one (x : EuclideanSpace ℝ (Fin 2)) : exProj1 x 1 = 0 := by rfl

private lemma isNonexpansiveOn_exProj0 : IsNonexpansiveOn exHalfPlane exProj0 := by
  intro x _ y _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, exProj0_apply_zero, exProj0_apply_one, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  linarith [sq_nonneg ‖x 0 - y 0‖]

private lemma isNonexpansiveOn_exProj1 : IsNonexpansiveOn exHalfPlane exProj1 := by
  intro x _ y _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, exProj1_apply_zero, exProj1_apply_one, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  linarith [sq_nonneg ‖x 1 - y 1‖]

/-- Two-operator paracontracting family on $\mathbb{R}^2$: $T_0(x_0, x_1) = (\frac{1}{2} x_0, x_1)$
and $T_1(x_0, x_1) = (x_0, \frac{1}{2} x_1)$. -/
noncomputable def exOp (i : Fin 2) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then krasnoselskiiAvg (1 / 2) exProj0 else krasnoselskiiAvg (1 / 2) exProj1

/-- Definitional equality for `exOp`. -/
theorem exOp_def (i : Fin 2) :
    exOp i =
      if i = 0 then krasnoselskiiAvg (1 / 2) exProj0 else krasnoselskiiAvg (1 / 2) exProj1 := by
  rfl

/-- Function-level equality for `exOp 0`. -/
@[simp]
theorem exOp_zero_eq : exOp 0 = krasnoselskiiAvg (1 / 2) exProj0 := by rfl

/-- Function-level equality for `exOp 1`. -/
@[simp]
theorem exOp_one_eq : exOp 1 = krasnoselskiiAvg (1 / 2) exProj1 := by rfl

/-- First coordinate of `exOp 0 x`. -/
theorem exOp_zero_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    exOp 0 x 0 = (1 / 2 : ℝ) * x 0 := by
  rw [exOp_zero_eq, krasnoselskiiAvg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, exProj0_apply_zero]
  ring

/-- Second coordinate of `exOp 0 x`. -/
theorem exOp_zero_apply_one (x : EuclideanSpace ℝ (Fin 2)) : exOp 0 x 1 = x 1 := by
  rw [exOp_zero_eq, krasnoselskiiAvg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, exProj0_apply_one]
  ring

/-- First coordinate of `exOp 1 x`. -/
theorem exOp_one_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : exOp 1 x 0 = x 0 := by
  rw [exOp_one_eq, krasnoselskiiAvg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, exProj1_apply_zero]
  ring

/-- Second coordinate of `exOp 1 x`. -/
theorem exOp_one_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    exOp 1 x 1 = (1 / 2 : ℝ) * x 1 := by
  rw [exOp_one_eq, krasnoselskiiAvg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, exProj1_apply_one]
  ring

/-- The two operators `exOp 0` and `exOp 1` are distinct. -/
theorem exOp_zero_ne_one : exOp 0 ≠ exOp 1 := by
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  have h0 : exOp 0 x 0 = exOp 1 x 0 := congrArg (fun f ↦ f x 0) h
  rw [exOp_zero_apply_zero, exOp_one_apply_zero] at h0
  have hx0 : x 0 = 1 := rfl
  rw [hx0] at h0
  norm_num at h0

/-- Both operators in `exOp` map the half-plane `exHalfPlane` into itself. -/
theorem mapsTo_exOp (i : Fin 2) : MapsTo (exOp i) exHalfPlane exHalfPlane := by
  fin_cases i
  · intro x hx
    rw [mem_exHalfPlane_iff] at hx ⊢
    change 0 ≤ exOp 0 x 0
    rw [exOp_zero_apply_zero]
    linarith
  · intro x hx
    rw [mem_exHalfPlane_iff] at hx ⊢
    change 0 ≤ exOp 1 x 0
    rw [exOp_one_apply_zero]
    exact hx

/-- Both operators in `exOp` are continuous on `exHalfPlane`. -/
theorem continuousOn_exOp (i : Fin 2) : ContinuousOn (exOp i) exHalfPlane := by
  fin_cases i
  · change ContinuousOn (exOp 0) exHalfPlane
    rw [exOp_zero_eq]
    exact (isNonexpansiveOn_exProj0.krasnoselskiiAvg (t := 1 / 2) (by norm_num)).continuousOn
  · change ContinuousOn (exOp 1) exHalfPlane
    rw [exOp_one_eq]
    exact (isNonexpansiveOn_exProj1.krasnoselskiiAvg (t := 1 / 2) (by norm_num)).continuousOn

/-- Both operators in `exOp` are paracontracting on `exHalfPlane` (Assumption (A2)). -/
theorem isParacontractingOn_exOp (i : Fin 2) : IsParacontractingOn exHalfPlane (exOp i) := by
  fin_cases i
  · change IsParacontractingOn exHalfPlane (exOp 0)
    rw [exOp_zero_eq]
    exact isNonexpansiveOn_exProj0.isParacontractingOn_krasnoselskiiAvg (t := 1 / 2) (by norm_num)
  · change IsParacontractingOn exHalfPlane (exOp 1)
    rw [exOp_one_eq]
    exact isNonexpansiveOn_exProj1.isParacontractingOn_krasnoselskiiAvg (t := 1 / 2) (by norm_num)

/-- The common fixed-point set $\overline{F}(T)$ of `exOp` on `exHalfPlane` is $\{0\}$. -/
theorem commonFixedPointsOn_exOp :
    commonFixedPointsOn exHalfPlane exOp = {(0 : EuclideanSpace ℝ (Fin 2))} := by
  ext z
  simp only [mem_commonFixedPointsOn_iff, Fin.forall_fin_two, mem_singleton_iff]
  constructor
  · rintro ⟨_, hz0, hz1⟩
    have h0 : exOp 0 z 0 = z 0 := congrArg (fun v ↦ v 0) hz0
    have h1 : exOp 1 z 1 = z 1 := congrArg (fun v ↦ v 1) hz1
    rw [exOp_zero_apply_zero] at h0
    rw [exOp_one_apply_one] at h1
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨by simp [mem_exHalfPlane_iff], ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Non-constant upper semicontinuous selector $\phi(x_0, x_1)$ choosing $\{0\}$ when $x_1 < x_0$,
$\{1\}$ when $x_0 < x_1$, and $\{0, 1\}$ along the diagonal $x_0 = x_1$. -/
noncomputable def exSelector (x : EuclideanSpace ℝ (Fin 2)) : Finset (Fin 2) :=
  if x 1 < x 0 then {0} else if x 0 < x 1 then {1} else {0, 1}

/-- Definitional equality for `exSelector`. -/
theorem exSelector_def (x : EuclideanSpace ℝ (Fin 2)) :
    exSelector x = if x 1 < x 0 then {0} else if x 0 < x 1 then {1} else {0, 1} := by rfl

/-- Evaluation of `exSelector` when $x_1 < x_0$. -/
theorem exSelector_of_lt {x : EuclideanSpace ℝ (Fin 2)} (h : x 1 < x 0) :
    exSelector x = {0} := by
  rw [exSelector_def]
  simp [h]

/-- Evaluation of `exSelector` when $x_0 < x_1$. -/
theorem exSelector_of_gt {x : EuclideanSpace ℝ (Fin 2)} (h : x 0 < x 1) :
    exSelector x = {1} := by
  rw [exSelector_def]
  simp [h, not_lt.mpr h.le]

/-- Evaluation of `exSelector` along the diagonal $x_0 = x_1$. -/
theorem exSelector_of_eq {x : EuclideanSpace ℝ (Fin 2)} (h : x 0 = x 1) :
    exSelector x = {0, 1} := by
  rw [exSelector_def]
  simp [h]

/-- The selector `exSelector` is nonempty everywhere on $\mathbb{R}^2$. -/
theorem nonempty_exSelector (x : EuclideanSpace ℝ (Fin 2)) : (exSelector x).Nonempty := by
  rw [exSelector_def]
  split_ifs <;> simp

/-- The selector `exSelector` satisfies Assumption (A3) on `exHalfPlane`. -/
theorem isSelectorUpperSemicontinuousOn_exSelector :
    IsSelectorUpperSemicontinuousOn exHalfPlane exSelector := by
  intro x _
  by_cases hlt : x 1 < x 0
  · refine ⟨(x 0 - x 1) / 3, by linarith, fun y hy ↦ ?_⟩
    have hdist : ‖y - x‖ ≤ (x 0 - x 1) / 3 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hy.1
    have h0 : |y 0 - x 0| ≤ (x 0 - x 1) / 3 :=
      ((PiLp.norm_apply_le (y - x) 0 : ‖y 0 - x 0‖ ≤ ‖y - x‖)).trans hdist
    have h1 : |y 1 - x 1| ≤ (x 0 - x 1) / 3 :=
      ((PiLp.norm_apply_le (y - x) 1 : ‖y 1 - x 1‖ ≤ ‖y - x‖)).trans hdist
    obtain ⟨h0l, _⟩ := abs_le.mp h0
    obtain ⟨_, h1r⟩ := abs_le.mp h1
    have hylt : y 1 < y 0 := by linarith
    rw [exSelector_of_lt hlt, exSelector_of_lt hylt]
  · by_cases hgt : x 0 < x 1
    · refine ⟨(x 1 - x 0) / 3, by linarith, fun y hy ↦ ?_⟩
      have hdist : ‖y - x‖ ≤ (x 1 - x 0) / 3 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hy.1
      have h0 : |y 0 - x 0| ≤ (x 1 - x 0) / 3 :=
        ((PiLp.norm_apply_le (y - x) 0 : ‖y 0 - x 0‖ ≤ ‖y - x‖)).trans hdist
      have h1 : |y 1 - x 1| ≤ (x 1 - x 0) / 3 :=
        ((PiLp.norm_apply_le (y - x) 1 : ‖y 1 - x 1‖ ≤ ‖y - x‖)).trans hdist
      obtain ⟨_, h0r⟩ := abs_le.mp h0
      obtain ⟨h1l, _⟩ := abs_le.mp h1
      have hygt : y 0 < y 1 := by linarith
      rw [exSelector_of_gt hgt, exSelector_of_gt hygt]
    · have heq : x 0 = x 1 := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
      refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
      rw [exSelector_of_eq heq]
      intro i _
      fin_cases i <;> simp

/-- The selector `exSelector` is genuinely non-constant on `exHalfPlane`. -/
theorem exSelector_nonconst :
    ∃ x ∈ exHalfPlane, ∃ y ∈ exHalfPlane, exSelector x ≠ exSelector y := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
  refine ⟨x, by simp [x], y, by simp [y], ?_⟩
  rw [exSelector_of_lt (by simp [x]), exSelector_of_gt (by simp [y])]
  decide

/-- Strict separation of fixed-point sets: $\overline{F}(T) = \{0\}$ is strictly contained in
$F(T)$ because $(0, -1) \in F(T) \setminus \overline{F}(T)$. -/
theorem strict_commonFixedPointsOn_ssubset_unionFixedPointsOn :
    commonFixedPointsOn exHalfPlane exOp ⊂ unionFixedPointsOn exHalfPlane exOp exSelector := by
  refine ⟨commonFixedPointsOn_subset_unionFixedPointsOn fun z _ ↦ nonempty_exSelector z, ?_⟩
  intro hsub
  let z_weak : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else -1)
  have hmem_weak : z_weak ∈ unionFixedPointsOn exHalfPlane exOp exSelector := by
    refine ⟨by simp [z_weak, mem_exHalfPlane_iff], 0, ?_, ?_⟩
    · rw [exSelector_of_lt (by simp [z_weak])]
      simp
    · ext i
      fin_cases i
      · change exOp 0 z_weak 0 = z_weak 0
        rw [exOp_zero_apply_zero]
        change (1 / 2 : ℝ) * 0 = 0
        norm_num
      · change exOp 0 z_weak 1 = z_weak 1
        rw [exOp_zero_apply_one]
  have hmem_common := hsub hmem_weak
  rw [commonFixedPointsOn_exOp, mem_singleton_iff] at hmem_common
  have h1 : z_weak 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v ↦ v 1) hmem_common
  simp [z_weak] at h1

/-- Concrete union-operator orbit $x_t = (2^{1-t}, -1)$ in the half-plane `exHalfPlane`, starting
at $(2, -1)$ and converging to the weak fixed point $(0, -1) \in F(T) \setminus \overline{F}(T)$. -/
noncomputable def exSeq (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) * (1 / 2 : ℝ) ^ t else -1)

/-- Definitional equality for `exSeq`. -/
theorem exSeq_def (t : ℕ) :
    exSeq t =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) * (1 / 2 : ℝ) ^ t else -1) := by
  rfl

/-- First coordinate of `exSeq t`. -/
@[simp]
theorem exSeq_apply_zero (t : ℕ) : exSeq t 0 = (2 : ℝ) * (1 / 2 : ℝ) ^ t := by rfl

/-- Second coordinate of `exSeq t`. -/
@[simp]
theorem exSeq_apply_one (t : ℕ) : exSeq t 1 = -1 := by rfl

/-- Concrete Krasnoselskii--Mann union orbit $x_t = (2 \cdot (3/4)^t, -1)$ with $\lambda_t = 1/2$
and $\kappa = 1/4$. -/
noncomputable def exKMSeq (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) * (3 / 4 : ℝ) ^ t else -1)

/-- Definitional equality for `exKMSeq`. -/
theorem exKMSeq_def (t : ℕ) :
    exKMSeq t =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) * (3 / 4 : ℝ) ^ t else -1) := by
  rfl

/-- First coordinate of `exKMSeq t`. -/
@[simp]
theorem exKMSeq_apply_zero (t : ℕ) : exKMSeq t 0 = (2 : ℝ) * (3 / 4 : ℝ) ^ t := by rfl

/-- Second coordinate of `exKMSeq t`. -/
@[simp]
theorem exKMSeq_apply_one (t : ℕ) : exKMSeq t 1 = -1 := by rfl

/-- Full intended-domain witness verifying all hypotheses and conclusions of `lemma_3_1` on
`exHalfPlane`, `exOp`, and `exSeq 0` with $\theta = z_* = 0$, $M = 3$, and $\varepsilon = 1/4$,
together with the non-vacuous strict-descent trigger at `exSeq 0`. -/
theorem exists_intended_witness_lemma_3_1 :
    ∃ δ > 0,
      (∀ s : Fin 2, ∀ x ∈ exHalfPlane ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3,
        (1 / 4 : ℝ) < dist x (exOp s x) →
          dist (0 : EuclideanSpace ℝ (Fin 2)) (exOp s x) ≤ dist 0 x - δ) ∧
      exSeq 0 ∈ exHalfPlane ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 ∧
      (1 / 4 : ℝ) < dist (exSeq 0) (exOp 0 (exSeq 0)) ∧
      dist (0 : EuclideanSpace ℝ (Fin 2)) (exOp 0 (exSeq 0)) ≤ dist 0 (exSeq 0) - δ := by
  have hz_common : (0 : EuclideanSpace ℝ (Fin 2)) ∈ commonFixedPointsOn exHalfPlane exOp := by
    rw [commonFixedPointsOn_exOp]
    exact mem_singleton 0
  obtain ⟨δ, hδ_pos, hδ⟩ := lemma_3_1 (fun R _ ↦ isCompact_closedBall_exHalfPlane R)
    continuousOn_exOp isParacontractingOn_exOp (M := 3) (ε := 1 / 4) (by norm_num) (by norm_num)
    hz_common.1 hz_common.2
  have hx0_mem : exSeq 0 ∈ exHalfPlane ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    refine ⟨?_, ?_⟩
    · rw [mem_exHalfPlane_iff, exSeq_apply_zero]
      positivity
    · rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, exSeq_apply_zero, exSeq_apply_one]
      norm_num
  have hstep_gt : (1 / 4 : ℝ) < dist (exSeq 0) (exOp 0 (exSeq 0)) := by
    rw [dist_eq_norm, ← sq_lt_sq₀ (by norm_num) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, exOp_zero_apply_zero, exOp_zero_apply_one,
      exSeq_apply_zero, exSeq_apply_one]
    norm_num
  exact ⟨δ, hδ_pos, hδ, hx0_mem, hstep_gt, hδ 0 (exSeq 0) hx0_mem hstep_gt⟩

/-- Full intended-domain witness verifying all hypotheses and conclusions of `theorem_2_1` and
`theorem_2_2` simultaneously on `exHalfPlane`, `exOp`, `exSelector`, and `exSeq`. -/
theorem exists_intended_witness_metric_iteration :
    ∃ (x_star : EuclideanSpace ℝ (Fin 2)) (Q t₀ : ℕ),
      x_star ∈ unionFixedPointsOn exHalfPlane exOp exSelector ∧
      x_star ∉ commonFixedPointsOn exHalfPlane exOp ∧
      exSeq 0 ≠ exSeq 1 ∧
      1 ≤ Q ∧ 1 ≤ t₀ ∧
      (∀ t, dist (exSeq t) 0 ≤ 3 * 3) ∧
      Set.encard {t : ℕ | (1 / 4 : ℝ) < dist (exSeq t) (exSeq (t + 1))} ≤ (Q : ℕ∞) ∧
      Tendsto (fun t ↦ dist (exSeq t) (exSeq (t + 1))) atTop (𝓝 0) ∧
      Tendsto exSeq atTop (𝓝 x_star) ∧
      (∀ t ≥ t₀, exSelector (exSeq t) ⊆ exSelector x_star) ∧
      ∀ t ≥ t₀, ∀ i ∈ exSelector (exSeq t),
        exSeq (t + 1) = exOp i (exSeq t) → exOp i x_star = x_star := by
  have hF_bar : (commonFixedPointsOn exHalfPlane exOp).Nonempty := by
    rw [commonFixedPointsOn_exOp]
    exact ⟨0, mem_singleton 0⟩
  have hF_ball : (commonFixedPointsOn exHalfPlane exOp ∩ Metric.closedBall 0 3).Nonempty := by
    rw [commonFixedPointsOn_exOp]
    exact ⟨0, mem_singleton 0, Metric.mem_closedBall_self (by norm_num)⟩
  have hx_mem : ∀ t, exSeq t ∈ exHalfPlane := fun t ↦ by
    rw [mem_exHalfPlane_iff, exSeq_apply_zero]
    positivity
  have hx0 : dist (exSeq 0) 0 ≤ 3 := by
    rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, exSeq_apply_zero, exSeq_apply_one]
    norm_num
  have hx_ne : exSeq 0 ≠ exSeq 1 := by
    intro h
    have h0 : exSeq 0 0 = exSeq 1 0 := congrArg (fun v ↦ v 0) h
    rw [exSeq_apply_zero, exSeq_apply_zero] at h0
    norm_num at h0
  have hx_step : ∀ t, exSeq (t + 1) ∈ unionOperator exOp exSelector (exSeq t) := fun t ↦ by
    have hlt : exSeq t 1 < exSeq t 0 := by
      rw [exSeq_apply_zero, exSeq_apply_one]
      have hpos : (0 : ℝ) < (2 : ℝ) * (1 / 2 : ℝ) ^ t := by positivity
      linarith
    have hmem0 : (0 : Fin 2) ∈ exSelector (exSeq t) := by
      rw [exSelector_of_lt hlt]
      simp
    refine mem_unionOperator_iff.mpr ⟨0, hmem0, ?_⟩
    ext i
    fin_cases i
    · change exOp 0 (exSeq t) 0 = exSeq (t + 1) 0
      rw [exOp_zero_apply_zero, exSeq_apply_zero, exSeq_apply_zero]
      ring
    · change exOp 0 (exSeq t) 1 = exSeq (t + 1) 1
      rw [exOp_zero_apply_one, exSeq_apply_one, exSeq_apply_one]
  obtain ⟨Q, hQ1, h21⟩ := theorem_2_1 (fun R _ ↦ isCompact_closedBall_exHalfPlane R)
    continuousOn_exOp isParacontractingOn_exOp exSelector (M := 3) (ε := 1 / 4) (by norm_num)
    (by norm_num) hF_ball
  obtain ⟨hbound, hcard, hdiff⟩ := h21 exSeq hx_mem hx0 hx_step
  obtain ⟨x_star, hx_starC, t₀, ht₀, htend, hstab⟩ := theorem_2_2
    (fun R _ ↦ isCompact_closedBall_exHalfPlane R) continuousOn_exOp isParacontractingOn_exOp
    isSelectorUpperSemicontinuousOn_exSelector hF_bar hx_mem hx_step
  obtain ⟨hsub0, hact0⟩ := hstab t₀ le_rfl
  obtain ⟨i₀, hi₀, heq₀⟩ := mem_unionOperator_iff.mp (hx_step t₀)
  have hx_weak : x_star ∈ unionFixedPointsOn exHalfPlane exOp exSelector :=
    ⟨hx_starC, i₀, hsub0 hi₀, hact0 i₀ hi₀ heq₀.symm⟩
  have hx_not_common : x_star ∉ commonFixedPointsOn exHalfPlane exOp := by
    rw [commonFixedPointsOn_exOp, mem_singleton_iff]
    intro h0
    have h1_lim : Tendsto (fun t ↦ exSeq t 1) atTop (𝓝 (x_star 1)) :=
      (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp htend
    have h1_const : (fun t ↦ exSeq t 1) = fun _ ↦ (-1 : ℝ) := funext fun _ ↦ rfl
    rw [h1_const, h0] at h1_lim
    have h_eq : (-1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      tendsto_nhds_unique tendsto_const_nhds h1_lim
    norm_num at h_eq
  exact ⟨x_star, Q, t₀, hx_weak, hx_not_common, hx_ne, hQ1, ht₀, hbound, hcard, hdiff, htend,
    fun t ht ↦ (hstab t ht).1, fun t ht ↦ (hstab t ht).2⟩

/-- Full intended-domain witness verifying all hypotheses and conclusions of `theorem_6_1` and
`theorem_6_2` simultaneously on `exHalfPlane`, `exOp`, `exSelector`, and `exKMSeq`. -/
theorem exists_intended_witness_km_iteration :
    ∃ (x_star : EuclideanSpace ℝ (Fin 2)) (Q t₀ : ℕ),
      x_star ∈ unionFixedPointsOn exHalfPlane exOp exSelector ∧
      x_star ∉ commonFixedPointsOn exHalfPlane exOp ∧
      exKMSeq 0 ≠ exKMSeq 1 ∧
      1 ≤ Q ∧ 1 ≤ t₀ ∧
      (∀ t, ‖exKMSeq t - 0‖ ≤ 3 * 3) ∧
      Set.encard {t : ℕ | (1 / 4 : ℝ) < ‖exKMSeq t - exKMSeq (t + 1)‖} ≤ (Q : ℕ∞) ∧
      Tendsto (fun t ↦ ‖exKMSeq t - exKMSeq (t + 1)‖) atTop (𝓝 0) ∧
      Tendsto exKMSeq atTop (𝓝 x_star) ∧
      (∀ t ≥ t₀, exSelector (exKMSeq t) ⊆ exSelector x_star) ∧
      ∀ t ≥ t₀, ∀ i ∈ exSelector (exKMSeq t),
        exKMSeq (t + 1) = krasnoselskiiAvg (1 / 2) (exOp i) (exKMSeq t) →
          exOp i x_star = x_star := by
  have hF_bar : (commonFixedPointsOn exHalfPlane exOp).Nonempty := by
    rw [commonFixedPointsOn_exOp]
    exact ⟨0, mem_singleton 0⟩
  have hF_ball : (commonFixedPointsOn exHalfPlane exOp ∩ Metric.closedBall 0 3).Nonempty := by
    rw [commonFixedPointsOn_exOp]
    exact ⟨0, mem_singleton 0, Metric.mem_closedBall_self (by norm_num)⟩
  let lam : ℕ → ℝ := fun _ ↦ 1 / 2
  have hκ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
  have hlam : ∀ t, lam t ∈ Set.Ioo (1 / 4 : ℝ) (1 - 1 / 4) := fun _ ↦ by dsimp [lam]; norm_num
  have hx_mem : ∀ t, exKMSeq t ∈ exHalfPlane := fun t ↦ by
    rw [mem_exHalfPlane_iff, exKMSeq_apply_zero]
    positivity
  have hx0 : ‖exKMSeq 0 - 0‖ ≤ 3 := by
    rw [sub_zero, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, exKMSeq_apply_zero, exKMSeq_apply_one]
    norm_num
  have hx_ne : exKMSeq 0 ≠ exKMSeq 1 := by
    intro h
    have h0 : exKMSeq 0 0 = exKMSeq 1 0 := congrArg (fun v ↦ v 0) h
    rw [exKMSeq_apply_zero, exKMSeq_apply_zero] at h0
    norm_num at h0
  have hx_step : ∀ t, exKMSeq (t + 1) ∈ krasnoselskiiAvgSet (lam t) exOp exSelector (exKMSeq t) :=
    fun t ↦ by
      have hlt : exKMSeq t 1 < exKMSeq t 0 := by
        rw [exKMSeq_apply_zero, exKMSeq_apply_one]
        have hpos : (0 : ℝ) < (2 : ℝ) * (3 / 4 : ℝ) ^ t := by positivity
        linarith
      have hmem0 : (0 : Fin 2) ∈ exSelector (exKMSeq t) := by
        rw [exSelector_of_lt hlt]
        simp
      refine mem_krasnoselskiiAvgSet_iff.mpr ⟨0, hmem0, ?_⟩
      ext i
      fin_cases i
      · change krasnoselskiiAvg (lam t) (exOp 0) (exKMSeq t) 0 = exKMSeq (t + 1) 0
        rw [krasnoselskiiAvg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, exOp_zero_apply_zero, exKMSeq_apply_zero, exKMSeq_apply_zero]
        dsimp only [lam]
        ring
      · change krasnoselskiiAvg (lam t) (exOp 0) (exKMSeq t) 1 = exKMSeq (t + 1) 1
        rw [krasnoselskiiAvg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, exOp_zero_apply_one, exKMSeq_apply_one, exKMSeq_apply_one]
        dsimp only [lam]
        ring
  obtain ⟨Q, hQ1, h61⟩ := theorem_6_1 (fun R _ ↦ isCompact_closedBall_exHalfPlane R)
    continuousOn_exOp isParacontractingOn_exOp exSelector hκ (M := 3) (ε := 1 / 4) (by norm_num)
    (by norm_num) hF_ball
  obtain ⟨hbound, hcard, hdiff⟩ := h61 lam exKMSeq hlam hx_mem hx0 hx_step
  obtain ⟨x_star, hx_starC, t₀, ht₀, htend, hstab⟩ := theorem_6_2
    (fun R _ ↦ isCompact_closedBall_exHalfPlane R) continuousOn_exOp isParacontractingOn_exOp
    isSelectorUpperSemicontinuousOn_exSelector hF_bar hκ hlam hx_mem hx_step
  obtain ⟨hsub0, hact0⟩ := hstab t₀ le_rfl
  obtain ⟨i₀, hi₀, heq₀⟩ := mem_krasnoselskiiAvgSet_iff.mp (hx_step t₀)
  have hx_weak : x_star ∈ unionFixedPointsOn exHalfPlane exOp exSelector :=
    ⟨hx_starC, i₀, hsub0 hi₀, hact0 i₀ hi₀ heq₀.symm⟩
  have hx_not_common : x_star ∉ commonFixedPointsOn exHalfPlane exOp := by
    rw [commonFixedPointsOn_exOp, mem_singleton_iff]
    intro h0
    have h1_lim : Tendsto (fun t ↦ exKMSeq t 1) atTop (𝓝 (x_star 1)) :=
      (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp htend
    have h1_const : (fun t ↦ exKMSeq t 1) = fun _ ↦ (-1 : ℝ) := funext fun _ ↦ rfl
    rw [h1_const, h0] at h1_lim
    have h_eq : (-1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      tendsto_nhds_unique tendsto_const_nhds h1_lim
    norm_num at h_eq
  exact ⟨x_star, Q, t₀, hx_weak, hx_not_common, hx_ne, hQ1, ht₀, hbound, hcard, hdiff, htend,
    fun t ht ↦ (hstab t ht).1, fun t ht ↦ (hstab t ht).2⟩

end Papers.arxiv_2304_09537
