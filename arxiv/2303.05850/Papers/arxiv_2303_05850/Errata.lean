module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05850.Defs
public import Papers.arxiv_2303_05850.ExamplesPlanarUC

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Discrepancy Counterexamples (`arXiv:2303.05850v2`)

This module provides compiling Lean 4 counterexamples on genuine carriers for the two remaining
compiled-source statement discrepancies in Zhelinski and Zlatanov
(`Annual_FMI_Zhelinski-Zlatanov-revised.tex`, `arXiv:2303.05850v2`).
In `arXiv:2303.05850v2`, the authors fixed Lemma 7 (`\label{Lemma:7}`, L125–134), Example 28
(`\label{Example:28}`, L399–413), Theorem 30 (`\label{Theorem:30}` via Definition 19a $RUC^*$,
L274–286, 442–444), and Lemma 34 (`\label{Lemma:34}`, L611–620); the $BUC \not\implies UC^*$
separation for Definition 19 vs. Definition 19a appears in `ExamplesHyperbola.lean`.

## Main declarations

- `example16_orientation_erratum`, `example16_AB_right_seq_not_tendsto`: summary linking
  `not_hasUC_ex16_BC_linfty` (counterexample to `(B, C)` having $UC$ in
  $(\mathbb{R}^2, \|\cdot\|_\infty)$ at `\label{Example:16}`,
  `Annual_FMI_Zhelinski-Zlatanov-revised.tex:225-238`) with the true orientation
  `hasUC_ex16_CB_linfty`, plus a counterexample showing minimizing sequences
  $(a_n, b_n) \in A \times B$ need not satisfy $b_n \to (2, 0)$.
- `Errata48Plane`, `mkErrata48`, `instCompleteSpaceErrata48Plane`,
  `theorem48_chord_direction_counterexample`, `not_theorem48_literal`: explicit
  two-dimensional real Banach space counterexample and universal disproof showing that
  `\label{Theorem:48}` (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:977-985`) yields uniform
  convexity along midpoints collinear with $p$ (`exists_midpoint_lt_of_hasUC_closedBall_dir`)
  rather than along chords parallel to $p / \|p\|$ (`IsUniformlyConvexInDirection`).

## Source correspondence

- `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`):
  - `\label{Example:16}` (Figure 2, lines 225–238): `example16_orientation_erratum`,
    `example16_AB_right_seq_not_tendsto`.
  - `\label{Theorem:48}` (lines 977–985): `Errata48Plane`, `mkErrata48`,
    `instCompleteSpaceErrata48Plane`, `theorem48_chord_direction_counterexample`,
    `not_theorem48_literal`.

## Source discrepancies

Documented in `Papers/arxiv_2303_05850/README.md` (`## Formalization Notes` and
`## Refuted Key Results`).
-/

@[expose] public section

namespace Papers.arxiv_2303_05850

open Filter Metric Set
open scoped Topology

section Example16Discrepancy

/-- **Discrepancy 1 (`\label{Example:16}`, Figure 2,
`Annual_FMI_Zhelinski-Zlatanov-revised.tex:225-238`, `arXiv:2303.05850v2`)**: in
$(\mathbb{R}^2, \|\cdot\|_\infty)$, `(ex16SetB ⊤, ex16SetC ⊤)` fails property $UC$, whereas the
reversed pair `(ex16SetC ⊤, ex16SetB ⊤)` satisfies property $UC$. -/
theorem example16_orientation_erratum :
    ¬ HasUC (ex16SetB ⊤) (ex16SetC ⊤) ∧ HasUC (ex16SetC ⊤) (ex16SetB ⊤) :=
  ⟨not_hasUC_ex16_BC_linfty, hasUC_ex16_CB_linfty⟩

/-- **Discrepancy 1b (`\label{Example:16}`, Figure 2,
`Annual_FMI_Zhelinski-Zlatanov-revised.tex:225-238`, `arXiv:2303.05850v2`)**: in
$(\mathbb{R}^2, \|\cdot\|_\infty)$, minimizing sequences $(a_n, b_n) \in A \times B$ with
$\|a_n - b_n\|_\infty \to \mathrm{dist}(A, B) = 1$ need not satisfy $b_n \to (2, 0)$
(witnessed by $a_n = (1, 0)$ and $b_n = (2, 1)$), although $(A, B)$ still satisfies $UC$. -/
theorem example16_AB_right_seq_not_tendsto :
    let a : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ WithLp.toLp ⊤ ![(1 : ℝ), 0]
    let b : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ WithLp.toLp ⊤ ![(2 : ℝ), 1]
    (∀ n, a n ∈ ex16SetA ⊤) ∧ (∀ n, b n ∈ ex16SetB ⊤) ∧
      Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 (setDist (ex16SetA ⊤) (ex16SetB ⊤))) ∧
      ¬ Tendsto b atTop (𝓝 (WithLp.toLp ⊤ ![(2 : ℝ), 0])) := by
  intro a b
  refine ⟨fun _ ↦ mem_ex16SetA_iff.mpr (by simp [a]),
    fun _ ↦ mem_ex16SetB_iff.mpr (by simp [b]; norm_num), ?_, ?_⟩
  · have hdist : ∀ n, dist (a n) (b n) = 1 := fun n ↦ by
      rw [dist_eq_norm, PiLp.norm_eq_ciSup]
      apply le_antisymm
      · exact ciSup_le fun i ↦ by fin_cases i <;> simp [a, b]; norm_num
      · exact (by simp [a, b]; norm_num : (1 : ℝ) ≤ ‖(a n - b n).ofLp 0‖).trans
          (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ ‖(a n - b n).ofLp i‖)) 0)
    simp only [hdist, setDist_ex16_AB_linfty, tendsto_const_nhds]
  · intro hlim
    have heq := tendsto_nhds_unique (tendsto_const_nhds (x := WithLp.toLp ⊤ ![(2 : ℝ), 1])) hlim
    have h1 := congrArg (fun u : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ u.ofLp 1) heq
    norm_num at h1

end Example16Discrepancy

section Theorem48Discrepancy

/-- Two-dimensional coordinate carrier for the counterexample to the literal chord-direction
statement of `\label{Theorem:48}`, equipped with the norm whose closed unit ball is
$\{(u, v) \in \mathbb{R}^2 : |v| \le 1 \text{ and } |u| + \frac{1}{2} v^2 \le 1\}$. -/
@[ext]
structure Errata48Plane where
  /-- First coordinate. -/
  fst : ℝ
  /-- Second coordinate. -/
  snd : ℝ

/-- Constructor for points in `Errata48Plane`. -/
def mkErrata48 (u v : ℝ) : Errata48Plane := ⟨u, v⟩

@[simp] lemma fst_mkErrata48 (u v : ℝ) : (mkErrata48 u v).fst = u := rfl
@[simp] lemma snd_mkErrata48 (u v : ℝ) : (mkErrata48 u v).snd = v := rfl

instance instZeroErrata48Plane : Zero Errata48Plane := ⟨⟨0, 0⟩⟩
instance instAddErrata48Plane : Add Errata48Plane := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNegErrata48Plane : Neg Errata48Plane := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSubErrata48Plane : Sub Errata48Plane := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instSMulNatErrata48Plane : SMul ℕ Errata48Plane := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instSMulIntErrata48Plane : SMul ℤ Errata48Plane := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instSMulRealErrata48Plane : SMul ℝ Errata48Plane := ⟨fun c x ↦ ⟨c * x.fst, c * x.snd⟩⟩

@[simp] lemma fst_zero_errata48 : (0 : Errata48Plane).fst = 0 := rfl
@[simp] lemma snd_zero_errata48 : (0 : Errata48Plane).snd = 0 := rfl
@[simp] lemma fst_add_errata48 (x y : Errata48Plane) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma snd_add_errata48 (x y : Errata48Plane) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma fst_neg_errata48 (x : Errata48Plane) : (-x).fst = -x.fst := rfl
@[simp] lemma snd_neg_errata48 (x : Errata48Plane) : (-x).snd = -x.snd := rfl
@[simp] lemma fst_sub_errata48 (x y : Errata48Plane) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma snd_sub_errata48 (x y : Errata48Plane) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma fst_smul_errata48 (c : ℝ) (x : Errata48Plane) : (c • x).fst = c * x.fst := rfl
@[simp] lemma snd_smul_errata48 (c : ℝ) (x : Errata48Plane) : (c • x).snd = c * x.snd := rfl

instance instAddCommGroupErrata48Plane : AddCommGroup Errata48Plane where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> change (0 : ℕ) • _ = _ <;> simp
  nsmul_succ n x := by
    ext <;> change (n + 1) • _ = n • _ + _ <;> rw [add_nsmul, one_nsmul]
  zsmul n x := n • x
  zsmul_zero' x := by ext <;> change (0 : ℤ) • _ = _ <;> simp
  zsmul_succ' n x := by
    ext <;> change (n.succ : ℤ) • _ = (n : ℤ) • _ + _ <;> rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext <;> change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _) <;>
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance instModuleRealErrata48Plane : Module ℝ Errata48Plane where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- Norm function on `Errata48Plane` whose closed unit ball is
$\{(u, v) : |v| \le 1 \text{ and } |u| + \frac{1}{2} v^2 \le 1\}$. -/
noncomputable def errata48Norm (x : Errata48Plane) : ℝ :=
  max |x.snd| ((|x.fst| + Real.sqrt (x.fst ^ 2 + 2 * x.snd ^ 2)) / 2)

lemma errata48Norm_eq_zero {x : Errata48Plane}
    (h : errata48Norm x = 0) : x = 0 := by
  unfold errata48Norm at h
  have hv : |x.snd| ≤ 0 := (le_max_left _ _).trans_eq h
  have hu : (|x.fst| + Real.sqrt (x.fst ^ 2 + 2 * x.snd ^ 2)) / 2 ≤ 0 :=
    (le_max_right _ _).trans_eq h
  have hsnd : x.snd = 0 := abs_nonpos_iff.mp hv
  have hsqrt : 0 ≤ Real.sqrt (x.fst ^ 2 + 2 * x.snd ^ 2) := Real.sqrt_nonneg _
  have hfst : x.fst = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg x.fst])
  exact Errata48Plane.ext hfst hsnd

private lemma errata48_sqrt_triangle (u₁ v₁ u₂ v₂ : ℝ) :
    Real.sqrt ((u₁ + u₂) ^ 2 + 2 * (v₁ + v₂) ^ 2) ≤
      Real.sqrt (u₁ ^ 2 + 2 * v₁ ^ 2) + Real.sqrt (u₂ ^ 2 + 2 * v₂ ^ 2) := by
  have h1 : 0 ≤ u₁ ^ 2 + 2 * v₁ ^ 2 := by positivity
  have h2 : 0 ≤ u₂ ^ 2 + 2 * v₂ ^ 2 := by positivity
  have hrhs : 0 ≤ Real.sqrt (u₁ ^ 2 + 2 * v₁ ^ 2) + Real.sqrt (u₂ ^ 2 + 2 * v₂ ^ 2) := by
    positivity
  rw [← Real.sqrt_sq hrhs]
  apply Real.sqrt_le_sqrt
  have hcs : (u₁ * u₂ + 2 * v₁ * v₂) ^ 2 ≤
      (u₁ ^ 2 + 2 * v₁ ^ 2) * (u₂ ^ 2 + 2 * v₂ ^ 2) := by
    nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
  have hcs' : u₁ * u₂ + 2 * v₁ * v₂ ≤
      Real.sqrt (u₁ ^ 2 + 2 * v₁ ^ 2) * Real.sqrt (u₂ ^ 2 + 2 * v₂ ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le hcs
  have hid : (u₁ + u₂) ^ 2 + 2 * (v₁ + v₂) ^ 2 =
      (u₁ ^ 2 + 2 * v₁ ^ 2) + (u₂ ^ 2 + 2 * v₂ ^ 2) + 2 * (u₁ * u₂ + 2 * v₁ * v₂) := by ring
  have hsq : (Real.sqrt (u₁ ^ 2 + 2 * v₁ ^ 2) + Real.sqrt (u₂ ^ 2 + 2 * v₂ ^ 2)) ^ 2 =
      (u₁ ^ 2 + 2 * v₁ ^ 2) + (u₂ ^ 2 + 2 * v₂ ^ 2) +
        2 * (Real.sqrt (u₁ ^ 2 + 2 * v₁ ^ 2) * Real.sqrt (u₂ ^ 2 + 2 * v₂ ^ 2)) := by
    rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  linarith

lemma errata48Norm_add_le (x y : Errata48Plane) :
    errata48Norm (x + y) ≤ errata48Norm x + errata48Norm y := by
  unfold errata48Norm
  simp only [fst_add_errata48, snd_add_errata48]
  apply max_le
  · calc |x.snd + y.snd| ≤ |x.snd| + |y.snd| := abs_add_le _ _
      _ ≤ max |x.snd| ((|x.fst| + Real.sqrt (x.fst ^ 2 + 2 * x.snd ^ 2)) / 2) +
            max |y.snd| ((|y.fst| + Real.sqrt (y.fst ^ 2 + 2 * y.snd ^ 2)) / 2) :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
  · have htri :
        (|x.fst + y.fst| + Real.sqrt ((x.fst + y.fst) ^ 2 + 2 * (x.snd + y.snd) ^ 2)) / 2 ≤
          (|x.fst| + Real.sqrt (x.fst ^ 2 + 2 * x.snd ^ 2)) / 2 +
            (|y.fst| + Real.sqrt (y.fst ^ 2 + 2 * y.snd ^ 2)) / 2 := by
      linarith [abs_add_le x.fst y.fst, errata48_sqrt_triangle x.fst x.snd y.fst y.snd]
    exact htri.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma errata48Norm_smul (c : ℝ) (x : Errata48Plane) :
    errata48Norm (c • x) = |c| * errata48Norm x := by
  unfold errata48Norm
  simp only [fst_smul_errata48, snd_smul_errata48, abs_mul]
  have hsq : Real.sqrt ((c * x.fst) ^ 2 + 2 * (c * x.snd) ^ 2) =
      |c| * Real.sqrt (x.fst ^ 2 + 2 * x.snd ^ 2) := by
    rw [show (c * x.fst) ^ 2 + 2 * (c * x.snd) ^ 2 = c ^ 2 * (x.fst ^ 2 + 2 * x.snd ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rw [hsq, ← mul_add, mul_div_assoc, mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Normed abelian group instance on `Errata48Plane` induced by `errata48Norm`. -/
noncomputable instance instNormedAddCommGroupErrata48Plane :
    NormedAddCommGroup Errata48Plane where
  toAddCommGroup := inferInstance
  norm := errata48Norm
  dist x y := errata48Norm (x - y)
  dist_self x := by
    simp [errata48Norm]
  dist_comm x y := by
    have h : x - y = (-1 : ℝ) • (y - x) := by ext <;> simp
    rw [h, errata48Norm_smul]
    simp
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
    rw [h]
    exact errata48Norm_add_le _ _
  eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp (errata48Norm_eq_zero h)
  dist_eq x y := by
    change errata48Norm (x - y) = errata48Norm (-x + y)
    have h : x - y = (-1 : ℝ) • (-x + y) := by ext <;> simp [sub_eq_add_neg, add_comm]
    rw [h, errata48Norm_smul]
    simp

/-- Normed real vector space instance on `Errata48Plane` induced by `errata48Norm`. -/
noncomputable instance instNormedSpaceErrata48Plane : NormedSpace ℝ Errata48Plane where
  toModule := inferInstance
  norm_smul_le c x := (errata48Norm_smul c x).le

/-- `Errata48Plane` is a complete normed space (Banach space), being finite-dimensional over
$\mathbb{R}$. -/
noncomputable instance instCompleteSpaceErrata48Plane : CompleteSpace Errata48Plane := by
  let e : Errata48Plane ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (x.fst, x.snd)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have : FiniteDimensional ℝ Errata48Plane := Module.Finite.of_injective e.toLinearMap e.injective
  exact FiniteDimensional.completeSpace ℝ Errata48Plane

private lemma norm_mkErrata48_two_zero : ‖mkErrata48 2 0‖ = 2 := by
  change errata48Norm (mkErrata48 2 0) = 2
  have hsq : Real.sqrt ((2 : ℝ) ^ 2 + 2 * 0 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 + 2 * 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [errata48Norm, fst_mkErrata48, snd_mkErrata48, hsq]
  norm_num

private lemma norm_mkErrata48_one_zero : ‖mkErrata48 1 0‖ = 1 := by
  change errata48Norm (mkErrata48 1 0) = 1
  have hsq : Real.sqrt ((1 : ℝ) ^ 2 + 2 * 0 ^ 2) = 1 := by
    rw [show (1 : ℝ) ^ 2 + 2 * 0 ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [errata48Norm, fst_mkErrata48, snd_mkErrata48, hsq]
  norm_num

private lemma norm_mkErrata48_half_one : ‖mkErrata48 (1 / 2) 1‖ = 1 := by
  change errata48Norm (mkErrata48 (1 / 2) 1) = 1
  have hsq : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 2 * 1 ^ 2) = 3 / 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 + 2 * 1 ^ 2 = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [errata48Norm, fst_mkErrata48, snd_mkErrata48, hsq]
  norm_num

private lemma norm_mkErrata48_neg_half_one : ‖mkErrata48 (-(1 / 2)) 1‖ = 1 := by
  change errata48Norm (mkErrata48 (-(1 / 2)) 1) = 1
  have hsq : Real.sqrt ((-(1 / 2 : ℝ)) ^ 2 + 2 * 1 ^ 2) = 3 / 2 := by
    rw [show (-(1 / 2 : ℝ)) ^ 2 + 2 * 1 ^ 2 = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  simp only [errata48Norm, fst_mkErrata48, snd_mkErrata48, hsq]
  norm_num

private lemma norm_mkErrata48_zero_one : ‖mkErrata48 0 1‖ = 1 := by
  change errata48Norm (mkErrata48 0 1) = 1
  simp only [errata48Norm, fst_mkErrata48, snd_mkErrata48, abs_one, abs_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add, one_pow, mul_one]
  apply max_eq_left
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma tendsto_point_one_zero_of_norm_sub_two_zero {w : ℕ → Errata48Plane}
    (hw_ball : ∀ n, ‖w n‖ ≤ 1)
    (hw_lim : Tendsto (fun n ↦ dist (w n) (mkErrata48 2 0)) atTop (𝓝 1)) :
    Tendsto w atTop (𝓝 (mkErrata48 1 0)) := by
  rw [Metric.tendsto_atTop] at hw_lim ⊢
  intro ε hε
  have hmin : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
  have hm1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hm0 : 0 ≤ min (ε / 2) 1 := le_of_lt hmin
  have hδ : 0 < (min (ε / 2) 1) ^ 3 / 4 := by positivity
  obtain ⟨N, hN⟩ := hw_lim ((min (ε / 2) 1) ^ 3 / 4) hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hwn : errata48Norm (w n) ≤ 1 := hw_ball n
  unfold errata48Norm at hwn
  have hdist_n := hN n hn
  rw [Real.dist_eq, abs_lt] at hdist_n
  have hw_fst_le : (w n).fst ≤ 1 := by
    have h0 : (|(w n).fst| + Real.sqrt ((w n).fst ^ 2 + 2 * (w n).snd ^ 2)) / 2 ≤ 1 :=
      (le_max_right _ _).trans hwn
    have h2 : |(w n).fst| ≤ Real.sqrt ((w n).fst ^ 2 + 2 * (w n).snd ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have hsq : 0 ≤ 2 * (w n).snd ^ 2 := by positivity
      linarith
    have h3 : (w n).fst ≤ |(w n).fst| := le_abs_self _
    linarith
  have h2sub_pos : 0 ≤ 2 - (w n).fst := by linarith
  have hnorm_pw : (|2 - (w n).fst| +
      Real.sqrt ((2 - (w n).fst) ^ 2 + 2 * (-(w n).snd) ^ 2)) / 2 <
      1 + (min (ε / 2) 1) ^ 3 / 4 := by
    have hdist_symm : errata48Norm (mkErrata48 2 0 - w n) < 1 + (min (ε / 2) 1) ^ 3 / 4 := by
      change dist (mkErrata48 2 0) (w n) < _
      rw [dist_comm]
      linarith [hdist_n.2]
    unfold errata48Norm at hdist_symm
    simp only [fst_sub_errata48, snd_sub_errata48, fst_mkErrata48, snd_mkErrata48,
      zero_sub] at hdist_symm
    exact (le_max_right _ _).trans_lt hdist_symm
  rw [abs_of_nonneg h2sub_pos] at hnorm_pw
  have hsqrt_ge : 2 - (w n).fst ≤ Real.sqrt ((2 - (w n).fst) ^ 2 + 2 * (-(w n).snd) ^ 2) := by
    rw [← Real.sqrt_sq h2sub_pos]
    apply Real.sqrt_le_sqrt
    rw [Real.sq_sqrt (sq_nonneg _)]
    have hsq2 : 0 ≤ 2 * (-(w n).snd) ^ 2 := by positivity
    linarith
  have h1sub : 1 - (w n).fst < (min (ε / 2) 1) ^ 3 / 4 := by linarith
  have hv_sq : (w n).snd ^ 2 < (min (ε / 2) 1) ^ 2 := by
    have hsqrt_ub : Real.sqrt ((2 - (w n).fst) ^ 2 + 2 * (-(w n).snd) ^ 2) <
        2 - (w n).fst + 2 * ((min (ε / 2) 1) ^ 3 / 4) := by linarith
    have h0_ub : 0 ≤ 2 - (w n).fst + 2 * ((min (ε / 2) 1) ^ 3 / 4) := by positivity
    have hsq_ub : (2 - (w n).fst) ^ 2 + 2 * (-(w n).snd) ^ 2 <
        (2 - (w n).fst + 2 * ((min (ε / 2) 1) ^ 3 / 4)) ^ 2 := by
      rw [← Real.sqrt_sq h0_ub] at hsqrt_ub
      exact (Real.sqrt_lt_sqrt_iff (by positivity)).mp hsqrt_ub
    have hm3 : (min (ε / 2) 1) ^ 3 ≤ (min (ε / 2) 1) ^ 2 := by nlinarith
    have hm6 : (min (ε / 2) 1) ^ 6 ≤ (min (ε / 2) 1) ^ 2 := by nlinarith
    nlinarith
  have hv_abs : |(w n).snd| < min (ε / 2) 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hu_abs : |(w n).fst - 1| < min (ε / 2) 1 := by
    have hm3 : (min (ε / 2) 1) ^ 3 ≤ min (ε / 2) 1 := by nlinarith
    rw [abs_lt]
    constructor <;> linarith
  have hsplit : w n - mkErrata48 1 0 =
      ((w n).fst - 1) • mkErrata48 1 0 + (w n).snd • mkErrata48 0 1 := by
    ext <;> simp
  have hcoord : dist (w n) (mkErrata48 1 0) ≤ |(w n).fst - 1| + |(w n).snd| := by
    calc dist (w n) (mkErrata48 1 0) = ‖w n - mkErrata48 1 0‖ := dist_eq_norm _ _
      _ ≤ ‖((w n).fst - 1) • mkErrata48 1 0‖ + ‖(w n).snd • mkErrata48 0 1‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ = |(w n).fst - 1| + |(w n).snd| := by
            rw [norm_smul, norm_smul, norm_mkErrata48_one_zero, norm_mkErrata48_zero_one,
              Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
  have hm_le : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  linarith

/-- **Discrepancy 2 (`\label{Theorem:48}`, `Annual_FMI_Zhelinski-Zlatanov-revised.tex:977-985`,
`arXiv:2303.05850v2`)**: on `Errata48Plane`, taking $B = \{(2, 0)\}$ and $p = (2, 0)$ satisfies
$B \subseteq B_X^c$, $\mathrm{dist}(B, B_X) = 1$, $\mathrm{dist}(p, B_X) = \mathrm{dist}(B, B_X)$,
and `HasUC B_X B`, yet `IsUniformlyConvexInDirection Errata48Plane (‖p‖⁻¹ • p)` fails because the
unit-sphere points $x = (1/2, 1)$ and $y = (-1/2, 1)$ satisfy $x - y = p / \|p\|$ and
$\|(x + y)/2\| = \|(0, 1)\| = 1$. The exact property established by the proof of Theorem 48 is
`exists_midpoint_lt_of_hasUC_closedBall_dir`. -/
theorem theorem48_chord_direction_counterexample :
    let p : Errata48Plane := mkErrata48 2 0
    let B : Set Errata48Plane := {p}
    B ⊆ (closedBall (0 : Errata48Plane) 1)ᶜ ∧
      1 ≤ setDist B (closedBall (0 : Errata48Plane) 1) ∧
      infDist p (closedBall (0 : Errata48Plane) 1) = setDist B (closedBall (0 : Errata48Plane) 1) ∧
      HasUC (closedBall (0 : Errata48Plane) 1) B ∧
      ¬ IsUniformlyConvexInDirection Errata48Plane (‖p‖⁻¹ • p) := by
  intro p B
  have hp_norm : ‖p‖ = 2 := norm_mkErrata48_two_zero
  have hp_dir : ‖p‖⁻¹ • p = mkErrata48 1 0 := by
    rw [hp_norm]
    ext <;> simp [p]
  have hp_not_mem : p ∉ closedBall (0 : Errata48Plane) 1 := by
    rw [mem_closedBall, dist_zero_right, hp_norm]
    norm_num
  have h10_mem : mkErrata48 1 0 ∈ closedBall (0 : Errata48Plane) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_mkErrata48_one_zero]
  have hdist_p_10 : dist p (mkErrata48 1 0) = 1 := by
    have hsub : p - mkErrata48 1 0 = mkErrata48 1 0 := by
      ext <;> simp [p]
      norm_num
    rw [dist_eq_norm, hsub, norm_mkErrata48_one_zero]
  have hdist_le : setDist B (closedBall (0 : Errata48Plane) 1) ≤ 1 := by
    calc setDist B (closedBall (0 : Errata48Plane) 1)
        ≤ dist p (mkErrata48 1 0) := setDist_le_dist (mem_singleton p) h10_mem
      _ = 1 := hdist_p_10
  have hdist_ge : 1 ≤ setDist B (closedBall (0 : Errata48Plane) 1) := by
    rw [le_setDist_iff (singleton_nonempty p) ⟨0, mem_closedBall_self zero_le_one⟩]
    rintro _ rfl z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have htri : ‖p‖ ≤ ‖z‖ + ‖p - z‖ := norm_le_insert' p z
    rw [dist_eq_norm]
    linarith
  have hdist_eq : setDist B (closedBall (0 : Errata48Plane) 1) = 1 := le_antisymm hdist_le hdist_ge
  have hinfDist : infDist p (closedBall (0 : Errata48Plane) 1) =
      setDist B (closedBall (0 : Errata48Plane) 1) := by
    rw [← setDist_singleton_left]
  refine ⟨singleton_subset_iff.mpr hp_not_mem, hdist_ge, hinfDist, ?_, ?_⟩
  · refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, singleton_nonempty p,
      fun x z y hx hz hy hxy hzy ↦ ?_⟩
    rw [setDist_comm, hdist_eq] at hxy hzy
    have hxy' : Tendsto (fun n ↦ dist (x n) (mkErrata48 2 0)) atTop (𝓝 1) := by
      simpa only [mem_singleton_iff.mp (hy _)] using hxy
    have hzy' : Tendsto (fun n ↦ dist (z n) (mkErrata48 2 0)) atTop (𝓝 1) := by
      simpa only [mem_singleton_iff.mp (hy _)] using hzy
    have hx_lim := tendsto_point_one_zero_of_norm_sub_two_zero
      (fun n ↦ by simpa [dist_zero_right] using hx n) hxy'
    have hz_lim := tendsto_point_one_zero_of_norm_sub_two_zero
      (fun n ↦ by simpa [dist_zero_right] using hz n) hzy'
    simpa using hx_lim.dist hz_lim
  · intro huced
    have hpos := huced 1 ⟨zero_lt_one, by norm_num⟩
    have hmod_le : directionalModulusOfConvexity Errata48Plane (‖p‖⁻¹ • p) 1 ≤ 0 := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro d (rfl | ⟨x, y, hx, hy, _, _, rfl⟩)
        · exact zero_le_one
        · have hmid_le : ‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ 1 := by
            rw [smul_add]
            calc ‖(2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y‖
                ≤ ‖(2 : ℝ)⁻¹ • x‖ + ‖(2 : ℝ)⁻¹ • y‖ := norm_add_le _ _
              _ = 1 := by
                  rw [norm_smul, norm_smul, hx, hy, Real.norm_eq_abs]
                  norm_num
          linarith
      · apply mem_insert_of_mem
        refine ⟨mkErrata48 (1 / 2) 1, mkErrata48 (-(1 / 2)) 1, norm_mkErrata48_half_one,
          norm_mkErrata48_neg_half_one, ?_, ⟨1, ?_⟩, ?_⟩
        · have hsub : mkErrata48 (1 / 2) 1 - mkErrata48 (-(1 / 2)) 1 = mkErrata48 1 0 := by
            ext <;> simp
            norm_num
          rw [hsub, norm_mkErrata48_one_zero]
        · rw [hp_dir]
          ext <;> simp
          norm_num
        · have hmid : (2 : ℝ)⁻¹ • (mkErrata48 (1 / 2) 1 + mkErrata48 (-(1 / 2)) 1) =
              mkErrata48 0 1 := by
            ext <;> simp
            norm_num
          rw [hmid, norm_mkErrata48_zero_one]
          norm_num
    linarith

/-- **Discrepancy 2 (universal Banach-space disproof of literal `\label{Theorem:48}`,
`Annual_FMI_Zhelinski-Zlatanov-revised.tex:977-985`, `arXiv:2303.05850v2`)**: the literal claim
of Theorem 48 fails for real Banach spaces. -/
theorem not_theorem48_literal :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (B : Set E) (p : E),
      B ⊆ (closedBall (0 : E) 1)ᶜ →
      1 ≤ setDist B (closedBall (0 : E) 1) →
      HasUC (closedBall (0 : E) 1) B →
      p ∈ B →
      infDist p (closedBall (0 : E) 1) = setDist B (closedBall (0 : E) 1) →
      IsUniformlyConvexInDirection E (‖p‖⁻¹ • p) := by
  intro h
  obtain ⟨hB, hd, hinf, huc, hnot⟩ := theorem48_chord_direction_counterexample
  exact hnot (h Errata48Plane {mkErrata48 2 0} (mkErrata48 2 0) hB hd huc rfl hinf)

end Theorem48Discrepancy

end Papers.arxiv_2303_05850
