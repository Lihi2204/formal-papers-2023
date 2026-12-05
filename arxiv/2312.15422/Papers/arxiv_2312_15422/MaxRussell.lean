module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Sekitani, Yu Zhao, "Closest
   targets in Russell graph measure of strongly monotonic efficiency for an extended facet
   production possibility set", arXiv:2312.15422v1, https://arxiv.org/abs/2312.15422. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2312_15422.ExtendedFacet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum and Weakly Maximum Russell Graph Measures: Axial Reduction

This module formalizes the maximum Russell graph efficiency measure $G(\bm{x}, \bm{y})$, its
weak-frontier relaxation $G^w(\bm{x}, \bm{y})$, the slack-reparameterized objective
$g'(\bm{\delta}, \bm{\phi})$, and the single-item axial reduction formula under standard Lean
axioms:

1. **Maximum and weakly maximum Russell graph measures**: `IsMaxRMFeasible`, `IsMaxRMOptimal`,
   `maxRM` ($G$), `IsWeakMaxRMFeasible`, `IsWeakMaxRMOptimal`, `weakMaxRM` ($G^w$), the
   inequality $G(\bm{x}, \bm{y}) \le G^w(\bm{x}, \bm{y})$ (`maxRM_le_weakMaxRM`), and the
   slack objective `russellSlackObj` ($g'$) with convexity, quasiconvexity, and strict
   anti-monotonicity (`convexOn_russellSlackObj`, `quasiconvexOn_russellSlackObj`,
   `russellSlackObj_strict_anti`).
2. **Axial projections and single-item reduction of $G^w$**: `axialInputMin` ($\theta'_i$),
   `axialOutputMax` ($\phi'_r$), exact least/greatest characterizations on `exfaPPS`, tangent and
   Jensen inequalities (`inv_one_add_tangent_identity`, `inv_one_add_jensen`, `inv_sum_one_add_le`),
   frontier attainment lemmas, and the single-item reduction theorem `weakMaxRM_eq_max_axial`.

## Main declarations

- `IsMaxRMFeasible`, `IsMaxRMOptimal`, `maxRM`, `IsWeakMaxRMFeasible`, `IsWeakMaxRMOptimal`,
  `weakMaxRM`, `maxRM_le_weakMaxRM`
- `russellSlackObj`, `russellObj_eq_add_russellSlackObj`, `convexOn_russellSlackObj`,
  `quasiconvexOn_russellSlackObj`, `russellSlackObj_strict_anti`
- `axialInputMin`, `axialOutputMax`, `isLeast_axialInputMin_exfaPPS`,
  `isGreatest_axialOutputMax_exfaPPS`, `axialOutputMax_mem_stronglyEfficientFrontier`,
  `inv_one_add_tangent_identity`, `inv_one_add_jensen`, `inv_sum_one_add_le`,
  `weakMaxRM_eq_max_axial`

## Source correspondence

- Source: Kazuyuki Sekitani and Yu Zhao, `arXiv:2312.15422v1` (`JORS_checked2.tex`)
- `\label{p1}`--`\label{p3}`, `\label{maxRMs}`: `IsMaxRMFeasible`, `IsMaxRMOptimal`,
  `maxRM`
- `\label{maxRMw}`: `IsWeakMaxRMFeasible`, `IsWeakMaxRMOptimal`, `weakMaxRM`
- `\label{Le3.1}`: `maxRM_le_weakMaxRM`
- `\label{decrease}`: `russellSlackObj`, `russellObj_eq_add_russellSlackObj`,
  `convexOn_russellSlackObj`, `quasiconvexOn_russellSlackObj`, `russellSlackObj_strict_anti`
- `\label{thetai}`, `\label{phir}`: `axialInputMin`, `axialOutputMax`
- `\label{Le3.0}`, `\label{eqGw}`: `weakMaxRM_eq_max_axial`

## Formalization Notes

- `\label{decrease}`: repaired output-argument sign in `russellSlackObj_strict_anti` (counterexample
  `errata_decrease_sign_counterexample` in `Papers.arxiv_2312_15422.NumericalExamples`)
-/

@[expose] public section

namespace Papers.arxiv_2312_15422

/-! ### 1. Maximum and weakly maximum Russell graph measures -/

section MaxRMDefs

variable {m s : ℕ}

/-- Feasibility of $(\bm{\theta}, \bm{\phi})$ in the maximum Russell graph measure (max RM) model
for $(\bm{x}, \bm{y})$ relative to $\partial^s(Q)$. -/
def IsMaxRMFeasible (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r) ∧
    (fun i ↦ theta i * x i, fun r ↦ phi r * y r) ∈ stronglyEfficientFrontier Q

/-- Definitional equality for `IsMaxRMFeasible`. -/
lemma isMaxRMFeasible_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsMaxRMFeasible Q x y theta phi =
      ((∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r) ∧
        (fun i ↦ theta i * x i, fun r ↦ phi r * y r) ∈ stronglyEfficientFrontier Q) :=
  rfl

/-- Equivalence characterization for `IsMaxRMFeasible`. -/
@[simp, grind =]
lemma isMaxRMFeasible_iff {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsMaxRMFeasible Q x y theta phi ↔
      (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r) ∧
        (fun i ↦ theta i * x i, fun r ↦ phi r * y r) ∈ stronglyEfficientFrontier Q :=
  Iff.rfl

/-- Feasibility of $(\bm{\theta}, \bm{\phi})$ in the weakly maximum Russell graph measure model
for $(\bm{x}, \bm{y})$ relative to $\partial^w(Q)$. -/
def IsWeakMaxRMFeasible (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r) ∧
    (fun i ↦ theta i * x i, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q

/-- Definitional equality for `IsWeakMaxRMFeasible`. -/
lemma isWeakMaxRMFeasible_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsWeakMaxRMFeasible Q x y theta phi =
      ((∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r) ∧
        (fun i ↦ theta i * x i, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q) :=
  rfl

/-- Equivalence characterization for `IsWeakMaxRMFeasible`. -/
@[simp, grind =]
lemma isWeakMaxRMFeasible_iff {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsWeakMaxRMFeasible Q x y theta phi ↔
      (∀ i, 0 ≤ theta i ∧ theta i ≤ 1) ∧ (∀ r, 1 ≤ phi r) ∧
        (fun i ↦ theta i * x i, fun r ↦ phi r * y r) ∈ weaklyEfficientFrontier Q :=
  Iff.rfl

/-- Every max-RM feasible solution is weakly max-RM feasible when $0 < m + s$. -/
lemma IsMaxRMFeasible.isWeakMaxRMFeasible (hms : 0 < m + s)
    {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))} {x : Fin m → ℝ} {y : Fin s → ℝ}
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (h : IsMaxRMFeasible Q x y theta phi) :
    IsWeakMaxRMFeasible Q x y theta phi :=
  ⟨h.1, h.2.1, stronglyEfficientFrontier_subset_weaklyEfficientFrontier hms Q h.2.2⟩

/-- The maximum Russell graph efficiency measure $G(\bm{x}, \bm{y})$ relative to $Q$. -/
noncomputable def maxRM (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ theta phi, IsMaxRMFeasible Q x y theta phi ∧ val = russellObj theta phi}

/-- Definitional equality for `maxRM`. -/
lemma maxRM_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    maxRM Q x y =
      sSup {val : ℝ | ∃ theta phi, IsMaxRMFeasible Q x y theta phi ∧ val = russellObj theta phi} :=
  rfl

/-- The weakly maximum Russell graph efficiency measure $G^w(\bm{x}, \bm{y})$ relative to $Q$. -/
noncomputable def weakMaxRM (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ theta phi, IsWeakMaxRMFeasible Q x y theta phi ∧ val = russellObj theta phi}

/-- Definitional equality for `weakMaxRM`. -/
lemma weakMaxRM_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    weakMaxRM Q x y = sSup
      {val : ℝ | ∃ theta phi, IsWeakMaxRMFeasible Q x y theta phi ∧ val = russellObj theta phi} :=
  rfl

/-- Optimality of $(\bm{\theta}^*, \bm{\phi}^*)$ in the max RM model at $(\bm{x}, \bm{y})$. -/
def IsMaxRMOptimal (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsMaxRMFeasible Q x y theta phi ∧
    ∀ theta' phi', IsMaxRMFeasible Q x y theta' phi' → russellObj theta' phi' ≤ russellObj theta phi

/-- Definitional equality for `IsMaxRMOptimal`. -/
lemma isMaxRMOptimal_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsMaxRMOptimal Q x y theta phi =
      (IsMaxRMFeasible Q x y theta phi ∧
        ∀ theta' phi', IsMaxRMFeasible Q x y theta' phi' →
          russellObj theta' phi' ≤ russellObj theta phi) :=
  rfl

/-- Equivalence characterization for `IsMaxRMOptimal`. -/
@[simp, grind =]
lemma isMaxRMOptimal_iff {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsMaxRMOptimal Q x y theta phi ↔
      IsMaxRMFeasible Q x y theta phi ∧
        ∀ theta' phi', IsMaxRMFeasible Q x y theta' phi' →
          russellObj theta' phi' ≤ russellObj theta phi :=
  Iff.rfl

/-- Any max-RM optimal solution evaluates `maxRM` to `russellObj theta phi`. -/
lemma IsMaxRMOptimal.maxRM_eq {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hopt : IsMaxRMOptimal Q x y theta phi) :
    maxRM Q x y = russellObj theta phi := by
  rw [maxRM_def]
  refine IsGreatest.csSup_eq ⟨⟨theta, phi, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨theta', phi', hfeas, rfl⟩
  exact hopt.2 theta' phi' hfeas

/-- Optimality of $(\bm{\theta}^*, \bm{\phi}^*)$ in the weak max RM model at $(\bm{x}, \bm{y})$. -/
def IsWeakMaxRMOptimal (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsWeakMaxRMFeasible Q x y theta phi ∧
    ∀ theta' phi', IsWeakMaxRMFeasible Q x y theta' phi' →
      russellObj theta' phi' ≤ russellObj theta phi

/-- Definitional equality for `IsWeakMaxRMOptimal`. -/
lemma isWeakMaxRMOptimal_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsWeakMaxRMOptimal Q x y theta phi =
      (IsWeakMaxRMFeasible Q x y theta phi ∧
        ∀ theta' phi', IsWeakMaxRMFeasible Q x y theta' phi' →
          russellObj theta' phi' ≤ russellObj theta phi) :=
  rfl

/-- Equivalence characterization for `IsWeakMaxRMOptimal`. -/
@[simp, grind =]
lemma isWeakMaxRMOptimal_iff {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsWeakMaxRMOptimal Q x y theta phi ↔
      IsWeakMaxRMFeasible Q x y theta phi ∧
        ∀ theta' phi', IsWeakMaxRMFeasible Q x y theta' phi' →
          russellObj theta' phi' ≤ russellObj theta phi :=
  Iff.rfl

/-- Any weak-max-RM optimal solution evaluates `weakMaxRM` to `russellObj theta phi`. -/
lemma IsWeakMaxRMOptimal.weakMaxRM_eq {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hopt : IsWeakMaxRMOptimal Q x y theta phi) :
    weakMaxRM Q x y = russellObj theta phi := by
  rw [weakMaxRM_def]
  refine IsGreatest.csSup_eq ⟨⟨theta, phi, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨theta', phi', hfeas, rfl⟩
  exact hopt.2 theta' phi' hfeas

/-- Nonnegativity of `russellObj` under nonnegative input and positive output weights. -/
lemma russellObj_nonneg_of_bounds {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (htheta : ∀ i, 0 ≤ theta i) (hphi : ∀ r, 0 < phi r) :
    0 ≤ russellObj theta phi := by
  rw [russellObj_def]
  exact div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ htheta i)
    (Finset.sum_nonneg fun r _ ↦ inv_nonneg.mpr (hphi r).le)) (by positivity)

/-- Upper bound `russellObj theta phi ≤ 1` when `theta ≤ 1` and `1 ≤ phi`. -/
lemma russellObj_le_one_of_bounds {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (htheta : ∀ i, theta i ≤ 1) (hphi : ∀ r, 1 ≤ phi r) :
    russellObj theta phi ≤ 1 := by
  rw [russellObj_def]
  by_cases hms : (m : ℝ) + s = 0
  · rw [hms, div_zero]
    exact zero_le_one
  · have hpos : (0 : ℝ) < (m : ℝ) + s :=
      lt_of_le_of_ne (by positivity) (Ne.symm hms)
    rw [div_le_one hpos]
    have h1 : ∑ _i : Fin m, theta _i ≤ m := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ htheta i
    have h2 : ∑ _r : Fin s, (phi _r)⁻¹ ≤ s := by
      have hinv : ∀ r, (phi r)⁻¹ ≤ 1 := fun r ↦ inv_le_one_of_one_le₀ (hphi r)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hinv r
    linarith

/-- For any $(\bm{x}, \bm{y})$ (and in particular
$(\bm{x}, \bm{y}) \in P \cap \mathbb{R}^{m+s}_{++}$),
$G(\bm{x}, \bm{y}) \le G^w(\bm{x}, \bm{y})$. -/
theorem maxRM_le_weakMaxRM (hms : 0 < m + s) (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    maxRM Q x y ≤ weakMaxRM Q x y := by
  rw [maxRM_def, weakMaxRM_def]
  let S₁ := {val : ℝ | ∃ theta phi, IsMaxRMFeasible Q x y theta phi ∧ val = russellObj theta phi}
  let S₂ :=
    {val : ℝ | ∃ theta phi, IsWeakMaxRMFeasible Q x y theta phi ∧ val = russellObj theta phi}
  have hBdd : BddAbove S₂ := by
    refine ⟨1, ?_⟩
    rintro _ ⟨theta, phi, hfeas, rfl⟩
    exact russellObj_le_one_of_bounds (fun i ↦ (hfeas.1 i).2) hfeas.2.1
  by_cases hne : S₁.Nonempty
  · refine csSup_le_csSup hBdd hne ?_
    rintro val ⟨theta, phi, hfeas, rfl⟩
    exact ⟨theta, phi, hfeas.isWeakMaxRMFeasible hms, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change sSup S₁ ≤ sSup S₂
    rw [hne, Real.sSup_empty]
    by_cases hne2 : S₂.Nonempty
    · obtain ⟨v, hv⟩ := hne2
      obtain ⟨theta, phi, hfeas, rfl⟩ := hv
      exact le_csSup_of_le hBdd ⟨theta, phi, hfeas, rfl⟩
        (russellObj_nonneg_of_bounds (fun i ↦ (hfeas.1 i).1)
          fun r ↦ lt_of_lt_of_le zero_lt_one (hfeas.2.1 r))
    · rw [Set.not_nonempty_iff_eq_empty] at hne2
      rw [hne2, Real.sSup_empty]

/-- The slack-reparameterized Russell function
$$g'(\bm{\delta}, \bm{\phi}) :=
\frac{1}{m+s}\left(\sum_{i=1}^m (-\delta_i) + \sum_{r=1}^s \frac{1}{\phi_r}\right).$$ -/
noncomputable def russellSlackObj (delta : Fin m → ℝ) (phi : Fin s → ℝ) : ℝ :=
  ((∑ i, -delta i) + ∑ r, (phi r)⁻¹) / ((m : ℝ) + s)

/-- Definitional equality for `russellSlackObj`. -/
lemma russellSlackObj_def (delta : Fin m → ℝ) (phi : Fin s → ℝ) :
    russellSlackObj delta phi = ((∑ i, -delta i) + ∑ r, (phi r)⁻¹) / ((m : ℝ) + s) :=
  rfl

/-- Decomposition $g(\bm{\theta}, \bm{\phi}) = \frac{m}{m+s} + g'(\bm{e} - \bm{\theta}, \bm{\phi})$
when $0 < m + s$. -/
theorem russellObj_eq_add_russellSlackObj (hms : 0 < m + s)
    (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    russellObj theta phi = (m : ℝ) / ((m : ℝ) + s) + russellSlackObj (fun i ↦ 1 - theta i) phi := by
  have hne : (m : ℝ) + s ≠ 0 := by exact_mod_cast hms.ne'
  rw [russellObj_def, russellSlackObj_def, ← add_div]
  congr 1
  have hsum : (∑ i : Fin m, -(1 - theta i)) = (∑ i, theta i) - m := by
    have heq : (∑ i : Fin m, -(1 - theta i)) = ∑ i : Fin m, (theta i - 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, Finset.sum_sub_distrib]
    simp
  rw [hsum]
  ring

/-- Convexity of `russellSlackObj` on $\mathbb{R}^m_+ \times \mathbb{R}^s_{++}$. -/
theorem convexOn_russellSlackObj :
    ConvexOn ℝ {q : (Fin m → ℝ) × (Fin s → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ r, 0 < q.2 r}
      (fun q ↦ russellSlackObj q.1 q.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)), fun r ↦ ?_⟩
    simp only [Prod.smul_mk, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using h₂.2 r
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁.2 r)) (mul_nonneg hb (h₂.2 r).le)
  · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, russellSlackObj_def]
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlin : (∑ i, -((a • d₁ + b • d₂) i)) = a * (∑ i, -d₁ i) + b * (∑ i, -d₂ i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_add_rev, Finset.sum_add_distrib,
        Finset.mul_sum]
      rw [add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinv : ∑ r, ((a • p₁ + b • p₂) r)⁻¹ ≤ a * ∑ r, (p₁ r)⁻¹ + b * ∑ r, (p₂ r)⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx : 0 < p₁ r := h₁.2 r
      have hy : 0 < p₂ r := h₂.2 r
      have hcomb : 0 < a * p₁ r + b * p₂ r := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hy
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
      have hprod : p₁ r * p₂ r ≤ (a * p₁ r + b * p₂ r) * (a * p₂ r + b * p₁ r) := by
        have h1 : p₁ r * p₂ r = (a + b) ^ 2 * (p₁ r * p₂ r) := by rw [hab, one_pow, one_mul]
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₁ r - p₂ r))]
      have hsum_inv : a * (p₁ r)⁻¹ + b * (p₂ r)⁻¹ = (a * p₂ r + b * p₁ r) / (p₁ r * p₂ r) := by
        field_simp
      rw [hsum_inv, inv_eq_one_div, div_le_div_iff₀ hcomb (mul_pos hx hy)]
      linarith
    linarith

/-- Quasiconvexity of `russellSlackObj` on $\mathbb{R}^m_+ \times \mathbb{R}^s_{++}$. -/
theorem quasiconvexOn_russellSlackObj :
    QuasiconvexOn ℝ {q : (Fin m → ℝ) × (Fin s → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ r, 0 < q.2 r}
      (fun q ↦ russellSlackObj q.1 q.2) :=
  convexOn_russellSlackObj.quasiconvexOn

/-- Strict anti-monotonicity of `russellSlackObj` on $\mathbb{R}^m \times \mathbb{R}^s_{++}$:
if $(\bm{\delta}, \bm{\phi}) \le (\bar{\bm{\delta}}, \bar{\bm{\phi}})$ and
$(\bm{\delta}, \bm{\phi}) \ne (\bar{\bm{\delta}}, \bar{\bm{\phi}})$, then
$g'(\bm{\delta}, \bm{\phi}) > g'(\bar{\bm{\delta}}, \bar{\bm{\phi}})$. -/
theorem russellSlackObj_strict_anti (hms : 0 < m + s)
    {delta delta' : Fin m → ℝ} {phi phi' : Fin s → ℝ}
    (hphi : ∀ r, 0 < phi r) (hd : delta ≤ delta') (hp : phi ≤ phi')
    (hne : (delta, phi) ≠ (delta', phi')) :
    russellSlackObj delta' phi' < russellSlackObj delta phi := by
  have hms_pos : (0 : ℝ) < (m : ℝ) + s := by exact_mod_cast hms
  rw [russellSlackObj_def, russellSlackObj_def]
  refine div_lt_div_of_pos_right ?_ hms_pos
  have hd_le : ∑ i, -delta' i ≤ ∑ i, -delta i :=
    Finset.sum_le_sum fun i _ ↦ neg_le_neg (hd i)
  have hp_le : ∑ r, (phi' r)⁻¹ ≤ ∑ r, (phi r)⁻¹ :=
    Finset.sum_le_sum fun r _ ↦ inv_anti₀ (hphi r) (hp r)
  by_cases hd_eq : delta = delta'
  · have hp_ne : phi ≠ phi' := fun h ↦ hne (Prod.ext hd_eq h)
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, phi r₀ < phi' r₀ := by
      by_contra hnot; push Not at hnot
      exact hp_ne (funext fun r ↦ le_antisymm (hp r) (hnot r))
    exact add_lt_add_of_le_of_lt hd_le (Finset.sum_lt_sum
      (fun r _ ↦ inv_anti₀ (hphi r) (hp r))
      ⟨r₀, Finset.mem_univ r₀, inv_strictAnti₀ (hphi r₀) hr₀⟩)
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, delta i₀ < delta' i₀ := by
      by_contra hnot; push Not at hnot
      exact hd_eq (funext fun i ↦ le_antisymm (hd i) (hnot i))
    exact add_lt_add_of_lt_of_le
      (Finset.sum_lt_sum (fun i _ ↦ neg_le_neg (hd i)) ⟨i₀, Finset.mem_univ i₀, neg_lt_neg hi₀⟩)
      hp_le

end MaxRMDefs

/-! ### 2. Axial projections and single-item reduction of $G^w$ -/

section AxialReduction

variable {K m s : ℕ}

/-- The minimum input contraction ratio $\theta'_i$ along coordinate $i$ in $Q$:
$$\theta'_i := \min\left\{ \theta \;\middle|\;
(\bm{x} - (1-\theta)x_i \bm{e}_i, \bm{y}) \in Q,\; 0 \le \theta \le 1 \right\}.$$ -/
noncomputable def axialInputMin (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ Q}

/-- Definitional equality for `axialInputMin`. -/
lemma axialInputMin_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) :
    axialInputMin Q x y i =
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ Q} :=
  rfl

/-- The maximum output expansion ratio $\phi'_r$ along coordinate $r$ in $Q$:
$$\phi'_r := \max\left\{ \phi \;\middle|\;
(\bm{x}, \bm{y} + (\phi-1)y_r \bm{e}_r) \in Q,\; 1 \le \phi \right\}.$$ -/
noncomputable def axialOutputMax (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) : ℝ :=
  sSup {p : ℝ | 1 ≤ p ∧ (x, y + ((p - 1) * y r) • Pi.single r 1) ∈ Q}

/-- Definitional equality for `axialOutputMax`. -/
lemma axialOutputMax_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    axialOutputMax Q x y r =
      sSup {p : ℝ | 1 ≤ p ∧ (x, y + ((p - 1) * y r) • Pi.single r 1) ∈ Q} :=
  rfl

private lemma sub_smul_single_apply (x : Fin m → ℝ) (i : Fin m) (c : ℝ) (j : Fin m) :
    (x - c • (Pi.single i 1 : Fin m → ℝ)) j = if j = i then x i - c else x j := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

private lemma add_smul_single_apply (y : Fin s → ℝ) (r : Fin s) (c : ℝ) (q : Fin s) :
    (y + c • (Pi.single r 1 : Fin s → ℝ)) q = if q = r then y r + c else y q := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

private lemma dotProduct_sub_smul_single (v x : Fin m → ℝ) (i : Fin m) (c : ℝ) :
    v ⬝ᵥ (x - c • Pi.single i 1) = v ⬝ᵥ x - c * v i := by
  simp only [dotProduct]
  have heq : (∑ j : Fin m, v j * (x - c • (Pi.single i 1 : Fin m → ℝ)) j) =
      ∑ j : Fin m, (v j * x j - if j = i then c * v i else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul_single_apply]
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]
  rw [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma dotProduct_add_smul_single (u y : Fin s → ℝ) (r : Fin s) (c : ℝ) :
    u ⬝ᵥ (y + c • Pi.single r 1) = u ⬝ᵥ y + c * u r := by
  simp only [dotProduct]
  have heq : (∑ q : Fin s, u q * (y + c • (Pi.single r 1 : Fin s → ℝ)) q) =
      ∑ q : Fin s, (u q * y q + if q = r then c * u r else 0) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [add_smul_single_apply]
    by_cases hq : q = r
    · subst hq; simp; ring
    · simp [hq]
  rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Exact least-element characterization of `axialInputMin` on `exfaPPS V U psi`. -/
theorem isLeast_axialInputMin_exfaPPS (hK : 0 < K)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hp : (x, y) ∈ exfaPPS V U psi) (hx : ∀ i, 0 < x i) (i : Fin m) :
    IsLeast {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧
      (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ exfaPPS V U psi}
      (axialInputMin (exfaPPS V U psi) x y i) := by
  let Q := exfaPPS V U psi
  let S := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ Q}
  have hmem_iff : ∀ t : ℝ, t ∈ S ↔
      0 ≤ t ∧ t ≤ 1 ∧ ∀ k : Fin K,
        1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i) ≤ t := by
    intro t
    simp only [S, Q, mem_exfaPPS_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht0, ht1, _, _, hk⟩
      refine ⟨ht0, ht1, fun k ↦ ?_⟩
      have hdot := dotProduct_sub_smul_single (V k) x i ((1 - t) * x i)
      have hle := hk k
      rw [hdot] at hle
      have hden : 0 < V k i * x i := mul_pos (hV k i) (hx i)
      rw [sub_le_comm, le_div_iff₀ hden]
      linarith
    · rintro ⟨ht0, ht1, hk⟩
      refine ⟨ht0, ht1, fun j ↦ ?_, hp.2.1, fun k ↦ ?_⟩
      · rw [sub_smul_single_apply]
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte]
          have : x j - (1 - t) * x j = t * x j := by ring
          rw [this]
          exact mul_nonneg ht0 (hx j).le
        · simp [hj, (hx j).le]
      · rw [dotProduct_sub_smul_single]
        have hden : 0 < V k i * x i := mul_pos (hV k i) (hx i)
        have hle := hk k
        rw [sub_le_comm, le_div_iff₀ hden] at hle
        linarith
  let tstar : ℝ := max 0 (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
    1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i))
  have htstar_least : IsLeast S tstar := by
    refine ⟨(hmem_iff tstar).mpr ⟨le_max_left _ _, ?_, fun k ↦ ?_⟩, fun t ht ↦ ?_⟩
    · refine max_le zero_le_one (Finset.sup'_le _ _ fun k _ ↦ ?_)
      have hslack : 0 ≤ psi k + V k ⬝ᵥ x - U k ⬝ᵥ y := by linarith [hp.2.2 k]
      have hden : 0 < V k i * x i := mul_pos (hV k i) (hx i)
      linarith [div_nonneg hslack hden.le]
    · exact (Finset.le_sup' (fun k' ↦ 1 - (psi k' + V k' ⬝ᵥ x - U k' ⬝ᵥ y) / (V k' i * x i))
        (Finset.mem_univ k)).trans (le_max_right _ _)
    · rw [hmem_iff] at ht
      exact max_le ht.1 (Finset.sup'_le _ _ fun k _ ↦ ht.2.2 k)
  rw [axialInputMin_def, htstar_least.csInf_eq]
  exact htstar_least

/-- Bounds $0 \le \theta'_i \le 1$ and feasibility of the axial input projection on
`exfaPPS V U psi`. -/
lemma axialInputMin_bounds_and_mem (hK : 0 < K)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hp : (x, y) ∈ exfaPPS V U psi) (hx : ∀ i, 0 < x i) (i : Fin m) :
    0 ≤ axialInputMin (exfaPPS V U psi) x y i ∧
    axialInputMin (exfaPPS V U psi) x y i ≤ 1 ∧
    (x - ((1 - axialInputMin (exfaPPS V U psi) x y i) * x i) • Pi.single i 1, y) ∈
      exfaPPS V U psi :=
  (isLeast_axialInputMin_exfaPPS hK hV hp hx i).1

/-- When $0 < \theta'_i$, the axial input projection lies on $\partial^s(P_{\mathrm{EXFA}})$. -/
lemma axialInputMin_mem_stronglyEfficientFrontier_of_pos (hK : 0 < K) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) {i : Fin m}
    (hpos : 0 < axialInputMin (exfaPPS V U psi) x y i) :
    (x - ((1 - axialInputMin (exfaPPS V U psi) x y i) * x i) • Pi.single i 1, y) ∈
      stronglyEfficientFrontier (exfaPPS V U psi) := by
  let Q := exfaPPS V U psi
  let tstar := axialInputMin Q x y i
  have hleast := isLeast_axialInputMin_exfaPPS hK hV hp hx i
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hK⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin K)).Nonempty)
    fun k ↦ 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i)
  let Sval := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    fun k ↦ 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i)
  have htstar_eq : tstar = Sval := by
    have h1 : max 0 Sval = tstar := by
      have hleast2 : IsLeast {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧
          (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ Q} (max 0 Sval) := by
        refine ⟨⟨le_max_left _ _, max_le zero_le_one (Finset.sup'_le _ _ fun k _ ↦ ?_),
          ⟨fun j ↦ ?_, hp.2.1, fun k ↦ ?_⟩⟩, fun t ht ↦ ?_⟩
        · have hslack : 0 ≤ psi k + V k ⬝ᵥ x - U k ⬝ᵥ y := by linarith [hp.2.2 k]
          linarith [div_nonneg hslack (mul_pos (hV k i) (hx i)).le]
        · dsimp only
          rw [sub_smul_single_apply]
          by_cases hj : j = i
          · subst hj
            simp only [↓reduceIte]
            have : x j - (1 - max 0 Sval) * x j = max 0 Sval * x j := by ring
            rw [this]
            exact mul_nonneg (le_max_left _ _) (hx j).le
          · simp [hj, (hx j).le]
        · dsimp only
          rw [dotProduct_sub_smul_single]
          have hden : 0 < V k i * x i := mul_pos (hV k i) (hx i)
          have hle : 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i) ≤ max 0 Sval :=
            (Finset.le_sup' (f := fun k' ↦ 1 - (psi k' + V k' ⬝ᵥ x - U k' ⬝ᵥ y) / (V k' i * x i))
              (Finset.mem_univ k)).trans (le_max_right _ _)
          rw [sub_le_comm, le_div_iff₀ hden] at hle
          linarith
        · refine max_le ht.1 (Finset.sup'_le _ _ fun k _ ↦ ?_)
          have hle := ht.2.2.2.2 k
          dsimp only at hle
          rw [dotProduct_sub_smul_single] at hle
          have hden : 0 < V k i * x i := mul_pos (hV k i) (hx i)
          rw [sub_le_comm, le_div_iff₀ hden]
          linarith
      exact hleast2.unique hleast
    rw [← h1, max_eq_right]
    by_contra hlt
    push Not at hlt
    rw [max_eq_left hlt.le] at h1
    linarith [h1 ▸ hpos]
  rw [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU]
  refine ⟨hleast.1.2.2, k₀, ?_⟩
  dsimp only
  rw [dotProduct_sub_smul_single]
  have hden : 0 < V k₀ i * x i := mul_pos (hV k₀ i) (hx i)
  have ht_eq : tstar = 1 - (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i) :=
    htstar_eq.trans hk₀
  have hmul : (1 - tstar) * (V k₀ i * x i) = psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y := by
    have hdiv : (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i) = 1 - tstar := by linarith
    exact (div_eq_iff hden.ne').mp hdiv |>.symm
  linarith

/-- Every axial input projection point lies on $\partial^w(P_{\mathrm{EXFA}})$. -/
lemma axialInputMin_mem_weaklyEfficientFrontier (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (i : Fin m) :
    (x - ((1 - axialInputMin (exfaPPS V U psi) x y i) * x i) • Pi.single i 1, y) ∈
      weaklyEfficientFrontier (exfaPPS V U psi) := by
  have hbounds := axialInputMin_bounds_and_mem hK hV hp hx i
  rcases hbounds.1.eq_or_lt with h0 | hpos
  · rw [mem_weaklyEfficientFrontier_exfaPPS_iff hK hm hs hV hU]
    refine ⟨hbounds.2.2, Or.inl ⟨i, ?_⟩⟩
    dsimp only
    rw [sub_smul_single_apply, ← h0]
    simp only [↓reduceIte]
    ring
  · exact stronglyEfficientFrontier_subset_weaklyEfficientFrontier (by omega) _
      (axialInputMin_mem_stronglyEfficientFrontier_of_pos hK hs hV hU hp hx hpos)

/-- Exact greatest-element characterization of `axialOutputMax` on `exfaPPS V U psi`. -/
theorem isGreatest_axialOutputMax_exfaPPS (hK : 0 < K)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hU : ∀ k r, 0 < U k r) {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hp : (x, y) ∈ exfaPPS V U psi) (hy : ∀ r, 0 < y r) (r : Fin s) :
    IsGreatest {p : ℝ | 1 ≤ p ∧
      (x, y + ((p - 1) * y r) • Pi.single r 1) ∈ exfaPPS V U psi}
      (axialOutputMax (exfaPPS V U psi) x y r) := by
  let Q := exfaPPS V U psi
  let S := {p : ℝ | 1 ≤ p ∧ (x, y + ((p - 1) * y r) • Pi.single r 1) ∈ Q}
  have hmem_iff : ∀ p : ℝ, p ∈ S ↔
      1 ≤ p ∧ ∀ k : Fin K,
        p ≤ 1 + (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (U k r * y r) := by
    intro p
    simp only [S, Q, mem_exfaPPS_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp1, _, _, hk⟩
      refine ⟨hp1, fun k ↦ ?_⟩
      have hdot := dotProduct_add_smul_single (U k) y r ((p - 1) * y r)
      have hle := hk k
      rw [hdot] at hle
      have hden : 0 < U k r * y r := mul_pos (hU k r) (hy r)
      rw [← sub_le_iff_le_add', le_div_iff₀ hden]
      linarith
    · rintro ⟨hp1, hk⟩
      refine ⟨hp1, hp.1, fun q ↦ ?_, fun k ↦ ?_⟩
      · rw [add_smul_single_apply]
        by_cases hq : q = r
        · subst hq
          simp only [↓reduceIte]
          have : y q + (p - 1) * y q = p * y q := by ring
          rw [this]
          exact mul_nonneg (zero_le_one.trans hp1) (hy q).le
        · simp [hq, (hy q).le]
      · rw [dotProduct_add_smul_single]
        have hden : 0 < U k r * y r := mul_pos (hU k r) (hy r)
        have hle := hk k
        rw [← sub_le_iff_le_add', le_div_iff₀ hden] at hle
        linarith
  let pstar : ℝ := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
    1 + (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (U k r * y r)
  have hpstar_greatest : IsGreatest S pstar := by
    refine ⟨(hmem_iff pstar).mpr ⟨Finset.le_inf' _ _ fun k _ ↦ ?_, fun k ↦ ?_⟩, fun p hp' ↦ ?_⟩
    · have hslack : 0 ≤ psi k + V k ⬝ᵥ x - U k ⬝ᵥ y := by linarith [hp.2.2 k]
      have hden : 0 < U k r * y r := mul_pos (hU k r) (hy r)
      linarith [div_nonneg hslack hden.le]
    · exact Finset.inf'_le _ (Finset.mem_univ k)
    · rw [hmem_iff] at hp'
      exact Finset.le_inf' _ _ fun k _ ↦ hp'.2 k
  rw [axialOutputMax_def, hpstar_greatest.csSup_eq]
  exact hpstar_greatest

/-- Every axial output projection point lies on $\partial^s(P_{\mathrm{EXFA}})$. -/
theorem axialOutputMax_mem_stronglyEfficientFrontier (hK : 0 < K) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hy : ∀ r, 0 < y r) (r : Fin s) :
    (x, y + ((axialOutputMax (exfaPPS V U psi) x y r - 1) * y r) • Pi.single r 1) ∈
      stronglyEfficientFrontier (exfaPPS V U psi) := by
  let Q := exfaPPS V U psi
  have hgreatest := isGreatest_axialOutputMax_exfaPPS hK hU hp hy r
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf'
    (⟨⟨0, hK⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin K)).Nonempty)
    fun k ↦ 1 + (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (U k r * y r)
  let pstar := axialOutputMax Q x y r
  have hpstar_eq : pstar = 1 + (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (U k₀ r * y r) := by
    have hgreatest2 : IsGreatest {p : ℝ | 1 ≤ p ∧
        (x, y + ((p - 1) * y r) • Pi.single r 1) ∈ Q}
        (Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
          1 + (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (U k r * y r)) := by
      refine ⟨⟨Finset.le_inf' _ _ fun k _ ↦ ?_, ⟨hp.1, fun q ↦ ?_, fun k ↦ ?_⟩⟩,
        fun p hp' ↦ Finset.le_inf' _ _ fun k _ ↦ ?_⟩
      · have hslack : 0 ≤ psi k + V k ⬝ᵥ x - U k ⬝ᵥ y := by linarith [hp.2.2 k]
        linarith [div_nonneg hslack (mul_pos (hU k r) (hy r)).le]
      · dsimp only
        rw [add_smul_single_apply]
        by_cases hq : q = r
        · subst hq
          simp only [↓reduceIte]
          set pval := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
            fun k ↦ 1 + (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (U k q * y q)
          have hp1 : 1 ≤ pval := Finset.le_inf' _ _ fun k _ ↦ by
            have hslack : 0 ≤ psi k + V k ⬝ᵥ x - U k ⬝ᵥ y := by linarith [hp.2.2 k]
            linarith [div_nonneg hslack (mul_pos (hU k q) (hy q)).le]
          have : y q + (pval - 1) * y q = pval * y q := by ring
          rw [this]
          exact mul_nonneg (zero_le_one.trans hp1) (hy q).le
        · simp [hq, (hy q).le]
      · dsimp only
        rw [dotProduct_add_smul_single]
        have hden : 0 < U k r * y r := mul_pos (hU k r) (hy r)
        have hle := Finset.inf'_le
          (fun k' ↦ 1 + (psi k' + V k' ⬝ᵥ x - U k' ⬝ᵥ y) / (U k' r * y r)) (Finset.mem_univ k)
        rw [← sub_le_iff_le_add', le_div_iff₀ hden] at hle
        linarith
      · have hle := hp'.2.2.2 k
        dsimp only at hle
        rw [dotProduct_add_smul_single] at hle
        have hden : 0 < U k r * y r := mul_pos (hU k r) (hy r)
        rw [← sub_le_iff_le_add', le_div_iff₀ hden]
        linarith
    exact (hgreatest2.unique hgreatest).symm.trans hk₀
  rw [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU]
  refine ⟨hgreatest.1.2, k₀, ?_⟩
  dsimp only
  rw [dotProduct_add_smul_single]
  have hden : 0 < U k₀ r * y r := mul_pos (hU k₀ r) (hy r)
  have hmul : (pstar - 1) * (U k₀ r * y r) = psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y := by
    have hdiv : (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (U k₀ r * y r) = pstar - 1 := by linarith
    exact (div_eq_iff hden.ne').mp hdiv |>.symm
  linarith

/-- Tangent-line residual identity for the convex map $t \mapsto (1 + t)^{-1}$ on $[0, \infty)$. -/
lemma inv_one_add_tangent_identity {ι : Type*} (s : Finset ι)
    (w t : ι → ℝ) (hw1 : ∑ i ∈ s, w i = 1) (ht0 : ∀ i ∈ s, 0 ≤ t i) :
    let T := ∑ i ∈ s, w i * t i
    0 ≤ T →
      (∑ i ∈ s, w i * (1 + t i)⁻¹) - (1 + T)⁻¹ =
        ∑ i ∈ s, w i * (t i - T) ^ 2 / ((1 + t i) * (1 + T) ^ 2) := by
  intro T hT0
  have hTpos : 0 < 1 + T := by linarith
  have hterm : ∀ i ∈ s,
      w i * (1 + t i)⁻¹ - w i * (1 + T)⁻¹ + w i * (t i - T) / (1 + T) ^ 2 =
        w i * (t i - T) ^ 2 / ((1 + t i) * (1 + T) ^ 2) := by
    intro i hi
    have hipos : 0 < 1 + t i := by linarith [ht0 i hi]
    field_simp
    ring
  calc (∑ i ∈ s, w i * (1 + t i)⁻¹) - (1 + T)⁻¹
      = (∑ i ∈ s, w i * (1 + t i)⁻¹) - (∑ i ∈ s, w i * (1 + T)⁻¹) +
          ((∑ i ∈ s, w i * t i) - ∑ i ∈ s, w i * T) * ((1 + T) ^ 2)⁻¹ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hw1, one_mul, one_mul, sub_self, zero_mul, add_zero]
    _ = ∑ i ∈ s, (w i * (1 + t i)⁻¹ - w i * (1 + T)⁻¹ + w i * (t i - T) / (1 + T) ^ 2) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ∑ i ∈ s, w i * (t i - T) ^ 2 / ((1 + t i) * (1 + T) ^ 2) :=
        Finset.sum_congr rfl hterm

/-- Finite Jensen inequality for $t \mapsto (1 + t)^{-1}$ over nonnegative weights summing
to $1$. -/
lemma inv_one_add_jensen {ι : Type*} (s : Finset ι)
    (w t : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (ht0 : ∀ i ∈ s, 0 ≤ t i) :
    (1 + ∑ i ∈ s, w i * t i)⁻¹ ≤ ∑ i ∈ s, w i * (1 + t i)⁻¹ := by
  have hT0 : 0 ≤ ∑ i ∈ s, w i * t i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (ht0 i hi)
  have hid := inv_one_add_tangent_identity s w t hw1 ht0 hT0
  have hnonneg : 0 ≤ ∑ i ∈ s, w i * (t i - ∑ j ∈ s, w j * t j) ^ 2 /
      ((1 + t i) * (1 + ∑ j ∈ s, w j * t j) ^ 2) := by
    refine Finset.sum_nonneg fun i hi ↦ div_nonneg (mul_nonneg (hw0 i hi) (sq_nonneg _)) ?_
    exact mul_nonneg (by linarith [ht0 i hi]) (sq_nonneg _)
  linarith

/-- Superadditivity bound $\sum_{r=1}^s (1 + u_r)^{-1} \le s - 1 + (1 + \sum_{r=1}^s u_r)^{-1}$
for $u_r \ge 0$. -/
lemma inv_sum_one_add_le (u : Fin s → ℝ) (hu : ∀ r, 0 ≤ u r) :
    ∑ r, (1 + u r)⁻¹ ≤ (s : ℝ) - 1 + (1 + ∑ r, u r)⁻¹ := by
  have hprod : (1 + ∑ r, u r) * ∑ r, (1 + u r)⁻¹ ≤
      (1 + ∑ r, u r) * ((s : ℝ) - 1) + 1 := by
    have hid1 : (1 + ∑ r, u r) * ∑ r, (1 + u r)⁻¹ =
        ∑ r, (1 + ∑ q, u q) * (1 + u r)⁻¹ := Finset.mul_sum _ _ _
    have hterm1 : ∀ r : Fin s, (1 + ∑ q, u q) * (1 + u r)⁻¹ ≤
        1 + ∑ q, (if q = r then 0 else u q) := by
      intro r
      have hrpos : 0 < 1 + u r := by linarith [hu r]
      rw [mul_inv_le_iff₀ hrpos]
      have hsplit : ∑ q, u q = u r + ∑ q, (if q = r then 0 else u q) := by
        have heq : (∑ q, u q) = ∑ q, ((if q = r then u r else 0) +
            (if q = r then 0 else u q)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hq : q = r <;> simp [hq]
        rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit]
      have hrest : 0 ≤ ∑ q, (if q = r then 0 else u q) :=
        Finset.sum_nonneg fun q _ ↦ by split_ifs <;> [exact le_rfl; exact hu q]
      nlinarith [hu r]
    calc (1 + ∑ r, u r) * ∑ r, (1 + u r)⁻¹
        = ∑ r, (1 + ∑ q, u q) * (1 + u r)⁻¹ := hid1
      _ ≤ ∑ r : Fin s, (1 + ∑ q, (if q = r then 0 else u q)) :=
          Finset.sum_le_sum fun r _ ↦ hterm1 r
      _ = (s : ℝ) + ∑ r : Fin s, ∑ q : Fin s, (if q = r then 0 else u q) := by
          simp [Finset.sum_add_distrib]
      _ = (s : ℝ) + ∑ q : Fin s, ∑ r : Fin s, (if q = r then 0 else u q) := by
          rw [Finset.sum_comm]
      _ = (s : ℝ) + ∑ q : Fin s, ((s : ℝ) - 1) * u q := by
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have heq : (∑ r : Fin s, if q = r then (0 : ℝ) else u q) =
              ∑ r : Fin s, (u q - if r = q then u q else 0) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hr : r = q
            · subst hr; simp
            · have hqr : q ≠ r := fun h ↦ hr h.symm
              simp [hr, hqr]
          rw [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
      _ = (1 + ∑ r, u r) * ((s : ℝ) - 1) + 1 := by
          rw [← Finset.mul_sum]
          ring
  have hden : 0 < 1 + ∑ r, u r :=
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ hu r]
  refine le_of_mul_le_mul_right ?_ hden
  calc (∑ r, (1 + u r)⁻¹) * (1 + ∑ r, u r)
      = (1 + ∑ r, u r) * ∑ r, (1 + u r)⁻¹ := mul_comm _ _
    _ ≤ (1 + ∑ r, u r) * ((s : ℝ) - 1) + 1 := hprod
    _ = ((s : ℝ) - 1 + (1 + ∑ r, u r)⁻¹) * (1 + ∑ r, u r) := by
        field_simp

/-- Evaluation of `russellObj` on a single-input axial candidate. -/
lemma russellObj_axial_input_eq (hms : 0 < m + s) (i : Fin m) (theta_i : ℝ) :
    russellObj (fun j ↦ if j = i then theta_i else 1) (fun _ : Fin s ↦ 1) =
      ((m : ℝ) + s - 1 + theta_i) / ((m : ℝ) + s) := by
  rw [russellObj_def]
  have hsum1 : (∑ j : Fin m, if j = i then theta_i else (1 : ℝ)) = (m : ℝ) - 1 + theta_i := by
    have heq : (∑ j : Fin m, if j = i then theta_i else (1 : ℝ)) =
        ∑ j : Fin m, ((1 : ℝ) + if j = i then theta_i - 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i <;> simp [hj]
    rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    ring
  have hsum2 : (∑ _r : Fin s, ((1 : ℝ))⁻¹) = s := by simp
  rw [hsum1, hsum2]
  have hne : (m : ℝ) + s ≠ 0 := by exact_mod_cast hms.ne'
  field_simp
  ring

/-- Evaluation of `russellObj` on a single-output axial candidate. -/
lemma russellObj_axial_output_eq (hms : 0 < m + s) (r : Fin s) (phi_r : ℝ) :
    russellObj (fun _ : Fin m ↦ 1) (fun q ↦ if q = r then phi_r else 1) =
      ((m : ℝ) + s - 1 + phi_r⁻¹) / ((m : ℝ) + s) := by
  rw [russellObj_def]
  have hsum1 : (∑ _i : Fin m, (1 : ℝ)) = m := by simp
  have hsum2 : (∑ q : Fin s, (if q = r then phi_r else (1 : ℝ))⁻¹) = (s : ℝ) - 1 + phi_r⁻¹ := by
    have heq : (∑ q : Fin s, (if q = r then phi_r else (1 : ℝ))⁻¹) =
        ∑ q : Fin s, ((1 : ℝ) + if q = r then phi_r⁻¹ - 1 else 0) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q = r <;> simp [hq]
    rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    ring
  rw [hsum1, hsum2]
  have hne : (m : ℝ) + s ≠ 0 := by exact_mod_cast hms.ne'
  field_simp
  ring

/-- Strict positivity of axial step lengths $1 - \theta'_i$ and $\phi'_r - 1$ for interior
(non-strongly-efficient) points of `exfaPPS V U psi`. -/
lemma axial_pos_of_not_mem_stronglyEfficientFrontier (hK : 0 < K) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r)
    (hnot : (x, y) ∉ stronglyEfficientFrontier (exfaPPS V U psi)) :
    (∀ i, 0 < 1 - axialInputMin (exfaPPS V U psi) x y i) ∧
    (∀ r, 0 < axialOutputMax (exfaPPS V U psi) x y r - 1) := by
  let Q := exfaPPS V U psi
  let theta' := axialInputMin Q x y
  let phi' := axialOutputMax Q x y
  let dM : Fin m → ℝ := fun i ↦ 1 - theta' i
  let dP : Fin s → ℝ := fun r ↦ phi' r - 1
  have hdM_nonneg : ∀ i, 0 ≤ dM i := fun i ↦
    sub_nonneg.mpr (axialInputMin_bounds_and_mem hK hV hp hx i).2.1
  have hdP_nonneg : ∀ r, 0 ≤ dP r := fun r ↦
    sub_nonneg.mpr (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r).1.1
  have hk_strict : ∀ k : Fin K, -(V k ⬝ᵥ x) + U k ⬝ᵥ y ≠ psi k := by
    intro k hk
    exact hnot ((mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU).mpr ⟨hp, k, hk⟩)
  refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
  · by_contra hle
    have h0 : dM i = 0 := le_antisymm (not_lt.mp hle) (hdM_nonneg i)
    have hti : theta' i = 1 := by simp [dM] at h0; linarith
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hK⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin K)).Nonempty)
      fun k ↦ 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i)
    have hSval : theta' i = 1 - (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i) := by
      have hleast := isLeast_axialInputMin_exfaPPS hK hV hp hx i
      have hmax : max 0 (1 - (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i)) = 1 := by
        have h1 : theta' i = max 0 (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
            fun k ↦ 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i)) := by
          have hleast2 : IsLeast {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧
              (x - ((1 - t) * x i) • Pi.single i 1, y) ∈ Q}
              (max 0 (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
                fun k ↦ 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i))) := by
            refine ⟨⟨le_max_left _ _, max_le zero_le_one (Finset.sup'_le _ _ fun k _ ↦ ?_),
              ⟨fun j ↦ ?_, hp.2.1, fun k ↦ ?_⟩⟩, fun t ht ↦ ?_⟩
            · linarith [div_nonneg (show 0 ≤ psi k + V k ⬝ᵥ x - U k ⬝ᵥ y by
                linarith [hp.2.2 k]) (mul_pos (hV k i) (hx i)).le]
            · dsimp only
              rw [sub_smul_single_apply]
              by_cases hj : j = i
              · subst hj
                simp only [↓reduceIte]
                set v := max 0 (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
                  fun k ↦ 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k j * x j))
                have : x j - (1 - v) * x j = v * x j := by ring
                rw [this]
                exact mul_nonneg (le_max_left _ _) (hx j).le
              · simp [hj, (hx j).le]
            · dsimp only
              rw [dotProduct_sub_smul_single]
              have hden : 0 < V k i * x i := mul_pos (hV k i) (hx i)
              have hle2 : 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i) ≤
                  max 0 (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
                    fun k' ↦ 1 - (psi k' + V k' ⬝ᵥ x - U k' ⬝ᵥ y) / (V k' i * x i)) :=
                (Finset.le_sup' (f := fun k' ↦
                  1 - (psi k' + V k' ⬝ᵥ x - U k' ⬝ᵥ y) / (V k' i * x i))
                  (Finset.mem_univ k)).trans (le_max_right _ _)
              rw [sub_le_comm, le_div_iff₀ hden] at hle2
              linarith
            · refine max_le ht.1 (Finset.sup'_le _ _ fun k _ ↦ ?_)
              have hle2 := ht.2.2.2.2 k
              rw [dotProduct_sub_smul_single] at hle2
              rw [sub_le_comm, le_div_iff₀ (mul_pos (hV k i) (hx i))]
              linarith
          exact hleast.unique hleast2
        have hk₀' : (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
            fun k ↦ 1 - (psi k + V k ⬝ᵥ x - U k ⬝ᵥ y) / (V k i * x i)) =
            1 - (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i) := hk₀
        rw [hk₀'] at h1
        exact h1.symm.trans hti
      have hle_zero : 1 - (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i) ≤ 1 := by
        linarith [div_nonneg (show 0 ≤ psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y by
          linarith [hp.2.2 k₀]) (mul_pos (hV k₀ i) (hx i)).le]
      have hge_one : 1 ≤ 1 - (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i) := by
        by_contra hlt1
        push Not at hlt1
        have hmax_lt : max 0 (1 - (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i)) < 1 :=
          max_lt zero_lt_one hlt1
        linarith
      linarith
    have hdiv0 : (psi k₀ + V k₀ ⬝ᵥ x - U k₀ ⬝ᵥ y) / (V k₀ i * x i) = 0 := by linarith
    have hnum0 := (div_eq_zero_iff.mp hdiv0).resolve_right (mul_pos (hV k₀ i) (hx i)).ne'
    exact hk_strict k₀ (by linarith)
  · by_contra hle
    have h0 : dP r = 0 := le_antisymm (not_lt.mp hle) (hdP_nonneg r)
    have hpr : phi' r = 1 := by simp [dP] at h0; linarith
    have hmem := axialOutputMax_mem_stronglyEfficientFrontier hK hs hV hU hp hy r
    dsimp only [phi'] at hpr
    rw [hpr, sub_self, zero_mul, zero_smul, add_zero] at hmem
    rw [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU] at hmem
    obtain ⟨_, k₀, hk₀⟩ := hmem
    exact hk_strict k₀ hk₀

/-- Simplex-intersection scaling lower bound for weakly-max-RM feasible solutions. -/
lemma axial_scaling_factor_ge_one (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hfeas : IsWeakMaxRMFeasible (exfaPPS V U psi) x y theta phi) :
    let Q := exfaPPS V U psi
    let dM : Fin m → ℝ := fun i ↦ 1 - axialInputMin Q x y i
    let dP : Fin s → ℝ := fun r ↦ axialOutputMax Q x y r - 1
    (∀ i, 0 < dM i) → (∀ r, 0 < dP r) →
      1 ≤ (∑ i, (1 - theta i) / dM i) + ∑ r, (phi r - 1) / dP r := by
  intro Q dM dP hdM_pos hdP_pos
  by_contra hlt
  push Not at hlt
  let S : ℝ := (∑ i, (1 - theta i) / dM i) + ∑ r, (phi r - 1) / dP r
  change S < 1 at hlt
  have hS_nonneg : 0 ≤ S := by
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun r _ ↦ ?_)
    · exact div_nonneg (sub_nonneg.mpr (hfeas.1 i).2) (hdM_pos i).le
    · exact div_nonneg (sub_nonneg.mpr (hfeas.2.1 r)) (hdP_pos r).le
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · have hsum10 : ∑ i, (1 - theta i) / dM i = 0 := by
      have ha : 0 ≤ ∑ i, (1 - theta i) / dM i :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (sub_nonneg.mpr (hfeas.1 i).2) (hdM_pos i).le
      have hb : 0 ≤ ∑ r, (phi r - 1) / dP r :=
        Finset.sum_nonneg fun r _ ↦ div_nonneg (sub_nonneg.mpr (hfeas.2.1 r)) (hdP_pos r).le
      linarith
    have hsum20 : ∑ r, (phi r - 1) / dP r = 0 := by linarith
    have htheta1 : ∀ i, theta i = 1 := by
      intro i
      have hterm : (1 - theta i) / dM i = 0 := by
        have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (1 - theta j) / dM j := fun j _ ↦
          div_nonneg (sub_nonneg.mpr (hfeas.1 j).2) (hdM_pos j).le
        exact le_antisymm (hsum10 ▸ Finset.single_le_sum hnonneg (Finset.mem_univ i))
          (hnonneg i (Finset.mem_univ i))
      have hnum : 1 - theta i = 0 := (div_eq_zero_iff.mp hterm).resolve_right (hdM_pos i).ne'
      linarith
    have hphi1 : ∀ r, phi r = 1 := by
      intro r
      have hterm : (phi r - 1) / dP r = 0 := by
        have hnonneg : ∀ q ∈ Finset.univ, 0 ≤ (phi q - 1) / dP q := fun q _ ↦
          div_nonneg (sub_nonneg.mpr (hfeas.2.1 q)) (hdP_pos q).le
        exact le_antisymm (hsum20 ▸ Finset.single_le_sum hnonneg (Finset.mem_univ r))
          (hnonneg r (Finset.mem_univ r))
      have hnum : phi r - 1 = 0 := (div_eq_zero_iff.mp hterm).resolve_right (hdP_pos r).ne'
      linarith
    have hxy_weak : (x, y) ∈ weaklyEfficientFrontier Q := by
      have heq : (fun i ↦ theta i * x i, fun r ↦ phi r * y r) = (x, y) := by
        ext i <;> simp [htheta1, hphi1]
      exact heq ▸ hfeas.2.2
    have hxy_strong : (x, y) ∈ stronglyEfficientFrontier Q :=
      mem_stronglyEfficientFrontier_of_mem_weaklyEfficientFrontier_of_pos_input
        hK hm hs hV hU hxy_weak hx
    rw [mem_stronglyEfficientFrontier_exfaPPS_iff hK hs hV hU] at hxy_strong
    obtain ⟨_, k₀, hk₀⟩ := hxy_strong
    let r₀ : Fin s := ⟨0, hs⟩
    have hmem_out := (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r₀).1.2.2.2 k₀
    rw [dotProduct_add_smul_single] at hmem_out
    have hmul0 : dP r₀ * y r₀ * U k₀ r₀ ≤ 0 := by
      change (axialOutputMax Q x y r₀ - 1) * y r₀ * U k₀ r₀ ≤ 0
      linarith
    have hpos_prod : 0 < dP r₀ * y r₀ * U k₀ r₀ :=
      mul_pos (mul_pos (hdP_pos r₀) (hy r₀)) (hU k₀ r₀)
    exact hpos_prod.not_ge hmul0
  · by_cases hzero : ∃ i₀ : Fin m, theta i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hbi := axialInputMin_bounds_and_mem hK hV hp hx i₀
      have hdM_le : dM i₀ ≤ 1 := by change 1 - axialInputMin Q x y i₀ ≤ 1; linarith [hbi.1]
      have hterm_ge : 1 ≤ (1 - theta i₀) / dM i₀ := by
        rw [hi₀, sub_zero, one_le_div (hdM_pos i₀)]
        exact hdM_le
      have hS_ge : 1 ≤ S := by
        have h1 : (1 - theta i₀) / dM i₀ ≤ ∑ i, (1 - theta i) / dM i :=
          Finset.single_le_sum
            (fun i _ ↦ div_nonneg (sub_nonneg.mpr (hfeas.1 i).2) (hdM_pos i).le)
            (Finset.mem_univ i₀)
        have h2 : 0 ≤ ∑ r, (phi r - 1) / dP r :=
          Finset.sum_nonneg fun r _ ↦ div_nonneg (sub_nonneg.mpr (hfeas.2.1 r)) (hdP_pos r).le
        linarith
      exact hlt.not_ge hS_ge
    · push Not at hzero
      have htheta_pos : ∀ i, 0 < theta i := fun i ↦
        lt_of_le_of_ne (hfeas.1 i).1 (Ne.symm (hzero i))
      have hstrong : (fun i ↦ theta i * x i, fun r ↦ phi r * y r) ∈
          stronglyEfficientFrontier Q :=
        mem_stronglyEfficientFrontier_of_mem_weaklyEfficientFrontier_of_pos_input
          hK hm hs hV hU hfeas.2.2 fun i ↦ mul_pos (htheta_pos i) (hx i)
      let alpha : ℝ := S⁻¹
      have halpha_gt : 1 < alpha := (one_lt_inv₀ hSpos).mpr hlt
      let x'' : Fin m → ℝ := fun i ↦ (1 - alpha * (1 - theta i)) * x i
      let y'' : Fin s → ℝ := fun r ↦ (1 + alpha * (phi r - 1)) * y r
      have hx''_nonneg : ∀ i, 0 ≤ x'' i := by
        intro i
        have hle1 : alpha * (1 - theta i) ≤ 1 := by
          have h1 : (1 - theta i) / dM i ≤ S := by
            have ha : (1 - theta i) / dM i ≤ ∑ j, (1 - theta j) / dM j :=
              Finset.single_le_sum
                (fun j _ ↦ div_nonneg (sub_nonneg.mpr (hfeas.1 j).2) (hdM_pos j).le)
                (Finset.mem_univ i)
            have hb : 0 ≤ ∑ r, (phi r - 1) / dP r :=
              Finset.sum_nonneg fun r _ ↦
                div_nonneg (sub_nonneg.mpr (hfeas.2.1 r)) (hdP_pos r).le
            linarith
          have h2 : alpha * (1 - theta i) ≤ dM i := by
            rw [inv_mul_eq_div, div_le_iff₀ hSpos, ← div_le_iff₀' (hdM_pos i)]
            exact h1
          have hbi := axialInputMin_bounds_and_mem hK hV hp hx i
          have hdM_le : dM i ≤ 1 := by
            change 1 - axialInputMin Q x y i ≤ 1
            linarith [hbi.1]
          exact h2.trans hdM_le
        exact mul_nonneg (sub_nonneg.mpr hle1) (hx i).le
      have hy''_nonneg : ∀ r, 0 ≤ y'' r := fun r ↦
        mul_nonneg (add_nonneg zero_le_one
          (mul_nonneg (inv_pos.mpr hSpos).le (sub_nonneg.mpr (hfeas.2.1 r)))) (hy r).le
      have hxy''_mem : (x'', y'') ∈ Q := by
        refine ⟨hx''_nonneg, hy''_nonneg, fun k ↦ ?_⟩
        have hax : ∀ i, (x - (dM i * x i) • Pi.single i 1, y) ∈ Q := fun i ↦
          (axialInputMin_bounds_and_mem hK hV hp hx i).2.2
        have hay : ∀ r, (x, y + (dP r * y r) • Pi.single r 1) ∈ Q := fun r ↦
          (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r).1.2
        have hin_k : ∀ i, -(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dM i * (V k i * x i) ≤ 0 := by
          intro i
          have hk := (hax i).2.2 k
          rw [dotProduct_sub_smul_single] at hk
          linarith
        have hout_k : ∀ r, -(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dP r * (U k r * y r) ≤ 0 := by
          intro r
          have hk := (hay r).2.2 k
          rw [dotProduct_add_smul_single] at hk
          linarith
        have hcomb : (∑ i, ((1 - theta i) / dM i) *
            (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dM i * (V k i * x i))) +
            (∑ r, ((phi r - 1) / dP r) *
            (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dP r * (U k r * y r))) ≤ 0 := by
          refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_) (Finset.sum_nonpos fun r _ ↦ ?_)
          · exact mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (sub_nonneg.mpr (hfeas.1 i).2) (hdM_pos i).le) (hin_k i)
          · exact mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (sub_nonneg.mpr (hfeas.2.1 r)) (hdP_pos r).le) (hout_k r)
        have hsimplify : (∑ i, ((1 - theta i) / dM i) *
            (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dM i * (V k i * x i))) +
            (∑ r, ((phi r - 1) / dP r) *
            (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dP r * (U k r * y r))) =
            S * (-(V k ⬝ᵥ x'') + U k ⬝ᵥ y'' - psi k) := by
          have h1 : ∀ i, ((1 - theta i) / dM i) *
              (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dM i * (V k i * x i)) =
              ((1 - theta i) / dM i) * (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k) +
              (1 - theta i) * (V k i * x i) := fun i ↦ by
            have hne : dM i ≠ 0 := (hdM_pos i).ne'
            field_simp
          have h2 : ∀ r, ((phi r - 1) / dP r) *
              (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k + dP r * (U k r * y r)) =
              ((phi r - 1) / dP r) * (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k) +
              (phi r - 1) * (U k r * y r) := fun r ↦ by
            have hne : dP r ≠ 0 := (hdP_pos r).ne'
            field_simp
          simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.sum_mul]
          have hVx'' : V k ⬝ᵥ x'' = V k ⬝ᵥ x - alpha * ∑ i, (1 - theta i) * (V k i * x i) := by
            have hterm : ∀ i, V k i * x'' i =
                V k i * x i - alpha * ((1 - theta i) * (V k i * x i)) := fun i ↦ by
              dsimp only [x'']
              ring
            simp only [dotProduct]
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hUy'' : U k ⬝ᵥ y'' = U k ⬝ᵥ y + alpha * ∑ r, (phi r - 1) * (U k r * y r) := by
            have hterm : ∀ r, U k r * y'' r =
                U k r * y r + alpha * ((phi r - 1) * (U k r * y r)) := fun r ↦ by
              dsimp only [y'']
              ring
            simp only [dotProduct]
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hVx'', hUy'']
          have hS_alpha : S * alpha = 1 := mul_inv_cancel₀ hSpos.ne'
          calc (∑ i, (1 - theta i) / dM i) * (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k) +
                (∑ i, (1 - theta i) * (V k i * x i)) +
                ((∑ r, (phi r - 1) / dP r) * (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k) +
                ∑ r, (phi r - 1) * (U k r * y r))
              = S * (-(V k ⬝ᵥ x) + U k ⬝ᵥ y - psi k) +
                  (S * alpha) * (∑ i, (1 - theta i) * (V k i * x i)) +
                  (S * alpha) * (∑ r, (phi r - 1) * (U k r * y r)) := by
                rw [hS_alpha, one_mul, one_mul]
                simp only [S]
                ring
            _ = S * (-(V k ⬝ᵥ x - alpha * ∑ i, (1 - theta i) * (V k i * x i)) +
                  (U k ⬝ᵥ y + alpha * ∑ r, (phi r - 1) * (U k r * y r)) - psi k) := by
                ring
        rw [hsimplify] at hcomb
        have hle0 : -(V k ⬝ᵥ x'') + U k ⬝ᵥ y'' - psi k ≤ 0 :=
          nonpos_of_mul_nonpos_right hcomb hSpos
        linarith
      have hx''_le : x'' ≤ fun i ↦ theta i * x i := by
        intro i
        change (1 - alpha * (1 - theta i)) * x i ≤ theta i * x i
        refine mul_le_mul_of_nonneg_right ?_ (hx i).le
        have h0 : 0 ≤ 1 - theta i := sub_nonneg.mpr (hfeas.1 i).2
        linarith [le_mul_of_one_le_left h0 halpha_gt.le]
      have hy''_ge : (fun r ↦ phi r * y r) ≤ y'' := by
        intro r
        change phi r * y r ≤ (1 + alpha * (phi r - 1)) * y r
        refine mul_le_mul_of_nonneg_right ?_ (hy r).le
        have h0 : 0 ≤ phi r - 1 := sub_nonneg.mpr (hfeas.2.1 r)
        linarith [le_mul_of_one_le_left h0 halpha_gt.le]
      have hne : (x'', y'') ≠ (fun i ↦ theta i * x i, fun r ↦ phi r * y r) := by
        intro heq
        have hx_eq : ∀ i, theta i = 1 := by
          intro i
          have hci := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.1 i) heq
          change (1 - alpha * (1 - theta i)) * x i = theta i * x i at hci
          have hci' : 1 - alpha * (1 - theta i) = theta i := mul_right_cancel₀ (hx i).ne' hci
          have hprod : (alpha - 1) * (1 - theta i) = 0 := by linarith
          rcases mul_eq_zero.mp hprod with ha1 | ht1
          · linarith
          · linarith
        have hy_eq : ∀ r, phi r = 1 := by
          intro r
          have hcr := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.2 r) heq
          change (1 + alpha * (phi r - 1)) * y r = phi r * y r at hcr
          have hcr' : 1 + alpha * (phi r - 1) = phi r := mul_right_cancel₀ (hy r).ne' hcr
          have hprod : (alpha - 1) * (phi r - 1) = 0 := by linarith
          rcases mul_eq_zero.mp hprod with ha1 | hp1
          · linarith
          · linarith
        have hS1 : S = 0 := by
          simp [S, hx_eq, hy_eq]
        exact hSpos.ne' hS1
      exact hstrong.2 (x'', y'') hne hx''_le hy''_ge hxy''_mem

/-- **Single-item reduction of $G^w$**: for any $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap
\mathbb{R}^{m+s}_{++}$,
$$G^w(\bm{x}, \bm{y}) = \max\left\{
\max_{i=1,\dots,m} g(\bm{e} - (1 - \theta'_i)\bm{e}_i, \bm{e}),\;
\max_{r=1,\dots,s} g(\bm{e}, \bm{e} + (\phi'_r - 1)\bm{e}_r) \right\}.$$ -/
theorem weakMaxRM_eq_max_axial (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    let Q := exfaPPS V U psi
    let theta' := axialInputMin Q x y
    let phi' := axialOutputMax Q x y
    weakMaxRM Q x y = max
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
        russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ)))
      (Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun r ↦
        russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1)) := by
  intro Q theta' phi'
  have hms : 0 < m + s := by omega
  have hBdd : BddAbove {val : ℝ | ∃ t p, IsWeakMaxRMFeasible Q x y t p ∧ val = russellObj t p} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, p, hf, rfl⟩
    exact russellObj_le_one_of_bounds (fun i ↦ (hf.1 i).2) hf.2.1
  have hin_feas : ∀ i : Fin m,
      IsWeakMaxRMFeasible Q x y (fun j ↦ if j = i then theta' i else 1)
        (fun _ : Fin s ↦ (1 : ℝ)) := by
    intro i
    have hbi := axialInputMin_bounds_and_mem hK hV hp hx i
    refine ⟨fun j ↦ ?_, fun _ ↦ le_rfl, ?_⟩
    · by_cases hj : j = i
      · subst hj
        dsimp only
        simp only [↓reduceIte]
        exact ⟨hbi.1, hbi.2.1⟩
      · simp [hj]
    · have heq : (fun j ↦ (if j = i then theta' i else 1) * x j, fun r ↦ (1 : ℝ) * y r) =
          (x - ((1 - theta' i) * x i) • Pi.single i 1, y) := by
        ext j
        · dsimp only
          rw [sub_smul_single_apply]
          by_cases hj : j = i
          · subst hj; simp; ring
          · simp [hj]
        · simp
      rw [heq]
      exact axialInputMin_mem_weaklyEfficientFrontier hK hm hs hV hU hp hx i
  have hout_feas : ∀ r : Fin s,
      IsWeakMaxRMFeasible Q x y (fun _ : Fin m ↦ (1 : ℝ))
        (fun q ↦ if q = r then phi' r else 1) := by
    intro r
    have hgr := (isGreatest_axialOutputMax_exfaPPS hK hU hp hy r).1
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun q ↦ ?_, ?_⟩
    · by_cases hq : q = r
      · subst hq
        dsimp only
        simp only [↓reduceIte]
        exact hgr.1
      · simp [hq]
    · have heq : (fun i ↦ (1 : ℝ) * x i, fun q ↦ (if q = r then phi' r else 1) * y q) =
          (x, y + ((phi' r - 1) * y r) • Pi.single r 1) := by
        ext q
        · simp
        · dsimp only
          rw [add_smul_single_apply]
          by_cases hq : q = r
          · subst hq; simp; ring
          · simp [hq]
      rw [heq]
      exact stronglyEfficientFrontier_subset_weaklyEfficientFrontier hms Q
        (axialOutputMax_mem_stronglyEfficientFrontier hK hs hV hU hp hy r)
  refine le_antisymm ?_ ?_
  · rw [weakMaxRM_def]
    refine csSup_le ⟨_, ⟨_, _, hin_feas ⟨0, hm⟩, rfl⟩⟩ ?_
    rintro _ ⟨theta, phi, hfeas, rfl⟩
    let dM : Fin m → ℝ := fun i ↦ 1 - theta' i
    let dP : Fin s → ℝ := fun r ↦ phi' r - 1
    by_cases hstrong : (x, y) ∈ stronglyEfficientFrontier Q
    · have htheta1 : ∀ i, theta i = 1 := by
        intro i
        by_contra hne1
        have hlt1 : theta i < 1 := lt_of_le_of_ne (hfeas.1 i).2 hne1
        have hne_pair : (fun j ↦ theta j * x j, fun r ↦ phi r * y r) ≠ (x, y) := by
          intro heq
          have hci := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.1 i) heq
          simp only at hci
          have h1 : theta i * x i < 1 * x i := mul_lt_mul_of_pos_right hlt1 (hx i)
          linarith
        exact hstrong.2 _ hne_pair
          (fun j ↦ mul_le_of_le_one_left (hx j).le (hfeas.1 j).2)
          (fun r ↦ le_mul_of_one_le_left (hy r).le (hfeas.2.1 r))
          hfeas.2.2.1
      have hphi1 : ∀ r, phi r = 1 := by
        intro r
        by_contra hne1
        have hgt1 : 1 < phi r := lt_of_le_of_ne (hfeas.2.1 r) (Ne.symm hne1)
        have hne_pair : (fun j ↦ theta j * x j, fun q ↦ phi q * y q) ≠ (x, y) := by
          intro heq
          have hcr := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.2 r) heq
          simp only at hcr
          have h1 : 1 * y r < phi r * y r := mul_lt_mul_of_pos_right hgt1 (hy r)
          linarith
        exact hstrong.2 _ hne_pair
          (fun j ↦ mul_le_of_le_one_left (hx j).le (hfeas.1 j).2)
          (fun q ↦ le_mul_of_one_le_left (hy q).le (hfeas.2.1 q))
          hfeas.2.2.1
      have hobj1 : russellObj theta phi = 1 := by
        have ht : theta = fun _ ↦ 1 := funext htheta1
        have hp' : phi = fun _ ↦ 1 := funext hphi1
        rw [ht, hp', russellObj_one_one hms]
      rw [hobj1]
      have hphi0_le : phi' ⟨0, hs⟩ ≤ 1 := by
        by_contra hgt1
        push Not at hgt1
        have hmem_out := (isGreatest_axialOutputMax_exfaPPS hK hU hp hy ⟨0, hs⟩).1.2
        have hne_pair :
            (x, y + ((phi' ⟨0, hs⟩ - 1) * y ⟨0, hs⟩) • Pi.single ⟨0, hs⟩ 1) ≠ (x, y) := by
          intro heq
          have hcr := congrArg (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ q.2 ⟨0, hs⟩) heq
          dsimp only at hcr
          rw [add_smul_single_apply] at hcr
          simp only [↓reduceIte] at hcr
          have hpos_prod : 0 < (phi' ⟨0, hs⟩ - 1) * y ⟨0, hs⟩ :=
            mul_pos (sub_pos.mpr hgt1) (hy ⟨0, hs⟩)
          linarith
        have hy_le : y ≤ y + ((phi' ⟨0, hs⟩ - 1) * y ⟨0, hs⟩) • Pi.single ⟨0, hs⟩ 1 := by
          intro r
          rw [add_smul_single_apply]
          by_cases hr : r = ⟨0, hs⟩
          · subst hr
            simp only [↓reduceIte]
            linarith [(mul_pos (sub_pos.mpr hgt1) (hy ⟨0, hs⟩)).le]
          · simp [hr]
        exact hstrong.2 _ hne_pair le_rfl hy_le hmem_out
      have hphi0_eq : phi' ⟨0, hs⟩ = 1 :=
        le_antisymm hphi0_le (isGreatest_axialOutputMax_exfaPPS hK hU hp hy ⟨0, hs⟩).1.1
      have hcand :
          russellObj (fun _ : Fin m ↦ (1 : ℝ))
            (fun q ↦ if q = ⟨0, hs⟩ then phi' ⟨0, hs⟩ else 1) = 1 := by
        rw [hphi0_eq]
        simp [russellObj_one_one hms]
      calc (1 : ℝ)
          = russellObj (fun _ : Fin m ↦ (1 : ℝ))
              (fun q ↦ if q = ⟨0, hs⟩ then phi' ⟨0, hs⟩ else 1) :=
            hcand.symm
        _ ≤ Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
              (fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ))
                (fun q ↦ if q = r then phi' r else 1)) :=
            Finset.le_sup'
              (fun r ↦ russellObj (fun _ : Fin m ↦ (1 : ℝ))
                (fun q ↦ if q = r then phi' r else 1))
              (Finset.mem_univ ⟨0, hs⟩)
        _ ≤ max _ _ := le_max_right _ _
    · obtain ⟨hdM_pos, hdP_pos⟩ :=
        axial_pos_of_not_mem_stronglyEfficientFrontier hK hs hV hU hp hx hy hstrong
      let S : ℝ := (∑ i, (1 - theta i) / dM i) + ∑ r, (phi r - 1) / dP r
      have hS1 : 1 ≤ S :=
        axial_scaling_factor_ge_one hK hm hs hV hU hp hx hy hfeas hdM_pos hdP_pos
      have hSpos : 0 < S := zero_lt_one.trans_le hS1
      let alpha : ℝ := S⁻¹
      have halpha_pos : 0 < alpha := inv_pos.mpr hSpos
      have halpha_le : alpha ≤ 1 := inv_le_one_of_one_le₀ hS1
      let wM : Fin m → ℝ := fun i ↦ (1 - theta i) / (S * dM i)
      let wP : Fin s → ℝ := fun r ↦ (phi r - 1) / (S * dP r)
      have hwM0 : ∀ i, 0 ≤ wM i := fun i ↦
        div_nonneg (sub_nonneg.mpr (hfeas.1 i).2) (mul_pos hSpos (hdM_pos i)).le
      have hwP0 : ∀ r, 0 ≤ wP r := fun r ↦
        div_nonneg (sub_nonneg.mpr (hfeas.2.1 r)) (mul_pos hSpos (hdP_pos r)).le
      have hw_sum : (∑ i, wM i) + ∑ r, wP r = 1 := by
        have h1 : ∑ i, wM i = (∑ i, (1 - theta i) / dM i) / S := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [wM]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm S⁻¹, mul_assoc]
        have h2 : ∑ r, wP r = (∑ r, (phi r - 1) / dP r) / S := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [wP]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm S⁻¹, mul_assoc]
        rw [h1, h2, ← add_div]; exact div_self hSpos.ne'
      let w : Fin m ⊕ Fin s → ℝ := Sum.elim wM wP
      let t : Fin m ⊕ Fin s → ℝ := Sum.elim (fun _ ↦ 0) dP
      have hw0 : ∀ z ∈ Finset.univ, 0 ≤ w z := fun z _ ↦ by
        rcases z with i | r; exacts [hwM0 i, hwP0 r]
      have hw1 : ∑ z : Fin m ⊕ Fin s, w z = 1 := by simpa [Fintype.sum_sum_type, w] using hw_sum
      have ht0 : ∀ z ∈ Finset.univ, 0 ≤ t z := fun z _ ↦ by
        rcases z with i | r; exacts [le_rfl, (hdP_pos r).le]
      have hjensen := inv_one_add_jensen Finset.univ w t hw0 hw1 ht0
      have hT_eq : ∑ z : Fin m ⊕ Fin s, w z * t z = alpha * ∑ r, (phi r - 1) := by
        simp only [Fintype.sum_sum_type, w, t, Sum.elim_inl, Sum.elim_inr, mul_zero,
          Finset.sum_const_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdPne : dP r ≠ 0 := (hdP_pos r).ne'
        simp only [wP, alpha]; field_simp
      have hRHS_eq : ∑ z : Fin m ⊕ Fin s, w z * (1 + t z)⁻¹ =
          (∑ i, wM i) + ∑ r, wP r * (phi' r)⁻¹ := by
        simp only [Fintype.sum_sum_type, w, t, Sum.elim_inl, Sum.elim_inr, add_zero, inv_one,
          mul_one]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have : 1 + dP r = phi' r := by simp [dP]
        rw [this]
      have htheta_step : ∑ i, theta i ≤ (m : ℝ) - alpha * ∑ i, (1 - theta i) := by
        have h1 : ∀ i, theta i ≤ 1 - alpha * (1 - theta i) := fun i ↦ by
          linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hfeas.1 i).2) halpha_le]
        calc ∑ i, theta i ≤ ∑ i : Fin m, (1 - alpha * (1 - theta i)) :=
              Finset.sum_le_sum fun i _ ↦ h1 i
          _ = (m : ℝ) - alpha * ∑ i, (1 - theta i) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                mul_one, ← Finset.mul_sum]
      have halpha_theta_eq : alpha * ∑ i, (1 - theta i) = ∑ i, wM i * dM i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdMne : dM i ≠ 0 := (hdM_pos i).ne'
        simp only [wM, alpha]; field_simp
      have hphi_step : ∑ r, (phi r)⁻¹ ≤ (s : ℝ) - 1 + (1 + alpha * ∑ r, (phi r - 1))⁻¹ := by
        have hinv_alpha : ∀ r, (phi r)⁻¹ ≤ (1 + alpha * (phi r - 1))⁻¹ := fun r ↦
          inv_anti₀ (by linarith [mul_nonneg halpha_pos.le (sub_nonneg.mpr (hfeas.2.1 r))])
            (by linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hfeas.2.1 r)) halpha_le])
        calc ∑ r, (phi r)⁻¹ ≤ ∑ r, (1 + alpha * (phi r - 1))⁻¹ :=
              Finset.sum_le_sum fun r _ ↦ hinv_alpha r
          _ ≤ (s : ℝ) - 1 + (1 + ∑ r, alpha * (phi r - 1))⁻¹ :=
              inv_sum_one_add_le (fun r ↦ alpha * (phi r - 1))
                fun r ↦ mul_nonneg halpha_pos.le (sub_nonneg.mpr (hfeas.2.1 r))
          _ = (s : ℝ) - 1 + (1 + alpha * ∑ r, (phi r - 1))⁻¹ := by rw [← Finset.mul_sum]
      let M := max
        (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
          russellObj (fun j ↦ if j = i then theta' i else 1) (fun _ : Fin s ↦ (1 : ℝ)))
        (Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun r ↦
          russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r then phi' r else 1))
      have hin_le_M : ∀ i : Fin m, ((m : ℝ) + s - dM i) / ((m : ℝ) + s) ≤ M := by
        intro i
        have h1 : russellObj (fun j ↦ if j = i then theta' i else 1)
            (fun _ : Fin s ↦ (1 : ℝ)) ≤ M :=
          (Finset.le_sup' (f := fun i' ↦
            russellObj (fun j ↦ if j = i' then theta' i' else 1) (fun _ : Fin s ↦ (1 : ℝ)))
            (Finset.mem_univ i)).trans (le_max_left _ _)
        rw [russellObj_axial_input_eq hms] at h1
        have heq : (m : ℝ) + s - dM i = (m : ℝ) + s - 1 + theta' i := by simp [dM]; ring
        rwa [heq]
      have hout_le_M : ∀ r : Fin s, ((m : ℝ) + s - 1 + (phi' r)⁻¹) / ((m : ℝ) + s) ≤ M := by
        intro r
        have h1 : russellObj (fun _ : Fin m ↦ (1 : ℝ))
            (fun q ↦ if q = r then phi' r else 1) ≤ M :=
          (Finset.le_sup' (f := fun r' ↦
            russellObj (fun _ : Fin m ↦ (1 : ℝ)) (fun q ↦ if q = r' then phi' r' else 1))
            (Finset.mem_univ r)).trans (le_max_right _ _)
        rwa [russellObj_axial_output_eq hms] at h1
      have hms_pos : (0 : ℝ) < (m : ℝ) + s := by exact_mod_cast hms
      have hin_mul : ∀ i, (m : ℝ) + s - dM i ≤ ((m : ℝ) + s) * M := fun i ↦
        mul_comm M ((m : ℝ) + s) ▸ (div_le_iff₀ hms_pos).mp (hin_le_M i)
      have hout_mul : ∀ r, (m : ℝ) + s - 1 + (phi' r)⁻¹ ≤ ((m : ℝ) + s) * M := fun r ↦
        mul_comm M ((m : ℝ) + s) ▸ (div_le_iff₀ hms_pos).mp (hout_le_M r)
      have hweighted : (∑ i, wM i * ((m : ℝ) + s - dM i)) +
          (∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹)) ≤ ((m : ℝ) + s) * M := by
        calc (∑ i, wM i * ((m : ℝ) + s - dM i)) + (∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹))
            ≤ (∑ i, wM i * (((m : ℝ) + s) * M)) + (∑ r, wP r * (((m : ℝ) + s) * M)) :=
              add_le_add
                (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hin_mul i) (hwM0 i))
                (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hout_mul r) (hwP0 r))
          _ = ((∑ i, wM i) + ∑ r, wP r) * (((m : ℝ) + s) * M) := by
              simp only [← Finset.sum_mul]; ring
          _ = ((m : ℝ) + s) * M := by rw [hw_sum, one_mul]
      have hweighted_eq : (∑ i, wM i * ((m : ℝ) + s - dM i)) +
          (∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹)) =
          (m : ℝ) + s - 1 + ((∑ i, wM i) - alpha * ∑ i, (1 - theta i) +
            ∑ r, wP r * (phi' r)⁻¹) := by
        have hA : ∑ i, wM i * ((m : ℝ) + s - dM i) =
            (∑ i, wM i) * ((m : ℝ) + s) - alpha * ∑ i, (1 - theta i) := by
          rw [halpha_theta_eq]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hB : ∑ r, wP r * ((m : ℝ) + s - 1 + (phi' r)⁻¹) =
            (∑ r, wP r) * ((m : ℝ) + s - 1) + ∑ r, wP r * (phi' r)⁻¹ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hwP_eq : ∑ r, wP r = 1 - ∑ i, wM i := by linarith
        rw [hA, hB, hwP_eq]; ring
      have hcombined : (m : ℝ) + s - 1 + ((1 + alpha * ∑ r, (phi r - 1))⁻¹ -
          alpha * ∑ i, (1 - theta i)) ≤ ((m : ℝ) + s) * M := by
        rw [hT_eq, hRHS_eq] at hjensen; linarith
      rw [russellObj_def, div_le_iff₀ hms_pos]; linarith
  · refine max_le (Finset.sup'_le _ _ fun i _ ↦ le_csSup hBdd ⟨_, _, hin_feas i, rfl⟩)
      (Finset.sup'_le _ _ fun r _ ↦ le_csSup hBdd ⟨_, _, hout_feas r, rfl⟩)

end AxialReduction

end Papers.arxiv_2312_15422
