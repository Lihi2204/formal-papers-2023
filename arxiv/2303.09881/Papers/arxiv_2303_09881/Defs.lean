module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.AbsSmooth.Calculus
public import PaperLib.Optimization.Nonconvex.DirectionalStationarity

/-!
# Core Definitions for the Abs-Smooth Frank-Wolfe Framework (`arXiv:2303.09881v2`)

Formalizes the foundational definitions, optimality notions, algorithms, and open convergence
conjecture from Kreimeier, Pokutta, Walther, and Woodstock, *On a Frank-Wolfe Approach for
Abs-smooth Functions* (`arXiv:2303.09881v2`).

## Main declarations

- `Papers.arxiv_2303_09881.IsFirstOrderMinimal`,
  `Papers.arxiv_2303_09881.isFirstOrderMinimal_univ_iff_isDStationary`:
  first-order minimality (d-stationarity) over a constraint set `C` via nonnegativity of the
  right-hand Bouligand directional derivative (Section 1.2).
- `Papers.arxiv_2303_09881.genFrankWolfeGapAt`, `Papers.arxiv_2303_09881.genFrankWolfeGap`,
  `Papers.arxiv_2303_09881.genFrankWolfeGapAt_ofContDiff`:
  pointwise and supremum generalized Frank-Wolfe gap `max_{v ∈ C} -Δf(x; α(v - x)) / α`
  (Section 2.1) and reduction to the classical Frank-Wolfe gap (Section 2.2).
- `Papers.arxiv_2303_09881.IsASFWSubproblemSol`, `Papers.arxiv_2303_09881.IsVanillaFWSequence`,
  `Papers.arxiv_2303_09881.IsASFWSequence`,
  `Papers.arxiv_2303_09881.isASFWSequence_ofContDiff_iff_isVanillaFWSequence`,
  `Papers.arxiv_2303_09881.IsMonotoneASFWSequence`,
  `Papers.arxiv_2303_09881.IsShortStepASFWSequence`:
  piecewise linear subproblem (Section 3), vanilla Frank-Wolfe (Algorithm 1),
  Abs-Smooth Frank-Wolfe (Algorithm 2), monotone ASFW (Remark 2.6(2)), and
  short-step ASFW (Remark 2.6(3)).
- `Papers.arxiv_2303_09881.IsOneStepAASMSol`,
  `Papers.arxiv_2303_09881.IsOneStepAASMSequence`,
  `Papers.arxiv_2303_09881.LocalMinSubproblemConvergenceConjecture`:
  one-step Adapted Active Signature Method subproblem solver (Algorithm 3), the resulting
  inexact ASFW iteration, and the authors' open conjecture on local subproblem minimizers.

## Source correspondence

Corresponds to `arXiv:2303.09881v2`:
- First-order minimality (Sections 1.2 & 2.2): `IsFirstOrderMinimal`,
  `isFirstOrderMinimal_univ_iff_isDStationary`.
- Algorithm 1 (Frank-Wolfe): `IsVanillaFWSequence`.
- Generalized Frank-Wolfe gap and smooth reduction (Sections 2.1 & 2.2): `genFrankWolfeGapAt`,
  `genFrankWolfeGap`, `genFrankWolfeGapAt_ofContDiff`.
- Algorithm 2 (ASFW) and the piecewise linear subproblem (Sections 2.1 & 3): `IsASFWSubproblemSol`,
  `IsASFWSequence`, `isASFWSequence_ofContDiff_iff_isVanillaFWSequence`.
- Remark 2.6(2)–(3): `IsMonotoneASFWSequence`, `IsShortStepASFWSequence`.
- Algorithm 3 (AASM) & Section 3.2: `IsOneStepAASMSol`, `IsOneStepAASMSequence`,
  `LocalMinSubproblemConvergenceConjecture`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### First-order minimality (d-stationarity) -/

section OptimalityDefs

variable {n : ℕ}

/-- A point `xBar` is first-order minimal (d-stationary) for `f` over `C` if the right-hand
Bouligand directional derivative `f'(xBar; v - xBar)` is nonnegative for every `v ∈ C`
(Section 1.2). -/
@[nolint defsWithUnderscore]
def IsFirstOrderMinimal (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ v ∈ C, 0 ≤ rightDirectionalDeriv f xBar (v - xBar)

/-- Definitional unfolding lemma for `IsFirstOrderMinimal`. -/
theorem isFirstOrderMinimal_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsFirstOrderMinimal f C xBar ↔
      ∀ v ∈ C, 0 ≤ rightDirectionalDeriv f xBar (v - xBar) :=
  Iff.rfl

/-- Unconstrained first-order minimality (`C = Set.univ`) coincides with `IsDStationary`. -/
theorem isFirstOrderMinimal_univ_iff_isDStationary (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    IsFirstOrderMinimal f Set.univ xBar ↔ IsDStationary f xBar := by
  rw [isFirstOrderMinimal_def, isDStationary_iff]
  constructor
  · intro h dir
    simpa using h (xBar + dir) (Set.mem_univ _)
  · intro h v _
    exact h (v - xBar)

end OptimalityDefs

/-! ### Generalized Frank-Wolfe gap -/

section GapDefs

variable {d n s : ℕ}

/-- Pointwise generalized Frank-Wolfe gap `-Δf(x; α (v - x)) / α` at candidate `v` with step size
`α` (Section 2.1). -/
@[nolint defsWithUnderscore]
noncomputable def genFrankWolfeGapAt (R : AbsSmoothForm d n s)
    (x v : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  -(R.absLinearize x (α • (v - x))) / α

/-- Definitional unfolding lemma for `genFrankWolfeGapAt`. -/
theorem genFrankWolfeGapAt_def (R : AbsSmoothForm d n s)
    (x v : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    genFrankWolfeGapAt R x v α = -(R.absLinearize x (α • (v - x))) / α := by
  rfl

/-- Evaluating the pointwise generalized Frank-Wolfe gap at `v = x` yields `0`. -/
@[simp]
theorem genFrankWolfeGapAt_self (R : AbsSmoothForm d n s)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    genFrankWolfeGapAt R x x α = 0 := by
  simp [genFrankWolfeGapAt_def]

/-- For a $C^d$ smooth function (`1 ≤ d`) and `α ≠ 0`, `genFrankWolfeGapAt` reduces to the
classical linear Frank-Wolfe gap `-(fderiv ℝ f x (v - x))` (Section 2.2). -/
theorem genFrankWolfeGapAt_ofContDiff (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ d f) (x v : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≠ 0) :
    genFrankWolfeGapAt (ofContDiff hf) x v α = -(fderiv ℝ f x (v - x)) := by
  rw [genFrankWolfeGapAt_def, absLinearize_ofContDiff hd hf, map_smul, smul_eq_mul]
  field_simp [hα]

/-- Supremum generalized Frank-Wolfe gap `sup_{v ∈ C} -Δf(x; α (v - x)) / α`
(Section 2.1). -/
@[nolint defsWithUnderscore]
noncomputable def genFrankWolfeGap (R : AbsSmoothForm d n s)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  sSup ((fun v ↦ genFrankWolfeGapAt R x v α) '' C)

/-- Definitional unfolding lemma for `genFrankWolfeGap`. -/
theorem genFrankWolfeGap_def (R : AbsSmoothForm d n s)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    genFrankWolfeGap R C x α = sSup ((fun v ↦ genFrankWolfeGapAt R x v α) '' C) := by
  rfl

/-- For `x ∈ C` and a bounded-above gap image, `genFrankWolfeGap R C x α` is nonnegative. -/
theorem genFrankWolfeGap_nonneg (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (α : ℝ)
    (hbdd : BddAbove ((fun v ↦ genFrankWolfeGapAt R x v α) '' C)) :
    0 ≤ genFrankWolfeGap R C x α := by
  rw [genFrankWolfeGap_def, ← genFrankWolfeGapAt_self R x α]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

end GapDefs

/-! ### Subproblem solutions and Frank-Wolfe / ASFW algorithms -/

section AlgorithmDefs

variable {d n s : ℕ}

/-- A point `v ∈ C` solves the piecewise linear ASFW subproblem (Line 3 of Algorithm 2 (ASFW),
Section 3) if it minimizes `w ↦ R.absLinearize x (α • (w - x))` over `C`. -/
@[nolint defsWithUnderscore]
def IsASFWSubproblemSol (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  v ∈ C ∧ ∀ w ∈ C, R.absLinearize x (α • (v - x)) ≤ R.absLinearize x (α • (w - x))

/-- Definitional unfolding lemma for `IsASFWSubproblemSol`. -/
theorem isASFWSubproblemSol_def (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    IsASFWSubproblemSol R C x α v ↔
      v ∈ C ∧ ∀ w ∈ C, R.absLinearize x (α • (v - x)) ≤ R.absLinearize x (α • (w - x)) :=
  Iff.rfl

/-- For a $C^d$ smooth function (`1 ≤ d`) and `0 < α`, solving the ASFW subproblem is equivalent to
solving the linear minimization oracle `v ∈ argmin_{w ∈ C} Df(x)(w)` of Algorithm 1 (Frank-Wolfe,
Line 3). -/
theorem isASFWSubproblemSol_ofContDiff_iff (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ d f) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) (v : EuclideanSpace ℝ (Fin n)) :
    IsASFWSubproblemSol (ofContDiff hf) C x α v ↔
      v ∈ C ∧ ∀ w ∈ C, fderiv ℝ f x v ≤ fderiv ℝ f x w := by
  rw [isASFWSubproblemSol_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [absLinearize_ofContDiff hd hf, absLinearize_ofContDiff hd hf, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_le_mul_iff_right₀ hα, map_sub, map_sub]
  constructor <;> intro h <;> linarith

/-- Iterate sequence `(x_t, v_t)` generated by the classical Frank-Wolfe algorithm
(Algorithm 1) for a differentiable objective `f` over `C`. -/
@[nolint defsWithUnderscore]
def IsVanillaFWSequence (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 ∈ C ∧
    (∀ t : ℕ, 0 < α t ∧ α t ≤ 1) ∧
    (∀ t : ℕ, v t ∈ C ∧ ∀ w ∈ C, fderiv ℝ f (x t) (v t) ≤ fderiv ℝ f (x t) w) ∧
    (∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t)

/-- Iterate sequence `(x_t, v_t)` generated by the Abs-Smooth Frank-Wolfe (ASFW) algorithm
(Algorithm 2) for an abs-smooth form `R` over `C`. -/
@[nolint defsWithUnderscore]
def IsASFWSequence (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 ∈ C ∧
    (∀ t : ℕ, 0 < α t ∧ α t ≤ 1) ∧
    (∀ t : ℕ, IsASFWSubproblemSol R C (x t) (α t) (v t)) ∧
    (∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t)

/-- Definitional unfolding lemma for `IsASFWSequence`. -/
theorem isASFWSequence_def (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsASFWSequence R C α x v ↔
      x 0 ∈ C ∧
        (∀ t : ℕ, 0 < α t ∧ α t ≤ 1) ∧
        (∀ t : ℕ, IsASFWSubproblemSol R C (x t) (α t) (v t)) ∧
        (∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) :=
  Iff.rfl

/-- When `C` is convex, every iterate `x t` of an ASFW sequence remains in `C`. -/
theorem IsASFWSequence.mem_of_convex {R : AbsSmoothForm d n s}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C) {α : ℕ → ℝ}
    {x v : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsASFWSequence R C α x v) :
    ∀ t : ℕ, x t ∈ C
  | 0 => hseq.1
  | t + 1 => by
      have hxt : x t ∈ C := hseq.mem_of_convex hC t
      have hvt : v t ∈ C := (hseq.2.2.1 t).1
      obtain ⟨hα0, hα1⟩ := hseq.2.1 t
      rw [hseq.2.2.2 t]
      exact hC hxt hvt (sub_nonneg.mpr hα1) hα0.le (sub_add_cancel 1 (α t))

/-- When applied to `ofContDiff hf` (`1 ≤ d`), ASFW sequences coincide identically with vanilla
Frank-Wolfe sequences (Algorithm 1). -/
theorem isASFWSequence_ofContDiff_iff_isVanillaFWSequence (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ d f)
    (C : Set (EuclideanSpace ℝ (Fin n))) (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsASFWSequence (ofContDiff hf) C α x v ↔ IsVanillaFWSequence f C α x v := by
  rw [isASFWSequence_def, IsVanillaFWSequence]
  refine and_congr_right fun _ ↦ and_congr_right fun hα ↦ and_congr_left fun _ ↦ ?_
  exact forall_congr' fun t ↦
    isASFWSubproblemSol_ofContDiff_iff hd hf C (x t) (hα t).1 (v t)

/-- Iterate sequence of the monotone Abs-Smooth Frank-Wolfe variant (Remark 2.6(2)), which
accepts the convex combination step `(1 - α_t) x_t + α_t v_t` iff it strictly decreases `R.eval`
and otherwise keeps `x_{t+1} = x_t`. -/
@[nolint defsWithUnderscore]
def IsMonotoneASFWSequence (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 ∈ C ∧
    (∀ t : ℕ, 0 < α t ∧ α t ≤ 1) ∧
    (∀ t : ℕ, IsASFWSubproblemSol R C (x t) (α t) (v t)) ∧
    (∀ t : ℕ,
      let y := (1 - α t) • x t + α t • v t
      x (t + 1) = if R.eval y < R.eval (x t) then y else x t)

/-- Iterate sequence of the short-step Abs-Smooth Frank-Wolfe variant (Remark 2.6(3)) with
unscaled subproblem solutions `v_t ∈ argmin_{v ∈ C} Δf(x_t; v - x_t)` and adaptive step size
`α_t = min 1 (-Δf(x_t; v_t - x_t) / (2 γ ‖v_t - x_t‖^2))` when `v_t ≠ x_t`. -/
@[nolint defsWithUnderscore]
def IsShortStepASFWSequence (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ) (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 ∈ C ∧
    (∀ t : ℕ, IsASFWSubproblemSol R C (x t) 1 (v t)) ∧
    (∀ t : ℕ, 0 ≤ α t ∧ α t ≤ 1) ∧
    (∀ t : ℕ, v t ≠ x t →
      α t = min 1 (-R.absLinearize (x t) (v t - x t) / (2 * γ * ‖v t - x t‖ ^ 2))) ∧
    (∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t)

end AlgorithmDefs

/-! ### Adapted Active Signature Method (AASM) one-step subproblem and open conjecture -/

section AASMDefs

variable {d n s : ℕ}

/-- Result of a single iteration of the Adapted Active Signature Method (Algorithm 3, Line 3,
Section 3.2): `v₁` minimizes `w ↦ R.absLinearize xBar (α • (w - xBar))` over
`closure P_{σ(xBar)} ∩ C`, the intersection of `C` with the closure of the initial signature
domain of the re-centered abs-linearization at `xBar`. -/
@[nolint defsWithUnderscore]
def IsOneStepAASMSol (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v₁ : EuclideanSpace ℝ (Fin n)) : Prop :=
  let A := (R.absLinearizeForm xBar).recenter xBar α
  let D := closure (A.signatureDomain (A.signature xBar)) ∩ C
  v₁ ∈ D ∧ ∀ w ∈ D, R.absLinearize xBar (α • (v₁ - xBar)) ≤ R.absLinearize xBar (α • (w - xBar))

/-- Definitional unfolding lemma for `IsOneStepAASMSol`. -/
theorem isOneStepAASMSol_def (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v₁ : EuclideanSpace ℝ (Fin n)) :
    IsOneStepAASMSol R C xBar α v₁ ↔
      let A := (R.absLinearizeForm xBar).recenter xBar α
      let D := closure (A.signatureDomain (A.signature xBar)) ∩ C
      v₁ ∈ D ∧
        ∀ w ∈ D, R.absLinearize xBar (α • (v₁ - xBar)) ≤ R.absLinearize xBar (α • (w - xBar)) :=
  Iff.rfl

/-- Whenever `xBar ∈ C`, `xBar` lies in the initial closed polyhedral slice
`closure (A.signatureDomain (A.signature xBar)) ∩ C` searched by one step of AASM. -/
theorem mem_initial_aasm_slice_self (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C)
    (α : ℝ) :
    let A := (R.absLinearizeForm xBar).recenter xBar α
    xBar ∈ closure (A.signatureDomain (A.signature xBar)) ∩ C := by
  intro A
  exact ⟨subset_closure (A.mem_signatureDomain_self xBar), hxBar⟩

/-- Inexact ASFW sequence (Section 3.2) obtained by replacing the exact global subproblem solve in
Algorithm 2 (ASFW) with a single iteration of Algorithm 3 (AASM) at each outer step. -/
@[nolint defsWithUnderscore]
def IsOneStepAASMSequence (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (x v : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 ∈ C ∧
    (∀ t : ℕ, 0 < α t ∧ α t ≤ 1) ∧
    (∀ t : ℕ, IsOneStepAASMSol R C (x t) (α t) (v t)) ∧
    (∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t)

/-- Open conjecture stated by Kreimeier, Pokutta, Walther, and Woodstock
(`arXiv:2303.09881v2`, Sections 3.2 and 5): on any nonempty compact convex set `C`, if each `v_t`
is a local minimizer over `C` of `w ↦ R.absLinearize (x t) (α_t • (w - x t))` (as returned upon
termination of Algorithm 3 (AASM)) with `α_t = 1 / √(1 + t)`, then every cluster point of `(x_t)`
is first-order minimal for `R.eval` over `C` even without convexity of `Δf(x_t; ·)`.

Note: `2 ≤ d` is imposed (rather than `1 ≤ d` as remarked in Definition 1.1, line 397) because
ASFW convergence relies on Theorem 1.4 (`exists_piecewiseLinear_quadratic_approx`), which fails at
`d = 1`; see `theorem14_d_eq_1_counterexample` and `README.md#formalization-notes`. -/
@[nolint defsWithUnderscore]
def LocalMinSubproblemConvergenceConjecture : Prop :=
  ∀ {d n s : ℕ}, 2 ≤ d → ∀ (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n))),
    C.Nonempty → IsCompact C → Convex ℝ C →
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin n)),
      let α : ℕ → ℝ := fun t ↦ 1 / Real.sqrt (1 + (t : ℝ))
      x 0 ∈ C →
      (∀ t : ℕ, v t ∈ C ∧ IsLocalMinOn (fun w ↦ R.absLinearize (x t) (α t • (w - x t))) C (v t)) →
      (∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) →
      ∃ (xBar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
        StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xBar) ∧
        IsFirstOrderMinimal R.eval C xBar

end AASMDefs

end Papers.arxiv_2303_09881
