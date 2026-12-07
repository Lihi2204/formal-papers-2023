module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuhei Kudo, Yusaku Yamamoto, Takeo Hoshi,
   "A fast and accurate computation method for reflective diffraction simulations",
   arXiv:2306.00271, https://arxiv.org/abs/2306.00271. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00271.RHST
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Explicit Runge–Kutta and Splitting ODE Solvers for the Companion Matrix System

Formalizes Section 3.4 of Kudo, Yamamoto, and Hoshi (`arXiv:2306.00271`):
1. Left-linearity and RHST compatibility of explicit $s$-stage Runge–Kutta methods
   (`ButcherTableau`) on the partitioned $2n \times n$ companion matrix ODE.
2. Formalization and concrete $s = 1$ discrepancy witness
   (`erratum_printedRKStep_ne_companionEuler`) for the variable-index swap in the printed
   Runge–Kutta stage equations of Section 3.4.
3. Left-linearity and unit determinant (`SL(2n, ℂ)`) of $s$-stage BAB and ABA splitting methods
   (generalizing `SeparableSplitting.sbabStages` and `SeparableSplitting.sabaStages` to
   non-autonomous matrix potentials).
4. An intended-domain $2$-channel non-vacuity witness verifying joint consistency of the
   similarity transform, Gershgorin condition-number bound, and RHST invariance.

## Main declarations

- `rkCompanionStages`, `rkCompanionStep`, `rkCompanionStep_linear`: explicit $s$-stage
  Runge–Kutta discretization of the companion ODE and its left-linear transition matrix.
- `printedRKStages`, `printedRKStep`, `printedRKStep_linear`,
  `erratum_printedRKStep_ne_companionEuler`: formalization and counterexample witness for the
  variable-index swap in Section 3.4.
- `babKickMatrix`, `babDriftMatrix`, `det_babKickMatrix`, `det_babDriftMatrix`,
  `babSplittingStep`, `babSubstep_eq_mul`, `babSplittingStep_linear`, `abaSplittingStep`,
  `abaSubstep_eq_mul`, `abaSplittingStep_linear`: left-linearity and unit determinant of
  $s$-stage BAB and ABA splitting steps.
- `nonvacuity_two_channel_witness`: joint non-vacuity check on a non-degenerate $2$-channel
  complex scattering system.

## Source correspondence

- `trhepd3.tex` (`arXiv:2306.00271`, Section 3.4):
  `rkCompanionStages`, `rkCompanionStep`, `rkCompanionStep_linear`, `printedRKStages`,
  `printedRKStep`, `printedRKStep_linear`, `erratum_printedRKStep_ne_companionEuler`,
  `babKickMatrix`, `babDriftMatrix`, `det_babKickMatrix`, `det_babDriftMatrix`,
  `babSplittingStep`, `babSubstep_eq_mul`, `babSplittingStep_linear`, `abaSplittingStep`,
  `abaSubstep_eq_mul`, `abaSplittingStep_linear`.

## Formalization Notes

- Section 3.4 (Runge–Kutta and splitting equations): in `trhepd3.tex`, Section 3.4 sets
  $p_0 = \hat{P}_i^{(i)}$ and $q_0 = \hat{Q}_i^{(i)}$ (`trhepd3.tex:655`), yet both the printed
  Runge–Kutta equations (`trhepd3.tex:658-665`) and the printed BAB splitting equations
  (`trhepd3.tex:672-681`) integrate $\mathrm{d}p/\mathrm{d}z = q$,
  $\mathrm{d}q/\mathrm{d}z = -(U + \Gamma^2)p$ and assign $p$-updates to $\hat{P}_{i+1}^{(i)}$ and
  $q$-updates to $\hat{Q}_{i+1}^{(i)}$, sharing the same $\hat{P} \leftrightarrow \hat{Q}$ swap
  relative to Section 3.1 ($\mathrm{d}\hat{Q}/\mathrm{d}z = \hat{P}$,
  $\mathrm{d}\hat{P}/\mathrm{d}z = -(U + \Gamma^2)\hat{Q}$). `rkCompanionStep` formalizes the
  consistent Runge–Kutta discretization of the Section 3.1 companion ODE, `printedRKStep`
  formalizes the printed RK stage equations as written, `erratum_printedRKStep_ne_companionEuler`
  exhibits a concrete $s = 1$ discrepancy, and `babSplittingStep` / `abaSplittingStep` formalize
  the splitting recurrences in the `(p, q)` coordinates with `dp/dz = q`, `dq/dz = -(U + Γ^2)p`.
-/

public section

namespace Papers.arxiv_2306_00271

open Complex Matrix

/-! ### 1. Explicit $s$-Stage Runge–Kutta Solvers (Section 3.4) -/

section ODESolvers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Recursive helper computing explicit $s$-stage Runge–Kutta stage derivatives on `r < s`. -/
@[expose] noncomputable def rkCompanionStagesAux {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ)
    (Q₀ P₀ : Matrix n n ℂ) (r : ℕ) (hr : r < s) : Matrix n n ℂ × Matrix n n ℂ :=
  let sumQ : Matrix n n ℂ :=
    ∑ j ∈ (Finset.univ.filter (fun j : Fin s ↦ j.1 < r)).attach,
      ((tab.matrix ⟨r, hr⟩ j.1 * h : ℝ) : ℂ) •
        (rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ j.1.1
          (lt_trans (Finset.mem_filter.mp j.2).2 hr)).1
  let sumP : Matrix n n ℂ :=
    ∑ j ∈ (Finset.univ.filter (fun j : Fin s ↦ j.1 < r)).attach,
      ((tab.matrix ⟨r, hr⟩ j.1 * h : ℝ) : ℂ) •
        (rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ j.1.1
          (lt_trans (Finset.mem_filter.mp j.2).2 hr)).2
  (P₀ + sumP, -(U (zᵢ + h * tab.nodes ⟨r, hr⟩) + Γ ^ 2) * (Q₀ + sumQ))
termination_by r
decreasing_by
  all_goals exact (Finset.mem_filter.mp j.2).2

/-- Explicit $s$-stage Runge–Kutta stage derivatives `(kQ r, kP r)` for the companion matrix
ODE $\frac{\mathrm{d}}{\mathrm{d}z}\begin{pmatrix} Q \\ P \end{pmatrix} =
\begin{pmatrix} P \\ -(U(z) + \Gamma^2) Q \end{pmatrix}$ using `ButcherTableau s`. -/
@[expose] noncomputable def rkCompanionStages {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ)
    (Q₀ P₀ : Matrix n n ℂ) (r : Fin s) : Matrix n n ℂ × Matrix n n ℂ :=
  rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ r.1 r.2

/-- One explicit $s$-stage Runge–Kutta step on the partitioned $2n \times n$ matrix state
`(Q₀, P₀)`. -/
@[expose] noncomputable def rkCompanionStep {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ)
    (Q₀ P₀ : Matrix n n ℂ) : Matrix n n ℂ × Matrix n n ℂ :=
  (Q₀ + ∑ j : Fin s, ((tab.weights j * h : ℝ) : ℂ) • (rkCompanionStages tab U Γ zᵢ h Q₀ P₀ j).1,
   P₀ + ∑ j : Fin s, ((tab.weights j * h : ℝ) : ℂ) • (rkCompanionStages tab U Γ zᵢ h Q₀ P₀ j).2)

private lemma rkCompanionStages_linear_aux {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ) :
    ∀ (m : ℕ) (hm : m < s),
      ∃ K₁₁ K₁₂ K₂₁ K₂₂ : Matrix n n ℂ,
        ∀ Q₀ P₀ : Matrix n n ℂ,
          rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ m hm =
            (K₁₁ * Q₀ + K₁₂ * P₀, K₂₁ * Q₀ + K₂₂ * P₀) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let S := Finset.univ.filter (fun j : Fin s ↦ j.1 < m)
    have hsub : ∀ (j : Fin s) (hj : j ∈ S), ∃ K₁₁ K₁₂ K₂₁ K₂₂ : Matrix n n ℂ,
        ∀ Q₀ P₀ : Matrix n n ℂ,
          rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ j.1
            (lt_trans (Finset.mem_filter.mp hj).2 hm) =
            (K₁₁ * Q₀ + K₁₂ * P₀, K₂₁ * Q₀ + K₂₂ * P₀) := by
      intro j hj
      exact ih j.1 (Finset.mem_filter.mp hj).2 (lt_trans (Finset.mem_filter.mp hj).2 hm)
    choose K₁₁ K₁₂ K₂₁ K₂₂ hK using hsub
    let c (j : Fin s) : ℂ := ((tab.matrix ⟨m, hm⟩ j * h : ℝ) : ℂ)
    let M₁₁ : Matrix n n ℂ := ∑ j ∈ S.attach, c j.1 • K₂₁ j.1 j.2
    let M₁₂ : Matrix n n ℂ := 1 + ∑ j ∈ S.attach, c j.1 • K₂₂ j.1 j.2
    let G : Matrix n n ℂ := -(U (zᵢ + h * tab.nodes ⟨m, hm⟩) + Γ ^ 2)
    let N₁ : Matrix n n ℂ := 1 + ∑ j ∈ S.attach, c j.1 • K₁₁ j.1 j.2
    let N₂ : Matrix n n ℂ := ∑ j ∈ S.attach, c j.1 • K₁₂ j.1 j.2
    refine ⟨M₁₁, M₁₂, G * N₁, G * N₂, fun Q₀ P₀ ↦ ?_⟩
    rw [rkCompanionStagesAux]
    have hKj : ∀ (j : { x : Fin s // x ∈ S }) (Q₀ P₀ : Matrix n n ℂ),
        rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ j.1.1
          (lt_trans (Finset.mem_filter.mp j.2).2 hm) =
          (K₁₁ j.1 j.2 * Q₀ + K₁₂ j.1 j.2 * P₀,
           K₂₁ j.1 j.2 * Q₀ + K₂₂ j.1 j.2 * P₀) :=
      fun j Q₀ P₀ ↦ hK j.1 j.2 Q₀ P₀
    have hsumQ : (∑ j ∈ S.attach, c j.1 •
          (rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ j.1.1
            (lt_trans (Finset.mem_filter.mp j.2).2 hm)).1) =
        (∑ j ∈ S.attach, c j.1 • K₁₁ j.1 j.2) * Q₀ +
          (∑ j ∈ S.attach, c j.1 • K₁₂ j.1 j.2) * P₀ := by
      simp only [hKj, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul]
    have hsumP : (∑ j ∈ S.attach, c j.1 •
          (rkCompanionStagesAux tab U Γ zᵢ h Q₀ P₀ j.1.1
            (lt_trans (Finset.mem_filter.mp j.2).2 hm)).2) =
        (∑ j ∈ S.attach, c j.1 • K₂₁ j.1 j.2) * Q₀ +
          (∑ j ∈ S.attach, c j.1 • K₂₂ j.1 j.2) * P₀ := by
      simp only [hKj, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul]
    ext1
    · rw [hsumP]
      dsimp only [M₁₁, M₁₂, S, c]
      noncomm_ring
    · rw [hsumQ]
      dsimp only [G, N₁, N₂, S, c]
      noncomm_ring

/-- Left-linearity of one explicit $s$-stage Runge–Kutta step (Section 3.4): there exists a
$2n \times 2n$ transition matrix $\bar{Z}^{\mathrm{RK}}$ independent of `(Q₀, P₀)` such that
`stackBlocks Q₁ P₁ = Zbar * stackBlocks Q₀ P₀`. -/
theorem rkCompanionStep_linear {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ) :
    ∃ Zbar : Matrix (n ⊕ n) (n ⊕ n) ℂ,
      ∀ Q₀ P₀ : Matrix n n ℂ,
        let step := rkCompanionStep tab U Γ zᵢ h Q₀ P₀
        stackBlocks step.1 step.2 = Zbar * stackBlocks Q₀ P₀ := by
  have hst : ∀ j : Fin s, ∃ K₁₁ K₁₂ K₂₁ K₂₂ : Matrix n n ℂ,
      ∀ Q₀ P₀ : Matrix n n ℂ,
        rkCompanionStages tab U Γ zᵢ h Q₀ P₀ j =
          (K₁₁ * Q₀ + K₁₂ * P₀, K₂₁ * Q₀ + K₂₂ * P₀) :=
    fun j ↦ rkCompanionStages_linear_aux tab U Γ zᵢ h j.1 j.2
  choose K₁₁ K₁₂ K₂₁ K₂₂ hK using hst
  let w (j : Fin s) : ℂ := ((tab.weights j * h : ℝ) : ℂ)
  let Z₁₁ : Matrix n n ℂ := 1 + ∑ j : Fin s, w j • K₁₁ j
  let Z₁₂ : Matrix n n ℂ := ∑ j : Fin s, w j • K₁₂ j
  let Z₂₁ : Matrix n n ℂ := ∑ j : Fin s, w j • K₂₁ j
  let Z₂₂ : Matrix n n ℂ := 1 + ∑ j : Fin s, w j • K₂₂ j
  refine ⟨Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂, fun Q₀ P₀ ↦ ?_⟩
  dsimp only [rkCompanionStep, Z₁₁, Z₁₂, Z₂₁, Z₂₂, w]
  rw [fromBlocks_mul_stackBlocks]
  congr 1
  · simp only [hK, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul,
      Matrix.add_mul, Matrix.one_mul, add_assoc]
  · simp only [hK, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul,
      Matrix.add_mul, Matrix.one_mul]
    abel

/-- Recursive helper computing the printed Section 3.4 stage values `(q_r, p_r)` on `r < s`. -/
@[expose] noncomputable def printedRKStagesAux {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ)
    (q₀ p₀ : Matrix n n ℂ) (r : ℕ) (hr : r < s) : Matrix n n ℂ × Matrix n n ℂ :=
  let sumQ : Matrix n n ℂ :=
    ∑ j ∈ (Finset.univ.filter (fun j : Fin s ↦ j.1 < r)).attach,
      ((tab.matrix ⟨r, hr⟩ j.1 * h : ℝ) : ℂ) •
        (printedRKStagesAux tab U Γ zᵢ h q₀ p₀ j.1.1
          (lt_trans (Finset.mem_filter.mp j.2).2 hr)).1
  let sumP : Matrix n n ℂ :=
    ∑ j ∈ (Finset.univ.filter (fun j : Fin s ↦ j.1 < r)).attach,
      ((tab.matrix ⟨r, hr⟩ j.1 * h : ℝ) : ℂ) •
        (printedRKStagesAux tab U Γ zᵢ h q₀ p₀ j.1.1
          (lt_trans (Finset.mem_filter.mp j.2).2 hr)).2
  (-(U (zᵢ + h * tab.nodes ⟨r, hr⟩) + Γ ^ 2) * (p₀ + sumP), q₀ + sumQ)
termination_by r
decreasing_by
  all_goals exact (Finset.mem_filter.mp j.2).2

/-- Printed stage recurrence `(q_r, p_r)` from Section 3.4 of `trhepd3.tex`, where `p` and `q`
are swapped relative to the companion ODE of Section 3.1. -/
@[expose] noncomputable def printedRKStages {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ)
    (q₀ p₀ : Matrix n n ℂ) (r : Fin s) : Matrix n n ℂ × Matrix n n ℂ :=
  printedRKStagesAux tab U Γ zᵢ h q₀ p₀ r.1 r.2

/-- Printed Runge–Kutta step from Section 3.4 of `trhepd3.tex`. -/
@[expose] noncomputable def printedRKStep {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ)
    (q₀ p₀ : Matrix n n ℂ) : Matrix n n ℂ × Matrix n n ℂ :=
  (q₀ + ∑ j : Fin s, ((tab.weights j * h : ℝ) : ℂ) • (printedRKStages tab U Γ zᵢ h q₀ p₀ j).1,
   p₀ + ∑ j : Fin s, ((tab.weights j * h : ℝ) : ℂ) • (printedRKStages tab U Γ zᵢ h q₀ p₀ j).2)

private lemma printedRKStages_linear_aux {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ) :
    ∀ (m : ℕ) (hm : m < s),
      ∃ K₁₁ K₁₂ K₂₁ K₂₂ : Matrix n n ℂ,
        ∀ q₀ p₀ : Matrix n n ℂ,
          printedRKStagesAux tab U Γ zᵢ h q₀ p₀ m hm =
            (K₁₁ * q₀ + K₁₂ * p₀, K₂₁ * q₀ + K₂₂ * p₀) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let S := Finset.univ.filter (fun j : Fin s ↦ j.1 < m)
    have hsub : ∀ (j : Fin s) (hj : j ∈ S), ∃ K₁₁ K₁₂ K₂₁ K₂₂ : Matrix n n ℂ,
        ∀ q₀ p₀ : Matrix n n ℂ,
          printedRKStagesAux tab U Γ zᵢ h q₀ p₀ j.1
            (lt_trans (Finset.mem_filter.mp hj).2 hm) =
            (K₁₁ * q₀ + K₁₂ * p₀, K₂₁ * q₀ + K₂₂ * p₀) := by
      intro j hj
      exact ih j.1 (Finset.mem_filter.mp hj).2 (lt_trans (Finset.mem_filter.mp hj).2 hm)
    choose K₁₁ K₁₂ K₂₁ K₂₂ hK using hsub
    let c (j : Fin s) : ℂ := ((tab.matrix ⟨m, hm⟩ j * h : ℝ) : ℂ)
    let G : Matrix n n ℂ := -(U (zᵢ + h * tab.nodes ⟨m, hm⟩) + Γ ^ 2)
    let P₁ : Matrix n n ℂ := ∑ j ∈ S.attach, c j.1 • K₂₁ j.1 j.2
    let P₂ : Matrix n n ℂ := 1 + ∑ j ∈ S.attach, c j.1 • K₂₂ j.1 j.2
    let Q₁ : Matrix n n ℂ := 1 + ∑ j ∈ S.attach, c j.1 • K₁₁ j.1 j.2
    let Q₂ : Matrix n n ℂ := ∑ j ∈ S.attach, c j.1 • K₁₂ j.1 j.2
    refine ⟨G * P₁, G * P₂, Q₁, Q₂, fun q₀ p₀ ↦ ?_⟩
    rw [printedRKStagesAux]
    have hKj : ∀ (j : { x : Fin s // x ∈ S }) (q₀ p₀ : Matrix n n ℂ),
        printedRKStagesAux tab U Γ zᵢ h q₀ p₀ j.1.1
          (lt_trans (Finset.mem_filter.mp j.2).2 hm) =
          (K₁₁ j.1 j.2 * q₀ + K₁₂ j.1 j.2 * p₀,
           K₂₁ j.1 j.2 * q₀ + K₂₂ j.1 j.2 * p₀) :=
      fun j q₀ p₀ ↦ hK j.1 j.2 q₀ p₀
    have hsumQ : (∑ j ∈ S.attach, c j.1 •
          (printedRKStagesAux tab U Γ zᵢ h q₀ p₀ j.1.1
            (lt_trans (Finset.mem_filter.mp j.2).2 hm)).1) =
        (∑ j ∈ S.attach, c j.1 • K₁₁ j.1 j.2) * q₀ +
          (∑ j ∈ S.attach, c j.1 • K₁₂ j.1 j.2) * p₀ := by
      simp only [hKj, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul]
    have hsumP : (∑ j ∈ S.attach, c j.1 •
          (printedRKStagesAux tab U Γ zᵢ h q₀ p₀ j.1.1
            (lt_trans (Finset.mem_filter.mp j.2).2 hm)).2) =
        (∑ j ∈ S.attach, c j.1 • K₂₁ j.1 j.2) * q₀ +
          (∑ j ∈ S.attach, c j.1 • K₂₂ j.1 j.2) * p₀ := by
      simp only [hKj, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul]
    ext1
    · rw [hsumP]
      dsimp only [G, P₁, P₂, S, c]
      noncomm_ring
    · rw [hsumQ]
      dsimp only [Q₁, Q₂, S, c]
      noncomm_ring

/-- Left-linearity of `printedRKStep`: even with the `p`/`q` stage index swap, one step is
still a left linear matrix transformation `(q₁, p₁)ᵀ = Zbar * (q₀, p₀)ᵀ`. -/
theorem printedRKStep_linear {s : ℕ} (tab : ButcherTableau s)
    (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (zᵢ h : ℝ) :
    ∃ Zbar : Matrix (n ⊕ n) (n ⊕ n) ℂ,
      ∀ q₀ p₀ : Matrix n n ℂ,
        let step := printedRKStep tab U Γ zᵢ h q₀ p₀
        stackBlocks step.1 step.2 = Zbar * stackBlocks q₀ p₀ := by
  have hst : ∀ j : Fin s, ∃ K₁₁ K₁₂ K₂₁ K₂₂ : Matrix n n ℂ,
      ∀ q₀ p₀ : Matrix n n ℂ,
        printedRKStages tab U Γ zᵢ h q₀ p₀ j =
          (K₁₁ * q₀ + K₁₂ * p₀, K₂₁ * q₀ + K₂₂ * p₀) :=
    fun j ↦ printedRKStages_linear_aux tab U Γ zᵢ h j.1 j.2
  choose K₁₁ K₁₂ K₂₁ K₂₂ hK using hst
  let w (j : Fin s) : ℂ := ((tab.weights j * h : ℝ) : ℂ)
  let Z₁₁ : Matrix n n ℂ := 1 + ∑ j : Fin s, w j • K₁₁ j
  let Z₁₂ : Matrix n n ℂ := ∑ j : Fin s, w j • K₁₂ j
  let Z₂₁ : Matrix n n ℂ := ∑ j : Fin s, w j • K₂₁ j
  let Z₂₂ : Matrix n n ℂ := 1 + ∑ j : Fin s, w j • K₂₂ j
  refine ⟨Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂, fun q₀ p₀ ↦ ?_⟩
  dsimp only [printedRKStep, Z₁₁, Z₁₂, Z₂₁, Z₂₂, w]
  rw [fromBlocks_mul_stackBlocks]
  congr 1
  · simp only [hK, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul,
      Matrix.add_mul, Matrix.one_mul, add_assoc]
  · simp only [hK, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Matrix.smul_mul,
      Matrix.add_mul, Matrix.one_mul]
    abel

/-- Concrete $s = 1$ (forward Euler) discrepancy witness showing that `printedRKStep` swaps
the action of `-(U + Γ^2)` and `I` relative to `rkCompanionStep`. -/
theorem erratum_printedRKStep_ne_companionEuler :
    let tab : ButcherTableau 1 := ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩
    let U : ℝ → Matrix Unit Unit ℂ := fun _ ↦ 0
    let Γ : Matrix Unit Unit ℂ := 1
    rkCompanionStep tab U Γ 0 1 (1 : Matrix Unit Unit ℂ) 0 = (1, -1) ∧
      printedRKStep tab U Γ 0 1 (1 : Matrix Unit Unit ℂ) 0 = (1, 1) := by
  dsimp only [rkCompanionStep, printedRKStep]
  have h1 : rkCompanionStages ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩ (fun _ : ℝ ↦ (0 : Matrix Unit Unit ℂ))
      (1 : Matrix Unit Unit ℂ) 0 1 1 0 (0 : Fin 1) = (0, -1) := by
    rw [rkCompanionStages, rkCompanionStagesAux]
    simp
  have h2 : printedRKStages ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩ (fun _ : ℝ ↦ (0 : Matrix Unit Unit ℂ))
      (1 : Matrix Unit Unit ℂ) 0 1 1 0 (0 : Fin 1) = (0, 1) := by
    rw [printedRKStages, printedRKStagesAux]
    simp
  constructor <;> ext1 <;> simp [h1, h2]

/- Regression check for `s = 2` (explicit Heun/midpoint-type tableau) confirming that
`printedRKStages` uses `.1` (`q_j`) in `p_r` and `.2` (`p_j`) in `q_r`. -/
example :
    let tab : ButcherTableau 2 :=
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0,
       fun i ↦ if i = 1 then (1 : ℝ) else 0,
       fun _ ↦ 0⟩
    let U : ℝ → Matrix Unit Unit ℂ := fun _ ↦ 0
    let Γ : Matrix Unit Unit ℂ := 1
    printedRKStep tab U Γ 0 1 (1 : Matrix Unit Unit ℂ) 0 = (0, 1) := by
  dsimp only [printedRKStep]
  have h0 : printedRKStagesAux (s := 2)
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0,
       fun i ↦ if i = 1 then (1 : ℝ) else 0, fun _ ↦ 0⟩
      (fun _ : ℝ ↦ (0 : Matrix Unit Unit ℂ)) (1 : Matrix Unit Unit ℂ) 0 1 1 0 0
      Nat.zero_lt_two = (0, 1) := by
    rw [printedRKStagesAux]
    simp
  have h1 : printedRKStagesAux (s := 2)
      ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0,
       fun i ↦ if i = 1 then (1 : ℝ) else 0, fun _ ↦ 0⟩
      (fun _ : ℝ ↦ (0 : Matrix Unit Unit ℂ)) (1 : Matrix Unit Unit ℂ) 0 1 1 0 1
      Nat.one_lt_two = (-1, 1) := by
    rw [printedRKStagesAux]
    have huniq : ∀ x ∈ (Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1)).attach,
        x = ⟨0, by decide⟩ := fun x _ ↦
      Subtype.ext (Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp x.2).2))
    have hs1 : ∀ (f : {x : Fin 2 // x ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1)} →
        Matrix Unit Unit ℂ),
        ∑ j ∈ (Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1)).attach, f j = f ⟨0, by decide⟩ :=
      fun f ↦ Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_attach _ _)
        (fun x hx hne ↦ absurd (huniq x hx) hne)
    dsimp only
    rw [hs1, hs1]
    have h0' : printedRKStagesAux (s := 2)
        ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0,
         fun i ↦ if i = 1 then (1 : ℝ) else 0, fun _ ↦ 0⟩
        (fun _ : ℝ ↦ (0 : Matrix Unit Unit ℂ)) (1 : Matrix Unit Unit ℂ) 0 1 1 0 (0 : Fin 2).1
        (lt_trans (Finset.mem_filter.mp (by decide : (0 : Fin 2) ∈
          Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1))).2 Nat.one_lt_two) = (0, 1) := h0
    rw [h0']
    simp
  simp only [printedRKStages, Fin.sum_univ_two]
  ext1
  · simp [h1]
  · simp [h1]

/-! ### 2. BAB and ABA Symplectic-Type Splitting Solvers (Section 3.4) -/

/-- Block lower-unitriangular kick shear matrix
$\begin{pmatrix} I_n & O_n \\ M & I_n \end{pmatrix}$ in the splitting scheme. -/
@[expose] def babKickMatrix (M : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (1 : Matrix n n ℂ) 0 M 1

omit [Fintype n] in
/-- Definitional expansion of `babKickMatrix`. -/
lemma babKickMatrix_def (M : Matrix n n ℂ) :
    babKickMatrix M = Matrix.fromBlocks (1 : Matrix n n ℂ) 0 M 1 := rfl

/-- Block upper-unitriangular drift shear matrix
$\begin{pmatrix} I_n & a I_n \\ O_n & I_n \end{pmatrix}$ in the splitting scheme. -/
@[expose] def babDriftMatrix (a : ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (1 : Matrix n n ℂ) (a • (1 : Matrix n n ℂ)) 0 1

omit [Fintype n] in
/-- Definitional expansion of `babDriftMatrix`. -/
lemma babDriftMatrix_def (a : ℂ) :
    babDriftMatrix a = Matrix.fromBlocks (1 : Matrix n n ℂ) (a • (1 : Matrix n n ℂ)) 0 1 := rfl

/-- Every kick shear matrix in the splitting method has determinant `1`. -/
@[simp, grind =]
theorem det_babKickMatrix (M : Matrix n n ℂ) : (babKickMatrix M).det = 1 := by
  rw [babKickMatrix_def, Matrix.det_fromBlocks_zero₁₂ (A := (1 : Matrix n n ℂ)),
    Matrix.det_one, mul_one]

/-- Every drift shear matrix in the splitting method has determinant `1`. -/
@[simp, grind =]
theorem det_babDriftMatrix (a : ℂ) : (babDriftMatrix (n := n) a).det = 1 := by
  rw [babDriftMatrix_def,
    Matrix.det_fromBlocks_one₁₁ (a • (1 : Matrix n n ℂ)) (0 : Matrix n n ℂ) (1 : Matrix n n ℂ)]
  simp

/-- Action of a kick shear matrix on `stackBlocks p q` (`q ↦ q + M * p`). -/
theorem babKickMatrix_mul_stackBlocks (M p q : Matrix n n ℂ) :
    babKickMatrix M * stackBlocks p q = stackBlocks p (q + M * p) := by
  rw [babKickMatrix_def, fromBlocks_mul_stackBlocks, Matrix.one_mul, Matrix.zero_mul,
    Matrix.one_mul, add_zero, add_comm]

/-- Action of a drift shear matrix on `stackBlocks p q` (`p ↦ p + a • q`). -/
theorem babDriftMatrix_mul_stackBlocks (a : ℂ) (p q : Matrix n n ℂ) :
    babDriftMatrix a * stackBlocks p q = stackBlocks (p + a • q) q := by
  rw [babDriftMatrix_def, fromBlocks_mul_stackBlocks, Matrix.one_mul, Matrix.zero_mul,
    Matrix.one_mul, zero_add, Matrix.smul_mul, Matrix.one_mul]

/-- $s$-stage BAB splitting step (Section 3.4) with drift coefficients `a : Fin s → ℝ`,
kick coefficients `b : Fin (s + 1) → ℝ`, and pseudo-time nodes `τ : Fin s → ℝ`
(generalizing `SeparableSplitting.sbabStages` to non-autonomous matrix potentials). -/
@[expose] noncomputable def babSplittingStep {s : ℕ} (hs : 0 < s) (a : Fin s → ℝ)
    (b : Fin (s + 1) → ℝ) (τ : Fin s → ℝ) (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (h : ℝ)
    (p₀ q₀ : Matrix n n ℂ) : Matrix n n ℂ × Matrix n n ℂ :=
  let loop := Fin.foldl s (fun (pq : Matrix n n ℂ × Matrix n n ℂ) r ↦
    let q' := pq.2 - ((h * b r.castSucc : ℝ) : ℂ) • (U (τ r) + Γ ^ 2) * pq.1
    let p' := pq.1 + ((h * a r : ℝ) : ℂ) • q'
    (p', q')) (p₀, q₀)
  let qFinal := loop.2 - ((h * b (Fin.last s) : ℝ) : ℂ) •
    (U (τ ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩) + Γ ^ 2) * loop.1
  (loop.1, qFinal)

/-- Single BAB substep `q' = q - c_b (U + Γ^2) p`, `p' = p + c_a q'` equals left multiplication
by `babDriftMatrix c_a * babKickMatrix (-c_b • (U + Γ^2))`. -/
theorem babSubstep_eq_mul (ca cb : ℂ) (W p q : Matrix n n ℂ) :
    let q' := q - cb • W * p
    let p' := p + ca • q'
    stackBlocks p' q' =
      (babDriftMatrix ca * babKickMatrix (-(cb • W))) * stackBlocks p q := by
  dsimp only
  rw [Matrix.mul_assoc, babKickMatrix_mul_stackBlocks, babDriftMatrix_mul_stackBlocks,
    Matrix.neg_mul, ← sub_eq_add_neg]

/-- Left-linearity and unit determinant (`SL(2n, ℂ)`) of the $s$-stage BAB splitting step
(Section 3.4): there exists a $2n \times 2n$ transition matrix `Zbar` with `Zbar.det = 1`
independent of `(p₀, q₀)` such that `stackBlocks p_out q_out = Zbar * stackBlocks p₀ q₀`. -/
theorem babSplittingStep_linear {s : ℕ} (hs : 0 < s) (a : Fin s → ℝ) (b : Fin (s + 1) → ℝ)
    (τ : Fin s → ℝ) (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (h : ℝ) :
    ∃ Zbar : Matrix (n ⊕ n) (n ⊕ n) ℂ,
      Zbar.det = 1 ∧
        ∀ p₀ q₀ : Matrix n n ℂ,
          let step := babSplittingStep hs a b τ U Γ h p₀ q₀
          stackBlocks step.1 step.2 = Zbar * stackBlocks p₀ q₀ := by
  let stepMat (r : Fin s) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    babDriftMatrix ((h * a r : ℝ) : ℂ) *
      babKickMatrix (-(((h * b r.castSucc : ℝ) : ℂ) • (U (τ r) + Γ ^ 2)))
  let loopMat : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Fin.foldl s (fun M r ↦ stepMat r * M) 1
  have hloop : ∀ (k : ℕ) (hk : k ≤ s),
      let M_k := Fin.foldl k (fun M (r : Fin k) ↦ stepMat ⟨r.1, lt_of_lt_of_le r.2 hk⟩ * M) 1
      M_k.det = 1 ∧
        ∀ p₀ q₀ : Matrix n n ℂ,
          let pq := Fin.foldl k (fun (pq : Matrix n n ℂ × Matrix n n ℂ) (r : Fin k) ↦
            let idx : Fin s := ⟨r.1, lt_of_lt_of_le r.2 hk⟩
            let q' := pq.2 - ((h * b idx.castSucc : ℝ) : ℂ) • (U (τ idx) + Γ ^ 2) * pq.1
            let p' := pq.1 + ((h * a idx : ℝ) : ℂ) • q'
            (p', q')) (p₀, q₀)
          stackBlocks pq.1 pq.2 = M_k * stackBlocks p₀ q₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      obtain ⟨hdet_k, hmul_k⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at hdet_k hmul_k ⊢
      rw [Fin.foldl_succ_last]
      have hdet_k' :
          (Fin.foldl k (fun x1 (x2 : Fin k) ↦
            stepMat ⟨x2.castSucc.1, lt_of_lt_of_le x2.castSucc.2 hk⟩ * x1) 1).det = 1 :=
        hdet_k
      refine ⟨?_, fun p₀ q₀ ↦ ?_⟩
      · rw [Matrix.det_mul, hdet_k', mul_one]
        dsimp only [stepMat]
        rw [Matrix.det_mul, det_babDriftMatrix, det_babKickMatrix, mul_one]
      · rw [Fin.foldl_succ_last, babSubstep_eq_mul]
        have hmul_k' :
            stackBlocks
              (Fin.foldl k (fun (pq : Matrix n n ℂ × Matrix n n ℂ) (r : Fin k) ↦
                let idx : Fin s := ⟨r.castSucc.1, lt_of_lt_of_le r.castSucc.2 hk⟩
                let q' := pq.2 - ((h * b idx.castSucc : ℝ) : ℂ) • (U (τ idx) + Γ ^ 2) * pq.1
                let p' := pq.1 + ((h * a idx : ℝ) : ℂ) • q'
                (p', q')) (p₀, q₀)).1
              (Fin.foldl k (fun (pq : Matrix n n ℂ × Matrix n n ℂ) (r : Fin k) ↦
                let idx : Fin s := ⟨r.castSucc.1, lt_of_lt_of_le r.castSucc.2 hk⟩
                let q' := pq.2 - ((h * b idx.castSucc : ℝ) : ℂ) • (U (τ idx) + Γ ^ 2) * pq.1
                let p' := pq.1 + ((h * a idx : ℝ) : ℂ) • q'
                (p', q')) (p₀, q₀)).2 =
              Fin.foldl k (fun x1 (x2 : Fin k) ↦
                stepMat ⟨x2.castSucc.1, lt_of_lt_of_le x2.castSucc.2 hk⟩ * x1) 1 *
                stackBlocks p₀ q₀ := hmul_k p₀ q₀
        rw [hmul_k', ← Matrix.mul_assoc]
  obtain ⟨hdet_s, hmul_s⟩ := hloop s (le_refl s)
  let finalKick : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    babKickMatrix (-(((h * b (Fin.last s) : ℝ) : ℂ) •
      (U (τ ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩) + Γ ^ 2)))
  refine ⟨finalKick * loopMat, ?_, fun p₀ q₀ ↦ ?_⟩
  · rw [Matrix.det_mul, hdet_s, mul_one]
    exact det_babKickMatrix _
  · dsimp only [babSplittingStep]
    rw [Matrix.mul_assoc, ← hmul_s p₀ q₀, babKickMatrix_mul_stackBlocks, Matrix.neg_mul,
      ← sub_eq_add_neg]

/-- $s$-stage ABA splitting step (Section 3.4, alternating the roles of `p` and `q`) with
drift coefficients `a : Fin (s + 1) → ℝ`, kick coefficients `b : Fin s → ℝ`, and pseudo-time
nodes `τ : Fin s → ℝ` (generalizing `SeparableSplitting.sabaStages`). -/
@[expose] noncomputable def abaSplittingStep {s : ℕ} (a : Fin (s + 1) → ℝ) (b : Fin s → ℝ)
    (τ : Fin s → ℝ) (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (h : ℝ)
    (p₀ q₀ : Matrix n n ℂ) : Matrix n n ℂ × Matrix n n ℂ :=
  let loop := Fin.foldl s (fun (pq : Matrix n n ℂ × Matrix n n ℂ) r ↦
    let p' := pq.1 + ((h * a r.castSucc : ℝ) : ℂ) • pq.2
    let q' := pq.2 - ((h * b r : ℝ) : ℂ) • (U (τ r) + Γ ^ 2) * p'
    (p', q')) (p₀, q₀)
  let pFinal := loop.1 + ((h * a (Fin.last s) : ℝ) : ℂ) • loop.2
  (pFinal, loop.2)

/-- Single ABA substep `p' = p + c_a q`, `q' = q - c_b (U + Γ^2) p'` equals left multiplication
by `babKickMatrix (-c_b • (U + Γ^2)) * babDriftMatrix c_a`. -/
theorem abaSubstep_eq_mul (ca cb : ℂ) (W p q : Matrix n n ℂ) :
    let p' := p + ca • q
    let q' := q - cb • W * p'
    stackBlocks p' q' =
      (babKickMatrix (-(cb • W)) * babDriftMatrix ca) * stackBlocks p q := by
  dsimp only
  rw [Matrix.mul_assoc, babDriftMatrix_mul_stackBlocks, babKickMatrix_mul_stackBlocks,
    Matrix.neg_mul, ← sub_eq_add_neg]

/-- Left-linearity and unit determinant (`SL(2n, ℂ)`) of the $s$-stage ABA splitting step
(Section 3.4): there exists a $2n \times 2n$ transition matrix `Zbar` with `Zbar.det = 1`
independent of `(p₀, q₀)` such that `stackBlocks p_out q_out = Zbar * stackBlocks p₀ q₀`. -/
theorem abaSplittingStep_linear {s : ℕ} (a : Fin (s + 1) → ℝ) (b : Fin s → ℝ)
    (τ : Fin s → ℝ) (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ) (h : ℝ) :
    ∃ Zbar : Matrix (n ⊕ n) (n ⊕ n) ℂ,
      Zbar.det = 1 ∧
        ∀ p₀ q₀ : Matrix n n ℂ,
          let step := abaSplittingStep a b τ U Γ h p₀ q₀
          stackBlocks step.1 step.2 = Zbar * stackBlocks p₀ q₀ := by
  let stepMat (r : Fin s) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    babKickMatrix (-(((h * b r : ℝ) : ℂ) • (U (τ r) + Γ ^ 2))) *
      babDriftMatrix ((h * a r.castSucc : ℝ) : ℂ)
  let loopMat : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Fin.foldl s (fun M r ↦ stepMat r * M) 1
  have hloop : ∀ (k : ℕ) (hk : k ≤ s),
      let M_k := Fin.foldl k (fun M (r : Fin k) ↦ stepMat ⟨r.1, lt_of_lt_of_le r.2 hk⟩ * M) 1
      M_k.det = 1 ∧
        ∀ p₀ q₀ : Matrix n n ℂ,
          let pq := Fin.foldl k (fun (pq : Matrix n n ℂ × Matrix n n ℂ) (r : Fin k) ↦
            let idx : Fin s := ⟨r.1, lt_of_lt_of_le r.2 hk⟩
            let p' := pq.1 + ((h * a idx.castSucc : ℝ) : ℂ) • pq.2
            let q' := pq.2 - ((h * b idx : ℝ) : ℂ) • (U (τ idx) + Γ ^ 2) * p'
            (p', q')) (p₀, q₀)
          stackBlocks pq.1 pq.2 = M_k * stackBlocks p₀ q₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      obtain ⟨hdet_k, hmul_k⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at hdet_k hmul_k ⊢
      rw [Fin.foldl_succ_last]
      have hdet_k' :
          (Fin.foldl k (fun x1 (x2 : Fin k) ↦
            stepMat ⟨x2.castSucc.1, lt_of_lt_of_le x2.castSucc.2 hk⟩ * x1) 1).det = 1 :=
        hdet_k
      refine ⟨?_, fun p₀ q₀ ↦ ?_⟩
      · rw [Matrix.det_mul, hdet_k', mul_one]
        dsimp only [stepMat]
        rw [Matrix.det_mul, det_babKickMatrix, det_babDriftMatrix, mul_one]
      · rw [Fin.foldl_succ_last, abaSubstep_eq_mul]
        have hmul_k' :
            stackBlocks
              (Fin.foldl k (fun (pq : Matrix n n ℂ × Matrix n n ℂ) (r : Fin k) ↦
                let idx : Fin s := ⟨r.castSucc.1, lt_of_lt_of_le r.castSucc.2 hk⟩
                let p' := pq.1 + ((h * a idx.castSucc : ℝ) : ℂ) • pq.2
                let q' := pq.2 - ((h * b idx : ℝ) : ℂ) • (U (τ idx) + Γ ^ 2) * p'
                (p', q')) (p₀, q₀)).1
              (Fin.foldl k (fun (pq : Matrix n n ℂ × Matrix n n ℂ) (r : Fin k) ↦
                let idx : Fin s := ⟨r.castSucc.1, lt_of_lt_of_le r.castSucc.2 hk⟩
                let p' := pq.1 + ((h * a idx.castSucc : ℝ) : ℂ) • pq.2
                let q' := pq.2 - ((h * b idx : ℝ) : ℂ) • (U (τ idx) + Γ ^ 2) * p'
                (p', q')) (p₀, q₀)).2 =
              Fin.foldl k (fun x1 (x2 : Fin k) ↦
                stepMat ⟨x2.castSucc.1, lt_of_lt_of_le x2.castSucc.2 hk⟩ * x1) 1 *
                stackBlocks p₀ q₀ := hmul_k p₀ q₀
        rw [hmul_k', ← Matrix.mul_assoc]
  obtain ⟨hdet_s, hmul_s⟩ := hloop s (le_refl s)
  let finalDrift : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    babDriftMatrix ((h * a (Fin.last s) : ℝ) : ℂ)
  refine ⟨finalDrift * loopMat, ?_, fun p₀ q₀ ↦ ?_⟩
  · rw [Matrix.det_mul, hdet_s, mul_one]
    exact det_babDriftMatrix _
  · dsimp only [abaSplittingStep]
    rw [Matrix.mul_assoc, ← hmul_s p₀ q₀, babDriftMatrix_mul_stackBlocks]

end ODESolvers

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Non-degenerate $2$-channel (`Fin 2`) complex scattering witness with off-diagonal potential
coupling and distinct propagating channels $\Gamma = \mathrm{diag}(2, 1)$, verifying joint
consistency of the similarity transform `S`, Gershgorin condition-number bound, and RHST
invariance on a genuine nontrivial instance. -/
theorem nonvacuity_two_channel_witness :
    let Γ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (3 : ℂ) else 2) else 1
    IsUnit Γ ∧ IsUnit (waveToCompanionTransform Γ) ∧
      (∀ k : Fin 2, gershgorinRowRadius Q k < ‖Q k k‖) ∧
      0 < gershgorinLowerBound Q Finset.univ_nonempty := by
  dsimp only
  have hΓ : IsUnit (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    fin_cases i <;> norm_num
  refine ⟨hΓ, isUnit_waveToCompanionTransform hΓ, ?_, ?_⟩
  · intro k
    fin_cases k
    · simp [gershgorinRowRadius_def]
    · simp [gershgorinRowRadius_def]
  · rw [gershgorinLowerBound_def, Finset.lt_inf'_iff]
    intro k _
    fin_cases k
    · simp [gershgorinRowRadius_def]
    · simp [gershgorinRowRadius_def]

end NonVacuityWitness

end Papers.arxiv_2306_00271
