/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.FiniteLength

/-!
# Sharp Unit-Sign Counterexamples and Non-Blind Stochastic ADMM Convergence

Sharp zero-sign counterexamples for `\eqref{eq:u_closed_form}` and almost-sure KKT subsequential
convergence for the non-blind (`blind = false`) stochastic ADMM algorithm
(`arXiv:2301.02386v1`, `main.tex`, Sections 2–3):

1. **Sharp unit-sign counterexamples (`main.tex:186, 296–305`)**:
   `exists_uUpdateScalar_not_isMin_agm_of_norm_lt_one` and
   `exists_uUpdateScalar_ipm_top_of_zero_sign` showing that `c₀ = 0 ∈ signSet 0` violates
   optimality in both AGM and IPM (`ipmScalarEReal 1 0 = ⊤`), justifying `‖c₀‖ = 1`.
2. **Non-blind KKT stationarity (`main.tex:234, 488–493, 515–527`)**:
   `IsNonblindKKTPoint`, `isNonblindKKTPoint_def`, and `IsKKTPoint.toNonblind`.
3. **Non-blind finite-length and subsequential KKT convergence (`blind = false`)**:
   `admmRun_ω_eq_of_blind_false`, `finite_length_liminf_nonblind`, and
   `kkt_subsequential_convergence_nonblind` with no step-size assumptions on `δω`
   (see `NonblindConvergenceExample` for the joint non-vacuity witness).
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2301_02386

/-! ### Part 1: Sharp Unit-Sign Counterexamples for the `u`-Subproblem -/

section UnitSignCounterexamples

/-- With `c₀ = 0 ∈ signSet 0`, `β₁ = 1`, `d = 1`, and `w = 0`, the closed-form AGM update
`uUpdateScalar 0 .agm 1 1 0 = 0` achieves objective `1 / 2`, strictly larger than `u = 1 / 2`
(objective `1 / 4`), confirming that `‖c₀‖ = 1` is sharp (`main.tex:186, 296–305`). -/
theorem exists_uUpdateScalar_not_isMin_agm_of_norm_lt_one :
    ((0 : ℂ) ∈ signSet (0 : ℂ)) ∧
    uUpdateScalar (0 : ℂ) .agm 1 1 0 = 0 ∧
    agmScalar 1 ‖(1 / 2 : ℂ)‖ + (1 : ℝ) / 2 * ‖(1 / 2 : ℂ) - 0‖ ^ 2 <
      agmScalar 1 ‖uUpdateScalar (0 : ℂ) .agm 1 1 0‖ +
        (1 : ℝ) / 2 * ‖uUpdateScalar (0 : ℂ) .agm 1 1 0 - 0‖ ^ 2 := by
  have hu0 : uUpdateScalar (0 : ℂ) .agm 1 1 0 = 0 := by simp [uUpdateScalar_def]
  refine ⟨zero_mem_signSet_zero, hu0, ?_⟩
  rw [hu0]
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  simp only [sub_zero, norm_zero, hnorm_half, agmScalar_def, Real.sqrt_one]
  norm_num

/-- With `c₀ = 0 ∈ signSet 0`, `β₁ = 1`, `d = 1`, and `w = 0`, the closed-form IPM update
`uUpdateScalar 0 .ipm 1 1 0 = 0` hits the logarithmic barrier singularity `ipmScalarEReal 1 0 = ⊤`,
strictly worse than any nonzero `u = 1` (`main.tex:186, 296–305`). -/
theorem exists_uUpdateScalar_ipm_top_of_zero_sign :
    ((0 : ℂ) ∈ signSet (0 : ℂ)) ∧
    uUpdateScalar (0 : ℂ) .ipm 1 1 0 = 0 ∧
    ipmScalarEReal 1 (uUpdateScalar (0 : ℂ) .ipm 1 1 0) = ⊤ ∧
    ipmScalarEReal 1 (1 : ℂ) + (((1 : ℝ) / 2 * ‖(1 : ℂ) - 0‖ ^ 2 : ℝ) : EReal) <
      ipmScalarEReal 1 (uUpdateScalar (0 : ℂ) .ipm 1 1 0) +
        (((1 : ℝ) / 2 * ‖uUpdateScalar (0 : ℂ) .ipm 1 1 0 - 0‖ ^ 2 : ℝ) : EReal) := by
  have hu0 : uUpdateScalar (0 : ℂ) .ipm 1 1 0 = 0 := by simp [uUpdateScalar_def]
  have htop : ipmScalarEReal 1 (0 : ℂ) = ⊤ := by simp [ipmScalarEReal_def]
  refine ⟨zero_mem_signSet_zero, hu0, ?_, ?_⟩
  · rw [hu0, htop]
  · rw [hu0, htop, EReal.top_add_coe, ipmScalarEReal_def]
    simp only [one_ne_zero, and_false, ↓reduceIte, ← EReal.coe_add, EReal.coe_lt_top]

end UnitSignCounterexamples

/-! ### Part 2: Non-Blind KKT Stationarity -/

section NonblindKKT

/-- Non-blind KKT stationarity conditions for the augmented Lagrangian `\mathcal{L}`
(`augLagrangian`) with known probe `ωStar` (`main.tex:234, 488–493, 515–527`), consisting of
the five `(u, v, z, Λ, y)` KKT conditions and omitting `∇_ω \mathcal{L} = 0`. -/
@[expose] def IsNonblindKKTPoint (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (uStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ωStar : EuclideanSpace ℂ (Fin (m * m)))
    (vStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (zStar : EuclideanSpace ℂ (Fin (n * n)))
    (ΛStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : Prop :=
  (∀ j : Fin N, uStar j = dftEquiv m (probeMaskMul (S j) ωStar zStar)) ∧
  (vStar = grad2D n zStar) ∧
  (match metric with
    | .agm => ∀ j : Fin N, ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (uStar j k)) ∧
          ∀ k, s k * ((‖uStar j k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + ΛStar j k = 0
    | .ipm => ∀ j : Fin N, (∀ k, 0 < d j k → uStar j k ≠ 0) ∧
        ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (uStar j k)) ∧
            ∀ k, s k *
                ((if d j k = 0 then ‖uStar j k‖ else ‖uStar j k‖ - d j k / ‖uStar j k‖ : ℝ) : ℂ) +
              ΛStar j k = 0) ∧
  ((-(lam⁻¹ • yStar)) ∈ VariationalAnalysis.innerLimitingSubdiff
    (fun v ↦ ((aitvReg α v : ℝ) : EReal)) vStar) ∧
  (gradZAugLagrangian m n N S β₁ β₂ uStar ωStar vStar zStar ΛStar yStar = 0)

/-- Definitional unfolding of `IsNonblindKKTPoint`. -/
theorem isNonblindKKTPoint_def (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (uStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ωStar : EuclideanSpace ℂ (Fin (m * m)))
    (vStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (zStar : EuclideanSpace ℂ (Fin (n * n)))
    (ΛStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    IsNonblindKKTPoint m n N metric S d lam α β₁ β₂ uStar ωStar vStar zStar ΛStar yStar =
      ((∀ j : Fin N, uStar j = dftEquiv m (probeMaskMul (S j) ωStar zStar)) ∧
      (vStar = grad2D n zStar) ∧
      (match metric with
        | .agm => ∀ j : Fin N, ∃ s : EuclideanSpace ℂ (Fin (m * m)),
            (∀ k, s k ∈ signSet (uStar j k)) ∧
              ∀ k, s k * ((‖uStar j k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + ΛStar j k = 0
        | .ipm => ∀ j : Fin N, (∀ k, 0 < d j k → uStar j k ≠ 0) ∧
            ∃ s : EuclideanSpace ℂ (Fin (m * m)),
              (∀ k, s k ∈ signSet (uStar j k)) ∧
                ∀ k, s k * ((if d j k = 0 then ‖uStar j k‖
                    else ‖uStar j k‖ - d j k / ‖uStar j k‖ : ℝ) : ℂ) +
                  ΛStar j k = 0) ∧
      ((-(lam⁻¹ • yStar)) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun v ↦ ((aitvReg α v : ℝ) : EReal)) vStar) ∧
      (gradZAugLagrangian m n N S β₁ β₂ uStar ωStar vStar zStar ΛStar yStar = 0)) :=
  rfl

/-- Every blind KKT point (`IsKKTPoint`) is in particular a non-blind KKT point
(`IsNonblindKKTPoint`) for its probe `ωStar`. -/
theorem IsKKTPoint.toNonblind {m n N : ℕ} [NeZero m] [NeZero n]
    {metric : FidelityMetric} {S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ}
    {d : Fin N → Fin (m * m) → ℝ} {lam α β₁ β₂ : ℝ}
    {uStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ωStar : EuclideanSpace ℂ (Fin (m * m))}
    {vStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {zStar : EuclideanSpace ℂ (Fin (n * n))}
    {ΛStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (h : IsKKTPoint m n N metric S d lam α β₁ β₂ uStar ωStar vStar zStar ΛStar yStar) :
    IsNonblindKKTPoint m n N metric S d lam α β₁ β₂ uStar ωStar vStar zStar ΛStar yStar :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end NonblindKKT

/-! ### Part 3: Non-Blind Finite-Length and Subsequential KKT Convergence -/

section NonblindConvergence

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

private lemma stronglyMeasurable_norm_sub_sigma {Ω₀ E : Type*} [m1 : MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f g : Ω₀ → E} (hf : Measurable[m1] f) (hg : Measurable[m1] g) :
    StronglyMeasurable[m1] (fun ω₀ ↦ ‖f ω₀ - g ω₀‖) :=
  (hf.sub hg).norm.stronglyMeasurable

/-- In the non-blind stochastic ADMM algorithm (`blind = false`), the probe iterate stays equal
to its initial value `pt₀.ω` at every step `t`. -/
theorem admmRun_ω_eq_of_blind_false {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (c₀ : ℂ) (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (t : ℕ) (ω₀ : Ω₀) :
    (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω =
      pt₀.ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
      exact (augLagrangian_omega_eq_of_blind_false m n N c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch pt₀ t ω₀).1.trans ih

private lemma integrable_augLagrangian_of_bdd {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (d : Fin N → Fin (m * m) → ℝ)
    (lam α β₁ β₂ : ℝ) {fu fΛ : Ω₀ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fω : Ω₀ → EuclideanSpace ℂ (Fin (m * m))}
    {fv fy : Ω₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {fz : Ω₀ → EuclideanSpace ℂ (Fin (n * n))}
    (hu : Measurable fu) (hω : Measurable fω) (hv : Measurable fv) (hz : Measurable fz)
    (hΛ : Measurable fΛ) (hy : Measurable fy) {B : ℝ}
    (hbdd : ∀ ω₀, |augLagrangian m n N metric S d lam α β₁ β₂
      (fu ω₀) (fω ω₀) (fv ω₀) (fz ω₀) (fΛ ω₀) (fy ω₀)| ≤ B) :
    Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (fu ω₀) (fω ω₀) (fv ω₀) (fz ω₀) (fΛ ω₀) (fy ω₀)) μ :=
  Integrable.of_bound
    ((measurable_augLagrangian_admmPoint m n N metric S d lam α β₁ β₂).comp
      (measurable_admmPoint_mk hu hω hv hz hΛ hy)).aestronglyMeasurable
    B (ae_of_all _ fun ω₀ ↦ by rw [Real.norm_eq_abs]; exact hbdd ω₀)

private lemma integrable_dual_diff_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    [IsFiniteMeasure μ] {m n N : ℕ} {run : ℕ → Ω₀ → ADMMPoint m n N}
    (hrun : ∀ k, Measurable (run k)) {R_dual : ℝ}
    (hsum_dual : ∀ ω₀, Summable (fun t ↦ ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖ ^ 2 +
      ‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ^ 2) ∧ (∑' t, (‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖ ^ 2 +
        ‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ^ 2)) ≤ R_dual) (s : ℕ) :
    Integrable (fun ω₀ ↦ ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2) μ ∧
      Integrable (fun ω₀ ↦ ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2) μ := by
  refine ⟨Integrable.of_bound (((measurable_admmPoint_Λ.comp (hrun (s + 1))).sub
      (measurable_admmPoint_Λ.comp (hrun s))).norm.pow_const 2).aestronglyMeasurable R_dual
      (ae_of_all _ fun ω₀ ↦ ?_),
    Integrable.of_bound (((measurable_admmPoint_y.comp (hrun (s + 1))).sub
      (measurable_admmPoint_y.comp (hrun s))).norm.pow_const 2).aestronglyMeasurable R_dual
      (ae_of_all _ fun ω₀ ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hs := ((hsum_dual ω₀).1.le_tsum s fun k _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2
    linarith [sq_nonneg ‖(run (s + 1) ω₀).y - (run s ω₀).y‖]
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hs := ((hsum_dual ω₀).1.le_tsum s fun k _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2
    linarith [sq_nonneg ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖]

/-- Non-blind finite-length gradient summability and `liminf = 0`
(`Proposition \ref{prop:finite_length}`, `main.tex:563–576` with `blind = false`):
`∑ t, δz t * 𝔼[‖∇_z ℒ(z^t)‖²] < ∞` and `Filter.liminf (fun t ↦ 𝔼[‖∇_z ℒ(z^t)‖²]) atTop = 0`,
requiring no step-size assumptions on `δω`. -/
theorem finite_length_liminf_nonblind {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] (m n N : ℕ) [NeZero m] [NeZero n] [NeZero N]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ} (hassume : StochasticGradAssumption μ m n N false c₀ metric S d lam α β₁ β₂
      δω δz gOmega gZ batch hbatch pt₀ A₁ A₂ A₃) {C R_dual : ℝ} (hC : 0 < C) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual)
    (hδz_nn : ∀ t, 0 ≤ δz t)
    (hδz_lt : ∀ t, δz t < 2 / (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖))
    (hδz_nsum : ¬ Summable δz) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    let Ez : ℕ → ℝ := fun t ↦ ∫ ω₀,
      let pt := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ∂μ
    Summable (fun t ↦ δz t * Ez t) ∧
      (∀ ε > 0, ∀ T : ℕ, ∃ t ≥ T, Ez t < ε) ∧ Filter.liminf Ez atTop = 0 := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  let Lz : ℝ := β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hLz_pos : 0 < Lz := by
    have : 0 < β₁ * (N : ℝ) * C ^ 2 := by positivity
    linarith [mul_nonneg hβ₂.le (norm_nonneg (laplacian2D n))]
  let run := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  obtain ⟨M, B, G, σ, hM_pos, _, _, hσ_pos, hpt_bdd, _, hBG, hvar⟩ :=
    bounded_iterates_and_variance m n N false hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  obtain ⟨_, ⟨T₀, hdom⟩, _⟩ :=
    not_summable_half_two_mul_sub_sq hLz_pos hδz_nn hδz_lt hδz_nsum hδz_sq
  let wz : ℕ → ℝ := fun t ↦ (2 * δz t - Lz * δz t ^ 2) / 2
  have hwz_nn : ∀ t, 0 ≤ wz t := fun t ↦ by
    have hlt2 : Lz * δz t < 2 := by have := (lt_div_iff₀ hLz_pos).mp (hδz_lt t); linarith
    dsimp only [wz]; rw [show 2 * δz t - Lz * δz t ^ 2 = δz t * (2 - Lz * δz t) by ring]
    exact div_nonneg (mul_nonneg (hδz_nn t) (sub_nonneg.mpr hlt2.le)) zero_le_two
  let Ez : ℕ → ℝ := fun t ↦ ∫ ω₀,
    ‖gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
      (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 ∂μ
  let EL : ℕ → ℝ := fun t ↦ ∫ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
    (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y ∂μ
  have hEz_nn : ∀ t, 0 ≤ Ez t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hrun_m : ∀ k : ℕ, Measurable (run k) := fun k ↦
    (measurable_admmRun_batchFiltration m n N false c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch hbatch pt₀ k).mono
      ((batchFiltration batch hbatch).le k) le_rfl
  have hEL_int : ∀ t : ℕ, Integrable (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y) μ :=
    fun t ↦ integrable_augLagrangian_of_bdd μ m n N metric S d lam α β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m t)) (measurable_admmPoint_ω.comp (hrun_m t))
      (measurable_admmPoint_v.comp (hrun_m t)) (measurable_admmPoint_z.comp (hrun_m t))
      (measurable_admmPoint_Λ.comp (hrun_m t)) (measurable_admmPoint_y.comp (hrun_m t))
      fun ω₀ ↦ (hBG t ω₀).2.2.1
  have hstep : ∀ s : ℕ, wz s * Ez s ≤ (EL s - EL (s + 1)) +
      Lz * δz s ^ 2 * σ ^ 2 / 2 * μ.real Set.univ +
      (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
        β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ)) := fun s ↦ by
    have hz_dec := (expected_sufficient_decrease_z m n N false hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch hbatch pt₀ hinit_ipm hassume hC hRd hbdd_primal hsum_dual
      (fun k ↦ (hvar k).2) s).2
    obtain ⟨hΛ_int, hy_int⟩ := integrable_dual_diff_sq μ hrun_m hsum_dual s
    have hdual_pt : ∀ ω₀, augLagrangian m n N metric S d lam α β₁ β₂
        (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
        (run (s + 1) ω₀).Λ (run (s + 1) ω₀).y -
        augLagrangian m n N metric S d lam α β₁ β₂
          (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
          (run s ω₀).Λ (run s ω₀).y =
        β₁⁻¹ * ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 +
          β₂⁻¹ * ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 := fun ω₀ ↦ by
      have hΛ := augLagrangian_lambda_succ_sub m n N false c₀ metric S d lam α hβ₁ β₂ δω δz
        gOmega gZ batch pt₀ s ω₀
      have hy := augLagrangian_y_succ_sub m n N false c₀ metric S d lam α β₁ hβ₂ δω δz
        gOmega gZ batch pt₀ s ω₀
      dsimp only at hΛ hy; linarith
    let fLv : Ω₀ → ℝ := fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run s ω₀).z
      (run s ω₀).Λ (run s ω₀).y
    have hLv_int : Integrable fLv μ :=
      integrable_augLagrangian_of_bdd μ m n N metric S d lam α β₁ β₂
        (measurable_admmPoint_u.comp (hrun_m (s + 1)))
        (measurable_admmPoint_ω.comp (hrun_m (s + 1)))
        (measurable_admmPoint_v.comp (hrun_m (s + 1))) (measurable_admmPoint_z.comp (hrun_m s))
        (measurable_admmPoint_Λ.comp (hrun_m s)) (measurable_admmPoint_y.comp (hrun_m s))
        fun ω₀ ↦ (hBG s ω₀).2.1
    let fLz : Ω₀ → ℝ := fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
      (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
      (run s ω₀).Λ (run s ω₀).y
    have hdual_sum_int : Integrable (fun ω₀ ↦
        β₁⁻¹ * ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 +
          β₂⁻¹ * ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2) μ :=
      (hΛ_int.const_mul β₁⁻¹).add (hy_int.const_mul β₂⁻¹)
    have hfLz_eq : fLz = (fun ω₀ ↦ augLagrangian m n N metric S d lam α β₁ β₂
        (run (s + 1) ω₀).u (run (s + 1) ω₀).ω (run (s + 1) ω₀).v (run (s + 1) ω₀).z
        (run (s + 1) ω₀).Λ (run (s + 1) ω₀).y) -
        (fun ω₀ ↦ β₁⁻¹ * ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 +
          β₂⁻¹ * ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2) :=
      funext fun ω₀ ↦ by dsimp only [Pi.sub_apply, fLz]; linarith [hdual_pt ω₀]
    have hint_Lz : Integrable fLz μ := by
      rw [hfLz_eq]
      exact (hEL_int (s + 1)).sub hdual_sum_int
    have hdiff_lhs : Integrable (fun ω₀ ↦
        augLagrangian m n N metric S d lam α β₁ β₂ (run (s + 1) ω₀).u (run (s + 1) ω₀).ω
          (run (s + 1) ω₀).v (run (s + 1) ω₀).z (run (s + 1) ω₀).Λ (run (s + 1) ω₀).y -
        augLagrangian m n N metric S d lam α β₁ β₂ (run s ω₀).u (run s ω₀).ω
          (run s ω₀).v (run s ω₀).z (run s ω₀).Λ (run s ω₀).y) μ :=
      (hEL_int (s + 1)).sub (hEL_int s)
    have hsub_z_int : Integrable (fun ω₀ ↦ fLz ω₀ - fLv ω₀) μ := hint_Lz.sub hLv_int
    have hint_mono := integral_mono hdiff_lhs (hsub_z_int.add hdual_sum_int) fun ω₀ ↦ by
      have hu := augLagrangian_u_succ_le m n N false hc₀ metric S hd lam α hβ₁ β₂ δω δz
        gOmega gZ batch pt₀ hinit_ipm s ω₀
      have hω := (augLagrangian_omega_eq_of_blind_false m n N c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch pt₀ s ω₀).2
      have hv := augLagrangian_v_succ_le m n N false c₀ metric S d hlam hα0 hα1 β₁ hβ₂ δω δz
        gOmega gZ batch pt₀ s ω₀
      have hd := hdual_pt ω₀
      dsimp only [Pi.add_apply, fLz, fLv, run] at hd ⊢; dsimp only at hu hω hv; linarith
    dsimp only [Pi.add_apply] at hint_mono
    rw [integral_sub (hEL_int (s + 1)) (hEL_int s), integral_add hsub_z_int hdual_sum_int,
      integral_sub hint_Lz hLv_int, integral_add (hΛ_int.const_mul β₁⁻¹)
        (hy_int.const_mul β₂⁻¹), integral_const_mul, integral_const_mul] at hint_mono
    have hnegz : (-2 * δz s + (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖) * δz s ^ 2) / 2 =
        -wz s := by dsimp only [wz, Lz]; ring
    rw [hnegz] at hz_dec; dsimp only [EL, Ez, Lz, fLz, fLv, run] at hz_dec hint_mono ⊢; linarith
  have hguard : ∀ t ω₀, metric = .ipm → ∀ j k, 0 < d j k → (run t ω₀).u j k ≠ 0 :=
    fun t ω₀ hm j k hdk ↦ by
      subst hm
      exact admmRun_u_ne_zero_of_ipm m n N false hc₀ S hd lam α hβ₁ β₂ δω δz gOmega gZ batch pt₀
        (hinit_ipm rfl) t ω₀ hdk
  let Linf : ℝ := (∑ j : Fin N, (fidelityLowerBound metric (d j) - 1 / (2 * β₁) * M ^ 2)) -
    1 / (2 * β₂) * M ^ 2
  have hEL_ge : ∀ t, Linf * μ.real Set.univ ≤ EL t := fun t ↦ by
    have hpt_ge : ∀ ω₀, Linf ≤ augLagrangian m n N metric S d lam α β₁ β₂
        (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y :=
      fun ω₀ ↦ by
        obtain ⟨_, _, _, _, hΛ, hy⟩ := hpt_bdd t ω₀
        have hlow := augLagrangian_ge_lowerBound m n N metric S hd hlam.le hα1 hβ₁ hβ₂
          (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y
          (hguard t ω₀)
        have hΛ_sum : (∑ j : Fin N, (fidelityLowerBound metric (d j) - 1 / (2 * β₁) * M ^ 2)) ≤
            ∑ j : Fin N, (fidelityLowerBound metric (d j) - 1 / (2 * β₁) * ‖(run t ω₀).Λ j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj : ‖(run t ω₀).Λ j‖ ^ 2 ≤ M ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ j).trans hΛ) 2
            linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ 1 / (2 * β₁) by positivity)]
        have hy_sq : 1 / (2 * β₂) * ‖(run t ω₀).y‖ ^ 2 ≤ 1 / (2 * β₂) * M ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by positivity)
        linarith
    have hmono := integral_mono (integrable_const Linf) (hEL_int t) hpt_ge
    rwa [integral_const, smul_eq_mul, mul_comm] at hmono
  have hEL_zero_le : EL 0 ≤ B * μ.real Set.univ := by
    have hmono := integral_mono (hEL_int 0) (integrable_const B)
      fun ω₀ ↦ (le_abs_self _).trans (hBG 0 ω₀).2.2.1
    rwa [integral_const, smul_eq_mul, mul_comm] at hmono
  let K : ℝ := (B - Linf) * μ.real Set.univ +
    (Lz * (∑' t, δz t ^ 2)) * σ ^ 2 / 2 * μ.real Set.univ +
    (β₁⁻¹ + β₂⁻¹) * R_dual * μ.real Set.univ
  have hsum_range_le : ∀ T : ℕ, ∑ s ∈ Finset.range T, wz s * Ez s ≤ K := fun T ↦ by
    have htel : ∑ s ∈ Finset.range T, (EL s - EL (s + 1)) = EL 0 - EL T := by
      simpa using Finset.sum_range_sub' EL T
    have hnoise : ∑ s ∈ Finset.range T, Lz * δz s ^ 2 * σ ^ 2 / 2 * μ.real Set.univ ≤
        (Lz * (∑' t, δz t ^ 2)) * σ ^ 2 / 2 * μ.real Set.univ := by
      have h1 : (∑ s ∈ Finset.range T, Lz * δz s ^ 2 * σ ^ 2 / 2 * μ.real Set.univ) =
          (Lz * ∑ s ∈ Finset.range T, δz s ^ 2) * (σ ^ 2 / 2 * μ.real Set.univ) := by
        have hrew : ∀ s : ℕ, Lz * δz s ^ 2 * σ ^ 2 / 2 * μ.real Set.univ =
            (Lz * δz s ^ 2) * (σ ^ 2 / 2 * μ.real Set.univ) := fun s ↦ by ring
        simp_rw [hrew, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h1]
      have hz_le := hδz_sq.sum_le_tsum (Finset.range T) fun _ _ ↦ sq_nonneg _
      have hcoeff : 0 ≤ σ ^ 2 / 2 * μ.real Set.univ :=
        mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) measureReal_nonneg
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le hLz_pos.le) hcoeff]
    have hdual : ∑ s ∈ Finset.range T,
        (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
          β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ)) ≤
        (β₁⁻¹ + β₂⁻¹) * R_dual * μ.real Set.univ := by
      have hΛ_int := fun s ↦ (integrable_dual_diff_sq μ hrun_m hsum_dual s).1
      have hy_int := fun s ↦ (integrable_dual_diff_sq μ hrun_m hsum_dual s).2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← integral_finsetSum (Finset.range T) (fun s _ ↦ hΛ_int s),
        ← integral_finsetSum (Finset.range T) (fun s _ ↦ hy_int s)]
      have hpt_Λ : ∀ ω₀, ∑ s ∈ Finset.range T, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ≤
          R_dual := fun ω₀ ↦
        (Finset.sum_le_sum fun s _ ↦ by
          linarith [sq_nonneg ‖(run (s + 1) ω₀).y - (run s ω₀).y‖]).trans
          (((hsum_dual ω₀).1.sum_le_tsum (Finset.range T) fun _ _ ↦
            add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2)
      have hpt_y : ∀ ω₀, ∑ s ∈ Finset.range T, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ≤
          R_dual := fun ω₀ ↦
        (Finset.sum_le_sum fun s _ ↦ by
          linarith [sq_nonneg ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖]).trans
          (((hsum_dual ω₀).1.sum_le_tsum (Finset.range T) fun _ _ ↦
            add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hsum_dual ω₀).2)
      have hiΛ := integral_mono (integrable_finsetSum (Finset.range T) fun s _ ↦ hΛ_int s)
        (integrable_const R_dual) hpt_Λ
      have hiy := integral_mono (integrable_finsetSum (Finset.range T) fun s _ ↦ hy_int s)
        (integrable_const R_dual) hpt_y
      rw [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ) R_dual] at hiΛ hiy
      linarith [mul_le_mul_of_nonneg_left hiΛ (inv_nonneg.mpr hβ₁.le),
        mul_le_mul_of_nonneg_left hiy (inv_nonneg.mpr hβ₂.le)]
    have hB_sub : (B - Linf) * μ.real Set.univ = B * μ.real Set.univ - Linf * μ.real Set.univ :=
      sub_mul B Linf (μ.real Set.univ)
    calc ∑ s ∈ Finset.range T, wz s * Ez s
        ≤ ∑ s ∈ Finset.range T, ((EL s - EL (s + 1)) + Lz * δz s ^ 2 * σ ^ 2 / 2 * μ.real Set.univ +
            (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
              β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ))) :=
          Finset.sum_le_sum fun s _ ↦ hstep s
      _ = (∑ s ∈ Finset.range T, (EL s - EL (s + 1))) +
            (∑ s ∈ Finset.range T, Lz * δz s ^ 2 * σ ^ 2 / 2 * μ.real Set.univ) +
            (∑ s ∈ Finset.range T, (β₁⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).Λ - (run s ω₀).Λ‖ ^ 2 ∂μ) +
              β₂⁻¹ * (∫ ω₀, ‖(run (s + 1) ω₀).y - (run s ω₀).y‖ ^ 2 ∂μ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ K := by rw [htel]; dsimp only [K]; linarith [hEL_zero_le, hEL_ge T, hnoise, hdual, hB_sub]
  have hsum_wz := summable_of_sum_range_le (fun t ↦ mul_nonneg (hwz_nn t) (hEz_nn t)) hsum_range_le
  have hsum_z : Summable (fun t ↦ δz t * Ez t) := by
    have htail : Summable (fun k ↦ δz (k + T₀) * Ez (k + T₀)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hδz_nn _) (hEz_nn _)) (fun k ↦ ?_)
        (((summable_nat_add_iff T₀).mpr hsum_wz).const_smul (2 : ℝ))
      have hd := mul_le_mul_of_nonneg_right (hdom (k + T₀) (Nat.le_add_left T₀ k)) (hEz_nn (k + T₀))
      dsimp only [wz] at hd ⊢; rw [smul_eq_mul]; linarith
    exact (summable_nat_add_iff T₀).mp htail
  have hfreq_z : ∀ ε > 0, ∀ T : ℕ, ∃ t ≥ T, Ez t < ε := fun ε hε T ↦ by
    by_contra hnot; push Not at hnot
    have hδ_shift : Summable (fun k ↦ δz (k + T)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ hδz_nn _) (fun k ↦ ?_)
        (((summable_nat_add_iff T).mpr hsum_z).const_smul ε⁻¹)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hnot (k + T) (Nat.le_add_left T k)) (hδz_nn (k + T)))
        (inv_nonneg.mpr hε.le)
      rw [mul_comm (δz (k + T)) ε, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2
      simpa [smul_eq_mul] using h2
    exact hδz_nsum ((summable_nat_add_iff T).mp hδ_shift)
  have hEz_ub : ∀ t, Ez t ≤ G * μ.real Set.univ := fun t ↦ by
    have hm := measurable_gradZAugLagrangian_of_components m n N S β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m (t + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (t + 1)))
      (measurable_admmPoint_v.comp (hrun_m (t + 1)))
      (measurable_admmPoint_z.comp (hrun_m t))
      (measurable_admmPoint_Λ.comp (hrun_m t)) (measurable_admmPoint_y.comp (hrun_m t))
    dsimp only [Function.comp_def] at hm
    have hint : Integrable (fun ω₀ ↦
        ‖gradZAugLagrangian m n N S β₁ β₂ (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
          (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2) μ :=
      Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable G
        (ae_of_all _ fun ω₀ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hBG t ω₀).2.2.2.2)
    have hmono := integral_mono hint (integrable_const G) fun ω₀ ↦ (hBG t ω₀).2.2.2.2
    rwa [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ) G] at hmono
  refine ⟨hsum_z, hfreq_z, le_antisymm ?_
    (Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop hEz_ub)
      (Eventually.of_forall hEz_nn))⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  refine Filter.liminf_le_of_frequently_le
    (Filter.frequently_atTop.mpr fun T ↦
      let ⟨t, ht, hlt⟩ := hfreq_z ε hε T; ⟨t, ht, hlt.le⟩)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall hEz_nn))

private lemma exists_subseq_norm_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {X : ℕ → E} {δ : ℕ → ℝ} (hδ_nn : ∀ t, 0 ≤ δ t) (hδ_nsum : ¬ Summable δ)
    (hsum : Summable (fun t ↦ δ t * ‖X t‖ ^ 2)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ X (ψ k)) atTop (𝓝 0) := by
  have hfreq : ∀ ε > 0, ∀ T : ℕ, ∃ t ≥ T, ‖X t‖ < ε := fun ε hε T ↦ by
    by_contra hnot; push Not at hnot
    have hδ_shift : Summable (fun k ↦ δ (k + T)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ hδ_nn _) (fun k ↦ ?_)
        (((summable_nat_add_iff T).mpr hsum).const_smul ((ε ^ 2)⁻¹))
      have hge := pow_le_pow_left₀ hε.le (hnot (k + T) (Nat.le_add_left T k)) 2
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge (hδ_nn (k + T)))
        (inv_nonneg.mpr (sq_nonneg ε))
      rw [mul_comm (δ (k + T)) (ε ^ 2), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'),
        one_mul] at h2
      simpa [smul_eq_mul] using h2
    exact hδ_nsum ((summable_nat_add_iff T).mp hδ_shift)
  let chooseNext : ℕ → ℕ → ℕ :=
    fun k T ↦ Classical.choose (hfreq (1 / (k + 1 : ℝ)) (by positivity) T)
  have hge : ∀ k T, T ≤ chooseNext k T := fun k T ↦
    (Classical.choose_spec (hfreq (1 / (k + 1 : ℝ)) (by positivity) T)).1
  have hlt : ∀ k T, ‖X (chooseNext k T)‖ < 1 / (k + 1 : ℝ) := fun k T ↦
    (Classical.choose_spec (hfreq (1 / (k + 1 : ℝ)) (by positivity) T)).2
  let ψ : ℕ → ℕ := Nat.rec (chooseNext 0 0) (fun k prev ↦ chooseNext (k + 1) (prev + 1))
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hge (k + 1) (ψ k + 1)), ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  cases k with
  | zero => simpa [ψ] using (hlt 0 0).le
  | succ k => simpa [ψ] using (hlt (k + 1) (ψ k + 1)).le

private lemma cont_dft_probeMaskMul (m n : ℕ) [NeZero m]
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
      dftEquiv m (probeMaskMul S p.1 p.2)) := by
  have hfn : (fun p : EuclideanSpace ℂ (Fin (m * m)) × EuclideanSpace ℂ (Fin (n * n)) ↦
      probeMaskMul S p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun k ↦ p.1 k * maskMul S p.2 k) := by ext p k; rfl
  have hpm : Continuous (fun p : EuclideanSpace ℂ (Fin (m * m)) ×
      EuclideanSpace ℂ (Fin (n * n)) ↦ probeMaskMul S p.1 p.2) := by
    rw [hfn]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
      ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp ((maskMul S).continuous.comp continuous_snd)))
  exact (dftEquiv m).continuous.comp hpm

private lemma nonblind_u_v_dual_residues {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (ω₀ : Ω₀)
    {C : ℝ} (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : Summable (fun t ↦
      ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
          (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
          (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
    (hvg : Tendsto (fun t ↦
      (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).v -
        grad2D n (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hz_step : Tendsto (fun t ↦
      (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).z -
        (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hvisit : ∀ j : Fin N, Tendsto (lastVisitSucc j (fun k ↦ batch k ω₀)) atTop atTop)
    (hz_lv : ∀ j : Fin N, Tendsto (fun t ↦
      (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z -
        (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) atTop (𝓝 0)) :
    let run := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
    Tendsto (fun t ↦ (run (t + 1) ω₀).Λ - (run t ω₀).Λ) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (run (t + 1) ω₀).v - (run t ω₀).v) atTop (𝓝 0) ∧
    (∀ j : Fin N, Tendsto (fun t ↦
      (run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))
      atTop (𝓝 0)) ∧
    Tendsto (fun t ↦ (run (t + 1) ω₀).u - (run t ω₀).u) atTop (𝓝 0) := by
  let run := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hω_const : ∀ t, (run t ω₀).ω = pt₀.ω := fun t ↦
    admmRun_ω_eq_of_blind_false m n N c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
  have hΛ_step : Tendsto (fun t ↦ (run (t + 1) ω₀).Λ - (run t ω₀).Λ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t ↦ ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun t ↦ by linarith [sq_nonneg ‖(run (t + 1) ω₀).y - (run t ω₀).y‖])
        hsum_dual.tendsto_atTop_zero
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hv_step : Tendsto (fun t ↦ (run (t + 1) ω₀).v - (run t ω₀).v) atTop (𝓝 0) := by
    have hgz : Tendsto (fun t ↦ grad2D n ((run (t + 1) ω₀).z - (run t ω₀).z)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        (grad2D n).continuous.continuousAt.tendsto.comp hz_step
    rw [show (fun t ↦ (run (t + 1) ω₀).v - (run t ω₀).v) = fun t ↦
        ((run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z) -
          ((run t ω₀).v - grad2D n (run t ω₀).z) +
          grad2D n ((run (t + 1) ω₀).z - (run t ω₀).z) from funext fun t ↦ by rw [map_sub]; abel]
    have hsum := ((hvg.comp (tendsto_add_atTop_nat 1)).sub hvg).add hgz
    dsimp only [Function.comp_def] at hsum; simpa only [sub_self, add_zero] using hsum
  have hpm_sub_le : ∀ (j : Fin N) (z₁ z₂ : EuclideanSpace ℂ (Fin (n * n))),
      ‖dftEquiv m (probeMaskMul (S j) pt₀.ω z₁) - dftEquiv m (probeMaskMul (S j) pt₀.ω z₂)‖ ≤
        C * ‖z₁ - z₂‖ := fun j z₁ z₂ ↦ by
    rw [← map_sub, (dftEquiv m).norm_map, ← probeMaskMul_sub_right, probeMaskMul_def]
    calc ‖vecMul pt₀.ω (maskMul (S j) (z₁ - z₂))‖
        ≤ linfNorm pt₀.ω * ‖maskMul (S j) (z₁ - z₂)‖ := norm_vecMul_le_linfNorm_mul _ _
      _ ≤ ‖pt₀.ω‖ * ‖z₁ - z₂‖ :=
          mul_le_mul (linfNorm_le_norm _) ((hS j).norm_maskMul_le _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ C * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right
          (by simpa [run, hω_const 0] using (hbdd_primal 0 ω₀).1) (norm_nonneg _)
  have hu_dft : ∀ j : Fin N, Tendsto (fun t ↦
      (run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z))
      atTop (𝓝 0) := fun j ↦ by
    have hpos_ev : ∀ᶠ t in atTop, 0 < lastVisitSucc j (fun k ↦ batch k ω₀) t :=
      (hvisit j).eventually (eventually_gt_atTop 0)
    have h_s : Tendsto (fun t ↦ let s := lastVisitSucc j (fun k ↦ batch k ω₀) t
        (run s ω₀).u j - dftEquiv m (probeMaskMul (S j) (run s ω₀).ω (run s ω₀).z))
        atTop (𝓝 0) := by
      have hΛ_s : Tendsto (fun t ↦ let s := lastVisitSucc j (fun k ↦ batch k ω₀) t
          β₁⁻¹ • ((run s ω₀).Λ j - (run (s - 1) ω₀).Λ j)) atTop (𝓝 0) := by
        have hΛj : Tendsto (fun τ ↦ β₁⁻¹ • ((run (τ + 1) ω₀).Λ j - (run τ ω₀).Λ j))
            atTop (𝓝 0) := by
          have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
            j).tendsto 0 |>.comp hΛ_step).const_smul β₁⁻¹
          simpa only [Function.comp_def, PiLp.sub_apply, PiLp.zero_apply, smul_zero] using h1
        have hsub_t : Tendsto (fun t ↦ lastVisitSucc j (fun k ↦ batch k ω₀) t - 1) atTop atTop :=
          tendsto_atTop_atTop.mpr fun B ↦
            let ⟨T, hT⟩ := tendsto_atTop_atTop.mp (hvisit j) (B + 1)
            ⟨T, fun t ht ↦ by have := hT t ht; omega⟩
        refine (hΛj.comp hsub_t).congr' ?_
        filter_upwards [hpos_ev] with t ht
        dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel ht]
      refine hΛ_s.congr' ?_
      filter_upwards [hpos_ev] with t ht
      dsimp only; set s := lastVisitSucc j (fun k ↦ batch k ω₀) t
      have hmem : j ∈ batch (s - 1) ω₀ := mem_pred_of_lastVisitSucc_pos ht
      have hsub1 : s - 1 + 1 = s := Nat.sub_add_cancel ht
      have hstepΛ : (run s ω₀).Λ j - (run (s - 1) ω₀).Λ j =
          β₁ • ((run s ω₀).u j - dftEquiv m (probeMaskMul (S j) (run s ω₀).ω (run s ω₀).z)) := by
        conv_lhs => rw [← hsub1]
        dsimp only [run]; rw [admmRun_succ, admmStep_Λ_apply]; dsimp only
        simp only [hmem, ↓reduceIte, ← admmRun_succ, hsub1]; abel
      rw [hstepΛ, smul_smul, inv_mul_cancel₀ hβ₁.ne', one_smul]
    have hpm_diff : Tendsto (fun t ↦
        dftEquiv m (probeMaskMul (S j) (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω
          (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) -
        dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        (by simpa only [norm_zero, mul_zero] using (hz_lv j).norm.const_mul C)
      simp only [hω_const]; rw [norm_sub_rev]; exact hpm_sub_le j _ _
    rw [show (fun t ↦ (run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) =
        fun t ↦ ((run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω
            (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z)) +
        (dftEquiv m (probeMaskMul (S j) (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).ω
          (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) -
          dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) from funext fun t ↦ by
        rw [← admmRun_u_eq_at_lastVisitSucc m n N false c₀ metric S d lam α β₁ β₂ δω δz
          gOmega gZ batch pt₀ ω₀ j t]; abel]
    simpa only [add_zero] using h_s.add hpm_diff
  have hu_step : Tendsto (fun t ↦ (run (t + 1) ω₀).u - (run t ω₀).u) atTop (𝓝 0) := by
    have hcoord : ∀ j : Fin N,
        Tendsto (fun t ↦ (run (t + 1) ω₀).u j - (run t ω₀).u j) atTop (𝓝 0) := fun j ↦ by
      rw [show (fun t ↦ (run (t + 1) ω₀).u j - (run t ω₀).u j) = fun t ↦
          ((run (t + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z)) -
          ((run t ω₀).u j - dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) +
          (dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z) -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) from funext fun t ↦ by abel]
      have hpm : Tendsto (fun t ↦
          dftEquiv m (probeMaskMul (S j) (run (t + 1) ω₀).ω (run (t + 1) ω₀).z) -
            dftEquiv m (probeMaskMul (S j) (run t ω₀).ω (run t ω₀).z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
          (by simpa only [norm_zero, mul_zero] using hz_step.norm.const_mul C)
        simp only [hω_const]; exact hpm_sub_le j _ _
      simpa only [Function.comp_def, sub_self, add_zero] using
        (((hu_dft j).comp (tendsto_add_atTop_nat 1)).sub (hu_dft j)).add hpm
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcoord)
  exact ⟨hΛ_step, hv_step, hu_dft, hu_step⟩

private lemma nonblind_kkt_of_subseq {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (ω₀ : Ω₀)
    {C : ℝ} (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : Summable (fun t ↦
      ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
          (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
          (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
    (hvg : Tendsto (fun t ↦
      (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).v -
        grad2D n (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hz_step : Tendsto (fun t ↦
      (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).z -
        (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z)
      atTop (𝓝 0))
    (hvisit : ∀ j : Fin N, Tendsto (lastVisitSucc j (fun k ↦ batch k ω₀)) atTop atTop)
    (hz_lv : ∀ j : Fin N, Tendsto (fun t ↦
      (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z -
        (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) atTop (𝓝 0))
    (φ : ℕ → ℕ) (ptStar : ADMMPoint m n N) (hφ : StrictMono φ)
    (hlim : Tendsto (fun l ↦
      admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀)
      atTop (𝓝 ptStar))
    (hgrad_z : Tendsto (fun l ↦
      let pt := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l) ω₀
      let pt1 :=
        admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ l + 1) ω₀
      gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y) atTop (𝓝 0)) :
    ptStar.ω = pt₀.ω ∧
      IsNonblindKKTPoint m n N metric S d lam α β₁ β₂
        ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y := by
  let run := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨hΛ_step, hv_step, hu_dft, hu_step⟩ := nonblind_u_v_dual_residues m n N c₀ metric
    S hS d lam α hβ₁ β₂ δω δz gOmega gZ batch pt₀ ω₀ hbdd_primal hsum_dual hvg hz_step
    hvisit hz_lv
  have hu_lim : Tendsto (fun l ↦ (run (φ l) ω₀).u) atTop (𝓝 ptStar.u) :=
    (continuous_admmPoint_u.tendsto ptStar).comp hlim
  have hω_lim : Tendsto (fun l ↦ (run (φ l) ω₀).ω) atTop (𝓝 ptStar.ω) :=
    (continuous_admmPoint_ω.tendsto ptStar).comp hlim
  have hv_lim : Tendsto (fun l ↦ (run (φ l) ω₀).v) atTop (𝓝 ptStar.v) :=
    (continuous_admmPoint_v.tendsto ptStar).comp hlim
  have hz_lim : Tendsto (fun l ↦ (run (φ l) ω₀).z) atTop (𝓝 ptStar.z) :=
    (continuous_admmPoint_z.tendsto ptStar).comp hlim
  have hΛ_lim : Tendsto (fun l ↦ (run (φ l) ω₀).Λ) atTop (𝓝 ptStar.Λ) :=
    (continuous_admmPoint_Λ.tendsto ptStar).comp hlim
  have hy_lim : Tendsto (fun l ↦ (run (φ l) ω₀).y) atTop (𝓝 ptStar.y) :=
    (continuous_admmPoint_y.tendsto ptStar).comp hlim
  have hω_star : ptStar.ω = pt₀.ω := tendsto_nhds_unique hω_lim (by
    have heq : (fun l ↦ (run (φ l) ω₀).ω) = fun _ ↦ pt₀.ω :=
      funext fun l ↦ admmRun_ω_eq_of_blind_false m n N c₀ metric S d lam α β₁ β₂ δω δz
        gOmega gZ batch pt₀ (φ l) ω₀
    rw [heq]; exact tendsto_const_nhds)
  have hu1_lim : Tendsto (fun l ↦ (run (φ l + 1) ω₀).u) atTop (𝓝 ptStar.u) := by
    have h1 := hu_lim.add (hu_step.comp hφ_top)
    dsimp only [Function.comp_def, run] at h1 ⊢; simpa only [add_sub_cancel, add_zero] using h1
  have hv1_lim : Tendsto (fun l ↦ (run (φ l + 1) ω₀).v) atTop (𝓝 ptStar.v) := by
    have h1 := hv_lim.add (hv_step.comp hφ_top)
    dsimp only [Function.comp_def, run] at h1 ⊢; simpa only [add_sub_cancel, add_zero] using h1
  have hkkt1 : ∀ j : Fin N, ptStar.u j = dftEquiv m (probeMaskMul (S j) ptStar.ω ptStar.z) :=
    fun j ↦ by
      have h1 := (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
        j).tendsto ptStar.u).comp hu_lim)
      have h2 := ((cont_dft_probeMaskMul m n (S j)).tendsto (ptStar.ω, ptStar.z)).comp
        (hω_lim.prodMk_nhds hz_lim)
      exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) ((hu_dft j).comp hφ_top))
  have hkkt2 : ptStar.v = grad2D n ptStar.z :=
    sub_eq_zero.mp (tendsto_nhds_unique
      (hv_lim.sub (((grad2D n).continuous.tendsto ptStar.z).comp hz_lim)) (hvg.comp hφ_top))
  have hkkt4 : -(lam⁻¹ • ptStar.y) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun v ↦ ((aitvReg α v : ℝ) : EReal)) ptStar.v := by
    let gSeq : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) := fun l ↦
      -(lam⁻¹ • ((run (φ l) ω₀).y + β₂ • ((run (φ l + 1) ω₀).v - grad2D n (run (φ l) ω₀).z)))
    have hmem : ∀ l, gSeq l ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun v ↦ ((aitvReg α v : ℝ) : EReal)) ((run (φ l + 1) ω₀).v) := fun l ↦ by
      dsimp only [gSeq, run]; rw [admmRun_succ, admmStep_v]
      exact neg_smul_sub_mem_innerLimitingSubdiff_vUpdate hlam hα0 hα1 hβ₂ _ _
    have hg_lim : Tendsto gSeq atTop (𝓝 (-(lam⁻¹ • ptStar.y))) := by
      have hres_lim : Tendsto (fun l ↦ (run (φ l + 1) ω₀).v - grad2D n (run (φ l) ω₀).z)
          atTop (𝓝 0) := by
        have h1 := hv1_lim.sub (((grad2D n).continuous.tendsto ptStar.z).comp hz_lim)
        dsimp only [Function.comp_def, run] at h1 ⊢; simpa only [hkkt2, sub_self] using h1
      simpa only [smul_zero, add_zero] using
        (hy_lim.add (hres_lim.const_smul β₂)).const_smul lam⁻¹ |>.neg
    exact mem_innerLimitingSubdiff_aitvReg_of_tendsto α hmem hv1_lim hg_lim
  have hkkt6 : gradZAugLagrangian m n N S β₁ β₂
      ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y = 0 := by
    have hω1_lim : Tendsto (fun l ↦ (run (φ l + 1) ω₀).ω) atTop (𝓝 ptStar.ω) := by
      have heq : (fun l ↦ (run (φ l + 1) ω₀).ω) = fun _ ↦ ptStar.ω :=
        funext fun l ↦ (admmRun_ω_eq_of_blind_false m n N c₀ metric S d lam α β₁ β₂ δω δz
          gOmega gZ batch pt₀ (φ l + 1) ω₀).trans hω_star.symm
      rw [heq]; exact tendsto_const_nhds
    have hprod := hu1_lim.prodMk_nhds (hω1_lim.prodMk_nhds (hv1_lim.prodMk_nhds
      (hz_lim.prodMk_nhds (hΛ_lim.prodMk_nhds hy_lim))))
    have hsymm := ((admmPointHomeomorphProd m n N).symm.continuous.tendsto
      (admmPointHomeomorphProd m n N ptStar)).comp hprod
    rw [Homeomorph.symm_apply_apply] at hsymm
    exact tendsto_nhds_unique
      (((continuous_gradZAugLagrangian_admmPoint m n N S β₁ β₂).tendsto ptStar).comp hsymm)
      hgrad_z
  have hkkt3 : ∀ j : Fin N,
      (metric = .agm → ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (ptStar.u j k)) ∧
            ∀ k, s k * ((‖ptStar.u j k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + ptStar.Λ j k = 0) ∧
      (metric = .ipm → (∀ k, 0 < d j k → ptStar.u j k ≠ 0) ∧
          ∃ s : EuclideanSpace ℂ (Fin (m * m)),
            (∀ k, s k ∈ signSet (ptStar.u j k)) ∧
              ∀ k, s k * ((if d j k = 0 then ‖ptStar.u j k‖
                  else ‖ptStar.u j k‖ - d j k / ‖ptStar.u j k‖ : ℝ) : ℂ) +
                ptStar.Λ j k = 0) := fun j ↦ by
    let s : ℕ → ℕ := fun t ↦ lastVisitSucc j (fun k ↦ batch k ω₀) (t + 1)
    have hs_top : Tendsto s atTop atTop := (hvisit j).comp (tendsto_add_atTop_nat 1)
    obtain ⟨L₀, hL₀⟩ :=
      eventually_atTop.mp ((hs_top.comp hφ_top).eventually (eventually_gt_atTop 0))
    have hs_pos : ∀ r, 0 < s (φ (r + L₀)) := fun r ↦ hL₀ (r + L₀) (Nat.le_add_left L₀ r)
    let τ : ℕ → ℕ := fun r ↦ s (φ (r + L₀)) - 1
    have hτ_succ : ∀ r, τ r + 1 = s (φ (r + L₀)) := fun r ↦ Nat.sub_add_cancel (hs_pos r)
    have hj_mem : ∀ r, j ∈ batch (τ r) ω₀ := fun r ↦ mem_pred_of_lastVisitSucc_pos (hs_pos r)
    have hφ_L : Tendsto (fun r ↦ φ (r + L₀)) atTop atTop :=
      hφ_top.comp (tendsto_add_atTop_nat L₀)
    have hτ_top : Tendsto τ atTop atTop := tendsto_atTop_atTop.mpr fun K ↦
      let ⟨T, hT⟩ := tendsto_atTop_atTop.mp (hs_top.comp hφ_L) (K + 1)
      ⟨T, fun r hr ↦ by have := hT r hr; dsimp only [τ, Function.comp_def] at *; omega⟩
    let uSeq : ℕ → EuclideanSpace ℂ (Fin (m * m)) := fun r ↦ (run (φ (r + L₀) + 1) ω₀).u j
    let wSeq : ℕ → EuclideanSpace ℂ (Fin (m * m)) :=
      fun r ↦ dftEquiv m (probeMaskMul (S j) (run (τ r) ω₀).ω (run (τ r) ω₀).z)
    let ΛSeq : ℕ → EuclideanSpace ℂ (Fin (m * m)) := fun r ↦ (run (τ r) ω₀).Λ j
    let Λtilde : ℕ → EuclideanSpace ℂ (Fin (m * m)) := fun r ↦ ΛSeq r + β₁ • (uSeq r - wSeq r)
    have hu_eq : ∀ r, uSeq r = uUpdateVec c₀ metric β₁ (d j) (wSeq r - β₁⁻¹ • ΛSeq r) :=
      fun r ↦ by
        have h1 := admmRun_u_eq_at_lastVisitSucc m n N false c₀ metric S d lam α β₁ β₂ δω δz
          gOmega gZ batch pt₀ ω₀ j (φ (r + L₀) + 1)
        change uSeq r = (run (s (φ (r + L₀))) ω₀).u j at h1
        rw [h1, ← hτ_succ r]; dsimp only [run]; rw [admmRun_succ, admmStep_u_apply]
        simp only [hj_mem r, ↓reduceIte]; rfl
    have huSeq_lim : Tendsto uSeq atTop (𝓝 (ptStar.u j)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
        j).tendsto ptStar.u).comp hu1_lim).comp (tendsto_add_atTop_nat L₀)
    have hz_diff : Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).z - (run (τ r) ω₀).z)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (by simpa only [Function.comp_def, norm_zero, add_zero] using
          (hz_step.comp hτ_top).norm.add ((hz_lv j).comp hφ_L).norm)
      by_cases hj : j ∈ batch (φ (r + L₀)) ω₀
      · have hτ_eq : τ r = φ (r + L₀) := by simp [τ, s, lastVisitSucc_succ, hj]
        rw [hτ_eq, sub_self, norm_zero]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
      · have hs_eq : s (φ (r + L₀)) = lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀)) := by
          simp [s, lastVisitSucc_succ, hj]
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (run (φ (r + L₀)) ω₀).z (run (s (φ (r + L₀))) ω₀).z (run (τ r) ω₀).z
        have h1 : ‖(run (s (φ (r + L₀))) ω₀).z - (run (τ r) ω₀).z‖ =
            ‖(run (τ r + 1) ω₀).z - (run (τ r) ω₀).z‖ := by
          dsimp only [τ]; rw [Nat.sub_add_cancel (hs_pos r)]
        rw [h1, hs_eq] at htri; linarith
    have hΛ_diff : Tendsto (fun r ↦ (run (φ (r + L₀)) ω₀).Λ j - (run (τ r) ω₀).Λ j)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hΛ_step_j : Tendsto (fun k ↦ (run (k + 1) ω₀).Λ j - (run k ω₀).Λ j) atTop (𝓝 0) := by
        have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
          j).tendsto 0).comp hΛ_step
        simpa only [Function.comp_def, PiLp.sub_apply, PiLp.zero_apply] using h1
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (by simpa only [Function.comp_def, norm_zero] using (hΛ_step_j.comp hτ_top).norm)
      by_cases hj : j ∈ batch (φ (r + L₀)) ω₀
      · have hτ_eq : τ r = φ (r + L₀) := by simp [τ, s, lastVisitSucc_succ, hj]
        rw [hτ_eq, sub_self, norm_zero]; exact norm_nonneg _
      · have hs_eq : s (φ (r + L₀)) = lastVisitSucc j (fun k ↦ batch k ω₀) (φ (r + L₀)) := by
          simp [s, lastVisitSucc_succ, hj]
        have hΛ_eq := admmRun_lambda_eq_at_lastVisitSucc m n N false c₀ metric S d lam α β₁ β₂
          δω δz gOmega gZ batch pt₀ ω₀ j (φ (r + L₀))
        dsimp only [run]; rw [hΛ_eq, ← hs_eq, ← hτ_succ r]
    have hωτ_lim : Tendsto (fun r ↦ (run (τ r) ω₀).ω) atTop (𝓝 ptStar.ω) := by
      have heq : (fun r ↦ (run (τ r) ω₀).ω) = fun _ ↦ ptStar.ω :=
        funext fun r ↦ (admmRun_ω_eq_of_blind_false m n N c₀ metric S d lam α β₁ β₂ δω δz
          gOmega gZ batch pt₀ (τ r) ω₀).trans hω_star.symm
      rw [heq]; exact tendsto_const_nhds
    have hzτ_lim : Tendsto (fun r ↦ (run (τ r) ω₀).z) atTop (𝓝 ptStar.z) := by
      have h1 := (hz_lim.comp (tendsto_add_atTop_nat L₀)).sub hz_diff
      dsimp only [Function.comp_def, run] at h1 ⊢; simpa only [sub_sub_cancel, sub_zero] using h1
    have hwSeq_lim : Tendsto wSeq atTop (𝓝 (ptStar.u j)) := by
      rw [hkkt1 j]
      have hres := ((cont_dft_probeMaskMul m n (S j)).tendsto (ptStar.ω, ptStar.z)).comp
        (hωτ_lim.prodMk_nhds hzτ_lim)
      change Tendsto wSeq atTop (𝓝 (dftEquiv m (probeMaskMul (S j) ptStar.ω ptStar.z))) at hres
      exact hres
    have hΛτ_lim : Tendsto ΛSeq atTop (𝓝 (ptStar.Λ j)) := by
      have hΛj := (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
        j).tendsto ptStar.Λ).comp hΛ_lim).comp (tendsto_add_atTop_nat L₀)
      have h1 := hΛj.sub hΛ_diff
      dsimp only [Function.comp_def, run, ΛSeq] at h1 ⊢; simpa only [sub_sub_cancel,
        sub_zero] using h1
    have hΛtilde_lim : Tendsto Λtilde atTop (𝓝 (ptStar.Λ j)) := by
      simpa only [sub_self, smul_zero, add_zero] using
        hΛτ_lim.add ((huSeq_lim.sub hwSeq_lim).const_smul β₁)
    have hne0 : metric = .ipm → ∀ k, 0 < d j k → ptStar.u j k ≠ 0 := fun hm k hk ↦ by
      refine ipm_ne_zero_of_tendsto_of_bound hβ₁ (fun r k' hk' ↦ ?_) huSeq_lim k hk
      rw [hu_eq r, uUpdateVec_apply, uUpdateScalar_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (uUpdateRadius_nonneg metric hβ₁ (hd j k') (norm_nonneg _))]
      have hsgn : ‖sgnWith c₀ ((wSeq r - β₁⁻¹ • ΛSeq r) k')‖ = 1 := by
        by_cases hw0 : (wSeq r - β₁⁻¹ • ΛSeq r) k' = 0
        · simp [hw0, hc₀]
        · exact norm_sgnWith_of_ne_zero c₀ hw0
      rw [hsgn, mul_one, hm]; exact uUpdateRadius_ipm_ge_sqrt_div hβ₁ (hd j k') (norm_nonneg _)
    cases metric with
    | agm =>
      refine ⟨fun _ ↦ u_kkt_of_tendsto .agm (d j) (fun r ↦ by
          dsimp only [Λtilde]; rw [hu_eq r]
          exact uUpdateVec_kkt_eq hc₀ .agm hβ₁ (hd j) (wSeq r) (ΛSeq r))
        huSeq_lim hΛtilde_lim (fun h ↦ by contradiction), fun h ↦ by contradiction⟩
    | ipm =>
      refine ⟨fun h ↦ by contradiction, fun _ ↦ u_kkt_of_tendsto .ipm (d j) (fun r ↦ by
          dsimp only [Λtilde]; rw [hu_eq r]
          exact uUpdateVec_kkt_eq hc₀ .ipm hβ₁ (hd j) (wSeq r) (ΛSeq r))
        huSeq_lim hΛtilde_lim hne0⟩
  refine ⟨hω_star, ?_⟩
  rw [isNonblindKKTPoint_def]
  cases metric with
  | agm => exact ⟨hkkt1, hkkt2, fun j ↦ (hkkt3 j).1 rfl, hkkt4, hkkt6⟩
  | ipm => exact ⟨hkkt1, hkkt2, fun j ↦ (hkkt3 j).2 rfl, hkkt4, hkkt6⟩

/-- Almost-sure subsequential KKT convergence for the non-blind stochastic ADMM algorithm
(`Theorem \ref{thm:kkt}`, `main.tex:577–579` with `blind = false`): under `0 < b ≤ N`, i.i.d.
uniform mini-batch sampling, `StochasticGradAssumption`, uniform `(ω^t, z^t)` boundedness,
dual-difference square-summability, and `z` step-size bounds `0 ≤ δz < 2 / Lz`, `∑ δz = ∞`,
`∑ δz² < ∞` (with no step-size hypotheses on `δω`), almost every trajectory admits a
subsequence converging to a non-blind KKT point `ptStar` with `ptStar.ω = pt₀.ω`. -/
theorem kkt_subsequential_convergence_nonblind {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    (m n N b : ℕ) [NeZero m] [NeZero n] [NeZero N] (hb0 : 0 < b) (hbN : b ≤ N)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (h_iid : IsIIDSample batch (uniformBatchMeasure N b) μ)
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ} (hassume : StochasticGradAssumption μ m n N false c₀ metric S d lam α β₁ β₂
      δω δz gOmega gZ batch h_iid.measurable pt₀ A₁ A₂ A₃) {C R_dual : ℝ} (hC : 0 < C)
    (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤ C ∧
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤ C)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual)
    (hδz_nn : ∀ t, 0 ≤ δz t)
    (hδz_lt : ∀ t, δz t < 2 / (β₁ * (N : ℝ) * C ^ 2 + β₂ * ‖laplacian2D n‖))
    (hδz_nsum : ¬ Summable δz) (hδz_sq : Summable (fun t ↦ δz t ^ 2)) :
    ∀ᵐ ω₀ ∂μ, ∃ (φ : ℕ → ℕ) (ptStar : ADMMPoint m n N),
      StrictMono φ ∧
      Tendsto (fun k ↦
        admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (φ k) ω₀)
        atTop (𝓝 ptStar) ∧
      ptStar.ω = pt₀.ω ∧
      IsNonblindKKTPoint m n N metric S d lam α β₁ β₂
        ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y := by
  have : IsProbabilityMeasure μ := h_iid.isProbabilityMeasure_left
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  obtain ⟨M, _, G, σ, _, _, hG_pos, hσ_pos, hpt_bdd, hv_grad, hBG, hvar⟩ :=
    bounded_iterates_and_variance m n N false hc₀ metric S hS hd hlam hα0 hβ₁ hβ₂
      δω δz gOmega gZ batch h_iid.measurable pt₀ hinit_ipm hassume hC.le hRd hbdd_primal hsum_dual
  obtain ⟨hsum_z, _, _⟩ := finite_length_liminf_nonblind m n N hc₀ metric S hS hd hlam hα0 hα1
    hβ₁ hβ₂ δω δz gOmega gZ batch h_iid.measurable pt₀ hinit_ipm hassume hC hRd hbdd_primal
    hsum_dual hδz_nn hδz_lt hδz_nsum hδz_sq
  let run := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hrun_m : ∀ k, Measurable (run k) := fun k ↦
    (measurable_admmRun_batchFiltration m n N false c₀ metric S d lam α β₁ β₂ δω δz
      hassume.measurable_gOmega hassume.measurable_gZ batch h_iid.measurable pt₀ k).mono
      ((batchFiltration batch h_iid.measurable).le k) le_rfl
  have hz_int : ∀ t, Integrable (fun ω₀ ↦ δz t * ‖gradZAugLagrangian m n N S β₁ β₂
      (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
      (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2) μ := fun t ↦ by
    have hm := measurable_gradZAugLagrangian_of_components m n N S β₁ β₂
      (measurable_admmPoint_u.comp (hrun_m (t + 1)))
      (measurable_admmPoint_ω.comp (hrun_m (t + 1)))
      (measurable_admmPoint_v.comp (hrun_m (t + 1)))
      (measurable_admmPoint_z.comp (hrun_m t))
      (measurable_admmPoint_Λ.comp (hrun_m t)) (measurable_admmPoint_y.comp (hrun_m t))
    exact Integrable.of_bound ((hm.norm.pow_const 2).const_mul (δz t)).aestronglyMeasurable
      (δz t * G) (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hδz_nn t) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hBG t ω₀).2.2.2.2 (hδz_nn t))
  have hae_grad_z : ∀ᵐ ω₀ ∂μ, Summable (fun t ↦ δz t * ‖gradZAugLagrangian m n N S β₁ β₂
      (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
      (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2) := by
    refine ae_summable_of_summable_integral_norm hz_int ?_
    have hnorm_eq : (fun t : ℕ ↦ ∫ ω₀, ‖δz t * ‖gradZAugLagrangian m n N S β₁ β₂
        (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2‖ ∂μ) =
        fun t ↦ δz t * ∫ ω₀, ‖gradZAugLagrangian m n N S β₁ β₂
          (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
          (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 ∂μ := funext fun t ↦ by
      simp_rw [Real.norm_of_nonneg (mul_nonneg (hδz_nn t) (sq_nonneg _)), integral_const_mul]
    rw [hnorm_eq]; exact hsum_z
  have hgz_int_le : ∀ t, ∫ ω₀, ‖gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
      (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 ∂μ ≤
      (G + σ ^ 2) * μ.real Set.univ := fun t ↦ by
    have hbd : μ[fun ω₀ ↦ ‖gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω
        (run (t + 1) ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 |
        zStepSigma m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch
          h_iid.measurable pt₀ t] ≤ᵐ[μ] fun _ ↦ G + σ ^ 2 := by
      filter_upwards [(hvar t).2] with ω₀ hω₀
      exact hω₀.trans (add_le_add (hBG t ω₀).2.2.2.2 le_rfl)
    have hint := integral_mono_ae integrable_condExp (integrable_const (G + σ ^ 2)) hbd
    rw [integral_condExp (zStepSigma_le m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ
      batch h_iid.measurable pt₀ t), integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)]
      at hint
    exact hint
  have hz_sq_eq : ∀ t ω₀, ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ ^ 2 =
      δz t ^ 2 * ‖gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
        (run t ω₀).z (run t ω₀).Λ (run t ω₀).y‖ ^ 2 := fun t ω₀ ↦ by
    have hstep : (run (t + 1) ω₀).z - (run t ω₀).z =
        -(δz t • gZ t (batch t ω₀) (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v
          (run t ω₀).z (run t ω₀).Λ (run t ω₀).y) := by
      dsimp only [run]; rw [admmRun_succ, admmStep_z]; dsimp only; abel
    rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hz_sq_int : ∀ t, Integrable (fun ω₀ ↦ ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ ^ 2) μ :=
    fun t ↦ by simp_rw [hz_sq_eq]; exact (hassume.integrable_sq_gZ t).const_mul _
  have hz_sum_int : Summable (fun t ↦ ∫ ω₀, ‖(run (t + 1) ω₀).z - (run t ω₀).z‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      (hδz_sq.mul_right ((G + σ ^ 2) * μ.real Set.univ))
    simp_rw [hz_sq_eq,
      integral_const_mul]; exact mul_le_mul_of_nonneg_left (hgz_int_le t) (sq_nonneg _)
  have hae_z_step := ae_tendsto_norm_zero_of_summable_integral_sq hz_sq_int hz_sum_int
  have hae_visit := ae_tendsto_lastVisitSucc_atTop hb0 hbN h_iid
  have hz_meas : ∀ t, StronglyMeasurable[batchFiltration batch h_iid.measurable (t + 1)]
      (fun ω₀ ↦ ‖(run (t + 1) ω₀).z - (run t ω₀).z‖) := fun t ↦
    stronglyMeasurable_norm_sub_sigma (m1 := batchFiltration batch h_iid.measurable (t + 1))
      (measurable_admmPoint_z.comp (measurable_admmRun_batchFiltration m n N false c₀
        metric S d lam α β₁ β₂ δω δz hassume.measurable_gOmega hassume.measurable_gZ batch
        h_iid.measurable pt₀ (t + 1)))
      (measurable_admmPoint_z.comp ((measurable_admmRun_batchFiltration m n N false c₀
        metric S d lam α β₁ β₂ δω δz hassume.measurable_gOmega hassume.measurable_gZ batch
        h_iid.measurable pt₀ t).mono ((batchFiltration batch h_iid.measurable).mono (Nat.le_succ t))
        le_rfl))
  have hae_z_ico := ae_tendsto_sum_Ico_lastVisit_zero hb0 hbN h_iid
    (fun t ω₀ ↦ ‖(run (t + 1) ω₀).z - (run t ω₀).z‖) (fun _ _ ↦ norm_nonneg _)
    hz_meas hz_sq_int hz_sum_int
  let K : Set (ADMMProdType m n N) :=
    Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M ×ˢ
      Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall _ M).prod ((isCompact_closedBall _ M).prod
      ((isCompact_closedBall _ M).prod ((isCompact_closedBall _ M).prod
        ((isCompact_closedBall _ M).prod (isCompact_closedBall _ M)))))
  filter_upwards [hae_grad_z, hae_z_step, hae_visit, hae_z_ico] with
    ω₀ hz_sq hz_step hvisit hz_ico
  have hz_lv : ∀ j : Fin N, Tendsto (fun t ↦
      (run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z) atTop (𝓝 0) :=
    fun j ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (hz_ico j)
      have hab := lastVisitSucc_le j (fun k ↦ batch k ω₀) t
      rw [show (run t ω₀).z - (run (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).z =
          ∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω₀) t) t,
            ((run (k + 1) ω₀).z - (run k ω₀).z) by
        rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub (fun k ↦ (run k ω₀).z),
          Finset.sum_range_sub (fun k ↦ (run k ω₀).z)]; abel]
      exact norm_sum_le _ _
  obtain ⟨ψ, hψ, hXz_ψ⟩ := exists_subseq_norm_tendsto_zero hδz_nn hδz_nsum hz_sq
  have hmem_K : ∀ k, admmPointHomeomorphProd m n N (run (ψ k) ω₀) ∈ K := fun k ↦ by
    obtain ⟨hu, hω, hv, hz, hΛ, hy⟩ := hpt_bdd (ψ k) ω₀
    exact ⟨by change (run (ψ k) ω₀).u ∈ _; rw [Metric.mem_closedBall, dist_zero_right]; exact hu,
      by change (run (ψ k) ω₀).ω ∈ _; rw [Metric.mem_closedBall, dist_zero_right]; exact hω,
      by change (run (ψ k) ω₀).v ∈ _; rw [Metric.mem_closedBall, dist_zero_right]; exact hv,
      by change (run (ψ k) ω₀).z ∈ _; rw [Metric.mem_closedBall, dist_zero_right]; exact hz,
      by change (run (ψ k) ω₀).Λ ∈ _; rw [Metric.mem_closedBall, dist_zero_right]; exact hΛ,
      by change (run (ψ k) ω₀).y ∈ _; rw [Metric.mem_closedBall, dist_zero_right]; exact hy⟩
  obtain ⟨qStar, _, χ, hχ, hq_lim⟩ := hK_cpt.tendsto_subseq hmem_K
  let φ := ψ ∘ χ
  let ptStar := (admmPointHomeomorphProd m n N).symm qStar
  have hφ_strict : StrictMono φ := hψ.comp hχ
  have hlim : Tendsto (fun l ↦ run (φ l) ω₀) atTop (𝓝 ptStar) := by
    have h1 := ((admmPointHomeomorphProd m n N).symm.continuous.tendsto qStar).comp hq_lim
    dsimp only [φ, ptStar, Function.comp_def] at h1 ⊢
    simpa only [Homeomorph.symm_apply_apply] using h1
  refine ⟨φ, ptStar, hφ_strict, hlim, ?_⟩
  exact nonblind_kkt_of_subseq m n N hc₀ metric S hS hd hlam hα0 hα1 hβ₁ hβ₂
    δω δz gOmega gZ batch pt₀ ω₀ hbdd_primal (hsum_dual ω₀).1 (hv_grad ω₀)
    hz_step hvisit hz_lv φ ptStar hφ_strict hlim (hXz_ψ.comp hχ.tendsto_atTop)

end NonblindConvergence

end Papers.arxiv_2301_02386
