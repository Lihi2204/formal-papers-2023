module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07348.WickProduct
public import Papers.arxiv_2303_07348.EvolutionSystem

/-!
# Standing Assumptions, Propagator Reduction, and Lemma 2.1 / Lemma 2.2

Formalizes Section 2 (`main.tex`, lines 390–606) of Levajković, Pilipović, Seleši, and Žigić,
*Stochastic evolution equations with Wick-analytic nonlinearities* (`arXiv:2303.07348`):

1. **Standing assumptions `(A1)–(A4)` (`main.tex:510-542`)**: `AssumptionA1`, `AssumptionA2`,
   `AssumptionA3`, `IsZeroModeClassicalSol`, `AssumptionA4`, and their unfolding/accessor APIs.
2. **Propagator perturbation and evolution family (`main.tex:484`, `550-566`)**:
   `pertMulOp`, `propagatorEvolOp`, `norm_pertMulOp_le`, `c1On_pertMulOp`, and
   `norm_propagatorEvolOp_le`.
3. **Recursive propagator solution (`main.tex:487-501`, `568-577`)**: `propagatorCoeff`,
   `propagatorCoeff_zero`, and `propagatorCoeff_ne_zero`.
4. **Solution hierarchy (Definition 2.1, `main.tex:505-507`)**: `IsCoordClassicalSol`,
   `IsAlmostClassicalSol`, `IsClassicalSol`, and `IsAlmostClassicalSol.continuousOn_banachHidaDist`.
5. **Lemma 2.1 (`\label{Lema}`, `main.tex:546-547`) and Lemma 2.2**:
   `c1On_wickRemainder`, `lemma_2_1_c1ClassicalSol`, `lemma_2_1_classicalSol`, `lemma_2_1_unique`,
   `lemma_2_2_card_orderedDecomp_le`, and `lemma_2_2_card_nestedChains_le`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped NNReal

section StandingAssumptions

variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

/-- Standing assumption `(A1)` (`main.tex:510-523`): the generators `A_α` of the `C_0`-semigroups
`T α` share a common domain `(T 0).domain` and satisfy a uniform exponential growth bound
`‖T α s‖ ≤ m * exp (w * s)` for all `α : ℕ →₀ ℕ`. -/
def AssumptionA1 (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) : Prop :=
  (∀ α : ℕ →₀ ℕ, (T α).domain = (T 0).domain) ∧
    ∃ m w : ℝ, ∀ α : ℕ →₀ ℕ, (T α).HasGrowthBound w m

omit [NormOneClass X] [CompleteSpace X] in
theorem assumptionA1_def (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) :
    AssumptionA1 T =
      ((∀ α : ℕ →₀ ℕ, (T α).domain = (T 0).domain) ∧
        ∃ m w : ℝ, ∀ α : ℕ →₀ ℕ, (T α).HasGrowthBound w m) :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem assumptionA1_iff {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} :
    AssumptionA1 T ↔
      (∀ α : ℕ →₀ ℕ, (T α).domain = (T 0).domain) ∧
        ∃ m w : ℝ, ∀ α : ℕ →₀ ℕ, (T α).HasGrowthBound w m :=
  Iff.rfl

omit [NormOneClass X] [CompleteSpace X] in
/-- Common domain property extracted from `AssumptionA1`. -/
theorem AssumptionA1.domain_eq {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    (hA1 : AssumptionA1 T) (α : ℕ →₀ ℕ) : (T α).domain = (T 0).domain :=
  hA1.1 α

omit [NormOneClass X] [CompleteSpace X] in
/-- Uniform exponential growth bound `(m, w)` extracted from `AssumptionA1`. -/
theorem AssumptionA1.existsGrowthBound {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    (hA1 : AssumptionA1 T) : ∃ m w : ℝ, ∀ α : ℕ →₀ ℕ, (T α).HasGrowthBound w m :=
  hA1.2

/-- Standing assumption `(A2)` (`main.tex:525-529`): `u_init α ∈ (T α).domain` for all `α`, and
both `u_init` and `α ↦ A_α (u_init α)` belong to a common weighted Hida space `X ⊗ (FS)_{-r, -p}`
with `r ≥ 2` and `p ≥ 0`. -/
def AssumptionA2 (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X)
    (u_init : (ℕ →₀ ℕ) → X) : Prop :=
  ∃ hdom : ∀ α : ℕ →₀ ℕ, u_init α ∈ (T α).domain,
    ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ),
      InBanachHidaDist r p u_init ∧
        InBanachHidaDist r p
          (fun α ↦ (T α).generator ⟨u_init α, (T α).generator_domain.symm ▸ hdom α⟩)

omit [NormOneClass X] [CompleteSpace X] in
theorem assumptionA2_def (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X)
    (u_init : (ℕ →₀ ℕ) → X) :
    AssumptionA2 T u_init =
      (∃ hdom : ∀ α : ℕ →₀ ℕ, u_init α ∈ (T α).domain,
        ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ),
          InBanachHidaDist r p u_init ∧
            InBanachHidaDist r p
              (fun α ↦ (T α).generator ⟨u_init α, (T α).generator_domain.symm ▸ hdom α⟩)) :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem assumptionA2_iff {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {u_init : (ℕ →₀ ℕ) → X} :
    AssumptionA2 T u_init ↔
      ∃ hdom : ∀ α : ℕ →₀ ℕ, u_init α ∈ (T α).domain,
        ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ),
          InBanachHidaDist r p u_init ∧
            InBanachHidaDist r p
              (fun α ↦ (T α).generator ⟨u_init α, (T α).generator_domain.symm ▸ hdom α⟩) :=
  Iff.rfl

/-- Standing assumption `(A3)` (`main.tex:531-535`): the forcing `f` belongs to the inductive
union `C^1([0, T_end], X) ⊗ (FS)'`. -/
def AssumptionA3 (T_end : ℝ) (f : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  InGenProcessC1Union T_end f

omit [NormOneClass X] [CompleteSpace X] in
theorem assumptionA3_def (T_end : ℝ) (f : (ℕ →₀ ℕ) → ℝ → X) :
    AssumptionA3 T_end f = InGenProcessC1Union T_end f :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem assumptionA3_iff {T_end : ℝ} {f : (ℕ →₀ ℕ) → ℝ → X} :
    AssumptionA3 T_end f ↔ InGenProcessC1Union T_end f :=
  Iff.rfl

/-- Classical `C^1([0, T_end], X)` solution predicate for the nonlinear zero-mode Cauchy problem
`u₀'(t) = A_0 u₀(t) + Φ(u₀(t)) + f_0(t)`, `u₀(0) = x₀` (`\eqref{nelinearna det}`). -/
def IsZeroModeClassicalSol (T₀ : StronglyContinuousSemigroup X) (a : ℕ → X)
    (f₀ : ℝ → X) (T_end : ℝ) (x₀ : X) (u₀ : ℝ → X) : Prop :=
  u₀ 0 = x₀ ∧
    (∃ u₀' : ℝ → X, ContinuousOn u₀' (Set.Icc 0 T_end) ∧
      ∀ t ∈ Set.Icc 0 T_end, HasDerivWithinAt u₀ (u₀' t) (Set.Icc 0 T_end) t) ∧
    ∀ t ∈ Set.Ioc 0 T_end, ∃ hut : u₀ t ∈ T₀.generator.domain,
      HasDerivWithinAt u₀ (T₀.generator ⟨u₀ t, hut⟩ + entireEval a (u₀ t) + f₀ t)
        (Set.Ioc 0 T_end) t

omit [NormOneClass X] [CompleteSpace X] in
theorem isZeroModeClassicalSol_def (T₀ : StronglyContinuousSemigroup X) (a : ℕ → X)
    (f₀ : ℝ → X) (T_end : ℝ) (x₀ : X) (u₀ : ℝ → X) :
    IsZeroModeClassicalSol T₀ a f₀ T_end x₀ u₀ =
      (u₀ 0 = x₀ ∧
        (∃ u₀' : ℝ → X, ContinuousOn u₀' (Set.Icc 0 T_end) ∧
          ∀ t ∈ Set.Icc 0 T_end, HasDerivWithinAt u₀ (u₀' t) (Set.Icc 0 T_end) t) ∧
        ∀ t ∈ Set.Ioc 0 T_end, ∃ hut : u₀ t ∈ T₀.generator.domain,
          HasDerivWithinAt u₀ (T₀.generator ⟨u₀ t, hut⟩ + entireEval a (u₀ t) + f₀ t)
            (Set.Ioc 0 T_end) t) :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem isZeroModeClassicalSol_iff {T₀ : StronglyContinuousSemigroup X} {a : ℕ → X}
    {f₀ : ℝ → X} {T_end : ℝ} {x₀ : X} {u₀ : ℝ → X} :
    IsZeroModeClassicalSol T₀ a f₀ T_end x₀ u₀ ↔
      u₀ 0 = x₀ ∧
        (∃ u₀' : ℝ → X, ContinuousOn u₀' (Set.Icc 0 T_end) ∧
          ∀ t ∈ Set.Icc 0 T_end, HasDerivWithinAt u₀ (u₀' t) (Set.Icc 0 T_end) t) ∧
        ∀ t ∈ Set.Ioc 0 T_end, ∃ hut : u₀ t ∈ T₀.generator.domain,
          HasDerivWithinAt u₀ (T₀.generator ⟨u₀ t, hut⟩ + entireEval a (u₀ t) + f₀ t)
            (Set.Ioc 0 T_end) t :=
  Iff.rfl

omit [NormOneClass X] [CompleteSpace X] in
/-- Continuity on `[0, T_end]` of a zero-mode classical solution `u₀`. -/
theorem IsZeroModeClassicalSol.continuousOn {T₀ : StronglyContinuousSemigroup X} {a : ℕ → X}
    {f₀ : ℝ → X} {T_end : ℝ} {x₀ : X} {u₀ : ℝ → X}
    (hu₀ : IsZeroModeClassicalSol T₀ a f₀ T_end x₀ u₀) :
    ContinuousOn u₀ (Set.Icc 0 T_end) := by
  rcases hu₀ with ⟨_, ⟨u₀', _, hderiv⟩, _⟩
  exact fun t ht ↦ (hderiv t ht).continuousWithinAt

omit [NormOneClass X] [CompleteSpace X] in
/-- Extraction of a continuous derivative `u₀'` on `[0, T_end]` from `IsZeroModeClassicalSol`. -/
theorem IsZeroModeClassicalSol.exists_c1Deriv {T₀ : StronglyContinuousSemigroup X} {a : ℕ → X}
    {f₀ : ℝ → X} {T_end : ℝ} {x₀ : X} {u₀ : ℝ → X}
    (hu₀ : IsZeroModeClassicalSol T₀ a f₀ T_end x₀ u₀) :
    ∃ u₀' : ℝ → X, ContinuousOn u₀' (Set.Icc 0 T_end) ∧
      ∀ t ∈ Set.Icc 0 T_end, HasDerivWithinAt u₀ (u₀' t) (Set.Icc 0 T_end) t :=
  hu₀.2.1

/-- Standing assumption `(A4)` (`main.tex:537-541`): the nonlinear zero-mode problem
`\eqref{nelinearna det}` admits a unique classical solution `u₀ ∈ C^1([0, T_end], X)` on
`[0, T_end]`. -/
def AssumptionA4 (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ) (u_init : (ℕ →₀ ℕ) → X) : Prop :=
  ∃ u₀ : ℝ → X, IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀ ∧
    ∀ v₀ : ℝ → X, IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) v₀ →
      Set.EqOn v₀ u₀ (Set.Icc 0 T_end)

omit [NormOneClass X] [CompleteSpace X] in
theorem assumptionA4_def (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ) (u_init : (ℕ →₀ ℕ) → X) :
    AssumptionA4 T a f T_end u_init =
      (∃ u₀ : ℝ → X, IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀ ∧
        ∀ v₀ : ℝ → X, IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) v₀ →
          Set.EqOn v₀ u₀ (Set.Icc 0 T_end)) :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem assumptionA4_iff {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} {a : ℕ → X}
    {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ} {u_init : (ℕ →₀ ℕ) → X} :
    AssumptionA4 T a f T_end u_init ↔
      ∃ u₀ : ℝ → X, IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀ ∧
        ∀ v₀ : ℝ → X, IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) v₀ →
          Set.EqOn v₀ u₀ (Set.Icc 0 T_end) :=
  Iff.rfl

end StandingAssumptions

/-! ### 2. Propagator perturbation `B_{α,Φ}(t)` and evolution system `S_{α,Φ}(t, s)` -/

section PropagatorPerturbation

variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

/-- Bounded time-dependent multiplication perturbation `x ↦ Φ'(u₀(t)) * x` (`main.tex:484`,
`554-560`). -/
def pertMulOp (a : ℕ → X) (u₀ : ℝ → X) (t : ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u₀ t))

omit [NormOneClass X] [CompleteSpace X] in
theorem pertMulOp_def (a : ℕ → X) (u₀ : ℝ → X) :
    pertMulOp a u₀ = fun t ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u₀ t)) :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem pertMulOp_apply (a : ℕ → X) (u₀ : ℝ → X) (t : ℝ) (x : X) :
    pertMulOp a u₀ t x = entireDeriv a 1 (u₀ t) * x :=
  (rfl)

/-- Perturbed evolution operator `S_{α,Φ}(t, s)` associated with `T α` and `pertMulOp a u₀`
(`main.tex:562-566`). -/
def propagatorEvolOp (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u₀ : ℝ → X) (T_end : ℝ) (α : ℕ →₀ ℕ) : ℝ → ℝ → X →L[ℝ] X :=
  pertEvolOp (T α) (pertMulOp a u₀) T_end

omit [NormOneClass X] in
theorem propagatorEvolOp_def (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u₀ : ℝ → X) (T_end : ℝ) (α : ℕ →₀ ℕ) :
    propagatorEvolOp T a u₀ T_end α = pertEvolOp (T α) (pertMulOp a u₀) T_end :=
  (rfl)

omit [NormOneClass X] in
@[simp]
theorem propagatorEvolOp_apply (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u₀ : ℝ → X) (T_end : ℝ) (α : ℕ →₀ ℕ) (t s : ℝ) :
    propagatorEvolOp T a u₀ T_end α t s = pertEvolOp (T α) (pertMulOp a u₀) T_end t s :=
  (rfl)

omit [CompleteSpace X] in
/-- Uniform operator-norm bound `‖Φ'(u₀(t)) Id‖ ≤ φ'(M_Φ)` (`main.tex:551-560`), where
`M_Φ = sup_{t ∈ [0, T_end]} ‖u₀ t‖`. -/
theorem norm_pertMulOp_le {a : ℕ → X} (ha : IsEntireCoeffSeq a) {u₀ : ℝ → X} {T_end : ℝ}
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 T_end)) {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    ‖pertMulOp a u₀ t‖ ≤ majorantDeriv a 1 (supNormOn T_end u₀) := by
  have hnonneg : 0 ≤ majorantDeriv a 1 (supNormOn T_end u₀) :=
    majorantDeriv_nonneg a 1 (supNormOn_nonneg T_end u₀)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun x ↦ ?_
  rw [pertMulOp_apply]
  have h1 : ‖entireDeriv a 1 (u₀ t)‖ ≤ majorantDeriv a 1 (supNormOn T_end u₀) :=
    (norm_entireDeriv_le_majorantDeriv ha 1 (u₀ t)).trans
      (majorantDeriv_mono ha 1 (norm_nonneg _) (norm_le_supNormOn_of_continuousOn hu₀ ht))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))

/-- Continuous differentiability of `pertMulOp a u₀` on `[0, T_end]` when `u₀` is a zero-mode
classical solution (`main.tex:560`). -/
theorem c1On_pertMulOp {T₀ : StronglyContinuousSemigroup X} {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) {f₀ : ℝ → X} {T_end : ℝ} {x₀ : X} {u₀ : ℝ → X}
    (hu₀ : IsZeroModeClassicalSol T₀ a f₀ T_end x₀ u₀) :
    ContinuousOn (pertMulOp a u₀) (Set.Icc 0 T_end) ∧
      ∃ B' : ℝ → X →L[ℝ] X, ContinuousOn B' (Set.Icc 0 T_end) ∧
        ∀ t ∈ Set.Icc 0 T_end, HasDerivWithinAt (pertMulOp a u₀) (B' t) (Set.Icc 0 T_end) t := by
  obtain ⟨u₀', hu₀'_cont, hu₀'_deriv⟩ := hu₀.exists_c1Deriv
  have hc1 := c1On_mul_entireDeriv_comp ha hu₀.continuousOn hu₀'_cont hu₀'_deriv
  exact ⟨hc1.1, _, hc1.2.1, hc1.2.2⟩

/-- Exponential growth bound `\eqref{ocena S_alpha}` (`main.tex:563-565`) for the propagator
evolution operator `propagatorEvolOp`:
`‖S_{α,Φ}(t, s)‖ ≤ m * exp ((w + m * φ'(M_Φ)) * (t - s))`. -/
theorem norm_propagatorEvolOp_le {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {w m : ℝ} (hgrowth : ∀ α : ℕ →₀ ℕ, (T α).HasGrowthBound w m)
    {a : ℕ → X} (ha : IsEntireCoeffSeq a) {u₀ : ℝ → X} {T_end : ℝ}
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 T_end)) (α : ℕ →₀ ℕ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T_end) :
    ‖propagatorEvolOp T a u₀ T_end α t s‖ ≤
      m * Real.exp ((w + m * majorantDeriv a 1 (supNormOn T_end u₀)) * (t - s)) := by
  rw [propagatorEvolOp_apply]
  have hB : ContinuousOn (pertMulOp a u₀) (Set.Icc 0 T_end) :=
    (ContinuousLinearMap.mul ℝ X).continuous.comp_continuousOn
      ((continuous_entireDeriv ha 1).comp_continuousOn hu₀)
  exact norm_pertEvolOp_le (T α) (hgrowth α) hB
    (fun r hr ↦ norm_pertMulOp_le ha hu₀ hr) (majorantDeriv_nonneg a 1 (supNormOn_nonneg T_end u₀))
    hs hst ht

end PropagatorPerturbation

/-! ### 3. Recursive propagator solution `propagatorCoeff` -/

section PropagatorRecursion

variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

private lemma mem_orderedDecomp_miLen_lt {α : ℕ →₀ ℕ} {k : ℕ} (hk : 2 ≤ k)
    {δ : Fin k → ℕ →₀ ℕ} (hδ : δ ∈ orderedDecomp α k) (i : Fin k) :
    miLen (δ i) < miLen α := by
  rw [mem_orderedDecomp] at hδ
  have hlen : miLen (δ i) + miLen (∑ j ∈ Finset.univ.erase i, δ j) = miLen α := by
    rw [← miLen_add, Finset.add_sum_erase _ _ (Finset.mem_univ i), hδ.1]
  have hne : (Finset.univ.erase i : Finset (Fin k)).Nonempty := by
    have hcard : 1 ≤ (Finset.univ.erase i : Finset (Fin k)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨j, hj⟩ := hne
  have hj_pos : 0 < miLen (δ j) := miLen_pos_iff.mpr (hδ.2 j)
  have hsum_pos : 0 < ∑ j' ∈ Finset.univ.erase i, miLen (δ j') :=
    lt_of_lt_of_le hj_pos
      (Finset.single_le_sum (f := fun j' : Fin k ↦ miLen (δ j')) (fun _ _ ↦ Nat.zero_le _) hj)
  rw [miLen_sum] at hlen
  omega

omit [NormOneClass X] [CompleteSpace X] in
private lemma wickRemainder_congr_lt {a : ℕ → X} {u v : (ℕ →₀ ℕ) → X} {α : ℕ →₀ ℕ}
    (huv : ∀ β : ℕ →₀ ℕ, miLen β < miLen α → u β = v β) :
    wickRemainder a u α = wickRemainder a v α := by
  rw [wickRemainder_apply, wickRemainder_apply]
  by_cases hα : α = 0
  · subst hα; simp
  · have hu0 : u 0 = v 0 := huv 0 (by simpa using miLen_pos_iff.mpr hα)
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hu0]
    congr 1
    refine Finset.sum_congr rfl fun δ hδ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    exact huv (δ i) (mem_orderedDecomp_miLen_lt hk.1 hδ i)

/-- Recursive chaos-coefficient solution `u_α(t)` defined by well-founded induction on `|α|`
(`main.tex:487-501`, `568-577`): `u_0` for `α = 0`, and variation of constants `\eqref{sol nehom}`
for `α ≠ 0`. -/
def propagatorCoeff (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ) (u₀ : ℝ → X) :
    (ℕ →₀ ℕ) → ℝ → X :=
  WellFounded.fix (InvImage.wf miLen Nat.lt_wfRel.wf) fun α rec ↦
    if _ : α = 0 then u₀
    else
      pertVariationOfConstants (propagatorEvolOp T a u₀ T_end α)
        (fun t ↦
          wickRemainder a (fun β ↦ if h : miLen β < miLen α then rec β h t else 0) α + f α t)
        0 (u_init α)

omit [NormOneClass X] in
/-- Zero-mode evaluation `propagatorCoeff ... 0 = u₀`. -/
@[simp]
theorem propagatorCoeff_zero (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ) (u₀ : ℝ → X) :
    propagatorCoeff T a u_init f T_end u₀ 0 = u₀ := by
  rw [propagatorCoeff, WellFounded.fix_eq]
  simp

omit [NormOneClass X] in
/-- Recursive variation-of-constants equation `\eqref{sol nehom}` for `α ≠ 0`. -/
theorem propagatorCoeff_ne_zero (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ) (u₀ : ℝ → X)
    {α : ℕ →₀ ℕ} (hα : α ≠ 0) :
    propagatorCoeff T a u_init f T_end u₀ α =
      pertVariationOfConstants (propagatorEvolOp T a u₀ T_end α)
        (fun t ↦ wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β t) α + f α t)
        0 (u_init α) := by
  conv_lhs => rw [propagatorCoeff, WellFounded.fix_eq]
  simp only [hα, ↓reduceDIte]
  congr 1
  ext t
  congr 1
  refine wickRemainder_congr_lt fun β hβ ↦ ?_
  rw [dite_eq_left hβ]
  rfl

end PropagatorRecursion

/-! ### 4. Solution hierarchy (Definition 2.1, `main.tex:505-507`) -/

section SolutionHierarchy

variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

/-- Coordinatewise classical solution to `\eqref{NLJ}` (Definition 2.1, `main.tex:505-507`). -/
def IsCoordClassicalSol (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  InGenProcessC0Union T_end u ∧
    IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) (u 0) ∧
    ∀ α : ℕ →₀ ℕ, α ≠ 0 →
      IsPerturbedClassicalSolution (T α).generator (pertMulOp a (u 0))
        (fun t ↦ wickRemainder a (fun β ↦ u β t) α + f α t) 0 T_end (u_init α) (u α)

omit [NormOneClass X] [CompleteSpace X] in
theorem isCoordClassicalSol_def (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) :
    IsCoordClassicalSol T a u_init f T_end u =
      (InGenProcessC0Union T_end u ∧
        IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) (u 0) ∧
        ∀ α : ℕ →₀ ℕ, α ≠ 0 →
          IsPerturbedClassicalSolution (T α).generator (pertMulOp a (u 0))
            (fun t ↦ wickRemainder a (fun β ↦ u β t) α + f α t) 0 T_end (u_init α) (u α)) :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem isCoordClassicalSol_iff {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} {a : ℕ → X}
    {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} :
    IsCoordClassicalSol T a u_init f T_end u ↔
      InGenProcessC0Union T_end u ∧
        IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) (u 0) ∧
        ∀ α : ℕ →₀ ℕ, α ≠ 0 →
          IsPerturbedClassicalSolution (T α).generator (pertMulOp a (u 0))
            (fun t ↦ wickRemainder a (fun β ↦ u β t) α + f α t) 0 T_end (u_init α) (u α) :=
  Iff.rfl

/-- Almost classical solution to `\eqref{NLJ}` (Definition 2.1, `main.tex:506`). -/
def IsAlmostClassicalSol (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  IsCoordClassicalSol T a u_init f T_end u

omit [NormOneClass X] [CompleteSpace X] in
theorem isAlmostClassicalSol_def (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) :
    IsAlmostClassicalSol T a u_init f T_end u = IsCoordClassicalSol T a u_init f T_end u :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem isAlmostClassicalSol_iff {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} {a : ℕ → X}
    {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} :
    IsAlmostClassicalSol T a u_init f T_end u ↔ IsCoordClassicalSol T a u_init f T_end u :=
  Iff.rfl

/-- Classical solution to `\eqref{NLJ}` (Definition 2.1, `main.tex:506-507`), requiring
`u ∈ C^1([0, T_end], X) ⊗ (FS)'`. -/
def IsClassicalSol (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  IsAlmostClassicalSol T a u_init f T_end u ∧
    ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ), InGenProcessC1 T_end r p u

omit [NormOneClass X] [CompleteSpace X] in
theorem isClassicalSol_def (T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X) (a : ℕ → X)
    (u_init : (ℕ →₀ ℕ) → X) (f : (ℕ →₀ ℕ) → ℝ → X) (T_end : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) :
    IsClassicalSol T a u_init f T_end u =
      (IsAlmostClassicalSol T a u_init f T_end u ∧
        ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ), InGenProcessC1 T_end r p u) :=
  (rfl)

omit [NormOneClass X] [CompleteSpace X] in
@[simp]
theorem isClassicalSol_iff {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} {a : ℕ → X}
    {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} :
    IsClassicalSol T a u_init f T_end u ↔
      IsAlmostClassicalSol T a u_init f T_end u ∧
        ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ), InGenProcessC1 T_end r p u :=
  Iff.rfl

omit [NormOneClass X] in
/-- Any `IsAlmostClassicalSol` defines a strongly continuous curve
`[0, T_end] → BanachHidaDist X` (`main.tex:506`). -/
theorem IsAlmostClassicalSol.continuousOn_banachHidaDist
    {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X} {a : ℕ → X}
    {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X} {T_end : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} (hu : IsAlmostClassicalSol T a u_init f T_end u) :
    ∃ (r : ℝ) (hr : 2 ≤ r) (p : ℝ) (hp : 0 ≤ p) (hc : InGenProcessC0 T_end r p u),
      ContinuousOn
        (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 T_end then
          banachHidaDistOfCoeff (fun α ↦ u α t) hr hp (hc.inBanachHidaDist hr ht) else 0)
        (Set.Icc 0 T_end) := by
  obtain ⟨r, hr, p, hp, hc⟩ := inGenProcessC0Union_iff.mp (isAlmostClassicalSol_iff.mp hu).1
  exact ⟨r, hr, p, hp, hc, continuousOn_genProcess_of_inGenProcessC0 hr hp hc⟩

end SolutionHierarchy

/-! ### 5. Lemma 2.1 (`\label{Lema}`, `main.tex:546-547`) and Lemma 2.2 -/

section Lemma21And22

variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

omit [NormOneClass X] [CompleteSpace X] in
private lemma c1On_finsetProd {ι : Type*} (s : Finset ι) {g g' : ι → ℝ → X} {K : Set ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) K) (hg' : ∀ i ∈ s, ContinuousOn (g' i) K)
    (hderiv : ∀ i ∈ s, ∀ t ∈ K, HasDerivWithinAt (g i) (g' i t) K t) :
    ContinuousOn (fun t ↦ ∏ i ∈ s, g i t) K ∧
      ∃ P' : ℝ → X, ContinuousOn P' K ∧
        ∀ t ∈ K, HasDerivWithinAt (fun τ ↦ ∏ i ∈ s, g i τ) (P' t) K t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨continuousOn_const, fun _ ↦ 0, continuousOn_const, fun t _ ↦ ?_⟩
    simpa using hasDerivWithinAt_const t K (1 : X)
  | insert i s hi ih =>
    have hgi : ContinuousOn (g i) K := hg i (Finset.mem_insert_self i s)
    have hgi' : ContinuousOn (g' i) K := hg' i (Finset.mem_insert_self i s)
    have hdi : ∀ t ∈ K, HasDerivWithinAt (g i) (g' i t) K t :=
      hderiv i (Finset.mem_insert_self i s)
    obtain ⟨hs_cont, P', hP'_cont, hP'_deriv⟩ :=
      ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
         (fun j hj ↦ hg' j (Finset.mem_insert_of_mem hj))
         (fun j hj ↦ hderiv j (Finset.mem_insert_of_mem hj))
    refine ⟨?_, fun t ↦ g' i t * (∏ j ∈ s, g j t) + g i t * P' t, ?_, fun t ht ↦ ?_⟩
    · simp_rw [Finset.prod_insert hi]
      exact hgi.mul hs_cont
    · exact (hgi'.mul hs_cont).add (hgi.mul hP'_cont)
    · simp_rw [Finset.prod_insert hi]
      exact (hdi t ht).mul (hP'_deriv t ht)

omit [NormOneClass X] [CompleteSpace X] in
private lemma c1On_finsetSum {ι : Type*} (s : Finset ι) {g g' : ι → ℝ → X} {K : Set ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) K) (hg' : ∀ i ∈ s, ContinuousOn (g' i) K)
    (hderiv : ∀ i ∈ s, ∀ t ∈ K, HasDerivWithinAt (g i) (g' i t) K t) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, g i t) K ∧
      ∃ S' : ℝ → X, ContinuousOn S' K ∧
        ∀ t ∈ K, HasDerivWithinAt (fun τ ↦ ∑ i ∈ s, g i τ) (S' t) K t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨continuousOn_const, fun _ ↦ 0, continuousOn_const, fun t _ ↦ ?_⟩
    simpa using hasDerivWithinAt_const t K (0 : X)
  | insert i s hi ih =>
    have hgi : ContinuousOn (g i) K := hg i (Finset.mem_insert_self i s)
    have hgi' : ContinuousOn (g' i) K := hg' i (Finset.mem_insert_self i s)
    have hdi : ∀ t ∈ K, HasDerivWithinAt (g i) (g' i t) K t :=
      hderiv i (Finset.mem_insert_self i s)
    obtain ⟨hs_cont, S', hS'_cont, hS'_deriv⟩ :=
      ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
         (fun j hj ↦ hg' j (Finset.mem_insert_of_mem hj))
         (fun j hj ↦ hderiv j (Finset.mem_insert_of_mem hj))
    refine ⟨?_, fun t ↦ g' i t + S' t, hgi'.add hS'_cont, fun t ht ↦ ?_⟩
    · simp_rw [Finset.sum_insert hi]
      exact hgi.add hs_cont
    · simp_rw [Finset.sum_insert hi]
      exact (hdi t ht).add (hS'_deriv t ht)

/-- Continuous differentiability of the Wick remainder `t ↦ wickRemainder a (fun β ↦ u β t) α`
on `[0, T_end]` when `u β ∈ C^1([0, T_end], X)` for all `β` with `|β| < |α|`
(`main.tex:572-573`). -/
theorem c1On_wickRemainder {a : ℕ → X} (ha : IsEntireCoeffSeq a) {u : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} {α : ℕ →₀ ℕ}
    (hu : ∀ β : ℕ →₀ ℕ, miLen β < miLen α →
      ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc 0 T_end) ∧
        ∀ t ∈ Set.Icc 0 T_end, HasDerivWithinAt (u β) (u' t) (Set.Icc 0 T_end) t) :
    ContinuousOn (fun t ↦ wickRemainder a (fun β ↦ u β t) α) (Set.Icc 0 T_end) ∧
      ∃ r' : ℝ → X, ContinuousOn r' (Set.Icc 0 T_end) ∧
        ∀ t ∈ Set.Icc 0 T_end,
          HasDerivWithinAt (fun τ ↦ wickRemainder a (fun β ↦ u β τ) α) (r' t)
            (Set.Icc 0 T_end) t := by
  by_cases hα : α = 0
  · subst hα
    have hzero : (fun t ↦ wickRemainder a (fun β ↦ u β t) 0) = fun _ ↦ 0 := by
      ext t; simp [wickRemainder_apply]
    rw [hzero]
    exact ⟨continuousOn_const, fun _ ↦ 0, continuousOn_const,
      fun t _ ↦ hasDerivWithinAt_const t (Set.Icc 0 T_end) (0 : X)⟩
  · have hu0_c1 := hu 0 (by simpa using miLen_pos_iff.mpr hα)
    obtain ⟨u₀', hu₀'_cont, hu₀'_deriv⟩ := hu0_c1
    have hu₀_cont : ContinuousOn (u 0) (Set.Icc 0 T_end) :=
      fun t ht ↦ (hu₀'_deriv t ht).continuousWithinAt
    choose u' hu'_cont hu'_deriv using hu
    have hk_c1 : ∀ k ∈ Finset.Icc 2 (miLen α),
        ContinuousOn (fun t ↦ entireEval (divFactDerivCoeff a k) (u 0 t) *
          ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) t) (Set.Icc 0 T_end) ∧
        ∃ gk' : ℝ → X, ContinuousOn gk' (Set.Icc 0 T_end) ∧
          ∀ t ∈ Set.Icc 0 T_end,
            HasDerivWithinAt (fun τ ↦ entireEval (divFactDerivCoeff a k) (u 0 τ) *
              ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) τ) (gk' t) (Set.Icc 0 T_end) t := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hphi := c1On_entireEval_comp (ha.divFactDerivCoeff k) hu₀_cont hu₀'_cont hu₀'_deriv
      have hprod : ∀ δ ∈ orderedDecomp α k,
          ContinuousOn (fun t ↦ ∏ i : Fin k, u (δ i) t) (Set.Icc 0 T_end) ∧
          ∃ Pδ' : ℝ → X, ContinuousOn Pδ' (Set.Icc 0 T_end) ∧
            ∀ t ∈ Set.Icc 0 T_end,
              HasDerivWithinAt (fun τ ↦ ∏ i : Fin k, u (δ i) τ) (Pδ' t) (Set.Icc 0 T_end) t := by
        intro δ hδ
        refine c1On_finsetProd Finset.univ
          (g := fun i t ↦ u (δ i) t)
          (g' := fun i t ↦ u' (δ i) (mem_orderedDecomp_miLen_lt hk.1 hδ i) t)
          (fun i _ t ht ↦
            (hu'_deriv (δ i) (mem_orderedDecomp_miLen_lt hk.1 hδ i) t ht).continuousWithinAt)
          (fun i _ ↦ hu'_cont (δ i) (mem_orderedDecomp_miLen_lt hk.1 hδ i))
          (fun i _ t ht ↦ hu'_deriv (δ i) (mem_orderedDecomp_miLen_lt hk.1 hδ i) t ht)
      have hprod_cont : ∀ δ ∈ orderedDecomp α k,
          ContinuousOn (fun t ↦ ∏ i : Fin k, u (δ i) t) (Set.Icc 0 T_end) :=
        fun δ hδ ↦ (hprod δ hδ).1
      choose P' hP'_cont hP'_deriv using fun δ hδ ↦ (hprod δ hδ).2
      obtain ⟨hsum_cont, S', hS'_cont, hS'_deriv⟩ :=
        c1On_finsetSum (orderedDecomp α k)
          (g := fun δ t ↦ ∏ i : Fin k, u (δ i) t)
          (g' := fun δ t ↦ if hδ : δ ∈ orderedDecomp α k then P' δ hδ t else 0)
          hprod_cont
          (fun δ hδ ↦ (hP'_cont δ hδ).congr fun t _ ↦ by simp [hδ])
          (fun δ hδ t ht ↦ (hP'_deriv δ hδ t ht).congr_deriv (by simp [hδ]))
      refine ⟨hphi.1.mul hsum_cont, fun t ↦
          (u₀' t * entireDeriv (divFactDerivCoeff a k) 1 (u 0 t)) *
            (∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) t) +
          entireEval (divFactDerivCoeff a k) (u 0 t) * S' t,
        (hphi.2.1.mul hsum_cont).add (hphi.1.mul hS'_cont), fun t ht ↦ ?_⟩
      exact (hphi.2.2 t ht).mul (hS'_deriv t ht)
    have hk_cont : ∀ k ∈ Finset.Icc 2 (miLen α),
        ContinuousOn (fun t ↦ entireEval (divFactDerivCoeff a k) (u 0 t) *
          ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) t) (Set.Icc 0 T_end) :=
      fun k hk ↦ (hk_c1 k hk).1
    choose gk' hgk'_cont hgk'_deriv using fun k hk ↦ (hk_c1 k hk).2
    obtain ⟨hrem_cont, r', hr'_cont, hr'_deriv⟩ :=
      c1On_finsetSum (Finset.Icc 2 (miLen α))
        (g := fun k t ↦ entireEval (divFactDerivCoeff a k) (u 0 t) *
          ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) t)
        (g' := fun k t ↦ if hk : k ∈ Finset.Icc 2 (miLen α) then gk' k hk t else 0)
        hk_cont
        (fun k hk ↦ (hgk'_cont k hk).congr fun t _ ↦ by simp [hk])
        (fun k hk t ht ↦ (hgk'_deriv k hk t ht).congr_deriv (by simp [hk]))
    refine ⟨?_, r', hr'_cont, fun t ht ↦ ?_⟩
    · simpa only [wickRemainder_apply] using hrem_cont
    · simpa only [wickRemainder_apply] using hr'_deriv t ht

/-- **Lemma 2.1 (`\label{Lema}`, `C^1` classical existence, `main.tex:546-547`)**:
under `(A1)–(A4)`, for every `α ≠ 0`, `propagatorCoeff T a u_init f T_end u₀ α` is a
`C^1([0, T_end], X)` classical solution of `\eqref{sistem 3}`. -/
theorem lemma_2_1_c1ClassicalSol {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (_hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    {u₀ : ℝ → X} (hu₀ : IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀)
    (α : ℕ →₀ ℕ) (hα : α ≠ 0) :
    IsC1PerturbedClassicalSolution (T α).generator (pertMulOp a u₀)
      (fun t ↦
        wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β t) α + f α t)
      0 T_end (u_init α) (propagatorCoeff T a u_init f T_end u₀ α) := by
  obtain ⟨hdom, _⟩ := assumptionA2_iff.mp hA2
  obtain ⟨_, _, _, _, hf_c1⟩ := inGenProcessC1Union_iff.mp (assumptionA3_iff.mp hA3)
  obtain ⟨hf_deriv, _⟩ := inGenProcessC1_iff.mp hf_c1
  obtain ⟨hB_cont, B', hB'_cont, hB'_deriv⟩ := c1On_pertMulOp ha hu₀
  have hB_deriv : ∀ t ∈ Set.Icc 0 T_end,
      HasDerivWithinAt (pertMulOp a u₀) (B' t) (Set.Icc 0 T_end) t := hB'_deriv
  have hrec_c1 : ∀ γ : ℕ →₀ ℕ,
      ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc 0 T_end) ∧
        ∀ t ∈ Set.Icc 0 T_end,
          HasDerivWithinAt (propagatorCoeff T a u_init f T_end u₀ γ) (u' t)
            (Set.Icc 0 T_end) t := by
    intro γ
    induction γ using (InvImage.wf miLen Nat.lt_wfRel.wf).induction with
    | h γ ih =>
      by_cases hγ : γ = 0
      · subst hγ
        simpa [propagatorCoeff_zero] using hu₀.exists_c1Deriv
      · obtain ⟨_, r', hr'_cont, hr'_deriv⟩ := c1On_wickRemainder ha ih
        obtain ⟨fγ', hfγ'_cont, hfγ'_deriv⟩ := hf_deriv γ
        have hg'_cont : ContinuousOn (fun t ↦ r' t + fγ' t) (Set.Icc 0 T_end) :=
          hr'_cont.add hfγ'_cont
        have hg_deriv : ∀ t ∈ Set.Icc 0 T_end,
            HasDerivWithinAt
              (fun τ ↦ wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β τ) γ +
                f γ τ)
              (r' t + fγ' t) (Set.Icc 0 T_end) t :=
          fun t ht ↦ (hr'_deriv t ht).add (hfγ'_deriv t ht)
        obtain ⟨_, u', hu'_cont, hu'_deriv⟩ :=
          isC1PerturbedClassicalSolution_iff.mp <|
            isC1PerturbedClassicalSolution_pertVariationOfConstants (T γ) le_rfl hT hB_deriv
              hB'_cont hg_deriv hg'_cont (hdom γ)
        refine ⟨u', hu'_cont, fun t ht ↦ ?_⟩
        rw [propagatorCoeff_ne_zero T a u_init f T_end u₀ hγ, propagatorEvolOp_def]
        exact (hu'_deriv t ht).2.1
  obtain ⟨_, r', hr'_cont, hr'_deriv⟩ :=
    c1On_wickRemainder ha (fun β _ ↦ hrec_c1 β)
  obtain ⟨fα', hfα'_cont, hfα'_deriv⟩ := hf_deriv α
  rw [propagatorCoeff_ne_zero T a u_init f T_end u₀ hα, propagatorEvolOp_def]
  exact isC1PerturbedClassicalSolution_pertVariationOfConstants (T α) le_rfl hT hB_deriv
    hB'_cont (fun t ht ↦ (hr'_deriv t ht).add (hfα'_deriv t ht)) (hr'_cont.add hfα'_cont) (hdom α)

/-- **Lemma 2.1 (`\label{Lema}`, classical solution corollary, `main.tex:546-547`)**. -/
theorem lemma_2_1_classicalSol {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    {u₀ : ℝ → X} (hu₀ : IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀)
    (α : ℕ →₀ ℕ) (hα : α ≠ 0) :
    IsPerturbedClassicalSolution (T α).generator (pertMulOp a u₀)
      (fun t ↦ wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β t) α + f α t)
      0 T_end (u_init α) (propagatorCoeff T a u_init f T_end u₀ α) :=
  (lemma_2_1_c1ClassicalSol hT ha hA1 hA2 hA3 hu₀ α hα).isPerturbedClassicalSolution

/-- **Lemma 2.1 (`\label{Lema}`, uniqueness, `main.tex:546-547`)**: any family `v` with `v 0 = u₀`
solving `\eqref{sistem 3}` for every `α ≠ 0` agrees with `propagatorCoeff` on `[0, T_end]`. -/
theorem lemma_2_1_unique {T : (ℕ →₀ ℕ) → StronglyContinuousSemigroup X}
    {a : ℕ → X} {u_init : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ → X}
    {T_end : ℝ} (hT : 0 ≤ T_end) (ha : IsEntireCoeffSeq a)
    (hA1 : AssumptionA1 T) (hA2 : AssumptionA2 T u_init) (hA3 : AssumptionA3 T_end f)
    {u₀ : ℝ → X} (hu₀ : IsZeroModeClassicalSol (T 0) a (f 0) T_end (u_init 0) u₀)
    {v : (ℕ →₀ ℕ) → ℝ → X} (hv0 : v 0 = u₀)
    (hv : ∀ α : ℕ →₀ ℕ, α ≠ 0 →
      IsPerturbedClassicalSolution (T α).generator (pertMulOp a u₀)
        (fun t ↦ wickRemainder a (fun β ↦ v β t) α + f α t) 0 T_end (u_init α) (v α)) :
    ∀ α : ℕ →₀ ℕ, Set.EqOn (v α) (propagatorCoeff T a u_init f T_end u₀ α) (Set.Icc 0 T_end) := by
  have hB : ContinuousOn (pertMulOp a u₀) (Set.Icc 0 T_end) := (c1On_pertMulOp ha hu₀).1
  intro α
  induction α using (InvImage.wf miLen Nat.lt_wfRel.wf).induction with
  | h α ih =>
    by_cases hα : α = 0
    · subst hα
      intro t _
      rw [hv0, propagatorCoeff_zero]
    · have hsol_p := lemma_2_1_classicalSol hT ha hA1 hA2 hA3 hu₀ α hα
      have hrem_eq : ∀ t ∈ Set.Icc 0 T_end,
          wickRemainder a (fun β ↦ v β t) α + f α t =
            wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β t) α + f α t := by
        intro t ht
        congr 1
        exact wickRemainder_congr_lt fun β hβ ↦ ih β hβ ht
      have hv_same : IsPerturbedClassicalSolution (T α).generator (pertMulOp a u₀)
          (fun t ↦ wickRemainder a (fun β ↦ propagatorCoeff T a u_init f T_end u₀ β t) α + f α t)
          0 T_end (u_init α) (v α) := by
        obtain ⟨hvc, hv_start, v', hv'c, hvd⟩ := isPerturbedClassicalSolution_iff.mp (hv α hα)
        refine isPerturbedClassicalSolution_iff.mpr ⟨hvc, hv_start, v', hv'c, fun t ht ↦ ?_⟩
        obtain ⟨hvt, hdt, heq⟩ := hvd t ht
        exact ⟨hvt, hdt, heq.trans (by rw [hrem_eq t (Set.Ioc_subset_Icc_self ht)])⟩
      exact isPerturbedClassicalSolution_unique (T α) le_rfl hT hB hv_same hsol_p

/-- **Lemma 2.2 (`\label{N(alfa, k)2}`, `main.tex:581-585`, ordered decompositions)**:
`N(α, k) ≤ 2 ^ (k * |α|)` for `α ≠ 0` and `1 ≤ k ≤ |α|`. -/
theorem lemma_2_2_card_orderedDecomp_le {α : ℕ →₀ ℕ} (hα : α ≠ 0) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ miLen α) :
    (orderedDecomp α k).card ≤ 2 ^ (k * miLen α) :=
  orderedDecomp_card_le hα hk₁ hk₂

/-- **Lemma 2.2 (`\label{N(alfa, k)2}`, `main.tex:581-585`, nested chains)**:
the number of strictly intermediate nested chains `(0 < γ_{k-1} < ... < γ₁ < α)` is bounded by
`2 ^ (k * |α|)` for `α ≠ 0` and `1 ≤ k ≤ |α|`. -/
theorem lemma_2_2_card_nestedChains_le {α : ℕ →₀ ℕ} (hα : α ≠ 0) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ miLen α) :
    (nestedChains α k).card ≤ 2 ^ (k * miLen α) :=
  nestedChains_card_le hα hk₁ hk₂

end Lemma21And22

end Papers.arxiv_2303_07348
