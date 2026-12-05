module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09844.Defs
public import Papers.arxiv_2310_09844.TrainingProblems
public import Papers.arxiv_2310_09844.RiskMeasures

/-!
# Solution Recovery and Superquantile Reformulation `(TP-super)`

This module formalizes Section 2 solution recovery and the superquantile reformulation for
*Risk-Adaptive Local Decision Rules* (`arXiv:2310.09844`, Royset and Lejeune,
`RoysetLejeune_decisionrules_revision2a.tex`, submitted 2023-10-15): recovery between minimizers of
the actual problems $\mathrm{(AP)}(\xi(\omega))$ and the training problem $\mathrm{(TP)}$ under
worst-case constraint risks, and the equivalence of $\mathrm{(TP)}$ over affine rules under
superquantile (`finCVaR`) risk measures with the Rockafellar–Uryasev formulation
$\mathrm{(TP\text{-}super)}$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09844.prop_recovery_a`, `Papers.arxiv_2310_09844.prop_recovery_b`:
  Proposition `prop:recovery` parts (a) and (b) (`RoysetLejeune_decisionrules_revision2a.tex`,
  lines 185–200 and 1110–1134).
- `Papers.arxiv_2310_09844.finCVaR_le_rockafellarUryasevObj`: Rockafellar–Uryasev upper
  bound on discrete superquantile risk (`finCVaR`).
- `Papers.arxiv_2310_09844.tpSuper_to_tp`, `Papers.arxiv_2310_09844.tp_to_tpSuper`,
  `Papers.arxiv_2310_09844.exists_tpSuper_feasible_and_obj_le_iff`,
  `Papers.arxiv_2310_09844.tpSuper_minimizer_to_tp`,
  `Papers.arxiv_2310_09844.tp_minimizer_to_tpSuper`: equivalence between $\mathrm{(TP)}$
  over affine rules with superquantile risk measures and $\mathrm{(TP\text{-}super)}$
  (`RoysetLejeune_decisionrules_revision2a.tex`, lines 216–225).
- `Papers.arxiv_2310_09844.exists_nonvacuous_recovery_and_tpSuper`: concrete joint
  non-vacuity witness on `Fin 2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set

namespace Papers.arxiv_2310_09844

/-! ### Solution recovery (`prop:recovery`) -/

section Recovery

private lemma isActualFeasible_of_isTpFeasible_worstCase {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {r n m q : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))}
    {Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m))}
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} {δ : EReal}
    {F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)}
    (hfeas : IsTpFeasible C ψ (fun _ η ↦ (worstCaseRisk η : EReal)) Fset Gset ξ ε δ F G)
    (ω : Ω) :
    IsActualFeasible C ψ (ξ ω) (F (ξ ω)) (heaviside (G (ξ ω))) := by
  rw [isTpFeasible_iff] at hfeas
  obtain ⟨_, _, hR, hC, _⟩ := hfeas
  rw [isActualFeasible_iff]
  refine ⟨hC ω, fun k ↦ ?_⟩
  have hk : (worstCaseRisk (fun ω' ↦ ψ k (ξ ω', F (ξ ω'), heaviside (G (ξ ω')))) : EReal) ≤
      ((0 : ℝ) : EReal) := by
    simpa only [EReal.coe_zero] using hR k
  rw [EReal.coe_le_coe_iff, worstCaseRisk_le_iff] at hk
  exact hk ω

private lemma isTpFeasible_worstCase_of_actual {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {r n m q : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))}
    {Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m))}
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} {δ : EReal}
    {F : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)}
    (hFG : F ∈ Fset ∧ G ∈ Gset)
    (hmargin : ∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δ)
    (hact : ∀ ω : Ω, IsActualFeasible C ψ (ξ ω) (F (ξ ω)) (heaviside (G (ξ ω)))) :
    IsTpFeasible C ψ (fun _ η ↦ (worstCaseRisk η : EReal)) Fset Gset ξ ε δ F G := by
  rw [isTpFeasible_iff]
  refine ⟨hFG.1, hFG.2, fun k ↦ ?_, fun ω ↦ ?_, hmargin⟩
  · have hk : ∀ ω : Ω, ψ k (ξ ω, F (ξ ω), heaviside (G (ξ ω))) ≤ 0 := fun ω ↦ by
      have hω := hact ω
      rw [isActualFeasible_iff] at hω
      exact hω.2 k
    have hwc : worstCaseRisk (fun ω ↦ ψ k (ξ ω, F (ξ ω), heaviside (G (ξ ω)))) ≤ 0 :=
      worstCaseRisk_le_iff.mpr hk
    simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hwc
  · have hω := hact ω
    rw [isActualFeasible_iff] at hω
    exact hω.1

/-- **Solution recovery, part (a)** (`prop:recovery`, lines 185–193): if each constraint risk
measure is the worst-case risk and `(Fbar, Gbar) ∈ Fset × Gset` satisfies `Gbar (ξ ω) ∈ D_ε(δ)`
and prescribes an exact minimizer of `(AP)(ξ ω)` for every `ω`, then for any monotone objective
risk measure `R₀`, `(Fbar, Gbar)` is a minimizer of `(TP)`. -/
theorem prop_recovery_a {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r n m q : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (R₀ : (Ω → ℝ) → EReal) (hR₀ : Monotone R₀)
    (Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)))
    (Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε : ℝ) (δ : EReal)
    (Fbar : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (Gbar : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m))
    (hFG : Fbar ∈ Fset ∧ Gbar ∈ Gset)
    (hrec : ∀ ω : Ω, Gbar (ξ ω) ∈ marginSet m ε δ ∧
      IsActualTauMinimizer C ψ₀ ψ (ξ ω) 0 (Fbar (ξ ω)) (heaviside (Gbar (ξ ω)))) :
    IsTpMinimizer C ψ₀ ψ R₀ (fun _ η ↦ (worstCaseRisk η : EReal)) Fset Gset ξ ε δ Fbar Gbar := by
  rw [isTpMinimizer_iff]
  refine ⟨isTpFeasible_worstCase_of_actual hFG (fun ω ↦ (hrec ω).1) (fun ω ↦ ?_),
    fun F' G' hFG' ↦ ?_⟩
  · have hmin := (hrec ω).2
    rw [isActualTauMinimizer_zero_iff] at hmin
    exact hmin.1
  · rw [tpObj_apply, tpObj_apply]
    refine hR₀ fun ω ↦ ?_
    have hmin := (hrec ω).2
    rw [isActualTauMinimizer_zero_iff] at hmin
    exact hmin.2 _ _ (isActualFeasible_of_isTpFeasible_worstCase hFG' ω)

/-- **Solution recovery, part (b)** (`prop:recovery`, lines 185–198): under the same recovery
existence assumption for `(Fbar, Gbar)`, if `R₀` is the expectation under a strictly positive
probability distribution `P` and `(Fstar, Gstar)` is a minimizer of `(TP)`, then for every `ω`,
`(Fstar (ξ ω), heaviside (Gstar (ξ ω)))` is an exact minimizer of `(AP)(ξ ω)`. -/
theorem prop_recovery_b {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r n m q : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ)
    {P : Ω → ℝ} (hP : IsProbDist P) (hP_pos : ∀ ω, 0 < P ω)
    (Fset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)))
    (Gset : Set (EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m)))
    (ξ : Ω → EuclideanSpace ℝ (Fin r)) (ε : ℝ) (δ : EReal)
    (Fbar : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (Gbar : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m))
    (hFG : Fbar ∈ Fset ∧ Gbar ∈ Gset)
    (hrec : ∀ ω : Ω, Gbar (ξ ω) ∈ marginSet m ε δ ∧
      IsActualTauMinimizer C ψ₀ ψ (ξ ω) 0 (Fbar (ξ ω)) (heaviside (Gbar (ξ ω))))
    (Fstar : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (Gstar : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m))
    (hstar : IsTpMinimizer C ψ₀ ψ (fun η ↦ (expectationRisk P η : EReal))
      (fun _ η ↦ (worstCaseRisk η : EReal)) Fset Gset ξ ε δ Fstar Gstar) :
    ∀ ω : Ω, IsActualTauMinimizer C ψ₀ ψ (ξ ω) 0 (Fstar (ξ ω)) (heaviside (Gstar (ξ ω))) := by
  rw [isTpMinimizer_iff] at hstar
  have hbar_feas : IsTpFeasible C ψ (fun _ η ↦ (worstCaseRisk η : EReal))
      Fset Gset ξ ε δ Fbar Gbar :=
    isTpFeasible_worstCase_of_actual hFG (fun ω ↦ (hrec ω).1) fun ω ↦ by
      have hmin := (hrec ω).2
      rw [isActualTauMinimizer_zero_iff] at hmin
      exact hmin.1
  have hobj_le : expectationRisk P (fun ω ↦ ψ₀ (ξ ω, Fstar (ξ ω), heaviside (Gstar (ξ ω)))) ≤
      expectationRisk P (fun ω ↦ ψ₀ (ξ ω, Fbar (ξ ω), heaviside (Gbar (ξ ω)))) := by
    have hle := hstar.2 Fbar Gbar hbar_feas
    rw [tpObj_apply, tpObj_apply, EReal.coe_le_coe_iff] at hle
    exact hle
  have hpt_le : ∀ ω : Ω,
      ψ₀ (ξ ω, Fbar (ξ ω), heaviside (Gbar (ξ ω))) ≤
        ψ₀ (ξ ω, Fstar (ξ ω), heaviside (Gstar (ξ ω))) := fun ω ↦ by
    have hmin := (hrec ω).2
    rw [isActualTauMinimizer_zero_iff] at hmin
    exact hmin.2 _ _ (isActualFeasible_of_isTpFeasible_worstCase hstar.1 ω)
  have hdiff_nn : ∀ ω ∈ (Finset.univ : Finset Ω),
      0 ≤ P ω * (ψ₀ (ξ ω, Fstar (ξ ω), heaviside (Gstar (ξ ω))) -
        ψ₀ (ξ ω, Fbar (ξ ω), heaviside (Gbar (ξ ω)))) := fun ω _ ↦
    mul_nonneg (hP.nonneg ω) (sub_nonneg.mpr (hpt_le ω))
  have hdiff_sum_le : ∑ ω : Ω, P ω * (ψ₀ (ξ ω, Fstar (ξ ω), heaviside (Gstar (ξ ω))) -
      ψ₀ (ξ ω, Fbar (ξ ω), heaviside (Gbar (ξ ω)))) ≤ 0 := by
    rw [expectationRisk_apply, expectationRisk_apply] at hobj_le
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hdiff_sum_eq : ∑ ω : Ω, P ω * (ψ₀ (ξ ω, Fstar (ξ ω), heaviside (Gstar (ξ ω))) -
      ψ₀ (ξ ω, Fbar (ξ ω), heaviside (Gbar (ξ ω)))) = 0 :=
    le_antisymm hdiff_sum_le (Finset.sum_nonneg hdiff_nn)
  have hpt_eq : ∀ ω : Ω,
      ψ₀ (ξ ω, Fstar (ξ ω), heaviside (Gstar (ξ ω))) =
        ψ₀ (ξ ω, Fbar (ξ ω), heaviside (Gbar (ξ ω))) := fun ω ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum_eq ω (Finset.mem_univ ω)
    rcases mul_eq_zero.mp h0 with hP0 | hsub0
    · exact absurd hP0 (hP_pos ω).ne'
    · exact sub_eq_zero.mp hsub0
  intro ω
  rw [isActualTauMinimizer_zero_iff]
  refine ⟨isActualFeasible_of_isTpFeasible_worstCase hstar.1 ω, fun x' y' hxy' ↦ ?_⟩
  rw [hpt_eq ω]
  have hmin := (hrec ω).2
  rw [isActualTauMinimizer_zero_iff] at hmin
  exact hmin.2 x' y' hxy'

end Recovery

/-! ### Superquantile reformulation `(TP-super)` (`subsec:implement`) -/

section SuperquantileReformulation

/-- Rockafellar–Uryasev upper bound for discrete superquantile risk `finCVaR`: for any
probability distribution `P` on a nonempty finite space `Ω`, `α ∈ (0, 1)`, and threshold `η : ℝ`,
`finCVaR P α Z ≤ η + (1 - α)⁻¹ * ∑ ω, P ω * max (Z ω - η) 0`. -/
theorem finCVaR_le_rockafellarUryasevObj {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Ω → ℝ} (hP : IsProbDist P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) (η : ℝ) :
    finCVaR P α Z ≤ η + (1 - α)⁻¹ * ∑ ω : Ω, P ω * max (Z ω - η) 0 := by
  rw [finCVaR_eq_sInf_rockafellarUryasev hP hα Z]
  refine csInf_le ⟨∑ ω : Ω, P ω * Z ω, ?_⟩ ⟨η, rfl⟩
  rintro _ ⟨t, rfl⟩
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hinv_ge : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α_pos).mpr (by linarith [hα.1])
  have hsum_nn : 0 ≤ ∑ ω : Ω, P ω * max (Z ω - t) 0 :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hP.nonneg ω) (le_max_right _ 0)
  have hmul_le : ∑ ω : Ω, P ω * max (Z ω - t) 0 ≤
      (1 - α)⁻¹ * ∑ ω : Ω, P ω * max (Z ω - t) 0 :=
    le_mul_of_one_le_left hsum_nn hinv_ge
  have hsub_le : (∑ ω : Ω, P ω * Z ω) - t ≤ ∑ ω : Ω, P ω * max (Z ω - t) 0 := by
    have hpt : (∑ ω : Ω, P ω * Z ω) - t = ∑ ω : Ω, P ω * (Z ω - t) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_eq_one, one_mul]
    rw [hpt]
    exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ 0) (hP.nonneg ω)
  linarith

/-- Forward translation from `(TP-super)` to `(TP)` over affine decision rules with superquantile
(`finCVaR`) risk measures (`RoysetLejeune_decisionrules_revision2a.tex`, lines 216–225): every
`(TP-super)`-feasible tuple `(A, a, B, b, z₀, z, u₀, u, y)` induces an affine pair
`(affineRule A a, affineRule B b)` with `(A, a, B, b) ∈ S` that satisfies `heaviside (B ξ ω + b) =
y ω`, is `(TP)`-feasible, and has `(TP)` objective at most the `(TP-super)` objective. -/
theorem tpSuper_to_tp {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r n m q : ℕ}
    {P : Ω → ℝ} (hP : IsProbDist P)
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m))}
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    {α : Fin q → ℝ} (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} (hε : 0 < ε) {δ : ℝ}
    {A : Matrix (Fin n) (Fin r) ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {B : Matrix (Fin m) (Fin r) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {z₀ : ℝ} {z : Fin q → ℝ} {u₀ : Ω → ℝ} {u : Fin q → Ω → ℝ}
    {y : Ω → EuclideanSpace ℝ (Fin m)}
    (hfeas : IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ A a B b z₀ z u₀ u y) :
    (A, a, B, b) ∈ S ∧
      (∀ ω : Ω, heaviside (affineRule B b (ξ ω)) = y ω) ∧
      IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
        ξ ε (δ : EReal) (affineRule A a) (affineRule B b) ∧
      tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ (affineRule A a) (affineRule B b) ≤
        (tpSuperObj P α₀ z₀ u₀ : EReal) := by
  rw [isTpSuperFeasible_iff] at hfeas
  obtain ⟨hS, hcon, hobj, hpsi, hC, hbox, hu₀, hu, hy⟩ := hfeas
  have hhy_margin : ∀ ω : Ω,
      heaviside (affineRule B b (ξ ω)) = y ω ∧
        affineRule B b (ξ ω) ∈ marginSet m ε (δ : EReal) := fun ω ↦ by
    refine (heaviside_mem_marginSet_iff hε δ (affineRule B b (ξ ω)) (y ω)).mpr fun i ↦ ?_
    obtain ⟨hl, hu'⟩ := hbox ω i
    rw [← affineRule_apply_eq_inner B b (ξ ω) i] at hl hu'
    have hyi := hy ω
    rw [mem_binaryVecSet_iff] at hyi
    exact ⟨hl, hu', hyi i⟩
  have hheav : ∀ ω : Ω, heaviside (affineRule B b (ξ ω)) = y ω := fun ω ↦ (hhy_margin ω).1
  refine ⟨hS, hheav, ?_, ?_⟩
  · rw [isTpFeasible_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun k ↦ ?_, fun ω ↦ ?_,
      fun ω ↦ (hhy_margin ω).2⟩
    · have h1α_pos : 0 < 1 - α k := sub_pos.mpr (hα k).2
      have hru := finCVaR_le_rockafellarUryasevObj hP (hα k)
        (fun ω ↦ ψ k (ξ ω, affineRule A a (ξ ω), heaviside (affineRule B b (ξ ω)))) (z k)
      have hmax_le : ∑ ω : Ω, P ω *
          max (ψ k (ξ ω, affineRule A a (ξ ω), heaviside (affineRule B b (ξ ω))) - z k) 0 ≤
          ∑ ω : Ω, P ω * u k ω := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (hP.nonneg ω)
        rw [hheav ω]
        exact max_le (hpsi k ω) (hu k ω)
      have hle_zero : finCVaR P (α k)
          (fun ω ↦ ψ k (ξ ω, affineRule A a (ξ ω), heaviside (affineRule B b (ξ ω)))) ≤ 0 :=
        hru.trans ((add_le_add_right
          (mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr h1α_pos.le)) (z k)).trans
          (hcon k))
      simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hle_zero
    · rw [hheav ω]
      exact hC ω
  · rw [tpObj_apply, tpSuperObj_apply, EReal.coe_le_coe_iff]
    have h1α₀_pos : 0 < 1 - α₀ := sub_pos.mpr hα₀.2
    have hru := finCVaR_le_rockafellarUryasevObj hP hα₀
      (fun ω ↦ ψ₀ (ξ ω, affineRule A a (ξ ω), heaviside (affineRule B b (ξ ω)))) z₀
    have hmax_le : ∑ ω : Ω, P ω *
        max (ψ₀ (ξ ω, affineRule A a (ξ ω), heaviside (affineRule B b (ξ ω))) - z₀) 0 ≤
        ∑ ω : Ω, P ω * u₀ ω := by
      refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (hP.nonneg ω)
      rw [hheav ω]
      exact max_le (hobj ω) (hu₀ ω)
    exact hru.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr h1α₀_pos.le)) z₀)

/-- Backward translation from `(TP)` over affine rules with superquantile (`finCVaR`) risk
measures to `(TP-super)` (`RoysetLejeune_decisionrules_revision2a.tex`, lines 216–225): every
`(TP)`-feasible affine pair `(A, a, B, b) ∈ S` lifts via discrete quantiles `finVaR` to a
`(TP-super)`-feasible tuple `(z₀, z, u₀, u, y)` attaining the exact same objective value. -/
theorem tp_to_tpSuper {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r n m q : ℕ}
    (P : Ω → ℝ)
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m))}
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    {α : Fin q → ℝ} (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    {A : Matrix (Fin n) (Fin r) ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {B : Matrix (Fin m) (Fin r) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hS : (A, a, B, b) ∈ S)
    (hfeas : IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
      ξ ε (δ : EReal) (affineRule A a) (affineRule B b)) :
    ∃ (z₀ : ℝ) (z : Fin q → ℝ) (u₀ : Ω → ℝ) (u : Fin q → Ω → ℝ)
      (y : Ω → EuclideanSpace ℝ (Fin m)),
      IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ A a B b z₀ z u₀ u y ∧
        (tpSuperObj P α₀ z₀ u₀ : EReal) =
          tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ (affineRule A a) (affineRule B b) := by
  rw [isTpFeasible_iff] at hfeas
  obtain ⟨_, _, hR, hC, hmargin⟩ := hfeas
  let y : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ heaviside (affineRule B b (ξ ω))
  let z₀ : ℝ := finVaR P α₀ (fun ω ↦ ψ₀ (ξ ω, affineRule A a (ξ ω), y ω))
  let z : Fin q → ℝ := fun k ↦ finVaR P (α k) (fun ω ↦ ψ k (ξ ω, affineRule A a (ξ ω), y ω))
  let u₀ : Ω → ℝ := fun ω ↦ max (ψ₀ (ξ ω, affineRule A a (ξ ω), y ω) - z₀) 0
  let u : Fin q → Ω → ℝ := fun k ω ↦ max (ψ k (ξ ω, affineRule A a (ξ ω), y ω) - z k) 0
  refine ⟨z₀, z, u₀, u, y, ?_, ?_⟩
  · rw [isTpSuperFeasible_iff]
    refine ⟨hS, fun k ↦ ?_, fun ω ↦ le_max_left _ 0, fun k ω ↦ le_max_left _ 0, hC,
      fun ω i ↦ ?_, fun ω ↦ le_max_right _ 0, fun k ω ↦ le_max_right _ 0,
      fun ω ↦ heaviside_mem_binaryVecSet _⟩
    · have hcv : finCVaR P (α k) (fun ω ↦ ψ k (ξ ω, affineRule A a (ξ ω), y ω)) =
          z k + (1 - α k)⁻¹ * ∑ ω : Ω, P ω * u k ω :=
        finCVaR_of_mem_Ioo P (hα k) (fun ω ↦ ψ k (ξ ω, affineRule A a (ξ ω), y ω))
      have hk : (finCVaR P (α k) (fun ω ↦ ψ k (ξ ω, affineRule A a (ξ ω), y ω)) : EReal) ≤
          ((0 : ℝ) : EReal) := by
        simpa only [EReal.coe_zero] using hR k
      rw [← hcv]
      exact EReal.coe_le_coe_iff.mp hk
    · have hbox := ((heaviside_mem_marginSet_iff hε δ (affineRule B b (ξ ω)) (y ω)).mp
        ⟨rfl, hmargin ω⟩) i
      rw [← affineRule_apply_eq_inner B b (ξ ω) i]
      exact ⟨hbox.1, hbox.2.1⟩
  · rw [tpSuperObj_apply, tpObj_apply, EReal.coe_eq_coe_iff]
    exact (finCVaR_of_mem_Ioo P hα₀ (fun ω ↦ ψ₀ (ξ ω, affineRule A a (ξ ω), y ω))).symm

/-- Exact feasibility and objective-bound equivalence between `(TP-super)` and `(TP)` over affine
decision rules in `S` under superquantile risk measures. -/
theorem exists_tpSuper_feasible_and_obj_le_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r n m q : ℕ}
    {P : Ω → ℝ} (hP : IsProbDist P)
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m))}
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    {α : Fin q → ℝ} (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    {A : Matrix (Fin n) (Fin r) ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {B : Matrix (Fin m) (Fin r) ℝ} {b : EuclideanSpace ℝ (Fin m)} (t : ℝ) :
    (∃ z₀ z u₀ u y, IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ A a B b z₀ z u₀ u y ∧
        (tpSuperObj P α₀ z₀ u₀ : EReal) ≤ (t : EReal)) ↔
      ((A, a, B, b) ∈ S ∧
        IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
          ξ ε (δ : EReal) (affineRule A a) (affineRule B b) ∧
        tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ (affineRule A a) (affineRule B b) ≤
          (t : EReal)) := by
  constructor
  · rintro ⟨z₀, z, u₀, u, y, hfeas, hle⟩
    obtain ⟨hS, _, htp, hobj⟩ := tpSuper_to_tp hP hα₀ hα hε hfeas
    exact ⟨hS, htp, hobj.trans hle⟩
  · rintro ⟨hS, htp, hle⟩
    obtain ⟨z₀, z, u₀, u, y, hfeas, heq⟩ := tp_to_tpSuper P hα₀ hα hε δ hS htp
    exact ⟨z₀, z, u₀, u, y, hfeas, heq.trans_le hle⟩

/-- Any minimizer of `(TP-super)` induces an affine minimizer of `(TP)` over `S` with matching
optimal objective value. -/
theorem tpSuper_minimizer_to_tp {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r n m q : ℕ}
    {P : Ω → ℝ} (hP : IsProbDist P)
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m))}
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    {α : Fin q → ℝ} (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} (hε : 0 < ε) {δ : ℝ}
    {Astar : Matrix (Fin n) (Fin r) ℝ} {astar : EuclideanSpace ℝ (Fin n)}
    {Bstar : Matrix (Fin m) (Fin r) ℝ} {bstar : EuclideanSpace ℝ (Fin m)}
    {z₀star : ℝ} {zstar : Fin q → ℝ} {u₀star : Ω → ℝ} {ustar : Fin q → Ω → ℝ}
    {ystar : Ω → EuclideanSpace ℝ (Fin m)}
    (hfeas : IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ Astar astar Bstar bstar
      z₀star zstar u₀star ustar ystar)
    (hmin : ∀ A a B b z₀ z u₀ u y,
      IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ A a B b z₀ z u₀ u y →
        tpSuperObj P α₀ z₀star u₀star ≤ tpSuperObj P α₀ z₀ u₀) :
    (Astar, astar, Bstar, bstar) ∈ S ∧
      IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
        ξ ε (δ : EReal) (affineRule Astar astar) (affineRule Bstar bstar) ∧
      tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ
        (affineRule Astar astar) (affineRule Bstar bstar) =
        (tpSuperObj P α₀ z₀star u₀star : EReal) ∧
      ∀ A a B b, (A, a, B, b) ∈ S →
        IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
          ξ ε (δ : EReal) (affineRule A a) (affineRule B b) →
        tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ
          (affineRule Astar astar) (affineRule Bstar bstar) ≤
          tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ (affineRule A a) (affineRule B b) := by
  obtain ⟨hS, _, htp, hobj_le⟩ := tpSuper_to_tp hP hα₀ hα hε hfeas
  have hle_all : ∀ A a B b, (A, a, B, b) ∈ S →
      IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
        ξ ε (δ : EReal) (affineRule A a) (affineRule B b) →
      (tpSuperObj P α₀ z₀star u₀star : EReal) ≤
        tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ (affineRule A a) (affineRule B b) := by
    intro A a B b hSA htpA
    obtain ⟨z₀', z', u₀', u', y', hfeas', heq'⟩ := tp_to_tpSuper P hα₀ hα hε δ hSA htpA
    exact (EReal.coe_le_coe_iff.mpr (hmin A a B b z₀' z' u₀' u' y' hfeas')).trans_eq heq'
  refine ⟨hS, htp, le_antisymm hobj_le (hle_all Astar astar Bstar bstar hS htp),
    fun A a B b hSA htpA ↦ hobj_le.trans (hle_all A a B b hSA htpA)⟩

/-- Any affine minimizer of `(TP)` over `S` lifts to a minimizer of `(TP-super)` with matching
optimal objective value. -/
theorem tp_minimizer_to_tpSuper {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r n m q : ℕ}
    {P : Ω → ℝ} (hP : IsProbDist P)
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : Fin q → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin m) (Fin r) ℝ × EuclideanSpace ℝ (Fin m))}
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    {α : Fin q → ℝ} (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : Ω → EuclideanSpace ℝ (Fin r)} {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    {Astar : Matrix (Fin n) (Fin r) ℝ} {astar : EuclideanSpace ℝ (Fin n)}
    {Bstar : Matrix (Fin m) (Fin r) ℝ} {bstar : EuclideanSpace ℝ (Fin m)}
    (hS : (Astar, astar, Bstar, bstar) ∈ S)
    (hfeas : IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
      ξ ε (δ : EReal) (affineRule Astar astar) (affineRule Bstar bstar))
    (hmin : ∀ A a B b, (A, a, B, b) ∈ S →
      IsTpFeasible C ψ (fun k η ↦ (finCVaR P (α k) η : EReal)) Set.univ Set.univ
        ξ ε (δ : EReal) (affineRule A a) (affineRule B b) →
      tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ
        (affineRule Astar astar) (affineRule Bstar bstar) ≤
        tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ (affineRule A a) (affineRule B b)) :
    ∃ (z₀star : ℝ) (zstar : Fin q → ℝ) (u₀star : Ω → ℝ) (ustar : Fin q → Ω → ℝ)
      (ystar : Ω → EuclideanSpace ℝ (Fin m)),
      IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ Astar astar Bstar bstar
        z₀star zstar u₀star ustar ystar ∧
      (tpSuperObj P α₀ z₀star u₀star : EReal) =
        tpObj ψ₀ (fun η ↦ (finCVaR P α₀ η : EReal)) ξ
          (affineRule Astar astar) (affineRule Bstar bstar) ∧
      ∀ A a B b z₀ z u₀ u y,
        IsTpSuperFeasible P C ψ₀ ψ S α ξ ε δ A a B b z₀ z u₀ u y →
          tpSuperObj P α₀ z₀star u₀star ≤ tpSuperObj P α₀ z₀ u₀ := by
  obtain ⟨z₀star, zstar, u₀star, ustar, ystar, hsuper, heq⟩ :=
    tp_to_tpSuper P hα₀ hα hε δ hS hfeas
  refine ⟨z₀star, zstar, u₀star, ustar, ystar, hsuper, heq, fun A a B b z₀ z u₀ u y h' ↦ ?_⟩
  obtain ⟨hSA, _, htpA, hobjA⟩ := tpSuper_to_tp hP hα₀ hα hε h'
  exact EReal.coe_le_coe_iff.mp (heq.trans_le ((hmin A a B b hSA htpA).trans hobjA))

end SuperquantileReformulation

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity check witnessing `prop_recovery_a`, `prop_recovery_b`, and
`(TP-super)` equivalence simultaneously on `Fin 2` with non-constant `ψ₀`, nontrivial constraint
`ψ`, and mixed-binary feasible set `Set.univ ×ˢ binaryVecSet 1`. -/
theorem exists_nonvacuous_recovery_and_tpSuper :
    ∃ (P : Fin 2 → ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (ψ : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (ξ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (a : EuclideanSpace ℝ (Fin 1))
      (B : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)),
      IsProbDist P ∧ (∀ ω, 0 < P ω) ∧
        IsTpMinimizer C ψ₀ ψ (fun η ↦ (expectationRisk P η : EReal))
          (fun _ η ↦ (worstCaseRisk η : EReal)) Set.univ Set.univ ξ (1 / 4) (1 : EReal)
          (affineRule A a) (affineRule B b) ∧
        (∀ ω, IsActualTauMinimizer C ψ₀ ψ (ξ ω) 0
          (affineRule A a (ξ ω)) (heaviside (affineRule B b (ξ ω)))) ∧
        ∃ z₀ z u₀ u y, IsTpSuperFeasible P C ψ₀ ψ Set.univ (fun _ ↦ (1 / 2 : ℝ))
          ξ (1 / 4) 1 A a B b z₀ z u₀ u y := by
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP : IsProbDist P := ⟨fun _ ↦ by norm_num, by simp [P]⟩
  have hP_pos : ∀ ω : Fin 2, 0 < P ω := fun _ ↦ by norm_num
  let C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    Set.univ ×ˢ binaryVecSet 1
  let ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) → ℝ := fun (ξv, x, y) ↦ (x 0 - ξv 0) ^ 2 + y 0
  let ψ : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) → ℝ := fun _ (_, x, y) ↦ x 0 * (y 0 - 1) - 1
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if ω = 0 then (0 : ℝ) else 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let a : EuclideanSpace ℝ (Fin 1) := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ)
  have hact : ∀ ω : Fin 2,
      IsActualTauMinimizer C ψ₀ ψ (ξ ω) 0 (affineRule A a (ξ ω))
        (heaviside (affineRule B b (ξ ω))) := fun ω ↦ by
    rw [isActualTauMinimizer_zero_iff, isActualFeasible_iff]
    have hbin : heaviside (affineRule B b (ξ ω)) ∈ binaryVecSet 1 :=
      heaviside_mem_binaryVecSet _
    have hy0 : heaviside (affineRule B b (ξ ω)) 0 = 0 := by
      rw [heaviside_eq_zero_iff, affineRule_apply]
      simp only [B, b, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      norm_num
    have hx : affineRule A a (ξ ω) 0 = ξ ω 0 := by
      simp [affineRule_apply, A, a]
    have hξ_nn : 0 ≤ ξ ω 0 := by
      fin_cases ω <;> simp [ξ]
    refine ⟨⟨⟨Set.mem_univ _, hbin⟩, fun k ↦ ?_⟩, fun x' y' hxy' ↦ ?_⟩
    · fin_cases k
      simp only [ψ, hx, hy0]
      linarith
    · rw [isActualFeasible_iff] at hxy'
      have hy'0 : y' 0 = 0 ∨ y' 0 = 1 := hxy'.1.2 0
      have hy'_nn : 0 ≤ y' 0 := by rcases hy'0 with h | h <;> linarith
      dsimp only [ψ₀]
      rw [hx, hy0, sub_self, sq, mul_zero, add_zero]
      exact add_nonneg (sq_nonneg _) hy'_nn
  have hmargin : ∀ ω : Fin 2, affineRule B b (ξ ω) ∈ marginSet 1 (1 / 4) (1 : EReal) :=
    fun ω i ↦ by
      fin_cases i
      rw [affineRule_apply]
      simp only [B, b, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      refine Or.inl ⟨?_, ?_⟩
      · rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        norm_num
      · rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
        norm_num
  have htp_min : IsTpMinimizer C ψ₀ ψ (fun η ↦ (expectationRisk P η : EReal))
      (fun _ η ↦ (worstCaseRisk η : EReal)) Set.univ Set.univ ξ (1 / 4) (1 : EReal)
      (affineRule A a) (affineRule B b) :=
    prop_recovery_a C ψ₀ ψ (fun η ↦ (expectationRisk P η : EReal))
      (fun _ _ h ↦ EReal.coe_le_coe_iff.mpr ((isCoherentRiskMeasure_expectationRisk hP).monotone h))
      Set.univ Set.univ ξ (1 / 4) (1 : EReal) (affineRule A a) (affineRule B b)
      ⟨Set.mem_univ _, Set.mem_univ _⟩ fun ω ↦ ⟨hmargin ω, hact ω⟩
  have hrec_b := prop_recovery_b C ψ₀ ψ hP hP_pos Set.univ Set.univ ξ (1 / 4) (1 : EReal)
    (affineRule A a) (affineRule B b) ⟨Set.mem_univ _, Set.mem_univ _⟩
    (fun ω ↦ ⟨hmargin ω, hact ω⟩) (affineRule A a) (affineRule B b) htp_min
  have htp_super_feas : IsTpFeasible C ψ (fun k η ↦ (finCVaR P (1 / 2) η : EReal))
      Set.univ Set.univ ξ (1 / 4) (1 : EReal) (affineRule A a) (affineRule B b) := by
    rw [isTpFeasible_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun k ↦ ?_, fun ω ↦ ?_, hmargin⟩
    · have hk : ∀ ω : Fin 2, ψ k (ξ ω, affineRule A a (ξ ω), heaviside (affineRule B b (ξ ω))) ≤
          0 := fun ω ↦ by
        have hω := hrec_b ω
        rw [isActualTauMinimizer_zero_iff, isActualFeasible_iff] at hω
        exact hω.1.2 k
      have hcv : finCVaR P (1 / 2)
          (fun ω ↦ ψ k (ξ ω, affineRule A a (ξ ω), heaviside (affineRule B b (ξ ω)))) ≤ 0 := by
        have hmono := (isCoherentRiskMeasure_finCVaR hP (1 / 2)).monotone hk
        simpa only [isRealRiskConstancy_finCVaR hP (1 / 2) 0] using hmono
      simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hcv
    · have hω := hrec_b ω
      rw [isActualTauMinimizer_zero_iff, isActualFeasible_iff] at hω
      exact hω.1.1
  obtain ⟨z₀, z, u₀, u, y, hsuper, _⟩ :=
    tp_to_tpSuper P (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
      (fun _ ↦ by constructor <;> norm_num) (by norm_num : (0 : ℝ) < 1 / 4) 1
      (Set.mem_univ _) htp_super_feas
  exact ⟨P, C, ψ₀, ψ, ξ, A, a, B, b, hP, hP_pos, htp_min, hrec_b, z₀, z, u₀, u, y, hsuper⟩

end NonVacuity

end Papers.arxiv_2310_09844

end
