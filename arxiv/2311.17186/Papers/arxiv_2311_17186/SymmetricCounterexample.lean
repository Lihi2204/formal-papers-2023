module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.AuxImplicitBranch
public import Papers.arxiv_2311_17186.Hypernetwork
public import Papers.arxiv_2311_17186.TrigRealizations

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Partial-Synchrony Obstruction and the All-to-All $S_3$-Symmetric Counterexample

Formalizes the necessity of full core synchrony-breaking for reluctant synchrony-breaking and the
five-node augmented hypernetwork counterexample with an all-to-all $S_3$-symmetric three-cell core
from Section 4 of Sören von der Gracht, Eddie Nijholt, and Bob Rink, *Higher order interactions
lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v2`), under standard Lean axioms.

## Main declarations

- **Necessity of full core synchrony-breaking**:
  `Hypernetwork.auxImplicitBranch_zero_eq_one_of_partiallySync`,
  `Hypernetwork.auxImplicitBranch_zero_eq_one_of_pair_eventuallyEq`,
  `Hypernetwork.eventually_aux_eq_of_partiallySync_partialAugmented`,
  `Hypernetwork.eventually_aux_eq_of_partiallySync_augmented`.
- **All-to-all $S_3$-symmetric three-cell core and five-cell augmented hypernetwork**:
  `Hypernetwork.CounterexOffDiag`, `Hypernetwork.CounterexEdge`, `Hypernetwork.counterexCore`,
  `Hypernetwork.counterexHRel`, `Hypernetwork.counterexIncomingEquiv`,
  `Hypernetwork.isTypeConsistent_counterexCore`, `Hypernetwork.counterexNet`,
  `Hypernetwork.isTypeConsistent_counterexNet`.
- **Coupling-symmetric response classification and $S_3$-equivariance**:
  `Hypernetwork.IsCouplingSymmetric`, `Hypernetwork.IsParamCouplingSymmetric`,
  `Hypernetwork.counterexCoreResponse`, `Hypernetwork.counterexCoreParamResponse`,
  `Hypernetwork.counterexCoreField`, `Hypernetwork.isAdmissibleParamScalarField_counterexCore_iff`,
  `Hypernetwork.scalarField_counterexCore_comp_perm`,
  `Hypernetwork.isAdmissibleScalarField_counterexCore_equivariant`,
  `Hypernetwork.counterexCoreField_comp_perm`.
- **Axial partial-synchrony subspaces and open-dense non-reluctance**:
  `Hypernetwork.pairSyncRel`, `Hypernetwork.isRobustSynchrony_counterexCore_pairSyncRel`,
  `Hypernetwork.augPairSyncRel`, `Hypernetwork.isRobustSynchrony_counterexNet_augPairSyncRel`,
  `Hypernetwork.counterexGenericJetSet`, `Hypernetwork.isOpen_and_dense_counterexGenericJetSet`,
  `Hypernetwork.counterexNet_open_dense_aux_sync_of_partiallySync`.
- **Concrete intended-domain axial bifurcation realization**:
  `Hypernetwork.counterexWitnessG`, `Hypernetwork.counterexWitnessField`,
  `Hypernetwork.counterexAxialCore`, `Hypernetwork.counterexAxialBranch`,
  `Hypernetwork.counterexAxialBranch_nonReluctant`.

## Source correspondence

- Remark 4 following the proof of Theorem `\label{mainbifurcation}` (`main.tex`
  lines 753–756): `Hypernetwork.auxImplicitBranch_zero_eq_one_of_partiallySync`,
  `Hypernetwork.eventually_aux_eq_of_partiallySync_augmented`.
- Figure `\label{fig:counterex}` (`examples/counterex.tex`) and
  Example 4.6 (`main.tex` lines 758–768): `Hypernetwork.counterexCore`,
  `Hypernetwork.counterexHRel`, `Hypernetwork.counterexNet`,
  `Hypernetwork.isAdmissibleScalarField_counterexCore_equivariant`,
  `Hypernetwork.isRobustSynchrony_counterexCore_pairSyncRel`,
  `Hypernetwork.isRobustSynchrony_counterexNet_augPairSyncRel`,
  `Hypernetwork.counterexNet_open_dense_aux_sync_of_partiallySync`,
  `Hypernetwork.counterexAxialBranch_nonReluctant`.

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

/-! ### 1. Necessity of Full Core Synchrony-Breaking -/

section PartialSynchronyObstruction

private lemma not_hasAsymptoticPower_of_eventuallyEq_zero {d : ℝ → ℝ}
    (hd : d =ᶠ[𝓝[>] (0 : ℝ)] 0) : ¬ ∃ p > (0 : ℝ), HasAsymptoticPower d p := fun ⟨p, _, hp⟩ ↦
  not_hasAsymptoticPower_of_isBigO_gt
    (isBigO_zero (fun lam : ℝ ↦ lam ^ (p + 1)) (𝓝[>] (0 : ℝ))) (lt_add_one p)
    (hp.congr_eventuallyEq hd)

/-- Along any core curve `xS(lam) → 0` that is eventually partially synchronous (`xS lam i =
xS lam j` for some `i ≠ j`), the Implicit Function Theorem auxiliary branches `y_0(lam)` and
`y_1(lam)` coincide eventually in `𝓝[>] 0`, so their difference admits no positive asymptotic power
exponent. -/
theorem auxImplicitBranch_zero_eq_one_of_partiallySync {k : ℕ} (hk : 1 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsync : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∃ i j : Fin (k + 1), i ≠ j ∧ xS lam i = xS lam j) :
    (fun lam ↦ auxImplicitBranch hk F xS lam 0) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun lam ↦ auxImplicitBranch hk F xS lam 1) ∧
    ¬ ∃ p > (0 : ℝ), HasAsymptoticPower
      (fun lam ↦ auxImplicitBranch hk F xS lam 0 - auxImplicitBranch hk F xS lam 1) p := by
  let y₀ : ℝ → ℝ := fun lam ↦ auxImplicitBranch hk F xS lam 0
  let yDiag : ℝ → Fin 2 → ℝ := fun lam _ ↦ y₀ lam
  have hy0_lim : Tendsto y₀ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_auxImplicitBranch_zero hk hF ha hx0) 0
  have hyDiag_lim : Tendsto yDiag (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_pi_nhds.mpr fun _ ↦ hy0_lim
  have hF_sym := (isAdmissibleAuxResponse_iff.mp hF).2.2
  have hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      F (yDiag lam 0, evenSlice (xS lam), lam) = 0 ∧
      evalOdd hk (fun X ↦ F (yDiag lam 1, X, lam)) (oddSlice (xS lam)) = 0 := by
    filter_upwards [eventually_augAux_eq_zero_auxImplicitBranch hk hF ha hx0, hsync] with
      lam haux hpair
    refine ⟨haux.1, ?_⟩
    change evalOdd hk (fun X ↦ F (y₀ lam, X, lam)) (oddSlice (xS lam)) = 0
    rw [← evenSlice_eq_evalOdd_of_eq hk (hF_sym (y₀ lam) lam) hpair]; exact haux.1
  have heq : y₀ =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ auxImplicitBranch hk F xS lam 1) :=
    (eventually_eq_auxImplicitBranch_of_eq_zero hk hF ha hx0 hyDiag_lim hsol).mono
      fun _ hlam ↦ congr_fun hlam 1
  exact ⟨heq, not_hasAsymptoticPower_of_eventuallyEq_zero
    (heq.mono fun _ hlam ↦ sub_eq_zero.mpr hlam)⟩

/-- Specialization of `auxImplicitBranch_zero_eq_one_of_partiallySync` when a fixed distinct pair
`i ≠ j` satisfies `xS · i =ᶠ[𝓝[>] 0] xS · j`. -/
theorem auxImplicitBranch_zero_eq_one_of_pair_eventuallyEq {k : ℕ} (hk : 1 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hpair : ∃ i j : Fin (k + 1), i ≠ j ∧
      (fun lam ↦ xS lam i) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ xS lam j)) :
    (fun lam ↦ auxImplicitBranch hk F xS lam 0) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun lam ↦ auxImplicitBranch hk F xS lam 1) ∧
    ¬ ∃ p > (0 : ℝ), HasAsymptoticPower
      (fun lam ↦ auxImplicitBranch hk F xS lam 0 - auxImplicitBranch hk F xS lam 1) p := by
  rcases hpair with ⟨i, j, hij, hev⟩
  exact auxImplicitBranch_zero_eq_one_of_partiallySync hk hF ha hx0
    (hev.mono fun _ h ↦ ⟨i, j, hij, h⟩)

/-- For any partial-core augmented hypernetwork `N.partialAugmented hk ι`, any admissible auxiliary
response `F` with `deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0`, and any local steady-state curve
`Sum.elim (x lam) (y lam)` tending to `0` whose selected core coordinates `x lam ∘ ι` are
eventually partially synchronous, the auxiliary coordinates satisfy `y · 0 =ᶠ[𝓝[>] 0] y · 1`. -/
theorem eventually_aux_eq_of_partiallySync_partialAugmented {V H : Type*} {k : ℕ}
    (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V)
    (G : N.ScalarParamResponseFamily)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {x : ℝ → V → ℝ} (hx0 : Tendsto (fun lam ↦ x lam ∘ ι) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {y : ℝ → Fin 2 → ℝ} (hy0 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbranch : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      augParamScalarField N hk ι G F (Sum.elim (x lam) (y lam)) lam = 0)
    (hsync : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ∃ i j : Fin (k + 1), i ≠ j ∧ x lam (ι i) = x lam (ι j)) :
    (fun lam ↦ y lam 0) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ y lam 1) ∧
    ¬ ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) p := by
  have hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      F (y lam 0, evenSlice (x lam ∘ ι), lam) = 0 ∧
      evalOdd hk (fun X ↦ F (y lam 1, X, lam)) (oddSlice (x lam ∘ ι)) = 0 := by
    filter_upwards [hbranch] with lam hlam
    have h0 := congr_fun hlam (Sum.inr 0); have h1 := congr_fun hlam (Sum.inr 1)
    rw [augParamScalarField_inr_zero, Pi.zero_apply] at h0
    rw [augParamScalarField_inr_one, Pi.zero_apply] at h1
    exact ⟨h0, h1⟩
  have hy_eq := eventually_eq_auxImplicitBranch_of_eq_zero hk hF ha hx0 hy0 hsol
  obtain ⟨haux_eq, _⟩ := auxImplicitBranch_zero_eq_one_of_partiallySync hk hF ha hx0 hsync
  have heq : (fun lam ↦ y lam 0) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ y lam 1) := by
    filter_upwards [hy_eq, haux_eq] with lam hy h01
    rw [congr_fun hy 0, congr_fun hy 1]; exact h01
  exact ⟨heq, not_hasAsymptoticPower_of_eventuallyEq_zero
    (heq.mono fun _ h ↦ sub_eq_zero.mpr h)⟩

/-- Full-core specialization of `eventually_aux_eq_of_partiallySync_partialAugmented` on
`N.augmented hk`: any local steady-state branch of `augParamScalarField N hk id G F` tending to `0`
along a partially synchronous core curve satisfies `y · 0 =ᶠ[𝓝[>] 0] y · 1` and exhibits no
reluctant power-law splitting. -/
theorem eventually_aux_eq_of_partiallySync_augmented {H : Type*} {k : ℕ}
    (N : Hypernetwork (Fin (k + 1)) H) (hk : 1 ≤ k) (G : N.ScalarParamResponseFamily)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {x : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0))
    {y : ℝ → Fin 2 → ℝ} (hy0 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbranch : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      augParamScalarField N hk id G F (Sum.elim (x lam) (y lam)) lam = 0)
    (hsync : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∃ i j : Fin (k + 1), i ≠ j ∧ x lam i = x lam j) :
    (fun lam ↦ y lam 0) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ y lam 1) ∧
    ¬ ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) p :=
  eventually_aux_eq_of_partiallySync_partialAugmented N hk id G hF ha hx0 hy0 hbranch hsync

end PartialSynchronyObstruction

/-! ### 2. All-to-All $S_3$-Symmetric Three-Cell Core and Five-Cell Augmented Hypernetwork -/

section CounterexCarrier

/-- Off-diagonal directed dyadic arrow carrier `{p : Fin 3 × Fin 3 // p.1 ≠ p.2}` of the all-to-all
three-cell core, where `e` represents the grey coupling arrow `e.1.1 → e.1.2`. -/
abbrev CounterexOffDiag : Type := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

/-- Directed dyadic edge carrier `Fin 3 ⊕ CounterexOffDiag` of the all-to-all three-cell core:
`Sum.inl v` is the self-loop at `v`, and `Sum.inr e` is the off-diagonal coupling arrow
`e.1.1 → e.1.2`. -/
abbrev CounterexEdge : Type := Fin 3 ⊕ CounterexOffDiag

/-- All-to-all $S_3$-symmetric three-cell core hypernetwork with three self-loops and six
off-diagonal coupling arrows of order `1`. -/
@[expose]
def counterexCore : Hypernetwork (Fin 3) CounterexEdge where
  order _ := 1
  order_pos _ := Nat.zero_lt_one
  source | Sum.inl v => fun _ ↦ v | Sum.inr e => fun _ ↦ e.1.1
  target | Sum.inl v => v | Sum.inr e => e.1.2

theorem counterexCore_def :
    counterexCore =
      { order := fun _ ↦ 1, order_pos := fun _ ↦ Nat.zero_lt_one,
        source := fun h ↦ match h with | Sum.inl v => fun _ ↦ v | Sum.inr e => fun _ ↦ e.1.1,
        target := fun h ↦ match h with | Sum.inl v => v | Sum.inr e => e.1.2 } := by rfl

@[simp, grind =] theorem counterexCore_order (h : CounterexEdge) :
    counterexCore.order h = 1 := by rfl
@[simp, grind =] theorem counterexCore_source_inl (v : Fin 3) (i : Fin 1) :
    counterexCore.source (Sum.inl v) i = v := by rfl
@[simp, grind =] theorem counterexCore_source_inr (e : CounterexOffDiag) (i : Fin 1) :
    counterexCore.source (Sum.inr e) i = e.1.1 := by rfl
@[simp, grind =] theorem counterexCore_target_inl (v : Fin 3) :
    counterexCore.target (Sum.inl v) = v := by rfl
@[simp, grind =] theorem counterexCore_target_inr (e : CounterexOffDiag) :
    counterexCore.target (Sum.inr e) = e.1.2 := by rfl

private def counterexEdgeKind : CounterexEdge → Bool | Sum.inl _ => false | Sum.inr _ => true

/-- Hyperedge-type relation on `CounterexEdge`: all three self-loops share one edge type and all
six off-diagonal coupling arrows share a single second edge type. -/
def counterexHRel : Setoid CounterexEdge where
  r e₁ e₂ := counterexEdgeKind e₁ = counterexEdgeKind e₂
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem counterexHRel_inl_inl (u v : Fin 3) :
    counterexHRel (Sum.inl u) (Sum.inl v) := by rfl
@[simp] theorem counterexHRel_inr_inr (e₁ e₂ : CounterexOffDiag) :
    counterexHRel (Sum.inr e₁) (Sum.inr e₂) := by rfl
@[simp] theorem not_counterexHRel_inl_inr (u : Fin 3) (e : CounterexOffDiag) :
    ¬ counterexHRel (Sum.inl u) (Sum.inr e) := fun h ↦ by cases h
@[simp] theorem not_counterexHRel_inr_inl (e : CounterexOffDiag) (u : Fin 3) :
    ¬ counterexHRel (Sum.inr e) (Sum.inl u) := fun h ↦ by cases h

private def counterexOtherFirst : Fin 3 → Fin 3 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
private def counterexOtherSecond : Fin 3 → Fin 3 | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
private lemma counterexOtherFirst_ne (v : Fin 3) : counterexOtherFirst v ≠ v := by revert v; decide
private lemma counterexOtherSecond_ne (v : Fin 3) : counterexOtherSecond v ≠ v := by
  revert v; decide

/-- Canonical enumeration `Fin 3 ≃ counterexCore.IncomingEdge v` ordering the three incoming arrows
at `v` as the self-loop `v → v` (`0`) followed by the two off-diagonal arrows from the remaining
cells in increasing index order (`1` and `2`). -/
def counterexIncomingEquiv (v : Fin 3) : Fin 3 ≃ counterexCore.IncomingEdge v where
  toFun
    | ⟨0, _⟩ => ⟨Sum.inl v, rfl⟩
    | ⟨1, _⟩ => ⟨Sum.inr ⟨(counterexOtherFirst v, v), counterexOtherFirst_ne v⟩, rfl⟩
    | ⟨2, _⟩ => ⟨Sum.inr ⟨(counterexOtherSecond v, v), counterexOtherSecond_ne v⟩, rfl⟩
  invFun
    | ⟨Sum.inl _, _⟩ => 0
    | ⟨Sum.inr e, _⟩ => if e.1.1 = counterexOtherFirst v then 1 else 2
  left_inv c := by revert v c; decide
  right_inv := by
    rintro ⟨u | ⟨⟨a, b⟩, hne⟩, ht⟩
    · simp only [counterexCore_target_inl] at ht; subst ht; rfl
    · simp only [counterexCore_target_inr] at ht; subst ht; revert a b hne; decide

@[simp, grind =] theorem counterexIncomingEquiv_zero (v : Fin 3) :
    (counterexIncomingEquiv v 0).1 = Sum.inl v := by rfl
@[simp] private lemma counterexIncomingEquiv_one (v : Fin 3) :
    (counterexIncomingEquiv v 1).1 =
      Sum.inr ⟨(counterexOtherFirst v, v), counterexOtherFirst_ne v⟩ := by rfl
@[simp] private lemma counterexIncomingEquiv_two (v : Fin 3) :
    (counterexIncomingEquiv v 2).1 =
      Sum.inr ⟨(counterexOtherSecond v, v), counterexOtherSecond_ne v⟩ := by rfl

/-- Type consistency of `(counterexCore, ⊤, counterexHRel)`. -/
theorem isTypeConsistent_counterexCore : counterexCore.IsTypeConsistent ⊤ counterexHRel where
  incoming_equiv {v₀ v₁} _ := by
    refine ⟨(counterexIncomingEquiv v₀).symm.trans (counterexIncomingEquiv v₁), fun h ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (counterexIncomingEquiv v₀).surjective h
    revert c; exact fin3_cases (by simp) (by simp) (by simp)
  order_eq {_ _} _ := rfl
  source_rel {_ _} _ _ := trivial

/-- Five-node augmented hypernetwork adjoining two auxiliary nodes `Fin 2` coupled via all six
order-`2` permutation hyperedges to the all-to-all $S_3$-symmetric three-cell core
`counterexCore`. -/
@[expose]
def counterexNet : Hypernetwork (AugNode (Fin 3)) (AugEdge 2 CounterexEdge) :=
  counterexCore.augmented (Nat.le_succ 1)

theorem counterexNet_def : counterexNet = counterexCore.augmented (Nat.le_succ 1) := by rfl

/-- Type consistency of `(counterexNet, augVRel ⊤, augHRel counterexHRel)`. -/
theorem isTypeConsistent_counterexNet :
    counterexNet.IsTypeConsistent (augVRel ⊤) (augHRel counterexHRel) :=
  isTypeConsistent_augmented_top isTypeConsistent_counterexCore (Nat.le_succ 1)

end CounterexCarrier

/-! ### 3. Coupling-Symmetric Response Classification and $S_3$-Equivariance -/

section CounterexResponses

/-- Exchange symmetry `g (a, b, c) = g (a, c, b)` of a three-variable core node response function in
its two off-diagonal coupling inputs. -/
def IsCouplingSymmetric (g : ℝ × ℝ × ℝ → ℝ) : Prop := ∀ a b c : ℝ, g (a, b, c) = g (a, c, b)
theorem isCouplingSymmetric_def (g : ℝ × ℝ × ℝ → ℝ) :
    IsCouplingSymmetric g = ∀ a b c : ℝ, g (a, b, c) = g (a, c, b) := by rfl
@[simp, grind =] theorem isCouplingSymmetric_iff {g : ℝ × ℝ × ℝ → ℝ} :
    IsCouplingSymmetric g ↔ ∀ a b c : ℝ, g (a, b, c) = g (a, c, b) := Iff.rfl

/-- Parametric coupling-input symmetry `G ((a, b, c), lam) = G ((a, c, b), lam)` across all
parameter values `lam : ℝ`. -/
def IsParamCouplingSymmetric (G : (ℝ × ℝ × ℝ) × ℝ → ℝ) : Prop :=
  ∀ a b c lam : ℝ, G ((a, b, c), lam) = G ((a, c, b), lam)
theorem isParamCouplingSymmetric_def (G : (ℝ × ℝ × ℝ) × ℝ → ℝ) :
    IsParamCouplingSymmetric G = ∀ a b c lam : ℝ, G ((a, b, c), lam) = G ((a, c, b), lam) := by rfl
@[simp, grind =] theorem isParamCouplingSymmetric_iff {G : (ℝ × ℝ × ℝ) × ℝ → ℝ} :
    IsParamCouplingSymmetric G ↔
      ∀ a b c lam : ℝ, G ((a, b, c), lam) = G ((a, c, b), lam) := Iff.rfl

private def counterexExtract (v : Fin 3) (U : counterexCore.ScalarInput v) : ℝ × ℝ × ℝ :=
  (U (counterexIncomingEquiv v 0) ⟨0, Nat.zero_lt_one⟩,
    U (counterexIncomingEquiv v 1) ⟨0, Nat.zero_lt_one⟩,
    U (counterexIncomingEquiv v 2) ⟨0, Nat.zero_lt_one⟩)

private def counterexPushInput (v : Fin 3) (q : ℝ × ℝ × ℝ) : counterexCore.ScalarInput v :=
  fun h _ ↦
    match (counterexIncomingEquiv v).symm h with
    | ⟨0, _⟩ => q.1 | ⟨1, _⟩ => q.2.1 | ⟨2, _⟩ => q.2.2

/-- Non-parametric scalar response family on `counterexCore` induced by `g : ℝ × ℝ × ℝ → ℝ`. -/
def counterexCoreResponse (g : ℝ × ℝ × ℝ → ℝ) : counterexCore.ScalarResponseFamily :=
  fun v U ↦ g (counterexExtract v U)

/-- Parametric scalar response family on `counterexCore` induced by `G : (ℝ × ℝ × ℝ) × ℝ → ℝ`. -/
def counterexCoreParamResponse (G : (ℝ × ℝ × ℝ) × ℝ → ℝ) :
    counterexCore.ScalarParamResponseFamily :=
  fun v p ↦ G (counterexExtract v p.1, p.2)

/-- Parametric scalar vector field on `Fin 3 → ℝ` induced by `counterexCoreParamResponse G`. -/
def counterexCoreField (G : (ℝ × ℝ × ℝ) × ℝ → ℝ) (x : Fin 3 → ℝ) (lam : ℝ) : Fin 3 → ℝ :=
  counterexCore.paramScalarField (counterexCoreParamResponse G) x lam

theorem counterexCoreField_def (G : (ℝ × ℝ × ℝ) × ℝ → ℝ) (x : Fin 3 → ℝ) (lam : ℝ) :
    counterexCoreField G x lam =
      counterexCore.paramScalarField (counterexCoreParamResponse G) x lam := by rfl

@[simp, grind =] theorem counterexCoreField_zero (G : (ℝ × ℝ × ℝ) × ℝ → ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) : counterexCoreField G x lam 0 = G ((x 0, x 1, x 2), lam) := by rfl
@[simp, grind =] theorem counterexCoreField_one (G : (ℝ × ℝ × ℝ) × ℝ → ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) : counterexCoreField G x lam 1 = G ((x 1, x 0, x 2), lam) := by rfl
@[simp, grind =] theorem counterexCoreField_two (G : (ℝ × ℝ × ℝ) × ℝ → ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) : counterexCoreField G x lam 2 = G ((x 2, x 0, x 1), lam) := by rfl

private lemma fin3_perm_fix_zero (β : Equiv.Perm (Fin 3)) (h0 : β 0 = 0) :
    (β 1 = 1 ∧ β 2 = 2) ∨ (β 1 = 2 ∧ β 2 = 1) := by revert β h0; decide

private lemma incoming_pullback_extract {v w : Fin 3}
    (α : counterexCore.IncomingEdge v ≃ counterexCore.IncomingEdge w)
    (hα : ∀ h, counterexHRel h.1 (α h).1) (U : counterexCore.ScalarInput w) :
    counterexExtract v (pullbackScalarInput isTypeConsistent_counterexCore α hα U) =
      counterexExtract w U ∨
    counterexExtract v (pullbackScalarInput isTypeConsistent_counterexCore α hα U) =
      (U (counterexIncomingEquiv w 0) ⟨0, Nat.zero_lt_one⟩,
        U (counterexIncomingEquiv w 2) ⟨0, Nat.zero_lt_one⟩,
        U (counterexIncomingEquiv w 1) ⟨0, Nat.zero_lt_one⟩) := by
  have hloop : α (counterexIncomingEquiv v 0) = counterexIncomingEquiv w 0 := by
    have hrel := hα (counterexIncomingEquiv v 0)
    rcases htarget : α (counterexIncomingEquiv v 0) with ⟨u | e, ht⟩
    · simp only [counterexCore_target_inl] at ht; subst ht; rfl
    · rw [htarget, counterexIncomingEquiv_zero] at hrel
      exact False.elim (not_counterexHRel_inl_inr v e hrel)
  let β : Equiv.Perm (Fin 3) :=
    (counterexIncomingEquiv v).trans (α.trans (counterexIncomingEquiv w).symm)
  have hβ0 : β 0 = 0 := by simp [β, hloop]
  have hα_c : ∀ c : Fin 3, α (counterexIncomingEquiv v c) = counterexIncomingEquiv w (β c) :=
    fun c ↦ by simp [β]
  have hcast : ∀ (e₁ e₂ : counterexCore.IncomingEdge w) (_ : e₁ = e₂)
      (hm : 1 = counterexCore.order e₁.1),
      U e₁ (Fin.cast hm ⟨0, Nat.zero_lt_one⟩) = U e₂ ⟨0, Nat.zero_lt_one⟩ := by
    rintro _ _ rfl _; rfl
  rcases fin3_perm_fix_zero β hβ0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; simp only [counterexExtract, pullbackScalarInput_apply]
    exact Prod.ext (hcast _ _ hloop _)
      (Prod.ext (hcast _ _ ((hα_c 1).trans (congr_arg _ h1)) _)
        (hcast _ _ ((hα_c 2).trans (congr_arg _ h2)) _))
  · right; simp only [counterexExtract, pullbackScalarInput_apply]
    exact Prod.ext (hcast _ _ hloop _)
      (Prod.ext (hcast _ _ ((hα_c 1).trans (congr_arg _ h1)) _)
        (hcast _ _ ((hα_c 2).trans (congr_arg _ h2)) _))

/-- Bijection symmetry of `counterexCoreResponse g` from `IsCouplingSymmetric g`. -/
theorem isScalarSymmetricResponse_counterexCoreResponse {g : ℝ × ℝ × ℝ → ℝ}
    (hg : IsCouplingSymmetric g) :
    counterexCore.IsScalarSymmetricResponse ⊤ counterexHRel
      isTypeConsistent_counterexCore (counterexCoreResponse g) := by
  rw [isScalarSymmetricResponse_iff]; intro v w _ α hα U
  change g (counterexExtract w U) =
    g (counterexExtract v (pullbackScalarInput isTypeConsistent_counterexCore α hα U))
  rcases incoming_pullback_extract α hα U with heq | hswap
  · rw [heq]
  · rw [hswap, counterexExtract, hg]

/-- Bijection symmetry of `counterexCoreParamResponse G` from `IsParamCouplingSymmetric G`. -/
theorem isParamScalarSymmetricResponse_counterexCoreParamResponse
    {G : (ℝ × ℝ × ℝ) × ℝ → ℝ} (hG : IsParamCouplingSymmetric G) :
    counterexCore.IsParamScalarSymmetricResponse ⊤ counterexHRel
      isTypeConsistent_counterexCore (counterexCoreParamResponse G) := by
  rw [isParamScalarSymmetricResponse_iff]; intro v w hvw α hα U lam
  exact isScalarSymmetricResponse_iff.mp
    (isScalarSymmetricResponse_counterexCoreResponse (g := fun q ↦ G (q, lam))
      (isCouplingSymmetric_iff.mpr fun a b c ↦ hG a b c lam)) hvw α hα U

/-- Joint `ContDiff ℝ ∞` smoothness of `counterexCoreParamResponse G` from `ContDiff ℝ ∞ G`. -/
theorem isSmoothParamScalarResponse_counterexCoreParamResponse
    {G : (ℝ × ℝ × ℝ) × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    counterexCore.IsSmoothParamScalarResponse (counterexCoreParamResponse G) := by
  classical
  rw [isSmoothParamScalarResponse_iff]; intro v
  have hex : ∀ c : Fin 3, ContDiff ℝ ∞
      (fun p : counterexCore.ScalarInput v × ℝ ↦
        p.1 (counterexIncomingEquiv v c) ⟨0, Nat.zero_lt_one⟩) :=
    fun c ↦ (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
      ((contDiff_apply ℝ (fun e : counterexCore.IncomingEdge v ↦
        Fin (counterexCore.order e.1) → ℝ) (counterexIncomingEquiv v c)).comp contDiff_fst)
  exact hG.comp (((hex 0).prodMk ((hex 1).prodMk (hex 2))).prodMk contDiff_snd)

/-- Smoothness and coupling symmetry of `G` make `counterexCoreField G` an admissible parametric
scalar vector field on `counterexCore`. -/
theorem isAdmissibleParamScalarField_counterexCoreField
    {G : (ℝ × ℝ × ℝ) × ℝ → ℝ} (hG_sym : IsParamCouplingSymmetric G) (hG_cd : ContDiff ℝ ∞ G) :
    counterexCore.IsAdmissibleParamScalarField ⊤ counterexHRel
      isTypeConsistent_counterexCore (counterexCoreField G) :=
  ⟨counterexCoreParamResponse G,
    isParamScalarSymmetricResponse_counterexCoreParamResponse hG_sym,
    isSmoothParamScalarResponse_counterexCoreParamResponse hG_cd, rfl⟩

/-- Complete characterization of admissible parametric scalar vector fields on `counterexCore` in
terms of smooth coupling-symmetric functions `G : (ℝ × ℝ × ℝ) × ℝ → ℝ`. -/
theorem isAdmissibleParamScalarField_counterexCore_iff
    {f : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)} :
    counterexCore.IsAdmissibleParamScalarField ⊤ counterexHRel
      isTypeConsistent_counterexCore f ↔
    ∃ G : (ℝ × ℝ × ℝ) × ℝ → ℝ,
      IsParamCouplingSymmetric G ∧ ContDiff ℝ ∞ G ∧ f = counterexCoreField G := by
  classical
  constructor
  · rintro ⟨Φ, hsym, hsmooth, rfl⟩
    let G : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun p ↦ Φ 0 (counterexPushInput 0 p.1, p.2)
    have hpush_cd : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ counterexPushInput 0 p.1) := by
      refine contDiff_pi.mpr fun h ↦ contDiff_pi.mpr fun _ ↦ ?_
      dsimp only [counterexPushInput]
      rcases (counterexIncomingEquiv 0).symm h with ⟨_ | _ | _ | n, hn⟩
      · exact contDiff_fst.comp contDiff_fst
      · exact contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
      · exact contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
      · omega
    have hG_cd : ContDiff ℝ ∞ G := (hsmooth.contDiff 0).comp (hpush_cd.prodMk contDiff_snd)
    have hG_sym : IsParamCouplingSymmetric G := by
      rw [isParamCouplingSymmetric_iff]; intro a b c lam
      let swap12 : Equiv.Perm (Fin 3) :=
        { toFun := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
          invFun := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
          left_inv := fun x ↦ by revert x; decide
          right_inv := fun x ↦ by revert x; decide }
      let αswap : counterexCore.IncomingEdge 0 ≃ counterexCore.IncomingEdge 0 :=
        (counterexIncomingEquiv 0).symm.trans (swap12.trans (counterexIncomingEquiv 0))
      have hαswap : ∀ h, counterexHRel h.1 (αswap h).1 := fun h ↦ by
        obtain ⟨c₀, rfl⟩ := (counterexIncomingEquiv 0).surjective h
        revert c₀; exact fin3_cases (by simp [αswap, swap12]) (by simp [αswap, swap12])
          (by simp [αswap, swap12])
      have hpull : pullbackScalarInput isTypeConsistent_counterexCore αswap hαswap
          (counterexPushInput 0 (a, b, c)) = counterexPushInput 0 (a, c, b) := by
        funext h i; obtain ⟨c₀, rfl⟩ := (counterexIncomingEquiv 0).surjective h
        rcases i with ⟨_ | n, hi⟩
        · revert c₀ hi; exact fin3_cases (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        · change n + 1 < 1 at hi; omega
      have heq := isParamScalarSymmetricResponse_iff.mp hsym trivial αswap hαswap
        (counterexPushInput 0 (a, b, c)) lam
      dsimp only [G]; rw [← hpull]; exact heq
    refine ⟨G, hG_sym, hG_cd, ?_⟩
    ext x lam w
    let αw : counterexCore.IncomingEdge 0 ≃ counterexCore.IncomingEdge w :=
      (counterexIncomingEquiv 0).symm.trans (counterexIncomingEquiv w)
    have hαw : ∀ h, counterexHRel h.1 (αw h).1 := fun h ↦ by
      obtain ⟨c₀, rfl⟩ := (counterexIncomingEquiv 0).surjective h
      revert c₀; exact fin3_cases (by simp [αw]) (by simp [αw]) (by simp [αw])
    let Uw : counterexCore.ScalarInput w := fun h ↦ counterexCore.scalarEdgeState x h.1
    have hpull_w : pullbackScalarInput isTypeConsistent_counterexCore αw hαw Uw =
        counterexPushInput 0 (counterexExtract w Uw) := by
      funext h i; obtain ⟨c₀, rfl⟩ := (counterexIncomingEquiv 0).surjective h
      rcases i with ⟨_ | n, hi⟩
      · revert c₀ hi; exact fin3_cases (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · change n + 1 < 1 at hi; omega
    have heq := isParamScalarSymmetricResponse_iff.mp hsym (v := 0) (w := w)
      trivial αw hαw Uw lam
    change Φ w (Uw, lam) = G (counterexExtract w Uw, lam)
    dsimp only [G]; rw [← hpull_w]; exact heq
  · rintro ⟨G, hG_sym, hG_cd, rfl⟩
    exact isAdmissibleParamScalarField_counterexCoreField hG_sym hG_cd

private def permIncomingEquiv (σ : Equiv.Perm (Fin 3)) (v : Fin 3) :
    counterexCore.IncomingEdge v ≃ counterexCore.IncomingEdge (σ v) where
  toFun
    | ⟨Sum.inl u, hu⟩ => ⟨Sum.inl (σ u), congr_arg σ hu⟩
    | ⟨Sum.inr e, he⟩ => ⟨Sum.inr ⟨(σ e.1.1, σ e.1.2), σ.injective.ne e.2⟩, congr_arg σ he⟩
  invFun
    | ⟨Sum.inl u, hu⟩ => ⟨Sum.inl (σ.symm u), σ.symm_apply_eq.mpr hu⟩
    | ⟨Sum.inr e, he⟩ =>
        ⟨Sum.inr ⟨(σ.symm e.1.1, σ.symm e.1.2), σ.symm.injective.ne e.2⟩,
          σ.symm_apply_eq.mpr he⟩
  left_inv | ⟨Sum.inl _, _⟩ => by ext1; simp | ⟨Sum.inr _, _⟩ => by ext1; simp
  right_inv | ⟨Sum.inl _, _⟩ => by ext1; simp | ⟨Sum.inr _, _⟩ => by ext1; simp

private lemma counterexHRel_permIncomingEquiv (σ : Equiv.Perm (Fin 3)) (v : Fin 3)
    (h : counterexCore.IncomingEdge v) :
    counterexHRel h.1 (permIncomingEquiv σ v h).1 := by
  rcases h with ⟨u | e, _⟩ <;> [exact counterexHRel_inl_inl _ _; exact counterexHRel_inr_inr _ _]

/-- Every bijection-symmetric scalar response family on `counterexCore` induces an $S_3$-equivariant
vector field on `Fin 3 → ℝ`. -/
theorem scalarField_counterexCore_comp_perm {F : counterexCore.ScalarResponseFamily}
    (hF : counterexCore.IsScalarSymmetricResponse ⊤ counterexHRel
      isTypeConsistent_counterexCore F)
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    counterexCore.scalarField F (x ∘ σ) = counterexCore.scalarField F x ∘ σ := by
  ext v
  have hsym := hF.bijection_symmetry (v := v) (w := σ v) trivial
    (permIncomingEquiv σ v) (counterexHRel_permIncomingEquiv σ v) x
  have hsrc : (fun (h₁ : counterexCore.IncomingEdge v) (i : Fin (counterexCore.order h₁.1)) ↦
      counterexCore.scalarEdgeState x (permIncomingEquiv σ v h₁).1
        (i.cast (isTypeConsistent_counterexCore.order_eq
          (counterexHRel_permIncomingEquiv σ v h₁)))) =
      fun h₁ ↦ counterexCore.scalarEdgeState (x ∘ σ) h₁.1 := by
    funext h₁ i; rcases h₁ with ⟨u | e, _⟩ <;> rfl
  rw [Function.comp_apply, scalarField_apply, scalarField_apply, hsym, hsrc]

/-- Every smooth admissible scalar vector field `f` on `counterexCore` is $S_3$-equivariant:
`f (x ∘ σ) = f x ∘ σ` for all `σ : Equiv.Perm (Fin 3)`. -/
theorem isAdmissibleScalarField_counterexCore_equivariant {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : counterexCore.IsAdmissibleScalarField ⊤ counterexHRel isTypeConsistent_counterexCore f)
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    f (x ∘ σ) = f x ∘ σ := by
  rcases isAdmissibleScalarField_iff.mp hf with ⟨F, hsym, _, rfl⟩
  exact scalarField_counterexCore_comp_perm hsym σ x

/-- Every coupling-symmetric `G` induces an $S_3$-equivariant parametric core vector field
`counterexCoreField G`. -/
theorem counterexCoreField_comp_perm {G : (ℝ × ℝ × ℝ) × ℝ → ℝ}
    (hG : IsParamCouplingSymmetric G) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (lam : ℝ) :
    counterexCoreField G (x ∘ σ) lam = counterexCoreField G x lam ∘ σ :=
  scalarField_counterexCore_comp_perm
    (isParamScalarSymmetricResponse_counterexCoreParamResponse hG lam) σ x

end CounterexResponses

/-! ### 4. Robust Partial-Synchrony Subspaces and Open-Dense Non-Reluctance -/

section CounterexNonReluctance

/-- Two-cluster partition relation on `Fin 3` generated by the transposition `Equiv.swap i j`,
cutting out the axial partial-synchrony subspace `{x : Fin 3 → ℝ | x i = x j}`. -/
def pairSyncRel (i j : Fin 3) : Setoid (Fin 3) where
  r u w := u = w ∨ u = Equiv.swap i j w
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun hsw ↦
        Or.inr (by rw [hsw, Equiv.swap_apply_self])
      trans := fun h₁ h₂ ↦ by
        rcases h₁ with rfl | rfl
        · exact h₂
        · rcases h₂ with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Equiv.swap_apply_self i j _) }

/-- Membership in `polysynchronySubspace (Fin 3) (pairSyncRel i j)` is equivalent to equality of
coordinates `x i = x j`. -/
theorem mem_polysynchronySubspace_pairSyncRel_iff {i j : Fin 3} {x : Fin 3 → ℝ} :
    x ∈ polysynchronySubspace (Fin 3) (pairSyncRel i j) ↔ x i = x j := by
  rw [mem_polysynchronySubspace_iff]
  refine ⟨fun h ↦ h (Or.inr (Equiv.swap_apply_right i j).symm), ?_⟩
  rintro hxij u w (rfl | rfl)
  · rfl
  · by_cases hwi : w = i
    · subst hwi; rw [Equiv.swap_apply_left, hxij]
    · by_cases hwj : w = j
      · subst hwj; rw [Equiv.swap_apply_right, hxij]
      · rw [Equiv.swap_apply_of_ne_of_ne hwi hwj]

/-- Every axial partial-synchrony partition `pairSyncRel i j` (`{x : Fin 3 → ℝ | x i = x j}`) is a
robust synchrony subspace of the all-to-all $S_3$-symmetric core `counterexCore`. -/
theorem isRobustSynchrony_counterexCore_pairSyncRel (i j : Fin 3) :
    counterexCore.IsRobustSynchrony ⊤ counterexHRel
      isTypeConsistent_counterexCore (pairSyncRel i j) := by
  rw [isRobustSynchrony_iff]
  refine ⟨fun _ _ _ ↦ trivial, fun f hf x hx ↦ ?_⟩
  rw [mem_polysynchronySubspace_pairSyncRel_iff] at hx ⊢
  have hcomp : x ∘ Equiv.swap i j = x := by
    ext w
    by_cases hwi : w = i
    · subst hwi; simp [hx]
    · by_cases hwj : w = j
      · subst hwj; simp [hx]
      · simp [Equiv.swap_apply_of_ne_of_ne hwi hwj]
  have heq := congr_fun (isAdmissibleScalarField_counterexCore_equivariant hf (Equiv.swap i j) x) j
  rw [hcomp, Function.comp_apply, Equiv.swap_apply_right] at heq
  exact heq.symm

/-- Augmented partial-synchrony partition on `AugNode (Fin 3)` pairing `pairSyncRel i j` on the
core (`x i = x j`) with full auxiliary synchrony `⊤` on `Fin 2` (`y 0 = y 1`). -/
def augPairSyncRel (i j : Fin 3) : Setoid (AugNode (Fin 3)) where
  r | Sum.inl u, Sum.inl w => pairSyncRel i j u w | Sum.inr _, Sum.inr _ => True
    | Sum.inl _, Sum.inr _ => False | Sum.inr _, Sum.inl _ => False
  iseqv :=
    { refl := by rintro (u | _) <;> [exact (pairSyncRel i j).refl' u; trivial]
      symm := by rintro (u | _) (w | _) h <;>
        first | exact (pairSyncRel i j).symm' h | exact False.elim h | trivial
      trans := by rintro (u | _) (v | _) (w | _) h₁ h₂ <;>
        first | exact (pairSyncRel i j).trans' h₁ h₂ | exact False.elim h₁ |
          exact False.elim h₂ | trivial }

/-- Membership in `polysynchronySubspace (AugNode (Fin 3)) (augPairSyncRel i j)` is equivalent to
core pair synchrony `z (Sum.inl i) = z (Sum.inl j)` paired with auxiliary synchrony
`z (Sum.inr 0) = z (Sum.inr 1)`. -/
theorem mem_polysynchronySubspace_augPairSyncRel_iff {i j : Fin 3}
    {z : AugNode (Fin 3) → ℝ} :
    z ∈ polysynchronySubspace (AugNode (Fin 3)) (augPairSyncRel i j) ↔
      z (Sum.inl i) = z (Sum.inl j) ∧ z (Sum.inr 0) = z (Sum.inr 1) := by
  rw [mem_polysynchronySubspace_iff]
  refine ⟨fun hz ↦ ⟨@hz (Sum.inl i) (Sum.inl j) (Or.inr (Equiv.swap_apply_right i j).symm),
    @hz (Sum.inr 0) (Sum.inr 1) trivial⟩, ?_⟩
  rintro ⟨hx, hy⟩ (u | s) (w | t) hrel
  · exact mem_polysynchronySubspace_iff.mp
      ((mem_polysynchronySubspace_pairSyncRel_iff (x := fun c ↦ z (Sum.inl c))).mpr hx) hrel
  · exact False.elim hrel
  · exact False.elim hrel
  · revert s t hrel
    exact fin2_cases (fin2_cases (fun _ ↦ rfl) (fun _ ↦ hy))
      (fin2_cases (fun _ ↦ hy.symm) (fun _ ↦ rfl))

/-- For every distinct pair `i ≠ j` in `Fin 3`, `{z | z (Sum.inl i) = z (Sum.inl j) ∧
z (Sum.inr 0) = z (Sum.inr 1)}` is a robust synchrony subspace of `counterexNet`. -/
theorem isRobustSynchrony_counterexNet_augPairSyncRel {i j : Fin 3} (hij : i ≠ j) :
    counterexNet.IsRobustSynchrony (augVRel ⊤) (augHRel counterexHRel)
      isTypeConsistent_counterexNet (augPairSyncRel i j) := by
  rw [isRobustSynchrony_iff]
  refine ⟨?_, fun f hf z hz ↦ ?_⟩
  · rintro (u | s) (w | t) h
    · exact augVRel_inl_inl.mpr trivial
    · exact False.elim h
    · exact False.elim h
    · exact augVRel_inr_inr ⊤ s t
  · obtain ⟨G, F, hG_sym, hG_cd, hF_sym, _, rfl⟩ :=
      (exists_eq_augScalarField_of_isAdmissibleScalarField isTypeConsistent_counterexCore
        (Nat.le_succ 1) (fun _ _ ↦ trivial)).mp hf
    rw [mem_polysynchronySubspace_augPairSyncRel_iff] at hz ⊢
    let x : Fin 3 → ℝ := fun v ↦ z (Sum.inl v)
    let y : Fin 2 → ℝ := fun s ↦ z (Sum.inr s)
    have hz_eq : z = Sum.elim x y := by ext (v | s) <;> rfl
    rw [hz_eq]
    refine ⟨?_, ?_⟩
    · rw [augScalarField_inl, augScalarField_inl]
      exact mem_polysynchronySubspace_pairSyncRel_iff.mp
        ((isRobustSynchrony_iff.mp (isRobustSynchrony_counterexCore_pairSyncRel i j)).2
          (counterexCore.scalarField G) ⟨G, hG_sym, hG_cd, rfl⟩ x
          (mem_polysynchronySubspace_pairSyncRel_iff.mpr hz.1))
    · rw [augScalarField_inr_zero, augScalarField_inr_one]
      have hy01 : y 1 = y 0 := hz.2.symm
      rw [hy01]
      exact evenSlice_eq_evalOdd_of_eq (Nat.le_succ 1) (hF_sym (y 0)) ⟨i, j, hij, hz.1⟩

/-- Open-dense nondegeneracy set `{J : AuxJetSpace 2 1 | eval J (auxJetLinearPoly 2 1) ≠ 0}` of
degree-`1` auxiliary jets with nonzero vertical derivative $\partial_Y F(0, 0, 0) \ne 0$. -/
def counterexGenericJetSet : Set (AuxJetSpace 2 1) :=
  {J : AuxJetSpace 2 1 | MvPolynomial.eval J (auxJetLinearPoly 2 1) ≠ 0}
theorem counterexGenericJetSet_def :
    counterexGenericJetSet =
      {J : AuxJetSpace 2 1 | MvPolynomial.eval J (auxJetLinearPoly 2 1) ≠ 0} := by rfl
@[simp, grind =] theorem mem_counterexGenericJetSet_iff {J : AuxJetSpace 2 1} :
    J ∈ counterexGenericJetSet ↔ MvPolynomial.eval J (auxJetLinearPoly 2 1) ≠ 0 := Iff.rfl

/-- `trigSliceAuxResponse` is an admissible auxiliary response function for `k = 2`. -/
theorem isAdmissibleAuxResponse_trigSliceAuxResponse :
    IsAdmissibleAuxResponse 2 trigSliceAuxResponse :=
  isAdmissibleAuxResponse_iff.mpr
    ⟨contDiff_trigSliceAuxResponse, trigSliceAuxResponse_zero,
      isHalfPermInvariant_trigSliceAuxResponse⟩

/-- The `1`-jet of `trigSliceAuxResponse` lies in `counterexGenericJetSet` (`a = -5 ≠ 0`). -/
theorem auxJetExtract_trigSliceAuxResponse_mem_counterexGenericJetSet :
    auxJetExtract 2 1 trigSliceAuxResponse ∈ counterexGenericJetSet := by
  rw [mem_counterexGenericJetSet_iff, eval_auxJetLinearPoly,
    auxJetLinearCoeff_extract (le_refl 1) isAdmissibleAuxResponse_trigSliceAuxResponse,
    deriv_trigSliceAuxResponse_zero]
  norm_num

/-- `counterexGenericJetSet` is both open and dense in `AuxJetSpace 2 1`. -/
theorem isOpen_and_dense_counterexGenericJetSet :
    IsOpen counterexGenericJetSet ∧ Dense counterexGenericJetSet :=
  ⟨isOpen_mvPoly_eval_ne_zero (auxJetLinearPoly 2 1),
    dense_mvPoly_eval_ne_zero ⟨auxJetExtract 2 1 trigSliceAuxResponse,
      auxJetExtract_trigSliceAuxResponse_mem_counterexGenericJetSet⟩⟩

/-- **Open-dense non-reluctance theorem on `counterexNet`**: `counterexGenericJetSet` is open and
dense in `AuxJetSpace 2 1`, and for every admissible auxiliary response `F` with
`auxJetExtract 2 1 F ∈ counterexGenericJetSet`, every parametric core response `G` on
`counterexCore`, and every local steady-state branch `Sum.elim (x lam) (y lam)` of
`augParamScalarField counterexCore (Nat.le_succ 1) id G F` tending to `0` whose core component
`x(lam)` is partially synchronous, the auxiliary coordinates satisfy `y · 0 =ᶠ[𝓝[>] 0] y · 1` and
admit no positive asymptotic power splitting. -/
theorem counterexNet_open_dense_aux_sync_of_partiallySync :
    IsOpen counterexGenericJetSet ∧ Dense counterexGenericJetSet ∧
    ∀ (F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ),
      IsAdmissibleAuxResponse 2 F → auxJetExtract 2 1 F ∈ counterexGenericJetSet →
      ∀ (G : counterexCore.ScalarParamResponseFamily)
        (x : ℝ → Fin 3 → ℝ) (y : ℝ → Fin 2 → ℝ),
        Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0) →
        Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0) →
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          augParamScalarField counterexCore (Nat.le_succ 1) id G F
            (Sum.elim (x lam) (y lam)) lam = 0) →
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), ∃ i j : Fin 3, i ≠ j ∧ x lam i = x lam j) →
        (fun lam ↦ y lam 0) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ y lam 1) ∧
        ¬ ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) p := by
  refine ⟨isOpen_and_dense_counterexGenericJetSet.1, isOpen_and_dense_counterexGenericJetSet.2,
    fun F hF hJ G x y hx0 hy0 hbranch hsync ↦ ?_⟩
  have ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 := by
    rw [← auxJetLinearCoeff_extract (le_refl 1) hF, ← eval_auxJetLinearPoly]
    exact mem_counterexGenericJetSet_iff.mp hJ
  exact eventually_aux_eq_of_partiallySync_augmented counterexCore (Nat.le_succ 1) G
    hF ha hx0 hy0 hbranch hsync

end CounterexNonReluctance

/-! ### 5. Concrete Intended-Domain Axial Realization on `counterexNet` -/

section CounterexRealization

/-- Smooth coupling-symmetric polynomial core response on `counterexCore` realizing a transcritical
$S_3$-equivariant steady-state bifurcation into the three axial subspaces `{x_i = x_j}`:
$$G((a, b, c), \lambda) = -(a + b + c) + \lambda(2a - b - c) + (2a - b - c)^2
  - \frac{(2b - a - c)^2 + (2c - a - b)^2}{2}.$$ -/
noncomputable def counterexWitnessG (p : (ℝ × ℝ × ℝ) × ℝ) : ℝ :=
  -(p.1.1 + p.1.2.1 + p.1.2.2) + p.2 * (2 * p.1.1 - p.1.2.1 - p.1.2.2) +
    (2 * p.1.1 - p.1.2.1 - p.1.2.2) ^ 2 -
    ((2 * p.1.2.1 - p.1.1 - p.1.2.2) ^ 2 + (2 * p.1.2.2 - p.1.1 - p.1.2.1) ^ 2) / 2

theorem counterexWitnessG_def (a b c lam : ℝ) :
    counterexWitnessG ((a, b, c), lam) =
      -(a + b + c) + lam * (2 * a - b - c) + (2 * a - b - c) ^ 2 -
        ((2 * b - a - c) ^ 2 + (2 * c - a - b) ^ 2) / 2 := by rfl

/-- Joint `ContDiff ℝ ∞` smoothness of `counterexWitnessG`. -/
theorem contDiff_counterexWitnessG : ContDiff ℝ ∞ counterexWitnessG := by
  unfold counterexWitnessG; fun_prop

/-- Coupling-input exchange symmetry of `counterexWitnessG`. -/
theorem isParamCouplingSymmetric_counterexWitnessG :
    IsParamCouplingSymmetric counterexWitnessG := by
  rw [isParamCouplingSymmetric_iff]; intro a b c lam
  rw [counterexWitnessG_def, counterexWitnessG_def]; ring

/-- Explicit admissible five-node parametric scalar vector field on `counterexNet` pairing
`counterexWitnessG` on the $S_3$-symmetric core with `trigSliceAuxResponse` on the auxiliary
nodes. -/
noncomputable def counterexWitnessField :
    (AugNode (Fin 3) → ℝ) → ℝ → (AugNode (Fin 3) → ℝ) :=
  augParamScalarField counterexCore (Nat.le_succ 1) id
    (counterexCoreParamResponse counterexWitnessG) trigSliceAuxResponse

theorem counterexWitnessField_def :
    counterexWitnessField =
      augParamScalarField counterexCore (Nat.le_succ 1) id
        (counterexCoreParamResponse counterexWitnessG) trigSliceAuxResponse := by rfl

/-- `counterexWitnessField` is an admissible parametric scalar vector field on `counterexNet`. -/
theorem isAdmissibleParamScalarField_counterexWitnessField :
    counterexNet.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel counterexHRel)
      isTypeConsistent_counterexNet counterexWitnessField :=
  isAdmissibleParamScalarField_augParamScalarField isTypeConsistent_counterexCore (Nat.le_succ 1)
    (fun _ _ ↦ trivial)
    (isParamScalarSymmetricResponse_counterexCoreParamResponse
      isParamCouplingSymmetric_counterexWitnessG)
    (isSmoothParamScalarResponse_counterexCoreParamResponse contDiff_counterexWitnessG)
    isHalfPermInvariant_trigSliceAuxResponse contDiff_trigSliceAuxResponse

/-- Explicit partially synchronous axial core branch
$x(\lambda) = (\frac{2}{9}\lambda, \frac{2}{9}\lambda, -\frac{4}{9}\lambda)$ bifurcating from the
origin in `polysynchronySubspace (Fin 3) (pairSyncRel 0 1)`. -/
noncomputable def counterexAxialCore (lam : ℝ) : Fin 3 → ℝ :=
  ![(2 / 9) * lam, (2 / 9) * lam, -(4 / 9) * lam]

@[simp, grind =] theorem counterexAxialCore_zero (lam : ℝ) :
    counterexAxialCore lam 0 = (2 / 9) * lam := by rfl
@[simp, grind =] theorem counterexAxialCore_one (lam : ℝ) :
    counterexAxialCore lam 1 = (2 / 9) * lam := by rfl
@[simp, grind =] theorem counterexAxialCore_two (lam : ℝ) :
    counterexAxialCore lam 2 = -(4 / 9) * lam := by rfl

/-- Explicit five-node axial steady-state branch on `counterexNet` lifting `counterexAxialCore` via
`trigEquilY`. -/
noncomputable def counterexAxialBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (counterexAxialCore lam) (trigEquilY (counterexAxialCore lam) lam)

theorem counterexAxialBranch_def (lam : ℝ) :
    counterexAxialBranch lam =
      Sum.elim (counterexAxialCore lam) (trigEquilY (counterexAxialCore lam) lam) := by rfl

/-- `counterexAxialCore` and all of its $S_3$-permuted conjugates `counterexAxialCore lam ∘ σ` are
exact equilibria of `counterexCoreField counterexWitnessG` for every `lam : ℝ`. -/
theorem counterexCoreField_counterexAxialCore_comp_perm (σ : Equiv.Perm (Fin 3)) (lam : ℝ) :
    counterexCoreField counterexWitnessG (counterexAxialCore lam ∘ σ) lam = 0 := by
  have hbase : counterexCoreField counterexWitnessG (counterexAxialCore lam) lam = 0 := by
    ext i; revert i
    exact fin3_cases
      (by rw [counterexCoreField_zero, counterexWitnessG_def]; simp; ring)
      (by rw [counterexCoreField_one, counterexWitnessG_def]; simp; ring)
      (by rw [counterexCoreField_two, counterexWitnessG_def]; simp; ring)
  rw [counterexCoreField_comp_perm isParamCouplingSymmetric_counterexWitnessG σ
    (counterexAxialCore lam) lam, hbase]; rfl

private lemma isBigO_trigKernel_sub_linear (c : ℝ) :
    (fun lam : ℝ ↦ trigKernel (c * lam) - c * lam) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (2 : ℝ)) := by
  have hlin : (fun lam : ℝ ↦ c * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
    ((isBigO_refl (fun lam : ℝ ↦ lam ^ (1 : ℝ)) (𝓝[>] 0)).const_mul_left c).congr'
      (eventually_mem_nhdsWithin.mono fun _ _ ↦ by simp [Real.rpow_one]) EventuallyEq.rfl
  have hrem3 : (fun lam : ℝ ↦ trigKernel (c * lam) - (c * lam - (c * lam) ^ 2 / 2)) =O[𝓝[>] 0]
      (fun lam ↦ lam ^ (2 : ℝ)) := by
    refine (trigKernel_sub_quad_isBigO zero_lt_one hlin).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds one_pos)] with
      lam (hpos : 0 < lam) (hlt1 : lam < 1)
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le (by norm_num)
  have hsq : (fun lam : ℝ ↦ -((c * lam) ^ 2 / 2)) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (2 : ℝ)) :=
    ((isBigO_refl (fun lam : ℝ ↦ lam ^ (2 : ℝ)) (𝓝[>] 0)).const_mul_left (-(c ^ 2 / 2))).congr'
      (eventually_mem_nhdsWithin.mono fun lam _ ↦ by dsimp only; rw [Real.rpow_two]; ring)
      EventuallyEq.rfl
  exact (hrem3.add hsq).congr_left fun _ ↦ by ring

private lemma isLittleO_rpow_two_one :
    (fun lam : ℝ ↦ lam ^ (2 : ℝ)) =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) := by
  refine isLittleO_of_tendsto'
    (eventually_mem_nhdsWithin.mono fun _ hlam h0 ↦
      absurd h0 (Real.rpow_pos_of_pos hlam 1).ne') ?_
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun lam (hlam : 0 < lam) ↦ by
      dsimp only [id]; rw [Real.rpow_two, Real.rpow_one, sq, mul_div_cancel_right₀ lam hlam.ne'])

/-- Joint intended-domain realization on `counterexNet`: `counterexWitnessField` is smooth and
admissible with generic auxiliary `1`-jet (`auxJetExtract 2 1 trigSliceAuxResponse ∈
counterexGenericJetSet`), and `counterexAxialBranch` is an exact steady-state branch tending to `0`
that genuinely breaks full core synchrony at linear order $O(\lambda)$ ($x_0 - x_2 \sim \lambda^1$)
while remaining partially synchronous ($x_0 = x_1$), driving both auxiliary coordinates at nonzero
linear order $O(\lambda)$ ($y_0 \sim \lambda^1$, $y_1 \sim \lambda^1$) with `y_0(lam) = y_1(lam)`
identically for all `lam : ℝ` (so no reluctant synchrony-breaking occurs). -/
theorem counterexAxialBranch_nonReluctant :
    counterexNet.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel counterexHRel)
      isTypeConsistent_counterexNet counterexWitnessField ∧
    auxJetExtract 2 1 trigSliceAuxResponse ∈ counterexGenericJetSet ∧
    (∀ lam : ℝ, counterexWitnessField (counterexAxialBranch lam) lam = 0) ∧
    Tendsto counterexAxialCore (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun lam ↦ trigEquilY (counterexAxialCore lam) lam) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ lam : ℝ, counterexAxialCore lam ∈ polysynchronySubspace (Fin 3) (pairSyncRel 0 1)) ∧
    HasAsymptoticPower (fun lam ↦ counterexAxialCore lam 0 - counterexAxialCore lam 2) 1 ∧
    ¬ IsFullySyncBreaking counterexAxialCore ∧
    HasAsymptoticPower (fun lam ↦ trigEquilY (counterexAxialCore lam) lam 0) 1 ∧
    (∀ lam : ℝ,
      trigEquilY (counterexAxialCore lam) lam 0 = trigEquilY (counterexAxialCore lam) lam 1) ∧
    ¬ ∃ p > (0 : ℝ), HasAsymptoticPower
      (fun lam ↦ trigEquilY (counterexAxialCore lam) lam 0 -
        trigEquilY (counterexAxialCore lam) lam 1) p := by
  have hcore_eq : ∀ lam : ℝ,
      counterexCore.paramScalarField (counterexCoreParamResponse counterexWitnessG)
        (counterexAxialCore lam) lam = 0 := fun lam ↦ by
    simpa [counterexCoreField_def] using
      counterexCoreField_counterexAxialCore_comp_perm (Equiv.refl (Fin 3)) lam
  have haug_eq : ∀ lam : ℝ, counterexWitnessField (counterexAxialBranch lam) lam = 0 :=
    fun lam ↦ (isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
      (isSmoothParamScalarResponse_counterexCoreParamResponse contDiff_counterexWitnessG)
      (hcore_eq lam)).1
  have hx_cont : Continuous counterexAxialCore :=
    continuous_pi (fin3_cases (continuous_const.mul continuous_id)
      (continuous_const.mul continuous_id) (continuous_const.mul continuous_id))
  have hx0_at : counterexAxialCore 0 = 0 := by
    ext i; revert i; exact fin3_cases (by simp) (by simp) (by simp)
  have hx_tend : Tendsto counterexAxialCore (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hx0_at] using (hx_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy0_cont : Continuous (fun lam ↦ trigEquilY0 (counterexAxialCore lam) lam) := by
    have hc : ContDiff ℝ ∞ (fun lam : ℝ ↦ trigEquilY0 (counterexAxialCore lam) lam) := by
      simp_rw [trigEquilY0_def, counterexAxialCore_zero, counterexAxialCore_one,
        counterexAxialCore_two]
      have hk := contDiff_trigKernel; fun_prop
    exact hc.continuous
  have hy_eq : ∀ lam : ℝ,
      trigEquilY (counterexAxialCore lam) lam 0 = trigEquilY (counterexAxialCore lam) lam 1 :=
    fun lam ↦ by
      simp only [trigEquilY_zero_apply, trigEquilY_one_apply, trigEquilY0_def, trigEquilY1_def,
        counterexAxialCore_zero, counterexAxialCore_one, counterexAxialCore_two]; ring_nf
  have hy_tend : Tendsto (fun lam ↦ trigEquilY (counterexAxialCore lam) lam)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hy0_zero : trigEquilY0 (counterexAxialCore 0) 0 = 0 := by simp [trigEquilY0_def]
    have ht0 : Tendsto (fun lam ↦ trigEquilY (counterexAxialCore lam) lam 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [hy0_zero] using (hy0_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_pi_nhds.mpr (fin2_cases ht0 (ht0.congr fun lam ↦ hy_eq lam))
  have hx_diff02 : HasAsymptoticPower
      (fun lam ↦ counterexAxialCore lam 0 - counterexAxialCore lam 2) 1 :=
    (hasAsymptoticPower_const_mul_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0) 1).congr_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun lam (_ : 0 < lam) ↦ by
        dsimp only; rw [Real.rpow_one, counterexAxialCore_zero, counterexAxialCore_two]; ring)
  have hx_not_full : ¬ IsFullySyncBreaking counterexAxialCore := fun hfull ↦ by
    rcases isFullySyncBreaking_iff.mp hfull 1 0 (by decide) with ⟨p, hp, hpow⟩
    exact not_hasAsymptoticPower_of_eventuallyEq_zero
      (Eventually.of_forall fun _ ↦ by simp) ⟨p, hp, hpow⟩
  have hy0_pow : HasAsymptoticPower
      (fun lam ↦ trigEquilY (counterexAxialCore lam) lam 0) 1 := by
    have hO1 := isBigO_trigKernel_sub_linear (-4 / 9)
    have hO2 := isBigO_trigKernel_sub_linear (68 / 9)
    have hO3 := isBigO_trigKernel_sub_linear (-64 / 9)
    have hsum_O : (fun lam : ℝ ↦ trigEquilY (counterexAxialCore lam) lam 0 - (14 / 5) * lam)
        =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) := by
      refine (((hO1.add hO2).add hO3).const_mul_left (-1 / 5 : ℝ)).congr_left fun lam ↦ ?_
      simp only [trigEquilY_zero_apply, trigEquilY0_def, counterexAxialCore_zero,
        counterexAxialCore_one, counterexAxialCore_two]
      have harg1 : 10 * (2 / 9 * lam) - 12 * (2 / 9 * lam) = -4 / 9 * lam := by ring
      have harg2 : 10 * (2 / 9 * lam) - 12 * (-(4 / 9) * lam) = 68 / 9 * lam := by ring
      have harg3 : 10 * (-(4 / 9) * lam) - 12 * (2 / 9 * lam) = -64 / 9 * lam := by ring
      rw [harg1, harg2, harg3]; ring
    have ho : (fun lam : ℝ ↦ trigEquilY (counterexAxialCore lam) lam 0 - (14 / 5) * lam ^ (1 : ℝ))
        =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
      (hsum_O.trans_isLittleO isLittleO_rpow_two_one).congr'
        (eventually_mem_nhdsWithin.mono fun _ (_ : 0 < _) ↦ by dsimp only; rw [Real.rpow_one])
        EventuallyEq.rfl
    exact hasAsymptoticPower_iff.mpr ⟨14 / 5, by norm_num, ho⟩
  exact ⟨isAdmissibleParamScalarField_counterexWitnessField,
    auxJetExtract_trigSliceAuxResponse_mem_counterexGenericJetSet, haug_eq, hx_tend, hy_tend,
    fun _ ↦ mem_polysynchronySubspace_pairSyncRel_iff.mpr rfl, hx_diff02, hx_not_full,
    hy0_pow, hy_eq, not_hasAsymptoticPower_of_eventuallyEq_zero
      (Eventually.of_forall fun lam ↦ sub_eq_zero.mpr (hy_eq lam))⟩

end CounterexRealization

end Papers.arxiv_2311_17186.Hypernetwork
