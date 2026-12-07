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
public import Papers.arxiv_2311_17186.TrigRealizations

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Four-Node Feedforward Core Amplification and $O(\lambda^{11/4})$ Reluctant Splitting

Formalizes Section 5, Example 5.3 (`\label{system4feedfor}`, `examples/ex4.tex`) of Sören von
der Gracht, Eddie Nijholt, and Bob Rink,
*Higher order interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v3`), under
standard Lean axioms:

1. **Four-node classical feedforward core and six-node order-3 augmented hypernetwork**:
   constructs the 3-slot dyadic feedforward core `ex4Core`, its slot
   consistency and robust feedforward partial-synchrony filtration (`{x₂ = x₃}` and
   `{x₁ = x₂ = x₃}`), and the six-node augmented hypernetwork `ex4Net` of
   maximum hyperedge order `3` with `12` even and `12` odd order-3 hyperedges.
2. **General amplified feedforward branch invariants**: for any core curve satisfying
   $x_0(\lambda) \sim \lambda^{1/4}$, $x_1(\lambda) \sim \lambda^{1/2}$,
   $x_2(\lambda), x_3(\lambda) = O(\lambda)$, and $x_2(\lambda) - x_3(\lambda) \sim \lambda$,
   proves full synchrony-breaking, pairwise orders $(1/4, 1/4, 1/4, 1/2, 1/2, 1)$, order of
   asynchrony $\bar{p} = 11 / 4$, component-order invariants
   $\min_i s_i = \hat{p} = \tilde{p} = 1 / 4$ under `HasPuiseuxAnsatz`, and the universal
   $O(\lambda^{11/4})$ difference bound for every admissible auxiliary response.
3. **Concrete quadratic-trigonometric realization, local asymptotic stability, and exact
   $O(\lambda^{11/4})$ reluctant splitting**: formalizes the quadratic core response `ex4CoreG`
   and order-3 trigonometric auxiliary response `ex4AuxF`, proves local asymptotic stability of
   the synchronous branch `ex4SyncBranch` for all $\lambda < 0$, constructs the explicit amplified
   steady-state branch `ex4Branch` and its augmented lift `ex4AugBranch`, proves local asymptotic
   stability for $\lambda \in (0, 1 / 10)$, establishes `HasPuiseuxAnsatz ex4Branch` over the
   closed quarter-integer grid $\{m / 4 \mid 1 \le m \le 11\}$, and proves both
   $y_0(\lambda), y_1(\lambda) \sim \lambda^{1/4}$ and the exact degree-6 Vandermonde reluctant
   splitting $y_0(\lambda) - y_1(\lambda) \sim \lambda^{11/4}$.

## Main declarations

- **Feedforward core and order-3 augmented hypernetwork**: `Hypernetwork.ex4Source`,
  `Hypernetwork.ex4Core`, `Hypernetwork.ex4HRel`, `Hypernetwork.isTypeConsistent_ex4Core`,
  `Hypernetwork.ex4Net`, `Hypernetwork.isTypeConsistent_ex4Net`, `Hypernetwork.maxOrder_ex4Net`,
  `Hypernetwork.card_evenPerm_four`, `Hypernetwork.card_oddPerm_four`,
  `Hypernetwork.ex4Core_paramScalarField_zero`, `Hypernetwork.ex4Core_paramScalarField_one`,
  `Hypernetwork.ex4Core_paramScalarField_two`, `Hypernetwork.ex4Core_paramScalarField_three`,
  `Hypernetwork.ex4Sync23Rel`, `Hypernetwork.isRobustSynchrony_ex4Sync23Rel`,
  `Hypernetwork.ex4Sync123Rel`, `Hypernetwork.isRobustSynchrony_ex4Sync123Rel`.
- **General amplified branch invariants**: `Hypernetwork.ex4Amplified_invariants`,
  `Hypernetwork.ex4Amplified_invariants_of_linear23`,
  `Hypernetwork.ex4Amplified_auxImplicitBranch_sub_isBigO`.
- **Quadratic-trigonometric dynamics and $\lambda < 0$ synchronous branch**:
  `Hypernetwork.ex4CoreG`, `Hypernetwork.contDiff_ex4CoreG`, `Hypernetwork.ex4CoreField`,
  `Hypernetwork.isAdmissibleParamScalarField_ex4CoreField`, `Hypernetwork.ex4AuxF`,
  `Hypernetwork.contDiff_ex4AuxF`, `Hypernetwork.isAdmissibleAuxResponse_ex4AuxF`,
  `Hypernetwork.deriv_ex4AuxF_zero`, `Hypernetwork.ex4Field`,
  `Hypernetwork.isAdmissibleParamScalarField_ex4Field`, `Hypernetwork.ex4EquilY0`,
  `Hypernetwork.ex4EquilY1`, `Hypernetwork.ex4EquilY`,
  `Hypernetwork.eventually_ex4EquilY_eq_auxImplicitBranch`,
  `Hypernetwork.isAsympStableEquilibrium_ex4Field_iff`, `Hypernetwork.ex4SyncBranch`,
  `Hypernetwork.isAsympStableEquilibrium_ex4CoreField_zero`,
  `Hypernetwork.isAsympStableEquilibrium_ex4SyncBranch`.
- **$\lambda > 0$ amplified branch, quarter-power Puiseux expansion, and $O(\lambda^{11/4})$
  splitting**: `Hypernetwork.ex4Branch`, `Hypernetwork.ex4AugBranch`,
  `Hypernetwork.ex4QuarterGrid`, `Hypernetwork.isClosedExponentGrid_ex4QuarterGrid`,
  `Hypernetwork.isAsympStableEquilibrium_ex4Branch`,
  `Hypernetwork.isAsympStableEquilibrium_ex4AugBranch`, `Hypernetwork.ex4Branch_invariants`,
  `Hypernetwork.ex4EquilY_diff_sub_vandermonde_isBigO`,
  `Hypernetwork.ex4Amplified_ex4EquilY_asymptotics`,
  `Hypernetwork.ex4AugBranch_stability_and_asymptotics`.

## Source correspondence

- Section 5, Example 5.3 (`arXiv:2311.17186v3`, `main.tex` lines 975–1046 and
  `examples/ex4.tex`).

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private lemma eventually_pos_nhdsGT : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam :=
  eventually_mem_nhdsWithin

private lemma tendsto_rpow_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma isLittleO_rpow_lt {p q : ℝ} (hpq : p < q) :
    (fun lam : ℝ ↦ lam ^ q) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  isLittleO_of_tendsto'
    (eventually_pos_nhdsGT.mono fun _ hlam h0 ↦ absurd h0 (Real.rpow_pos_of_pos hlam p).ne')
    ((tendsto_rpow_nhdsGT (sub_pos.mpr hpq)).congr' <|
      eventually_pos_nhdsGT.mono fun _ hlam ↦ Real.rpow_sub hlam q p)

private lemma isBigO_rpow_ge {p q : ℝ} (hpq : p ≤ q) :
    (fun lam : ℝ ↦ lam ^ q) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  hpq.eq_or_lt.elim (fun h ↦ h ▸ isBigO_refl _ _) fun hlt ↦ (isLittleO_rpow_lt hlt).isBigO

/-! ### 1. Four-Node Feedforward Core and Six-Node Order-3 Augmented Hypernetwork -/

section Ex4Carrier

/-- Incoming 3-slot source table of the four-node classical feedforward core
(`system4feedfor`, `examples/ex4.tex`): slot `0` is self-influence `v ↦ v`, slot `1` shifts
`0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 3`, and slot `2` shifts `0 ↦ 2, 1 ↦ 3, 2 ↦ 3, 3 ↦ 3`. -/
def ex4Source : Fin 4 → Fin 3 → Fin 4
  | ⟨0, _⟩ => ![0, 1, 2]
  | ⟨1, _⟩ => ![1, 2, 3]
  | ⟨2, _⟩ => ![2, 3, 3]
  | ⟨3, _⟩ => ![3, 3, 3]

/-- Four-node, three-slot classical feedforward dyadic core hypernetwork of Example 5.3. -/
abbrev ex4Core : Hypernetwork (Fin 4) (Fin 4 × Fin 3) := slotDyadicNet ex4Source

/-- Slot-color equivalence relation on the dyadic edges of `ex4Core`. -/
abbrev ex4HRel : Setoid (Fin 4 × Fin 3) := slotHRel 4 3

/-- Type consistency of `(ex4Core, ⊤, ex4HRel)`. -/
theorem isTypeConsistent_ex4Core : ex4Core.IsTypeConsistent ⊤ ex4HRel :=
  isTypeConsistent_slotDyadicNet ex4Source

/-- Six-node order-3 augmented hypernetwork built over the four-node feedforward core `ex4Core`
(`\label{fig:4th_ex}`, `examples/ex4.tex`). -/
abbrev ex4Net : Hypernetwork (AugNode (Fin 4)) (AugEdge 3 (Fin 4 × Fin 3)) :=
  ex4Core.augmented (by decide : 1 ≤ 3)

/-- Type consistency of `(ex4Net, augVRel ⊤, augHRel ex4HRel)`. -/
theorem isTypeConsistent_ex4Net :
    ex4Net.IsTypeConsistent (augVRel ⊤) (augHRel ex4HRel) :=
  isTypeConsistent_augmented_top isTypeConsistent_ex4Core (by decide : 1 ≤ 3)

/-- The augmented hypernetwork `ex4Net` has maximum hyperedge order `3`. -/
theorem maxOrder_ex4Net : ex4Net.maxOrder = 3 := by
  rw [maxOrder_def]
  refine le_antisymm (Finset.sup_le fun e _ ↦ ?_) ?_
  · rcases e with h | (s | σ)
    · rw [augmented_order_inl, slotDyadicNet_order]; decide
    · rw [augmented_order_loop]; decide
    · rw [augmented_order_perm]
  · exact (Finset.le_sup (f := ex4Net.order)
      (Finset.mem_univ (Sum.inr (Sum.inr (1 : Equiv.Perm (Fin 4)))))).trans_eq
      (augmented_order_perm ex4Core (by decide : 1 ≤ 3) 1)

/-- Number of even permutations `#S^0_4 = 12` indexing the order-3 hyperedges targeting `w_0`. -/
theorem card_evenPerm_four : Fintype.card (EvenPerm 4) = 12 := by
  rw [card_evenPerm (k := 3) (by decide)]; decide

/-- Number of odd permutations `#S^1_4 = 12` indexing the order-3 hyperedges targeting `w_1`. -/
theorem card_oddPerm_four : Fintype.card (OddPerm 4) = 12 := by
  rw [card_oddPerm (k := 3) (by decide)]; decide

private lemma ex4Core_paramScalarField_eq (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 4 → ℝ) (lam : ℝ)
    (v : Fin 4) {u : Fin 3 → ℝ} (hu0 : x (ex4Source v 0) = u 0)
    (hu1 : x (ex4Source v 1) = u 1) (hu2 : x (ex4Source v 2) = u 2) :
    ex4Core.paramScalarField (slotCoreParamResponse ex4Source G) x lam v = G (u, lam) := by
  rw [slotDyadicNet_paramScalarField_apply]
  exact congrArg G (Prod.ext (funext (fin3_cases hu0 hu1 hu2)) rfl)

/-- Coordinate `0` of `ex4Core.paramScalarField` evaluates `G (![x 0, x 1, x 2], lam)`. -/
theorem ex4Core_paramScalarField_zero (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4Core.paramScalarField (slotCoreParamResponse ex4Source G) x lam 0 =
      G (![x 0, x 1, x 2], lam) :=
  ex4Core_paramScalarField_eq G x lam 0 rfl rfl rfl

/-- Coordinate `1` of `ex4Core.paramScalarField` evaluates `G (![x 1, x 2, x 3], lam)`. -/
theorem ex4Core_paramScalarField_one (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4Core.paramScalarField (slotCoreParamResponse ex4Source G) x lam 1 =
      G (![x 1, x 2, x 3], lam) :=
  ex4Core_paramScalarField_eq G x lam 1 rfl rfl rfl

/-- Coordinate `2` of `ex4Core.paramScalarField` evaluates `G (![x 2, x 3, x 3], lam)`. -/
theorem ex4Core_paramScalarField_two (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4Core.paramScalarField (slotCoreParamResponse ex4Source G) x lam 2 =
      G (![x 2, x 3, x 3], lam) :=
  ex4Core_paramScalarField_eq G x lam 2 rfl rfl rfl

/-- Coordinate `3` of `ex4Core.paramScalarField` evaluates `G (![x 3, x 3, x 3], lam)`. -/
theorem ex4Core_paramScalarField_three (G : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4Core.paramScalarField (slotCoreParamResponse ex4Source G) x lam 3 =
      G (![x 3, x 3, x 3], lam) :=
  ex4Core_paramScalarField_eq G x lam 3 rfl rfl rfl

private lemma isRobustSynchrony_ex4Core_of_slots (rel : Setoid (Fin 4))
    (hslots : ∀ v w : Fin 4, rel v w → ∀ c : Fin 3, rel (ex4Source v c) (ex4Source w c)) :
    ex4Core.IsRobustSynchrony ⊤ ex4HRel isTypeConsistent_ex4Core rel := by
  have hsymm : ∀ (v : Fin 4) (e : ex4Core.IncomingEdge v),
      (slotIncomingEquiv ex4Source v).symm e = e.1.2 := fun v e ↦ by
    simpa only [slotIncomingEquiv_apply] using
      congrArg (fun z : ex4Core.IncomingEdge v ↦ z.1.2)
        ((slotIncomingEquiv ex4Source v).apply_symm_apply e)
  refine isRobustSynchrony_of_incoming_equiv (fun _ _ _ ↦ trivial) fun v w hvw ↦
    ⟨(slotIncomingEquiv ex4Source v).symm.trans (slotIncomingEquiv ex4Source w),
      fun _ ↦ slotHRel_iff.mpr (by simp [slotIncomingEquiv_apply, hsymm]), fun e ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (slotIncomingEquiv ex4Source v).surjective e
  intro _
  have hsrc : ∀ e i, ex4Core.source e i = ex4Source e.1 e.2 := fun _ _ ↦ rfl
  simpa only [hsrc, Equiv.trans_apply, Equiv.symm_apply_apply, slotIncomingEquiv_apply] using
    hslots v w hvw c

/-- Vertex equivalence relation `{{0}, {1}, {2, 3}}` cutting out `{x ∈ ℝ⁴ | x₂ = x₃}`. -/
def ex4Sync23Rel : Setoid (Fin 4) where
  r i j := i = j ∨ (2 ≤ i.1 ∧ 2 ≤ j.1)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (Or.inl ∘ Eq.symm) fun ⟨hi, hj⟩ ↦ Or.inr ⟨hj, hi⟩,
     fun h₁ h₂ ↦ h₁.elim (· ▸ h₂) fun ⟨hi, hm⟩ ↦
       h₂.elim (· ▸ Or.inr ⟨hi, hm⟩) fun ⟨_, hk⟩ ↦ Or.inr ⟨hi, hk⟩⟩

/-- `{x₂ = x₃}` is a robust synchrony subspace for `ex4Core`. -/
theorem isRobustSynchrony_ex4Sync23Rel :
    ex4Core.IsRobustSynchrony ⊤ ex4HRel isTypeConsistent_ex4Core ex4Sync23Rel :=
  isRobustSynchrony_ex4Core_of_slots ex4Sync23Rel <| by
    intro v w hvw c; change v = w ∨ (2 ≤ v.1 ∧ 2 ≤ w.1) at hvw
    change ex4Source v c = ex4Source w c ∨ (2 ≤ (ex4Source v c).1 ∧ 2 ≤ (ex4Source w c).1)
    revert v w hvw c; decide

/-- Vertex equivalence relation `{{0}, {1, 2, 3}}` cutting out `{x ∈ ℝ⁴ | x₁ = x₂ = x₃}`. -/
def ex4Sync123Rel : Setoid (Fin 4) where
  r i j := i = 0 ↔ j = 0
  iseqv := ⟨fun _ ↦ Iff.rfl, Iff.symm, Iff.trans⟩

/-- `{x₁ = x₂ = x₃}` is a robust synchrony subspace for `ex4Core`. -/
theorem isRobustSynchrony_ex4Sync123Rel :
    ex4Core.IsRobustSynchrony ⊤ ex4HRel isTypeConsistent_ex4Core ex4Sync123Rel :=
  isRobustSynchrony_ex4Core_of_slots ex4Sync123Rel <| by
    intro v w hvw c; change (v = 0 ↔ w = 0) at hvw
    change (ex4Source v c = 0 ↔ ex4Source w c = 0); revert v w hvw c; decide

end Ex4Carrier

/-! ### 2. General Amplified Feedforward Branch Invariants -/

section Ex4GeneralAmplified

/-- Along any four-node amplified feedforward branch satisfying $x_0(\lambda) \sim \lambda^{1/4}$,
$x_1(\lambda) \sim \lambda^{1/2}$, $x_2(\lambda), x_3(\lambda) = O(\lambda)$, and
$x_2(\lambda) - x_3(\lambda) \sim \lambda$ (`main.tex` lines 1016–1029), the curve is fully
synchrony-breaking with pairwise orders $(1/4, 1/4, 1/4, 1/2, 1/2, 1)$, order of asynchrony
$\bar{p} = 11 / 4$, coordinate-sum exponent $1 / 4$, and component-order invariants
$\min_i s_i = \hat{p} = \tilde{p} = 1 / 4$ whenever `HasPuiseuxAnsatz x` holds. -/
theorem ex4Amplified_invariants {x : ℝ → Fin 4 → ℝ}
    (hx0 : HasAsymptoticPower (fun lam ↦ x lam 0) (1 / 4))
    (hx1 : HasAsymptoticPower (fun lam ↦ x lam 1) (1 / 2))
    (hx2 : (fun lam ↦ x lam 2) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)))
    (hx3 : (fun lam ↦ x lam 3) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)))
    (hx23 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 3) 1) :
    IsFullySyncBreaking x ∧
      pairOrder x 1 0 = 1 / 4 ∧
      pairOrder x 2 0 = 1 / 4 ∧
      pairOrder x 3 0 = 1 / 4 ∧
      pairOrder x 2 1 = 1 / 2 ∧
      pairOrder x 3 1 = 1 / 2 ∧
      pairOrder x 3 2 = 1 ∧
      asynchronyOrder x = 11 / 4 ∧
      HasAsymptoticPower (fun lam ↦ ∑ i : Fin 4, x lam i) (1 / 4) ∧
      (HasPuiseuxAnsatz x →
        minCompOrder x = 1 / 4 ∧ paperHatOrder x = 1 / 4 ∧ genericComponentOrder x = 1 / 4) := by
  have hx1_o14 := hx1.isBigO.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  have hx2_o14 := hx2.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 / 4 : ℝ) < 1))
  have hx3_o14 := hx3.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 / 4 : ℝ) < 1))
  have hx2_o12 := hx2.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 / 2 : ℝ) < 1))
  have hx3_o12 := hx3.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 / 2 : ℝ) < 1))
  have hsub : ∀ {i j : Fin 4} {p : ℝ}, HasAsymptoticPower (fun lam ↦ x lam j) p →
      (fun lam ↦ x lam i) =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ p) →
      HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p := fun hj hi ↦
    ((HasAsymptoticPower.congr_add_isLittleO hi).mpr hj.neg).congr_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)
  have hp10 := hsub hx0 hx1_o14
  have hp20 := hsub hx0 hx2_o14
  have hp30 := hsub hx0 hx3_o14
  have hp21 := hsub hx1 hx2_o12
  have hp31 := hsub hx1 hx3_o12
  have hp32 : HasAsymptoticPower (fun lam ↦ x lam 3 - x lam 2) 1 :=
    hx23.neg.congr_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
  have hfsb : IsFullySyncBreaking x := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> intro hji
    all_goals first
      | omega | exact ⟨1 / 4, by norm_num, hp10⟩ | exact ⟨1 / 4, by norm_num, hp20⟩
      | exact ⟨1 / 4, by norm_num, hp30⟩ | exact ⟨1 / 2, by norm_num, hp21⟩
      | exact ⟨1 / 2, by norm_num, hp31⟩ | exact ⟨1, one_pos, hp32⟩
  have ho10 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp10
  have ho20 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp20
  have ho30 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp30
  have ho21 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp21
  have ho31 := pairOrder_eq_of_hasAsymptoticPower (by norm_num) hp31
  have ho32 := pairOrder_eq_of_hasAsymptoticPower one_pos hp32
  have hasync : asynchronyOrder x = 11 / 4 := by
    rw [asynchronyOrder_def, Fin.sum_univ_four,
      show Finset.Iio (0 : Fin 4) = ∅ by decide, show Finset.Iio (1 : Fin 4) = {0} by decide,
      show Finset.Iio (2 : Fin 4) = {0, 1} by decide,
      show Finset.Iio (3 : Fin 4) = {0, 1, 2} by decide,
      Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), ho10, ho20, ho30, ho21, ho31, ho32]
    norm_num
  have hsum : HasAsymptoticPower (fun lam ↦ ∑ i : Fin 4, x lam i) (1 / 4) :=
    ((HasAsymptoticPower.congr_add_isLittleO ((hx1_o14.add hx2_o14).add hx3_o14)).mpr
      hx0).congr_eventuallyEq (Eventually.of_forall fun lam ↦ by
        dsimp only; rw [Fin.sum_univ_four]; ring)
  refine ⟨hfsb, ho10, ho20, ho30, ho21, ho31, ho32, hasync, hsum, fun hA ↦ ?_⟩
  have hc0 := compOrder_eq_coe_of_hasAsymptoticPower (by norm_num) hx0
  have hc1 := compOrder_eq_coe_of_hasAsymptoticPower (by norm_num) hx1
  have hc_ge : ∀ i : Fin 4,
      (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) →
      ((1 / 4 : ℝ) : WithTop ℝ) ≤ compOrder x i := fun i hiO ↦ by
    classical
    rw [compOrder_def]; split_ifs with hex
    · refine WithTop.coe_le_coe.mpr (by_contra fun hlt ↦ ?_)
      exact not_hasAsymptoticPower_of_isBigO_gt hiO
        ((lt_of_not_ge hlt).trans (by norm_num : (1 / 4 : ℝ) < 1)) (Classical.choose_spec hex).2
    · exact le_top
  have hall_ge : ∀ i : Fin 4, ((1 / 4 : ℝ) : WithTop ℝ) ≤ compOrder x i :=
    fin4_cases (hc0 ▸ le_rfl) (hc1 ▸ WithTop.coe_le_coe.mpr (by norm_num))
      (hc_ge 2 hx2) (hc_ge 3 hx3)
  have hmin : minCompOrder x = 1 / 4 := by
    obtain ⟨i, hi⟩ := exists_compOrder_eq_minCompOrder (by decide) hfsb hA
    linarith [WithTop.coe_le_coe.mp ((hall_ge i).trans_eq hi),
      WithTop.coe_le_coe.mp ((coe_minCompOrder_le_compOrder (by decide) hfsb hA 0).trans_eq hc0)]
  have hhat : paperHatOrder x = 1 / 4 := by rw [paperHatOrder_def, hmin]; norm_num
  exact ⟨hmin, hhat,
    (genericComponentOrder_eq_paperHatOrder_of_hasAsymptoticPower_sum (by decide) hfsb hA
      (hmin.symm ▸ hsum)).trans hhat⟩

/-- Specialization of `ex4Amplified_invariants` to the prose display of Example 5.3
(`main.tex` lines 1018–1020), where $x_2(\lambda) \sim \lambda$ and $x_3(\lambda) \sim \lambda$ both
have exact linear leading order alongside $x_2(\lambda) - x_3(\lambda) \sim \lambda$. -/
theorem ex4Amplified_invariants_of_linear23 {x : ℝ → Fin 4 → ℝ}
    (hx0 : HasAsymptoticPower (fun lam ↦ x lam 0) (1 / 4))
    (hx1 : HasAsymptoticPower (fun lam ↦ x lam 1) (1 / 2))
    (hx2 : HasAsymptoticPower (fun lam ↦ x lam 2) 1)
    (hx3 : HasAsymptoticPower (fun lam ↦ x lam 3) 1)
    (hx23 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 3) 1) :
    IsFullySyncBreaking x ∧
      pairOrder x 1 0 = 1 / 4 ∧
      pairOrder x 2 0 = 1 / 4 ∧
      pairOrder x 3 0 = 1 / 4 ∧
      pairOrder x 2 1 = 1 / 2 ∧
      pairOrder x 3 1 = 1 / 2 ∧
      pairOrder x 3 2 = 1 ∧
      asynchronyOrder x = 11 / 4 ∧
      HasAsymptoticPower (fun lam ↦ ∑ i : Fin 4, x lam i) (1 / 4) ∧
      (HasPuiseuxAnsatz x →
        minCompOrder x = 1 / 4 ∧ paperHatOrder x = 1 / 4 ∧ genericComponentOrder x = 1 / 4) :=
  ex4Amplified_invariants hx0 hx1 hx2.isBigO hx3.isBigO hx23

/-- Universal $O(\lambda^{11/4})$ auxiliary difference bound along any Puiseux amplified
feedforward branch: for every admissible order-3 auxiliary response `F` with nonzero vertical
derivative at the origin, `auxImplicitBranch _ F x lam 0 - auxImplicitBranch _ F x lam 1 =
O(lam ^ (11 / 4))`. -/
theorem ex4Amplified_auxImplicitBranch_sub_isBigO
    {F : ℝ × (EvenPerm 4 → Fin 3 → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse 3 F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {x : ℝ → Fin 4 → ℝ}
    (hx0 : HasAsymptoticPower (fun lam ↦ x lam 0) (1 / 4))
    (hx1 : HasAsymptoticPower (fun lam ↦ x lam 1) (1 / 2))
    (hx2 : (fun lam ↦ x lam 2) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)))
    (hx3 : (fun lam ↦ x lam 3) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)))
    (hx23 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 3) 1)
    (hA : HasPuiseuxAnsatz x) :
    (fun lam ↦ auxImplicitBranch (by decide : 1 ≤ 3) F x lam 0 -
      auxImplicitBranch (by decide : 1 ≤ 3) F x lam 1) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (11 / 4 : ℝ)) := by
  rcases ex4Amplified_invariants hx0 hx1 hx2 hx3 hx23 with
    ⟨hfsb, _, _, _, _, _, _, hasync, _, _⟩
  simpa only [hasync] using
    auxImplicitBranch_sub_isBigO_asynchronyOrder (k := 3) (by decide) hF ha hfsb hA

end Ex4GeneralAmplified

/-! ### 3. Concrete Realization, Cascade Stability Transfer, and $\lambda < 0$ Synchronous Branch -/

section Ex4DynamicsAndSync

/-- Concrete quadratic 3-slot core response of Example 5.3 (`main.tex` line 1033):
$G(X_0, X_1, X_2; \lambda) = 10 X_1 - 20 X_2 + 15\lambda X_0 - 100 X_0^2$. -/
def ex4CoreG (p : (Fin 3 → ℝ) × ℝ) : ℝ :=
  10 * p.1 1 - 20 * p.1 2 + 15 * p.2 * p.1 0 - 100 * (p.1 0) ^ 2

@[simp, grind =] theorem ex4CoreG_apply (u : Fin 3 → ℝ) (lam : ℝ) :
    ex4CoreG (u, lam) = 10 * u 1 - 20 * u 2 + 15 * lam * u 0 - 100 * (u 0) ^ 2 := by rfl

/-- Joint `ContDiff ℝ ∞` smoothness of `ex4CoreG`. -/
theorem contDiff_ex4CoreG : ContDiff ℝ ∞ ex4CoreG := by unfold ex4CoreG; fun_prop

/-- Admissible parametric scalar vector field on `ex4Core` induced by `ex4CoreG`. -/
def ex4CoreField (x : Fin 4 → ℝ) (lam : ℝ) : Fin 4 → ℝ :=
  ex4Core.paramScalarField (slotCoreParamResponse ex4Source ex4CoreG) x lam

@[simp, grind =] theorem ex4CoreField_zero_apply (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4CoreField x lam 0 = 10 * x 1 - 20 * x 2 + 15 * lam * x 0 - 100 * (x 0) ^ 2 :=
  ex4Core_paramScalarField_zero ex4CoreG x lam

@[simp, grind =] theorem ex4CoreField_one_apply (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4CoreField x lam 1 = 10 * x 2 - 20 * x 3 + 15 * lam * x 1 - 100 * (x 1) ^ 2 :=
  ex4Core_paramScalarField_one ex4CoreG x lam

@[simp, grind =] theorem ex4CoreField_two_apply (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4CoreField x lam 2 = 10 * x 3 - 20 * x 3 + 15 * lam * x 2 - 100 * (x 2) ^ 2 :=
  ex4Core_paramScalarField_two ex4CoreG x lam

@[simp, grind =] theorem ex4CoreField_three_apply (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4CoreField x lam 3 = 10 * x 3 - 20 * x 3 + 15 * lam * x 3 - 100 * (x 3) ^ 2 :=
  ex4Core_paramScalarField_three ex4CoreG x lam

/-- Admissibility of `ex4CoreField` on `ex4Core`. -/
theorem isAdmissibleParamScalarField_ex4CoreField :
    ex4Core.IsAdmissibleParamScalarField ⊤ ex4HRel isTypeConsistent_ex4Core ex4CoreField :=
  isAdmissibleParamScalarField_slotCoreParamResponse ex4Source contDiff_ex4CoreG

/-- Order-3 trigonometric auxiliary response of Example 5.3 (`main.tex` lines 1037–1040):
$F(Y, \mathbf{X}; \lambda) = -\frac{1}{100} \sum_{\sigma \in S^0_4}
h(120 X_{\sigma, 0} + 40 X_{\sigma, 1} - 100 X_{\sigma, 2}) - 5Y - \lambda$. -/
noncomputable def ex4AuxF (q : ℝ × (EvenPerm 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  -(1 / 100) * (∑ σ : EvenPerm 4,
    trigKernel (120 * q.2.1 σ 0 + 40 * q.2.1 σ 1 - 100 * q.2.1 σ 2)) - 5 * q.1 - q.2.2

@[simp, grind =] theorem ex4AuxF_apply (Y : ℝ) (X : EvenPerm 4 → Fin 3 → ℝ) (lam : ℝ) :
    ex4AuxF (Y, X, lam) = -(1 / 100) * (∑ σ : EvenPerm 4,
      trigKernel (120 * X σ 0 + 40 * X σ 1 - 100 * X σ 2)) - 5 * Y - lam := by rfl

/-- Joint `ContDiff ℝ ∞` smoothness of `ex4AuxF`. -/
theorem contDiff_ex4AuxF : ContDiff ℝ ∞ ex4AuxF := by
  unfold ex4AuxF
  have hsum : ContDiff ℝ ∞ (fun q : ℝ × (EvenPerm 4 → Fin 3 → ℝ) × ℝ ↦
      ∑ σ : EvenPerm 4, trigKernel (120 * q.2.1 σ 0 + 40 * q.2.1 σ 1 - 100 * q.2.1 σ 2)) := by
    refine ContDiff.sum fun σ _ ↦ contDiff_trigKernel.comp ?_
    have hslot : ∀ r : Fin 3, ContDiff ℝ ∞
        (fun q : ℝ × (EvenPerm 4 → Fin 3 → ℝ) × ℝ ↦ q.2.1 σ r) := fun r ↦
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) r).comp
        ((contDiff_apply ℝ (fun _ : EvenPerm 4 ↦ Fin 3 → ℝ) σ).comp
          (contDiff_fst.comp contDiff_snd))
    exact ((contDiff_const.mul (hslot 0)).add (contDiff_const.mul (hslot 1))).sub
      (contDiff_const.mul (hslot 2))
  exact ((contDiff_const.mul hsum).sub (contDiff_const.mul contDiff_fst)).sub
    (contDiff_snd.comp contDiff_snd)

/-- `ex4AuxF` vanishes at `(0, 0, 0)`. -/
theorem ex4AuxF_zero : ex4AuxF (0, 0, 0) = 0 := by simp

/-- Half-permutation invariance of `ex4AuxF` at every `(y, lam)`. -/
theorem isHalfPermInvariant_ex4AuxF (y lam : ℝ) :
    IsHalfPermInvariant (fun X ↦ ex4AuxF (y, X, lam)) := by
  rw [isHalfPermInvariant_iff]; intro π X; simp only [ex4AuxF_apply, Function.comp_apply]
  rw [Equiv.sum_comp π fun σ ↦ trigKernel (120 * X σ 0 + 40 * X σ 1 - 100 * X σ 2)]

/-- `ex4AuxF` is an admissible order-3 auxiliary response (`IsAdmissibleAuxResponse 3 ex4AuxF`). -/
theorem isAdmissibleAuxResponse_ex4AuxF : IsAdmissibleAuxResponse 3 ex4AuxF :=
  isAdmissibleAuxResponse_iff.mpr ⟨contDiff_ex4AuxF, ex4AuxF_zero, isHalfPermInvariant_ex4AuxF⟩

/-- Vertical derivative $\partial_Y F(0, 0, 0) = -5 < 0$ of `ex4AuxF`. -/
theorem deriv_ex4AuxF_zero : deriv (fun Y : ℝ ↦ ex4AuxF (Y, 0, 0)) 0 = -5 :=
  (((hasDerivAt_id (0 : ℝ)).const_mul (-5 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun Y ↦ by simp)).deriv |>.trans (by ring)

/-- Six-node augmented parametric scalar vector field on `ex4Net` built from `ex4CoreG` and
`ex4AuxF`. -/
noncomputable def ex4Field : (AugNode (Fin 4) → ℝ) → ℝ → (AugNode (Fin 4) → ℝ) :=
  augParamScalarField ex4Core (by decide : 1 ≤ 3) id
    (slotCoreParamResponse ex4Source ex4CoreG) ex4AuxF

/-- Admissibility of `ex4Field` on `ex4Net`. -/
theorem isAdmissibleParamScalarField_ex4Field :
    ex4Net.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel ex4HRel)
      isTypeConsistent_ex4Net ex4Field :=
  isAdmissibleParamScalarField_augParamScalarField isTypeConsistent_ex4Core (by decide : 1 ≤ 3)
    (fun _ _ ↦ trivial)
    (isParamScalarSymmetricResponse_slotCoreParamResponse ex4Source ex4CoreG)
    (isSmoothParamScalarResponse_slotCoreParamResponse ex4Source contDiff_ex4CoreG)
    isHalfPermInvariant_ex4AuxF contDiff_ex4AuxF

/-- Explicit auxiliary equilibrium coordinate $y_0(\lambda)$ solving
`ex4AuxF (y_0, evenSlice x, lam) = 0`. -/
noncomputable def ex4EquilY0 (x : Fin 4 → ℝ) (lam : ℝ) : ℝ :=
  (-lam - (1 / 100) * ∑ σ : EvenPerm 4,
    trigKernel (120 * evenSlice x σ 0 + 40 * evenSlice x σ 1 - 100 * evenSlice x σ 2)) / 5

/-- Explicit auxiliary equilibrium coordinate $y_1(\lambda)$ solving
`evalOdd (by decide) (fun X ↦ ex4AuxF (y_1, X, lam)) (oddSlice x) = 0`. -/
noncomputable def ex4EquilY1 (x : Fin 4 → ℝ) (lam : ℝ) : ℝ :=
  (-lam - (1 / 100) * ∑ τ : OddPerm 4,
    trigKernel (120 * oddSlice x τ 0 + 40 * oddSlice x τ 1 - 100 * oddSlice x τ 2)) / 5

/-- Auxiliary equilibrium pair `(ex4EquilY0 x lam, ex4EquilY1 x lam) : Fin 2 → ℝ`. -/
noncomputable def ex4EquilY (x : Fin 4 → ℝ) (lam : ℝ) : Fin 2 → ℝ :=
  ![ex4EquilY0 x lam, ex4EquilY1 x lam]

@[simp, grind =] theorem ex4EquilY_zero_apply (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4EquilY x lam 0 = ex4EquilY0 x lam := by rfl

@[simp, grind =] theorem ex4EquilY_one_apply (x : Fin 4 → ℝ) (lam : ℝ) :
    ex4EquilY x lam 1 = ex4EquilY1 x lam := by rfl

private theorem evalOdd_ex4AuxF_oddSlice {hk : 1 ≤ 3} (Y : ℝ) (x : Fin 4 → ℝ) (lam : ℝ) :
    evalOdd hk (fun X ↦ ex4AuxF (Y, X, lam)) (oddSlice x) =
      -(1 / 100) * (∑ τ : OddPerm 4,
        trigKernel (120 * oddSlice x τ 0 + 40 * oddSlice x τ 1 - 100 * oddSlice x τ 2)) -
      5 * Y - lam := by
  rw [evalOdd_def, ex4AuxF_apply]
  have hsum := Equiv.sum_comp (oddPermEquiv hk) fun τ ↦
    trigKernel (120 * oddSlice x τ 0 + 40 * oddSlice x τ 1 - 100 * oddSlice x τ 2)
  simpa only [Function.comp_apply] using congrArg (fun s ↦ -(1 / 100) * s - 5 * Y - lam) hsum

/-- Zero locus of `ex4AuxF` on `evenSlice x` solves uniquely for `ex4EquilY0 x lam`. -/
theorem ex4AuxF_evenSlice_eq_zero_iff {Y : ℝ} {x : Fin 4 → ℝ} {lam : ℝ} :
    ex4AuxF (Y, evenSlice x, lam) = 0 ↔ Y = ex4EquilY0 x lam := by
  rw [ex4AuxF_apply]; dsimp [ex4EquilY0]; constructor <;> intro h <;> linarith

/-- Zero locus of `evalOdd` on `ex4AuxF` along `oddSlice x` solves uniquely for
`ex4EquilY1 x lam`. -/
theorem evalOdd_ex4AuxF_oddSlice_eq_zero_iff {hk : 1 ≤ 3} {Y : ℝ} {x : Fin 4 → ℝ} {lam : ℝ} :
    evalOdd hk (fun X ↦ ex4AuxF (Y, X, lam)) (oddSlice x) = 0 ↔ Y = ex4EquilY1 x lam := by
  rw [evalOdd_ex4AuxF_oddSlice]; dsimp [ex4EquilY1]; constructor <;> intro h <;> linarith

/-- Whenever `x(lam) → 0` as `lam → 0⁺`, `ex4EquilY (x lam) lam` agrees eventually with
`auxImplicitBranch _ ex4AuxF x`. -/
theorem eventually_ex4EquilY_eq_auxImplicitBranch {x : ℝ → Fin 4 → ℝ}
    (hx0 : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (fun lam ↦ ex4EquilY (x lam) lam) =ᶠ[𝓝[>] (0 : ℝ)]
      auxImplicitBranch (by decide : 1 ≤ 3) ex4AuxF x := by
  have hc_trig := contDiff_trigKernel.continuous
  have hcont : Continuous (fun p : (Fin 4 → ℝ) × ℝ ↦ ex4EquilY p.1 p.2) :=
    continuous_pi (fin2_cases
      (by simp only [ex4EquilY_zero_apply, ex4EquilY0, evenSlice_apply, permSlice_apply]; fun_prop)
      (by simp only [ex4EquilY_one_apply, ex4EquilY1, oddSlice_apply, permSlice_apply]; fun_prop))
  have h0 : ex4EquilY 0 0 = 0 :=
    funext (fin2_cases (by simp [ex4EquilY0]) (by simp [ex4EquilY1]))
  have hy_tend : Tendsto (fun lam ↦ ex4EquilY (x lam) lam) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h0 ▸ (hcont.tendsto (0, 0)).comp (hx0.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  exact eventually_eq_auxImplicitBranch_of_eq_zero (by decide : 1 ≤ 3)
    isAdmissibleAuxResponse_ex4AuxF (by rw [deriv_ex4AuxF_zero]; norm_num) hx0 hy_tend
    (Eventually.of_forall fun _ ↦
      ⟨ex4AuxF_evenSlice_eq_zero_iff.mpr rfl, evalOdd_ex4AuxF_oddSlice_eq_zero_iff.mpr rfl⟩)

/-- Exact augmented equilibrium and local asymptotic stability equivalence on `ex4Net`: for any core
equilibrium `xStar`, `Sum.elim xStar (ex4EquilY xStar lam)` is an equilibrium of `ex4Field · lam`
and is locally asymptotically stable iff `xStar` is locally asymptotically stable for
`ex4CoreField · lam`. -/
theorem isAsympStableEquilibrium_ex4Field_iff {xStar : Fin 4 → ℝ} {lam : ℝ}
    (hx0 : ex4CoreField xStar lam = 0) :
    ex4Field (Sum.elim xStar (ex4EquilY xStar lam)) lam = 0 ∧
      (ODE.IsAsympStableEquilibrium (fun z ↦ ex4Field z lam)
          (Sum.elim xStar (ex4EquilY xStar lam)) ↔
        ODE.IsAsympStableEquilibrium (fun x ↦ ex4CoreField x lam) xStar) := by
  let hk : 1 ≤ 3 := by decide
  let G := slotCoreParamResponse ex4Source ex4CoreG
  have hG := isSmoothParamScalarResponse_slotCoreParamResponse ex4Source contDiff_ex4CoreG
  let g : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x ↦ ex4CoreField x lam
  let h : Fin 2 → (Fin 4 → ℝ) × ℝ → ℝ
    | ⟨0, _⟩ => fun p ↦ ex4AuxF (p.2, evenSlice p.1, lam)
    | ⟨1, _⟩ => fun p ↦ evalOdd hk (fun X ↦ ex4AuxF (p.2, X, lam)) (oddSlice p.1)
  have heq_aug : ex4Field (Sum.elim xStar (ex4EquilY xStar lam)) lam = 0 := by
    dsimp [ex4Field]; ext (v | s)
    · rw [augParamScalarField_inl]; exact congrFun hx0 v
    · simp only [Pi.zero_apply]
      exact fin2_cases (P := fun s ↦ augParamScalarField ex4Core hk id G ex4AuxF
          (Sum.elim xStar (ex4EquilY xStar lam)) lam (Sum.inr s) = 0)
        (by rw [augParamScalarField_inr_zero, ex4AuxF_evenSlice_eq_zero_iff]; rfl)
        (by rw [augParamScalarField_inr_one, evalOdd_ex4AuxF_oddSlice_eq_zero_iff]; rfl) s
  refine ⟨heq_aug, ?_⟩
  have hconj : (fun p ↦ augStateEquiv (Fin 4)
      (ex4Field ((augStateEquiv (Fin 4)).symm p) lam)) = ODE.decoupledCascade g h := by
    ext ⟨x, y⟩ : 1
    rcases augStateEquiv_augParamScalarField_augmented ex4Core hk G ex4AuxF x y lam with
      ⟨h1, h20, h21⟩
    exact Prod.ext h1 (funext (fin2_cases h20 h21))
  have hg_cd : ContDiff ℝ 1 g := ((hG.slice lam).contDiff_scalarField).of_le (by decide)
  have hh_cd : ∀ s : Fin 2, ContDiff ℝ 1 (h s) := fin2_cases
    ((contDiff_ex4AuxF.comp (contDiff_snd.prodMk (ContDiff.prodMk
      (contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦ by
        simp_rw [evenSlice_apply, permSlice_apply]
        exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) _).comp contDiff_fst)
      contDiff_const))).of_le (by decide))
    ((by
      simp_rw [h, evalOdd_def]
      refine contDiff_ex4AuxF.comp (contDiff_snd.prodMk (ContDiff.prodMk
        (contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦ ?_) contDiff_const))
      simp_rw [Function.comp_apply, oddSlice_apply, permSlice_apply]
      exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) _).comp contDiff_fst : ContDiff ℝ ∞ _).of_le
      (by decide))
  have hh0 : ∀ s : Fin 2, h s (xStar, ex4EquilY xStar lam s) = 0 :=
    fin2_cases (ex4AuxF_evenSlice_eq_zero_iff.mpr rfl)
      (evalOdd_ex4AuxF_oddSlice_eq_zero_iff.mpr rfl)
  have hh_deriv : ∀ s : Fin 2, deriv (fun y ↦ h s (xStar, y)) (ex4EquilY xStar lam s) = -5 :=
    fin2_cases
      (((((hasDerivAt_id (ex4EquilY xStar lam 0)).const_mul (-5 : ℝ)).add_const
        (-(1 / 100) * (∑ σ : EvenPerm 4, trigKernel (120 * evenSlice xStar σ 0 +
          40 * evenSlice xStar σ 1 - 100 * evenSlice xStar σ 2)) - lam)).congr_deriv
        (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp [h]; rw [ex4AuxF_apply]; ring)).deriv)
      (((((hasDerivAt_id (ex4EquilY xStar lam 1)).const_mul (-5 : ℝ)).add_const
        (-(1 / 100) * (∑ τ : OddPerm 4, trigKernel (120 * oddSlice xStar τ 0 +
          40 * oddSlice xStar τ 1 - 100 * oddSlice xStar τ 2)) - lam)).congr_deriv
        (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp [h]; rw [evalOdd_ex4AuxF_oddSlice]; ring)).deriv)
  rw [← ODE.isAsympStableEquilibrium_conj_iff (augStateEquiv (Fin 4)), hconj,
    augStateEquiv_sumElim xStar (ex4EquilY xStar lam),
    ODE.isAsympStableEquilibrium_decoupledCascade_iff hg_cd hh_cd hx0 hh0
      (fun s ↦ by rw [hh_deriv s]; norm_num)]
  exact ⟨fun hp ↦ hp.1, fun hs ↦ ⟨hs, fun s ↦ by rw [hh_deriv s]; norm_num⟩⟩

private noncomputable def ex4RevEquiv : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) where
  toFun x i := x i.rev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x i := x i.rev
  left_inv x := funext fun _ ↦ by simp
  right_inv x := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun i ↦ continuous_apply i.rev
  continuous_invFun := continuous_pi fun i ↦ continuous_apply i.rev

private lemma hasFDerivAt_ex4CoreField (lam : ℝ) (xStar : Fin 4 → ℝ) :
    let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
    let d : Fin 4 → ℝ := fun k ↦ 15 * lam - 200 * xStar k
    HasFDerivAt (fun x ↦ ex4CoreField x lam 0)
        (d 0 • p 0 + (10 : ℝ) • p 1 - (20 : ℝ) • p 2) xStar ∧
      HasFDerivAt (fun x ↦ ex4CoreField x lam 1)
        (d 1 • p 1 + (10 : ℝ) • p 2 - (20 : ℝ) • p 3) xStar ∧
      HasFDerivAt (fun x ↦ ex4CoreField x lam 2) (d 2 • p 2 - (10 : ℝ) • p 3) xStar ∧
      HasFDerivAt (fun x ↦ ex4CoreField x lam 3) ((-10 + d 3) • p 3) xStar := by
  intro p d
  have hsq : ∀ k : Fin 4, HasFDerivAt (fun x : Fin 4 → ℝ ↦ 100 * (x k) ^ 2)
      ((200 * xStar k) • p k) xStar := fun k ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 100 * y ^ 2) (200 * xStar k) (p k xStar) := by
      simpa [p] using ((hasDerivAt_pow 2 (xStar k)).const_mul (100 : ℝ)).congr_deriv (by ring)
    exact hd1.comp_hasFDerivAt xStar (p k).hasFDerivAt
  have mkFD : ∀ (a b : ℝ) (i j k : Fin 4), HasFDerivAt
      (fun x : Fin 4 → ℝ ↦ a * x i + b * x j + 15 * lam * x k - 100 * (x k) ^ 2)
      (d k • p k + a • p i + b • p j) xStar := fun a b i j k ↦
    (((((p i).hasFDerivAt.const_mul a).add ((p j).hasFDerivAt.const_mul b)).add
      ((p k).hasFDerivAt.const_mul (15 * lam))).sub (hsq k)).congr_fderiv
      (by ext u; simp [p, d]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mkFD 10 (-20) 1 2 0).congr_fderiv (by ext u; simp [p, d]; ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp; ring)
  · exact (mkFD 10 (-20) 2 3 1).congr_fderiv (by ext u; simp [p, d]; ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp; ring)
  · exact (mkFD (-10) 0 3 3 2).congr_fderiv (by ext u; simp [p, d]; ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp; ring)
  · exact (mkFD (-10) 0 3 3 3).congr_fderiv (by ext u; simp [p, d]; ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp; ring)

private lemma isAsympStableEquilibrium_ex4CoreField_of_diag_neg {lam : ℝ} {xStar : Fin 4 → ℝ}
    (hx0 : ex4CoreField xStar lam = 0)
    (hd3 : -10 + 15 * lam - 200 * xStar 3 < 0) (hd2 : 15 * lam - 200 * xStar 2 < 0)
    (hd1 : 15 * lam - 200 * xStar 1 < 0) (hd0 : 15 * lam - 200 * xStar 0 < 0) :
    ODE.IsAsympStableEquilibrium (fun x ↦ ex4CoreField x lam) xStar := by
  let e := ex4RevEquiv; let uStar : Fin 4 → ℝ := e xStar
  let wField : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u ↦ e (ex4CoreField (e.symm u) lam)
  have hw_cd : ContDiff ℝ 1 wField := e.contDiff.comp
    (((((isSmoothParamScalarResponse_slotCoreParamResponse ex4Source contDiff_ex4CoreG).slice
      lam).contDiff_scalarField).of_le (by decide)).comp e.symm.contDiff)
  have hw0 : wField uStar = 0 := by simp [wField, uStar, hx0]
  rcases hasFDerivAt_ex4CoreField lam xStar with ⟨hf0, hf1, hf2, hf3⟩
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
  let d : Fin 4 → ℝ := fun k ↦ 15 * lam - 200 * xStar k
  have hcomp_rev : ∀ {k : Fin 4} {L : (Fin 4 → ℝ) →L[ℝ] ℝ},
      HasFDerivAt (fun x ↦ ex4CoreField x lam k) L xStar →
      HasFDerivAt (fun u ↦ ex4CoreField (e.symm u) lam k)
        (L.comp (e.symm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))) uStar := fun {k} {L} hf ↦
    (show HasFDerivAt (fun x ↦ ex4CoreField x lam k) L (e.symm uStar) by
      rwa [e.symm_apply_apply]).comp uStar
      (e.symm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).hasFDerivAt
  have hes : ∀ (u : Fin 4 → ℝ) (k : Fin 4), e.symm u k = u k.rev := fun _ _ ↦ rfl
  have hfd_w0 : HasFDerivAt (fun u ↦ wField u 0) ((-10 + d 3) • p 0) uStar :=
    (hcomp_rev hf3).congr_fderiv (by ext u; simp [p, d, hes])
  have hfd_w1 : HasFDerivAt (fun u ↦ wField u 1) (-(10 : ℝ) • p 0 + d 2 • p 1) uStar :=
    (hcomp_rev hf2).congr_fderiv (by ext u; simp [p, d, hes]; ring)
  have hfd_w2 : HasFDerivAt (fun u ↦ wField u 2)
      (-(20 : ℝ) • p 0 + (10 : ℝ) • p 1 + d 1 • p 2) uStar :=
    (hcomp_rev hf1).congr_fderiv (by ext u; simp [p, d, hes]; ring)
  have hfd_w3 : HasFDerivAt (fun u ↦ wField u 3)
      (-(20 : ℝ) • p 1 + (10 : ℝ) • p 2 + d 0 • p 3) uStar :=
    (hcomp_rev hf0).congr_fderiv (by ext u; simp [p, d, hes]; ring)
  rw [← ODE.isAsympStableEquilibrium_conj_iff e]
  refine ODE.isAsympStableEquilibrium_of_lowerTriangular_neg hw_cd hw0
    (fin4_cases
      (fin4_cases (fun _ ↦ by omega)
        (fun _ ↦ by rw [hfd_w0.fderiv]; simp [p, show (0 : Fin 4) ≠ 1 by decide])
        (fun _ ↦ by rw [hfd_w0.fderiv]; simp [p, show (0 : Fin 4) ≠ 2 by decide])
        (fun _ ↦ by rw [hfd_w0.fderiv]; simp [p, show (0 : Fin 4) ≠ 3 by decide]))
      (fin4_cases (fun _ ↦ by omega) (fun _ ↦ by omega)
        (fun _ ↦ by rw [hfd_w1.fderiv]; simp [p, show (0 : Fin 4) ≠ 2 by decide,
          show (1 : Fin 4) ≠ 2 by decide])
        (fun _ ↦ by rw [hfd_w1.fderiv]; simp [p, show (0 : Fin 4) ≠ 3 by decide,
          show (1 : Fin 4) ≠ 3 by decide]))
      (fin4_cases (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
        (fun _ ↦ by rw [hfd_w2.fderiv]; simp [p, show (0 : Fin 4) ≠ 3 by decide,
          show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]))
      (fin4_cases (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)))
    (fin4_cases (by rw [hfd_w0.fderiv]; simp [p, d]; linarith)
      (by rw [hfd_w1.fderiv]; simp [p, d, show (0 : Fin 4) ≠ 1 by decide]; linarith)
      (by rw [hfd_w2.fderiv]; simp [p, d, show (0 : Fin 4) ≠ 2 by decide,
        show (1 : Fin 4) ≠ 2 by decide]; linarith)
      (by rw [hfd_w3.fderiv]; simp [p, d, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 3 by decide]; linarith))

/-- Synchronous steady-state branch $x = 0$, $y_0 = y_1 = -\lambda / 5$ of `ex4Field`. -/
noncomputable def ex4SyncBranch (lam : ℝ) : AugNode (Fin 4) → ℝ :=
  Sum.elim (0 : Fin 4 → ℝ) (fun _ ↦ -lam / 5)

/-- For all $\lambda < 0$, the origin $x = 0$ is an exact, locally asymptotically stable equilibrium
of `ex4CoreField · lam`. -/
theorem isAsympStableEquilibrium_ex4CoreField_zero {lam : ℝ} (hlam : lam < 0) :
    ex4CoreField 0 lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun x ↦ ex4CoreField x lam) 0 := by
  have hx0 : ex4CoreField 0 lam = 0 :=
    funext (fin4_cases (by simp) (by simp) (by simp) (by simp))
  exact ⟨hx0, isAsympStableEquilibrium_ex4CoreField_of_diag_neg hx0
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)⟩

/-- For all $\lambda < 0$, `ex4SyncBranch lam` is an exact, locally asymptotically stable
equilibrium of `ex4Field · lam`. -/
theorem isAsympStableEquilibrium_ex4SyncBranch {lam : ℝ} (hlam : lam < 0) :
    ex4Field (ex4SyncBranch lam) lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ ex4Field z lam) (ex4SyncBranch lam) := by
  rcases isAsympStableEquilibrium_ex4CoreField_zero hlam with ⟨hx0, hst⟩
  have hy0 : ex4EquilY 0 lam = fun _ ↦ -lam / 5 :=
    funext (fin2_cases (by simp [ex4EquilY0]) (by simp [ex4EquilY1]))
  have htr := isAsympStableEquilibrium_ex4Field_iff hx0
  change ex4Field (Sum.elim 0 fun _ ↦ -lam / 5) lam = 0 ∧
    ODE.IsAsympStableEquilibrium (fun z ↦ ex4Field z lam) (Sum.elim 0 fun _ ↦ -lam / 5)
  rw [← hy0]; exact ⟨htr.1, htr.2.mpr hst⟩

end Ex4DynamicsAndSync

/-! ### 4. Amplified Branch, Quarter-Power Puiseux Expansion, and $O(\lambda^{11/4})$ Splitting -/

section Ex4AmplifiedBranchAndSplitting

/-- Explicit amplified synchrony-breaking core steady-state branch of `ex4CoreField` for
$\lambda > 0$: $x_3 = 0$, $x_2 = \frac{3}{20}\lambda$,
$x_1 = \frac{15\lambda + \sqrt{225\lambda^2 + 600\lambda}}{200}$, and
$x_0 = \frac{15\lambda + \sqrt{225\lambda^2 + 400(10 x_1 - 20 x_2)}}{200}$. -/
noncomputable def ex4Branch (lam : ℝ) : Fin 4 → ℝ :=
  let x2 := (3 / 20) * lam
  let x1 := (15 * lam + Real.sqrt (225 * lam ^ 2 + 600 * lam)) / 200
  let x0 := (15 * lam + Real.sqrt (225 * lam ^ 2 + 400 * (10 * x1 - 20 * x2))) / 200
  ![x0, x1, x2, 0]

@[simp, grind =] theorem ex4Branch_three_apply (lam : ℝ) : ex4Branch lam 3 = 0 := by rfl
@[simp, grind =] theorem ex4Branch_two_apply (lam : ℝ) : ex4Branch lam 2 = (3 / 20) * lam := by rfl
@[simp, grind =] theorem ex4Branch_one_apply (lam : ℝ) :
    ex4Branch lam 1 = (15 * lam + Real.sqrt (225 * lam ^ 2 + 600 * lam)) / 200 := by rfl
@[simp, grind =] theorem ex4Branch_zero_apply (lam : ℝ) :
    ex4Branch lam 0 =
      (15 * lam + Real.sqrt (225 * lam ^ 2 + 400 * (10 * ex4Branch lam 1 - 20 * ex4Branch lam 2))) /
        200 := by rfl

/-- Six-node augmented amplified steady-state branch on `ex4Net` lifting `ex4Branch` via
`ex4EquilY`. -/
noncomputable def ex4AugBranch (lam : ℝ) : AugNode (Fin 4) → ℝ :=
  Sum.elim (ex4Branch lam) (ex4EquilY (ex4Branch lam) lam)

theorem ex4AugBranch_def (lam : ℝ) :
    ex4AugBranch lam = Sum.elim (ex4Branch lam) (ex4EquilY (ex4Branch lam) lam) := by rfl

private lemma ex4Branch_disc_pos {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / 10)) :
    0 < 225 * lam ^ 2 + 600 * lam ∧
      0 < 10 * ex4Branch lam 1 - 20 * ex4Branch lam 2 ∧
      0 < 225 * lam ^ 2 + 400 * (10 * ex4Branch lam 1 - 20 * ex4Branch lam 2) := by
  rcases hlam with ⟨hpos, hlt⟩
  have hd1 : 0 < 225 * lam ^ 2 + 600 * lam := by positivity
  have h45_lt : 45 * lam < Real.sqrt (225 * lam ^ 2 + 600 * lam) :=
    (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
  have h10_20 : 0 < 10 * ex4Branch lam 1 - 20 * ex4Branch lam 2 := by
    rw [ex4Branch_one_apply, ex4Branch_two_apply]; linarith
  exact ⟨hd1, h10_20, by positivity⟩

/-- For every $\lambda \in (0, 1 / 10)$, `ex4Branch lam` is an exact, locally asymptotically stable
equilibrium of `ex4CoreField · lam`. -/
theorem isAsympStableEquilibrium_ex4Branch {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / 10)) :
    ex4CoreField (ex4Branch lam) lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun x ↦ ex4CoreField x lam) (ex4Branch lam) := by
  rcases ex4Branch_disc_pos hlam with ⟨hd1, _, hd0⟩
  have hsq1 := Real.sq_sqrt hd1.le; have hsq0 := Real.sq_sqrt hd0.le
  have heq : ex4CoreField (ex4Branch lam) lam = 0 := by
    ext i; revert i; refine fin4_cases ?_ ?_ ?_ ?_
    · rw [Pi.zero_apply, ex4CoreField_zero_apply, ex4Branch_zero_apply]
      linear_combination -hsq0 / 400
    · rw [Pi.zero_apply, ex4CoreField_one_apply, ex4Branch_one_apply, ex4Branch_two_apply,
        ex4Branch_three_apply]
      linear_combination -hsq1 / 400
    · rw [Pi.zero_apply, ex4CoreField_two_apply, ex4Branch_two_apply, ex4Branch_three_apply]; ring
    · rw [Pi.zero_apply, ex4CoreField_three_apply, ex4Branch_three_apply]; ring
  exact ⟨heq, isAsympStableEquilibrium_ex4CoreField_of_diag_neg heq
    (by rw [ex4Branch_three_apply]; linarith [hlam.2])
    (by rw [ex4Branch_two_apply]; linarith [hlam.1])
    (by rw [ex4Branch_one_apply]; linarith [Real.sqrt_pos.mpr hd1])
    (by rw [ex4Branch_zero_apply]; linarith [Real.sqrt_pos.mpr hd0])⟩

/-- For every $\lambda \in (0, 1 / 10)$, `ex4AugBranch lam` is an exact, locally asymptotically
stable equilibrium of `ex4Field · lam`. -/
theorem isAsympStableEquilibrium_ex4AugBranch {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / 10)) :
    ex4Field (ex4AugBranch lam) lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ ex4Field z lam) (ex4AugBranch lam) := by
  rcases isAsympStableEquilibrium_ex4Branch hlam with ⟨heq, hst⟩
  have htr := isAsympStableEquilibrium_ex4Field_iff heq
  rw [ex4AugBranch_def]; exact ⟨htr.1, htr.2.mpr hst⟩

/-- Closed quarter-integer exponent grid $\Upsilon = \{m / 4 \mid 1 \le m \le 11\} \subseteq
(0, 11 / 4]$ supporting the Puiseux expansion of `ex4Branch`. -/
noncomputable def ex4QuarterGrid : Finset ℝ :=
  (Finset.Icc 1 11).image fun m : ℕ ↦ (m : ℝ) / 4

/-- `ex4QuarterGrid` is an additively closed exponent grid on `(0, 11 / 4]`. -/
theorem isClosedExponentGrid_ex4QuarterGrid : IsClosedExponentGrid ex4QuarterGrid (11 / 4) := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, fun _ ↦
    Finset.mem_image.mpr ⟨4, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
  · rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm11⟩
    exact ⟨by positivity [show (1 : ℝ) ≤ m from by exact_mod_cast hm1],
      by linarith [show (m : ℝ) ≤ 11 from by exact_mod_cast hm11]⟩
  · rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨a + b, Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp ha).1; omega,
       by exact_mod_cast (by push_cast; linarith : ((a + b : ℕ) : ℝ) ≤ 11)⟩, ?_⟩
    push_cast; ring

private lemma rpow_quarter_pow {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) :
    (lam ^ (1 / 4 : ℝ)) ^ m = lam ^ ((m : ℝ) / 4) := by
  rw [← Real.rpow_natCast (lam ^ (1 / 4 : ℝ)) m, ← Real.rpow_mul hlam]
  exact congrArg (lam ^ ·) (by ring)

private lemma sub_taylor11_isBigO {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg_sm : ContDiffAt ℝ ∞ g 0) :
    (fun u : ℝ ↦ g u - ∑ m ∈ Finset.Icc (1 : ℕ) 11,
      (iteratedDeriv m g 0 / (m.factorial : ℝ)) * u ^ m) =O[𝓝 0] (fun u ↦ u ^ 12) := by
  obtain ⟨U, hU_mem, hU_cd⟩ := (hg_sm.of_le (by decide : ((12 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffOn
    le_rfl (by simp)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
  let I : Set ℝ := Set.Ioo (-r) r; have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hr_pos⟩
  have ho := taylor_isLittleO (convex_Ioo (-r) r) h0I <| hU_cd.mono fun y hy ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hy)
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds h0I.1 h0I.2)] at ho
  let c : ℕ → ℝ := fun m ↦ iteratedDeriv m g 0 / (m.factorial : ℝ)
  have hit_eq : ∀ m : ℕ, iteratedDerivWithin m g I 0 = iteratedDeriv m g 0 :=
    fun _ ↦ iteratedDerivWithin_of_isOpen isOpen_Ioo h0I
  refine ((ho.isBigO.congr_right fun _ ↦ by ring).add
    ((isBigO_refl (fun u : ℝ ↦ u ^ 12) (𝓝 0)).const_mul_left (c 12))).congr_left fun u ↦ ?_
  rw [taylor_within_apply, show Finset.range 13 = insert 0 (insert 12 (Finset.Icc 1 11)) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    show ((Nat.factorial 0 : ℝ)⁻¹ * (u - 0) ^ 0) • iteratedDerivWithin 0 g I 0 = 0 by simp [hg0],
    zero_add, hit_eq 12, Finset.sum_congr rfl fun m _ ↦
      show ((m.factorial : ℝ)⁻¹ * (u - 0) ^ m) • iteratedDerivWithin m g I 0 = c m * u ^ m by
        rw [hit_eq m, sub_zero, smul_eq_mul]; dsimp [c]; ring,
    sub_zero, smul_eq_mul]
  dsimp [c]; ring

private noncomputable def ex4BranchUniformized : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩ => fun u ↦
      (15 * u ^ 4 +
        u * Real.sqrt (20 * Real.sqrt (600 + 225 * u ^ 4) - 900 * u ^ 2 + 225 * u ^ 6)) / 200
  | ⟨1, _⟩ => fun u ↦ (15 * u ^ 4 + u ^ 2 * Real.sqrt (600 + 225 * u ^ 4)) / 200
  | ⟨2, _⟩ => fun u ↦ (3 / 20) * u ^ 4
  | ⟨3, _⟩ => fun _ ↦ 0

private lemma ex4BranchUniformized_props (i : Fin 4) :
    ex4BranchUniformized i 0 = 0 ∧
      ContDiffAt ℝ ∞ (ex4BranchUniformized i) 0 ∧
      ∀ {u : ℝ}, 0 ≤ u → ex4Branch (u ^ 4) i = ex4BranchUniformized i u := by
  have hs1_sm : ContDiffAt ℝ ∞ (fun u : ℝ ↦ Real.sqrt (600 + 225 * u ^ 4)) 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 4))).sqrt (by norm_num)
  have hs0_ne : 20 * Real.sqrt (600 + 225 * (0 : ℝ) ^ 4) - 900 * (0 : ℝ) ^ 2 +
      225 * (0 : ℝ) ^ 6 ≠ 0 := by
    simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 6 ≠ 0), mul_zero, add_zero, sub_zero]
    exact (by positivity : (0 : ℝ) < 20 * Real.sqrt 600).ne'
  have hs0_sm : ContDiffAt ℝ ∞
      (fun u : ℝ ↦ Real.sqrt (20 * Real.sqrt (600 + 225 * u ^ 4) - 900 * u ^ 2 + 225 * u ^ 6)) 0 :=
    (((contDiffAt_const.mul hs1_sm).sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).add
      (contDiffAt_const.mul (contDiffAt_id.pow 6))).sqrt hs0_ne
  have heq1 : ∀ {u : ℝ}, 0 ≤ u → ex4Branch (u ^ 4) 1 = ex4BranchUniformized 1 u := fun {u} _ ↦ by
    dsimp [ex4BranchUniformized]; rw [ex4Branch_one_apply]
    rw [show 225 * (u ^ 4) ^ 2 + 600 * u ^ 4 = (u ^ 2) ^ 2 * (600 + 225 * u ^ 4) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg u)]
  revert i; refine fin4_cases ?_ ?_ ?_ ?_
  · refine ⟨by simp [ex4BranchUniformized],
      ((contDiffAt_const.mul (contDiffAt_id.pow 4)).add (contDiffAt_id.mul hs0_sm)).div_const 200,
      fun {u} hu ↦ ?_⟩
    rw [ex4Branch_zero_apply, heq1 hu, ex4Branch_two_apply]; dsimp [ex4BranchUniformized]
    rw [show 225 * (u ^ 4) ^ 2 +
        400 * (10 * ((15 * u ^ 4 + u ^ 2 * Real.sqrt (600 + 225 * u ^ 4)) / 200) -
          20 * (3 / 20 * u ^ 4)) =
        u ^ 2 * (20 * Real.sqrt (600 + 225 * u ^ 4) - 900 * u ^ 2 + 225 * u ^ 6) by ring,
      Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
  · exact ⟨by simp [ex4BranchUniformized],
      ((contDiffAt_const.mul (contDiffAt_id.pow 4)).add
        ((contDiffAt_id.pow 2).mul hs1_sm)).div_const 200, fun {u} hu ↦ heq1 hu⟩
  · exact ⟨by simp [ex4BranchUniformized], contDiffAt_const.mul (contDiffAt_id.pow 4),
      fun {_} _ ↦ rfl⟩
  · exact ⟨rfl, contDiffAt_const, fun {_} _ ↦ rfl⟩

private lemma hasGridExpansion_of_quarter_uniformized {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hg_sm : ContDiffAt ℝ ∞ g 0) :
    HasGridExpansion ex4QuarterGrid (11 / 4) (fun lam ↦ g (lam ^ (1 / 4 : ℝ))) := by
  let c : ℕ → ℝ := fun m ↦ iteratedDeriv m g 0 / (m.factorial : ℝ)
  let A : ℝ → ℝ := fun p ↦ ∑ m ∈ Finset.Icc (1 : ℕ) 11, if (m : ℝ) / 4 = p then c m else 0
  have hA_eval : ∀ m ∈ Finset.Icc (1 : ℕ) 11, A ((m : ℝ) / 4) = c m := fun m hm ↦ by
    have heq : ∀ k ∈ Finset.Icc (1 : ℕ) 11,
        (if (k : ℝ) / 4 = (m : ℝ) / 4 then c k else 0) = if k = m then c k else 0 := fun k _ ↦ by
      simp [show (k : ℝ) / 4 = (m : ℝ) / 4 ↔ k = m from
        ⟨fun h ↦ Nat.cast_injective (by linarith : (k : ℝ) = (m : ℝ)), fun h ↦ h ▸ rfl⟩]
    dsimp only [A]; rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']; simp [hm]
  have hcomp_O := (sub_taylor11_isBigO hg0 hg_sm).comp_tendsto
    (tendsto_rpow_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨isClosedExponentGrid_ex4QuarterGrid.1, A, 1 / 4, by norm_num, hcomp_O.congr' ?_ ?_⟩
  · filter_upwards [eventually_pos_nhdsGT] with lam hlam
    dsimp only [Function.comp_apply, c, ex4QuarterGrid]
    rw [Finset.sum_image fun a _ b _ hab ↦ Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))]
    refine congrArg (g (lam ^ (1 / 4 : ℝ)) - ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
    rw [hA_eval m hm, rpow_quarter_pow hlam.le m]
  · filter_upwards [eventually_pos_nhdsGT] with lam hlam
    dsimp only [Function.comp_apply]; rw [rpow_quarter_pow hlam.le 12]; norm_num

/-- Complete asymptotic, Puiseux-grid, and order invariants of the amplified feedforward branch
`ex4Branch`: $x_0 \sim \lambda^{1/4}$, $x_1 \sim \lambda^{1/2}$, $x_2 \sim \lambda^1$, $x_3 = 0$,
$x_2 - x_3 \sim \lambda^1$, full synchrony-breaking with pairwise orders
$(1/4, 1/4, 1/4, 1/2, 1/2, 1)$ and $\bar{p} = 11 / 4$, grid expansion over `ex4QuarterGrid`,
`HasPuiseuxAnsatz ex4Branch`, and $\min_i s_i = \hat{p} = \tilde{p} = 1 / 4$. -/
theorem ex4Branch_invariants :
    HasAsymptoticPower (fun lam ↦ ex4Branch lam 0) (1 / 4) ∧
      HasAsymptoticPower (fun lam ↦ ex4Branch lam 1) (1 / 2) ∧
      HasAsymptoticPower (fun lam ↦ ex4Branch lam 2) 1 ∧
      (∀ lam, ex4Branch lam 3 = 0) ∧
      HasAsymptoticPower (fun lam ↦ ex4Branch lam 2 - ex4Branch lam 3) 1 ∧
      IsFullySyncBreaking ex4Branch ∧
      pairOrder ex4Branch 1 0 = 1 / 4 ∧
      pairOrder ex4Branch 2 0 = 1 / 4 ∧
      pairOrder ex4Branch 3 0 = 1 / 4 ∧
      pairOrder ex4Branch 2 1 = 1 / 2 ∧
      pairOrder ex4Branch 3 1 = 1 / 2 ∧
      pairOrder ex4Branch 3 2 = 1 ∧
      asynchronyOrder ex4Branch = 11 / 4 ∧
      (∀ i : Fin 4, HasGridExpansion ex4QuarterGrid (11 / 4) (fun lam ↦ ex4Branch lam i)) ∧
      HasPuiseuxAnsatz ex4Branch ∧
      minCompOrder ex4Branch = 1 / 4 ∧
      paperHatOrder ex4Branch = 1 / 4 ∧
      genericComponentOrder ex4Branch = 1 / 4 := by
  have hu4 : ∀ {lam : ℝ}, 0 < lam → (lam ^ (1 / 4 : ℝ)) ^ 4 = lam := fun {lam} hlam ↦ by
    rw [rpow_quarter_pow hlam.le 4]; norm_num
  have hexp : ∀ i : Fin 4, HasGridExpansion ex4QuarterGrid (11 / 4) (fun lam ↦ ex4Branch lam i) :=
    fun i ↦ by
      rcases ex4BranchUniformized_props i with ⟨hg0, hg_sm, heq⟩
      exact (hasGridExpansion_of_quarter_uniformized hg0 hg_sm).congr_eventuallyEq
        (eventually_pos_nhdsGT.mono fun lam hlam ↦ by
          have h := heq (Real.rpow_nonneg hlam.le (1 / 4)); rw [hu4 hlam] at h; exact h.symm)
  have hp2 : HasAsymptoticPower (fun lam ↦ ex4Branch lam 2) 1 :=
    (hasAsymptoticPower_const_mul_rpow (by norm_num : (3 / 20 : ℝ) ≠ 0) 1).congr_eventuallyEq
      (eventually_pos_nhdsGT.mono fun _ _ ↦ by simp [Real.rpow_one])
  have hp23 : HasAsymptoticPower (fun lam ↦ ex4Branch lam 2 - ex4Branch lam 3) 1 :=
    hp2.congr_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  have hp1 : HasAsymptoticPower (fun lam ↦ ex4Branch lam 1) (1 / 2) := by
    refine hasAsymptoticPower_iff_tendsto_div.mpr ⟨Real.sqrt 600 / 200, by positivity, ?_⟩
    have hc : Continuous (fun lam : ℝ ↦ Real.sqrt (600 + 225 * lam)) := by fun_prop
    have hlim : Tendsto (fun lam : ℝ ↦
        (15 * lam ^ (1 / 2 : ℝ) + Real.sqrt (600 + 225 * lam)) / 200)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 600 / 200)) := by
      simpa using (((tendsto_rpow_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 15).add
        (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)).div_const 200
    refine hlim.congr' (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
    have h1_val := (ex4BranchUniformized_props 1).2.2 (Real.rpow_nonneg hlam.le (1 / 4))
    rw [hu4 hlam] at h1_val; dsimp only; rw [h1_val]
    dsimp [ex4BranchUniformized]; rw [hu4 hlam, rpow_quarter_pow hlam.le 2]
    norm_num [show (2 : ℝ) / 4 = 1 / 2 by norm_num]
    have hlam_split : lam = lam ^ (1 / 2 : ℝ) * lam ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hlam]; norm_num
    conv_rhs => enter [1, 1, 1]; rw [hlam_split]
    field_simp [(Real.rpow_pos_of_pos hlam (1 / 2)).ne']
  have hp0 : HasAsymptoticPower (fun lam ↦ ex4Branch lam 0) (1 / 4) := by
    let c0 : ℝ := Real.sqrt (20 * Real.sqrt 600) / 200
    refine hasAsymptoticPower_iff_tendsto_div.mpr
      ⟨c0, (div_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)).ne', ?_⟩
    let rad0 : ℝ → ℝ := fun u ↦
      Real.sqrt (20 * Real.sqrt (600 + 225 * u ^ 4) - 900 * u ^ 2 + 225 * u ^ 6)
    have hrad_cont : Continuous rad0 := by dsimp [rad0]; fun_prop
    have hu_tend := tendsto_rpow_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)
    have hr0 : rad0 0 = Real.sqrt (20 * Real.sqrt 600) := by simp [rad0]
    have hlim : Tendsto (fun lam : ℝ ↦
        (15 * (lam ^ (1 / 4 : ℝ)) ^ 3 + rad0 (lam ^ (1 / 4 : ℝ))) / 200)
        (𝓝[>] (0 : ℝ)) (𝓝 c0) := by
      simpa [c0, ← hr0] using
        (((hu_tend.pow 3).const_mul 15).add ((hrad_cont.tendsto 0).comp hu_tend)).div_const 200
    refine hlim.congr' (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
    have h0_val := (ex4BranchUniformized_props 0).2.2 (Real.rpow_nonneg hlam.le (1 / 4))
    rw [hu4 hlam] at h0_val; dsimp only; rw [h0_val]
    dsimp [ex4BranchUniformized, rad0]; field_simp [(Real.rpow_pos_of_pos hlam (1 / 4)).ne']
  have hx3_O : (fun lam ↦ ex4Branch lam 3) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) := by
    simpa using isBigO_zero (fun lam : ℝ ↦ lam ^ (1 : ℝ)) (𝓝[>] (0 : ℝ))
  rcases ex4Amplified_invariants hp0 hp1 hp2.isBigO hx3_O hp23 with
    ⟨hfsb, ho10, ho20, ho30, ho21, ho31, ho32, hasync, _, hord⟩
  have hansatz : HasPuiseuxAnsatz ex4Branch :=
    ⟨ex4QuarterGrid, hasync ▸ isClosedExponentGrid_ex4QuarterGrid.1, fun i ↦ hasync ▸ hexp i⟩
  rcases hord hansatz with ⟨hmin, hhat, hgen⟩
  exact ⟨hp0, hp1, hp2, ex4Branch_three_apply, hp23, hfsb, ho10, ho20, ho30, ho21, ho31, ho32,
    hasync, hexp, hansatz, hmin, hhat, hgen⟩

private lemma iteratedDeriv_trigKernel_six : iteratedDeriv 6 trigKernel 0 = -1 := by
  have hd : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → deriv f = f' :=
    fun _ _ h ↦ funext fun x ↦ (h x).deriv
  have hd1 : deriv trigKernel = fun x ↦ Real.cos x - Real.sin x := hd _ _ fun x ↦
    ((((Real.hasDerivAt_sin x).add (Real.hasDerivAt_cos x)).sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall trigKernel_def)).congr_deriv (by ring)
  have hd2 : deriv (fun x ↦ Real.cos x - Real.sin x) = fun x ↦ -Real.sin x - Real.cos x :=
    hd _ _ fun x ↦ ((Real.hasDerivAt_cos x).sub (Real.hasDerivAt_sin x)).congr_deriv (by ring)
  have hd3 : deriv (fun x ↦ -Real.sin x - Real.cos x) = fun x ↦ -Real.cos x + Real.sin x :=
    hd _ _ fun x ↦ ((Real.hasDerivAt_sin x).neg.sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hd4 : deriv (fun x ↦ -Real.cos x + Real.sin x) = fun x ↦ Real.sin x + Real.cos x :=
    hd _ _ fun x ↦ ((Real.hasDerivAt_cos x).neg.add (Real.hasDerivAt_sin x)).congr_deriv (by ring)
  have hd5 : deriv (fun x ↦ Real.sin x + Real.cos x) = fun x ↦ Real.cos x - Real.sin x :=
    hd _ _ fun x ↦ ((Real.hasDerivAt_sin x).add (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  rw [show (6 : ℕ) = 5 + 1 from rfl, iteratedDeriv_succ, show (5 : ℕ) = 4 + 1 from rfl,
    iteratedDeriv_succ, show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
    show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
    iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3, hd4, hd5, hd2]
  simp

private noncomputable def trigTaylorCoeff (m : ℕ) : ℝ :=
  iteratedDeriv m trigKernel 0 / (m.factorial : ℝ)

private noncomputable def ex4SliceLinPoly (σ : EvenPerm 4) : MvPolynomial (EvenPerm 4 × Fin 3) ℝ :=
  MvPolynomial.C 6 * MvPolynomial.X (σ, 0) + MvPolynomial.C 2 * MvPolynomial.X (σ, 1) -
    MvPolynomial.C 5 * MvPolynomial.X (σ, 2)

private noncomputable def ex4PowerSumPoly (m : ℕ) : MvPolynomial (EvenPerm 4 × Fin 3) ℝ :=
  ∑ σ : EvenPerm 4, (ex4SliceLinPoly σ) ^ m

private lemma isHalfSymmetricPoly_ex4PowerSumPoly (m : ℕ) :
    IsHalfSymmetricPoly (ex4PowerSumPoly m) := by
  rw [isHalfSymmetricPoly_iff]; intro π; unfold ex4PowerSumPoly ex4SliceLinPoly; rw [map_sum]
  simp only [map_pow, map_sub, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
    Prod.map_apply, id_eq]
  exact Equiv.sum_comp π fun σ ↦
    (MvPolynomial.C 6 * MvPolynomial.X (σ, (0 : Fin 3)) +
      MvPolynomial.C 2 * MvPolynomial.X (σ, 1) - MvPolynomial.C 5 * MvPolynomial.X (σ, 2)) ^ m

private lemma totalDegree_ex4PowerSumPoly_le (m : ℕ) :
    (ex4PowerSumPoly m).totalDegree ≤ m := by
  unfold ex4PowerSumPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  have hcm : ∀ (c : ℝ) (v : EvenPerm 4 × Fin 3),
      (MvPolynomial.C c * MvPolynomial.X v).totalDegree ≤ 1 := fun c v ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,
      MvPolynomial.totalDegree_X])
  have hlin : (ex4SliceLinPoly σ).totalDegree ≤ 1 := by
    unfold ex4SliceLinPoly
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hcm _ _) (hcm _ _))) (hcm _ _))
  exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left m hlin)

private lemma eval_diffSubstPoly_ex4PowerSumPoly (m : ℕ) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)) =
      (∑ σ : EvenPerm 4,
        (6 * evenSlice x σ 0 + 2 * evenSlice x σ 1 - 5 * evenSlice x σ 2) ^ m) -
      (∑ τ : OddPerm 4,
        (6 * oddSlice x τ 0 + 2 * oddSlice x τ 1 - 5 * oddSlice x τ 2) ^ m) := by
  rw [eval_diffSubstPoly, evalOdd_def, evalHalfPoly_apply, evalHalfPoly_apply]
  unfold ex4PowerSumPoly ex4SliceLinPoly
  simp only [map_sum, map_pow, map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Function.uncurry_apply_pair, Function.comp_apply]
  rw [Equiv.sum_comp (oddPermEquiv (by decide : 1 ≤ 3)) fun τ ↦
    (6 * oddSlice x τ 0 + 2 * oddSlice x τ 1 - 5 * oddSlice x τ 2) ^ m]

private lemma eval_vandermondePoly_four (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (vandermondePoly ℝ 4) =
      (x 1 - x 0) * ((x 2 - x 0) * (x 2 - x 1)) *
        ((x 3 - x 0) * ((x 3 - x 1) * (x 3 - x 2))) := by
  rw [eval_vandermondePoly, Fin.prod_univ_four,
    show Finset.Iio (0 : Fin 4) = ∅ by decide, show Finset.Iio (1 : Fin 4) = {0} by decide,
    show Finset.Iio (2 : Fin 4) = {0, 1} by decide,
    show Finset.Iio (3 : Fin 4) = {0, 1, 2} by decide,
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2), one_mul]

private def ex4TestVecZ : Fin 4 → ℤ := ![-1, 0, 1, 2]

private lemma ex4SignedPowerSum6_int :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
      (6 * ex4TestVecZ (σ 1) + 2 * ex4TestVecZ (σ 2) - 5 * ex4TestVecZ (σ 3)) ^ 6) =
      13305600 := by decide

private lemma eval_testVec_diffSubstPoly_six :
    MvPolynomial.eval (fun i : Fin 4 ↦ (ex4TestVecZ i : ℝ))
        (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly 6)) = 13305600 := by
  let xR : Fin 4 → ℝ := fun i ↦ (ex4TestVecZ i : ℝ)
  let term : Equiv.Perm (Fin 4) → ℝ := fun σ ↦ (6 * xR (σ 1) + 2 * xR (σ 2) - 5 * xR (σ 3)) ^ 6
  rw [eval_diffSubstPoly_ex4PowerSumPoly]
  have hev : (∑ σ : EvenPerm 4,
      (6 * evenSlice xR σ 0 + 2 * evenSlice xR σ 1 - 5 * evenSlice xR σ 2) ^ 6) =
      ∑ σ ∈ Equiv.Perm.ofSign (α := Fin 4) 1, ((Equiv.Perm.sign σ : ℤ) : ℝ) * term σ := by
    simp only [evenSlice_apply, permSlice_apply]; change ∑ σ : EvenPerm 4, term σ.1 = _
    rw [← Finset.sum_subtype (Equiv.Perm.ofSign 1) (fun _ ↦ Equiv.Perm.mem_ofSign) term]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [Equiv.Perm.mem_ofSign.mp hσ, Units.val_one, Int.cast_one, one_mul]
  have hodd : -(∑ τ : OddPerm 4,
      (6 * oddSlice xR τ 0 + 2 * oddSlice xR τ 1 - 5 * oddSlice xR τ 2) ^ 6) =
      ∑ σ ∈ Equiv.Perm.ofSign (α := Fin 4) (-1), ((Equiv.Perm.sign σ : ℤ) : ℝ) * term σ := by
    simp only [oddSlice_apply, permSlice_apply]; change -(∑ τ : OddPerm 4, term τ.1) = _
    rw [← Finset.sum_neg_distrib,
      ← Finset.sum_subtype (Equiv.Perm.ofSign (-1)) (fun _ ↦ Equiv.Perm.mem_ofSign)
        (fun σ ↦ -term σ)]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [Equiv.Perm.mem_ofSign.mp hσ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
  rw [sub_eq_add_neg, hev, hodd, ← Finset.sum_disjUnion Equiv.Perm.ofSign_disjoint,
    Equiv.Perm.ofSign_disjUnion]
  simpa [term, xR] using congrArg (Int.cast : ℤ → ℝ) ex4SignedPowerSum6_int

private lemma diffSubstPoly_ex4PowerSumPoly_lt_six {m : ℕ} (hm : m < 6) :
    diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m) = 0 := by
  obtain ⟨S, hS⟩ := exists_mul_vandermondePoly_of_isHalfSymmetricPoly (by decide : 1 ≤ 3)
    (isHalfSymmetricPoly_ex4PowerSumPoly m)
  by_cases hS0 : S = 0
  · rw [hS, hS0, zero_mul]
  · exfalso
    have := (totalDegree_add_le_of_diffSubstPoly_eq_mul (by decide : 1 ≤ 3) hS hS0).trans
      (totalDegree_ex4PowerSumPoly_le m)
    omega

private lemma diffSubstPoly_ex4PowerSumPoly_six :
    diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly 6) =
      MvPolynomial.C 1108800 * vandermondePoly ℝ 4 := by
  obtain ⟨S, hS⟩ := exists_mul_vandermondePoly_of_isHalfSymmetricPoly (by decide : 1 ≤ 3)
    (isHalfSymmetricPoly_ex4PowerSumPoly 6)
  have hdeg0 : S.totalDegree = 0 := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have := (totalDegree_add_le_of_diffSubstPoly_eq_mul (by decide : 1 ≤ 3) hS hS0).trans
        (totalDegree_ex4PowerSumPoly_le 6)
      omega
  have hSC : S = MvPolynomial.C (S.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hev := congrArg (MvPolynomial.eval fun i : Fin 4 ↦ (ex4TestVecZ i : ℝ)) hS
  rw [eval_testVec_diffSubstPoly_six, hSC, map_mul, MvPolynomial.eval_C,
    eval_vandermondePoly_four] at hev
  simp only [ex4TestVecZ] at hev
  rw [hS, hSC, show S.coeff 0 = 1108800 by norm_num at hev; linarith]

private lemma exists_zero_const_quotient_of_gt_six {m : ℕ} (hm : 6 < m) :
    ∃ S : MvPolynomial (Fin 4) ℝ,
      MvPolynomial.constantCoeff S = 0 ∧
      diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m) = S * vandermondePoly ℝ 4 := by
  obtain ⟨S, hS⟩ := exists_mul_vandermondePoly_of_isHalfSymmetricPoly (by decide : 1 ≤ 3)
    (isHalfSymmetricPoly_ex4PowerSumPoly m)
  refine ⟨S, ?_, hS⟩
  let x₀ : Fin 4 → ℝ := fun i ↦ (ex4TestVecZ i : ℝ)
  have hhom_diff : ∀ t : ℝ,
      MvPolynomial.eval (t • x₀) (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)) =
        t ^ m * MvPolynomial.eval x₀ (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)) :=
    fun t ↦ by
      rw [eval_diffSubstPoly_ex4PowerSumPoly, eval_diffSubstPoly_ex4PowerSumPoly]
      have hlin : ∀ a b c : ℝ, (6 * (t * a) + 2 * (t * b) - 5 * (t * c)) ^ m =
          t ^ m * (6 * a + 2 * b - 5 * c) ^ m := fun a b c ↦ by
        rw [← mul_pow]; exact congrArg (· ^ m) (by ring)
      simp_rw [evenSlice_apply, oddSlice_apply, permSlice_apply, Pi.smul_apply, smul_eq_mul,
        hlin, ← Finset.mul_sum]; ring
  have hhom_vand : ∀ t : ℝ, MvPolynomial.eval (t • x₀) (vandermondePoly ℝ 4) = 12 * t ^ 6 :=
    fun t ↦ by rw [eval_vandermondePoly_four]; simp [x₀, ex4TestVecZ]; ring
  have hscale : ∀ t : ℝ, t ≠ 0 →
      12 * MvPolynomial.eval (t • x₀) S =
        t ^ (m - 6) *
          MvPolynomial.eval x₀ (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)) := by
    intro t ht
    have heq := congrArg (MvPolynomial.eval (t • x₀)) hS
    rw [hhom_diff, map_mul, hhom_vand,
      show t ^ m = t ^ (m - 6) * t ^ 6 by rw [← pow_add, Nat.sub_add_cancel hm.le]] at heq
    exact mul_right_cancel₀ (pow_ne_zero 6 ht) (by linear_combination -heq)
  have hlim_lhs : Tendsto (fun t : ℝ ↦ 12 * MvPolynomial.eval (t • x₀) S) (𝓝[≠] (0 : ℝ))
      (𝓝 (12 * MvPolynomial.constantCoeff S)) := by
    have hcont : Continuous (fun t : ℝ ↦ 12 * MvPolynomial.eval (t • x₀) S) :=
      continuous_const.mul ((MvPolynomial.continuous_eval S).comp
        (continuous_id.smul continuous_const))
    have h0 : 12 * MvPolynomial.eval ((0 : ℝ) • x₀) S = 12 * MvPolynomial.constantCoeff S := by
      rw [zero_smul, MvPolynomial.eval_zero]
    exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun t : ℝ ↦ t ^ (m - 6) *
      MvPolynomial.eval x₀ (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow (by omega : m - 6 ≠ 0)] using
      (((continuous_pow (m - 6)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const _
  linarith [tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (hscale t ht).symm))]

private lemma mvPoly_eval_isBigO_of_constantCoeff_zero {S : MvPolynomial (Fin 4) ℝ}
    (hS0 : MvPolynomial.constantCoeff S = 0) {x : ℝ → Fin 4 → ℝ} {s : ℝ} (hs : 0 < s)
    (hx : ∀ i : Fin 4, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s)) :
    (fun lam ↦ MvPolynomial.eval (x lam) S) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s) := by
  have hx_1 : ∀ i : Fin 4, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun i ↦
    (hx i).trans ((isBigO_rpow_ge hs.le).congr_right fun lam ↦ Real.rpow_zero lam)
  refine (IsBigO.fun_sum fun d hd ↦ ?_).congr_left fun lam ↦ (MvPolynomial.eval_eq (x lam) S).symm
  have hd_ne : d ≠ 0 := by
    rintro rfl
    exact MvPolynomial.mem_support_iff.mp hd (by rwa [← MvPolynomial.constantCoeff_eq])
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
  have hdi₀ : 1 ≤ d i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
  have hrest : (fun lam ↦ ∏ i ∈ d.support.erase i₀, (x lam i) ^ (d i)) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := by
    have hprod_1 : ∀ t : Finset (Fin 4),
        (fun lam ↦ ∏ i ∈ t, (x lam i) ^ (d i)) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simpa using isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ))
      | insert a t hat ih =>
        exact ((((hx_1 a).pow (d a)).mul ih).congr_right fun _ ↦ by simp).congr_left
          fun lam ↦ (Finset.prod_insert hat : ∏ i ∈ insert a t, (x lam i) ^ (d i) = _).symm
    exact hprod_1 (d.support.erase i₀)
  obtain ⟨k, hk⟩ : ∃ k, d i₀ = k + 1 := ⟨d i₀ - 1, by omega⟩
  have hi₀_O : (fun lam ↦ (x lam i₀) ^ (d i₀)) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s) :=
    ((((hx_1 i₀).pow k).mul (hx i₀)).congr_right fun _ ↦ by simp).congr_left fun lam ↦ by
      rw [hk, _root_.pow_succ]
  exact (((hi₀_O.mul hrest).congr_right fun _ ↦ mul_one _).congr_left fun lam ↦ by
    rw [← Finset.mul_prod_erase d.support _ hi₀]).const_mul_left (S.coeff d)

/-- Universal degree-6 Vandermonde asymptotic for `ex4EquilY0 - ex4EquilY1`: along any four-node
curve satisfying $x_i(\lambda) = O(\lambda^{1/4})$ and
$\prod_{i > j} (x_i(\lambda) - x_j(\lambda)) = O(\lambda^{11/4})$,
$$(y_0(\lambda) - y_1(\lambda)) - 197120000 \prod_{i > j} (x_i(\lambda) - x_j(\lambda))
= O(\lambda^3).$$ -/
theorem ex4EquilY_diff_sub_vandermonde_isBigO {x : ℝ → Fin 4 → ℝ}
    (hx : ∀ i : Fin 4, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ)))
    (hvand : (fun lam ↦ ∏ i : Fin 4, ∏ j ∈ Finset.Iio i, (x lam i - x lam j)) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (11 / 4 : ℝ))) :
    (fun lam ↦ (ex4EquilY0 (x lam) lam - ex4EquilY1 (x lam) lam) -
      197120000 * ∏ i : Fin 4, ∏ j ∈ Finset.Iio i, (x lam i - x lam j)) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (3 : ℝ)) := by
  let wEv : EvenPerm 4 → ℝ → ℝ := fun σ lam ↦
    120 * evenSlice (x lam) σ 0 + 40 * evenSlice (x lam) σ 1 - 100 * evenSlice (x lam) σ 2
  let wOd : OddPerm 4 → ℝ → ℝ := fun τ lam ↦
    120 * oddSlice (x lam) τ 0 + 40 * oddSlice (x lam) τ 1 - 100 * oddSlice (x lam) τ 2
  let rem12 : ℝ → ℝ :=
    fun w ↦ trigKernel w - ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * w ^ m
  have hw_rem_O3 : ∀ v : ℝ → ℝ, v =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ)) →
      (fun lam ↦ rem12 (v lam)) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (3 : ℝ)) := fun v hv ↦
    ((sub_taylor11_isBigO trigKernel_zero contDiff_trigKernel.contDiffAt).comp_tendsto
      (hv.trans_tendsto (tendsto_rpow_nhdsGT (by norm_num)))).trans <|
      (hv.pow 12).congr' EventuallyEq.rfl (eventually_pos_nhdsGT.mono fun lam hlam ↦ by
        dsimp only; rw [rpow_quarter_pow hlam.le 12]; norm_num)
  have hremEv_O : (fun lam ↦ ∑ σ : EvenPerm 4, rem12 (wEv σ lam)) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (3 : ℝ)) := IsBigO.fun_sum fun σ _ ↦ hw_rem_O3 (wEv σ) <|
    ((((hx (σ.1 1)).const_mul_left 120).add ((hx (σ.1 2)).const_mul_left 40)).sub
      ((hx (σ.1 3)).const_mul_left 100)).congr_left fun lam ↦ by simp [wEv]
  have hremOd_O : (fun lam ↦ ∑ τ : OddPerm 4, rem12 (wOd τ lam)) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (3 : ℝ)) := IsBigO.fun_sum fun τ _ ↦ hw_rem_O3 (wOd τ) <|
    ((((hx (τ.1 1)).const_mul_left 120).add ((hx (τ.1 2)).const_mul_left 40)).sub
      ((hx (τ.1 3)).const_mul_left 100)).congr_left fun lam ↦ by simp [wOd]
  have hhigh_O : (fun lam ↦ ∑ m ∈ Finset.Icc (7 : ℕ) 11, trigTaylorCoeff m * (20 : ℝ) ^ m *
        MvPolynomial.eval (x lam) (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)))
      =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (3 : ℝ)) :=
    IsBigO.fun_sum fun m hm ↦ by
      obtain ⟨S, hS0, hS_eq⟩ := exists_zero_const_quotient_of_gt_six
        (Nat.lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hm).1)
      have hprod_O : (fun lam ↦ MvPolynomial.eval (x lam) S *
          ∏ i : Fin 4, ∏ j ∈ Finset.Iio i, (x lam i - x lam j)) =O[𝓝[>] (0 : ℝ)]
          (fun lam ↦ lam ^ (3 : ℝ)) :=
        ((mvPoly_eval_isBigO_of_constantCoeff_zero hS0 (by norm_num : (0 : ℝ) < 1 / 4) hx).mul
          hvand).congr' EventuallyEq.rfl (eventually_pos_nhdsGT.mono fun lam hlam ↦ by
            dsimp only; rw [← Real.rpow_add hlam]; norm_num)
      refine (hprod_O.const_mul_left (trigTaylorCoeff m * (20 : ℝ) ^ m)).congr_left fun lam ↦ ?_
      rw [hS_eq, map_mul, eval_vandermondePoly, mul_assoc]
  refine (((hremEv_O.sub hremOd_O).add hhigh_O).const_mul_left
    (-(1 / 500 : ℝ))).congr_left fun lam ↦ ?_
  have htrig_split : ∀ w : ℝ, trigKernel w =
      (∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * w ^ m) + rem12 w := fun w ↦ by
    dsimp [rem12]; ring
  have hwEv_pow : ∀ (σ : EvenPerm 4) (m : ℕ), (wEv σ lam) ^ m = (20 : ℝ) ^ m *
      (6 * evenSlice (x lam) σ 0 + 2 * evenSlice (x lam) σ 1 - 5 * evenSlice (x lam) σ 2) ^ m :=
    fun σ m ↦ by dsimp [wEv]; rw [← mul_pow]; exact congrArg (· ^ m) (by ring)
  have hwOd_pow : ∀ (τ : OddPerm 4) (m : ℕ), (wOd τ lam) ^ m = (20 : ℝ) ^ m *
      (6 * oddSlice (x lam) τ 0 + 2 * oddSlice (x lam) τ 1 - 5 * oddSlice (x lam) τ 2) ^ m :=
    fun τ m ↦ by dsimp [wOd]; rw [← mul_pow]; exact congrArg (· ^ m) (by ring)
  have hpoly_sum :
      (∑ σ : EvenPerm 4, ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * (wEv σ lam) ^ m) -
      (∑ τ : OddPerm 4, ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * (wOd τ lam) ^ m) =
      ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * (20 : ℝ) ^ m *
        MvPolynomial.eval (x lam) (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 11),
      Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 11), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [hwEv_pow, hwOd_pow, ← mul_assoc, ← Finset.mul_sum, ← mul_sub,
      eval_diffSubstPoly_ex4PowerSumPoly]
  have hlow_zero : ∑ m ∈ Finset.Icc (1 : ℕ) 5, trigTaylorCoeff m * (20 : ℝ) ^ m *
      MvPolynomial.eval (x lam) (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly m)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [diffSubstPoly_ex4PowerSumPoly_lt_six (by have := (Finset.mem_Icc.mp hm).2; omega),
        map_zero, mul_zero]
  have hc6_val : -(1 / 500 : ℝ) * (trigTaylorCoeff 6 * (20 : ℝ) ^ 6 * 1108800) = 197120000 := by
    dsimp [trigTaylorCoeff]; rw [iteratedDeriv_trigKernel_six]; norm_num [Nat.factorial]
  have hsix_val : trigTaylorCoeff 6 * (20 : ℝ) ^ 6 *
      MvPolynomial.eval (x lam) (diffSubstPoly (by decide : 1 ≤ 3) (ex4PowerSumPoly 6)) =
      (trigTaylorCoeff 6 * (20 : ℝ) ^ 6 * 1108800) *
        ∏ i : Fin 4, ∏ j ∈ Finset.Iio i, (x lam i - x lam j) := by
    rw [diffSubstPoly_ex4PowerSumPoly_six, map_mul, MvPolynomial.eval_C, eval_vandermondePoly]; ring
  have hy_diff : ex4EquilY0 (x lam) lam - ex4EquilY1 (x lam) lam = -(1 / 500 : ℝ) *
      (((∑ σ : EvenPerm 4, ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * (wEv σ lam) ^ m) -
        (∑ τ : OddPerm 4, ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * (wOd τ lam) ^ m)) +
        ((∑ σ : EvenPerm 4, rem12 (wEv σ lam)) - ∑ τ : OddPerm 4, rem12 (wOd τ lam))) := by
    dsimp [ex4EquilY0, ex4EquilY1]
    have hev_t : (∑ σ : EvenPerm 4, trigKernel (120 * evenSlice (x lam) σ 0 +
        40 * evenSlice (x lam) σ 1 - 100 * evenSlice (x lam) σ 2)) =
        (∑ σ : EvenPerm 4, ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * (wEv σ lam) ^ m) +
          ∑ σ : EvenPerm 4, rem12 (wEv σ lam) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ htrig_split (wEv σ lam)
    have hod_t : (∑ τ : OddPerm 4, trigKernel (120 * oddSlice (x lam) τ 0 +
        40 * oddSlice (x lam) τ 1 - 100 * oddSlice (x lam) τ 2)) =
        (∑ τ : OddPerm 4, ∑ m ∈ Finset.Icc (1 : ℕ) 11, trigTaylorCoeff m * (wOd τ lam) ^ m) +
          ∑ τ : OddPerm 4, rem12 (wOd τ lam) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun τ _ ↦ htrig_split (wOd τ lam)
    rw [hev_t, hod_t]; ring
  rw [hy_diff, hpoly_sum,
    show Finset.Icc (1 : ℕ) 11 = Finset.Icc 1 5 ∪ (insert 6 (Finset.Icc 7 11)) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega,
    Finset.sum_union (by decide : Disjoint (Finset.Icc (1 : ℕ) 5) (insert 6 (Finset.Icc 7 11))),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ Finset.Icc 7 11), hlow_zero, zero_add, hsix_val,
    ← hc6_val]
  ring

/-- Along any amplified four-node branch satisfying the hypotheses of `ex4Amplified_invariants`,
the auxiliary equilibrium coordinates under `ex4AuxF` satisfy $y_0(\lambda) \sim \lambda^{1/4}$,
$y_1(\lambda) \sim \lambda^{1/4}$, and the reluctant splitting
$y_0(\lambda) - y_1(\lambda) \sim \lambda^{11/4}$. -/
theorem ex4Amplified_ex4EquilY_asymptotics {x : ℝ → Fin 4 → ℝ}
    (hx0 : HasAsymptoticPower (fun lam ↦ x lam 0) (1 / 4))
    (hx1 : HasAsymptoticPower (fun lam ↦ x lam 1) (1 / 2))
    (hx2 : (fun lam ↦ x lam 2) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)))
    (hx3 : (fun lam ↦ x lam 3) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)))
    (hx23 : HasAsymptoticPower (fun lam ↦ x lam 2 - x lam 3) 1) :
    HasAsymptoticPower (fun lam ↦ ex4EquilY0 (x lam) lam) (1 / 4) ∧
      HasAsymptoticPower (fun lam ↦ ex4EquilY1 (x lam) lam) (1 / 4) ∧
      HasAsymptoticPower (fun lam ↦ ex4EquilY0 (x lam) lam - ex4EquilY1 (x lam) lam) (11 / 4) := by
  rcases ex4Amplified_invariants hx0 hx1 hx2 hx3 hx23 with
    ⟨hfsb, _, _, _, _, _, _, hasync, hsum, _⟩
  have hx_O : ∀ i : Fin 4, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ)) :=
    fin4_cases hx0.isBigO (hx1.isBigO.trans (isBigO_rpow_ge (by norm_num)))
      (hx2.trans (isBigO_rpow_ge (by norm_num))) (hx3.trans (isBigO_rpow_ge (by norm_num)))
  have htrig_lin_o : ∀ v : ℝ → ℝ, v =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ)) →
      (fun lam ↦ trigKernel (v lam) - v lam) =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ)) :=
    fun v hv ↦ by
      have hq := (trigKernel_sub_quad_isBigO (by norm_num : (0 : ℝ) < 1 / 4) hv).trans_isLittleO
        (isLittleO_rpow_lt (by norm_num : (1 / 4 : ℝ) < 3 * (1 / 4)))
      have hsq : (fun lam ↦ (v lam) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 2 : ℝ)) :=
        (hv.pow 2).congr' EventuallyEq.rfl (eventually_pos_nhdsGT.mono fun lam hlam ↦ by
          dsimp only; rw [rpow_quarter_pow hlam.le 2]; norm_num)
      have hv2 : (fun lam ↦ -(v lam) ^ 2 / 2) =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ)) :=
        ((hsq.const_mul_left (-1 / 2)).congr_left fun _ ↦ by ring).trans_isLittleO
          (isLittleO_rpow_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2))
      exact (hq.add hv2).congr_left fun _ ↦ by ring
  have hlam_o14 : (fun lam : ℝ ↦ -lam / 5) =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ)) :=
    (((isBigO_refl (fun lam : ℝ ↦ lam ^ (1 : ℝ)) _).const_mul_left (-1 / 5)).congr'
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by simp only [Real.rpow_one]; ring)
      EventuallyEq.rfl).trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 / 4 : ℝ) < 1))
  have hy_gen : ∀ {ι : Type} [Fintype ι] (sl : (Fin 4 → ℝ) → ι → Fin 3 → ℝ),
      (∀ (i : ι) (r : Fin 3),
        (fun lam ↦ sl (x lam) i r) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 / 4 : ℝ))) →
      (∀ (lam : ℝ) (r : Fin 3), ∑ i : ι, sl (x lam) i r = 3 * ∑ j : Fin 4, x lam j) →
      HasAsymptoticPower (fun lam ↦ (-lam - (1 / 100) * ∑ i : ι,
        trigKernel (120 * sl (x lam) i 0 + 40 * sl (x lam) i 1 - 100 * sl (x lam) i 2)) / 5)
        (1 / 4) := fun {ι} _ sl hsl_O hsl_sum ↦ by
    let w : ι → ℝ → ℝ := fun i lam ↦
      120 * sl (x lam) i 0 + 40 * sl (x lam) i 1 - 100 * sl (x lam) i 2
    have hw_o : (fun lam ↦ ∑ i : ι, (trigKernel (w i lam) - w i lam)) =o[𝓝[>] (0 : ℝ)]
        (fun lam ↦ lam ^ (1 / 4 : ℝ)) :=
      IsLittleO.fun_sum fun i _ ↦ htrig_lin_o (w i) <|
        (((hsl_O i 0).const_mul_left 120).add ((hsl_O i 1).const_mul_left 40)).sub
          ((hsl_O i 2).const_mul_left 100)
    refine ((HasAsymptoticPower.congr_add_isLittleO
      (hlam_o14.add (hw_o.const_mul_left (-(1 / 500 : ℝ))))).mpr
      (hsum.const_mul (by norm_num : (-(9 / 25 : ℝ)) ≠ 0))).congr_eventuallyEq
      (Eventually.of_forall fun lam ↦ ?_)
    have hlin_sum : ∑ i : ι, w i lam = 180 * ∑ j : Fin 4, x lam j := by
      calc ∑ i : ι, w i lam
          = 120 * ∑ i : ι, sl (x lam) i 0 + 40 * ∑ i : ι, sl (x lam) i 1 -
              100 * ∑ i : ι, sl (x lam) i 2 := by
            simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = 180 * ∑ j : Fin 4, x lam j := by
            rw [hsl_sum lam 0, hsl_sum lam 1, hsl_sum lam 2]; ring
    have hsub_sum : ∑ i : ι, (trigKernel (w i lam) - w i lam) =
        (∑ i : ι, trigKernel (w i lam)) - 180 * ∑ j : Fin 4, x lam j := by
      rw [Finset.sum_sub_distrib, hlin_sum]
    dsimp only; rw [hsub_sum]; dsimp only [w]; ring
  have hfac3 : ((Nat.factorial 3 / 2 : ℕ) : ℝ) = 3 := by
    rw [show Nat.factorial 3 / 2 = 3 by decide]; norm_num
  have hy0 : HasAsymptoticPower (fun lam ↦ ex4EquilY0 (x lam) lam) (1 / 4) :=
    hy_gen evenSlice (fun σ r ↦ (hx_O (σ.1 r.succ)).congr_left fun lam ↦ by simp)
      (fun lam r ↦ by
        have h := sum_evenSlice_apply (k := 3) (by decide) r (x lam) id
        dsimp only [id] at h; rwa [hfac3] at h)
  have hy1 : HasAsymptoticPower (fun lam ↦ ex4EquilY1 (x lam) lam) (1 / 4) :=
    hy_gen oddSlice (fun τ r ↦ (hx_O (τ.1 r.succ)).congr_left fun lam ↦ by simp)
      (fun lam r ↦ by
        have h := sum_oddSlice_apply (k := 3) (by decide) r (x lam) id
        dsimp only [id] at h; rwa [hfac3] at h)
  have hvand_pow : HasAsymptoticPower
      (fun lam ↦ ∏ i : Fin 4, ∏ j ∈ Finset.Iio i, (x lam i - x lam j)) (11 / 4) :=
    hasync ▸ hasAsymptoticPower_vandermondeProd hfsb
  have hdiff : HasAsymptoticPower
      (fun lam ↦ ex4EquilY0 (x lam) lam - ex4EquilY1 (x lam) lam) (11 / 4) :=
    ((HasAsymptoticPower.congr_add_isLittleO
      ((ex4EquilY_diff_sub_vandermonde_isBigO hx_O hvand_pow.isBigO).trans_isLittleO
        (isLittleO_rpow_lt (by norm_num : (11 / 4 : ℝ) < 3)))).mpr
      (hvand_pow.const_mul (by norm_num : (197120000 : ℝ) ≠ 0))).congr_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)
  exact ⟨hy0, hy1, hdiff⟩

/-- Complete equilibrium, local asymptotic stability on $(0, 1 / 10)$, and reluctant
synchrony-breaking asymptotics of `ex4AugBranch`: $y_0(\lambda) \sim \lambda^{1/4}$,
$y_1(\lambda) \sim \lambda^{1/4}$, and $y_0(\lambda) - y_1(\lambda) \sim \lambda^{11/4}$. -/
theorem ex4AugBranch_stability_and_asymptotics :
    (∀ lam ∈ Set.Ioo (0 : ℝ) (1 / 10),
      ex4CoreField (ex4Branch lam) lam = 0 ∧
        ODE.IsAsympStableEquilibrium (fun x ↦ ex4CoreField x lam) (ex4Branch lam) ∧
        ex4Field (ex4AugBranch lam) lam = 0 ∧
        ODE.IsAsympStableEquilibrium (fun z ↦ ex4Field z lam) (ex4AugBranch lam)) ∧
      HasAsymptoticPower (fun lam ↦ ex4AugBranch lam (Sum.inr 0)) (1 / 4) ∧
      HasAsymptoticPower (fun lam ↦ ex4AugBranch lam (Sum.inr 1)) (1 / 4) ∧
      HasAsymptoticPower
        (fun lam ↦ ex4AugBranch lam (Sum.inr 0) - ex4AugBranch lam (Sum.inr 1)) (11 / 4) := by
  refine ⟨fun lam hlam ↦ ?_, ?_⟩
  · rcases isAsympStableEquilibrium_ex4Branch hlam with ⟨hc_eq, hc_st⟩
    rcases isAsympStableEquilibrium_ex4AugBranch hlam with ⟨ha_eq, ha_st⟩
    exact ⟨hc_eq, hc_st, ha_eq, ha_st⟩
  · rcases ex4Branch_invariants with ⟨hp0, hp1, hp2, hx3, hp23, _⟩
    have hx3_O : (fun lam ↦ ex4Branch lam 3) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) := by
      simpa [hx3] using isBigO_zero (fun lam : ℝ ↦ lam ^ (1 : ℝ)) (𝓝[>] (0 : ℝ))
    rcases ex4Amplified_ex4EquilY_asymptotics hp0 hp1 hp2.isBigO hx3_O hp23 with ⟨hy0, hy1, hdiff⟩
    simp only [ex4AugBranch_def, Sum.elim_inr, ex4EquilY_zero_apply, ex4EquilY_one_apply]
    exact ⟨hy0, hy1, hdiff⟩

end Ex4AmplifiedBranchAndSplitting

end Papers.arxiv_2311_17186.Hypernetwork
