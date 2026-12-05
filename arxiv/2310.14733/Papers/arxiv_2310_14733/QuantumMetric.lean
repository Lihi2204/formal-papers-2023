module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvann Gaudillot--Estrada, Walter D van
   Suijlekom, "Convergence of Spectral Truncations for Compact Metric Groups", arXiv:2310.14733,
   https://arxiv.org/abs/2310.14733, DOI: https://doi.org/10.1093/imrn/rnaf197. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Papers.arxiv_2310_14733.OrderUnit

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Lip-Norms, Quantum Metric Spaces, and Gromov–Hausdorff State Bounds

This module formalizes the Lip-norm, quantum metric space, metric state space, and Gromov–Hausdorff
distance upper-bound foundations under standard Lean axioms for `arXiv:2310.14733` (Section 2.2).

Given an order-unit space `A` and an `ℝ`-seminorm `L : Seminorm ℝ A`, we define the
Monge–Kantorovich extended distance `stateEDist L` (in `ℝ≥0∞`, avoiding real `sSup` junk values
when unbounded) and real distance `stateDist L` on `State A`, construct the induced topology
`stateMetricTopology L` without creating a topology diamond against the weak-* topology on
`State A`, establish Connes's quotient-diameter criterion
(`stateEDist_le_two_mul_of_quotient_bound`), and prove Rieffel's total-boundedness
characterization of Lip-norms (`isLipNorm_iff_totallyBounded`) via the Arzelà–Ascoli theorem on
`BoundedContinuousFunction (State A) ℝ` and Kadison's state-norm formula.

We then introduce the typeclass `QuantumMetricSpace`, the compact metric wrapper `StateSpace A`
together with its canonical homeomorphism `StateSpace.homeomorphState : StateSpace A ≃ₜ State A`,
quantum metric morphisms `QuantumMetricHom A B` and their contravariant `1`-Lipschitz state maps
`QuantumMetricHom.stateSpaceMap`, and prove the Gromov–Hausdorff correspondence and approximate
order-isomorphism upper bounds on metric state spaces (`ghDist_le_of_correspondence`,
`ghDist_le_of_lipschitzWith_one_approx_inv`, `ghDist_stateSpace_le`, and
`ghDist_stateSpace_le_approxOrderIsoConst`).

## Main declarations

* `Papers.arxiv_2310_14733.lipClosedUnitBall`, `Papers.arxiv_2310_14733.lipNormUnitBall`:
  the closed `L`-unit ball `{a : A | L a ≤ 1}` and the joint Lip-norm/order-unit ball
  `{a : A | L a ≤ 1 ∧ ‖a‖ ≤ 1}`.
* `Papers.arxiv_2310_14733.stateEDist`, `Papers.arxiv_2310_14733.stateDist`,
  `Papers.arxiv_2310_14733.statePseudoEMetricSpace`,
  `Papers.arxiv_2310_14733.stateMetricTopology`,
  `Papers.arxiv_2310_14733.stateMetricSpaceOfFinite`: Monge–Kantorovich extended and real
  distances on `State A` and their induced metric/topological structures.
* `Papers.arxiv_2310_14733.IsLipNorm`,
  `Papers.arxiv_2310_14733.stateEDist_le_two_mul_of_quotient_bound`,
  `Papers.arxiv_2310_14733.isLipNorm_iff_totallyBounded`: Lip-norm predicate, Connes's quotient
  diameter bound, and Rieffel's total-boundedness equivalence.
* `Papers.arxiv_2310_14733.QuantumMetricSpace`, `Papers.arxiv_2310_14733.StateSpace`,
  `Papers.arxiv_2310_14733.QuantumMetricHom`: quantum metric spaces, their compact metric state
  spaces `S(A, L)`, and Lip-norm contractive order-unit morphisms with contravariant `1`-Lipschitz
  state-space maps.
* `Papers.arxiv_2310_14733.ghDist_le_of_correspondence`,
  `Papers.arxiv_2310_14733.ghDist_le_of_lipschitzWith_one_approx_inv`,
  `Papers.arxiv_2310_14733.approxOrderIsoSet`, `Papers.arxiv_2310_14733.approxOrderIsoConst`,
  `Papers.arxiv_2310_14733.isLeast_approxOrderIsoConst`,
  `Papers.arxiv_2310_14733.ghDist_stateSpace_le`,
  `Papers.arxiv_2310_14733.ghDist_stateSpace_le_approxOrderIsoConst`: Gromov–Hausdorff upper
  bounds from correspondences and $C^1$-approximate order isomorphisms.

## Source correspondence

* Section 2.2, Definition 3 and Rieffel criterion (lines 111–128, citing [Rie00, Section 2] and
  [Rie98, Theorem 1.9]): `lipClosedUnitBall`, `lipNormUnitBall`, `stateEDist`, `stateDist`,
  `IsLipNorm`, `isLipNorm_iff_totallyBounded`.
* Section 2.2, Connes metric remark (line 130, citing [C89, Proposition 4]):
  `stateEDist_le_two_mul_of_quotient_bound`, `stateDist_le_two_mul_of_quotient_bound`,
  `stateMetricSpaceOfQuotientBound`.
* Section 2.2, Definition 4 and functorial compact metric state space (lines 135–141):
  `QuantumMetricSpace`, `StateSpace`, `StateSpace.homeomorphState`, `StateSpace.instCompactSpace`,
  `QuantumMetricHom`, `QuantumMetricHom.stateSpaceMap`,
  `QuantumMetricHom.lipschitzWith_stateSpaceMap`.
* Section 2.2, Theorem 6 `\label{GHstate}` (lines 162–170, citing [Rie00] and [Sui21, Theorem 5]):
  `approxOrderIsoSet`, `approxOrderIsoConst`, `isLeast_approxOrderIsoConst`,
  `ghDist_stateSpace_le`, `ghDist_stateSpace_le_approxOrderIsoConst`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Uniformity

namespace Papers.arxiv_2310_14733

/-! ### Lip-balls, Monge–Kantorovich distance on states, and Lip-norms -/

section LipBalls

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The closed `L`-unit ball `{a : A | L a ≤ 1}` of an `ℝ`-seminorm `L` on `A`. -/
def lipClosedUnitBall (L : Seminorm ℝ A) : Set A :=
  {a : A | L a ≤ 1}

/-- Definitional unfolding of `lipClosedUnitBall`. -/
lemma lipClosedUnitBall_def (L : Seminorm ℝ A) :
    lipClosedUnitBall L = {a : A | L a ≤ 1} := by
  rfl

/-- Membership in `lipClosedUnitBall L` is equivalent to `L a ≤ 1`. -/
@[simp, grind =]
lemma mem_lipClosedUnitBall {L : Seminorm ℝ A} {a : A} :
    a ∈ lipClosedUnitBall L ↔ L a ≤ 1 := by
  rfl

/-- Zero belongs to `lipClosedUnitBall L`. -/
theorem zero_mem_lipClosedUnitBall (L : Seminorm ℝ A) : (0 : A) ∈ lipClosedUnitBall L := by
  simp [zero_le_one]

/-- The joint Lip-seminorm and norm closed unit ball `{a : A | L a ≤ 1 ∧ ‖a‖ ≤ 1}`. -/
def lipNormUnitBall (L : Seminorm ℝ A) : Set A :=
  {a : A | L a ≤ 1 ∧ ‖a‖ ≤ 1}

/-- Definitional unfolding of `lipNormUnitBall`. -/
lemma lipNormUnitBall_def (L : Seminorm ℝ A) :
    lipNormUnitBall L = {a : A | L a ≤ 1 ∧ ‖a‖ ≤ 1} := by
  rfl

/-- Membership in `lipNormUnitBall L` is equivalent to `L a ≤ 1 ∧ ‖a‖ ≤ 1`. -/
@[simp, grind =]
lemma mem_lipNormUnitBall {L : Seminorm ℝ A} {a : A} :
    a ∈ lipNormUnitBall L ↔ L a ≤ 1 ∧ ‖a‖ ≤ 1 := by
  rfl

/-- Zero belongs to `lipNormUnitBall L`. -/
theorem zero_mem_lipNormUnitBall (L : Seminorm ℝ A) : (0 : A) ∈ lipNormUnitBall L := by
  simp [zero_le_one]

/-- Every element of `lipNormUnitBall L` belongs to `lipClosedUnitBall L`. -/
theorem lipNormUnitBall_subset_lipClosedUnitBall (L : Seminorm ℝ A) :
    lipNormUnitBall L ⊆ lipClosedUnitBall L :=
  fun _ ha ↦ ha.1

end LipBalls

section LipNorm

variable {A : Type*} [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A]

/-- Monge–Kantorovich extended distance `⨆ a ∈ lipClosedUnitBall L, ENNReal.ofReal |σ a - τ a|`
between states `σ, τ : State A` in `ℝ≥0∞`. -/
def stateEDist (L : Seminorm ℝ A) (σ τ : State A) : ℝ≥0∞ :=
  ⨆ a ∈ lipClosedUnitBall L, ENNReal.ofReal |σ a - τ a|

/-- Definitional unfolding of `stateEDist`. -/
lemma stateEDist_def (L : Seminorm ℝ A) (σ τ : State A) :
    stateEDist L σ τ = ⨆ a ∈ lipClosedUnitBall L, ENNReal.ofReal |σ a - τ a| := by
  rfl

/-- Monge–Kantorovich real-valued distance `sup { |σ a - τ a| : L a ≤ 1 }` between states
`σ, τ : State A`. -/
def stateDist (L : Seminorm ℝ A) (σ τ : State A) : ℝ :=
  sSup ((fun a : A ↦ |σ a - τ a|) '' lipClosedUnitBall L)

/-- Definitional unfolding of `stateDist`. -/
lemma stateDist_def (L : Seminorm ℝ A) (σ τ : State A) :
    stateDist L σ τ = sSup ((fun a : A ↦ |σ a - τ a|) '' lipClosedUnitBall L) := by
  rfl

/-- For `a ∈ lipClosedUnitBall L`, `ENNReal.ofReal |σ a - τ a|` is bounded above by
`stateEDist L σ τ`. -/
theorem ofReal_abs_sub_le_stateEDist {L : Seminorm ℝ A} {σ τ : State A} {a : A}
    (ha : a ∈ lipClosedUnitBall L) :
    ENNReal.ofReal |σ a - τ a| ≤ stateEDist L σ τ :=
  le_iSup₂_of_le a ha le_rfl

/-- Nonnegativity of `stateDist L σ τ`. -/
theorem stateDist_nonneg (L : Seminorm ℝ A) (σ τ : State A) : 0 ≤ stateDist L σ τ := by
  rw [stateDist_def]
  by_cases hbdd : BddAbove ((fun a : A ↦ |σ a - τ a|) '' lipClosedUnitBall L)
  · exact le_csSup hbdd ⟨0, zero_mem_lipClosedUnitBall L, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Reflexivity of `stateEDist`: `stateEDist L σ σ = 0`. -/
@[simp]
theorem stateEDist_self (L : Seminorm ℝ A) (σ : State A) : stateEDist L σ σ = 0 := by
  simp [stateEDist_def]

/-- Reflexivity of `stateDist`: `stateDist L σ σ = 0`. -/
@[simp]
theorem stateDist_self (L : Seminorm ℝ A) (σ : State A) : stateDist L σ σ = 0 := by
  rw [stateDist_def]
  have hEq : (fun a : A ↦ |σ a - σ a|) '' lipClosedUnitBall L = {0} := by
    ext r
    constructor
    · rintro ⟨a, _, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, zero_mem_lipClosedUnitBall L, by simp⟩
  rw [hEq, csSup_singleton]

/-- Symmetry of `stateEDist`. -/
theorem stateEDist_comm (L : Seminorm ℝ A) (σ τ : State A) :
    stateEDist L σ τ = stateEDist L τ σ := by
  simp_rw [stateEDist_def, abs_sub_comm (σ _)]

/-- Symmetry of `stateDist`. -/
theorem stateDist_comm (L : Seminorm ℝ A) (σ τ : State A) :
    stateDist L σ τ = stateDist L τ σ := by
  simp_rw [stateDist_def, abs_sub_comm (σ _)]

/-- Triangle inequality for `stateEDist`. -/
theorem stateEDist_triangle (L : Seminorm ℝ A) (σ ρ τ : State A) :
    stateEDist L σ τ ≤ stateEDist L σ ρ + stateEDist L ρ τ := by
  refine iSup₂_le fun a ha ↦ ?_
  have htri : |σ a - τ a| ≤ |σ a - ρ a| + |ρ a - τ a| := abs_sub_le (σ a) (ρ a) (τ a)
  calc
    ENNReal.ofReal |σ a - τ a|
      ≤ ENNReal.ofReal (|σ a - ρ a| + |ρ a - τ a|) := ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |σ a - ρ a| + ENNReal.ofReal |ρ a - τ a| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ stateEDist L σ ρ + stateEDist L ρ τ :=
        add_le_add (ofReal_abs_sub_le_stateEDist ha) (ofReal_abs_sub_le_stateEDist ha)

/-- Finiteness of `stateEDist L σ τ` is equivalent to upper boundedness of
`{|σ a - τ a| : L a ≤ 1}` in `ℝ`. -/
theorem stateEDist_lt_top_iff_bddAbove (L : Seminorm ℝ A) (σ τ : State A) :
    stateEDist L σ τ < ⊤ ↔ BddAbove ((fun a : A ↦ |σ a - τ a|) '' lipClosedUnitBall L) := by
  constructor
  · intro hfin
    refine ⟨(stateEDist L σ τ).toReal, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hle : ENNReal.ofReal |σ a - τ a| ≤ ENNReal.ofReal (stateEDist L σ τ).toReal := by
      rw [ENNReal.ofReal_toReal hfin.ne]
      exact ofReal_abs_sub_le_stateEDist ha
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  · rintro ⟨M, hM⟩
    have hle : stateEDist L σ τ ≤ ENNReal.ofReal M :=
      iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal (hM ⟨a, ha, rfl⟩)
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- When `stateEDist L σ τ < ⊤`, `ENNReal.ofReal (stateDist L σ τ)` agrees with
`stateEDist L σ τ`. -/
theorem ofReal_stateDist {L : Seminorm ℝ A} {σ τ : State A} (hfin : stateEDist L σ τ < ⊤) :
    ENNReal.ofReal (stateDist L σ τ) = stateEDist L σ τ := by
  have hbdd : BddAbove ((fun a : A ↦ |σ a - τ a|) '' lipClosedUnitBall L) :=
    (stateEDist_lt_top_iff_bddAbove L σ τ).mp hfin
  have hne : ((fun a : A ↦ |σ a - τ a|) '' lipClosedUnitBall L).Nonempty :=
    ⟨|σ 0 - τ 0|, 0, zero_mem_lipClosedUnitBall L, rfl⟩
  refine le_antisymm ?_ (iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨a, ha, rfl⟩))
  rw [← ENNReal.ofReal_toReal hfin.ne]
  refine ENNReal.ofReal_le_ofReal (csSup_le hne ?_)
  rintro _ ⟨a, ha, rfl⟩
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
  rw [ENNReal.ofReal_toReal hfin.ne]
  exact ofReal_abs_sub_le_stateEDist ha

/-- When `stateEDist L σ τ < ⊤`, `(stateEDist L σ τ).toReal` agrees with `stateDist L σ τ`. -/
theorem toReal_stateEDist {L : Seminorm ℝ A} {σ τ : State A} (hfin : stateEDist L σ τ < ⊤) :
    (stateEDist L σ τ).toReal = stateDist L σ τ := by
  rw [← ofReal_stateDist hfin, ENNReal.toReal_ofReal (stateDist_nonneg L σ τ)]

/-- Pointwise bound `|σ a - τ a| ≤ stateDist L σ τ` for `a ∈ lipClosedUnitBall L` when
`stateEDist L σ τ < ⊤`. -/
theorem abs_sub_apply_le_stateDist {L : Seminorm ℝ A} {σ τ : State A}
    (hfin : stateEDist L σ τ < ⊤) {a : A} (ha : a ∈ lipClosedUnitBall L) :
    |σ a - τ a| ≤ stateDist L σ τ :=
  le_csSup ((stateEDist_lt_top_iff_bddAbove L σ τ).mp hfin) ⟨a, ha, rfl⟩

/-- Least-upper-bound characterization of `stateDist L σ τ ≤ C` when `stateEDist L σ τ < ⊤`. -/
theorem stateDist_le_iff {L : Seminorm ℝ A} {σ τ : State A} (hfin : stateEDist L σ τ < ⊤)
    {C : ℝ} :
    stateDist L σ τ ≤ C ↔ ∀ a ∈ lipClosedUnitBall L, |σ a - τ a| ≤ C := by
  constructor
  · exact fun h a ha ↦ (abs_sub_apply_le_stateDist hfin ha).trans h
  · intro h
    rw [stateDist_def]
    refine csSup_le ⟨|σ 0 - τ 0|, 0, zero_mem_lipClosedUnitBall L, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha

/-- Triangle inequality for `stateDist` when the intermediate extended distances are finite. -/
theorem stateDist_triangle {L : Seminorm ℝ A} {σ ρ τ : State A}
    (h₁ : stateEDist L σ ρ < ⊤) (h₂ : stateEDist L ρ τ < ⊤) :
    stateDist L σ τ ≤ stateDist L σ ρ + stateDist L ρ τ := by
  have h₃ : stateEDist L σ τ < ⊤ :=
    (stateEDist_triangle L σ ρ τ).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)
  rw [← toReal_stateEDist h₃, ← toReal_stateEDist h₁, ← toReal_stateEDist h₂,
    ← ENNReal.toReal_add h₁.ne h₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.ne, h₂.ne⟩) (stateEDist_triangle L σ ρ τ)

/-- Homogeneous Lipschitz inequality `|σ a - τ a| ≤ stateDist L σ τ * L a` when `L` vanishes
precisely on scalar multiples of the order unit and `stateEDist L σ τ < ⊤`. -/
theorem abs_sub_apply_le_stateDist_mul {L : Seminorm ℝ A}
    (hker : ∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A))
    {σ τ : State A} (hfin : stateEDist L σ τ < ⊤) (a : A) :
    |σ a - τ a| ≤ stateDist L σ τ * L a := by
  rcases (apply_nonneg L a).eq_or_lt with h0 | hpos
  · obtain ⟨r, hr⟩ := (hker a).mp h0.symm
    rw [← h0, mul_zero, ← hr, scalarOrderUnitHom_apply, σ.map_smul_orderUnit,
      τ.map_smul_orderUnit, sub_self, abs_zero]
  · have hb : (L a)⁻¹ • a ∈ lipClosedUnitBall L := by
      rw [mem_lipClosedUnitBall, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hle := abs_sub_apply_le_stateDist hfin hb
    have hscale : |σ ((L a)⁻¹ • a) - τ ((L a)⁻¹ • a)| = (L a)⁻¹ * |σ a - τ a| := by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hpos)]
    rw [hscale] at hle
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hpos).mp hle

/-- Separation of states by `stateDist` when `L` vanishes only on scalar multiples of the order
unit and `stateEDist L σ τ < ⊤`. -/
theorem eq_of_stateDist_eq_zero {L : Seminorm ℝ A}
    (hker : ∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A))
    {σ τ : State A} (hfin : stateEDist L σ τ < ⊤) (h0 : stateDist L σ τ = 0) :
    σ = τ := by
  ext a
  have hle := abs_sub_apply_le_stateDist_mul hker hfin a
  rw [h0, zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Monge–Kantorovich extended pseudometric space structure on `State A`, defined as a reducible
`def` rather than a global `instance` to avoid a topology diamond with the weak-* topology. -/
@[instance_reducible]
def statePseudoEMetricSpace (L : Seminorm ℝ A) : PseudoEMetricSpace (State A) :=
  PseudoEMetricSpace.ofEDist (stateEDist L) (stateEDist_self L) (stateEDist_comm L)
    (stateEDist_triangle L)

/-- Topology on `State A` induced by `stateEDist L`. -/
@[instance_reducible]
def stateMetricTopology (L : Seminorm ℝ A) : TopologicalSpace (State A) :=
  (statePseudoEMetricSpace L).toUniformSpace.toTopologicalSpace

private lemma uniformity_statePseudoEMetricSpace_eq_of_finite (L : Seminorm ℝ A)
    (hfin : ∀ σ τ : State A, stateEDist L σ τ < ⊤) :
    (statePseudoEMetricSpace L).toUniformSpace.uniformity =
      ⨅ ε > 0, 𝓟 {p : State A × State A | stateDist L p.1 p.2 < ε} := by
  refine ((statePseudoEMetricSpace L).uniformity_edist).trans (le_antisymm ?_ ?_)
  · refine le_iInf₂ fun r hr ↦ iInf₂_le_of_le (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr) ?_
    rw [principal_mono]
    intro p hp
    change stateEDist L p.1 p.2 < ENNReal.ofReal r at hp
    rw [← ofReal_stateDist (hfin p.1 p.2)] at hp
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hp
  · refine le_iInf₂ fun ε hε ↦ ?_
    obtain ⟨q, hq0, hqε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hq_pos : (0 : ℝ) < q := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hq0)
    refine iInf₂_le_of_le (q : ℝ) hq_pos ?_
    rw [principal_mono]
    intro p hp
    change stateEDist L p.1 p.2 < ε
    rw [← ofReal_stateDist (hfin p.1 p.2)]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hp |>.trans (by simpa using hqε)

/-- Genuine `MetricSpace` structure on `State A` with distance `stateDist L` and underlying
topology definitionally equal to `stateMetricTopology L`, constructed when `L` vanishes only on
scalars and `stateEDist L` is everywhere finite. Provided as a definition rather than a global
instance to avoid a topology diamond on `State A`. -/
@[instance_reducible]
def stateMetricSpaceOfFinite (L : Seminorm ℝ A)
    (hker : ∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A))
    (hfin : ∀ σ τ : State A, stateEDist L σ τ < ⊤) : MetricSpace (State A) where
  dist := stateDist L
  dist_self := by exact stateDist_self L
  dist_comm := by exact stateDist_comm L
  dist_triangle σ ρ τ := by exact stateDist_triangle (hfin σ ρ) (hfin ρ τ)
  edist := stateEDist L
  edist_dist σ τ := by exact (ofReal_stateDist (hfin σ τ)).symm
  toUniformSpace := (statePseudoEMetricSpace L).toUniformSpace
  uniformity_dist := by exact uniformity_statePseudoEMetricSpace_eq_of_finite L hfin
  eq_of_dist_eq_zero {σ τ} h0 := by exact eq_of_stateDist_eq_zero hker (hfin σ τ) h0

/-- A seminorm `L` on an order-unit space `A` is a Lip-norm if `L a = 0` holds if and only if `a`
lies in the scalar subspace `ℝ • orderUnit`, the Monge–Kantorovich distance `stateEDist L` is
finite on `State A`, and the topology `stateMetricTopology L` agrees with the weak-* topology on
`State A`. -/
def IsLipNorm (L : Seminorm ℝ A) : Prop :=
  (∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A)) ∧
    (∀ σ τ : State A, stateEDist L σ τ < ⊤) ∧
    stateMetricTopology L = (inferInstance : TopologicalSpace (State A))

/-- Definitional unfolding of `IsLipNorm`. -/
lemma isLipNorm_def (L : Seminorm ℝ A) :
    IsLipNorm L ↔
      (∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A)) ∧
        (∀ σ τ : State A, stateEDist L σ τ < ⊤) ∧
        stateMetricTopology L = (inferInstance : TopologicalSpace (State A)) := by
  rfl

/-- Characterization of `IsLipNorm L` by scalar kernel, finiteness of `stateEDist L`, and equality
with the weak-* topology on `State A`. -/
@[simp, grind =]
lemma isLipNorm_iff {L : Seminorm ℝ A} :
    IsLipNorm L ↔
      (∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A)) ∧
        (∀ σ τ : State A, stateEDist L σ τ < ⊤) ∧
        stateMetricTopology L = (inferInstance : TopologicalSpace (State A)) := by
  rfl

/-- A Lip-norm vanishes at `a` if and only if `a` lies in `Set.range (scalarOrderUnitHom A)`. -/
theorem IsLipNorm.eq_zero_iff {L : Seminorm ℝ A} (hL : IsLipNorm L) (a : A) :
    L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A) :=
  hL.1 a

/-- Every Lip-norm vanishes on `scalarOrderUnitHom A r`. -/
theorem IsLipNorm.map_scalarOrderUnitHom {L : Seminorm ℝ A} (hL : IsLipNorm L) (r : ℝ) :
    L (scalarOrderUnitHom A r) = 0 :=
  (hL.eq_zero_iff _).mpr ⟨r, rfl⟩

/-- Finiteness of `stateEDist L` for a Lip-norm `L`. -/
theorem IsLipNorm.stateEDist_lt_top {L : Seminorm ℝ A} (hL : IsLipNorm L) (σ τ : State A) :
    stateEDist L σ τ < ⊤ :=
  hL.2.1 σ τ

/-- Equality between `stateMetricTopology L` and the weak-* topology on `State A` for a Lip-norm
`L`. -/
theorem IsLipNorm.topology_eq {L : Seminorm ℝ A} (hL : IsLipNorm L) :
    stateMetricTopology L = (inferInstance : TopologicalSpace (State A)) :=
  hL.2.2

/-- Connes's quotient-diameter bound: if every `a ∈ lipClosedUnitBall L` lies within norm distance
`R` of a scalar multiple of the order unit, then `stateEDist L σ τ ≤ ENNReal.ofReal (2 * R)` for
all states `σ, τ : State A`. -/
theorem stateEDist_le_two_mul_of_quotient_bound {L : Seminorm ℝ A} {R : ℝ}
    (hquot : ∀ a ∈ lipClosedUnitBall L, ∃ r : ℝ, ‖a - scalarOrderUnitHom A r‖ ≤ R)
    (σ τ : State A) :
    stateEDist L σ τ ≤ ENNReal.ofReal (2 * R) := by
  refine iSup₂_le fun a ha ↦ ?_
  obtain ⟨r, hr⟩ := hquot a ha
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : σ a - τ a = σ (a - scalarOrderUnitHom A r) - τ (a - scalarOrderUnitHom A r) := by
    simp
  rw [hsub]
  calc
    |σ (a - scalarOrderUnitHom A r) - τ (a - scalarOrderUnitHom A r)|
      ≤ |σ (a - scalarOrderUnitHom A r)| + |τ (a - scalarOrderUnitHom A r)| := abs_sub _ _
    _ ≤ ‖a - scalarOrderUnitHom A r‖ + ‖a - scalarOrderUnitHom A r‖ :=
        add_le_add (σ.abs_apply_le_norm _) (τ.abs_apply_le_norm _)
    _ ≤ R + R := add_le_add hr hr
    _ = 2 * R := (two_mul R).symm

/-- Real-valued form of Connes's quotient-diameter bound: if every `a ∈ lipClosedUnitBall L` lies
within norm distance `R` of `Set.range (scalarOrderUnitHom A)`, then `stateDist L σ τ ≤ 2 * R` for
all states `σ, τ : State A`. -/
theorem stateDist_le_two_mul_of_quotient_bound {L : Seminorm ℝ A} {R : ℝ}
    (hquot : ∀ a ∈ lipClosedUnitBall L, ∃ r : ℝ, ‖a - scalarOrderUnitHom A r‖ ≤ R)
    (σ τ : State A) :
    stateDist L σ τ ≤ 2 * R := by
  obtain ⟨r₀, hr₀⟩ := hquot 0 (zero_mem_lipClosedUnitBall L)
  have hR : 0 ≤ R := (norm_nonneg _).trans hr₀
  have hle := stateEDist_le_two_mul_of_quotient_bound hquot σ τ
  have hfin : stateEDist L σ τ < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_stateDist hfin] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Connes's metric criterion: if `L` vanishes only on scalar multiples of the order unit and
`lipClosedUnitBall L` has bounded image modulo scalars, then `stateDist L` defines a `MetricSpace`
structure on `State A`. -/
@[instance_reducible]
def stateMetricSpaceOfQuotientBound (L : Seminorm ℝ A)
    (hker : ∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A)) {R : ℝ}
    (hquot : ∀ a ∈ lipClosedUnitBall L, ∃ r : ℝ, ‖a - scalarOrderUnitHom A r‖ ≤ R) :
    MetricSpace (State A) :=
  stateMetricSpaceOfFinite L hker fun σ τ ↦
    (stateEDist_le_two_mul_of_quotient_bound hquot σ τ).trans_lt ENNReal.ofReal_lt_top

private lemma isOpen_stateEDist_lt_of_topology_eq {L : Seminorm ℝ A}
    (htop : stateMetricTopology L = (inferInstance : TopologicalSpace (State A)))
    (σ : State A) (ε : ℝ≥0∞) :
    IsOpen {τ : State A | stateEDist L σ τ < ε} := by
  let pm := statePseudoEMetricSpace L
  have heq : {τ : State A | stateEDist L σ τ < ε} =
      @Metric.eball (State A) pm.toEDist σ ε := by
    ext τ
    simp only [Set.mem_ofPred_eq, Metric.mem_eball]
    change stateEDist L σ τ < ε ↔ stateEDist L τ σ < ε
    rw [stateEDist_comm]
  rw [heq]
  exact @Eq.ndrec (TopologicalSpace (State A)) (stateMetricTopology L)
    (fun t ↦ @IsOpen (State A) t (@Metric.eball (State A) pm.toEDist σ ε))
    (@Metric.isOpen_eball (State A) σ pm ε)
    (inferInstance : TopologicalSpace (State A)) htop

private lemma stateMetricTopology_le_weakStar {L : Seminorm ℝ A}
    (hker : ∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A))
    (hfin : ∀ σ τ : State A, stateEDist L σ τ < ⊤) :
    stateMetricTopology L ≤ (inferInstance : TopologicalSpace (State A)) := by
  let pm := statePseudoEMetricSpace L
  have hcont : @Continuous (State A) (State A) (stateMetricTopology L) inferInstance id := by
    rw [@State.continuous_iff_forall_continuous_eval A _ _ _ _ _ _ (State A)
      (stateMetricTopology L) id]
    intro a
    rw [@continuous_iff_continuousAt (State A) ℝ (stateMetricTopology L) _]
    intro σ
    change Tendsto (fun τ : State A ↦ τ a) (@nhds (State A) (stateMetricTopology L) σ) (𝓝 (σ a))
    rw [(@Metric.nhds_basis_eball (State A) σ pm).tendsto_iff Metric.nhds_basis_ball]
    intro ε hε
    have hdenom : 0 < L a + 1 := add_pos_of_nonneg_of_pos (apply_nonneg L a) zero_lt_one
    let δ : ℝ := ε / (L a + 1)
    have hδ : 0 < δ := div_pos hε hdenom
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun τ hτ ↦ ?_⟩
    change stateEDist L τ σ < ENNReal.ofReal δ at hτ
    rw [← ofReal_stateDist (hfin τ σ)] at hτ
    have hd : stateDist L τ σ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp hτ
    rw [Metric.mem_ball, Real.dist_eq]
    have hle := abs_sub_apply_le_stateDist_mul hker (hfin τ σ) a
    have hmul : δ * (L a + 1) = ε := div_mul_cancel₀ ε hdenom.ne'
    nlinarith [stateDist_nonneg L τ σ, apply_nonneg L a]
  exact continuous_id_iff_le.mp hcont

/-- **Rieffel's total-boundedness criterion for Lip-norms**: an `ℝ`-seminorm `L` on an order-unit
space `A` is a Lip-norm if and only if `L` vanishes precisely on scalar multiples of the order
unit, `stateEDist L` is uniformly bounded on `State A`, and the joint unit ball
`lipNormUnitBall L = {a : A | L a ≤ 1 ∧ ‖a‖ ≤ 1}` is norm-totally bounded in `A`. -/
theorem isLipNorm_iff_totallyBounded (L : Seminorm ℝ A) :
    IsLipNorm L ↔
      (∀ a : A, L a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A)) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ σ τ : State A, stateEDist L σ τ ≤ ENNReal.ofReal M) ∧
        TotallyBounded (lipNormUnitBall L) := by
  by_cases hnt : Nontrivial A
  · constructor
    · rintro ⟨hker, hfin, htop⟩
      obtain ⟨ν⟩ := (inferInstance : Nonempty (State A))
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
        (fun φ : State A ↦ {ψ : State A | stateEDist L φ ψ < 1})
        (fun φ ↦ isOpen_stateEDist_lt_of_topology_eq htop φ 1)
        fun φ _ ↦ mem_iUnion.mpr ⟨φ, by simp⟩
      let fsup : State A → ℝ≥0∞ := fun φ ↦ stateEDist L φ ν
      let D : ℝ≥0∞ := t.sup fsup + 1
      have hD_lt : D < ⊤ := ENNReal.add_lt_top.mpr
        ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr ENNReal.top_ne_zero)).mpr
          fun φ _ ↦ hfin φ ν, ENNReal.one_lt_top⟩
      have hD_le : ∀ σ : State A, stateEDist L σ ν ≤ D := by
        intro σ
        obtain ⟨φ, hφt, hφσ⟩ := mem_iUnion₂.mp (ht (mem_univ σ))
        calc
          stateEDist L σ ν ≤ stateEDist L σ φ + stateEDist L φ ν := stateEDist_triangle L σ φ ν
          _ = stateEDist L φ σ + fsup φ := by rw [stateEDist_comm]
          _ ≤ 1 + t.sup fsup := add_le_add hφσ.le (Finset.le_sup hφt)
          _ = D := add_comm _ _
      have h2D_lt : 2 * D < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hD_lt
      let M : ℝ := (2 * D).toReal
      have hM_bound : ∀ σ τ : State A, stateEDist L σ τ ≤ ENNReal.ofReal M := by
        intro σ τ
        rw [ENNReal.ofReal_toReal h2D_lt.ne, two_mul]
        calc
          stateEDist L σ τ ≤ stateEDist L σ ν + stateEDist L ν τ := stateEDist_triangle L σ ν τ
          _ = stateEDist L σ ν + stateEDist L τ ν := by rw [stateEDist_comm L ν τ]
          _ ≤ D + D := add_le_add (hD_le σ) (hD_le τ)
      let Φ : A → BoundedContinuousFunction (State A) ℝ := fun a ↦
        BoundedContinuousFunction.mkOfCompact ⟨fun σ : State A ↦ σ a, State.continuous_eval a⟩
      have hΦ_apply : ∀ (a : A) (σ : State A), Φ a σ = σ a := fun _ _ ↦ rfl
      have hΦ_iso : Isometry Φ := Isometry.of_dist_eq fun a₁ a₂ ↦ by
        rw [dist_eq_norm a₁ a₂]
        refine le_antisymm ?_ ?_
        · refine (BoundedContinuousFunction.dist_le (f := Φ a₁) (g := Φ a₂)
              (norm_nonneg (a₁ - a₂))).mpr fun σ ↦ ?_
          rw [hΦ_apply, hΦ_apply, Real.dist_eq, ← map_sub]
          exact σ.abs_apply_le_norm (a₁ - a₂)
        · rw [norm_eq_ciSup_state (a₁ - a₂)]
          refine ciSup_le fun σ ↦ ?_
          have habs : |σ (a₁ - a₂)| = dist (Φ a₁ σ) (Φ a₂ σ) := by
            rw [hΦ_apply, hΦ_apply, Real.dist_eq, ← map_sub]
          rw [habs]
          exact BoundedContinuousFunction.dist_coe_le_dist σ
      let S : Set A := lipNormUnitBall L
      have hin_s : ∀ (f : BoundedContinuousFunction (State A) ℝ) (σ : State A),
          f ∈ Φ '' S → f σ ∈ Metric.closedBall (0 : ℝ) 1 := by
        rintro _ σ ⟨a, ha, rfl⟩
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hΦ_apply]
        exact (σ.abs_apply_le_norm a).trans ha.2
      have hequi : Equicontinuous ((↑) : (Φ '' S) → State A → ℝ) := by
        intro σ
        rw [Metric.equicontinuousAt_iff_pair]
        intro ε hε
        refine ⟨{τ : State A | stateEDist L σ τ < ENNReal.ofReal (ε / 3)},
          (isOpen_stateEDist_lt_of_topology_eq htop σ _).mem_nhds (by simp [hε]), ?_⟩
        rintro τ₁ hτ₁ τ₂ hτ₂ ⟨_, ⟨a, ha, rfl⟩⟩
        have hd12 : stateEDist L τ₁ τ₂ < ENNReal.ofReal (2 * ε / 3) := by
          calc
            stateEDist L τ₁ τ₂ ≤ stateEDist L τ₁ σ + stateEDist L σ τ₂ :=
              stateEDist_triangle L τ₁ σ τ₂
            _ = stateEDist L σ τ₁ + stateEDist L σ τ₂ := by rw [stateEDist_comm L τ₁ σ]
            _ < ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := ENNReal.add_lt_add hτ₁ hτ₂
            _ = ENNReal.ofReal (2 * ε / 3) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                ring_nf
        have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
          ((ofReal_abs_sub_le_stateEDist ha.1).trans_lt hd12)
        change dist (Φ a τ₁) (Φ a τ₂) < ε
        rw [hΦ_apply, hΦ_apply, Real.dist_eq]
        linarith
      have hcomp_cl : IsCompact (closure (Φ '' S)) :=
        BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) 1)
          (isCompact_closedBall 0 1) (Φ '' S) hin_s hequi
      have htb_S : TotallyBounded S :=
        (totallyBounded_image_iff hΦ_iso.isUniformInducing).mp
          (totallyBounded_closure.mp hcomp_cl.totallyBounded)
      exact ⟨hker, ⟨M, ENNReal.toReal_nonneg, hM_bound⟩, htb_S⟩
    · rintro ⟨hker, ⟨M, hM0, hM⟩, htb⟩
      have hfin : ∀ σ τ : State A, stateEDist L σ τ < ⊤ :=
        fun σ τ ↦ (hM σ τ).trans_lt ENNReal.ofReal_lt_top
      refine ⟨hker, hfin, le_antisymm (stateMetricTopology_le_weakStar hker hfin) ?_⟩
      obtain ⟨ν⟩ := (inferInstance : Nonempty (State A))
      let Cν : Set A := (fun a : A ↦ a - scalarOrderUnitHom A (ν a)) '' lipClosedUnitBall L
      let K : ℝ := max M 1
      have hK1 : 1 ≤ K := le_max_right M 1
      have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
      have hCν_sub : Cν ⊆ (fun x : A ↦ K • x) '' lipNormUnitBall L := by
        rintro _ ⟨a, ha, rfl⟩
        let b : A := a - scalarOrderUnitHom A (ν a)
        have hLb : L b ≤ 1 := by
          have hL0 : L (scalarOrderUnitHom A (ν a)) = 0 := (hker _).mpr ⟨ν a, rfl⟩
          calc
            L b ≤ L a + L (scalarOrderUnitHom A (ν a)) := map_sub_le_add L a _
            _ = L a := by rw [hL0, add_zero]
            _ ≤ 1 := ha
        have hnorm_b : ‖b‖ ≤ K := by
          rw [norm_eq_ciSup_state b]
          refine (ciSup_le fun σ ↦ ?_).trans (le_max_left M 1)
          have hσb : σ b = σ a - ν a := by simp [b]
          rw [hσb]
          exact (ENNReal.ofReal_le_ofReal_iff hM0).mp
            ((ofReal_abs_sub_le_stateEDist ha).trans (hM σ ν))
        refine ⟨K⁻¹ • b, ⟨?_, ?_⟩, smul_inv_smul₀ hKpos.ne' b⟩
        · rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le)]
          calc
            K⁻¹ * L b ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hK1) hLb (apply_nonneg L b)
              zero_le_one
            _ = 1 := mul_one 1
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le)]
          calc
            K⁻¹ * ‖b‖ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left hnorm_b (inv_nonneg.mpr hKpos.le)
            _ = 1 := inv_mul_cancel₀ hKpos.ne'
      have htb_Cν : TotallyBounded Cν :=
        (htb.image (uniformContinuous_id.const_smul K)).subset hCν_sub
      let pm := statePseudoEMetricSpace L
      rw [TopologicalSpace.le_def]
      intro s hs
      rw [isOpen_iff_mem_nhds]
      intro σ hσs
      obtain ⟨ε, hε, hεs⟩ := (@Metric.nhds_basis_eball (State A) σ pm).mem_iff.mp
        ((@isOpen_iff_mem_nhds (State A) (stateMetricTopology L) s).mp hs σ hσs)
      obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
      have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr0)
      have hr3_pos : (0 : ℝ) < (r : ℝ) / 3 := by positivity
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb_Cν ((r : ℝ) / 3) hr3_pos
      have hnhds : ∀ᶠ τ : State A in 𝓝 σ, ∀ b₀ ∈ t, |τ b₀ - σ b₀| < (r : ℝ) / 3 := by
        rw [ht_fin.eventually_all]
        intro b₀ _
        have hcont : Continuous (fun τ : State A ↦ |τ b₀ - σ b₀|) :=
          ((State.continuous_eval b₀).sub continuous_const).abs
        exact hcont.tendsto σ (gt_mem_nhds (by simpa using hr3_pos))
      filter_upwards [hnhds] with τ hτ
      refine hεs (lt_of_le_of_lt ?_ hrε)
      change stateEDist L τ σ ≤ (r : ℝ≥0∞)
      rw [ENNReal.coe_nnreal_eq]
      refine iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal ?_
      let b : A := a - scalarOrderUnitHom A (ν a)
      obtain ⟨b₀, hb₀t, hdist_b⟩ := mem_iUnion₂.mp (ht_cov ⟨a, ha, rfl⟩)
      rw [Metric.mem_ball, dist_eq_norm] at hdist_b
      have hdiff : τ a - σ a = τ (b - b₀) + (τ b₀ - σ b₀) - σ (b - b₀) := by
        have h1 : τ a - σ a = τ b - σ b := by simp [b]
        rw [h1, map_sub τ b b₀, map_sub σ b b₀]
        ring
      rw [hdiff]
      have h1 := (τ.abs_apply_le_norm (b - b₀)).trans hdist_b.le
      have h2 := (hτ b₀ hb₀t).le
      have h3 := (σ.abs_apply_le_norm (b - b₀)).trans hdist_b.le
      have h4 : |τ (b - b₀) + (τ b₀ - σ b₀) - σ (b - b₀)| ≤
          |τ (b - b₀)| + |τ b₀ - σ b₀| + |σ (b - b₀)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have htop_eq : stateMetricTopology L = (inferInstance : TopologicalSpace (State A)) := by
      refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
      rw [Set.eq_empty_of_isEmpty s]
      exact ⟨fun _ ↦ isOpen_empty, fun _ ↦ @isOpen_empty _ (stateMetricTopology L)⟩
    have htb : TotallyBounded (lipNormUnitBall L) :=
      (Set.subsingleton_of_subsingleton (s := lipNormUnitBall L)).finite.totallyBounded
    exact ⟨fun h ↦ ⟨h.1, ⟨0, le_rfl, fun σ ↦ IsEmpty.elim inferInstance σ⟩, htb⟩,
      fun h ↦ ⟨h.1, fun σ ↦ IsEmpty.elim inferInstance σ, htop_eq⟩⟩

end LipNorm

/-! ### Quantum metric spaces, metric state spaces, and morphisms -/

/-- A quantum metric space `(A, L)` in the sense of Rieffel: an order-unit space `A` equipped with
a Lip-norm `lipNorm`. -/
class QuantumMetricSpace (A : Type*) [NormedAddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A] where
  /-- The distinguished Lip-norm on `A`. -/
  lipNorm : Seminorm ℝ A
  /-- Proof that `lipNorm` is a Lip-norm on `A`. -/
  isLipNorm_lipNorm : IsLipNorm lipNorm

section QuantumMetricSpaceLemmas

variable {A : Type*} [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A] [QuantumMetricSpace A]

/-- In a quantum metric space, `lipNorm a = 0` holds if and only if `a` lies in the range of
`scalarOrderUnitHom A`. -/
theorem QuantumMetricSpace.lipNorm_eq_zero_iff (a : A) :
    QuantumMetricSpace.lipNorm a = 0 ↔ a ∈ Set.range (scalarOrderUnitHom A) :=
  QuantumMetricSpace.isLipNorm_lipNorm.eq_zero_iff a

/-- The Lip-norm vanishes on the scalar embedding `scalarOrderUnitHom A r`. -/
theorem QuantumMetricSpace.lipNorm_scalarOrderUnitHom (r : ℝ) :
    QuantumMetricSpace.lipNorm (scalarOrderUnitHom A r) = 0 :=
  QuantumMetricSpace.isLipNorm_lipNorm.map_scalarOrderUnitHom r

/-- The Lip-norm vanishes at `OrderUnitSpace.orderUnit`. -/
@[simp]
theorem QuantumMetricSpace.lipNorm_orderUnit :
    QuantumMetricSpace.lipNorm (OrderUnitSpace.orderUnit : A) = 0 := by
  simpa using QuantumMetricSpace.lipNorm_scalarOrderUnitHom (A := A) 1

/-- The Lip-norm vanishes on scalar multiples of `OrderUnitSpace.orderUnit`. -/
@[simp]
theorem QuantumMetricSpace.lipNorm_smul_orderUnit (r : ℝ) :
    QuantumMetricSpace.lipNorm (r • (OrderUnitSpace.orderUnit : A)) = 0 := by
  simpa using QuantumMetricSpace.lipNorm_scalarOrderUnitHom (A := A) r

/-- Finiteness of `stateEDist QuantumMetricSpace.lipNorm` on `State A`. -/
theorem QuantumMetricSpace.stateEDist_lt_top (σ τ : State A) :
    stateEDist QuantumMetricSpace.lipNorm σ τ < ⊤ :=
  QuantumMetricSpace.isLipNorm_lipNorm.stateEDist_lt_top σ τ

/-- Equality between `stateMetricTopology QuantumMetricSpace.lipNorm` and the weak-* topology on
`State A`. -/
theorem QuantumMetricSpace.stateMetricTopology_eq :
    stateMetricTopology (QuantumMetricSpace.lipNorm (A := A)) =
      (inferInstance : TopologicalSpace (State A)) :=
  QuantumMetricSpace.isLipNorm_lipNorm.topology_eq

/-- Uniform boundedness of `stateEDist QuantumMetricSpace.lipNorm` on `State A`. -/
theorem QuantumMetricSpace.exists_stateEDist_bound :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ σ τ : State A, stateEDist QuantumMetricSpace.lipNorm σ τ ≤ ENNReal.ofReal M :=
  ((isLipNorm_iff_totallyBounded (QuantumMetricSpace.lipNorm (A := A))).mp
    QuantumMetricSpace.isLipNorm_lipNorm).2.1

/-- Total boundedness of `lipNormUnitBall QuantumMetricSpace.lipNorm`. -/
theorem QuantumMetricSpace.totallyBounded_lipNormUnitBall :
    TotallyBounded (lipNormUnitBall (QuantumMetricSpace.lipNorm (A := A))) :=
  ((isLipNorm_iff_totallyBounded (QuantumMetricSpace.lipNorm (A := A))).mp
    QuantumMetricSpace.isLipNorm_lipNorm).2.2

end QuantumMetricSpaceLemmas

/-- Natural `QuantumMetricSpace` structure on `ℝ` with `lipNorm = 0`. -/
instance instQuantumMetricSpaceReal : QuantumMetricSpace ℝ where
  lipNorm := 0
  isLipNorm_lipNorm := by
    refine ⟨fun r ↦ ?_, fun σ τ ↦ ?_, ?_⟩
    · simp only [zero_apply, true_iff]
      exact ⟨r, by simp⟩
    · rw [Subsingleton.elim σ τ, stateEDist_self]
      exact ENNReal.zero_lt_top
    · refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨σ, hσ⟩
      · exact ⟨fun _ ↦ isOpen_empty, fun _ ↦ @isOpen_empty _ (stateMetricTopology 0)⟩
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun τ ↦ Subsingleton.elim σ τ ▸ hσ
        rw [hs]
        exact ⟨fun _ ↦ isOpen_univ, fun _ ↦ @isOpen_univ _ (stateMetricTopology 0)⟩

/-- The Lip-norm on `ℝ` is `0`. -/
@[simp]
theorem lipNorm_real : (QuantumMetricSpace.lipNorm : Seminorm ℝ ℝ) = 0 := by
  rfl

/-- The metric state space `S(A, L)` of a quantum metric space `A`, equipped with the
Monge–Kantorovich metric `dist σ τ = stateDist QuantumMetricSpace.lipNorm σ.toState τ.toState`.
Defined as a dedicated wrapper structure over `State A` so that its metric topology does not form a
typeclass diamond with `State.instTopologicalSpace`. -/
@[ext]
structure StateSpace (A : Type*) [NormedAddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A]
    [QuantumMetricSpace A] where
  /-- The underlying state on `A`. -/
  toState : State A

namespace StateSpace

section Basic

variable {A : Type*} [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A] [QuantumMetricSpace A]

/-- Function coercion for points of `StateSpace A`. -/
instance instFunLike : FunLike (StateSpace A) A ℝ where
  coe σ := σ.toState
  coe_injective σ τ h := by
    cases σ
    cases τ
    congr
    exact DFunLike.coe_injective h

/-- `ℝ`-linear map class instance for `StateSpace A`. -/
instance instLinearMapClass : LinearMapClass (StateSpace A) ℝ A ℝ where
  map_add σ := by exact map_add σ.toState
  map_smulₛₗ σ := by exact map_smul σ.toState

/-- Order-homomorphism class instance for `StateSpace A`. -/
instance instOrderHomClass : OrderHomClass (StateSpace A) A ℝ where
  map_rel σ _ _ hab := by exact σ.toState.monotone hab

/-- Function coercion of `σ.toState` agrees with `σ`. -/
@[simp]
lemma coe_toState (σ : StateSpace A) : (σ.toState : A → ℝ) = σ := by
  rfl

/-- Applying `σ.toState` agrees with applying `σ`. -/
@[simp]
lemma toState_apply (σ : StateSpace A) (a : A) : σ.toState a = σ a := by
  rfl

/-- Applying `StateSpace.mk σ` agrees with applying `σ`. -/
@[simp]
lemma mk_apply (σ : State A) (a : A) : (StateSpace.mk σ) a = σ a := by
  rfl

/-- Every point of `StateSpace A` maps `OrderUnitSpace.orderUnit` to `1`. -/
@[simp]
theorem map_orderUnit (σ : StateSpace A) : σ OrderUnitSpace.orderUnit = 1 :=
  σ.toState.map_orderUnit

/-- Every point of `StateSpace A` maps `r • OrderUnitSpace.orderUnit` to `r`. -/
theorem map_smul_orderUnit (σ : StateSpace A) (r : ℝ) :
    σ (r • OrderUnitSpace.orderUnit) = r :=
  σ.toState.map_smul_orderUnit r

/-- Every point of `StateSpace A` is norm-contractive: `|σ a| ≤ ‖a‖` for all `a : A`. -/
theorem abs_apply_le_norm (σ : StateSpace A) (a : A) : |σ a| ≤ ‖a‖ :=
  σ.toState.abs_apply_le_norm a

/-- Canonical bijection between `StateSpace A` and `State A`. -/
def equivState : StateSpace A ≃ State A where
  toFun := toState
  invFun := mk
  left_inv σ := by cases σ; rfl
  right_inv _ := by rfl

/-- Applying `StateSpace.equivState` extracts `toState`. -/
@[simp, grind =]
lemma equivState_apply (σ : StateSpace A) : equivState σ = σ.toState := by
  rfl

/-- Applying `StateSpace.equivState.symm` wraps a `State A` into `StateSpace A`. -/
@[simp, grind =]
lemma equivState_symm_apply (σ : State A) : equivState.symm σ = ⟨σ⟩ := by
  rfl

/-- Monge–Kantorovich `MetricSpace` structure on `StateSpace A`. -/
instance instMetricSpace : MetricSpace (StateSpace A) where
  dist σ τ := stateDist QuantumMetricSpace.lipNorm σ.toState τ.toState
  dist_self σ := by exact stateDist_self QuantumMetricSpace.lipNorm σ.toState
  dist_comm σ τ := by exact stateDist_comm QuantumMetricSpace.lipNorm σ.toState τ.toState
  dist_triangle σ ρ τ := by
    exact stateDist_triangle (QuantumMetricSpace.stateEDist_lt_top σ.toState ρ.toState)
      (QuantumMetricSpace.stateEDist_lt_top ρ.toState τ.toState)
  edist σ τ := stateEDist QuantumMetricSpace.lipNorm σ.toState τ.toState
  edist_dist σ τ := by
    exact (ofReal_stateDist (QuantumMetricSpace.stateEDist_lt_top σ.toState τ.toState)).symm
  eq_of_dist_eq_zero {σ τ} h0 := by
    ext a
    have hEq := eq_of_stateDist_eq_zero QuantumMetricSpace.lipNorm_eq_zero_iff
      (QuantumMetricSpace.stateEDist_lt_top σ.toState τ.toState) h0
    exact DFunLike.congr_fun hEq a

/-- Distance in `StateSpace A` equals `stateDist QuantumMetricSpace.lipNorm` on the underlying
states. -/
@[simp, grind =]
theorem dist_eq_stateDist (σ τ : StateSpace A) :
    dist σ τ = stateDist QuantumMetricSpace.lipNorm σ.toState τ.toState := by
  rfl

/-- Extended distance in `StateSpace A` equals `stateEDist QuantumMetricSpace.lipNorm` on the
underlying states. -/
@[simp, grind =]
theorem edist_eq_stateEDist (σ τ : StateSpace A) :
    edist σ τ = stateEDist QuantumMetricSpace.lipNorm σ.toState τ.toState := by
  rfl

/-- Supremum formula `dist σ τ = sSup { |σ a - τ a| : lipNorm a ≤ 1 }` on `StateSpace A`. -/
theorem dist_eq_sSup (σ τ : StateSpace A) :
    dist σ τ =
      sSup ((fun a : A ↦ |σ a - τ a|) '' lipClosedUnitBall QuantumMetricSpace.lipNorm) := by
  rfl

/-- Pointwise bound `|σ a - τ a| ≤ dist σ τ` whenever `QuantumMetricSpace.lipNorm a ≤ 1`. -/
theorem abs_sub_apply_le_dist {σ τ : StateSpace A} {a : A}
    (ha : QuantumMetricSpace.lipNorm a ≤ 1) :
    |σ a - τ a| ≤ dist σ τ :=
  abs_sub_apply_le_stateDist (QuantumMetricSpace.stateEDist_lt_top σ.toState τ.toState) ha

/-- Homogeneous Kantorovich inequality `|σ a - τ a| ≤ dist σ τ * QuantumMetricSpace.lipNorm a` on
`StateSpace A`. -/
theorem abs_sub_apply_le_dist_mul (σ τ : StateSpace A) (a : A) :
    |σ a - τ a| ≤ dist σ τ * QuantumMetricSpace.lipNorm a :=
  abs_sub_apply_le_stateDist_mul QuantumMetricSpace.lipNorm_eq_zero_iff
    (QuantumMetricSpace.stateEDist_lt_top σ.toState τ.toState) a

/-- Characterization of `dist σ τ ≤ C` over the closed Lip-unit ball. -/
theorem dist_le_iff {σ τ : StateSpace A} {C : ℝ} :
    dist σ τ ≤ C ↔ ∀ a : A, QuantumMetricSpace.lipNorm a ≤ 1 → |σ a - τ a| ≤ C :=
  stateDist_le_iff (QuantumMetricSpace.stateEDist_lt_top σ.toState τ.toState)

/-- Characterization of `dist σ τ ≤ C` (for `0 ≤ C`) via homogeneous bounds across all `a : A`. -/
theorem dist_le_iff_forall_le_mul {σ τ : StateSpace A} {C : ℝ} (hC : 0 ≤ C) :
    dist σ τ ≤ C ↔ ∀ a : A, |σ a - τ a| ≤ C * QuantumMetricSpace.lipNorm a := by
  rw [dist_le_iff]
  constructor
  · intro h a
    exact (abs_sub_apply_le_dist_mul σ τ a).trans
      (mul_le_mul_of_nonneg_right (dist_le_iff.mpr h) (apply_nonneg _ a))
  · intro h a ha
    calc
      |σ a - τ a| ≤ C * QuantumMetricSpace.lipNorm a := h a
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left ha hC
      _ = C := mul_one C

/-- Pointwise evaluation `σ ↦ σ a` on `StateSpace A` is Lipschitz with constant
`Real.toNNReal (QuantumMetricSpace.lipNorm a)`. -/
theorem lipschitzWith_eval (a : A) :
    LipschitzWith (Real.toNNReal (QuantumMetricSpace.lipNorm a))
      (fun σ : StateSpace A ↦ σ a) :=
  LipschitzWith.of_dist_le_mul fun σ τ ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal _ (apply_nonneg _ a), mul_comm]
    exact abs_sub_apply_le_dist_mul σ τ a

/-- Pointwise evaluation `σ ↦ σ a` is continuous on `StateSpace A`. -/
theorem continuous_eval (a : A) : Continuous (fun σ : StateSpace A ↦ σ a) :=
  (lipschitzWith_eval a).continuous

/-- Canonical homeomorphism `StateSpace A ≃ₜ State A` witnessing that the Monge–Kantorovich metric
on `StateSpace A` metrizes the weak-* topology on `State A`. -/
def homeomorphState : StateSpace A ≃ₜ State A where
  toEquiv := equivState
  continuous_toFun := by
    exact State.continuous_iff_forall_continuous_eval.mpr continuous_eval
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro σ
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hopen : IsOpen {τ : State A |
        stateEDist QuantumMetricSpace.lipNorm σ τ < ENNReal.ofReal ε} :=
      isOpen_stateEDist_lt_of_topology_eq QuantumMetricSpace.stateMetricTopology_eq σ
        (ENNReal.ofReal ε)
    have hmem : {τ : State A |
        stateEDist QuantumMetricSpace.lipNorm σ τ < ENNReal.ofReal ε} ∈ 𝓝 σ :=
      hopen.mem_nhds (by simp [hε])
    filter_upwards [hmem] with τ hτ
    change stateDist QuantumMetricSpace.lipNorm τ σ < ε
    have hτ' : stateEDist QuantumMetricSpace.lipNorm τ σ < ENNReal.ofReal ε := by
      rwa [stateEDist_comm]
    rw [← ofReal_stateDist (QuantumMetricSpace.stateEDist_lt_top τ σ)] at hτ'
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hτ'

/-- Applying `StateSpace.homeomorphState` extracts `toState`. -/
@[simp]
lemma homeomorphState_apply (σ : StateSpace A) : homeomorphState σ = σ.toState := by
  rfl

/-- Applying `StateSpace.homeomorphState.symm` wraps a `State A` into `StateSpace A`. -/
@[simp]
lemma homeomorphState_symm_apply (σ : State A) : homeomorphState.symm σ = ⟨σ⟩ := by
  rfl

/-- Compactness of `StateSpace A` for the Monge–Kantorovich metric topology. -/
instance instCompactSpace : CompactSpace (StateSpace A) :=
  homeomorphState.symm.compactSpace

/-- Nonemptiness of `StateSpace A` for every nontrivial quantum metric space `A`. -/
instance instNonempty [Nontrivial A] : Nonempty (StateSpace A) :=
  Nonempty.map mk inferInstance

/-- Emptiness of `StateSpace A` when `A` is a subsingleton. -/
instance instIsEmptyOfSubsingleton [Subsingleton A] : IsEmpty (StateSpace A) :=
  equivState.isEmpty

end Basic

/-- Unique inhabitant of `StateSpace ℝ`. -/
instance instUniqueReal : Unique (StateSpace ℝ) where
  default := ⟨State.real⟩
  uniq σ := by
    ext r
    have h : σ.toState = State.real := Subsingleton.elim _ _
    exact DFunLike.congr_fun h r

end StateSpace

/-- A morphism `(A, L_A) → (B, L_B)` between two quantum metric spaces: an order-unit morphism
`φ : A → B` satisfying `L_B (φ a) ≤ L_A a` for all `a : A`. -/
structure QuantumMetricHom (A B : Type*)
    [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [NormedSpace ℝ A]
    [PosSMulMono ℝ A] [OrderUnitSpace A] [QuantumMetricSpace A]
    [NormedAddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [NormedSpace ℝ B]
    [PosSMulMono ℝ B] [OrderUnitSpace B] [QuantumMetricSpace B]
    extends OrderUnitHom A B where
  /-- Lip-norm contractivity of the underlying order-unit morphism. -/
  map_lipNorm_le' : ∀ a : A,
    QuantumMetricSpace.lipNorm (toOrderUnitHom a) ≤ QuantumMetricSpace.lipNorm a

/-- Underlying order-unit morphism of a `QuantumMetricHom`. -/
add_decl_doc QuantumMetricHom.toOrderUnitHom

namespace QuantumMetricHom

section Basic

variable {A B C D : Type*}
  [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [NormedSpace ℝ A]
  [PosSMulMono ℝ A] [OrderUnitSpace A] [QuantumMetricSpace A]
  [NormedAddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [NormedSpace ℝ B]
  [PosSMulMono ℝ B] [OrderUnitSpace B] [QuantumMetricSpace B]
  [NormedAddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C] [NormedSpace ℝ C]
  [PosSMulMono ℝ C] [OrderUnitSpace C] [QuantumMetricSpace C]
  [NormedAddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D] [NormedSpace ℝ D]
  [PosSMulMono ℝ D] [OrderUnitSpace D] [QuantumMetricSpace D]

/-- Function coercion for morphisms of quantum metric spaces. -/
instance instFunLike : FunLike (QuantumMetricHom A B) A B where
  coe φ := φ.toOrderUnitHom
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

/-- `ℝ`-linear map class instance for morphisms of quantum metric spaces. -/
instance instLinearMapClass : LinearMapClass (QuantumMetricHom A B) ℝ A B where
  map_add φ := by exact map_add φ.toOrderUnitHom
  map_smulₛₗ φ := by exact map_smul φ.toOrderUnitHom

/-- Order-homomorphism class instance for morphisms of quantum metric spaces. -/
instance instOrderHomClass : OrderHomClass (QuantumMetricHom A B) A B where
  map_rel φ _ _ hab := by exact φ.toOrderUnitHom.monotone hab

/-- Two morphisms of quantum metric spaces are equal if they agree pointwise. -/
@[ext]
theorem ext {φ ψ : QuantumMetricHom A B} (h : ∀ a : A, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Coercion of `φ.toOrderUnitHom` agrees with `φ`. -/
@[simp]
lemma coe_toOrderUnitHom (φ : QuantumMetricHom A B) : (φ.toOrderUnitHom : A → B) = φ := by
  rfl

/-- Applying `φ.toOrderUnitHom` agrees with applying `φ`. -/
@[simp]
lemma toOrderUnitHom_apply (φ : QuantumMetricHom A B) (a : A) : φ.toOrderUnitHom a = φ a := by
  rfl

/-- Applying `QuantumMetricHom.mk` evaluates the underlying order-unit morphism. -/
@[simp]
lemma mk_apply (f : OrderUnitHom A B)
    (hL : ∀ a : A, QuantumMetricSpace.lipNorm (f a) ≤ QuantumMetricSpace.lipNorm a) (a : A) :
    (QuantumMetricHom.mk f hL) a = f a := by
  rfl

/-- A morphism of quantum metric spaces preserves the distinguished order unit. -/
@[simp]
theorem map_orderUnit (φ : QuantumMetricHom A B) :
    φ OrderUnitSpace.orderUnit = OrderUnitSpace.orderUnit :=
  φ.toOrderUnitHom.map_orderUnit

/-- A morphism of quantum metric spaces preserves scalar multiples of the order unit. -/
theorem map_smul_orderUnit (φ : QuantumMetricHom A B) (r : ℝ) :
    φ (r • OrderUnitSpace.orderUnit) = r • OrderUnitSpace.orderUnit :=
  φ.toOrderUnitHom.map_smul_orderUnit r

/-- Every morphism of quantum metric spaces is monotone. -/
protected theorem monotone (φ : QuantumMetricHom A B) : Monotone φ :=
  φ.toOrderUnitHom.monotone

/-- Every morphism of quantum metric spaces maps nonnegative elements to nonnegative elements. -/
protected theorem map_nonneg (φ : QuantumMetricHom A B) {a : A} (ha : 0 ≤ a) : 0 ≤ φ a :=
  φ.toOrderUnitHom.map_nonneg ha

/-- Every morphism of quantum metric spaces is contractive for the order-unit norms. -/
theorem norm_map_le (φ : QuantumMetricHom A B) (a : A) : ‖φ a‖ ≤ ‖a‖ :=
  φ.toOrderUnitHom.norm_map_le a

/-- Every morphism of quantum metric spaces is continuous for the order-unit norm topologies. -/
protected theorem continuous (φ : QuantumMetricHom A B) : Continuous φ :=
  φ.toOrderUnitHom.continuous

/-- Lip-norm contractivity `lipNorm (φ a) ≤ lipNorm a` of a morphism of quantum metric spaces. -/
theorem map_lipNorm_le (φ : QuantumMetricHom A B) (a : A) :
    QuantumMetricSpace.lipNorm (φ a) ≤ QuantumMetricSpace.lipNorm a :=
  φ.map_lipNorm_le' a

variable (A) in
/-- Identity morphism on a quantum metric space `A`. -/
def id : QuantumMetricHom A A where
  toOrderUnitHom := OrderUnitHom.id A
  map_lipNorm_le' _ := by exact le_rfl

/-- Evaluation of `QuantumMetricHom.id`. -/
@[simp, grind =]
lemma id_apply (a : A) : QuantumMetricHom.id A a = a := by
  rfl

/-- Composition of morphisms of quantum metric spaces. -/
def comp (ψ : QuantumMetricHom B C) (φ : QuantumMetricHom A B) : QuantumMetricHom A C where
  toOrderUnitHom := ψ.toOrderUnitHom.comp φ.toOrderUnitHom
  map_lipNorm_le' a := by exact (ψ.map_lipNorm_le (φ a)).trans (φ.map_lipNorm_le a)

/-- Evaluation of `QuantumMetricHom.comp`. -/
@[simp, grind =]
lemma comp_apply (ψ : QuantumMetricHom B C) (φ : QuantumMetricHom A B) (a : A) :
    (ψ.comp φ) a = ψ (φ a) := by
  rfl

/-- Associativity of composition for `QuantumMetricHom`. -/
theorem comp_assoc (χ : QuantumMetricHom C D) (ψ : QuantumMetricHom B C)
    (φ : QuantumMetricHom A B) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  rfl

/-- Right identity law for `QuantumMetricHom.comp`. -/
@[simp]
lemma comp_id (φ : QuantumMetricHom A B) : φ.comp (QuantumMetricHom.id A) = φ := by
  rfl

/-- Left identity law for `QuantumMetricHom.comp`. -/
@[simp]
lemma id_comp (φ : QuantumMetricHom A B) : (QuantumMetricHom.id B).comp φ = φ := by
  rfl

/-- Contravariant functorial map `S(B, L_B) → S(A, L_A)` on metric state spaces induced by a
quantum metric morphism `φ : QuantumMetricHom A B`. -/
def stateSpaceMap (φ : QuantumMetricHom A B) (σ : StateSpace B) : StateSpace A :=
  ⟨φ.toOrderUnitHom.pullbackState σ.toState⟩

/-- Definitional unfolding of `QuantumMetricHom.stateSpaceMap`. -/
lemma stateSpaceMap_def (φ : QuantumMetricHom A B) (σ : StateSpace B) :
    φ.stateSpaceMap σ = ⟨φ.toOrderUnitHom.pullbackState σ.toState⟩ := by
  rfl

/-- Pointwise evaluation of `φ.stateSpaceMap σ`. -/
@[simp, grind =]
lemma stateSpaceMap_apply (φ : QuantumMetricHom A B) (σ : StateSpace B) (a : A) :
    φ.stateSpaceMap σ a = σ (φ a) := by
  rfl

/-- Underlying state of `φ.stateSpaceMap σ`. -/
@[simp]
lemma toState_stateSpaceMap (φ : QuantumMetricHom A B) (σ : StateSpace B) :
    (φ.stateSpaceMap σ).toState = φ.toOrderUnitHom.pullbackState σ.toState := by
  rfl

/-- Functoriality of `stateSpaceMap` on identity morphisms. -/
@[simp]
lemma stateSpaceMap_id : (QuantumMetricHom.id A).stateSpaceMap = _root_.id := by
  rfl

/-- Contravariant functoriality of `stateSpaceMap` on compositions. -/
@[simp]
lemma stateSpaceMap_comp (ψ : QuantumMetricHom B C) (φ : QuantumMetricHom A B) :
    (ψ.comp φ).stateSpaceMap = φ.stateSpaceMap ∘ ψ.stateSpaceMap := by
  rfl

/-- Contractivity of `φ.stateSpaceMap` with respect to the Monge–Kantorovich metrics. -/
theorem dist_stateSpaceMap_le (φ : QuantumMetricHom A B) (σ τ : StateSpace B) :
    dist (φ.stateSpaceMap σ) (φ.stateSpaceMap τ) ≤ dist σ τ := by
  refine StateSpace.dist_le_iff.mpr fun a ha ↦ ?_
  rw [stateSpaceMap_apply, stateSpaceMap_apply]
  exact StateSpace.abs_sub_apply_le_dist ((φ.map_lipNorm_le a).trans ha)

/-- The contravariant state-space map `φ.stateSpaceMap` is `1`-Lipschitz. -/
theorem lipschitzWith_stateSpaceMap (φ : QuantumMetricHom A B) :
    LipschitzWith 1 φ.stateSpaceMap :=
  LipschitzWith.mk_one φ.dist_stateSpaceMap_le

/-- The contravariant state-space map `φ.stateSpaceMap` is continuous. -/
theorem continuous_stateSpaceMap (φ : QuantumMetricHom A B) :
    Continuous φ.stateSpaceMap :=
  φ.lipschitzWith_stateSpaceMap.continuous

end Basic

end QuantumMetricHom

/-! ### Gromov–Hausdorff correspondence bound and $C^1$-approximate order isomorphisms -/

section GromovHausdorffBounds

/-- Correspondence upper bound for the Gromov–Hausdorff distance: if `R ⊆ X × Y` is a total
surjective relation between nonempty compact metric spaces `X` and `Y` whose distortion is at most
`2 * ε` (`ε ≥ 0`), then `GromovHausdorff.ghDist X Y ≤ ε`. -/
theorem ghDist_le_of_correspondence {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {R : Set (X × Y)} {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ x : X, ∃ y : Y, (x, y) ∈ R) (hY : ∀ y : Y, ∃ x : X, (x, y) ∈ R)
    (hdis : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * ε) :
    GromovHausdorff.ghDist X Y ≤ ε := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hxy₀⟩ := hX x₀
  let _ : Nonempty R := ⟨⟨(x₀, y₀), hxy₀⟩⟩
  let Φ : R → X := fun p ↦ p.1.1
  let Ψ : R → Y := fun p ↦ p.1.2
  have hη : 0 < ε + δ := add_pos_of_nonneg_of_pos hε hδ
  have hH : ∀ p q : R, |dist (Φ p) (Φ q) - dist (Ψ p) (Ψ q)| ≤ 2 * (ε + δ) :=
    fun p q ↦ (hdis p.1 p.2 q.1 q.2).trans (by linarith)
  let _ : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox Φ Ψ (ε + δ) hη hH
  let inlXY : X → X ⊕ Y := Sum.inl
  let inrXY : Y → X ⊕ Y := Sum.inr
  have hinl : Isometry inlXY := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hinr : Isometry inrXY := Isometry.of_dist_eq fun _ _ ↦ rfl
  refine (GromovHausdorff.ghDist_le_hausdorffDist hinl hinr).trans ?_
  refine Metric.hausdorffDist_le_of_mem_dist hη.le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hxy⟩ := hX x
    refine ⟨inrXY y, mem_range_self y, ?_⟩
    exact (Metric.glueDist_glued_points Φ Ψ (ε + δ) ⟨(x, y), hxy⟩).le
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hxy⟩ := hY y
    refine ⟨inlXY x, mem_range_self x, ?_⟩
    rw [dist_comm]
    exact (Metric.glueDist_glued_points Φ Ψ (ε + δ) ⟨(x, y), hxy⟩).le

/-- Gromov–Hausdorff upper bound from `1`-Lipschitz `ε`-approximate inverses between nonempty
compact metric spaces `X` and `Y`. -/
theorem ghDist_le_of_lipschitzWith_one_approx_inv {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {f : X → Y} {g : Y → X} {ε : ℝ}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (hε : 0 ≤ ε)
    (hgf : ∀ x : X, dist (g (f x)) x ≤ ε) (hfg : ∀ y : Y, dist (f (g y)) y ≤ ε) :
    GromovHausdorff.ghDist X Y ≤ ε := by
  let R : Set (X × Y) := {p : X × Y | p.2 = f p.1} ∪ {p : X × Y | p.1 = g p.2}
  have hf_le : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ dist x₁ x₂ := by
    intro x₁ x₂
    simpa using hf.dist_le_mul x₁ x₂
  have hg_le : ∀ y₁ y₂ : Y, dist (g y₁) (g y₂) ≤ dist y₁ y₂ := by
    intro y₁ y₂
    simpa using hg.dist_le_mul y₁ y₂
  have hR_fx : ∀ p ∈ R, dist (f p.1) p.2 ≤ ε := by
    rintro ⟨x, y⟩ (hy | hx)
    · change y = f x at hy
      simpa [hy] using hε
    · change x = g y at hx
      simpa [hx] using hfg y
  have hR_gy : ∀ p ∈ R, dist p.1 (g p.2) ≤ ε := by
    rintro ⟨x, y⟩ (hy | hx)
    · change y = f x at hy
      simpa [hy, dist_comm] using hgf x
    · change x = g y at hx
      simpa [hx] using hε
  refine ghDist_le_of_correspondence (R := R) hε
    (fun x ↦ ⟨f x, Or.inl rfl⟩) (fun y ↦ ⟨g y, Or.inr rfl⟩) ?_
  intro p hp q hq
  rw [abs_sub_le_iff]
  constructor
  · have htri := dist_triangle4 p.1 (g p.2) (g q.2) q.1
    have h1 := hR_gy p hp
    have h2 := hg_le p.2 q.2
    have h3 : dist (g q.2) q.1 ≤ ε := by rw [dist_comm]; exact hR_gy q hq
    linarith
  · have htri := dist_triangle4 p.2 (f p.1) (f q.1) q.2
    have h1 : dist p.2 (f p.1) ≤ ε := by rw [dist_comm]; exact hR_fx p hp
    have h2 := hf_le p.1 q.1
    have h3 := hR_fx q hq
    linarith

variable {A B : Type*}
  [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [NormedSpace ℝ A]
  [PosSMulMono ℝ A] [OrderUnitSpace A] [QuantumMetricSpace A]
  [NormedAddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [NormedSpace ℝ B]
  [PosSMulMono ℝ B] [OrderUnitSpace B] [QuantumMetricSpace B]

/-- Set of nonnegative $C^1$-approximate order-isomorphism constants `ε ≥ 0` associated to a pair
of quantum metric morphisms `φ_AB : B → A` and `φ_BA : A → B`. Taking `0 ≤ ε` ensures a
well-defined least constant even when both spaces are one-dimensional (`lipNorm = 0`). -/
def approxOrderIsoSet (φ_AB : QuantumMetricHom B A) (φ_BA : QuantumMetricHom A B) : Set ℝ :=
  {ε : ℝ | 0 ≤ ε ∧
    (∀ a : A, ‖φ_AB (φ_BA a) - a‖ ≤ ε * QuantumMetricSpace.lipNorm a) ∧
    (∀ b : B, ‖φ_BA (φ_AB b) - b‖ ≤ ε * QuantumMetricSpace.lipNorm b)}

/-- Definitional unfolding of `approxOrderIsoSet`. -/
lemma approxOrderIsoSet_def (φ_AB : QuantumMetricHom B A) (φ_BA : QuantumMetricHom A B) :
    approxOrderIsoSet φ_AB φ_BA =
      {ε : ℝ | 0 ≤ ε ∧
        (∀ a : A, ‖φ_AB (φ_BA a) - a‖ ≤ ε * QuantumMetricSpace.lipNorm a) ∧
        (∀ b : B, ‖φ_BA (φ_AB b) - b‖ ≤ ε * QuantumMetricSpace.lipNorm b)} := by
  rfl

/-- Membership characterization for `approxOrderIsoSet φ_AB φ_BA`. -/
@[simp, grind =]
lemma mem_approxOrderIsoSet {φ_AB : QuantumMetricHom B A} {φ_BA : QuantumMetricHom A B} {ε : ℝ} :
    ε ∈ approxOrderIsoSet φ_AB φ_BA ↔
      0 ≤ ε ∧
        (∀ a : A, ‖φ_AB (φ_BA a) - a‖ ≤ ε * QuantumMetricSpace.lipNorm a) ∧
        (∀ b : B, ‖φ_BA (φ_AB b) - b‖ ≤ ε * QuantumMetricSpace.lipNorm b) := by
  rfl

/-- Optimal $C^1$-approximate order-isomorphism constant `sInf (approxOrderIsoSet φ_AB φ_BA)` for a
pair of quantum metric morphisms `φ_AB : B → A` and `φ_BA : A → B`. -/
def approxOrderIsoConst (φ_AB : QuantumMetricHom B A) (φ_BA : QuantumMetricHom A B) : ℝ :=
  sInf (approxOrderIsoSet φ_AB φ_BA)

/-- Definitional unfolding of `approxOrderIsoConst`. -/
lemma approxOrderIsoConst_def (φ_AB : QuantumMetricHom B A) (φ_BA : QuantumMetricHom A B) :
    approxOrderIsoConst φ_AB φ_BA = sInf (approxOrderIsoSet φ_AB φ_BA) := by
  rfl

private lemma exists_norm_comp_sub_le_mul_lipNorm [Nontrivial A]
    (ψ : OrderUnitHom A A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, ‖ψ a - a‖ ≤ C * QuantumMetricSpace.lipNorm a := by
  obtain ⟨ν⟩ := (inferInstance : Nonempty (State A))
  obtain ⟨M, hM0, hM⟩ := QuantumMetricSpace.exists_stateEDist_bound (A := A)
  refine ⟨2 * M, by positivity, fun a ↦ ?_⟩
  rcases (apply_nonneg (QuantumMetricSpace.lipNorm (A := A)) a).eq_or_lt with h0 | hpos
  · obtain ⟨r, hr⟩ := (QuantumMetricSpace.lipNorm_eq_zero_iff a).mp h0.symm
    rw [← h0, mul_zero, ← hr, scalarOrderUnitHom_apply, ψ.map_smul_orderUnit, sub_self, norm_zero]
  · let u : A := (QuantumMetricSpace.lipNorm a)⁻¹ • a
    have hu_lip : u ∈ lipClosedUnitBall (QuantumMetricSpace.lipNorm (A := A)) := by
      rw [mem_lipClosedUnitBall, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    let u₀ : A := u - scalarOrderUnitHom A (ν u)
    have hu₀_norm : ‖u₀‖ ≤ M := by
      rw [norm_eq_ciSup_state u₀]
      refine ciSup_le fun σ ↦ ?_
      have hσ : σ u₀ = σ u - ν u := by simp [u₀]
      rw [hσ]
      exact (ENNReal.ofReal_le_ofReal_iff hM0).mp
        ((ofReal_abs_sub_le_stateEDist hu_lip).trans (hM σ ν))
    have hψu : ψ u - u = ψ u₀ - u₀ := by
      simp [u₀, map_sub]
    have hnorm_u : ‖ψ u - u‖ ≤ 2 * M := by
      rw [hψu]
      calc
        ‖ψ u₀ - u₀‖ ≤ ‖ψ u₀‖ + ‖u₀‖ := norm_sub_le _ _
        _ ≤ ‖u₀‖ + ‖u₀‖ := add_le_add (ψ.norm_map_le u₀) le_rfl
        _ ≤ M + M := add_le_add hu₀_norm hu₀_norm
        _ = 2 * M := (two_mul M).symm
    have hscale : ψ u - u = (QuantumMetricSpace.lipNorm a)⁻¹ • (ψ a - a) := by
      simp [u, map_smul, smul_sub]
    rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hnorm_u
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hpos).mp hnorm_u

/-- For any quantum metric morphisms `φ_AB : B → A` and `φ_BA : A → B` between nontrivial quantum
metric spaces, `approxOrderIsoSet φ_AB φ_BA` is nonempty and attains its minimum at
`approxOrderIsoConst φ_AB φ_BA`. -/
theorem isLeast_approxOrderIsoConst [Nontrivial A] [Nontrivial B]
    (φ_AB : QuantumMetricHom B A) (φ_BA : QuantumMetricHom A B) :
    IsLeast (approxOrderIsoSet φ_AB φ_BA) (approxOrderIsoConst φ_AB φ_BA) := by
  obtain ⟨CA, hCA0, hCA⟩ :=
    exists_norm_comp_sub_le_mul_lipNorm (φ_AB.toOrderUnitHom.comp φ_BA.toOrderUnitHom)
  obtain ⟨CB, hCB0, hCB⟩ :=
    exists_norm_comp_sub_le_mul_lipNorm (φ_BA.toOrderUnitHom.comp φ_AB.toOrderUnitHom)
  have hSne : (approxOrderIsoSet φ_AB φ_BA).Nonempty := by
    refine ⟨max CA CB, le_trans hCA0 (le_max_left CA CB), fun a ↦ ?_, fun b ↦ ?_⟩
    · exact (hCA a).trans
        (mul_le_mul_of_nonneg_right (le_max_left CA CB) (apply_nonneg _ a))
    · exact (hCB b).trans
        (mul_le_mul_of_nonneg_right (le_max_right CA CB) (apply_nonneg _ b))
  have hbdd : BddBelow (approxOrderIsoSet φ_AB φ_BA) := ⟨0, fun _ h ↦ h.1⟩
  refine ⟨⟨le_csInf hSne fun _ h ↦ h.1, ?_, ?_⟩, fun _ h ↦ csInf_le hbdd h⟩
  · intro a
    rcases (apply_nonneg (QuantumMetricSpace.lipNorm (A := A)) a).eq_or_lt with h0 | hpos
    · obtain ⟨ε, hε⟩ := hSne
      have h := hε.2.1 a
      rw [← h0, mul_zero] at h ⊢
      exact h
    · rw [← div_le_iff₀ hpos]
      exact le_csInf hSne fun ε hε ↦ (div_le_iff₀ hpos).mpr (hε.2.1 a)
  · intro b
    rcases (apply_nonneg (QuantumMetricSpace.lipNorm (A := B)) b).eq_or_lt with h0 | hpos
    · obtain ⟨ε, hε⟩ := hSne
      have h := hε.2.2 b
      rw [← h0, mul_zero] at h ⊢
      exact h
    · rw [← div_le_iff₀ hpos]
      exact le_csInf hSne fun ε hε ↦ (div_le_iff₀ hpos).mpr (hε.2.2 b)

/-- Any nonnegative constant `ε` satisfying both $C^1$-approximate order-isomorphism bounds bounds
`approxOrderIsoConst φ_AB φ_BA` from above. -/
theorem approxOrderIsoConst_le {φ_AB : QuantumMetricHom B A} {φ_BA : QuantumMetricHom A B} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hA : ∀ a : A, ‖φ_AB (φ_BA a) - a‖ ≤ ε * QuantumMetricSpace.lipNorm a)
    (hB : ∀ b : B, ‖φ_BA (φ_AB b) - b‖ ≤ ε * QuantumMetricSpace.lipNorm b) :
    approxOrderIsoConst φ_AB φ_BA ≤ ε :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hε, hA, hB⟩

/-- **Gromov–Hausdorff state-space bound** (explicit `ε` form): if `φ_AB : B → A` and `φ_BA : A → B`
are morphisms of nontrivial quantum metric spaces satisfying
`‖φ_AB (φ_BA a) - a‖ ≤ ε * lipNorm a` and `‖φ_BA (φ_AB b) - b‖ ≤ ε * lipNorm b` with `0 ≤ ε`, then
`GromovHausdorff.ghDist (StateSpace A) (StateSpace B) ≤ ε`. -/
theorem ghDist_stateSpace_le [Nontrivial A] [Nontrivial B]
    {φ_AB : QuantumMetricHom B A} {φ_BA : QuantumMetricHom A B} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ a : A, ‖φ_AB (φ_BA a) - a‖ ≤ ε * QuantumMetricSpace.lipNorm a)
    (hB : ∀ b : B, ‖φ_BA (φ_AB b) - b‖ ≤ ε * QuantumMetricSpace.lipNorm b) :
    GromovHausdorff.ghDist (StateSpace A) (StateSpace B) ≤ ε := by
  refine ghDist_le_of_lipschitzWith_one_approx_inv
    φ_AB.lipschitzWith_stateSpaceMap φ_BA.lipschitzWith_stateSpaceMap hε ?_ ?_
  · intro σ
    refine StateSpace.dist_le_iff.mpr fun a ha ↦ ?_
    calc
      |φ_BA.stateSpaceMap (φ_AB.stateSpaceMap σ) a - σ a|
        = |σ (φ_AB (φ_BA a) - a)| := by
          rw [QuantumMetricHom.stateSpaceMap_apply, QuantumMetricHom.stateSpaceMap_apply, map_sub]
      _ ≤ ‖φ_AB (φ_BA a) - a‖ := σ.abs_apply_le_norm _
      _ ≤ ε * QuantumMetricSpace.lipNorm a := hA a
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ha hε
      _ = ε := mul_one ε
  · intro τ
    refine StateSpace.dist_le_iff.mpr fun b hb ↦ ?_
    calc
      |φ_AB.stateSpaceMap (φ_BA.stateSpaceMap τ) b - τ b|
        = |τ (φ_BA (φ_AB b) - b)| := by
          rw [QuantumMetricHom.stateSpaceMap_apply, QuantumMetricHom.stateSpaceMap_apply, map_sub]
      _ ≤ ‖φ_BA (φ_AB b) - b‖ := τ.abs_apply_le_norm _
      _ ≤ ε * QuantumMetricSpace.lipNorm b := hB b
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hb hε
      _ = ε := mul_one ε

/-- **Gromov–Hausdorff state-space bound** (optimal constant form): for any morphisms
`φ_AB : B → A` and `φ_BA : A → B` between nontrivial quantum metric spaces,
`GromovHausdorff.ghDist (StateSpace A) (StateSpace B) ≤ approxOrderIsoConst φ_AB φ_BA`. -/
theorem ghDist_stateSpace_le_approxOrderIsoConst [Nontrivial A] [Nontrivial B]
    (φ_AB : QuantumMetricHom B A) (φ_BA : QuantumMetricHom A B) :
    GromovHausdorff.ghDist (StateSpace A) (StateSpace B) ≤ approxOrderIsoConst φ_AB φ_BA := by
  obtain ⟨⟨h0, hA, hB⟩, _⟩ := isLeast_approxOrderIsoConst φ_AB φ_BA
  exact ghDist_stateSpace_le h0 hA hB

variable (A) in
/-- The optimal $C^1$-approximate order-isomorphism constant of `(id A, id A)` is `0`. -/
@[simp]
theorem approxOrderIsoConst_id_id :
    approxOrderIsoConst (QuantumMetricHom.id A) (QuantumMetricHom.id A) = 0 := by
  refine le_antisymm ?_ ?_
  · exact approxOrderIsoConst_le le_rfl (by simp) (by simp)
  · exact le_csInf ⟨0, le_rfl, by simp, by simp⟩ fun _ h ↦ h.1

end GromovHausdorffBounds

end Papers.arxiv_2310_14733

end

end
