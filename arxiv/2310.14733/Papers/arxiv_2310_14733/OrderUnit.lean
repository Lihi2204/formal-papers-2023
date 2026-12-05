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

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Order-Unit Spaces and State Spaces

This module formalizes the order-unit space and state space foundations in Lean with standard
axioms for `arXiv:2310.14733` (Section 2.1 and the weak-* density criterion used in Section 4).

We first study bare ordered real vector spaces equipped with an archimedean order unit
(`IsArchimedeanOrderUnit`) and construct the intrinsic order-unit norm via `archimedeanGauge`,
yielding non-instance `NormedAddCommGroup`, `NormedSpace ℝ`, and `OrderUnitSpace` constructors
(`IsArchimedeanOrderUnit.toNormedAddCommGroup`, `IsArchimedeanOrderUnit.toNormedSpace`,
`IsArchimedeanOrderUnit.toOrderUnitSpace`). We then introduce the diamond-free typeclass
`OrderUnitSpace` compatible with spaces carrying native Mathlib norms (such as `ℝ`, continuous
function spaces, and bounded self-adjoint operators), together with unital monotone linear maps
(`OrderUnitHom`), contractivity, and the unique scalar embedding `ℝ → A` (`scalarOrderUnitHom`).

Finally, we define the state space `State A` endowed with the weak-* topology induced from
`WeakDual ℝ A`, prove weak-* compactness via the Banach–Alaoglu theorem (`State.instCompactSpace`),
establish Hahn–Banach state attainment and Kadison's dual state-norm formula
(`norm_eq_ciSup_state`, `norm_eq_sSup_state`), and prove the Kadison–Ringrose weak-* density
criterion (`dense_of_convex_of_norm_eq_sSup`, `dense_of_convex_of_norm_eq_iSup`) for convex sets
of states that recover the order-unit norm.

## Main declarations

* `Papers.arxiv_2310_14733.IsArchimedeanOrderUnit`: predicate characterizing an archimedean
  order unit `e` in an ordered real module (`0 ≤ e`, scalar domination, and archimedean property).
* `Papers.arxiv_2310_14733.neg_one_satisfies_unconstrained_order_unit_axioms`,
  `Papers.arxiv_2310_14733.not_exists_monotone_linear_map_one_eq_neg_one`,
  `Papers.arxiv_2310_14733.orderUnitIntervalSet_neg_one_eq_empty`: source-discrepancy
  counterexample on `(ℝ, -1)` when nonnegativity of the unit is omitted.
* `Papers.arxiv_2310_14733.archimedeanGauge`,
  `Papers.arxiv_2310_14733.bddBelow_orderUnitIntervalSet`,
  `Papers.arxiv_2310_14733.IsArchimedeanOrderUnit.toNormedAddCommGroup`,
  `Papers.arxiv_2310_14733.IsArchimedeanOrderUnit.toNormedSpace`,
  `Papers.arxiv_2310_14733.IsArchimedeanOrderUnit.toOrderUnitSpace`: intrinsic order-unit norm
  construction from bare archimedean order-unit data.
* `Papers.arxiv_2310_14733.OrderUnitSpace`: diamond-free typeclass for normed ordered real
  vector spaces carrying a distinguished archimedean order unit generating the norm.
* `Papers.arxiv_2310_14733.OrderUnitHom`, `Papers.arxiv_2310_14733.scalarOrderUnitHom`:
  order-unit morphisms, their contractivity (`OrderUnitHom.norm_map_le`), and the unique scalar
  embedding `ℝ → A` (`unique_orderUnitHom_real`, `injective_scalarOrderUnitHom`).
* `Papers.arxiv_2310_14733.State`: states `A → ℝ` equipped with the induced weak-* topology,
  Banach–Alaoglu compactness (`State.instCompactSpace`), contravariant pullback
  (`OrderUnitHom.pullbackState`), Hahn–Banach state existence (`instNonemptyState`), Kadison's
  state-norm formula (`norm_eq_ciSup_state`, `norm_eq_sSup_state`), and the Kadison–Ringrose
  weak-* density theorem (`dense_of_convex_of_norm_eq_sSup`, `dense_of_convex_of_norm_eq_iSup`).

## Source correspondence

* Section 2.1, Definition 1 (order-unit spaces and morphisms): `IsArchimedeanOrderUnit`,
  `OrderUnitSpace`, `OrderUnitHom`.
* Section 2.1, scalar embedding, order-unit norm, and contractivity (lines 91–98):
  `instOrderUnitSpaceReal`, `scalarOrderUnitHom`, `unique_orderUnitHom_real`,
  `injective_scalarOrderUnitHom`, `archimedeanGauge`, `OrderUnitHom.norm_map_le`.
* Section 2.1, Definition 2 and weak-* compactness (lines 101–105): `State`,
  `State.instTopologicalSpace`, `State.instCompactSpace`.
* Section 4, Proposition `\label{density}` weak-* density step (lines 338–339, citing
  Kadison–Ringrose [KR83, Theorem 4.3.9]): `dense_of_convex_of_norm_eq_sSup`,
  `dense_of_convex_of_norm_eq_iSup`.

## Formalization Notes

* Section 2.1, Definition 1 (`arXiv:2310.14733`): condition (1) is written with an unconstrained
  real scalar `r ∈ ℝ` ("for each `a ∈ A` there is an `r ∈ ℝ` such that `a ≤ r e`") rather than
  `r ∈ ℝ₊` (or `0 ≤ e`) as in Alfsen [Alf71, Chapter II, §1]. Without `0 ≤ e` (equivalently
  `0 < r` in condition (1)), the pair `(A, e) = (ℝ, -1)` satisfies conditions (1) and (2)
  (`neg_one_satisfies_unconstrained_order_unit_axioms`), whereas no monotone linear map `ℝ → ℝ`
  sends `1` to `-1` (`not_exists_monotone_linear_map_one_eq_neg_one`) and the order-unit norm
  interval set `{t > 0 : -t e ≤ a ≤ t e}` is empty for every `a ∈ ℝ`
  (`orderUnitIntervalSet_neg_one_eq_empty`). Including `0 ≤ e` in `IsArchimedeanOrderUnit` and
  `OrderUnitSpace` (proved equivalent to `0 < r` in condition (1) in
  `isArchimedeanOrderUnit_iff_exists_pos`) aligns Definition 1 with [Alf71] and all subsequent
  statements in Section 2.1. In addition, injectivity of the canonical morphism `ℝ → A` requires
  the standard standing hypothesis `[Nontrivial A]` (`injective_scalarOrderUnitHom`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2310_14733

/-! ### Archimedean order units and the intrinsic order-unit norm -/

section ArchimedeanOrderUnitDefs

variable {A : Type*} [AddCommGroup A] [PartialOrder A] [Module ℝ A]

/-- An element `e` of an ordered real module `A` is an archimedean order unit if `0 ≤ e`, every
element of `A` is bounded above by a real multiple of `e`, and `a ≤ r • e` for all `r > 0` implies
`a ≤ 0`. -/
def IsArchimedeanOrderUnit (e : A) : Prop :=
  0 ≤ e ∧ (∀ a : A, ∃ r : ℝ, a ≤ r • e) ∧ (∀ a : A, (∀ r : ℝ, 0 < r → a ≤ r • e) → a ≤ 0)

/-- Definitional unfolding of `IsArchimedeanOrderUnit`. -/
lemma isArchimedeanOrderUnit_def (e : A) :
    IsArchimedeanOrderUnit e ↔
      0 ≤ e ∧ (∀ a : A, ∃ r : ℝ, a ≤ r • e) ∧
        (∀ a : A, (∀ r : ℝ, 0 < r → a ≤ r • e) → a ≤ 0) := by
  rfl

/-- Characterization of `IsArchimedeanOrderUnit e` by nonnegativity, scalar domination, and the
archimedean property. -/
@[simp, grind =]
lemma isArchimedeanOrderUnit_iff {e : A} :
    IsArchimedeanOrderUnit e ↔
      0 ≤ e ∧ (∀ a : A, ∃ r : ℝ, a ≤ r • e) ∧
        (∀ a : A, (∀ r : ℝ, 0 < r → a ≤ r • e) → a ≤ 0) := by
  rfl

/-- An archimedean order unit is nonnegative. -/
theorem IsArchimedeanOrderUnit.nonneg {e : A} (he : IsArchimedeanOrderUnit e) : 0 ≤ e :=
  he.1

/-- Every element is bounded above by some real multiple of an archimedean order unit. -/
theorem IsArchimedeanOrderUnit.exists_le_smul {e : A} (he : IsArchimedeanOrderUnit e) (a : A) :
    ∃ r : ℝ, a ≤ r • e :=
  he.2.1 a

/-- Archimedean property of an archimedean order unit `e`: if `a ≤ r • e` for all `r > 0`, then
`a ≤ 0`. -/
theorem IsArchimedeanOrderUnit.archimedean {e : A} (he : IsArchimedeanOrderUnit e) {a : A}
    (ha : ∀ r : ℝ, 0 < r → a ≤ r • e) : a ≤ 0 :=
  he.2.2 a ha

/-- Intrinsic order-unit gauge `inf {t > 0 : -t • e ≤ a ≤ t • e}` attached to `e : A`. -/
def archimedeanGauge (e a : A) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ -t • e ≤ a ∧ a ≤ t • e}

/-- Definitional unfolding of `archimedeanGauge`. -/
lemma archimedeanGauge_def (e a : A) :
    archimedeanGauge e a = sInf {t : ℝ | 0 < t ∧ -t • e ≤ a ∧ a ≤ t • e} := by
  rfl

/-- The positive symmetric interval set `{t > 0 : -t • e ≤ a ≤ t • e}` is bounded below by `0`. -/
theorem bddBelow_orderUnitIntervalSet (e a : A) :
    BddBelow {t : ℝ | 0 < t ∧ -t • e ≤ a ∧ a ≤ t • e} :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- Upper bound on `archimedeanGauge e a` from any positive symmetric scalar bound `t > 0`. -/
theorem archimedeanGauge_le_of_pos {e : A} {a : A} {t : ℝ} (ht : 0 < t)
    (hlo : -t • e ≤ a) (hhi : a ≤ t • e) : archimedeanGauge e a ≤ t :=
  csInf_le (bddBelow_orderUnitIntervalSet e a) ⟨ht, hlo, hhi⟩

end ArchimedeanOrderUnitDefs

section SourceDiscrepancyCounterexample

/-- On `(ℝ, -1)`, every real number `a` satisfies `a ≤ r • (-1)` for some `r ∈ ℝ` and the
archimedean implication `(∀ r > 0, a ≤ r • (-1)) → a ≤ 0` holds, showing that omitting `0 ≤ e`
(or `0 < r`) admits `(ℝ, -1)`. -/
theorem neg_one_satisfies_unconstrained_order_unit_axioms :
    (∀ a : ℝ, ∃ r : ℝ, a ≤ r • (-1 : ℝ)) ∧
      (∀ a : ℝ, (∀ r : ℝ, 0 < r → a ≤ r • (-1 : ℝ)) → a ≤ 0) := by
  refine ⟨fun a ↦ ⟨-a, by simp⟩, fun a ha ↦ ?_⟩
  by_contra! hpos
  have hle : a ≤ -a := by simpa using ha a hpos
  linarith

/-- There is no monotone `ℝ`-linear map `φ : ℝ →ₗ[ℝ] ℝ` sending `1` to `-1`. -/
theorem not_exists_monotone_linear_map_one_eq_neg_one :
    ¬ ∃ φ : ℝ →ₗ[ℝ] ℝ, Monotone φ ∧ φ 1 = -1 := by
  rintro ⟨φ, hmono, h1⟩
  have h01 : φ 0 ≤ φ 1 := hmono zero_le_one
  rw [map_zero, h1] at h01
  linarith

/-- For the unit `-1 : ℝ`, the positive symmetric interval set
`{t : ℝ | 0 < t ∧ -t • (-1) ≤ a ∧ a ≤ t • (-1)}` is empty for every `a : ℝ`. -/
theorem orderUnitIntervalSet_neg_one_eq_empty (a : ℝ) :
    {t : ℝ | 0 < t ∧ -t • (-1 : ℝ) ≤ a ∧ a ≤ t • (-1 : ℝ)} = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
  rcases ht with ⟨htpos, hlo, hhi⟩
  simp only [smul_eq_mul, mul_neg, mul_one, neg_neg] at hlo hhi
  linarith

end SourceDiscrepancyCounterexample

section ArchimedeanGaugeProperties

variable {A : Type*} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  [Module ℝ A] [PosSMulMono ℝ A]

/-- Equivalence between requiring `0 ≤ e` alongside unconstrained scalar domination `∃ r : ℝ` and
requiring strictly positive scalar domination `∃ r > 0` in the order-unit condition. -/
theorem isArchimedeanOrderUnit_iff_exists_pos {e : A} :
    IsArchimedeanOrderUnit e ↔
      (∀ a : A, ∃ r : ℝ, 0 < r ∧ a ≤ r • e) ∧
        (∀ a : A, (∀ r : ℝ, 0 < r → a ≤ r • e) → a ≤ 0) := by
  constructor
  · intro he
    refine ⟨fun a ↦ ?_, fun a ha ↦ he.archimedean ha⟩
    obtain ⟨r, hr⟩ := he.exists_le_smul a
    refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1),
      hr.trans (smul_le_smul_of_nonneg_right (le_max_left r 1) he.nonneg)⟩
  · rintro ⟨hex, harch⟩
    refine ⟨?_, fun a ↦ let ⟨r, _, hr⟩ := hex a; ⟨r, hr⟩, harch⟩
    obtain ⟨r, hrpos, hre⟩ := hex (-e)
    have hsum : 0 ≤ (r + 1) • e := calc
      (0 : A) = -e + e := (neg_add_cancel e).symm
      _ ≤ r • e + e := by gcongr
      _ = (r + 1) • e := by rw [add_smul, one_smul]
    have hr1 : 0 < r + 1 := by linarith
    simpa [smul_smul, inv_mul_cancel₀ hr1.ne'] using
      smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr hr1.le)

/-- Every element is bounded symmetrically between `-t • e` and `t • e` for some `t > 0` when `e`
is an archimedean order unit. -/
theorem IsArchimedeanOrderUnit.exists_pos_abs_le {e : A} (he : IsArchimedeanOrderUnit e) (a : A) :
    ∃ t : ℝ, 0 < t ∧ -t • e ≤ a ∧ a ≤ t • e := by
  have hex := (isArchimedeanOrderUnit_iff_exists_pos.mp he).1
  obtain ⟨t₁, ht₁, ha₁⟩ := hex a
  obtain ⟨t₂, ht₂, ha₂⟩ := hex (-a)
  refine ⟨max t₁ t₂, lt_of_lt_of_le ht₁ (le_max_left t₁ t₂), ?_,
    ha₁.trans (smul_le_smul_of_nonneg_right (le_max_left t₁ t₂) he.nonneg)⟩
  have hneg : -a ≤ max t₁ t₂ • e :=
    ha₂.trans (smul_le_smul_of_nonneg_right (le_max_right t₁ t₂) he.nonneg)
  simpa [neg_smul] using neg_le.mp hneg

/-- For an archimedean order unit `e`, the interval set `{t > 0 : -t • e ≤ a ≤ t • e}` is nonempty
for every `a : A`. -/
theorem IsArchimedeanOrderUnit.orderUnitIntervalSet_nonempty {e : A}
    (he : IsArchimedeanOrderUnit e) (a : A) :
    {t : ℝ | 0 < t ∧ -t • e ≤ a ∧ a ≤ t • e}.Nonempty :=
  he.exists_pos_abs_le a

omit [PosSMulMono ℝ A] in
/-- Symmetry of `archimedeanGauge` under negation. -/
@[simp]
theorem archimedeanGauge_neg (e a : A) : archimedeanGauge e (-a) = archimedeanGauge e a := by
  rw [archimedeanGauge_def, archimedeanGauge_def]
  refine congrArg sInf (Set.ext fun t ↦ ?_)
  simp only [Set.mem_ofPred_eq, neg_smul, neg_le_neg_iff, neg_le]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩

/-- Nonnegativity of `archimedeanGauge e a` for an archimedean order unit `e`. -/
theorem archimedeanGauge_nonneg {e : A} (he : IsArchimedeanOrderUnit e) (a : A) :
    0 ≤ archimedeanGauge e a :=
  le_csInf (he.orderUnitIntervalSet_nonempty a) fun _ ht ↦ ht.1.le

/-- Closed upper interval bound `a ≤ archimedeanGauge e a • e` deduced from the archimedean
property of `e`. -/
theorem le_smul_archimedeanGauge {e : A} (he : IsArchimedeanOrderUnit e) (a : A) :
    a ≤ archimedeanGauge e a • e := by
  suffices h : a - archimedeanGauge e a • e ≤ 0 from sub_nonpos.mp h
  refine he.archimedean fun r hr ↦ ?_
  obtain ⟨t, ht, hlt⟩ := Real.lt_sInf_add_pos (he.orderUnitIntervalSet_nonempty a) hr
  rw [← archimedeanGauge_def] at hlt
  have hle : a ≤ (archimedeanGauge e a + r) • e :=
    ht.2.2.trans (smul_le_smul_of_nonneg_right hlt.le he.nonneg)
  rw [add_smul] at hle
  exact sub_le_iff_le_add'.mpr hle

/-- Closed lower interval bound `-archimedeanGauge e a • e ≤ a` deduced from the archimedean
property of `e`. -/
theorem neg_smul_archimedeanGauge_le {e : A} (he : IsArchimedeanOrderUnit e) (a : A) :
    -archimedeanGauge e a • e ≤ a := by
  have h := le_smul_archimedeanGauge he (-a)
  rw [archimedeanGauge_neg] at h
  simpa [neg_smul] using neg_le.mp h

/-- For `t ≥ 0`, `archimedeanGauge e a ≤ t` holds if and only if `-t • e ≤ a` and `a ≤ t • e`. -/
theorem archimedeanGauge_le_iff {e : A} (he : IsArchimedeanOrderUnit e) {a : A} {t : ℝ}
    (ht : 0 ≤ t) : archimedeanGauge e a ≤ t ↔ -t • e ≤ a ∧ a ≤ t • e := by
  constructor
  · intro hle
    have hhi : a ≤ t • e :=
      (le_smul_archimedeanGauge he a).trans (smul_le_smul_of_nonneg_right hle he.nonneg)
    have hlo : -t • e ≤ a := by
      have hneg : -(t • e) ≤ -(archimedeanGauge e a • e) :=
        neg_le_neg (smul_le_smul_of_nonneg_right hle he.nonneg)
      rw [← neg_smul, ← neg_smul] at hneg
      exact hneg.trans (neg_smul_archimedeanGauge_le he a)
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have htε : 0 < t + ε := by linarith
    have htle : t ≤ t + ε := by linarith
    have hhi' : a ≤ (t + ε) • e := hhi.trans (smul_le_smul_of_nonneg_right htle he.nonneg)
    have hlo' : -(t + ε) • e ≤ a := by
      have hneg : -((t + ε) • e) ≤ -(t • e) :=
        neg_le_neg (smul_le_smul_of_nonneg_right htle he.nonneg)
      rw [← neg_smul, ← neg_smul] at hneg
      exact hneg.trans hlo
    exact archimedeanGauge_le_of_pos htε hlo' hhi'

/-- Definite-positivity of `archimedeanGauge e`: the gauge vanishes at `a` if and only if `a = 0`.
-/
theorem archimedeanGauge_eq_zero_iff {e : A} (he : IsArchimedeanOrderUnit e) {a : A} :
    archimedeanGauge e a = 0 ↔ a = 0 := by
  have hle : archimedeanGauge e a = 0 ↔ archimedeanGauge e a ≤ 0 :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (archimedeanGauge_nonneg he a)⟩
  rw [hle, archimedeanGauge_le_iff he le_rfl]
  simp only [neg_zero, zero_smul]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl⟩⟩

/-- The archimedean gauge vanishes at `0`. -/
theorem archimedeanGauge_zero {e : A} (he : IsArchimedeanOrderUnit e) :
    archimedeanGauge e 0 = 0 :=
  (archimedeanGauge_eq_zero_iff he).mpr rfl

/-- Triangle inequality for `archimedeanGauge e`. -/
theorem archimedeanGauge_add_le {e : A} (he : IsArchimedeanOrderUnit e) (a b : A) :
    archimedeanGauge e (a + b) ≤ archimedeanGauge e a + archimedeanGauge e b := by
  have hnonneg : 0 ≤ archimedeanGauge e a + archimedeanGauge e b :=
    add_nonneg (archimedeanGauge_nonneg he a) (archimedeanGauge_nonneg he b)
  rw [archimedeanGauge_le_iff he hnonneg]
  constructor
  · calc
      -(archimedeanGauge e a + archimedeanGauge e b) • e
        = -archimedeanGauge e a • e + -archimedeanGauge e b • e := by
          rw [neg_add, add_smul]
      _ ≤ a + b :=
          add_le_add (neg_smul_archimedeanGauge_le he a) (neg_smul_archimedeanGauge_le he b)
  · calc
      a + b ≤ archimedeanGauge e a • e + archimedeanGauge e b • e :=
        add_le_add (le_smul_archimedeanGauge he a) (le_smul_archimedeanGauge he b)
      _ = (archimedeanGauge e a + archimedeanGauge e b) • e := (add_smul _ _ _).symm

/-- Absolute homogeneity of `archimedeanGauge e` with respect to real scalar multiplication. -/
theorem archimedeanGauge_smul {e : A} (he : IsArchimedeanOrderUnit e) (c : ℝ) (a : A) :
    archimedeanGauge e (c • a) = |c| * archimedeanGauge e a := by
  have hpos : ∀ {d : ℝ}, 0 < d → ∀ x : A, archimedeanGauge e (d • x) ≤ d * archimedeanGauge e x :=
    fun {d} hd x ↦ by
      rw [archimedeanGauge_le_iff he (mul_nonneg hd.le (archimedeanGauge_nonneg he x))]
      constructor
      · have h := smul_le_smul_of_nonneg_left (neg_smul_archimedeanGauge_le he x) hd.le
        rwa [smul_smul, mul_neg] at h
      · have h := smul_le_smul_of_nonneg_left (le_smul_archimedeanGauge he x) hd.le
        rwa [smul_smul] at h
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hcpos : 0 < -c := neg_pos.mpr hc
    have h1 : archimedeanGauge e ((-c) • a) ≤ (-c) * archimedeanGauge e a := hpos hcpos a
    have h2 : (-c) * archimedeanGauge e a ≤ archimedeanGauge e ((-c) • a) := by
      have hinv := hpos (inv_pos.mpr hcpos) ((-c) • a)
      rw [inv_smul_smul₀ hcpos.ne'] at hinv
      exact (le_inv_mul_iff₀ hcpos).mp hinv
    calc
      archimedeanGauge e (c • a) = archimedeanGauge e (-((-c) • a)) := by rw [neg_smul, neg_neg]
      _ = archimedeanGauge e ((-c) • a) := archimedeanGauge_neg e _
      _ = (-c) * archimedeanGauge e a := le_antisymm h1 h2
      _ = |c| * archimedeanGauge e a := by rw [abs_of_neg hc]
  · simp [archimedeanGauge_zero he]
  · have h1 : archimedeanGauge e (c • a) ≤ c * archimedeanGauge e a := hpos hc a
    have h2 : c * archimedeanGauge e a ≤ archimedeanGauge e (c • a) := by
      have hinv := hpos (inv_pos.mpr hc) (c • a)
      rw [inv_smul_smul₀ hc.ne'] at hinv
      exact (le_inv_mul_iff₀ hc).mp hinv
    rw [abs_of_pos hc]
    exact le_antisymm h1 h2

/-- In a nontrivial ordered real module, an archimedean order unit is nonzero. -/
theorem IsArchimedeanOrderUnit.ne_zero [Nontrivial A] {e : A}
    (he : IsArchimedeanOrderUnit e) : e ≠ 0 := by
  intro he0
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  obtain ⟨t, _, hlo, hhi⟩ := he.exists_pos_abs_le x
  rw [he0, smul_zero] at hlo hhi
  exact hx (le_antisymm hhi hlo)

/-- In a nontrivial ordered real module, `archimedeanGauge e e = 1`. -/
theorem archimedeanGauge_self [Nontrivial A] {e : A} (he : IsArchimedeanOrderUnit e) :
    archimedeanGauge e e = 1 := by
  have hle : archimedeanGauge e e ≤ 1 := by
    rw [archimedeanGauge_le_iff he zero_le_one]
    refine ⟨?_, by simp⟩
    calc
      (-1 : ℝ) • e = -e := neg_one_smul ℝ e
      _ ≤ 0 := neg_nonpos.mpr he.nonneg
      _ ≤ e := he.nonneg
  refine le_antisymm hle ?_
  by_contra! hlt
  have hpos : 0 < 1 - archimedeanGauge e e := sub_pos.mpr hlt
  have hsub : (1 - archimedeanGauge e e) • e ≤ 0 := by
    rw [sub_smul, one_smul]
    exact sub_nonpos.mpr (le_smul_archimedeanGauge he e)
  have he_nonpos : e ≤ 0 := by
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using
      smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr hpos.le)
  exact he.ne_zero (le_antisymm he_nonpos he.nonneg)

/-- Construct a `NormedAddCommGroup` structure on a bare ordered real module `A` from an
archimedean order unit `e`, with norm `archimedeanGauge e`. Provided as a definition rather than
a global instance to avoid norm diamonds on spaces carrying native norms. -/
@[instance_reducible]
def IsArchimedeanOrderUnit.toNormedAddCommGroup {e : A}
    (he : IsArchimedeanOrderUnit e) : NormedAddCommGroup A :=
  let : Norm A := ⟨archimedeanGauge e⟩
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := by intro x; exact archimedeanGauge_nonneg he x
      norm_smul := by
        intro c x
        change archimedeanGauge e (c • x) = ‖c‖ * archimedeanGauge e x
        rw [Real.norm_eq_abs, archimedeanGauge_smul he]
      norm_triangle := by intro x y; exact archimedeanGauge_add_le he x y
      norm_eq_zero_iff := by intro x; exact archimedeanGauge_eq_zero_iff he }

/-- The norm induced by `IsArchimedeanOrderUnit.toNormedAddCommGroup` is `archimedeanGauge e`. -/
theorem IsArchimedeanOrderUnit.norm_toNormedAddCommGroup {e : A}
    (he : IsArchimedeanOrderUnit e) (a : A) :
    @Norm.norm A he.toNormedAddCommGroup.toNorm a = archimedeanGauge e a := by
  rfl

/-- Construct the `NormedSpace ℝ A` structure associated to
`IsArchimedeanOrderUnit.toNormedAddCommGroup`. -/
@[instance_reducible]
def IsArchimedeanOrderUnit.toNormedSpace {e : A}
    (he : IsArchimedeanOrderUnit e) :
    @NormedSpace ℝ A _ he.toNormedAddCommGroup.toSeminormedAddCommGroup :=
  let := he.toNormedAddCommGroup
  { toModule := inferInstance
    norm_smul_le := by
      intro c x
      change archimedeanGauge e (c • x) ≤ ‖c‖ * archimedeanGauge e x
      rw [archimedeanGauge_smul he, Real.norm_eq_abs] }

end ArchimedeanGaugeProperties

/-! ### The `OrderUnitSpace` typeclass and order-unit morphisms -/

/-- An order-unit space is a normed ordered real vector space equipped with a distinguished
nonnegative archimedean order unit `orderUnit` whose symmetric interval gauge coincides with the
ambient norm. Formulating this on top of an ambient `NormedAddCommGroup` and `NormedSpace ℝ` avoids
typeclass diamonds on `ℝ`, continuous function spaces, and self-adjoint operator spaces. -/
class OrderUnitSpace (A : Type*) [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [NormedSpace ℝ A] [PosSMulMono ℝ A] where
  /-- The distinguished archimedean order unit of `A`. -/
  orderUnit : A
  /-- Nonnegativity of the distinguished order unit. -/
  orderUnit_nonneg : 0 ≤ orderUnit
  /-- Every element of `A` is bounded above by a real multiple of `orderUnit`. -/
  exists_le_smul : ∀ a : A, ∃ r : ℝ, a ≤ r • orderUnit
  /-- Archimedean property of `orderUnit`. -/
  archimedean : ∀ a : A, (∀ r : ℝ, 0 < r → a ≤ r • orderUnit) → a ≤ 0
  /-- Compatibility of the ambient norm on `A` with the symmetric order-unit gauge. -/
  norm_eq_sInf : ∀ a : A, ‖a‖ = sInf {t : ℝ | 0 < t ∧ -t • orderUnit ≤ a ∧ a ≤ t • orderUnit}

/-- Construct an `OrderUnitSpace` structure on a bare ordered real module equipped with an
archimedean order unit `e`, using `he.toNormedAddCommGroup` and `he.toNormedSpace`. -/
@[instance_reducible]
def IsArchimedeanOrderUnit.toOrderUnitSpace {A : Type*} [AddCommGroup A]
    [PartialOrder A] [IsOrderedAddMonoid A] [Module ℝ A] [PosSMulMono ℝ A] {e : A}
    (he : IsArchimedeanOrderUnit e) :
    @OrderUnitSpace A he.toNormedAddCommGroup _ _ he.toNormedSpace _ :=
  let := he.toNormedAddCommGroup
  let := he.toNormedSpace
  { orderUnit := e
    orderUnit_nonneg := by exact he.nonneg
    exists_le_smul := by exact he.exists_le_smul
    archimedean := by intro a ha; exact he.archimedean ha
    norm_eq_sInf := by intro a; rfl }

section OrderUnitSpaceLemmas

variable {A : Type*} [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A]

/-- The distinguished `orderUnit` of an `OrderUnitSpace` satisfies `IsArchimedeanOrderUnit`. -/
theorem isArchimedeanOrderUnit_orderUnit :
    IsArchimedeanOrderUnit (OrderUnitSpace.orderUnit : A) :=
  ⟨OrderUnitSpace.orderUnit_nonneg, OrderUnitSpace.exists_le_smul, OrderUnitSpace.archimedean⟩

/-- The norm on an `OrderUnitSpace` agrees with `archimedeanGauge OrderUnitSpace.orderUnit`. -/
theorem norm_eq_archimedeanGauge (a : A) :
    ‖a‖ = archimedeanGauge OrderUnitSpace.orderUnit a :=
  OrderUnitSpace.norm_eq_sInf a

/-- Every element `a` of an `OrderUnitSpace` satisfies `-‖a‖ • orderUnit ≤ a`. -/
theorem neg_norm_smul_orderUnit_le (a : A) :
    -‖a‖ • (OrderUnitSpace.orderUnit : A) ≤ a := by
  rw [norm_eq_archimedeanGauge]
  exact neg_smul_archimedeanGauge_le isArchimedeanOrderUnit_orderUnit a

/-- Every element `a` of an `OrderUnitSpace` satisfies `a ≤ ‖a‖ • orderUnit`. -/
theorem le_norm_smul_orderUnit (a : A) :
    a ≤ ‖a‖ • (OrderUnitSpace.orderUnit : A) := by
  rw [norm_eq_archimedeanGauge]
  exact le_smul_archimedeanGauge isArchimedeanOrderUnit_orderUnit a

/-- Characterization of closed norm balls in an `OrderUnitSpace` via order intervals: for `0 ≤ t`,
`‖a‖ ≤ t` holds if and only if `-t • orderUnit ≤ a` and `a ≤ t • orderUnit`. -/
theorem norm_le_iff {a : A} {t : ℝ} (ht : 0 ≤ t) :
    ‖a‖ ≤ t ↔ -t • OrderUnitSpace.orderUnit ≤ a ∧ a ≤ t • OrderUnitSpace.orderUnit := by
  rw [norm_eq_archimedeanGauge]
  exact archimedeanGauge_le_iff isArchimedeanOrderUnit_orderUnit ht

/-- In a nontrivial `OrderUnitSpace`, the order unit is nonzero. -/
theorem orderUnit_ne_zero [Nontrivial A] : (OrderUnitSpace.orderUnit : A) ≠ 0 :=
  isArchimedeanOrderUnit_orderUnit.ne_zero

/-- In a nontrivial `OrderUnitSpace`, the order unit is strictly positive. -/
theorem orderUnit_pos [Nontrivial A] : (0 : A) < OrderUnitSpace.orderUnit :=
  lt_of_le_of_ne OrderUnitSpace.orderUnit_nonneg orderUnit_ne_zero.symm

/-- In a nontrivial `OrderUnitSpace`, the order unit has norm `1`. -/
@[simp]
theorem norm_orderUnit [Nontrivial A] : ‖(OrderUnitSpace.orderUnit : A)‖ = 1 := by
  rw [norm_eq_archimedeanGauge]
  exact archimedeanGauge_self isArchimedeanOrderUnit_orderUnit

/-- Order-embedding property of `r ↦ r • orderUnit` in a nontrivial `OrderUnitSpace`. -/
@[simp]
theorem smul_orderUnit_le_smul_orderUnit_iff [Nontrivial A] {r s : ℝ} :
    r • (OrderUnitSpace.orderUnit : A) ≤ s • OrderUnitSpace.orderUnit ↔ r ≤ s := by
  refine ⟨fun h ↦ ?_, fun hrs ↦ smul_le_smul_of_nonneg_right hrs OrderUnitSpace.orderUnit_nonneg⟩
  by_contra! hlt
  have hpos : 0 < r - s := sub_pos.mpr hlt
  have hsub : (r - s) • (OrderUnitSpace.orderUnit : A) ≤ 0 := by
    rw [sub_smul]
    exact sub_nonpos.mpr h
  have hle : (OrderUnitSpace.orderUnit : A) ≤ 0 := by
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using
      smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr hpos.le)
  exact orderUnit_ne_zero (le_antisymm hle OrderUnitSpace.orderUnit_nonneg)

/-- Norm of a scalar multiple of the order unit in a nontrivial `OrderUnitSpace`. -/
@[simp]
theorem norm_smul_orderUnit [Nontrivial A] (r : ℝ) :
    ‖r • (OrderUnitSpace.orderUnit : A)‖ = |r| := by
  rw [norm_smul, norm_orderUnit, mul_one, Real.norm_eq_abs]

end OrderUnitSpaceLemmas

/-- Natural `OrderUnitSpace` structure on `ℝ` with `orderUnit = 1`. -/
instance instOrderUnitSpaceReal : OrderUnitSpace ℝ where
  orderUnit := 1
  orderUnit_nonneg := by exact zero_le_one
  exists_le_smul a := ⟨a, by simp⟩
  archimedean a ha := by exact le_of_forall_pos_le_add fun r hr ↦ by simpa using ha r hr
  norm_eq_sInf a := by
    rw [Real.norm_eq_abs]
    have hne : {t : ℝ | 0 < t ∧ -t • (1 : ℝ) ≤ a ∧ a ≤ t • (1 : ℝ)}.Nonempty :=
      ⟨|a| + 1, by positivity,
        by simp only [smul_eq_mul, mul_one]; linarith [neg_abs_le a],
        by simp only [smul_eq_mul, mul_one]; linarith [le_abs_self a]⟩
    refine (IsGLB.csInf_eq ⟨?_, ?_⟩ hne).symm
    · rintro t ⟨_, hlo, hhi⟩
      simp only [smul_eq_mul, mul_one] at hlo hhi
      exact abs_le.mpr ⟨hlo, hhi⟩
    · intro b hb
      refine le_of_forall_pos_le_add fun ε hε ↦ hb ⟨by positivity, ?_, ?_⟩
      · simp only [smul_eq_mul, mul_one]
        linarith [neg_abs_le a]
      · simp only [smul_eq_mul, mul_one]
        linarith [le_abs_self a]

/-- The order unit of `ℝ` is `1`. -/
@[simp]
theorem orderUnit_real : (OrderUnitSpace.orderUnit : ℝ) = 1 := by
  rfl

/-- An order-unit morphism between two order-unit spaces `A` and `B`: an `ℝ`-linear map that sends
`orderUnit` to `orderUnit` and preserves the partial order. -/
structure OrderUnitHom (A B : Type*) [NormedAddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A]
    [NormedAddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [NormedSpace ℝ B]
    [PosSMulMono ℝ B] [OrderUnitSpace B] extends A →ₗ[ℝ] B where
  /-- Preservation of the distinguished order unit. -/
  map_orderUnit' : toLinearMap OrderUnitSpace.orderUnit = OrderUnitSpace.orderUnit
  /-- Order monotonicity of the underlying linear map. -/
  monotone' : Monotone toLinearMap

/-- Underlying `ℝ`-linear map of an `OrderUnitHom`. -/
add_decl_doc OrderUnitHom.toLinearMap

namespace OrderUnitHom

section Basic

variable {A B C D : Type*}
  [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [NormedSpace ℝ A]
  [PosSMulMono ℝ A] [OrderUnitSpace A]
  [NormedAddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [NormedSpace ℝ B]
  [PosSMulMono ℝ B] [OrderUnitSpace B]
  [NormedAddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C] [NormedSpace ℝ C]
  [PosSMulMono ℝ C] [OrderUnitSpace C]
  [NormedAddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D] [NormedSpace ℝ D]
  [PosSMulMono ℝ D] [OrderUnitSpace D]

/-- Function coercion for order-unit morphisms. -/
instance instFunLike : FunLike (OrderUnitHom A B) A B where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

/-- `ℝ`-linear map class instance for order-unit morphisms. -/
instance instLinearMapClass : LinearMapClass (OrderUnitHom A B) ℝ A B where
  map_add φ := by exact map_add φ.toLinearMap
  map_smulₛₗ φ := by exact φ.toLinearMap.map_smul'

/-- Order-homomorphism class instance for order-unit morphisms. -/
instance instOrderHomClass : OrderHomClass (OrderUnitHom A B) A B where
  map_rel φ _ _ hab := by exact φ.monotone' hab

/-- Two order-unit morphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {φ ψ : OrderUnitHom A B} (h : ∀ a, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp]
lemma coe_toLinearMap (φ : OrderUnitHom A B) : (φ.toLinearMap : A → B) = φ := by
  rfl

@[simp]
lemma toLinearMap_apply (φ : OrderUnitHom A B) (a : A) : φ.toLinearMap a = φ a := by
  rfl

@[simp]
lemma mk_apply (f : A →ₗ[ℝ] B) (hu : f OrderUnitSpace.orderUnit = OrderUnitSpace.orderUnit)
    (hm : Monotone f) (a : A) : (OrderUnitHom.mk f hu hm) a = f a := by
  rfl

/-- An order-unit morphism preserves the distinguished order unit. -/
@[simp]
theorem map_orderUnit (φ : OrderUnitHom A B) :
    φ OrderUnitSpace.orderUnit = OrderUnitSpace.orderUnit :=
  φ.map_orderUnit'

/-- An order-unit morphism preserves scalar multiples of the order unit. -/
theorem map_smul_orderUnit (φ : OrderUnitHom A B) (r : ℝ) :
    φ (r • OrderUnitSpace.orderUnit) = r • OrderUnitSpace.orderUnit := by
  rw [map_smul, φ.map_orderUnit]

/-- Every order-unit morphism is monotone. -/
protected theorem monotone (φ : OrderUnitHom A B) : Monotone φ :=
  φ.monotone'

/-- Every order-unit morphism maps nonnegative elements to nonnegative elements. -/
protected theorem map_nonneg (φ : OrderUnitHom A B) {a : A} (ha : 0 ≤ a) : 0 ≤ φ a :=
  _root_.map_nonneg φ ha

/-- Construct an `OrderUnitHom` from a unital `ℝ`-linear map that preserves nonnegative elements. -/
def ofMapNonneg (f : A →ₗ[ℝ] B) (hunit : f OrderUnitSpace.orderUnit = OrderUnitSpace.orderUnit)
    (hpos : ∀ a : A, 0 ≤ a → 0 ≤ f a) : OrderUnitHom A B where
  toLinearMap := f
  map_orderUnit' := by exact hunit
  monotone' a b hab := by
    have hsub : 0 ≤ f (b - a) := hpos (b - a) (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at hsub

@[simp, grind =]
lemma ofMapNonneg_apply (f : A →ₗ[ℝ] B)
    (hunit : f OrderUnitSpace.orderUnit = OrderUnitSpace.orderUnit)
    (hpos : ∀ a : A, 0 ≤ a → 0 ≤ f a) (a : A) :
    ofMapNonneg f hunit hpos a = f a := by
  rfl

variable (A) in
/-- Identity order-unit morphism on `A`. -/
def id : OrderUnitHom A A where
  toLinearMap := LinearMap.id
  map_orderUnit' := by rfl
  monotone' := by exact monotone_id

@[simp, grind =]
lemma id_apply (a : A) : OrderUnitHom.id A a = a := by
  rfl

/-- Composition of order-unit morphisms. -/
def comp (ψ : OrderUnitHom B C) (φ : OrderUnitHom A B) : OrderUnitHom A C where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_orderUnit' := by simp [φ.map_orderUnit, ψ.map_orderUnit]
  monotone' := by exact ψ.monotone.comp φ.monotone

@[simp, grind =]
lemma comp_apply (ψ : OrderUnitHom B C) (φ : OrderUnitHom A B) (a : A) :
    (ψ.comp φ) a = ψ (φ a) := by
  rfl

/-- Associativity of composition of order-unit morphisms. -/
theorem comp_assoc (χ : OrderUnitHom C D) (ψ : OrderUnitHom B C) (φ : OrderUnitHom A B) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  rfl

@[simp]
lemma comp_id (φ : OrderUnitHom A B) : φ.comp (OrderUnitHom.id A) = φ := by
  rfl

@[simp]
lemma id_comp (φ : OrderUnitHom A B) : (OrderUnitHom.id B).comp φ = φ := by
  rfl

/-- Every order-unit morphism is contractive with respect to the order-unit norms:
`‖φ a‖ ≤ ‖a‖` for all `a : A`. -/
theorem norm_map_le (φ : OrderUnitHom A B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  rw [norm_le_iff (norm_nonneg a)]
  constructor
  · calc
      -‖a‖ • (OrderUnitSpace.orderUnit : B)
        = φ (-‖a‖ • OrderUnitSpace.orderUnit) := by rw [φ.map_smul_orderUnit]
      _ ≤ φ a := φ.monotone (neg_norm_smul_orderUnit_le a)
  · calc
      φ a ≤ φ (‖a‖ • OrderUnitSpace.orderUnit) := φ.monotone (le_norm_smul_orderUnit a)
      _ = ‖a‖ • OrderUnitSpace.orderUnit := φ.map_smul_orderUnit ‖a‖

/-- Every order-unit morphism is automatically a continuous `ℝ`-linear map of operator norm at
most `1`. -/
def toContinuousLinearMap (φ : OrderUnitHom A B) : A →L[ℝ] B :=
  LinearMap.mkContinuous φ.toLinearMap 1 (by
    intro a
    simpa only [one_mul, toLinearMap_apply] using φ.norm_map_le a)

@[simp]
lemma coe_toContinuousLinearMap (φ : OrderUnitHom A B) :
    (φ.toContinuousLinearMap : A → B) = φ := by
  rfl

@[simp, grind =]
lemma toContinuousLinearMap_apply (φ : OrderUnitHom A B) (a : A) :
    φ.toContinuousLinearMap a = φ a := by
  rfl

/-- Operator norm bound `‖φ.toContinuousLinearMap‖ ≤ 1` for an order-unit morphism `φ`. -/
theorem norm_toContinuousLinearMap_le (φ : OrderUnitHom A B) :
    ‖φ.toContinuousLinearMap‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le φ.toLinearMap zero_le_one _

/-- Every order-unit morphism is continuous for the order-unit norm topologies. -/
protected theorem continuous (φ : OrderUnitHom A B) : Continuous φ :=
  φ.toContinuousLinearMap.continuous

end Basic

end OrderUnitHom

section ScalarEmbedding

variable (A : Type*) [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A]

/-- The canonical order-unit morphism `ℝ → A` sending `r` to `r • OrderUnitSpace.orderUnit`. -/
def scalarOrderUnitHom : OrderUnitHom ℝ A where
  toLinearMap := LinearMap.toSpanSingleton ℝ A OrderUnitSpace.orderUnit
  map_orderUnit' := by exact one_smul ℝ OrderUnitSpace.orderUnit
  monotone' := by
    intro _ _ hrs
    exact smul_le_smul_of_nonneg_right hrs OrderUnitSpace.orderUnit_nonneg

/-- Definitional characterization of `scalarOrderUnitHom`. -/
lemma scalarOrderUnitHom_def (r : ℝ) :
    scalarOrderUnitHom A r = r • OrderUnitSpace.orderUnit := by
  rfl

@[simp, grind =]
lemma scalarOrderUnitHom_apply (r : ℝ) :
    scalarOrderUnitHom A r = r • OrderUnitSpace.orderUnit := by
  rfl

variable {A}

/-- Uniqueness of the order-unit morphism `ℝ → A`: every order-unit morphism `φ : ℝ → A` equals
`scalarOrderUnitHom A`. -/
theorem unique_orderUnitHom_real (φ : OrderUnitHom ℝ A) : φ = scalarOrderUnitHom A := by
  ext r
  calc
    φ r = φ (r • (OrderUnitSpace.orderUnit : ℝ)) := by simp
    _ = r • φ OrderUnitSpace.orderUnit := map_smul φ r _
    _ = r • OrderUnitSpace.orderUnit := by rw [φ.map_orderUnit]
    _ = scalarOrderUnitHom A r := by rfl

/-- There is a unique order-unit morphism from `ℝ` into any order-unit space `A`. -/
instance instUniqueOrderUnitHomReal : Unique (OrderUnitHom ℝ A) where
  default := scalarOrderUnitHom A
  uniq := by exact unique_orderUnitHom_real

/-- In a nontrivial order-unit space `A`, the canonical order-unit morphism `ℝ → A` is injective.
-/
theorem injective_scalarOrderUnitHom [Nontrivial A] :
    Function.Injective (scalarOrderUnitHom A) := by
  intro r s hrs
  rw [scalarOrderUnitHom_apply, scalarOrderUnitHom_apply] at hrs
  exact le_antisymm
    (smul_orderUnit_le_smul_orderUnit_iff.mp hrs.le)
    (smul_orderUnit_le_smul_orderUnit_iff.mp hrs.ge)

/-- In a nontrivial order-unit space `A`, the canonical scalar embedding `ℝ → A` is isometric. -/
theorem norm_scalarOrderUnitHom [Nontrivial A] (r : ℝ) :
    ‖scalarOrderUnitHom A r‖ = |r| := by
  rw [scalarOrderUnitHom_apply, norm_smul_orderUnit]

end ScalarEmbedding

/-! ### State space, weak-* compactness, Hahn–Banach attainment, and weak-* density -/

/-- A state on an order-unit space `A`, defined as an order-unit morphism `A → ℝ`. `State A` is a
dedicated structure rather than an abbreviation so that it carries the weak-* topology induced from
`WeakDual ℝ A` without polluting `OrderUnitHom`. -/
structure State (A : Type*) [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A] where
  /-- The underlying order-unit morphism `A → ℝ`. -/
  toOrderUnitHom : OrderUnitHom A ℝ

namespace State

section Basic

variable {A B : Type*}
  [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [NormedSpace ℝ A]
  [PosSMulMono ℝ A] [OrderUnitSpace A]
  [NormedAddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [NormedSpace ℝ B]
  [PosSMulMono ℝ B] [OrderUnitSpace B]

/-- Function coercion for states on an order-unit space. -/
instance instFunLike : FunLike (State A) A ℝ where
  coe σ := σ.toOrderUnitHom
  coe_injective σ τ h := by
    cases σ
    cases τ
    congr
    exact DFunLike.coe_injective h

/-- `ℝ`-linear map class instance for states. -/
instance instLinearMapClass : LinearMapClass (State A) ℝ A ℝ where
  map_add σ := by exact map_add σ.toOrderUnitHom
  map_smulₛₗ σ := by exact map_smul σ.toOrderUnitHom

/-- Order-homomorphism class instance for states. -/
instance instOrderHomClass : OrderHomClass (State A) A ℝ where
  map_rel σ _ _ hab := by exact σ.toOrderUnitHom.monotone hab

/-- Two states are equal if they take the same value on every element of `A`. -/
@[ext]
theorem ext {σ τ : State A} (h : ∀ a : A, σ a = τ a) : σ = τ :=
  DFunLike.ext σ τ h

@[simp]
lemma coe_toOrderUnitHom (σ : State A) : (σ.toOrderUnitHom : A → ℝ) = σ := by
  rfl

@[simp]
lemma toOrderUnitHom_apply (σ : State A) (a : A) : σ.toOrderUnitHom a = σ a := by
  rfl

@[simp]
lemma mk_apply (φ : OrderUnitHom A ℝ) (a : A) : (State.mk φ) a = φ a := by
  rfl

/-- Every state normalizes the order unit to `1`. -/
@[simp]
theorem map_orderUnit (σ : State A) : σ OrderUnitSpace.orderUnit = 1 := by
  exact σ.toOrderUnitHom.map_orderUnit

/-- Every state maps `r • orderUnit` to `r`. -/
theorem map_smul_orderUnit (σ : State A) (r : ℝ) :
    σ (r • OrderUnitSpace.orderUnit) = r := by
  rw [map_smul, σ.map_orderUnit, smul_eq_mul, mul_one]

/-- Every state is monotone. -/
protected theorem monotone (σ : State A) : Monotone σ :=
  σ.toOrderUnitHom.monotone

/-- Every state is nonnegative on nonnegative elements. -/
protected theorem map_nonneg (σ : State A) {a : A} (ha : 0 ≤ a) : 0 ≤ σ a :=
  σ.toOrderUnitHom.map_nonneg ha

/-- Every state is contractive: `|σ a| ≤ ‖a‖` for all `a : A`. -/
theorem abs_apply_le_norm (σ : State A) (a : A) : |σ a| ≤ ‖a‖ := by
  simpa only [Real.norm_eq_abs, toOrderUnitHom_apply] using σ.toOrderUnitHom.norm_map_le a

/-- Construct a state from an `ℝ`-linear functional that is nonnegative on nonnegative elements and
maps `orderUnit` to `1`. -/
def ofLinearMap (f : A →ₗ[ℝ] ℝ) (hpos : ∀ a : A, 0 ≤ a → 0 ≤ f a)
    (hunit : f OrderUnitSpace.orderUnit = 1) : State A :=
  ⟨OrderUnitHom.ofMapNonneg f hunit hpos⟩

@[simp, grind =]
lemma ofLinearMap_apply (f : A →ₗ[ℝ] ℝ) (hpos : ∀ a : A, 0 ≤ a → 0 ≤ f a)
    (hunit : f OrderUnitSpace.orderUnit = 1) (a : A) :
    ofLinearMap f hpos hunit a = f a := by
  rfl

/-- Precompose a state `σ : State B` with an order-unit morphism `φ : OrderUnitHom A B`. -/
def comp (σ : State B) (φ : OrderUnitHom A B) : State A :=
  ⟨σ.toOrderUnitHom.comp φ⟩

@[simp, grind =]
lemma comp_apply (σ : State B) (φ : OrderUnitHom A B) (a : A) :
    (σ.comp φ) a = σ (φ a) := by
  rfl

/-- A subsingleton order-unit space admits no states, since `σ orderUnit = 1` whereas `σ 0 = 0`. -/
instance instIsEmptyOfSubsingleton [Subsingleton A] : IsEmpty (State A) :=
  ⟨by
    intro σ
    have h01 : (0 : ℝ) = 1 := by
      calc
        (0 : ℝ) = σ 0 := (map_zero σ).symm
        _ = σ OrderUnitSpace.orderUnit := congrArg σ (Subsingleton.elim _ _)
        _ = 1 := σ.map_orderUnit
    norm_num at h01⟩

/-- Existence of any state on `A` forces `A` to be nontrivial. -/
theorem nontrivial_of_state (σ : State A) : Nontrivial A :=
  ⟨⟨OrderUnitSpace.orderUnit, 0, fun h ↦ by
    have h10 : (1 : ℝ) = 0 := by rw [← σ.map_orderUnit, h, map_zero]
    norm_num at h10⟩⟩

/-! #### Weak-* embedding and compactness -/

/-- Continuous linear functional in `StrongDual ℝ A` underlying a state `σ`. -/
def toContinuousLinearMap (σ : State A) : StrongDual ℝ A :=
  σ.toOrderUnitHom.toContinuousLinearMap

@[simp, grind =]
lemma toContinuousLinearMap_apply (σ : State A) (a : A) :
    σ.toContinuousLinearMap a = σ a := by
  rfl

/-- Canonical embedding of `State A` into the weak-* dual `WeakDual ℝ A`. -/
def toWeakDual (σ : State A) : WeakDual ℝ A :=
  StrongDual.toWeakDual σ.toContinuousLinearMap

/-- Definitional characterization of `State.toWeakDual`. -/
lemma toWeakDual_def (σ : State A) :
    σ.toWeakDual = StrongDual.toWeakDual σ.toContinuousLinearMap := by
  rfl

@[simp, grind =]
lemma toWeakDual_apply (σ : State A) (a : A) :
    σ.toWeakDual a = σ a := by
  rfl

/-- The canonical map `State.toWeakDual : State A → WeakDual ℝ A` is injective. -/
theorem toWeakDual_injective : Function.Injective (toWeakDual (A := A)) :=
  fun _ _ h ↦ ext fun a ↦ DFunLike.congr_fun h a

/-- Weak-* topology on `State A`, induced from `WeakDual ℝ A` via `State.toWeakDual`. -/
instance instTopologicalSpace : TopologicalSpace (State A) :=
  TopologicalSpace.induced toWeakDual inferInstance

/-- `State.toWeakDual` is a topology-inducing map into `WeakDual ℝ A`. -/
theorem isInducing_toWeakDual : Topology.IsInducing (toWeakDual (A := A)) :=
  ⟨rfl⟩

/-- `State.toWeakDual` is a topological embedding of `State A` into `WeakDual ℝ A`. -/
theorem isEmbedding_toWeakDual : Topology.IsEmbedding (toWeakDual (A := A)) :=
  ⟨isInducing_toWeakDual, toWeakDual_injective⟩

/-- Continuity of `State.toWeakDual` for the weak-* topology on `State A`. -/
theorem continuous_toWeakDual : Continuous (toWeakDual (A := A)) :=
  isInducing_toWeakDual.continuous

/-- The state space `State A` is Hausdorff in the weak-* topology. -/
instance instT2Space : T2Space (State A) :=
  isEmbedding_toWeakDual.t2Space

/-- Pointwise evaluation `σ ↦ σ a` is weak-* continuous on `State A` for every `a : A`. -/
theorem continuous_eval (a : A) : Continuous (fun σ : State A ↦ σ a) :=
  (WeakDual.eval_continuous a).comp continuous_toWeakDual

/-- A map into `State A` is weak-* continuous if and only if all pointwise evaluations are
continuous. -/
theorem continuous_iff_forall_continuous_eval {X : Type*} [TopologicalSpace X] {g : X → State A} :
    Continuous g ↔ ∀ a : A, Continuous (fun x ↦ g x a) := by
  rw [isInducing_toWeakDual.continuous_iff]
  exact ⟨fun hg a ↦ (WeakDual.eval_continuous a).comp hg,
    fun h ↦ WeakDual.continuous_of_continuous_eval h⟩

/-- Open subsets of `State A` are precisely preimages of weak-* open subsets of `WeakDual ℝ A`. -/
theorem isOpen_iff {U : Set (State A)} :
    IsOpen U ↔ ∃ V : Set (WeakDual ℝ A), IsOpen V ∧ toWeakDual ⁻¹' V = U :=
  isOpen_induced_iff

/-- Characterization of filter convergence in `State A` by pointwise convergence at every `a : A`.
-/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → State A} {σ : State A} :
    Tendsto f l (𝓝 σ) ↔ ∀ a : A, Tendsto (fun i ↦ f i a) l (𝓝 (σ a)) := by
  have hB : Function.Injective (topDualPairing ℝ A) :=
    fun _ _ h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x
  rw [isInducing_toWeakDual.tendsto_nhds_iff]
  exact WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ A) hB

/-- Exact identification of the image of `State A` in `WeakDual ℝ A` as the set of positive
continuous linear functionals normalized at `orderUnit`. -/
theorem range_toWeakDual :
    Set.range (toWeakDual (A := A)) =
      {ω : WeakDual ℝ A | (∀ a : A, 0 ≤ a → 0 ≤ ω a) ∧ ω OrderUnitSpace.orderUnit = 1} := by
  ext ω
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun _ ha ↦ σ.map_nonneg ha, σ.map_orderUnit⟩
  · rintro ⟨hpos, hunit⟩
    refine ⟨ofLinearMap (WeakDual.toStrongDual ω).toLinearMap hpos hunit, ?_⟩
    exact DFunLike.ext _ _ fun _ ↦ rfl

/-- The image of `State A` in `WeakDual ℝ A` is convex. -/
theorem convex_range_toWeakDual : Convex ℝ (Set.range (toWeakDual (A := A))) := by
  rw [range_toWeakDual]
  rintro ω₁ ⟨hpos₁, hu₁⟩ ω₂ ⟨hpos₂, hu₂⟩ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · change 0 ≤ c₁ * ω₁ a + c₂ * ω₂ a
    exact add_nonneg (mul_nonneg hc₁ (hpos₁ a ha)) (mul_nonneg hc₂ (hpos₂ a ha))
  · change c₁ * ω₁ OrderUnitSpace.orderUnit + c₂ * ω₂ OrderUnitSpace.orderUnit = 1
    rw [hu₁, hu₂, mul_one, mul_one, hsum]

/-- The image of `State A` in `WeakDual ℝ A` is weak-* closed. -/
theorem isClosed_range_toWeakDual : IsClosed (Set.range (toWeakDual (A := A))) := by
  rw [range_toWeakDual]
  have h1 : IsClosed {ω : WeakDual ℝ A | ∀ a : A, 0 ≤ a → 0 ≤ ω a} := by
    have hEq : {ω : WeakDual ℝ A | ∀ a : A, 0 ≤ a → 0 ≤ ω a} =
        ⋂ (a : A) (_ : 0 ≤ a), {ω : WeakDual ℝ A | 0 ≤ ω a} := by
      ext ω
      simp
    rw [hEq]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_const : Continuous fun _ : WeakDual ℝ A ↦ (0 : ℝ))
        (WeakDual.eval_continuous a)
  have h2 : IsClosed {ω : WeakDual ℝ A | ω OrderUnitSpace.orderUnit = 1} :=
    isClosed_eq (WeakDual.eval_continuous OrderUnitSpace.orderUnit) continuous_const
  exact h1.inter h2

/-- `State.toWeakDual` is a closed topological embedding into `WeakDual ℝ A`. -/
theorem isClosedEmbedding_toWeakDual : Topology.IsClosedEmbedding (toWeakDual (A := A)) :=
  ⟨isEmbedding_toWeakDual, isClosed_range_toWeakDual⟩

/-- Every state lies in the closed unit ball of the dual space. -/
theorem range_toWeakDual_subset_closedBall :
    Set.range (toWeakDual (A := A)) ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  rintro _ ⟨σ, rfl⟩
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact σ.toOrderUnitHom.norm_toContinuousLinearMap_le

/-- The image of `State A` in `WeakDual ℝ A` is weak-* compact by the Banach–Alaoglu theorem. -/
theorem isCompact_range_toWeakDual : IsCompact (Set.range (toWeakDual (A := A))) :=
  (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ A) 1).of_isClosed_subset
    isClosed_range_toWeakDual range_toWeakDual_subset_closedBall

/-- **Banach–Alaoglu compactness of the state space**: `State A` is compact in the weak-* topology.
-/
instance instCompactSpace : CompactSpace (State A) :=
  isCompact_univ_iff.mp <|
    isEmbedding_toWeakDual.isCompact_iff.mpr (by simpa using isCompact_range_toWeakDual)

end Basic

/-- The unique state `r ↦ r` on `ℝ`. -/
def real : State ℝ :=
  ⟨OrderUnitHom.id ℝ⟩

@[simp, grind =]
lemma real_apply (r : ℝ) : State.real r = r := by
  rfl

/-- There is a unique state on `ℝ`. -/
instance instUniqueStateReal : Unique (State ℝ) where
  default := State.real
  uniq σ := by
    ext r
    have h := DFunLike.congr_fun (unique_orderUnitHom_real σ.toOrderUnitHom) r
    simpa using h

end State

section PullbackState

variable {A B : Type*}
  [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [NormedSpace ℝ A]
  [PosSMulMono ℝ A] [OrderUnitSpace A]
  [NormedAddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [NormedSpace ℝ B]
  [PosSMulMono ℝ B] [OrderUnitSpace B]

/-- Contravariant state pullback `φ^* : State B → State A` induced by an order-unit morphism
`φ : OrderUnitHom A B`. -/
def OrderUnitHom.pullbackState (φ : OrderUnitHom A B) (σ : State B) : State A :=
  σ.comp φ

/-- Definitional unfolding of `OrderUnitHom.pullbackState`. -/
lemma OrderUnitHom.pullbackState_def (φ : OrderUnitHom A B) (σ : State B) :
    φ.pullbackState σ = σ.comp φ := by
  rfl

@[simp, grind =]
lemma OrderUnitHom.pullbackState_apply (φ : OrderUnitHom A B) (σ : State B) (a : A) :
    φ.pullbackState σ a = σ (φ a) := by
  rfl

/-- Contravariant pullback of states along an order-unit morphism is weak-* continuous. -/
theorem OrderUnitHom.continuous_pullbackState (φ : OrderUnitHom A B) :
    Continuous φ.pullbackState :=
  State.continuous_iff_forall_continuous_eval.mpr fun a ↦ State.continuous_eval (φ a)

/-- If an order-unit morphism `φ : OrderUnitHom A B` is surjective, then its state pullback
`φ.pullbackState : State B → State A` is injective. -/
theorem OrderUnitHom.pullbackState_injective_of_surjective {φ : OrderUnitHom A B}
    (hφ : Function.Surjective φ) : Function.Injective φ.pullbackState := by
  intro σ τ hστ
  ext b
  obtain ⟨a, rfl⟩ := hφ b
  exact DFunLike.congr_fun hστ a

end PullbackState

section HahnBanachAndDensity

variable {A : Type*} [NormedAddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  [NormedSpace ℝ A] [PosSMulMono ℝ A] [OrderUnitSpace A]

private def upperGauge (a : A) : ℝ :=
  sInf {c : ℝ | a ≤ c • OrderUnitSpace.orderUnit}

private lemma nonempty_upperSet (a : A) :
    {c : ℝ | a ≤ c • (OrderUnitSpace.orderUnit : A)}.Nonempty :=
  OrderUnitSpace.exists_le_smul a

private lemma bddBelow_upperSet [Nontrivial A] (a : A) :
    BddBelow {c : ℝ | a ≤ c • (OrderUnitSpace.orderUnit : A)} :=
  ⟨-‖a‖, fun _ hc ↦
    smul_orderUnit_le_smul_orderUnit_iff.mp ((neg_norm_smul_orderUnit_le a).trans hc)⟩

private lemma upperGauge_le_of_le [Nontrivial A] {a : A} {c : ℝ}
    (hc : a ≤ c • OrderUnitSpace.orderUnit) : upperGauge a ≤ c :=
  csInf_le (bddBelow_upperSet a) hc

private lemma le_upperGauge_smul (a : A) :
    a ≤ upperGauge a • (OrderUnitSpace.orderUnit : A) := by
  suffices h : a - upperGauge a • OrderUnitSpace.orderUnit ≤ 0 from sub_nonpos.mp h
  refine OrderUnitSpace.archimedean _ fun r hr ↦ ?_
  obtain ⟨c, hc, hlt⟩ := Real.lt_sInf_add_pos (nonempty_upperSet a) hr
  have hle : a ≤ (upperGauge a + r) • OrderUnitSpace.orderUnit :=
    hc.trans (smul_le_smul_of_nonneg_right hlt.le OrderUnitSpace.orderUnit_nonneg)
  rw [add_smul] at hle
  exact sub_le_iff_le_add'.mpr hle

private lemma upperGauge_smul_orderUnit [Nontrivial A] (r : ℝ) :
    upperGauge (r • (OrderUnitSpace.orderUnit : A)) = r := by
  have hset : {c : ℝ | r • (OrderUnitSpace.orderUnit : A) ≤ c • OrderUnitSpace.orderUnit} =
      Set.Ici r := by
    ext c
    simp
  rw [upperGauge, hset, csInf_Ici]

private lemma upperGauge_zero [Nontrivial A] : upperGauge (0 : A) = 0 := by
  simpa using upperGauge_smul_orderUnit (A := A) 0

private lemma upperGauge_add_le [Nontrivial A] (a b : A) :
    upperGauge (a + b) ≤ upperGauge a + upperGauge b := by
  refine upperGauge_le_of_le ?_
  rw [add_smul]
  exact add_le_add (le_upperGauge_smul a) (le_upperGauge_smul b)

private lemma upperGauge_smul_of_pos [Nontrivial A] {c : ℝ} (hc : 0 < c) (a : A) :
    upperGauge (c • a) = c * upperGauge a := by
  have hscale : ∀ {d : ℝ}, 0 < d → ∀ x : A, upperGauge (d • x) ≤ d * upperGauge x :=
    fun {d} hd x ↦ upperGauge_le_of_le <| by
      rw [← smul_smul]
      exact smul_le_smul_of_nonneg_left (le_upperGauge_smul x) hd.le
  refine le_antisymm (hscale hc a) ((le_inv_mul_iff₀ hc).mp ?_)
  simpa [inv_smul_smul₀ hc.ne'] using hscale (inv_pos.mpr hc) (c • a)

/-- **Hahn–Banach upper state attainment**: in a nontrivial order-unit space `A`, for every
`a : A` there exists a state `σ : State A` attaining `sInf {c : ℝ | a ≤ c • orderUnit}` at `a`. -/
theorem exists_state_apply_eq_sInf [Nontrivial A] (a : A) :
    ∃ σ : State A, σ a = sInf {c : ℝ | a ≤ c • OrderUnitSpace.orderUnit} := by
  have hzero (c : ℝ) (hca : c • a = 0) : (RingHom.id ℝ c) • upperGauge a = 0 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have ha0 : a = 0 := by simpa [hc] using smul_eq_zero.mp hca
      simp [ha0, upperGauge_zero]
  let p : A →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' a (upperGauge a) hzero
  have hneg_le (x : A) : -upperGauge x ≤ upperGauge (-x) := by
    have h0 := upperGauge_add_le x (-x)
    rw [add_neg_cancel, upperGauge_zero] at h0
    linarith
  have hp_le : ∀ z : p.domain, p z ≤ upperGauge (z : A) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hpz : p ⟨r • a, hz⟩ = r * upperGauge a := by
      simpa [p, smul_eq_mul] using
        LinearPMap.mkSpanSingleton'_apply a (upperGauge a) hzero r hz
    rw [hpz]
    change r * upperGauge a ≤ upperGauge (r • a)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hpos : 0 < -r := neg_pos.mpr hr
      have h1 : (-r) * (-upperGauge a) ≤ (-r) * upperGauge (-a) :=
        mul_le_mul_of_nonneg_left (hneg_le a) hpos.le
      have h2 : (-r) * upperGauge (-a) = upperGauge (r • a) := by
        rw [← upperGauge_smul_of_pos hpos (-a), smul_neg, neg_smul, neg_neg]
      linarith
    · simp [upperGauge_zero]
    · exact (upperGauge_smul_of_pos hr a).symm.le
  obtain ⟨g, hgp, hgN⟩ := exists_extension_of_le_sublinear p upperGauge
    (fun c hc x ↦ upperGauge_smul_of_pos hc x) upperGauge_add_le hp_le
  have hg_pos (x : A) (hx : 0 ≤ x) : 0 ≤ g x := by
    have hnx : -x ≤ (0 : ℝ) • OrderUnitSpace.orderUnit := by simpa using neg_nonpos.mpr hx
    have hle : g (-x) ≤ 0 := (hgN (-x)).trans (upperGauge_le_of_le hnx)
    rw [map_neg] at hle
    linarith
  have hg_unit : g OrderUnitSpace.orderUnit = 1 := by
    have h1 := hgN ((1 : ℝ) • OrderUnitSpace.orderUnit)
    rw [upperGauge_smul_orderUnit, one_smul] at h1
    have h2 := hgN ((-1 : ℝ) • OrderUnitSpace.orderUnit)
    rw [upperGauge_smul_orderUnit, neg_one_smul, map_neg] at h2
    linarith
  have ha_mem : a ∈ p.domain := Submodule.mem_span_singleton_self a
  refine ⟨State.ofLinearMap g hg_pos hg_unit, ?_⟩
  rw [State.ofLinearMap_apply]
  exact (hgp ⟨a, ha_mem⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self a (upperGauge a) hzero ha_mem)

/-- **Hahn–Banach lower state attainment**: in a nontrivial order-unit space `A`, for every
`a : A` there exists a state `τ : State A` attaining `sSup {c : ℝ | c • orderUnit ≤ a}` at `a`. -/
theorem exists_state_apply_eq_sSup [Nontrivial A] (a : A) :
    ∃ τ : State A, τ a = sSup {c : ℝ | c • OrderUnitSpace.orderUnit ≤ a} := by
  obtain ⟨τ, hτ⟩ := exists_state_apply_eq_sInf (-a)
  refine ⟨τ, ?_⟩
  have hEq : sSup {c : ℝ | c • OrderUnitSpace.orderUnit ≤ a} =
      -sInf {c : ℝ | -a ≤ c • OrderUnitSpace.orderUnit} := by
    rw [Real.sInf_def, neg_neg]
    refine congrArg sSup (Set.ext fun c ↦ ?_)
    simp [neg_smul, le_neg]
  rw [hEq, ← hτ, map_neg, neg_neg]

/-- Every nontrivial order-unit space admits at least one state. -/
instance instNonemptyState [Nontrivial A] : Nonempty (State A) :=
  let ⟨σ, _⟩ := exists_state_apply_eq_sInf (0 : A)
  ⟨σ⟩

/-- **Kadison state-norm attainment**: in a nontrivial order-unit space `A`, for every `a : A`
there exists a state `σ : State A` with `|σ a| = ‖a‖`. -/
theorem exists_state_abs_apply_eq_norm [Nontrivial A] (a : A) :
    ∃ σ : State A, |σ a| = ‖a‖ := by
  obtain ⟨σ₁, hσ₁⟩ := exists_state_apply_eq_sInf a
  obtain ⟨σ₂, hσ₂⟩ := exists_state_apply_eq_sInf (-a)
  have h1 : a ≤ σ₁ a • OrderUnitSpace.orderUnit := by
    rw [hσ₁]
    exact le_upperGauge_smul a
  have h2 : -a ≤ (-σ₂ a) • OrderUnitSpace.orderUnit := by
    rw [← map_neg σ₂ a, hσ₂]
    exact le_upperGauge_smul (-a)
  rcases le_total (|σ₁ a|) (|σ₂ a|) with hle | hle
  · refine ⟨σ₂, le_antisymm (σ₂.abs_apply_le_norm a) ?_⟩
    rw [norm_le_iff (abs_nonneg (σ₂ a))]
    refine ⟨?_, ?_⟩
    · have hsmul : -|σ₂ a| • (OrderUnitSpace.orderUnit : A) ≤
          -(-σ₂ a) • OrderUnitSpace.orderUnit :=
        smul_le_smul_of_nonneg_right (by linarith [neg_abs_le (σ₂ a)])
          OrderUnitSpace.orderUnit_nonneg
      refine hsmul.trans ?_
      simpa [neg_smul] using neg_le.mp h2
    · exact h1.trans (smul_le_smul_of_nonneg_right
        ((le_abs_self (σ₁ a)).trans hle) OrderUnitSpace.orderUnit_nonneg)
  · refine ⟨σ₁, le_antisymm (σ₁.abs_apply_le_norm a) ?_⟩
    rw [norm_le_iff (abs_nonneg (σ₁ a))]
    refine ⟨?_, ?_⟩
    · have hle' : -σ₂ a ≤ |σ₁ a| := (neg_le_abs (σ₂ a)).trans hle
      have hneg := h2.trans (smul_le_smul_of_nonneg_right hle' OrderUnitSpace.orderUnit_nonneg)
      simpa [neg_smul] using neg_le.mp hneg
    · exact h1.trans (smul_le_smul_of_nonneg_right (le_abs_self (σ₁ a))
        OrderUnitSpace.orderUnit_nonneg)

/-- **Kadison state-norm formula** (`⨆` form): in a nontrivial order-unit space `A`, the norm of
every element `a : A` equals `⨆ σ : State A, |σ a|`. -/
theorem norm_eq_ciSup_state [Nontrivial A] (a : A) :
    ‖a‖ = ⨆ σ : State A, |σ a| := by
  obtain ⟨σ₀, hσ₀⟩ := exists_state_abs_apply_eq_norm a
  have hbdd : BddAbove (Set.range fun σ : State A ↦ |σ a|) :=
    ⟨‖a‖, by rintro _ ⟨σ, rfl⟩; exact σ.abs_apply_le_norm a⟩
  refine le_antisymm ?_ (ciSup_le fun σ ↦ σ.abs_apply_le_norm a)
  rw [← hσ₀]
  exact le_ciSup hbdd σ₀

/-- **Kadison state-norm formula** (`sSup` form): in a nontrivial order-unit space `A`, the norm of
every element `a : A` equals `sSup ((fun σ : State A ↦ |σ a|) '' Set.univ)`. -/
theorem norm_eq_sSup_state [Nontrivial A] (a : A) :
    ‖a‖ = sSup ((fun σ : State A ↦ |σ a|) '' Set.univ) := by
  rw [image_univ, ← iSup, norm_eq_ciSup_state]

/-- **Kadison–Ringrose weak-* density criterion** (`sSup` form): if `S : Set (State A)` has convex
image in `WeakDual ℝ A` and recovers the order-unit norm via
`‖a‖ = sSup ((fun σ : State A ↦ |σ a|) '' S)` for every `a : A`, then `S` is weak-* dense in
`State A`. -/
theorem dense_of_convex_of_norm_eq_sSup {S : Set (State A)}
    (hconv : Convex ℝ (State.toWeakDual '' S))
    (hnorm : ∀ a : A, ‖a‖ = sSup ((fun σ : State A ↦ |σ a|) '' S)) :
    Dense S := by
  intro τ₀
  have : Nontrivial A := State.nontrivial_of_state τ₀
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    have h1 := hnorm OrderUnitSpace.orderUnit
    rw [norm_orderUnit, hEmpty, image_empty, Real.sSup_empty] at h1
    norm_num at h1
  by_contra hnotMem
  have hnotMemDual : τ₀.toWeakDual ∉ closure (State.toWeakDual '' S) := by
    rw [State.isClosedEmbedding_toWeakDual.closure_image_eq]
    rintro ⟨σ, hσ, hEq⟩
    exact hnotMem (State.toWeakDual_injective hEq ▸ hσ)
  obtain ⟨l, u, hlS, hlt⟩ :=
    geometric_hahn_banach_closed_point hconv.closure isClosed_closure hnotMemDual
  obtain ⟨a, hla⟩ := WeakDual.exists_forall_apply_eq_apply l
  let b : A := a + ‖a‖ • OrderUnitSpace.orderUnit
  have hb_nonneg : 0 ≤ b := by
    have hlo := neg_norm_smul_orderUnit_le a
    calc
      (0 : A) = -‖a‖ • OrderUnitSpace.orderUnit + ‖a‖ • OrderUnitSpace.orderUnit := by
        rw [neg_smul, neg_add_cancel]
      _ ≤ a + ‖a‖ • OrderUnitSpace.orderUnit := by gcongr
  have hstate_b (σ : State A) : |σ b| = σ a + ‖a‖ := by
    rw [abs_of_nonneg (σ.map_nonneg hb_nonneg)]
    simp [b]
  have hSup_le : sSup ((fun σ : State A ↦ |σ b|) '' S) ≤ u + ‖a‖ := by
    refine csSup_le (hSne.image _) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have hσa : σ a < u := by
      have hmem : σ.toWeakDual ∈ closure (State.toWeakDual '' S) :=
        subset_closure (mem_image_of_mem _ hσ)
      simpa [hla σ.toWeakDual] using hlS σ.toWeakDual hmem
    dsimp only
    rw [hstate_b σ]
    linarith
  have hnorm_le : ‖b‖ ≤ u + ‖a‖ := (hnorm b).trans_le hSup_le
  have hlt_τ₀ : u < τ₀ a := by simpa [hla τ₀.toWeakDual] using hlt
  have hτ₀_le : τ₀ a + ‖a‖ ≤ ‖b‖ := by
    rw [← hstate_b τ₀]
    exact τ₀.abs_apply_le_norm b
  linarith

/-- **Kadison–Ringrose weak-* density criterion** (`⨆` form): if `S : Set (State A)` has convex
image in `WeakDual ℝ A` and recovers the order-unit norm via `‖a‖ = ⨆ σ : S, |(σ : State A) a|`
for every `a : A`, then `S` is weak-* dense in `State A`. -/
theorem dense_of_convex_of_norm_eq_iSup {S : Set (State A)}
    (hconv : Convex ℝ (State.toWeakDual '' S))
    (hnorm : ∀ a : A, ‖a‖ = ⨆ σ : S, |(σ : State A) a|) :
    Dense S := by
  refine dense_of_convex_of_norm_eq_sSup hconv fun a ↦ ?_
  have hEq : (Set.range fun σ : S ↦ |(σ : State A) a|) = (fun σ : State A ↦ |σ a|) '' S := by
    ext r
    simp
  rw [hnorm a, iSup, hEq]

end HahnBanachAndDensity

end Papers.arxiv_2310_14733

end

end
