module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00417/README.md.
-/

public import Papers.arxiv_2304_00417.CondSymmetry
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Topology.Algebra.FilterBasis

import Mathlib.Topology.Bases

/-!
# Cantor and Fuchs Non-Splitting Examples (Remarks 3.4(1) and 3.5)

This module constructs the concrete compact and mixed Abelian group examples required for
Remarks 3.4(1) and 3.5 of `arXiv:2304.00417v1` under standard Lean axioms:

1. **Remark 3.4, Example 1 (`CantorTwoGroup`)**: the compact totally disconnected second-countable
   group $X = (\mathbb{Z}/2\mathbb{Z})^{\aleph_0}$ with block automorphism $\alpha$, showing that
   for arbitrary probability distributions $\mu_1, \mu_2$ the conditional-symmetry functional
   equation holds with $I \pm \alpha \in \mathrm{Aut}(X)$, and exhibiting the explicit AC mixture
   `cantorHalfHaarDirac` that is not a shifted subgroup Haar distribution.
2. **Remark 3.5 (`FuchsMixedGroup`, `FuchsCompactGroup`)**: Fuchs's countable discrete mixed
   Abelian group $Y$ with torsion subgroup $\bigoplus_{p > 3} \mathbb{Z}/p\mathbb{Z}$ and quotient
   $Y / b_Y \simeq \mathbb{Q}$ that does not split as $T \times F$, together with its compact
   second-countable dual $X = \widehat{Y}$ satisfying
   $X / c_X \simeq \prod_{p > 3} \mathbb{Z}/p\mathbb{Z}$ and multiplication-by-$3$ automorphism
   $\alpha$ with $I \pm \alpha \in \mathrm{Aut}(X)$, while $X$ does not split topologically as
   $K_0 \times C_0$.

## Main declarations

* `Papers.arxiv_2304_00417.CantorTwoGroup`,
  `Papers.arxiv_2304_00417.cantorBlockAut`,
  `Papers.arxiv_2304_00417.cantorTwoGroup_charFunFunctionalEq`,
  `Papers.arxiv_2304_00417.cantorHalfHaarDirac`,
  `Papers.arxiv_2304_00417.cantorHalfHaarDirac_ne_subgroupHaar_conv_dirac`.
* `Papers.arxiv_2304_00417.PrimeGtThree`,
  `Papers.arxiv_2304_00417.FuchsMixedGroup`,
  `Papers.arxiv_2304_00417.not_exists_fuchsMixedGroup_addEquiv_prod`,
  `Papers.arxiv_2304_00417.FuchsCompactGroup`,
  `Papers.arxiv_2304_00417.fuchsCompactGroup_quotient_connectedComponentOfZero_equiv`,
  `Papers.arxiv_2304_00417.not_exists_fuchsCompactGroup_equiv_prod`,
  `Papers.arxiv_2304_00417.fuchsTimesThreeAut`.

## Source correspondence

* Section 3 (`arXiv:2304.00417v1`, lines 478–482, 553–564): Remark 3.4 Example 1 and Remark 3.5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### Shared Pontryagin Duality & Countability Helpers -/

section DualityHelpers

/-- Transport a topological additive group equivalence to the additive Pontryagin duals. -/
def dualCongrEquiv {X Z : Type*} [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] (e : X ≃ₜ+ Z) : DualGroup X ≃ₜ+ DualGroup Z :=
  continuousAddEquivOfMul (PontryaginDual.congr (continuousMulEquivOfAdd e))

lemma discreteTopology_dualGroup_of_compact {C : Type*} [AddCommGroup C]
    [TopologicalSpace C] [CompactSpace C] :
    DiscreteTopology (DualGroup C) := by
  have _ : CompactSpace (Multiplicative C) := ‹CompactSpace C›
  have _ : DiscreteTopology (PontryaginDual (Multiplicative C)) := inferInstance
  let hHomeo : DualGroup C ≃ₜ PontryaginDual (Multiplicative C) :=
    { toFun := Additive.toMul, invFun := Additive.ofMul, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, continuous_toFun := continuous_toMul,
      continuous_invFun := continuous_ofMul }
  exact hHomeo.discreteTopology_iff.mpr inferInstance

lemma compactSpace_dualGroup_of_discrete {D : Type*} [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] : CompactSpace (DualGroup D) := by
  have _ : DiscreteTopology (Multiplicative D) := ‹DiscreteTopology D›
  have _ : CompactSpace (PontryaginDual (Multiplicative D)) := inferInstance
  let hHomeo : DualGroup D ≃ₜ PontryaginDual (Multiplicative D) :=
    { toFun := Additive.toMul, invFun := Additive.ofMul, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, continuous_toFun := continuous_toMul,
      continuous_invFun := continuous_ofMul }
  exact hHomeo.symm.compactSpace

lemma secondCountableTopology_of_countable_discrete {α : Type*} [Countable α]
    [TopologicalSpace α] [DiscreteTopology α] : SecondCountableTopology α := by
  let b : Set (Set α) := Set.range (fun a : α ↦ ({a} : Set α))
  have hb : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨a, rfl⟩; exact isOpen_discrete _)
      (fun a _ haU _ ↦ ⟨{a}, ⟨a, rfl⟩, mem_singleton a, Set.singleton_subset_iff.mpr haU⟩)
  exact hb.secondCountableTopology (Set.countable_range _)

lemma countable_finSupportedPi {ι : Type*} [Countable ι] {A : ι → Type*}
    [∀ i, Zero (A i)] [∀ i, Countable (A i)] :
    Countable {x : ∀ i, A i // {i : ι | x i ≠ 0}.Finite} := by
  classical
  let f : {x : ∀ i, A i // {i : ι | x i ≠ 0}.Finite} → (Σ (I : Finset ι), (I → Σ i, A i)) :=
    fun x ↦ ⟨x.2.toFinset, fun i ↦ ⟨i.1, x.1 i.1⟩⟩
  refine Function.Injective.countable (f := f) fun x y hxy ↦ Subtype.ext (funext fun i ↦ ?_)
  have hIf : x.2.toFinset = y.2.toFinset := congrArg Sigma.fst hxy
  by_cases hix : x.1 i = 0
  · by_cases hiy : y.1 i = 0
    · rw [hix, hiy]
    · have hiI : i ∈ y.2.toFinset := by simpa using hiy
      have hiIx : i ∈ x.2.toFinset := hIf ▸ hiI
      exact absurd hix (by simpa using hiIx)
  · have hiIx : i ∈ x.2.toFinset := by simpa using hix
    have hfun : ∀ {I₁ I₂ : Finset ι} (g₁ : I₁ → Σ j, A j) (g₂ : I₂ → Σ j, A j),
        (⟨I₁, g₁⟩ : Σ I : Finset ι, I → Σ j, A j) = ⟨I₂, g₂⟩ →
        ∀ (hi₁ : i ∈ I₁) (hi₂ : i ∈ I₂), g₁ ⟨i, hi₁⟩ = g₂ ⟨i, hi₂⟩ := by
      intro I₁ I₂ g₁ g₂ h; cases h; intro _ _; rfl
    have hpair := hfun (fun j ↦ ⟨j.1, x.1 j.1⟩) (fun j ↦ ⟨j.1, y.1 j.1⟩) hxy hiIx (hIf ▸ hiIx)
    exact eq_of_heq (Sigma.ext_iff.mp hpair).2

end DualityHelpers

/-! ### 1. Remark 3.4, Example 1: `CantorTwoGroup` -/

section CantorTwoGroupExample

/-- The Cantor group $X = (\mathbb{Z}/2\mathbb{Z})^{\aleph_0}$ (`main.tex` lines 478–482). -/
abbrev CantorTwoGroup : Type := ℕ → ZMod 2

theorem cantorTwoGroup_two_nsmul (x : CantorTwoGroup) : 2 • x = 0 := by
  ext n; have h2 : (2 : ZMod 2) = 0 := rfl; simp [nsmul_eq_mul, h2]

theorem dualGroup_cantorTwoGroup_two_nsmul (y : DualGroup CantorTwoGroup) : 2 • y = 0 :=
  dualGroup_ext fun x ↦ by
    rw [charPair_nsmul_right, ← charPair_nsmul_left, cantorTwoGroup_two_nsmul,
      charPair_zero_left, charPair_zero_right]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a
  · decide
  · change (1 + 1 : ZMod 2) = 0; decide

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a
  · rfl
  · rfl

theorem connectedComponentOfZero_cantorTwoGroup :
    AddSubgroup.connectedComponentOfZero CantorTwoGroup = ⊥ := by
  ext x
  change x ∈ connectedComponent (0 : CantorTwoGroup) ↔ x = 0
  rw [connectedComponent_eq_singleton, Set.mem_singleton_iff]

theorem cantorTwoGroup_nondiscrete : ¬ DiscreteTopology CantorTwoGroup := by
  intro _
  have _ : Finite CantorTwoGroup := finite_of_compact_of_discrete
  let emb : ℕ → CantorTwoGroup := fun n k ↦ if k = n then 1 else 0
  have hinj : Injective emb := fun m n hmn ↦ by
    have hm := congrFun hmn m
    simp only [emb, ↓reduceIte] at hm
    by_contra hne
    have h0 : (1 : ZMod 2) = 0 := by
      have heq : (if m = n then (1 : ZMod 2) else 0) = 0 := ite_eq_right fun h ↦ absurd h hne
      exact hm.trans heq
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  exact absurd (Finite.of_injective emb hinj) Infinite.not_finite

theorem exists_dualGroup_cantorTwoGroup_ne_zero :
    ∃ y : DualGroup CantorTwoGroup, y ≠ 0 ∧ 2 • y = 0 := by
  let x₀ : CantorTwoGroup := fun n ↦ if n = 0 then 1 else 0
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [x₀, ↓reduceIte, Pi.zero_apply] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  obtain ⟨y, hy⟩ := exists_charPair_ne_one_of_ne_zero hx₀
  exact ⟨y, fun hy0 ↦ hy (by rw [hy0, charPair_zero_right]), dualGroup_cantorTwoGroup_two_nsmul y⟩

/-- Block automorphism $\alpha$ on `CantorTwoGroup` acting on pairs $(x_{2k}, x_{2k+1})$ by
$(x_{2k}, x_{2k+1}) \mapsto (x_{2k+1}, x_{2k} + x_{2k+1})$. -/
def cantorBlockAut : CantorTwoGroup ≃ₜ+ CantorTwoGroup where
  toFun x n := if n % 2 = 0 then x (n + 1) else x (n - 1) + x n
  invFun y n := if n % 2 = 0 then y n + y (n + 1) else y (n - 1)
  left_inv x := by
    ext n; rcases (⟨n / 2, by omega⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1) with ⟨k, rfl | rfl⟩
    · simp only [Nat.mul_mod_right, ↓reduceIte]
      rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0), Nat.add_sub_cancel]
      calc x (2 * k + 1) + (x (2 * k) + x (2 * k + 1))
          = x (2 * k) + (x (2 * k + 1) + x (2 * k + 1)) := by abel
        _ = x (2 * k) := by rw [zmod2_add_self, add_zero]
    · dsimp only
      rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0), Nat.add_sub_cancel,
        ite_eq_left (by omega : (2 * k) % 2 = 0)]
  right_inv y := by
    ext n; rcases (⟨n / 2, by omega⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1) with ⟨k, rfl | rfl⟩
    · dsimp only
      rw [ite_eq_left (by omega : (2 * k) % 2 = 0),
        ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0), Nat.add_sub_cancel]
    · dsimp only
      rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0), Nat.add_sub_cancel,
        ite_eq_left (by omega : (2 * k) % 2 = 0),
        ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0)]
      calc y (2 * k) + y (2 * k + 1) + y (2 * k)
          = y (2 * k + 1) + (y (2 * k) + y (2 * k)) := by abel
        _ = y (2 * k + 1) := by rw [zmod2_add_self, add_zero]
  map_add' x₁ x₂ := by
    ext n
    by_cases hn : n % 2 = 0
    · simp [hn]
    · simp [hn]; ring
  continuous_toFun := continuous_pi fun n ↦ by
    have _ : ContinuousAdd (ZMod 2) := ⟨continuous_of_discreteTopology⟩
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte]; exact continuous_apply (n + 1)
    · simp only [hn, ↓reduceIte]
      exact (continuous_apply (n - 1) : Continuous fun x : CantorTwoGroup ↦ x (n - 1)).add
        (continuous_apply n)
  continuous_invFun := continuous_pi fun n ↦ by
    have _ : ContinuousAdd (ZMod 2) := ⟨continuous_of_discreteTopology⟩
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte]
      exact (continuous_apply n : Continuous fun x : CantorTwoGroup ↦ x n).add
        (continuous_apply (n + 1))
    · simp only [hn, ↓reduceIte]; exact continuous_apply (n - 1)

theorem isTopAut_id_add_cantorBlockAut :
    IsTopAut (fun x : CantorTwoGroup ↦ x + cantorBlockAut x) := by
  refine ⟨cantorBlockAut.symm, funext fun x ↦ funext fun n ↦ ?_⟩
  rcases (⟨n / 2, by omega⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1) with ⟨k, rfl | rfl⟩
  · have h1 : cantorBlockAut.symm x (2 * k) = x (2 * k) + x (2 * k + 1) := by
      change (if (2 * k) % 2 = 0 then x (2 * k) + x (2 * k + 1) else x (2 * k - 1)) = _
      rw [ite_eq_left (by omega : (2 * k) % 2 = 0)]
    have h2 : cantorBlockAut x (2 * k) = x (2 * k + 1) := by
      change (if (2 * k) % 2 = 0 then x (2 * k + 1) else x (2 * k - 1) + x (2 * k)) = _
      rw [ite_eq_left (by omega : (2 * k) % 2 = 0)]
    rw [h1]; change x (2 * k) + x (2 * k + 1) = x (2 * k) + cantorBlockAut x (2 * k); rw [h2]
  · have h1 : cantorBlockAut.symm x (2 * k + 1) = x (2 * k) := by
      change (if (2 * k + 1) % 2 = 0 then x (2 * k + 1) + x (2 * k + 1 + 1)
          else x (2 * k + 1 - 1)) = _
      rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0), Nat.add_sub_cancel]
    have h2 : cantorBlockAut x (2 * k + 1) = x (2 * k) + x (2 * k + 1) := by
      change (if (2 * k + 1) % 2 = 0 then x (2 * k + 1 + 1)
          else x (2 * k + 1 - 1) + x (2 * k + 1)) = _
      rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0), Nat.add_sub_cancel]
    rw [h1]; change x (2 * k) = x (2 * k + 1) + cantorBlockAut x (2 * k + 1); rw [h2]
    calc x (2 * k) = 0 + x (2 * k) := (zero_add _).symm
      _ = (x (2 * k + 1) + x (2 * k + 1)) + x (2 * k) := by rw [zmod2_add_self]
      _ = x (2 * k + 1) + (x (2 * k) + x (2 * k + 1)) := by abel

theorem isTopAut_id_sub_cantorBlockAut :
    IsTopAut (fun x : CantorTwoGroup ↦ x - cantorBlockAut x) := by
  have heq : (fun x : CantorTwoGroup ↦ x - cantorBlockAut x) =
      fun x : CantorTwoGroup ↦ x + cantorBlockAut x := by
    ext x n; change x n - cantorBlockAut x n = x n + cantorBlockAut x n
    rw [sub_eq_add_neg, zmod2_neg_eq]
  rw [heq]; exact isTopAut_id_add_cantorBlockAut

/-- On `CantorTwoGroup`, `2 • y = 0` for every character $y \in \widehat{X}$, so the Heyde
characteristic-function functional equation holds for **arbitrary** Borel probability measures. -/
theorem cantorTwoGroup_charFunFunctionalEq (μ₁ μ₂ : Measure CantorTwoGroup) :
    CharFunFunctionalEq cantorBlockAut μ₁ μ₂ := by
  intro u v
  have hv : v = -v := eq_neg_of_add_eq_zero_left
    (by simpa [two_nsmul] using dualGroup_cantorTwoGroup_two_nsmul v)
  have hav : adjointAut cantorBlockAut v = -adjointAut cantorBlockAut v :=
    eq_neg_of_add_eq_zero_left
      (by simpa [two_nsmul] using dualGroup_cantorTwoGroup_two_nsmul (adjointAut cantorBlockAut v))
  have h1 : u + v = u - v := by rw [sub_eq_add_neg, ← hv]
  have h2 : u + adjointAut cantorBlockAut v = u - adjointAut cantorBlockAut v := by
    rw [sub_eq_add_neg, ← hav]
  rw [h1, h2]

theorem isSymmetricCondDistrib_cantorBlockAut (μ₁ μ₂ : Measure CantorTwoGroup)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsSymmetricCondDistrib (fun p : CantorTwoGroup × CantorTwoGroup ↦ p.1 + cantorBlockAut p.2)
      (fun p : CantorTwoGroup × CantorTwoGroup ↦ p.1 + p.2) (μ₁.prod μ₂) :=
  (isSymmetricCondDistrib_prod_iff cantorBlockAut μ₁ μ₂).mpr
    (cantorTwoGroup_charFunFunctionalEq μ₁ μ₂)

/-- Concrete mixture $\frac{1}{2} m_X + \frac{1}{2} E_0$ on `CantorTwoGroup` having a non-zero
absolutely continuous component with respect to $m_X$ without being a shifted subgroup Haar
distribution. -/
def cantorHalfHaarDirac : Measure CantorTwoGroup :=
  (1 / 2 : ℝ≥0∞) • haarDist CantorTwoGroup + (1 / 2 : ℝ≥0∞) • Measure.dirac 0

lemma cantorHalfHaarDirac_def :
    cantorHalfHaarDirac =
      (1 / 2 : ℝ≥0∞) • haarDist CantorTwoGroup + (1 / 2 : ℝ≥0∞) • Measure.dirac 0 := rfl

instance instIsProbabilityMeasureCantorHalfHaarDirac :
    IsProbabilityMeasure cantorHalfHaarDirac := by
  refine ⟨?_⟩
  simp only [cantorHalfHaarDirac_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

theorem hasNonzeroACPart_cantorHalfHaarDirac :
    HasNonzeroACPart cantorHalfHaarDirac (haarDist CantorTwoGroup) := by
  intro hsing
  have hsing' := hsing.mono (Measure.le_add_right le_rfl :
    (1 / 2 : ℝ≥0∞) • haarDist CantorTwoGroup ≤ cantorHalfHaarDirac) le_rfl
  have hself : haarDist CantorTwoGroup ⟂ₘ haarDist CantorTwoGroup := by
    refine hsing'.mono_ac (fun s hs ↦ ?_) Measure.AbsolutelyContinuous.rfl
    change ((1 / 2 : ℝ≥0∞) • haarDist CantorTwoGroup) s = 0 at hs
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_div, _root_.mul_eq_zero] at hs
    exact hs.resolve_left (by norm_num)
  have h0 := congrArg (fun ν : Measure CantorTwoGroup ↦ ν Set.univ)
    ((Measure.MutuallySingular.self_iff _).mp hself)
  simp at h0

theorem cantorHalfHaarDirac_ne_subgroupHaar_conv_dirac
    (G : AddSubgroup CantorTwoGroup) [CompactSpace G] (x : CantorTwoGroup) :
    cantorHalfHaarDirac ≠ subgroupHaar G ∗ Measure.dirac x := by
  obtain ⟨y, hy0, -⟩ := exists_dualGroup_cantorTwoGroup_ne_zero
  intro heq
  have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • haarDist CantorTwoGroup) :=
    Measure.smul_finite _ (by norm_num)
  have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : CantorTwoGroup)) :=
    Measure.smul_finite _ (by norm_num)
  have hlhs : lcaCharFun cantorHalfHaarDirac y = (1 / 2 : ℂ) := by
    rw [cantorHalfHaarDirac_def, lcaCharFun_add_measure, lcaCharFun_def, lcaCharFun_def,
      integral_smul_measure, integral_smul_measure]
    change ((1 / 2 : ℝ≥0∞).toReal : ℂ) * lcaCharFun (haarDist CantorTwoGroup) y +
        ((1 / 2 : ℝ≥0∞).toReal : ℂ) * lcaCharFun (Measure.dirac 0) y = (1 / 2 : ℂ)
    rw [(lcaCharFun_haarDist CantorTwoGroup y).2 hy0, lcaCharFun_dirac, charPair_zero_left,
      Circle.coe_one, mul_zero, zero_add, mul_one]
    norm_num
  have hrhs_norm : ‖lcaCharFun (subgroupHaar G ∗ Measure.dirac x) y‖ = 0 ∨
      ‖lcaCharFun (subgroupHaar G ∗ Measure.dirac x) y‖ = 1 := by
    rw [lcaCharFun_conv, lcaCharFun_dirac, norm_mul, Circle.norm_coe, mul_one]
    by_cases hyG : y ∈ annihilatorDual G
    · right; rw [(lcaCharFun_subgroupHaar G y).1 hyG, norm_one]
    · left; rw [(lcaCharFun_subgroupHaar G y).2 hyG, norm_zero]
  have hnorm_half : ‖lcaCharFun (subgroupHaar G ∗ Measure.dirac x) y‖ = 1 / 2 := by
    rw [← congrArg (fun ν : Measure CantorTwoGroup ↦ lcaCharFun ν y) heq, hlhs]; norm_num
  rcases hrhs_norm with h0 | h1 <;> linarith

end CantorTwoGroupExample

/-! ### 2. Remark 3.5: Fuchs's Non-Splitting Mixed Group $Y$ & Compact Dual $X$ -/

section FuchsMixedAndCompactGroup

/-- Primes $p > 3$ indexing the torsion subgroup in Remark 3.5 (`main.tex` line 555). -/
abbrev PrimeGtThree : Type := {p : ℕ // p.Prime ∧ 3 < p}

instance instInfinitePrimeGtThree : Infinite PrimeGtThree := by
  have hinf : {n : ℕ | n.Prime ∧ 3 < n}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro a; obtain ⟨p, _, hp⟩ := Nat.exists_infinite_primes (max a 3 + 1)
    exact ⟨p, ⟨hp, by omega⟩, by omega⟩
  exact Infinite.of_injective (fun k : ℕ ↦ (⟨Nat.nth (fun n : ℕ ↦ n.Prime ∧ 3 < n) k,
    Nat.nth_mem_of_infinite hinf k⟩ : PrimeGtThree))
    fun _ _ h ↦ (Nat.nth_strictMono hinf).injective (congrArg Subtype.val h)

/-- Full direct product $\prod_{p > 3} \mathbb{Z}/p\mathbb{Z}$. -/
abbrev ProdZModGtThree : Type := ∀ p : PrimeGtThree, ZMod p.1

/-- Direct sum subgroup $\bigoplus_{p > 3} \mathbb{Z}/p\mathbb{Z} \le \prod_{p > 3}
\mathbb{Z}/p\mathbb{Z}$ consisting of finitely supported tuples. -/
def DirectSumSubgroupGtThree : AddSubgroup ProdZModGtThree where
  carrier := {x : ProdZModGtThree | {p : PrimeGtThree | x p ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset fun p hp ↦ by
    change x p + y p ≠ 0 at hp
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hp (by simp [hnot.1, hnot.2])
  neg_mem' {x} hx := hx.subset fun p hp ↦ by
    change -x p ≠ 0 at hp; simpa [Set.mem_ofPred_eq] using hp

lemma mem_directSumSubgroupGtThree {x : ProdZModGtThree} :
    x ∈ DirectSumSubgroupGtThree ↔ {p : PrimeGtThree | x p ≠ 0}.Finite := Iff.rfl

/-- Single-coordinate embedding into `DirectSumSubgroupGtThree`. -/
def directSumSingle (p : PrimeGtThree) (a : ZMod p.1) : DirectSumSubgroupGtThree :=
  ⟨Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1) p a,
    (Set.finite_singleton p).subset fun q hq ↦ by
      change Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1) p a q ≠ 0 at hq
      by_contra hqp; simp only [Set.mem_singleton_iff] at hqp
      exact hq (Pi.single_eq_of_ne (M := fun q : PrimeGtThree ↦ ZMod q.1) hqp a)⟩

private lemma qgtThree_zsmul_eq_zero_iff {k : ℤ} (hk : k ≠ 0)
    (q : ProdZModGtThree ⧸ DirectSumSubgroupGtThree) : k • q = 0 ↔ q = 0 := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ by rw [hq, smul_zero]⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, mem_directSumSubgroupGtThree] at hq
  rw [QuotientAddGroup.eq_zero_iff, mem_directSumSubgroupGtThree]
  have hB : ({p : PrimeGtThree | p.1 ≤ k.natAbs} : Set PrimeGtThree).Finite :=
    ((Finset.range (k.natAbs + 1)).finite_toSet.preimage Subtype.val_injective.injOn).subset
      fun p hp ↦ by
        simp only [Set.mem_ofPred_eq] at hp
        simp only [Set.mem_preimage, Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le hp
  refine (hq.union hB).subset fun p hp ↦ ?_
  change x p ≠ 0 at hp
  by_cases hpk : k.natAbs < p.1
  · left; change (k • x p) ≠ 0
    have hndvd : ¬ (p.1 : ℤ) ∣ k := fun hdvd ↦
      absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natCast_dvd.mp hdvd)) (not_le_of_gt hpk)
    have hcop : Nat.Coprime p.1 k.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd p.2.1).mpr fun hdvd ↦ hndvd (Int.natCast_dvd.mpr hdvd)
    have hunit : IsUnit (k : ZMod p.1) := (ZMod.isUnit_intCast_iff_isCoprime k p.1).mpr
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop))
    rw [zsmul_eq_mul]; exact fun h0 ↦ hp (hunit.mul_left_eq_zero.mp (by simpa [mul_comm] using h0))
  · right; exact not_lt.mp hpk

private lemma qgtThree_exists_nsmul_eq {n : ℕ} (hn : 0 < n)
    (q : ProdZModGtThree ⧸ DirectSumSubgroupGtThree) :
    ∃ r : ProdZModGtThree ⧸ DirectSumSubgroupGtThree, n • r = q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let invN (p : PrimeGtThree) : ZMod p.1 :=
    if h : n < p.1 then
      (((ZMod.isUnit_iff_coprime n p.1).mpr ((Nat.coprime_comm).mp
        ((Nat.Prime.coprime_iff_not_dvd p.2.1).mpr fun hdvd ↦
          absurd (Nat.le_of_dvd hn hdvd) (not_le_of_gt h)))).unit⁻¹ : (ZMod p.1)ˣ)
    else 0
  refine ⟨QuotientAddGroup.mk (fun p ↦ invN p * x p), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, mem_directSumSubgroupGtThree]
  have hB : ({p : PrimeGtThree | p.1 ≤ n} : Set PrimeGtThree).Finite :=
    ((Finset.range (n + 1)).finite_toSet.preimage Subtype.val_injective.injOn).subset
      fun p hp ↦ by
        simp only [Set.mem_ofPred_eq] at hp
        simp only [Set.mem_preimage, Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le hp
  refine hB.subset fun p hp ↦ ?_
  change -(n • (invN p * x p)) + x p ≠ 0 at hp
  by_contra hlt
  have hpn : n < p.1 := lt_of_not_ge hlt
  have hunit : IsUnit (n : ZMod p.1) := (ZMod.isUnit_iff_coprime n p.1).mpr ((Nat.coprime_comm).mp
    ((Nat.Prime.coprime_iff_not_dvd p.2.1).mpr fun hdvd ↦
      absurd (Nat.le_of_dvd hn hdvd) (not_le_of_gt hpn)))
  have hzp : n • (invN p * x p) = x p := by
    rw [nsmul_eq_mul]
    simp only [invN, hpn, ↓reduceDIte, ← mul_assoc]
    change (hunit.unit : ZMod p.1) * ((hunit.unit⁻¹ : (ZMod p.1)ˣ) : ZMod p.1) * x p = x p
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [hzp, neg_add_cancel] at hp; exact hp rfl

private def qgtThreeBase : ProdZModGtThree ⧸ DirectSumSubgroupGtThree :=
  QuotientAddGroup.mk (fun _ ↦ 1)

private lemma qgtThreeBase_ne_zero : qgtThreeBase ≠ 0 := by
  intro h0
  rw [qgtThreeBase, QuotientAddGroup.eq_zero_iff, mem_directSumSubgroupGtThree] at h0
  have huniv : {p : PrimeGtThree | (1 : ZMod p.1) ≠ 0} = Set.univ := by
    ext p; have _ : NeZero p.1 := ⟨by have := p.2.2; omega⟩
    have _ : Fact (1 < p.1) := ⟨by have := p.2.2; omega⟩; simp
  rw [huniv] at h0; exact Set.infinite_univ h0

/-- Subgroup of $\prod_{p > 3} \mathbb{Z}/p\mathbb{Z}$ (`FuchsMixedGroup`) projecting onto a copy
of $\mathbb{Q}$ modulo $\bigoplus_{p > 3} \mathbb{Z}/p\mathbb{Z}$. -/
def fuchsMixedSubgroup : AddSubgroup ProdZModGtThree where
  carrier := {x : ProdZModGtThree |
    ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℤ) • x - a • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree}
  zero_mem' := ⟨0, 1, one_pos, by simp [DirectSumSubgroupGtThree.zero_mem]⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨a₁, b₁, hb₁, eq₁⟩; rcases hy with ⟨a₂, b₂, hb₂, eq₂⟩
    refine ⟨b₂ * a₁ + b₁ * a₂, b₁ * b₂, Nat.mul_pos hb₁ hb₂, ?_⟩
    have heq : (b₂ : ℤ) • ((b₁ : ℤ) • x - a₁ • (fun _ ↦ 1)) +
        (b₁ : ℤ) • ((b₂ : ℤ) • y - a₂ • (fun _ ↦ 1)) =
        ((b₁ * b₂ : ℕ) : ℤ) • (x + y) -
          ((b₂ : ℤ) * a₁ + (b₁ : ℤ) * a₂) • (fun _ ↦ 1) := by
      push_cast; simp only [smul_sub, smul_add, smul_smul, add_smul]
      rw [mul_comm (b₂ : ℤ) (b₁ : ℤ)]; abel
    rw [← heq]
    exact DirectSumSubgroupGtThree.add_mem (DirectSumSubgroupGtThree.zsmul_mem eq₁ _)
      (DirectSumSubgroupGtThree.zsmul_mem eq₂ _)
  neg_mem' {x} hx := by
    rcases hx with ⟨a, b, hb, eq⟩
    refine ⟨-a, b, hb, ?_⟩
    have heq : -((b : ℤ) • x - a • (fun _ ↦ 1)) = (b : ℤ) • (-x) - (-a) • (fun _ ↦ 1) := by
      simp only [smul_neg, neg_smul, neg_sub]; abel
    rw [← heq]; exact DirectSumSubgroupGtThree.neg_mem eq

/-- Fuchs's countable discrete mixed Abelian group $Y \le \prod_{p > 3} \mathbb{Z}/p\mathbb{Z}$
(`main.tex` line 557) with torsion subgroup $\bigoplus_{p > 3} \mathbb{Z}/p\mathbb{Z}$ and
quotient $Y / b_Y \simeq \mathbb{Q}$. -/
abbrev FuchsMixedGroup : Type := ↥fuchsMixedSubgroup

instance instTopologicalSpaceFuchsMixedGroup : TopologicalSpace FuchsMixedGroup := ⊥
instance instDiscreteTopologyFuchsMixedGroup : DiscreteTopology FuchsMixedGroup := ⟨rfl⟩
instance instIsTopologicalAddGroupFuchsMixedGroup : IsTopologicalAddGroup FuchsMixedGroup :=
  inferInstance

lemma fuchs_witness_unique (y : FuchsMixedGroup) {a₁ a₂ : ℤ} {b₁ b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h₁ : (b₁ : ℤ) • y.1 - a₁ • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree)
    (h₂ : (b₂ : ℤ) • y.1 - a₂ • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree) :
    (a₁ : ℚ) / (b₁ : ℚ) = (a₂ : ℚ) / (b₂ : ℚ) := by
  have hmk (a : ℤ) (b : ℕ) (h : (b : ℤ) • y.1 - a • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree) :
      (b : ℤ) • QuotientAddGroup.mk y.1 = a • qgtThreeBase := by
    have h0 := (QuotientAddGroup.eq_zero_iff _).mpr h
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul] at h0
    exact sub_eq_zero.mp h0
  have hcross : ((b₂ : ℤ) * a₁ - (b₁ : ℤ) * a₂) • qgtThreeBase = 0 := by
    calc ((b₂ : ℤ) * a₁ - (b₁ : ℤ) * a₂) • qgtThreeBase
        = (b₂ : ℤ) • (a₁ • qgtThreeBase) - (b₁ : ℤ) • (a₂ • qgtThreeBase) := by
            rw [sub_smul, smul_smul, smul_smul]
      _ = (b₂ : ℤ) • ((b₁ : ℤ) • QuotientAddGroup.mk y.1) -
            (b₁ : ℤ) • ((b₂ : ℤ) • QuotientAddGroup.mk y.1) := by rw [hmk _ _ h₁, hmk _ _ h₂]
      _ = 0 := by rw [smul_smul, smul_smul, mul_comm (b₂ : ℤ) (b₁ : ℤ), sub_self]
  have hcoeff : (b₂ : ℤ) * a₁ - (b₁ : ℤ) * a₂ = 0 := by
    by_contra hne
    exact qgtThreeBase_ne_zero ((qgtThree_zsmul_eq_zero_iff hne qgtThreeBase).mp hcross)
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hb₁.ne') (Nat.cast_ne_zero.mpr hb₂.ne')]
  exact_mod_cast (by linarith [sub_eq_zero.mp hcoeff] : a₁ * (b₂ : ℤ) = a₂ * (b₁ : ℤ))

/-- Canonical projection $Y \to \mathbb{Q}$ of `FuchsMixedGroup` modulo its torsion subgroup. -/
noncomputable def fuchsProjRat : FuchsMixedGroup →+ ℚ where
  toFun y := by classical exact (y.2.choose : ℚ) / (y.2.choose_spec.choose : ℚ)
  map_zero' := by
    classical
    have hmem0 : ((1 : ℕ) : ℤ) • (0 : FuchsMixedGroup).1 - (0 : ℤ) • (fun _ ↦ 1) ∈
        DirectSumSubgroupGtThree := by
      change ((1 : ℕ) : ℤ) • (0 : ProdZModGtThree) - (0 : ℤ) • (fun _ ↦ 1) ∈
        DirectSumSubgroupGtThree
      rw [smul_zero, zero_smul, sub_zero]; exact DirectSumSubgroupGtThree.zero_mem
    have h0 := fuchs_witness_unique 0 (0 : FuchsMixedGroup).2.choose_spec.choose_spec.1 one_pos
      (0 : FuchsMixedGroup).2.choose_spec.choose_spec.2 hmem0
    simpa using h0
  map_add' y₁ y₂ := by
    classical
    rcases y₁.2 with ⟨a₁, b₁, hb₁, eq₁⟩; rcases y₂.2 with ⟨a₂, b₂, hb₂, eq₂⟩
    have h1 := fuchs_witness_unique y₁ y₁.2.choose_spec.choose_spec.1 hb₁
      y₁.2.choose_spec.choose_spec.2 eq₁
    have h2 := fuchs_witness_unique y₂ y₂.2.choose_spec.choose_spec.1 hb₂
      y₂.2.choose_spec.choose_spec.2 eq₂
    have eq_sum : ((b₁ * b₂ : ℕ) : ℤ) • (y₁ + y₂).1 -
        ((b₂ : ℤ) * a₁ + (b₁ : ℤ) * a₂) • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree := by
      have heq : (b₂ : ℤ) • ((b₁ : ℤ) • y₁.1 - a₁ • (fun _ ↦ 1)) +
          (b₁ : ℤ) • ((b₂ : ℤ) • y₂.1 - a₂ • (fun _ ↦ 1)) =
          ((b₁ * b₂ : ℕ) : ℤ) • (y₁ + y₂).1 - ((b₂ : ℤ) * a₁ + (b₁ : ℤ) * a₂) • (fun _ ↦ 1) := by
        change (b₂ : ℤ) • ((b₁ : ℤ) • y₁.1 - a₁ • (fun _ ↦ 1)) +
          (b₁ : ℤ) • ((b₂ : ℤ) • y₂.1 - a₂ • (fun _ ↦ 1)) = _
        push_cast; simp only [smul_sub, smul_add, smul_smul, add_smul]
        rw [mul_comm (b₂ : ℤ) (b₁ : ℤ)]; abel
      rw [← heq]
      exact DirectSumSubgroupGtThree.add_mem (DirectSumSubgroupGtThree.zsmul_mem eq₁ _)
        (DirectSumSubgroupGtThree.zsmul_mem eq₂ _)
    have h12 := fuchs_witness_unique (y₁ + y₂) (y₁ + y₂).2.choose_spec.choose_spec.1
      (Nat.mul_pos hb₁ hb₂) (y₁ + y₂).2.choose_spec.choose_spec.2 eq_sum
    change ((y₁ + y₂).2.choose : ℚ) / ((y₁ + y₂).2.choose_spec.choose : ℚ) =
      ((y₁.2.choose : ℚ) / (y₁.2.choose_spec.choose : ℚ)) +
        ((y₂.2.choose : ℚ) / (y₂.2.choose_spec.choose : ℚ))
    rw [h12, h1, h2]
    have hb₁Q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
    have hb₂Q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
    push_cast; field_simp [hb₁Q, hb₂Q]

lemma fuchsProjRat_apply (y : FuchsMixedGroup) {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hy : (b : ℤ) • y.1 - a • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree) :
    fuchsProjRat y = (a : ℚ) / (b : ℚ) := by
  classical
  exact fuchs_witness_unique y y.2.choose_spec.choose_spec.1 hb y.2.choose_spec.choose_spec.2 hy

lemma fuchsProjRat_surjective : Surjective fuchsProjRat := fun (r : ℚ) ↦ by
  obtain ⟨q, hq⟩ := qgtThree_exists_nsmul_eq r.pos (r.num • qgtThreeBase)
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q
  have hx_mem' : (r.den : ℤ) • x - r.num • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul,
      QuotientAddGroup.mk_zsmul, hx]
    change (r.den : ℤ) • q - r.num • qgtThreeBase = 0
    have hq' : (r.den : ℤ) • q = r.num • qgtThreeBase := by
      have h' : r.den • q = r.num • qgtThreeBase := hq
      simpa [natCast_zsmul] using h'
    rw [hq', sub_self]
  refine ⟨⟨x, ⟨r.num, r.den, r.pos, hx_mem'⟩⟩, ?_⟩
  rw [fuchsProjRat_apply ⟨x, ⟨r.num, r.den, r.pos, hx_mem'⟩⟩ r.pos hx_mem']
  exact Rat.num_div_den r

lemma mem_torsion_fuchsMixedGroup_iff (y : FuchsMixedGroup) :
    y ∈ AddCommGroup.torsion FuchsMixedGroup ↔ y.1 ∈ DirectSumSubgroupGtThree := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
    have hproj0 : fuchsProjRat y = 0 := by
      have h1 : (n : ℚ) * fuchsProjRat y = 0 := by
        simpa [nsmul_eq_mul, map_nsmul] using congrArg fuchsProjRat hny
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    rcases y.2 with ⟨a, b, hb, hy_mem⟩
    rw [fuchsProjRat_apply y hb hy_mem] at hproj0
    have ha0 : a = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp hproj0).resolve_right (Nat.cast_ne_zero.mpr hb.ne')
    rw [ha0, zero_smul, sub_zero] at hy_mem
    have hmk0 : (b : ℤ) • QuotientAddGroup.mk (s := DirectSumSubgroupGtThree) y.1 = 0 := by
      rw [← QuotientAddGroup.mk_zsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr hy_mem
    exact (QuotientAddGroup.eq_zero_iff y.1).mp
      ((qgtThree_zsmul_eq_zero_iff (Int.ofNat_ne_zero.mpr hb.ne') _).mp hmk0)
  · rw [mem_directSumSubgroupGtThree] at hy
    let S := hy.toFinset
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨∏ p ∈ S, p.1, Finset.prod_pos fun p _ ↦ p.2.1.pos, Subtype.ext (funext fun p ↦ ?_)⟩
    by_cases hp : p ∈ S
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun p : PrimeGtThree ↦ p.1) hp
      change (∏ q ∈ S, q.1) • y.1 p = 0
      rw [hc, mul_comm, mul_smul, show p.1 • y.1 p = 0 by simp [nsmul_eq_mul], smul_zero]
    · have hy0 : y.1 p = 0 := by by_contra hne; exact hp (hy.mem_toFinset.mpr hne)
      change (∏ q ∈ S, q.1) • y.1 p = 0; rw [hy0, smul_zero]

lemma ker_fuchsProjRat : fuchsProjRat.ker = AddCommGroup.torsion FuchsMixedGroup := by
  ext y; rw [AddMonoidHom.mem_ker, mem_torsion_fuchsMixedGroup_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    have hmem : (1 : ℤ) • y.1 - (0 : ℤ) • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree := by simpa using h
    rw [fuchsProjRat_apply y one_pos hmem]; simp⟩
  rcases y.2 with ⟨a, b, hb, hy_mem⟩
  rw [fuchsProjRat_apply y hb hy_mem] at h
  have ha0 : a = 0 := by
    exact_mod_cast (div_eq_zero_iff.mp h).resolve_right (Nat.cast_ne_zero.mpr hb.ne')
  rw [ha0, zero_smul, sub_zero] at hy_mem
  have hmk0 : (b : ℤ) • QuotientAddGroup.mk (s := DirectSumSubgroupGtThree) y.1 = 0 := by
    rw [← QuotientAddGroup.mk_zsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr hy_mem
  exact (QuotientAddGroup.eq_zero_iff y.1).mp
    ((qgtThree_zsmul_eq_zero_iff (Int.ofNat_ne_zero.mpr hb.ne') _).mp hmk0)

instance instCountableFuchsMixedGroup : Countable FuchsMixedGroup := by
  classical
  have _ (p : PrimeGtThree) : Countable (ZMod p.1) := by
    have _ : NeZero p.1 := ⟨by have := p.2.2; omega⟩
    exact inferInstance
  have _ : Countable DirectSumSubgroupGtThree := countable_finSupportedPi
  have hsec := fuchsProjRat_surjective
  let s : ℚ → FuchsMixedGroup := fun r ↦ (hsec r).choose
  let emb : FuchsMixedGroup → ℚ × DirectSumSubgroupGtThree := fun y ↦
    (fuchsProjRat y, ⟨(y - s (fuchsProjRat y)).1, by
      rw [← mem_torsion_fuchsMixedGroup_iff, ← ker_fuchsProjRat, AddMonoidHom.mem_ker,
        map_sub, (hsec (fuchsProjRat y)).choose_spec, sub_self]⟩)
  refine Function.Injective.countable (f := emb) fun y₁ y₂ h ↦ ?_
  have hr : fuchsProjRat y₁ = fuchsProjRat y₂ := congrArg Prod.fst h
  have hsub : y₁ - s (fuchsProjRat y₁) = y₂ - s (fuchsProjRat y₂) :=
    Subtype.ext (congrArg (fun p ↦ p.2.1) h)
  rw [hr] at hsub; exact sub_left_inj.mp hsub

instance instSecondCountableTopologyFuchsMixedGroup : SecondCountableTopology FuchsMixedGroup :=
  secondCountableTopology_of_countable_discrete

/-- The torsion subgroup of `FuchsMixedGroup` is isomorphic to `DirectSumSubgroupGtThree`
($\bigoplus_{p > 3} \mathbb{Z}/p\mathbb{Z}$). -/
def fuchsTorsionEquiv : AddCommGroup.torsion FuchsMixedGroup ≃+ DirectSumSubgroupGtThree where
  toFun y := ⟨y.1.1, (mem_torsion_fuchsMixedGroup_iff y.1).mp y.2⟩
  invFun x := ⟨⟨x.1, ⟨0, 1, one_pos, by simp [x.2]⟩⟩,
    (mem_torsion_fuchsMixedGroup_iff _).mpr x.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The quotient `FuchsMixedGroup ⧸ AddCommGroup.torsion FuchsMixedGroup` is isomorphic to
$\mathbb{Q}$. -/
def fuchsQuotientTorsionEquiv :
    (FuchsMixedGroup ⧸ AddCommGroup.torsion FuchsMixedGroup) ≃+ ℚ :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_fuchsProjRat.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective fuchsProjRat fuchsProjRat_surjective)

/-- **Non-splitting of `FuchsMixedGroup`** (`main.tex` line 557): `FuchsMixedGroup` is not
isomorphic to $T \times F$ for any torsion group $T$ and torsion-free group $F$. -/
theorem not_exists_fuchsMixedGroup_addEquiv_prod :
    ¬ ∃ (T F : Type) (_ : AddCommGroup T) (_ : AddCommGroup F),
      AddCommGroup.torsion T = ⊤ ∧ AddCommGroup.torsion F = ⊥ ∧
      Nonempty (FuchsMixedGroup ≃+ T × F) := by
  rintro ⟨T, F, _, _, hT_tor, hF_tf, ⟨e⟩⟩
  let jHom : F →+ ℚ :=
    { toFun := fun f ↦ fuchsProjRat (e.symm (0, f))
      map_zero' := by change fuchsProjRat (e.symm (0 : T × F)) = 0; rw [map_zero, map_zero]
      map_add' := fun f₁ f₂ ↦ by
        rw [show ((0 : T), f₁ + f₂) = (0, f₁) + (0, f₂) from by simp, map_add, map_add] }
  have hj_bij : Bijective jHom := by
    refine ⟨fun f₁ f₂ hf ↦ ?_, fun q ↦ ?_⟩
    · have hker : e.symm (0, f₁ - f₂) ∈ fuchsProjRat.ker := by
        change fuchsProjRat (e.symm (0, f₁ - f₂)) = 0
        rw [show ((0 : T), f₁ - f₂) = (0, f₁) - (0, f₂) from by simp, map_sub, map_sub,
          sub_eq_zero]
        exact hf
      rw [ker_fuchsProjRat] at hker
      obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hker
      have htor : n • ((0 : T), f₁ - f₂) = 0 := by simpa [map_nsmul] using congrArg e hny
      have hf_tor : f₁ - f₂ ∈ AddCommGroup.torsion F :=
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, congrArg Prod.snd htor⟩
      rw [hF_tf, AddSubgroup.mem_bot] at hf_tor; exact sub_eq_zero.mp hf_tor
    · obtain ⟨y, rfl⟩ := fuchsProjRat_surjective q
      refine ⟨(e y).2, ?_⟩
      obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
        (show (e y).1 ∈ AddCommGroup.torsion T by rw [hT_tor]; trivial)
      have ht0 : e.symm ((e y).1, 0) ∈ fuchsProjRat.ker := by
        rw [ker_fuchsProjRat]
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨n, hn, by
            rw [← map_nsmul]
            change e.symm (n • (e y).1, n • (0 : F)) = 0
            rw [hnt, smul_zero]
            exact map_zero e.symm⟩
      have hsplit : y = e.symm ((e y).1, 0) + e.symm (0, (e y).2) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, e.symm_apply_apply]
      change fuchsProjRat (e.symm (0, (e y).2)) = fuchsProjRat y
      conv_rhs => rw [hsplit, map_add, AddMonoidHom.mem_ker.mp ht0, zero_add]
  let j : F ≃+ ℚ := AddEquiv.ofBijective jHom hj_bij
  let s : ℚ →+ FuchsMixedGroup :=
    { toFun := fun q ↦ e.symm (0, j.symm q)
      map_zero' := by change e.symm (0, j.symm 0) = 0; rw [map_zero]; exact map_zero e.symm
      map_add' := fun q₁ q₂ ↦ by
        rw [map_add, show ((0 : T), j.symm q₁ + j.symm q₂) = (0, j.symm q₁) + (0, j.symm q₂)
          from by simp, map_add] }
  have h1_mem : (fun _ : PrimeGtThree ↦ (1 : ZMod _)) ∈ fuchsMixedSubgroup :=
    ⟨1, 1, one_pos, by simp [DirectSumSubgroupGtThree.zero_mem]⟩
  let y₁ : FuchsMixedGroup := ⟨fun _ ↦ 1, h1_mem⟩
  have hdiff_ker : s 1 - y₁ ∈ fuchsProjRat.ker := by
    have h1_ds : (1 : ℤ) • y₁.1 - (1 : ℤ) • (fun _ ↦ 1) ∈ DirectSumSubgroupGtThree := by
      change (1 : ℤ) • (fun _ : PrimeGtThree ↦ (1 : ZMod _)) - (1 : ℤ) • (fun _ ↦ 1) ∈
        DirectSumSubgroupGtThree
      rw [sub_self]; exact DirectSumSubgroupGtThree.zero_mem
    rw [AddMonoidHom.mem_ker, map_sub, show fuchsProjRat (s 1) = 1 from j.apply_symm_apply 1,
      fuchsProjRat_apply y₁ one_pos h1_ds]
    norm_num
  rw [ker_fuchsProjRat, mem_torsion_fuchsMixedGroup_iff, mem_directSumSubgroupGtThree] at hdiff_ker
  let S := hdiff_ker.toFinset
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 (S.sup Subtype.val) + 1)
  let pStar : PrimeGtThree := ⟨p, hp_prime, by omega⟩
  have hu_eq_one : (s 1).1 pStar = 1 := by
    by_contra hne
    have hmem : pStar ∈ S := hdiff_ker.mem_toFinset.mpr (sub_ne_zero.mpr hne)
    have hle := Finset.le_sup (f := Subtype.val) hmem
    change p ≤ S.sup Subtype.val at hle; omega
  have hmul_s : p • s (1 / (p : ℚ)) = s 1 := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]
  have hcoord := congrFun (congrArg Subtype.val hmul_s) pStar
  change p • (s (1 / (p : ℚ))).1 pStar = (s 1).1 pStar at hcoord
  rw [hu_eq_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hcoord
  have _ : Fact (1 < pStar.1) := ⟨by change 1 < p; omega⟩
  exact zero_ne_one hcoord

/-- Compact second-countable dual group $X = \widehat{Y}$ of `FuchsMixedGroup` (`main.tex` line
558). -/
abbrev FuchsCompactGroup : Type := DualGroup FuchsMixedGroup

instance instCompactSpaceFuchsCompactGroup : CompactSpace FuchsCompactGroup :=
  compactSpace_dualGroup_of_discrete

instance instPolishSpaceFuchsCompactGroup : PolishSpace FuchsCompactGroup :=
  instPolishSpaceDualGroup FuchsMixedGroup

instance instTopologicalSpaceDirectSumSubgroupGtThree :
    TopologicalSpace DirectSumSubgroupGtThree := ⊥

instance instDiscreteTopologyDirectSumSubgroupGtThree :
    DiscreteTopology DirectSumSubgroupGtThree := ⟨rfl⟩

lemma addCircle_zmod_add_compat (p : ℕ) (hp : 0 < p) (a b c : ZMod p) :
    -(((c.val * (a + b).val : ℕ) : ℝ) / (p : ℝ)) +
      (((c.val * a.val : ℕ) : ℝ) / (p : ℝ) + ((c.val * b.val : ℕ) : ℝ) / (p : ℝ)) ∈
      AddSubgroup.zmultiples (1 : ℝ) := by
  have _ : NeZero p := ⟨hp.ne'⟩
  have hle : p * ((a.val + b.val) / p) ≤ a.val + b.val := Nat.mul_div_le _ _
  have hmod : (a + b).val = a.val + b.val - p * ((a.val + b.val) / p) := by
    rw [ZMod.val_add]
    have := Nat.div_add_mod (a.val + b.val) p; omega
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨((c.val * ((a.val + b.val) / p) : ℕ) : ℤ), ?_⟩
  have hzsmul : (((c.val * ((a.val + b.val) / p) : ℕ) : ℤ) • (1 : ℝ)) =
      ((c.val * ((a.val + b.val) / p) : ℕ) : ℝ) := by
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [hzsmul, hmod]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]
  push_cast; field_simp [hpR]; ring

lemma fuchsDualProdZMod_exists_lift (χ : DualGroup DirectSumSubgroupGtThree)
    (p : PrimeGtThree) :
    ∃ a : ZMod p.1,
      charPair (directSumSingle p 1) χ =
        AddCircle.toCircle ((a.val / (p.1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  have hep_ord : p.1 • directSumSingle p 1 = 0 := by
    apply Subtype.ext; ext q
    change p.1 • Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1) p (1 : ZMod p.1) q = 0
    by_cases hqp : q = p
    · subst hqp; simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne (M := fun q : PrimeGtThree ↦ ZMod q.1) hqp]
  have hpow : charPair (directSumSingle p 1) χ ^ p.1 = 1 := by
    rw [← charPair_nsmul_left, hep_ord, charPair_zero_left]
  let w := (AddCircle.homeomorphCircle one_ne_zero).symm (charPair (directSumSingle p 1) χ)
  have hw_ord : p.1 • w = 0 := by
    have hcw : AddCircle.toCircle w = charPair (directSumSingle p 1) χ := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_nsmul, hcw, AddCircle.toCircle_zero, hpow]
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective w
  rw [← hr, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hw_ord
  obtain ⟨k, hk⟩ := hw_ord
  have hk' : (k : ℝ) = (p.1 : ℝ) * r := by
    have h1 : (k : ℤ) • (1 : ℝ) = (p.1 : ℕ) • r := hk
    simpa [zsmul_eq_mul, nsmul_eq_mul] using h1
  refine ⟨(k : ZMod p.1), ?_⟩
  have hpR : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.1.ne_zero
  have hr_eq : r = (k : ℝ) / (p.1 : ℝ) := by field_simp [hpR]; linarith [hk']
  have hval_mk : (((k : ZMod p.1).val : ℝ) / (p.1 : ℝ) : AddCircle (1 : ℝ)) =
      (r : AddCircle (1 : ℝ)) := by
    have _ : NeZero p.1 := ⟨p.2.1.ne_zero⟩
    have hval : ((k : ZMod p.1).val : ℤ) = k % (p.1 : ℤ) := ZMod.val_intCast k
    rw [hr_eq, QuotientAddGroup.eq]
    refine ⟨k / (p.1 : ℤ), ?_⟩
    have hzsmul : (k / (p.1 : ℤ) : ℤ) • (1 : ℝ) = ((k / (p.1 : ℤ) : ℤ) : ℝ) := by
      simp [zsmul_eq_mul]
    have hvalR : (((k : ZMod p.1).val : ℕ) : ℝ) = ((k % (p.1 : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hval
    have hd : k % (p.1 : ℤ) = k - (p.1 : ℤ) * (k / (p.1 : ℤ)) :=
      eq_sub_of_add_eq' (Int.mul_ediv_add_emod k p.1)
    change (k / (p.1 : ℤ) : ℤ) • (1 : ℝ) =
      -(((k : ZMod p.1).val : ℝ) / (p.1 : ℝ)) + (k : ℝ) / (p.1 : ℝ)
    rw [hzsmul, hvalR, hd]; push_cast; field_simp [hpR]; ring
  rw [hval_mk, hr, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _).symm

/-- Pontryagin dual isomorphism $\widehat{\bigoplus_{p > 3} \mathbb{Z}/p\mathbb{Z}} \simeq
\prod_{p > 3} \mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def dualDirectSumGtThreeEquiv :
    DualGroup DirectSumSubgroupGtThree ≃ₜ+ ProdZModGtThree := by
  classical
  let _ (p : PrimeGtThree) : CompactSpace (ZMod p.1) := by
    let _ : NeZero p.1 := ⟨p.2.1.ne_zero⟩
    exact Finite.compactSpace
  let toDualFun : ProdZModGtThree → DirectSumSubgroupGtThree → Circle := fun z x ↦
    AddCircle.toCircle
      ((∑ p ∈ (mem_directSumSubgroupGtThree.mp x.2).toFinset,
        ((z p).val * (x.1 p).val : ℕ) / (p.1 : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have htoDual_indep : ∀ (z : ProdZModGtThree) (x : DirectSumSubgroupGtThree)
      (S : Finset PrimeGtThree), (mem_directSumSubgroupGtThree.mp x.2).toFinset ⊆ S →
      toDualFun z x = AddCircle.toCircle
        ((∑ p ∈ S, ((z p).val * (x.1 p).val : ℕ) / (p.1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    intro z x S hS; dsimp only [toDualFun]; congr 2; rw [← Finset.sum_subset hS]
    intro p _ hpS
    have hx0 : x.1 p = 0 := by
      by_contra hne; exact hpS ((mem_directSumSubgroupGtThree.mp x.2).mem_toFinset.mpr hne)
    simp [hx0]
  let toDual : ProdZModGtThree →+ DualGroup DirectSumSubgroupGtThree :=
    { toFun := fun z ↦ Additive.ofMul
        { toFun := fun x ↦ toDualFun z (Multiplicative.toAdd x)
          map_one' := by simp [toDualFun]
          map_mul' := fun x₁ x₂ ↦ by
            let a := Multiplicative.toAdd x₁; let b := Multiplicative.toAdd x₂
            let S := (mem_directSumSubgroupGtThree.mp a.2).toFinset ∪
              (mem_directSumSubgroupGtThree.mp b.2).toFinset ∪
              (mem_directSumSubgroupGtThree.mp (a + b).2).toFinset
            change toDualFun z (a + b) = toDualFun z a * toDualFun z b
            rw [htoDual_indep z (a + b) S Finset.subset_union_right,
              htoDual_indep z a S (Finset.subset_union_left.trans Finset.subset_union_left),
              htoDual_indep z b S (Finset.subset_union_right.trans Finset.subset_union_left),
              ← AddCircle.toCircle_add, ← QuotientAddGroup.mk_add]
            congr 1; rw [QuotientAddGroup.eq, ← Finset.sum_add_distrib]
            change -(∑ p ∈ S, _) + ∑ p ∈ S, _ ∈ AddSubgroup.zmultiples (1 : ℝ)
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact AddSubgroup.sum_mem _ fun p _ ↦ by
              simpa [Nat.cast_mul] using
                addCircle_zmod_add_compat p.1 p.2.1.pos (a.1 p) (b.1 p) (z p)
          continuous_toFun := continuous_of_discreteTopology }
      map_zero' := dualGroup_ext fun x ↦ by change toDualFun 0 x = 1; simp [toDualFun]
      map_add' := fun z₁ z₂ ↦ dualGroup_ext fun x ↦ by
        let S := (mem_directSumSubgroupGtThree.mp x.2).toFinset
        change toDualFun (z₁ + z₂) x = toDualFun z₁ x * toDualFun z₂ x
        rw [htoDual_indep (z₁ + z₂) x S (Subset.refl _), htoDual_indep z₁ x S (Subset.refl _),
          htoDual_indep z₂ x S (Subset.refl _), ← AddCircle.toCircle_add, ← QuotientAddGroup.mk_add]
        congr 1; rw [QuotientAddGroup.eq, ← Finset.sum_add_distrib]
        change -(∑ p ∈ S, _) + ∑ p ∈ S, _ ∈ AddSubgroup.zmultiples (1 : ℝ)
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact AddSubgroup.sum_mem _ fun p _ ↦ by
          simpa [Nat.cast_mul, mul_comm] using
            addCircle_zmod_add_compat p.1 p.2.1.pos (z₁ p) (z₂ p) (x.1 p) }
  have h_eval (z : ProdZModGtThree) (p : PrimeGtThree) :
      charPair (directSumSingle p 1) (toDual z) =
        AddCircle.toCircle (((z p).val / (p.1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    change toDualFun z (directSumSingle p 1) = _
    rw [htoDual_indep z _ {p} (fun q hq ↦ by
      rw [Set.Finite.mem_toFinset] at hq
      change Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1) p (1 : ZMod p.1) q ≠ 0 at hq
      by_contra hqp; simp only [Finset.mem_singleton] at hqp
      exact hq (Pi.single_eq_of_ne (M := fun q : PrimeGtThree ↦ ZMod q.1) hqp 1))]
    have _ : NeZero p.1 := ⟨by have := p.2.2; omega⟩
    have _ : Fact (1 < p.1) := ⟨by have := p.2.2; omega⟩
    have h1val : (1 : ZMod p.1).val = 1 := ZMod.val_one p.1
    have hsing : (directSumSingle p 1).1 p = (1 : ZMod p.1) := by
      change Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1) p (1 : ZMod p.1) p = 1
      exact Pi.single_eq_same (M := fun q : PrimeGtThree ↦ ZMod q.1) p (1 : ZMod p.1)
    rw [Finset.sum_singleton, hsing, h1val, mul_one]
  have htoDual_cont : Continuous toDual := by
    let ePW := PontryaginDual.discretePointwiseEquiv (Multiplicative DirectSumSubgroupGtThree)
    let fPW : ProdZModGtThree →
        TopologicalGroup.PointwiseCharacterGroup (Multiplicative DirectSumSubgroupGtThree) :=
      fun z ↦ ePW (Additive.toMul (toDual z))
    have hfPW_cont : Continuous fPW := Continuous.subtype_mk
      (PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x ↦ by
        change Continuous fun z : ProdZModGtThree ↦ toDualFun z (Multiplicative.toAdd x)
        refine AddCircle.continuous_toCircle.comp (QuotientAddGroup.continuous_mk.comp ?_)
        let S := (mem_directSumSubgroupGtThree.mp (Multiplicative.toAdd x).2).toFinset
        change Continuous fun z : ProdZModGtThree ↦
          ∑ p ∈ S, ((z p).val * ((Multiplicative.toAdd x).1 p).val : ℕ) / (p.1 : ℝ)
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert p s hps ih =>
          simp only [Finset.sum_insert hps]
          refine Continuous.add ?_ ih
          exact (continuous_of_discreteTopology (f := fun a : ZMod p.1 ↦
            ((a.val * ((Multiplicative.toAdd x).1 p).val : ℕ) : ℝ) / (p.1 : ℝ))).comp
            (continuous_apply p)) _
    rw [show toDual = fun z ↦ Additive.ofMul (ePW.symm (fPW z)) from funext fun _ ↦ by simp [fPW]]
    exact continuous_ofMul.comp (ePW.symm.continuous.comp hfPW_cont)
  have htoDual_bij : Bijective toDual := by
    refine ⟨fun z₁ z₂ h ↦ funext fun p ↦ ?_, fun χ ↦ ?_⟩
    · have h1 := congrArg (charPair (directSumSingle p 1)) h
      rw [h_eval z₁ p, h_eval z₂ p] at h1
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp (AddCircle.injective_toCircle one_ne_zero h1)
      have hk' : (k : ℝ) = -(((z₁ p).val : ℝ) / (p.1 : ℝ)) + ((z₂ p).val : ℝ) / (p.1 : ℝ) := by
        have h' : (k : ℤ) • (1 : ℝ) = -(((z₁ p).val : ℝ) / (p.1 : ℝ)) +
            ((z₂ p).val : ℝ) / (p.1 : ℝ) := hk
        simpa [zsmul_eq_mul, mul_one] using h'
      have _ : NeZero p.1 := ⟨p.2.1.ne_zero⟩
      have hpR : (0 : ℝ) < p.1 := Nat.cast_pos.mpr p.2.1.pos
      have hk_int : k * (p.1 : ℤ) = ((z₂ p).val : ℤ) - ((z₁ p).val : ℤ) := by
        exact_mod_cast (by field_simp [hpR.ne'] at hk'; linarith :
          (k : ℝ) * (p.1 : ℝ) = ((z₂ p).val : ℝ) - ((z₁ p).val : ℝ))
      have hlt1 := ZMod.val_lt (z₁ p); have hlt2 := ZMod.val_lt (z₂ p)
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul] at hk_int
      exact ZMod.val_injective p.1 (by omega)
    · choose z hz using fun p : PrimeGtThree ↦ fuchsDualProdZMod_exists_lift χ p
      refine ⟨z, dualGroup_ext fun x ↦ ?_⟩
      let S := (mem_directSumSubgroupGtThree.mp x.2).toFinset
      have hx_sum : x = ∑ p ∈ S, (x.1 p).val • directSumSingle p 1 := by
        apply Subtype.ext; ext q
        change x.1 q = (DirectSumSubgroupGtThree.subtype
          (∑ p ∈ S, (x.1 p).val • directSumSingle p 1)) q
        rw [map_sum]
        simp only [Finset.sum_apply, AddSubgroup.coe_subtype, AddSubgroup.coe_nsmul]
        by_cases hq : q ∈ S
        · have _ : NeZero q.1 := ⟨q.2.1.ne_zero⟩
          rw [Finset.sum_eq_single q]
          · change x.1 q = (x.1 q).val • Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1)
              q (1 : ZMod q.1) q
            rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          · intro p _ hpq
            change (x.1 p).val • Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1)
              p (1 : ZMod p.1) q = 0
            rw [Pi.single_eq_of_ne (M := fun q : PrimeGtThree ↦ ZMod q.1) (Ne.symm hpq),
              smul_zero]
          · intro hnq; exact absurd hq hnq
        · rw [Finset.sum_eq_zero]
          · by_contra hne; exact hq ((mem_directSumSubgroupGtThree.mp x.2).mem_toFinset.mpr hne)
          · intro p hp
            change (x.1 p).val • Pi.single (M := fun q : PrimeGtThree ↦ ZMod q.1)
              p (1 : ZMod p.1) q = 0
            rw [Pi.single_eq_of_ne (M := fun q : PrimeGtThree ↦ ZMod q.1)
              (show q ≠ p from fun h ↦ hq (h ▸ hp)), smul_zero]
      have hchar_ep (y : DualGroup DirectSumSubgroupGtThree) :
          charPair x y = ∏ p ∈ S, (charPair (directSumSingle p 1) y) ^ (x.1 p).val := by
        conv_lhs => rw [hx_sum]
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.sum_insert hps, Finset.prod_insert hps, charPair_add_left,
            charPair_nsmul_left, ih]
      rw [hchar_ep (toDual z), hchar_ep χ]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [h_eval z p, hz p]
  let eAdd := AddEquiv.ofBijective toDual htoDual_bij
  exact
    ({ eAdd.symm with
        continuous_toFun :=
          (htoDual_cont.homeoOfEquivCompactToT2 (f := eAdd.toEquiv)).symm.continuous
        continuous_invFun := htoDual_cont } :
      DualGroup DirectSumSubgroupGtThree ≃ₜ+ ProdZModGtThree)

/-- Restriction of an additive group isomorphism to torsion subgroups. -/
def torsionAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    AddCommGroup.torsion A ≃+ AddCommGroup.torsion B where
  toFun x := ⟨e x.1, by
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩⟩
  invFun x := ⟨e.symm x.1, by
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

/-- Dual isomorphism $\widehat{X / c_X} \simeq \bigoplus_{p > 3} \mathbb{Z}/p\mathbb{Z}$. -/
def fuchsDualQuotientEquiv :
    DualGroup (FuchsCompactGroup ⧸ AddSubgroup.connectedComponentOfZero FuchsCompactGroup) ≃ₜ+
      DirectSumSubgroupGtThree :=
  let e2 := quotientDualEquiv (AddSubgroup.connectedComponentOfZero FuchsCompactGroup)
    isClosed_connectedComponent
  let hann_eq := annihilatorDual_connectedComponentOfZero_eq_torsion FuchsCompactGroup
  let e3 : annihilatorDual (AddSubgroup.connectedComponentOfZero FuchsCompactGroup) ≃ₜ+
      AddCommGroup.torsion (DualGroup FuchsCompactGroup) :=
    { toFun := fun x ↦ ⟨x.1, SetLike.ext_iff.mp hann_eq x.1 |>.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, SetLike.ext_iff.mp hann_eq x.1 |>.mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
      map_add' := fun _ _ ↦ Subtype.ext rfl,
      continuous_toFun := continuous_subtype_val.subtype_mk _,
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e4 : AddCommGroup.torsion (DualGroup FuchsCompactGroup) ≃ₜ+
      AddCommGroup.torsion FuchsMixedGroup :=
    { torsionAddEquiv (bidualEquiv FuchsMixedGroup).symm.toAddEquiv with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let e5 : AddCommGroup.torsion FuchsMixedGroup ≃ₜ+ DirectSumSubgroupGtThree :=
    { fuchsTorsionEquiv with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  ((e2.trans e3).trans e4).trans e5

/-- Topological quotient isomorphism
`FuchsCompactGroup ⧸ connectedComponentOfZero FuchsCompactGroup ≃ₜ+ ProdZModGtThree`
($X / c_X \simeq \prod_{p > 3} \mathbb{Z}/p\mathbb{Z}$, `main.tex` line 559). -/
def fuchsCompactGroup_quotient_connectedComponentOfZero_equiv :
    (FuchsCompactGroup ⧸ AddSubgroup.connectedComponentOfZero FuchsCompactGroup) ≃ₜ+
      ProdZModGtThree :=
  let _ : T1Space
      (FuchsCompactGroup ⧸ AddSubgroup.connectedComponentOfZero FuchsCompactGroup) :=
    QuotientAddGroup.t1Space_iff.mpr isClosed_connectedComponent
  let _ : T2Space
      (FuchsCompactGroup ⧸ AddSubgroup.connectedComponentOfZero FuchsCompactGroup) :=
    IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton
  ((bidualEquiv (FuchsCompactGroup ⧸ AddSubgroup.connectedComponentOfZero FuchsCompactGroup)).trans
    (dualCongrEquiv fuchsDualQuotientEquiv)).trans dualDirectSumGtThreeEquiv

/-- **Non-splitting of `FuchsCompactGroup`** (`main.tex` line 561): `FuchsCompactGroup` is not
topologically isomorphic to $K_0 \times C_0$ for any totally disconnected compact Abelian group
$K_0$ and connected compact Abelian group $C_0$. -/
theorem not_exists_fuchsCompactGroup_equiv_prod :
    ¬ ∃ (K₀ C₀ : Type) (_ : AddCommGroup K₀) (_ : TopologicalSpace K₀)
      (_ : IsTopologicalAddGroup K₀) (_ : CompactSpace K₀) (_ : T2Space K₀)
      (_ : AddCommGroup C₀) (_ : TopologicalSpace C₀) (_ : IsTopologicalAddGroup C₀)
      (_ : CompactSpace C₀) (_ : T2Space C₀),
      AddSubgroup.connectedComponentOfZero K₀ = ⊥ ∧ ConnectedSpace C₀ ∧
      Nonempty (FuchsCompactGroup ≃ₜ+ K₀ × C₀) := by
  rintro ⟨K₀, C₀, _, _, _, _, _, _, _, _, _, _, hK₀_td, _, ⟨e⟩⟩
  have hT_tor : AddCommGroup.torsion (DualGroup K₀) = ⊤ := by
    rw [← annihilatorDual_connectedComponentOfZero_eq_torsion K₀, hK₀_td, annihilatorDual_bot]
  have hF_tf : AddCommGroup.torsion (DualGroup C₀) = ⊥ := by
    rw [eq_bot_iff]; intro y hy; rw [AddSubgroup.mem_bot]
    have _ : CompactSpace (Multiplicative C₀) := ‹CompactSpace C₀›
    have _ : ConnectedSpace (Multiplicative C₀) := ‹ConnectedSpace C₀›
    have htf :=
      (PontryaginDual.isMulTorsionFree_iff_connectedSpace (Multiplicative C₀)).mpr inferInstance
    have hy' : IsOfFinAddOrder y := hy
    obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy'
    have hpow : Additive.toMul y ^ n = 1 := by
      have hmul := congrArg Additive.toMul hny
      change Additive.toMul (n • y) = 1 at hmul
      rwa [toMul_nsmul] at hmul
    exact Additive.toMul.injective
      (htf.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right _) (by simpa using hpow))
  exact not_exists_fuchsMixedGroup_addEquiv_prod ⟨DualGroup K₀, DualGroup C₀, inferInstance,
    inferInstance, hT_tor, hF_tf,
    ⟨(((bidualEquiv FuchsMixedGroup).trans (dualCongrEquiv e)).trans
      (dualProdEquiv K₀ C₀)).toAddEquiv⟩⟩

/-- Multiplication by an integer $k$ coprime to all primes $p > 3$ as an automorphism of
`FuchsMixedGroup`. -/
def fuchsMixedMulEquiv (k : ℤ) (hk0 : k ≠ 0)
    (hk_coprime : ∀ p : PrimeGtThree, ¬ (p.1 : ℤ) ∣ k) : FuchsMixedGroup ≃ₜ+ FuchsMixedGroup :=
  let fHom : FuchsMixedGroup →+ FuchsMixedGroup :=
    { toFun := fun y ↦ k • y, map_zero' := smul_zero k, map_add' := fun y₁ y₂ ↦ smul_add k y₁ y₂ }
  let unitAt (p : PrimeGtThree) : IsUnit (k : ZMod p.1) :=
    (ZMod.isUnit_intCast_iff_isCoprime k p.1).mpr (by
      have hcop := (Nat.Prime.coprime_iff_not_dvd p.2.1).mpr fun hdvd ↦
        hk_coprime p (Int.natCast_dvd.mpr hdvd)
      exact (Int.isCoprime_iff_nat_coprime.mpr hcop.symm).symm)
  let hbij : Bijective fHom :=
    ⟨fun y₁ y₂ h ↦ Subtype.ext (funext fun p ↦ sub_eq_zero.mp <|
      (unitAt p).mul_right_eq_zero.mp (by
        have hsub : fHom y₁ - fHom y₂ = 0 := sub_eq_zero.mpr h
        have hp := congrFun (congrArg Subtype.val hsub) p
        change k • y₁.1 p - k • y₂.1 p = 0 at hp
        rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_sub] at hp
        simpa [mul_comm] using hp)),
     fun y ↦ by
      let z : ProdZModGtThree := fun p ↦ ((unitAt p).unit⁻¹ : (ZMod p.1)ˣ) * y.1 p
      have hz_eq : k • z = y.1 := by
        ext p
        have hmul : (k : ZMod p.1) * (((unitAt p).unit⁻¹ : (ZMod p.1)ˣ) * y.1 p) = y.1 p := by
          rw [← mul_assoc]
          change ((unitAt p).unit : ZMod p.1) * ((unitAt p).unit⁻¹ : (ZMod p.1)ˣ) * y.1 p = y.1 p
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        simpa [zsmul_eq_mul] using hmul
      rcases y.2 with ⟨a, b, hb, hy_mem⟩
      have hz_mem : z ∈ fuchsMixedSubgroup := by
        rcases Int.natAbs_eq k with hpos | hneg
        · refine ⟨a, k.natAbs * b, Nat.mul_pos (Int.natAbs_pos.mpr hk0) hb, ?_⟩
          rw [show ((k.natAbs * b : ℕ) : ℤ) • z - a • (fun _ ↦ 1) =
            (b : ℤ) • y.1 - a • (fun _ ↦ 1) by
              rw [Nat.cast_mul, ← hpos, mul_comm k (b : ℤ), mul_smul, hz_eq]]
          exact hy_mem
        · refine ⟨-a, k.natAbs * b, Nat.mul_pos (Int.natAbs_pos.mpr hk0) hb, ?_⟩
          have hneg' : (k.natAbs : ℤ) = -k := by omega
          have heq_neg : ((k.natAbs * b : ℕ) : ℤ) • z - (-a) • (fun _ ↦ 1) =
              -((b : ℤ) • y.1 - a • (fun _ ↦ 1)) := by
            rw [Nat.cast_mul, hneg', mul_comm (-k) (b : ℤ), mul_smul, neg_smul, hz_eq]
            ext p; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_neg, neg_smul]; ring
          rw [heq_neg]
          exact DirectSumSubgroupGtThree.neg_mem hy_mem
      exact ⟨⟨z, hz_mem⟩, Subtype.ext hz_eq⟩⟩
  { AddEquiv.ofBijective fHom hbij with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

lemma fuchsMixedMulEquiv_apply (k : ℤ) (hk0 : k ≠ 0)
    (hk_coprime : ∀ p : PrimeGtThree, ¬ (p.1 : ℤ) ∣ k) (y : FuchsMixedGroup) :
    fuchsMixedMulEquiv k hk0 hk_coprime y = k • y := by
  rfl

lemma coprime_gt_three {k : ℤ} (hk1 : k ≠ 0)
    (hk_case : k.natAbs = 3 ∨ k.natAbs = 4 ∨ k.natAbs = 2) (p : PrimeGtThree) :
    ¬ (p.1 : ℤ) ∣ k := by
  intro hdvd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk1) (Int.natCast_dvd.mp hdvd)
  have hp_gt := p.2.2
  rcases hk_case with h3 | h4 | h2
  · omega
  · have hp4 : p.1 = 4 := by omega
    exact absurd (hp4 ▸ p.2.1) (by decide : ¬ Nat.Prime 4)
  · omega

/-- Multiplication by $3$ as a topological automorphism of `FuchsCompactGroup` (`main.tex` line
563). -/
def fuchsTimesThreeAut : FuchsCompactGroup ≃ₜ+ FuchsCompactGroup :=
  adjointAut (fuchsMixedMulEquiv 3 (by norm_num) (coprime_gt_three (by norm_num) (Or.inl rfl)))

@[simp]
theorem fuchsTimesThreeAut_apply (x : FuchsCompactGroup) :
    fuchsTimesThreeAut x = (3 : ℤ) • x := dualGroup_ext fun y ↦ by
  change charPair y (adjointAut _ x) = charPair y ((3 : ℤ) • x)
  rw [charPair_adjointAut, fuchsMixedMulEquiv_apply, charPair_zsmul_left, charPair_zsmul_right]

theorem isTopAut_id_add_fuchsTimesThreeAut :
    IsTopAut (fun x : FuchsCompactGroup ↦ x + fuchsTimesThreeAut x) := by
  refine ⟨adjointAut (fuchsMixedMulEquiv 4 (by norm_num)
    (coprime_gt_three (by norm_num) (Or.inr (Or.inl rfl)))),
    funext fun x ↦ dualGroup_ext fun y ↦ ?_⟩
  have h4 : (4 : ℤ) • y = y + (3 : ℤ) • y := by
    have h1 : (1 : ℤ) • y + (3 : ℤ) • y = (4 : ℤ) • y := by rw [← add_zsmul]; norm_num
    rw [one_zsmul] at h1; exact h1.symm
  change charPair y (adjointAut _ x) = charPair y (x + fuchsTimesThreeAut x)
  rw [charPair_adjointAut, fuchsMixedMulEquiv_apply, charPair_add_right, fuchsTimesThreeAut_apply,
    h4, charPair_add_left, charPair_zsmul_left, charPair_zsmul_right]

theorem isTopAut_id_sub_fuchsTimesThreeAut :
    IsTopAut (fun x : FuchsCompactGroup ↦ x - fuchsTimesThreeAut x) := by
  refine ⟨adjointAut (fuchsMixedMulEquiv (-2) (by norm_num)
    (coprime_gt_three (by norm_num) (Or.inr (Or.inr rfl)))),
    funext fun x ↦ dualGroup_ext fun y ↦ ?_⟩
  have hm2 : (-2 : ℤ) • y = y - (3 : ℤ) • y := by
    have h1 : (1 : ℤ) • y - (3 : ℤ) • y = (-2 : ℤ) • y := by
      rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
      norm_num
    rw [one_zsmul] at h1; exact h1.symm
  change charPair y (adjointAut _ x) = charPair y (x - fuchsTimesThreeAut x)
  rw [charPair_adjointAut, fuchsMixedMulEquiv_apply, charPair_sub_right, fuchsTimesThreeAut_apply,
    hm2, charPair_sub_left, charPair_zsmul_left, charPair_zsmul_right]

end FuchsMixedAndCompactGroup

end Papers.arxiv_2304_00417
