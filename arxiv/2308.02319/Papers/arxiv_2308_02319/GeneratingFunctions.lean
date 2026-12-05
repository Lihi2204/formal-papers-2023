module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, Kathrin Bringmann, Johann
   Franke, "On the number of irreducible representations of $\mathfrak{su}(3)$",
   arXiv:2308.02319, https://arxiv.org/abs/2308.02319, DOI:
   https://doi.org/10.4064/aa230813-9-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2308_02319.HyperbolaLattice
public import Papers.arxiv_2308_02319.Representations

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Generating Functions and the $\mathfrak{su}(3)$ Witten Zeta Series

This module formalizes the generating-function identities and Dirichlet series appearing in
Section 1 of Bridges–Bringmann–Franke (`arXiv:2308.02319`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Finite-dimensional $\mathfrak{su}(3)$-representations are isomorphic to representations on
  `Fin n → ℂ` (`exists_equiv_su3ComplexRep_of_finrank`).
- The infinite-product generating function for the unrestricted representation count $r(n)$
  (`unrestrictedRepCount_powerSeries_eq_tprod`,
  `unrestrictedRepCount_powerSeries_complex_eq_tprod`, and the general commutative-ring
  `Ring.inverse` form).
- The correspondence between integer partitions of $n$ and finitely supported multiplicity
  functions on $\mathbb{N}_{\ge 1}$, together with Euler's partition generating function
  (`partition_card_eq_card_finsupp`, `partition_powerSeries_eq_tprod`).
- The Witten zeta series $\zeta_{\mathfrak{su}(3)}(s) = \sum_{j,k \ge 1} (jk(j+k)/2)^{-s}$,
  its absolute convergence for $\mathrm{Re}(s) > 2/3$ (`summable_wittenZetaSu3`), and its
  grouping $\sum_{n \ge 1} \varrho(n) n^{-s}$ (`wittenZetaSu3_eq_tsum_varrho`).
-/

public section

namespace Papers.arxiv_2308_02319

section FiniteDimTransport

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every finite-dimensional complex representation of $\mathfrak{su}(3)$ is equivariantly
isomorphic to an element of `SU3ComplexRep (Module.finrank ℂ M)`. -/
theorem exists_equiv_su3ComplexRep_of_finrank
    {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) :
    ∃ ρ' : SU3ComplexRep (Module.finrank ℂ M), SU3RepIso ρ ρ' := by
  let e : M ≃ₗ[ℂ] (Fin (Module.finrank ℂ M) → ℂ) :=
    LinearEquiv.ofFinrankEq M (Fin (Module.finrank ℂ M) → ℂ) (Module.finrank_fin_fun ℂ).symm
  let ρ' : SU3ComplexRep (Module.finrank ℂ M) :=
    { toFun := fun x ↦ e.toLinearMap ∘ₗ (ρ x) ∘ₗ e.symm.toLinearMap
      map_add' := fun x y ↦ by ext v; simp
      map_smul' := fun r x ↦ by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          RingHom.id_apply, LinearMap.smul_apply, map_smul]
        rw [← algebraMap_smul ℂ r, e.map_smul, algebraMap_smul]
      map_lie' := fun {x y} ↦ by
        ext v
        simp [LieRing.of_associative_ring_bracket, ρ.map_lie] }
  refine ⟨ρ', (su3RepIso_iff ρ ρ').mpr ⟨e, fun x m ↦ ?_⟩⟩
  simp [ρ']

end FiniteDimTransport

section GeneratingFunctions

open scoped PowerSeries PowerSeries.WithPiTopology

private lemma weightedFinsuppAntidiag_card_eq_card_finsupp {ι : Type*} (m : ι → ℕ+)
    (hm : ∀ n : ℕ, {c : ι | (m c : ℕ) ≤ n}.Finite) (n : ℕ) :
    ((hm n).toFinset.weightedFinsuppAntidiag m n).card =
      Nat.card {μ : ι →₀ ℕ // ∑ c ∈ μ.support, μ c * (m c : ℕ) = n} := by
  classical
  have hmem : ∀ μ : ι →₀ ℕ,
      (∑ c ∈ μ.support, μ c * (m c : ℕ) = n) → μ.support ⊆ (hm n).toFinset := by
    intro μ hμ c hc
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hpos : 1 ≤ μ c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
    have hle : (m c : ℕ) ≤ μ c * (m c : ℕ) := Nat.le_mul_of_pos_left (m c : ℕ) hpos
    have hsum := Finset.single_le_sum (f := fun d ↦ μ d * (m d : ℕ))
      (fun _ _ ↦ Nat.zero_le _) hc
    omega
  have hsum_eq : ∀ μ : ι →₀ ℕ, μ.support ⊆ (hm n).toFinset →
      ∑ c ∈ (hm n).toFinset, (m c : ℕ) * μ c = ∑ c ∈ μ.support, μ c * (m c : ℕ) := by
    intro μ hsub
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    · intro c _ hc
      simp [Finsupp.notMem_support_iff.mp hc]
  let e : {μ : ι →₀ ℕ // ∑ c ∈ μ.support, μ c * (m c : ℕ) = n} ≃
      ((hm n).toFinset.weightedFinsuppAntidiag m n) :=
    { toFun := fun ⟨μ, hμ⟩ ↦ ⟨μ, Finset.mem_weightedFinsuppAntidiag.mpr
        ⟨hmem μ hμ, (hsum_eq μ (hmem μ hμ)).trans hμ⟩⟩
      invFun := fun ⟨μ, hμ⟩ ↦ by
        obtain ⟨hsub, hsum⟩ := Finset.mem_weightedFinsuppAntidiag.mp hμ
        exact ⟨μ, (hsum_eq μ hsub).symm.trans hsum⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr e).symm

private lemma mk_card_finsupp_eq_tprod_expand {ι : Type*} (m : ι → ℕ+)
    (hm : ∀ n : ℕ, {c : ι | (m c : ℕ) ≤ n}.Finite)
    {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk
        (fun n ↦ (Nat.card {μ : ι →₀ ℕ // ∑ c ∈ μ.support, μ c * (m c : ℕ) = n} : R)) =
      ∏' c : ι, PowerSeries.expand (m c : ℕ) (m c).ne_zero (PowerSeries.mk 1 : R⟦X⟧) := by
  ext n
  have hconst : ∀ c : ι, PowerSeries.constantCoeff (PowerSeries.mk 1 : R⟦X⟧) = 1 := fun _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Pi.one_apply]
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_tprod_expand hm hconst
      (s := (hm n).toFinset) fun c hc ↦ (hm n).mem_toFinset.mpr hc,
    PowerSeries.coeff_prod_expand]
  simp_rw [PowerSeries.coeff_mk, Pi.one_apply, Finset.prod_const_one, Finset.sum_const,
    nsmul_eq_mul, mul_one, weightedFinsuppAntidiag_card_eq_card_finsupp]

private lemma expand_mk_one_mul_one_sub_X_pow {R : Type*} [CommRing R] (p : ℕ+) :
    PowerSeries.expand (p : ℕ) p.ne_zero (PowerSeries.mk 1 : R⟦X⟧) *
      (1 - (PowerSeries.X : R⟦X⟧) ^ (p : ℕ)) = 1 := by
  simpa using congrArg (PowerSeries.expand (p : ℕ) p.ne_zero)
    (PowerSeries.mk_one_mul_one_sub_eq_one R)

private lemma ringInverse_one_sub_X_pow {R : Type*} [CommRing R] (p : ℕ+) :
    Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (p : ℕ)) =
      PowerSeries.expand (p : ℕ) p.ne_zero (PowerSeries.mk 1 : R⟦X⟧) := by
  have hmul := expand_mk_one_mul_one_sub_X_pow (R := R) p
  let u : (R⟦X⟧)ˣ := Units.mkOfMulEqOne (1 - (PowerSeries.X : R⟦X⟧) ^ (p : ℕ))
    (PowerSeries.expand (p : ℕ) p.ne_zero (PowerSeries.mk 1 : R⟦X⟧))
    (by rw [mul_comm]; exact hmul)
  have hu : (u : R⟦X⟧) = 1 - (PowerSeries.X : R⟦X⟧) ^ (p : ℕ) := rfl
  rw [← hu, Ring.inverse_unit]
  exact Units.inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hmul)

private lemma inv_one_sub_X_pow {R : Type*} [Field R] (p : ℕ+) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (p : ℕ))⁻¹ =
      PowerSeries.expand (p : ℕ) p.ne_zero (PowerSeries.mk 1 : R⟦X⟧) := by
  have hconst : PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ (p : ℕ)) ≠ 0 := by
    simp [p.ne_zero]
  exact ((PowerSeries.eq_inv_iff_mul_eq_one hconst).mpr
    (expand_mk_one_mul_one_sub_X_pow (R := R) p)).symm

private lemma finite_irredDim_le (n : ℕ) :
    {p : ℕ+ × ℕ+ | irredDim p ≤ n}.Finite := by
  let B := Finset.Icc 1 (2 * n) ×ˢ Finset.Icc 1 (2 * n)
  refine Set.Finite.of_finite_image
    (f := fun p : ℕ+ × ℕ+ ↦ ((p.1 : ℕ), (p.2 : ℕ)))
    (B.finite_toSet.subset fun _ ⟨p, hp, hq⟩ ↦ hq ▸ Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨p.1.pos, (fst_le_two_mul_irredDim p).trans (Nat.mul_le_mul_left 2 hp)⟩,
       Finset.mem_Icc.mpr
         ⟨p.2.pos, (snd_le_two_mul_irredDim p).trans (Nat.mul_le_mul_left 2 hp)⟩⟩)
    fun p _ q _ heq ↦ Prod.ext (PNat.coe_inj.mp (congrArg Prod.fst heq))
      (PNat.coe_inj.mp (congrArg Prod.snd heq))

/-- Commutative-ring (`Ring.inverse`) form of the infinite-product generating function for the
unrestricted $\mathfrak{su}(3)$-representation count $r(n)$. -/
theorem unrestrictedRepCount_powerSeries_eq_tprod_ring_inverse
    {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (unrestrictedRepCount n : R)) =
      ∏' p : ℕ+ × ℕ+, Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ irredDim p) := by
  let m : ℕ+ × ℕ+ → ℕ+ := fun p ↦ ⟨irredDim p, irredDim_pos p⟩
  have hcard : (fun n ↦ (unrestrictedRepCount n : R)) =
      fun n ↦ (Nat.card {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ c ∈ μ.support, μ c * (m c : ℕ) = n} : R) := by
    funext n
    rw [unrestrictedRepCount_eq_card_finsupp n]
    rfl
  rw [hcard, mk_card_finsupp_eq_tprod_expand m finite_irredDim_le]
  refine tprod_congr fun p ↦ ?_
  exact (ringInverse_one_sub_X_pow (R := R) (m p)).symm

/-- Infinite-product generating function for the unrestricted $\mathfrak{su}(3)$-representation
count $r(n)$ over any topological field:
$\sum_{n \ge 0} r(n) X^n = \prod_{j,k \ge 1} (1 - X^{jk(j+k)/2})^{-1}$. -/
theorem unrestrictedRepCount_powerSeries_eq_tprod
    {R : Type*} [Field R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (unrestrictedRepCount n : R)) =
      ∏' p : ℕ+ × ℕ+, (1 - (PowerSeries.X : R⟦X⟧) ^ irredDim p)⁻¹ := by
  let m : ℕ+ × ℕ+ → ℕ+ := fun p ↦ ⟨irredDim p, irredDim_pos p⟩
  have hcard : (fun n ↦ (unrestrictedRepCount n : R)) =
      fun n ↦ (Nat.card {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ c ∈ μ.support, μ c * (m c : ℕ) = n} : R) := by
    funext n
    rw [unrestrictedRepCount_eq_card_finsupp n]
    rfl
  rw [hcard, mk_card_finsupp_eq_tprod_expand m finite_irredDim_le]
  refine tprod_congr fun p ↦ ?_
  exact (inv_one_sub_X_pow (R := R) (m p)).symm

/-- Specialization of `unrestrictedRepCount_powerSeries_eq_tprod` over `ℂ`. -/
theorem unrestrictedRepCount_powerSeries_complex_eq_tprod :
    PowerSeries.mk (fun n ↦ (unrestrictedRepCount n : ℂ)) =
      ∏' p : ℕ+ × ℕ+, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ irredDim p)⁻¹ :=
  unrestrictedRepCount_powerSeries_eq_tprod

private noncomputable def partitionToFinsupp {n : ℕ} (p : n.Partition) : ℕ+ →₀ ℕ :=
  let s : Finset ℕ+ := (Finset.range n).image Nat.succPNat
  have hsupp : ∀ k : ℕ+, p.parts.count (k : ℕ) ≠ 0 → k ∈ s := fun k hk ↦ by
    have hmem : (k : ℕ) ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
    have hle : (k : ℕ) ≤ n := p.le_of_mem_parts hmem
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    refine Finset.mem_image.mpr ⟨(k : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact PNat.coe_inj.mp (by dsimp [Nat.succPNat]; omega)
  Finsupp.onFinset s (fun k ↦ p.parts.count (k : ℕ)) hsupp

private lemma partitionToFinsupp_apply {n : ℕ} (p : n.Partition) (k : ℕ+) :
    partitionToFinsupp p k = p.parts.count (k : ℕ) :=
  rfl

private noncomputable def partitionEquivFinsupp (n : ℕ) :
    n.Partition ≃ {μ : ℕ+ →₀ ℕ // ∑ k ∈ μ.support, μ k * (k : ℕ) = n} where
  toFun p :=
    ⟨partitionToFinsupp p, by
      have hs_eq : (∑ k ∈ (partitionToFinsupp p).support,
            partitionToFinsupp p k * (k : ℕ)) =
          ∑ m ∈ p.parts.toFinset, p.parts.count m * m := by
        refine Finset.sum_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finsupp.mem_support_iff, partitionToFinsupp_apply] at hk
          exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hk))
        · intro k₁ _ k₂ _ heq
          exact PNat.coe_inj.mp heq
        · intro m hm
          have hpos : 0 < m := p.parts_pos (Multiset.mem_toFinset.mp hm)
          let k : ℕ+ := ⟨m, hpos⟩
          refine ⟨k, ?_, rfl⟩
          rw [Finsupp.mem_support_iff, partitionToFinsupp_apply]
          exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hm)).ne'
        · intro k _
          simp [partitionToFinsupp_apply]
      have hsum_parts : ∑ m ∈ p.parts.toFinset, p.parts.count m * m = p.parts.sum := by
        simpa only [smul_eq_mul] using (Finset.sum_multiset_count p.parts).symm
      rw [hs_eq, hsum_parts, p.parts_sum]⟩
  invFun x :=
    { parts := ∑ k ∈ x.1.support, Multiset.replicate (x.1 k) (k : ℕ)
      parts_pos := fun {i} hi ↦ by
        obtain ⟨k, _, hki⟩ := Multiset.mem_sum.mp hi
        rw [Multiset.eq_of_mem_replicate hki]
        exact k.pos
      parts_sum := by
        rw [Multiset.sum_sum]
        simpa [Multiset.sum_replicate, smul_eq_mul] using x.2 }
  left_inv p := by
    ext m
    change (∑ k ∈ (partitionToFinsupp p).support,
        Multiset.replicate (partitionToFinsupp p k) (k : ℕ)).count m = p.parts.count m
    rw [Multiset.count_sum']
    by_cases hm : 0 < m
    · let k₀ : ℕ+ := ⟨m, hm⟩
      have hterm : ∀ k : ℕ+,
          Multiset.count m (Multiset.replicate (partitionToFinsupp p k) (k : ℕ)) =
            if k = k₀ then p.parts.count m else 0 := fun k ↦ by
        rw [Multiset.count_replicate, partitionToFinsupp_apply]
        by_cases hk : k = k₀
        · subst hk
          have hk0 : (k₀ : ℕ) = m := rfl
          simp [hk0]
        · have hne : (k : ℕ) ≠ (k₀ : ℕ) := fun h ↦ hk (PNat.coe_inj.mp h)
          change (if (k : ℕ) = (k₀ : ℕ) then p.parts.count (k : ℕ) else 0) =
            if k = k₀ then p.parts.count m else 0
          simp [hk, hne]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · have hzero : partitionToFinsupp p k₀ = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [partitionToFinsupp_apply] at hzero
        exact hzero.symm
    · have h0 : m = 0 := by omega
      subst h0
      have hnot : 0 ∉ p.parts := fun h ↦ (p.parts_pos h).ne' rfl
      rw [Multiset.count_eq_zero_of_notMem hnot]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [Multiset.count_replicate]
  right_inv x := by
    refine Subtype.ext <| Finsupp.ext fun k₀ ↦ ?_
    change (∑ k ∈ x.1.support, Multiset.replicate (x.1 k) (k : ℕ)).count (k₀ : ℕ) = x.1 k₀
    rw [Multiset.count_sum']
    have hterm : ∀ k ∈ x.1.support,
        Multiset.count (k₀ : ℕ) (Multiset.replicate (x.1 k) (k : ℕ)) =
          if k = k₀ then x.1 k₀ else 0 := fun k _ ↦ by
      rw [Multiset.count_replicate]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
    rw [Finset.sum_congr rfl fun k hk ↦ hterm k hk, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- Bijective counting identity between integer partitions `n.Partition` and finitely supported
multiplicity functions `μ : ℕ+ →₀ ℕ` of weight `n`. -/
theorem partition_card_eq_card_finsupp (n : ℕ) :
    Fintype.card n.Partition =
      Nat.card {μ : ℕ+ →₀ ℕ // ∑ k ∈ μ.support, μ k * (k : ℕ) = n} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (partitionEquivFinsupp n)

private lemma finite_pnat_le (n : ℕ) : {k : ℕ+ | (k : ℕ) ≤ n}.Finite :=
  (Set.finite_Iic n).preimage PNat.coe_injective.injOn

/-- Commutative-ring (`Ring.inverse`) form of Euler's partition generating function. -/
theorem partition_powerSeries_eq_tprod_ring_inverse
    {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (Fintype.card n.Partition : R)) =
      ∏' k : ℕ+, Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (k : ℕ)) := by
  have hcard : (fun n ↦ (Fintype.card n.Partition : R)) =
      fun n ↦ (Nat.card {μ : ℕ+ →₀ ℕ // ∑ k ∈ μ.support, μ k * ((id k : ℕ+) : ℕ) = n} : R) := by
    funext n
    rw [partition_card_eq_card_finsupp n]
    rfl
  rw [hcard, mk_card_finsupp_eq_tprod_expand id finite_pnat_le]
  refine tprod_congr fun k ↦ ?_
  exact (ringInverse_one_sub_X_pow (R := R) k).symm

/-- Euler's generating function for integer partitions over any topological field:
$\sum_{n \ge 0} p(n) X^n = \prod_{k \ge 1} (1 - X^k)^{-1}$. -/
theorem partition_powerSeries_eq_tprod
    {R : Type*} [Field R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (Fintype.card n.Partition : R)) =
      ∏' k : ℕ+, (1 - (PowerSeries.X : R⟦X⟧) ^ (k : ℕ))⁻¹ := by
  have hcard : (fun n ↦ (Fintype.card n.Partition : R)) =
      fun n ↦ (Nat.card {μ : ℕ+ →₀ ℕ // ∑ k ∈ μ.support, μ k * ((id k : ℕ+) : ℕ) = n} : R) := by
    funext n
    rw [partition_card_eq_card_finsupp n]
    rfl
  rw [hcard, mk_card_finsupp_eq_tprod_expand id finite_pnat_le]
  refine tprod_congr fun k ↦ ?_
  exact (inv_one_sub_X_pow (R := R) k).symm

/-- Specialization of `partition_powerSeries_eq_tprod` over `ℂ`. -/
theorem partition_powerSeries_complex_eq_tprod :
    PowerSeries.mk (fun n ↦ (Fintype.card n.Partition : ℂ)) =
      ∏' k : ℕ+, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (k : ℕ))⁻¹ :=
  partition_powerSeries_eq_tprod

end GeneratingFunctions

section WittenZeta

/-- The Witten zeta series $\zeta_{\mathfrak{su}(3)}(s) = \sum_{j, k \ge 1} (jk(j+k)/2)^{-s}$ for
$\mathfrak{su}(3)$. -/
noncomputable def wittenZetaSu3 (s : ℂ) : ℂ :=
  ∑' p : ℕ+ × ℕ+, ((irredDim p : ℝ) : ℂ) ^ (-s)

private theorem wittenZetaSu3_def_aux :
    wittenZetaSu3 = fun s : ℂ ↦ ∑' p : ℕ+ × ℕ+, ((irredDim p : ℝ) : ℂ) ^ (-s) :=
  rfl

/-- Definitional equation for `wittenZetaSu3`. -/
theorem wittenZetaSu3_def :
    wittenZetaSu3 = fun s : ℂ ↦ ∑' p : ℕ+ × ℕ+, ((irredDim p : ℝ) : ℂ) ^ (-s) :=
  wittenZetaSu3_def_aux

private theorem wittenZetaSu3_apply_aux (s : ℂ) :
    wittenZetaSu3 s = ∑' p : ℕ+ × ℕ+, ((irredDim p : ℝ) : ℂ) ^ (-s) :=
  rfl

/-- Evaluation of `wittenZetaSu3`. -/
theorem wittenZetaSu3_apply (s : ℂ) :
    wittenZetaSu3 s = ∑' p : ℕ+ × ℕ+, ((irredDim p : ℝ) : ℂ) ^ (-s) :=
  wittenZetaSu3_apply_aux s

private lemma rpow_three_halves_mul_le_irredDim (j k : ℕ+) :
    (j : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ ((3 : ℝ) / 2) ≤ (irredDim (j, k) : ℝ) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast j.pos
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
  have hdvd : 2 ∣ (j : ℕ) * k * (j + k) := two_dvd_mul_mul_add j k
  have hdim : (irredDim (j, k) : ℝ) = (j : ℝ) * (k : ℝ) * ((j : ℝ) + (k : ℝ)) / 2 := by
    rw [irredDim_apply]
    exact_mod_cast Nat.cast_div hdvd (by norm_num)
  have hjhalf : ((j : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (j : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    norm_num
  have hkhalf : ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  have hamgm : (j : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ ((j : ℝ) + (k : ℝ)) / 2 := by
    nlinarith [sq_nonneg ((j : ℝ) ^ ((1 : ℝ) / 2) - (k : ℝ) ^ ((1 : ℝ) / 2)), hjhalf, hkhalf]
  have hj32 : (j : ℝ) ^ ((3 : ℝ) / 2) = (j : ℝ) * (j : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hj0, Real.rpow_one]
  have hk32 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one]
  rw [hdim, hj32, hk32]
  calc
    (j : ℝ) * (j : ℝ) ^ ((1 : ℝ) / 2) * ((k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2))
        = (j : ℝ) * (k : ℝ) * ((j : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2)) := by ring
    _ ≤ (j : ℝ) * (k : ℝ) * (((j : ℝ) + (k : ℝ)) / 2) := by gcongr
    _ = (j : ℝ) * (k : ℝ) * ((j : ℝ) + (k : ℝ)) / 2 := by ring

/-- Absolute convergence of the Witten zeta series $\zeta_{\mathfrak{su}(3)}(s)$ for
$\mathrm{Re}(s) > 2/3$. -/
theorem summable_wittenZetaSu3 {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) :
    Summable (fun p : ℕ+ × ℕ+ ↦ ((irredDim p : ℝ) : ℂ) ^ (-s)) := by
  have hs0 : 0 ≤ s.re := by linarith
  have hpow : 1 < (3 : ℝ) / 2 * s.re := by linarith
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2 * s.re))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hpow
  have hpnat : Summable (fun j : ℕ+ ↦ ((j : ℝ) ^ ((3 : ℝ) / 2 * s.re))⁻¹) :=
    hnat.comp_injective PNat.coe_injective
  have hprod : Summable (fun p : ℕ+ × ℕ+ ↦
      ((p.1 : ℝ) ^ ((3 : ℝ) / 2 * s.re))⁻¹ * ((p.2 : ℝ) ^ ((3 : ℝ) / 2 * s.re))⁻¹) :=
    hpnat.mul_of_nonneg hpnat (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hprod.of_norm_bounded fun p ↦ ?_
  have hpos : (0 : ℝ) < (irredDim p : ℝ) := by exact_mod_cast irredDim_pos p
  have hp1 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.1.pos
  have hp2 : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast p.2.pos
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, Real.rpow_neg hpos.le]
  have hdim_le := rpow_three_halves_mul_le_irredDim p.1 p.2
  have hprod_pos : 0 < (p.1 : ℝ) ^ ((3 : ℝ) / 2) * (p.2 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hrpow_le : ((p.1 : ℝ) ^ ((3 : ℝ) / 2) * (p.2 : ℝ) ^ ((3 : ℝ) / 2)) ^ s.re ≤
      (irredDim p : ℝ) ^ s.re :=
    Real.rpow_le_rpow hprod_pos.le hdim_le hs0
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hp1.le, ← Real.rpow_mul hp2.le] at hrpow_le
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) hrpow_le

private lemma card_irredDim_eq_varrho (n : ℕ) :
    Nat.card {p : ℕ+ × ℕ+ // irredDim p = n} = varrho n := by
  rw [← card_su3IrredRep_classes_eq_varrho n]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  rw [finrank_su3IrredRep, irredDim_apply]

/-- Grouping the Witten zeta series fiberwise by representation dimension yields
$\zeta_{\mathfrak{su}(3)}(s) = \sum_{n \ge 1} \varrho(n) n^{-s}$ for $\mathrm{Re}(s) > 2/3$. -/
theorem wittenZetaSu3_eq_tsum_varrho {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) :
    wittenZetaSu3 s = ∑' n : ℕ+, (varrho n : ℂ) * ((n : ℕ) : ℂ) ^ (-s) := by
  have hsum : Summable (fun p : ℕ+ × ℕ+ ↦ ((irredDim p : ℝ) : ℂ) ^ (-s)) :=
    summable_wittenZetaSu3 hs
  let f : ℕ+ × ℕ+ → ℕ+ := fun p ↦ ⟨irredDim p, irredDim_pos p⟩
  have hfib := hsum.hasSum.tsum_fiberwise f
  have hterm : ∀ n : ℕ+,
      (∑' p : f ⁻¹' {n}, ((irredDim p.1 : ℝ) : ℂ) ^ (-s)) =
        (varrho n : ℂ) * ((n : ℕ) : ℂ) ^ (-s) := fun n ↦ by
    let e : (f ⁻¹' {n}) ≃ {p : ℕ+ × ℕ+ // irredDim p = (n : ℕ)} :=
      Equiv.subtypeEquivRight fun p ↦ PNat.coe_inj.symm
    have hsub : {p : ℕ+ × ℕ+ | irredDim p = (n : ℕ)} ⊆
        {p : ℕ+ × ℕ+ | irredDim p ≤ (n : ℕ)} := fun _ hp ↦ le_of_eq hp
    have hfin : Finite {p : ℕ+ × ℕ+ // irredDim p = (n : ℕ)} :=
      ((finite_irredDim_le (n : ℕ)).subset hsub).to_subtype
    have hfin' : Finite (f ⁻¹' {n}) := Finite.of_equiv _ e.symm
    have : Fintype (f ⁻¹' {n}) := Fintype.ofFinite _
    rw [tsum_fintype]
    have hconst : ∀ p : f ⁻¹' {n}, ((irredDim p.1 : ℝ) : ℂ) ^ (-s) = ((n : ℕ) : ℂ) ^ (-s) :=
      fun p ↦ by
        have hp : irredDim p.1 = (n : ℕ) := congrArg PNat.val p.2
        rw [hp, Complex.ofReal_natCast]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, card_irredDim_eq_varrho]
  simp_rw [hterm] at hfib
  rw [wittenZetaSu3_apply]
  exact hfib.tsum_eq.symm

end WittenZeta

end Papers.arxiv_2308_02319
